import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltAlgebraicallyClosed.IntegralRoot
noncomputable section
open Classical Polynomial
namespace PadicSections.G.TiltAlgebraicClosedness
open PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
variable {B : Type} [Field B] [CharP B l] {O : ValuationSubring B} {sh : B →*₀ K} {θ : WittVector l O →+* K}

theorem root_monic (hT : IsTiltOf O sh θ) (hl : ‖(l : K)‖ = (l : ℝ)⁻¹) [IsAlgClosed K] [CompleteSpace K]
    (p : B[X]) (hp : p.Monic) (hd : 0 < p.natDegree) : ∃ a, p.eval a = 0 := by
  have l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  set M := ∑ i ∈ Finset.range (p.natDegree + 1), ‖sh (p.coeff i)‖ + 1 with hMdef
  have hs0 : 0 ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖sh (p.coeff i)‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hM1 : 1 ≤ M := by linarith
  have hMi : ∀ i, ‖sh (p.coeff i)‖ ≤ M := fun i => by
    by_cases hi : i ≤ p.natDegree
    · have := Finset.single_le_sum (f := fun j => ‖sh (p.coeff j)‖) (fun j _ => norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M l1
  obtain ⟨t, ht⟩ := sh_onto hT (((l : K)⁻¹) ^ k)
  have hnt : ‖sh t‖ = (l : ℝ) ^ k := by rw [ht, norm_pow, norm_inv, hl, inv_inv]
  have ht0 : t ≠ 0 := fun h => by
    rw [h, map_zero, norm_zero] at hnt
    exact (pow_pos (by positivity : (0:ℝ) < l) k).ne' hnt.symm
  set q := scaleRoots p t⁻¹ with hqdef
  have hqd : q.natDegree = p.natDegree := natDegree_scaleRoots p t⁻¹
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff, hqd, hqdef, coeff_scaleRoots_natDegree]; exact hp
  have hqc : ∀ i, ‖sh (q.coeff i)‖ ≤ 1 := fun i => by
    rw [hqdef, coeff_scaleRoots, map_mul, map_pow, map_inv₀, norm_mul, norm_pow, norm_inv, hnt]
    by_cases hi : i < p.natDegree
    · have h1 : ((l : ℝ) ^ k)⁻¹ ^ (p.natDegree - i) ≤ ((l : ℝ) ^ k)⁻¹ :=
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ l1.le)) (by omega)
      calc _ ≤ M * ((l : ℝ) ^ k)⁻¹ := mul_le_mul (hMi i) h1 (by positivity) (by linarith)
        _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hk.le
    · by_cases he : i = p.natDegree
      · rw [he, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, map_one, norm_one]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero, zero_mul]
        exact zero_le_one
  obtain ⟨r, hr⟩ := root_int hT hl q hqm (hqd ▸ hd) hqc
  refine ⟨r * t, ?_⟩
  have e := scaleRoots_eval₂_mul (p := p) (RingHom.id B) (r * t) t⁻¹
  simp only [RingHom.id_apply] at e
  rw [show t⁻¹ * (r * t) = r by field_simp] at e
  change q.eval r = _ * p.eval (r * t) at e
  rw [hr] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ (inv_ne_zero ht0))

theorem algClosed (hT : IsTiltOf O sh θ) (hl : ‖(l : K)‖ = (l : ℝ)⁻¹) [IsAlgClosed K] [CompleteSpace K] :
    IsAlgClosed B :=
  IsAlgClosed.of_exists_root (k := B) fun p hp hirr =>
    root_monic hT hl p hp (natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr))

end PadicSections.G.TiltAlgebraicClosedness

theorem PadicSections.G.SectionDatumSenTheory.tilt_Tc_holds : PadicSections.G.SectionDatumSenTheory.TiltFirstProperty := by
  intro l _ C _ B _ _ O sh θ hB hT
  obtain ⟨hu, hc, ha, hl⟩ := hB
  exact ⟨fun a b => PadicSections.G.TiltAlgebraicClosedness.add_gen hT hl a b, PadicSections.G.TiltAlgebraicClosedness.algClosed hT hl⟩
