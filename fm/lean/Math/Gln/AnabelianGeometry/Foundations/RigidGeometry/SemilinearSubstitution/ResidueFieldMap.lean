import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.PointMap
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.Compactness
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.IntegralConstants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U5Ub
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]

theorem norm_prime_padicComplex_lt_one : ‖(l : ℂ_[l])‖ < 1 := by
  have e : ‖(l : ℂ_[l])‖ = ‖(l : ℚ_[l])‖ := by rw [← PadicComplex.norm_extends']; congr 1; simp
  rw [e, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem prime_cast_residue_eq_zero (b : ConstantFieldWithResidueMap l Ω κ) : (l : κ) = 0 := by
  have h1 : ‖b.j ((l : b.O) : Ω)‖ < 1 := by
    have : ((l : b.O) : Ω) = (l : Ω) := by simp
    rw [this, map_natCast]; exact norm_prime_padicComplex_lt_one
  have := residue_eq_zero_of_norm_lt_one₃ b (l : b.O) h1
  rwa [map_natCast] at this

theorem charP_of_algebra_residue {L : Type} [Field L] [Algebra κ L] (b : ConstantFieldWithResidueMap l Ω κ) : CharP L l :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 (by rw [← map_natCast (algebraMap κ L), prime_cast_residue_eq_zero b, map_zero])

theorem residue_eq_pow_of_wm (b : ConstantFieldWithResidueMap l Ω κ) {g : Ω ≃+* Ω} {σ : Au l} {k : FinitePadicSubfield l} {m : ℕ} (hg : ∀ c, b.j (g c) = σ (b.j c))
    (hW : IsInverseFrobeniusPowerLift k σ m) (c d : b.O) (hd : g d.1 = c.1) : b.r d = b.r c ^ l ^ m := by
  have hn : ‖b.j d.1‖ ≤ 1 := (b.ok.2.2.1 d.1).1 d.2
  have h2 := hW.2.2 (b.j d.1) hn
  rw [← hg, hd] at h2
  have h3 : ‖b.j ((c ^ l ^ m - d : b.O) : Ω)‖ < 1 := by
    have : ((c ^ l ^ m - d : b.O) : Ω) = (c : Ω) ^ l ^ m - (d : Ω) := by push_cast; rfl
    rw [this, map_sub, map_pow]; exact h2
  have := residue_eq_zero_of_norm_lt_one₃ b _ h3
  rw [map_sub, map_pow, sub_eq_zero] at this
  exact this.symm

theorem pow_pow_two_mul_eq_self₂ {R : Type} [Monoid R] (a : R) (l m : ℕ) (ha : a ^ l ^ 2 = a) : a ^ l ^ (2 * m) = a := by
  induction m with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_mul, ih, ha]

end U5Ub
section U5Ub2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_residueFieldMap_red_pow {s : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} {σ : Au l} {k : FinitePadicSubfield l} {m : ℕ} (hs : OnK s g)
    (hg : ∀ c, b.j (g c) = σ (b.j c)) (hσ : Iso σ) (hW : IsInverseFrobeniusPowerLift k σ m) (ht : s.σ M.t = M.t) (i : Fin M.n) :
    ∃ (i' : Fin M.n) (Φ : M.Fb i →+* M.Fb i'), (∀ z, z ∈ M.V i' ↔ s.σ z ∈ M.V i) ∧
      (∀ x, M.red i' (s.σ.symm x) ^ l ^ m = Φ (M.red i x)) ∧
      ∀ c, Φ (algebraMap κ _ c) = algebraMap κ _ (c ^ l ^ (2 * m)) := by
  have he : PreservesIntegralConstants b M.t s.σ := preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht
  have he' : PreservesIntegralConstants b M.t s.σ.symm := preservesIntegralConstants_symm he
  obtain ⟨i', hi'⟩ := exists_index_mem_V_iff_symm M he' i
  simp only [RingEquiv.symm_symm] at hi'
  have hi'' : ∀ z, z ∈ M.V i' ↔ s.σ.symm.symm z ∈ M.V i := by simpa using hi'
  set θ := ComponentResidueFieldEquiv M s.σ.symm i i' hi''
  haveI : CharP (M.Fb i') l := charP_of_algebra_residue b
  haveI : ExpChar (M.Fb i') l := ExpChar.prime (Fact.out)
  have hθ : ∀ c : κ, θ (algebraMap κ _ c) = algebraMap κ _ (c ^ l ^ m) := by
    intro c
    obtain ⟨c0, rfl⟩ := b.ok.2.1 c
    obtain ⟨c', hc', hO⟩ := he'.1 c0.1
    have hc'O : c' ∈ b.O := hO.1 c0.2
    rw [componentResidueFieldEquiv_algebraMap_r M s.σ.symm i i' hi'' c0 ⟨c', hc'O⟩ hc']
    congr 1
    apply residue_eq_pow_of_wm b hg hW
    have h1 := hs c'
    have h2 : s.σ (algebraMap Ω F c') = algebraMap Ω F c0.1 := by
      rw [← hc']; simp
    exact (algebraMap Ω F).injective (by rw [← h2]; exact h1.symm)
  refine ⟨i', (iterateFrobenius (M.Fb i') l m).comp θ.toRingHom, hi', fun x => ?_, fun c => ?_⟩
  · simp only [RingHom.comp_apply, iterateFrobenius_def, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [red_map_eq_componentResidueFieldEquiv M s.σ.symm i i' hi'' x]
  · simp only [RingHom.comp_apply, iterateFrobenius_def, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hθ, ← map_pow, ← pow_mul, ← pow_add, show m + m = 2 * m by ring]

end U5Ub2
end PadicSections.G.LocalCurveModels
