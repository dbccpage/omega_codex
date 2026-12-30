import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Main
import Gln.ForMathlib.Compatibility.Basic
namespace ArtinSoluble.C.Deep
open PadicHodge Filter
open scoped Nat
variable {p : ℕ} [Fact p.Prime] (z : P.Roots p) {H : Subgroup (Γ p)} {δ : Γ p → (Qp p)ˣ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_primitive (odd : p ≠ 2) (hH : IsOpen (H : Set (Γ p))) (hε : ∀ g ∈ H, ‖(epsL g : Qp p) - 1‖ < 1)
    (hδ : P.IsChar H δ) (pro : ∀ g ∈ H, ‖(δ g : Qp p) - 1‖ < 1) {s : ι → Γ p} (inj : ∀ i j, (s i)⁻¹ * s j ∈ H → i = j)
    {j : ι → ℕ} (hw : ∀ i, P.wt δ (s i) = -j i) {M : ℝ} (hM : 1 < M) :
    ∀ᶠ n in atTop, ∀ θ, IsCyc H n θ → ∃ (l : ι → ℂ_[p]) (c : ι → Γ p →₀ Qp p),
      (∀ i, ‖l i * (j i)!‖ / size p n (-j i) ∈ Set.Icc 1 M) ∧ (∀ i g, ‖c i g‖ ≤ 1) ∧ (∀ i, ∀ g ∈ (c i).support, g ∈ H) ∧
      (∀ i, ∀ h ∈ P.Z1 H (P.ofChar (δ * θ)), expStar z (δ * θ) (s i) h = l i * ((c i).sum fun g a => a * h g : Qp p)) ∧
      ∀ a : Qp p, ‖a‖ * M ≤ 1 → ∀ i, ∃ h ∈ P.Z1 H (P.ofChar (δ * θ)), (∀ g ∈ H, ‖h g‖ ≤ 1) ∧
        ∀ i', ((c i').sum fun g a => a * h g) = if i' = i then a else 0 := by
  obtain ⟨K, _, rfl⟩ : ∃ K : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup = H :=
    ⟨_, fin_fixed H hH, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩⟩
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) 1
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := Rec.exists_ab K odd ⟨⟨ζ, (InfiniteGalois.fixedField_fixingSubgroup K).le fun g => (fix_iff hζ g).2 (by
    rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, ← norm_algebraMap_padicInt₆, map_sub, ← cyclotomicCharacter_val_eq_algebraMap]; simpa using hε g g.2)⟩,
    IsPrimitiveRoot.coe_submonoidClass_iff.1 (by simpa using hζ)⟩
  obtain ⟨M₁, l1, lt⟩ := DeepTwist.exists_slack (Fintype.card ι) hM
  obtain ⟨M₀, l0, l01⟩ := exists_between (lt_min l1 hM)
  have M0 := one_pos.trans hM
  rw [one_mul] at lt
  filter_upwards [lower A z hδ pro inj hw ((div_lt_one M0).2 lt), eventually_all.2 fun i => upper z hH hδ (hw i) l0] with n low up θ cy
  obtain ⟨⟨χ, hχ⟩, h, hh, low⟩ := low θ cy
  have B (i) := bound_pos (p := p) n (j i)
  have key (i) : ∃ (l : ℂ_[p]) (L : Module.Dual (Qp p) (Γ p → Qp p)), M₀ * bound p n (j i) < ‖l‖ ∧ ‖l‖ ≤ min M₁ M * bound p n (j i) ∧
      ∀ h ∈ P.Z1 K.fixingSubgroup (P.ofChar (δ * θ)), expStar z (δ * θ) (s i) h = l * P.toPadicComplex₂ (L h) := by
    obtain ⟨L, Ω, Ω0, -, e⟩ := P.DeRhamPeriods₂.star_linear z hH (P.DeRhamPeriods₂.char_mul hδ cy.char) ((cy.wt hH).trans (hw i))
    have Ω0 := norm_pos_iff.2 Ω0
    have pos := mul_pos (mul_pos (one_pos.trans l0) (B i)) Ω0
    obtain ⟨q, -, a, b⟩ := exists_between_norm (p := p) pos (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right l01 (B i)) Ω0)
    refine ⟨P.toPadicComplex₂ q / Ω, q⁻¹ • L, ?_⟩
    rw [norm_div, P.norm_toCp_eq, lt_div_iff₀ Ω0, div_le_iff₀ Ω0]
    exact ⟨a, b, fun h m => by rw [e h m, div_mul_eq_mul_div, ← map_mul, LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (norm_pos_iff.1 (pos.trans a))]⟩
  choose l L lo hi e using key
  simp only [← div_le_iff₀ (B _), le_min_iff] at hi
  have le (i h) (m : IsIntegralCocycle K.fixingSubgroup (δ * θ) h) : ‖L i h‖ ≤ 1 := by
    have := (up i cy m).trans_lt (lo i)
    rw [e i h m.1, norm_mul, P.norm_toCp_eq] at this
    exact le_of_not_ge fun g => this.not_ge (le_mul_of_one_le_right (norm_nonneg _) g)
  choose c c1 c2 c3 using fun i => exists_chain A hχ (L i) (le i)
  refine ⟨l, c, fun i => ?_, c1, c2, fun i h m => by rw [c3 i h m]; exact e i h m, fun a ha i => ?_⟩
  · rw [norm_mul, ← div_div_eq_mul_div, ← bound_eq]; exact ⟨(l0.trans ((lt_div_iff₀ (B i)).2 (lo i))).le, (hi i).2⟩
  obtain ⟨v, hv, sol⟩ := exists_solution (.of fun i k => L i (h k)) (fun i k => le i _ (hh k)) (a := a) (by
    have := Matrix.det_mul_column l (P.toPadicComplex₂.mapMatrix (.of fun i k => L i (h k)))
    rw [← RingHom.map_det] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← e _ _ (hh _).1] at this
    rw [this, norm_mul, norm_prod, ← mul_assoc, ← Finset.prod_mul_distrib, P.norm_toCp_eq] at low
    simp only [inv_mul_eq_div] at low
    have := low.trans (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => div_nonneg (norm_nonneg _) (B i).le) fun i _ => (hi i).1) (norm_nonneg _))
    rw [Finset.prod_const, div_eq_mul_one_div] at this
    exact ((le_div_iff₀ M0).2 ha).trans (le_of_mul_le_mul_left this (pow_pos (one_pos.trans l1) _))) i
  have m := Submodule.sum_smul_mem _ (t := .univ) v fun k _ => (hh k).1
  refine ⟨_, m, fun g hg => ?_, fun i' => by rw [c3 _ _ m, ← sol]; simp [mul_comm]⟩
  rw [Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => (norm_mul_le_of_le (hv k) ((hh k).2 g hg)).trans_eq (one_mul _)

end ArtinSoluble.C.Deep
