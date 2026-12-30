import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelCharts
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Branches
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Conjugation
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Isogenies
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Reindex
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Uniqueness

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {g h : ℕ}

namespace PowerQuotients
open Siegel Prym
variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m] [DecidableEq n]

def Spans (τ : Matrix m m ℂ) (σ : Matrix n n ℂ) : Prop :=
  ∀ a : n ⊕ n → ℂ, a ≠ 0 → ∃ (α : Matrix (n ⊕ n) (m ⊕ m) ℤ) (M : Matrix n m ℂ),
    α.map (Int.cast : ℤ → ℂ) * fromRows τ (1 : Matrix m m ℂ) = fromRows σ (1 : Matrix n n ℂ) * M ∧
      a ᵥ* α.map (Int.cast : ℤ → ℂ) ≠ 0

theorem Spans.trans {ρ : Matrix l l ℂ} {τ : Matrix m m ℂ} {σ : Matrix n n ℂ} (h : Spans ρ τ) (h' : Spans τ σ) :
    Spans ρ σ := fun a ha => by
  obtain ⟨α, M, e, hb⟩ := h' a ha
  obtain ⟨β, N, e', hc⟩ := h _ hb
  refine ⟨α * β, M * N, ?_⟩
  rw [show (α * β).map (Int.cast : ℤ → ℂ) = α.map (Int.cast : ℤ → ℂ) * β.map (Int.cast : ℤ → ℂ) from
    Matrix.map_mul (f := Int.castRingHom ℂ), Matrix.mul_assoc, e', ← Matrix.mul_assoc, e, ← vecMul_vecMul]
  exact ⟨Matrix.mul_assoc .., hc⟩

theorem Spans.isPowerQuotient {τ : Pt h} {σ : Pt g} (hs : Spans τ σ) : IsPowerQuotient τ σ := fun a ha => by
  obtain ⟨α, M, e, hb⟩ := hs a ha
  refine ⟨α.map Int.cast, ?_⟩
  rw [IsRationalHom, show (α.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ) = α.map Int.cast by ext; simp,
    Matrix.mul_assoc, omR, e]
  exact ⟨by simp [omL, fromCols_mul_fromRows], hb⟩

theorem spans_moebius {c : ℕ} {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hγ : HasMultiplier c γ) (hc : 0 < c) {τ : Matrix n n ℂ}
    (hτ : τ ∈ upperHalfSpace n) : Spans τ (moebius γ τ) := fun a ha => by
  refine ⟨γ, denom γ τ, ?_, fun h => ha (eq_zero_of_vecMul_eq_zero ?_ h)⟩
  · rw [fromRows_mul, moebius, nonsing_inv_mul_cancel_right _ _ (hγ.moebius_mem hc hτ).1]
    conv_lhs => rw [← fromBlocks_toBlocks (γ.map _)]
    simp [fromBlocks_mul_fromRows, denom]
  rw [← Int.cast_det, Int.cast_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv, h0⟩
  refine hv (funext fun i => ?_)
  have := hγ v (Pi.single i.swap 1)
  cases i <;> simpa [h0, pairing, Pi.single_apply, hc.ne'] using this

theorem spans_reindex (e : m ≃ n) (τ : Matrix m m ℂ) : Spans τ (reindex e e τ) := fun a ha => by
  refine ⟨(1 : Matrix _ _ ℤ).submatrix (e.sumCongr e).symm id, (1 : Matrix n n ℂ).submatrix id e, ?_,
    fun h => ha (funext fun i => ?_)⟩
  · ext (i | i) j <;> simp [mul_apply, one_apply, -fromRows_mul, ← e.symm_apply_eq (x := i)]
  · have := congrFun h ((e.sumCongr e).symm i)
    cases i <;> simpa [vecMul, dotProduct, one_apply] using this

theorem spans_e8Period (τ : Matrix n n ℂ) : Spans τ (e8Period τ) := fun a ha => by
  by_contra! hne
  have key (k : Fin 8) := hne (fromBlocks (of fun i j => if i.1 = j then e8 i.2 k else 0) 0 0
    (of fun i j => if i = (j, k) then 1 else 0)) (of fun i j => if i = (j, k) then 1 else 0) (by
      simp only [fromBlocks_map, fromBlocks_mul_fromRows, Matrix.mul_one]
      ext (i | i) j <;> simp [mul_apply, one_apply, e8Period_apply, mul_comm])
  refine ha (funext ?_)
  rintro (⟨i, k⟩ | ⟨i, k⟩)
  · refine congrFun (eq_zero_of_vecMul_eq_zero (v := fun k => a (.inl (i, k)))
      (det_ne_zero_of_right_inverse e8_mul_e8Inv) (funext fun k => ?_)) k
    simpa [vecMul, dotProduct, Fintype.sum_prod_type] using congrFun (key k) (.inl i)
  · simpa [vecMul, dotProduct] using congrFun (key k) (.inr i)

end PowerQuotients

open PowerQuotients Siegel Prym in
theorem isPowerQuotient_of_isPrymNull {p h' : ℕ} [Fact p.Prime] {F G : Type} [Field F] [Algebra ℂ F]
    [Rigidity.IsFunctionField ℂ F] [Group G] [Fintype G] [MulSemiringAction G F] [SMulCommClass G ℂ F]
    {Λ : Subgroup G} [Λ.Normal] {ϑ : (Fin h' × Fin 8 ⊕ Fin h' × Fin 8 → ℚ_[p]) → ℂ} (hϑ : IsPrymNull F p Λ ϑ)
    {τ : Pt h} (hτ : IsPrymPeriod F p Λ τ) (e : Fin h' × Fin 8 ≃ Fin g) {c : ℂ} (hc : c ≠ 0) {ψ σ u}
    (hσ : HasPeriod ψ (fun y => ϑ (y ∘ e.sumCongr e) / c) σ u) : IsPowerQuotient τ σ := by
  obtain ⟨τ', w, ν, κ, hτ', hw, hκ, rfl⟩ := hϑ
  obtain rfl : h = h' := by simpa using hτ.card_eq hτ'
  obtain ⟨k, γ, hγ, rfl⟩ := hτ.iff_moebius.1 hτ'
  obtain ⟨_, _, _, hb⟩ := hτ
  have hp := pow_pos (Fact.out : p.Prime).pos k
  have hm := (hγ.moebius_mem hp hb.mem).2.1
  have h₁ := (hasPeriod_e8Theta hm hw 1).reindex e
  obtain ⟨κ', hκ'⟩ := hσ.eq
  have hdet {ψ} {u : Mat g ℤ_[p]} (h : IsMarking ψ u) : IsUnit (u.map ((↑) : ℤ_[p] → ℚ_[p])).det :=
    (isUnit_iff_isUnit_det _).1 (h.choose_spec.1.isUnit.map PadicInt.Coe.ringHom.mapMatrix)
  have h0 : κ' ≠ 0 := by
    rintro rfl
    refine theta_ne_zero (p := p) h₁.mem (funext ((mulVec_surjective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (hdet h₁.marking))).forall.2 fun y => ?_))
    rw [← Siegel.act, theta_reindex, act_reindex]
    simpa [hκ, hc, e8Theta] using hκ' y
  obtain ⟨δ, hδ, -, rfl⟩ := uniqueness p _ _ h₁.mem σ hσ.mem _ (κ / c / κ')
    ((det_mul _ _).trans_ne ((hdet hσ.marking).mul (isUnit_nonsing_inv_det _ (hdet h₁.marking))).ne_zero)
    ((mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (hdet h₁.marking))).forall.2 fun y => by
      rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (hdet h₁.marking), ← Siegel.act, ← Siegel.act,
        theta_reindex, act_reindex, ← mul_right_inj' h0, ← hκ' y]
      simp only [Pi.smul_apply, smul_eq_mul, e8Theta]
      field_simp)
  exact ((((spans_moebius hγ hp hb.mem).trans (spans_e8Period _)).trans (spans_reindex e _)).trans
    (spans_moebius (c := 1) hδ.pairing_eq one_pos h₁.mem)).isPowerQuotient

theorem eventually_residual_ne_zero {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {O : Set E} (hO : IsOpen O) (hc : IsPreconnected O) {f : E → V} (hf : AnalyticOnNhd ℂ f O)
    {z : E} (hz : z ∈ O) (h0 : f z ≠ 0) : ∀ᶠ w in residual E, w ∈ O → f w ≠ 0 := by
  filter_upwards [coborder_mem_residual
    (hf.continuousOn.isOpen_inter_preimage hO (isOpen_ne (x := 0))).isLocallyClosed] with w hw hwO
  refine (coborder_inter_closure.le ⟨hw, mem_closure_iff_frequently.2 fun h => h0 ?_⟩).2
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hwO
    ((h.and (hO.eventually_mem hwO)).mono fun _ h => not_not.1 fun h' => h.1 ⟨h.2, h'⟩) hz

theorem isPowerQuotient_of_residual {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {O : Set E}
    (hO : IsOpen O) (hc : IsPreconnected O) {τ : E → Pt h} {σ : E → Pt g} (hτ : AnalyticOnNhd ℂ τ O)
    (hσ : AnalyticOnNhd ℂ σ O) (hres : ∀ᶠ z in residual E, z ∈ O → IsPowerQuotient (τ z) (σ z)) {z : E} (hz : z ∈ O) :
    IsPowerQuotient (τ z) (σ z) := by
  have : Countable (Matrix (SymplecticIndex g) (SymplecticIndex h) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have key (α) : ∀ᶠ w in residual E, w ∈ O → IsRationalHom (τ w) (σ w) α → IsRationalHom (τ z) (σ z) α := by
    by_cases hα : IsRationalHom (τ z) (σ z) α
    · exact .of_forall fun _ _ _ => hα
    refine (eventually_residual_ne_zero hO hc (f := fun w => omL (σ w) * α.map (Rat.cast : ℚ → ℂ) * omR (τ w))
      (fun w hw => analyticAt_mul (analyticAt_mul (analyticAt_matrix.2 ?_) analyticAt_const)
        (analyticAt_matrix.2 ?_)) hz hα).mono fun w h hw h' => (h hw h').elim
    · rintro i (j | j)
      exacts [analyticAt_const (v := (1 : Pt g) i j), (analyticAt_matrix.1 (hσ w hw) i j).neg]
    · rintro (i | i) j
      exacts [analyticAt_matrix.1 (hτ w hw) i j, analyticAt_const (v := (1 : Pt h) i j)]
  obtain ⟨w, hw, h1, h2⟩ := (dense_of_mem_residual (hres.and (eventually_countable_forall.2 key))).inter_open_nonempty
    O hO ⟨z, hz⟩
  exact fun a ha => (h1 hw a ha).imp fun α h => ⟨h2 α hw h.1, h.2⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke
