import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.Main
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

open Tm

theorem Const.zsmul {s} {D : Dual F (a + b)} {D'} (h : Const s D D') (n : ℤ) : Const s (n • D) fun β => n * D' β := fun t t' H => by
  simp only [Pi.smul_apply]
  simp only [zsmul_eq_mul, Subring.coe_mul, mul_assoc, tsum_mul_left, h t t' H]

namespace Tm
variable (K M : Type) {L L' : Type} [Field K] [NumberField K] [Algebra k K] [AddCommGroup M] [Fintype L] [Fintype L'] (o : L ≃ L')

variable (k a b) in
theorem cycle_equiv : ∃ u : ℤˣ, ∀ (c : List (MatrixSiteVertex k K (a + b)) → M) n e, cycle c n e = u • cycle c n (e ∘ o.symm) :=
  (cube_equiv ((Equiv.refl (Dir K a b)).sumCongr o)).imp fun u h c n e => by
    rw [cycle, h]; simp only [cycle, Set.image_comp, Equiv.image_eq_preimage_symm]; rfl

variable (k N) in
theorem exists_sign_apt_comp_equiv : ∃ u : ℤˣ, ∀ (c : List (MatrixSiteVertex k K N) → M) e, apt c e = u • apt c (e ∘ o.symm) := (cube_equiv o).imp fun u h c e => by
  rw [apt, h]; simp only [apt, Set.image_comp, Equiv.image_eq_preimage_symm]; rfl

variable {K}

theorem inner_equiv (e : L' → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) : inner k (e ∘ o) ⊆ inner k e := fun _ ⟨T, a, b, c⟩ =>
  ⟨o '' T, by simpa, by simpa [Equiv.image_eq_preimage_symm], by rw [c, Set.image_comp]⟩

theorem prod_symm {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] (e : Module.Basis L k V) (e' : Module.Basis L' k V') (x) :
    (e.prod e').equivFun.symm x = (e.equivFun.symm (x ∘ .inl), e'.equivFun.symm (x ∘ .inr)) := by ext <;> simp [Prod.fst_sum, Prod.snd_sum]

end Tm

namespace Stage
variable (𝔰 : Stage Q K F)

theorem exists_const {L : Type} [Fintype L] (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) {φ : SquareMatrix₁₃ (a + b) K → Witt p} (g : ∀ U ∈ inner k e, Good 𝔰.cut {U} φ) :
    ∀ᶠ n in big p, ∃ D', Const 𝔰.s (cycle (𝔰.opened φ) n e) D' := by
  have := nontrivial_idx a b 𝔰
  obtain ⟨κ, hκ⟩ := 𝔰.eis.exists_kernel (J := Idx F a ⊕ Idx F b) 𝔰.cut
  obtain ⟨ε, H⟩ := Tm.main 𝔰 hκ
  have o := e.indexEquiv ((𝔰.basis a).prod (𝔰.basis b))
  obtain ⟨u, eq⟩ := cycle_equiv k a b K (Dual F (a + b)) o
  filter_upwards [H (e.reindex o) φ fun U m => g U (inner_equiv o.symm _ (e.coe_reindex o ▸ m))] with n h
  rw [eq, ← e.coe_reindex]
  exact ⟨_, h.zsmul u⟩

theorem const_prod : ∃ c : (Witt p)ˣ, ∀ (a b : ℕ) [NeZero a] [NeZero b], ∃ u : ℤˣ,
    ∀ (e₁ : Module.Basis (Fin (dimX K a)) k (SquareMatrix₁₃ a K)) (e₂ : Module.Basis (Fin (dimX K b)) k (SquareMatrix₁₃ b K)) (φ : SquareMatrix₁₃ (a + b) K → Witt p),
    (∀ U ∈ inner k (e₁.prod e₂), Good 𝔰.cut {U} φ) → ∀ᶠ n in big p, ∀ (ι : Type) [Fintype ι] (φ₁ : ι → SquareMatrix₁₃ a K → Witt p) (φ₂ : ι → SquareMatrix₁₃ b K → Witt p),
    (∀ i, ∀ T ≠ .univ, Good 𝔰.cut {.span k (e₁ '' T)} (φ₁ i)) → (∀ i, ∀ T ≠ .univ, Good 𝔰.cut {.span k (e₂ '' T)} (φ₂ i)) →
    (∀ l, ratTerm p n φ l = ∑ i, φ₁ i l.1 * φ₂ i l.2) →
    Const 𝔰.s (cycle (𝔰.opened φ) n (e₁.prod e₂)) fun β => (u : ℤ) * c.val ^ (a * b) * ∑ i, apt (𝔰.flag (φ₁ i)) e₁ β.1 * apt (𝔰.flag (φ₂ i)) e₂ β.2 := by
  refine ⟨1, fun a b _ _ => ?_⟩
  have := nonempty_idx F a 𝔰.X
  have := nonempty_idx F b 𝔰.X
  obtain ⟨κ, hκ⟩ := 𝔰.eis.exists_kernel (J := Idx F a ⊕ Idx F b) 𝔰.cut
  obtain ⟨ε, H⟩ := Tm.main 𝔰 hκ
  have o₁ := (Fintype.equivFinOfCardEq (𝔰.card_idx a)).symm
  have o₂ := (Fintype.equivFinOfCardEq (𝔰.card_idx b)).symm
  obtain ⟨u, eq⟩ := cycle_equiv k a b K (Dual F (a + b)) (o₁.sumCongr o₂)
  obtain ⟨u₁, eq₁⟩ := exists_sign_apt_comp_equiv k a K (Dual F a) o₁
  obtain ⟨u₂, eq₂⟩ := exists_sign_apt_comp_equiv k b K (Dual F b) o₂
  obtain ⟨w, rfl⟩ := mul_right_surjective (u₁ * u₂) u
  refine ⟨w * ε, fun e₁ e₂ φ g => ?_⟩
  have e : ⇑((e₁.reindex o₁).prod (e₂.reindex o₂)) = e₁.prod e₂ ∘ (o₁.sumCongr o₂).symm := funext (by simp)
  filter_upwards [H ((e₁.reindex o₁).prod (e₂.reindex o₂)) φ fun U m => g U (inner_equiv _ _ (e ▸ m))] with n h ι _ φ₁ φ₂ g₁ g₂ sum
  have re {N} {L : Type} {e : Module.Basis L k (SquareMatrix₁₃ N K)} (o : L ≃ Idx F N) {φ : SquareMatrix₁₃ N K → Witt p} (h : ∀ T ≠ .univ, Good 𝔰.cut {.span k (e '' T)} φ) :
      ∀ T ≠ .univ, Good 𝔰.cut {.span k (e.reindex o '' T)} φ := fun T n => by
    rw [e.coe_reindex, Set.image_comp]; exact h _ (by simpa [Equiv.image_eq_preimage_symm])
  choose a₁ γ₁ h₁ using fun i => exists_apt_flag_eq_ex_axes 𝔰 _ (re o₁ (g₁ i))
  choose a₂ γ₂ h₂ using fun i => exists_apt_flag_eq_ex_axes 𝔰 _ (re o₂ (g₂ i))
  rw [eq, ← e]
  refine (congrArg (Const 𝔰.s _) (funext ((poleSum p _ _).surjective.forall.2 fun α => ?_))).mp (h.zsmul (w * (u₁ * u₂) : ℤˣ))
  have t := ex_tensor 𝔰.eis (isK a 𝔰) (isK b 𝔰) hκ (isUnit_matrixInBasis_coordVector F 𝔰.X (e₁.reindex o₁)) (isUnit_matrixInBasis_coordVector F 𝔰.X (e₂.reindex o₂)) a₁ a₂ γ₁ γ₂ α
  simp only [← h₁, ← h₂, Function.comp_apply] at t
  rw [Equiv.symm_apply_apply, chart2, matrixInBasis_prod_eq_fromBlocks, comp_def]
  simp only [sum, prod_symm, t]
  simp only [eq₁, eq₂, poleSum_apply, Module.Basis.coe_reindex, Pi.smul_apply, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => by simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Units.val_one, Int.cast_mul]; ring

end ArtinAllFields.EF.Op.Stage
