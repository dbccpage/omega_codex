import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.CocycleInBasis
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.ThetaIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.BlockTriangular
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

namespace Tm
open ArtinSoluble.L.Loc (subPole)
open ArtinSoluble.L.Op.ZetaOperatorConstruction (ex wt coe_wt ex_eq exists_rep cob_ex ex_zero)
variable {J J' A : Type} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype J'] [DecidableEq J'] [Nonempty J'] [AddCommGroup A] {𝔠 : ArtinSoluble.L.Op.Cut p}

theorem good_co {φ : (J → k) → A} (g : ∀ Z : Set J, Z ≠ ∅ → Good 𝔠 {co k Z} φ) : Good 𝔠 (co k '' {Z | Z ≠ ∅}) φ := by
  have g₀ := g _ Set.empty_ne_univ.symm
  refine ⟨g₀.1, g₀.2, Set.forall_mem_image.2 fun Z n => (g Z n).miss _ rfl, fun 𝒯 le => ?_⟩
  obtain ⟨𝒵, -, rfl⟩ := Set.subset_image_iff.1 le
  rw [show sInf (co k '' 𝒵) = sInf {co k (⋃₀ 𝒵)} by ext; simp; grind]
  by_cases e : ⋃₀ 𝒵 = ∅
  · rw [e, show sInf {co k (∅ : Set J)} = sInf ∅ by ext; simp]; exact g₀.kill _ (Set.empty_subset _)
  · exact (g _ e).kill _ le_rfl

theorem exists_apt_flag_eq_ex_axes (𝔰 : Stage Q K F) (B : Module.Basis (Idx F N) k (SquareMatrix₁₃ N K)) {φ} (h : ∀ T ≠ .univ, Good 𝔰.cut {.span k (B '' T)} φ) :
    Good 𝔰.cut (ArtinSoluble.L.Op.Ker.axes k _) (φ ∘ B.equivFun.symm) ∧
      ∃ g, apt (𝔰.flag φ) B = ex 𝔈 𝔰.cut (mx (cv F 𝔰.X) B) (𝔰.κ N) (axes k _ g) (φ ∘ B.equivFun.symm) := by
  have := nonempty_idx F N 𝔰.X
  have e (T) : (Submodule.span k (B '' T)).comap B.equivFun.symm.toLinearMap = co k Tᶜ := Submodule.ext (B.equivFun.surjective.forall.2 fun x => by
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, B.mem_span_image, Finsupp.support_subset_iff]; rfl)
  have gd := good_co (𝔠 := 𝔰.cut) (φ := φ ∘ B.equivFun.symm) fun Z n => by
    simpa only [Set.image_singleton, e, compl_compl] using (h Zᶜ (by simpa)).comp B.equivFun.symm
  obtain ⟨ρ, g, -, H⟩ := curveCocycle_basis 𝔰 B
  refine ⟨gd.mono le_rfl (Set.range_subset_iff.2 fun j => ⟨_, Set.singleton_ne_empty j, co_single j⟩), g, ?_⟩
  let v (T : Set (Idx F N)) : ArtinSoluble.L.Op.FramedVertex k _ := ⟨g, co k Tᶜ⟩
  have gt {t : List _} (n : ∀ T ∈ t, T ≠ Set.univ) : Good 𝔰.cut (ArtinSoluble.L.Op.subs ArtinSoluble.L.Op.FramedVertex.U (t.map v)) (φ ∘ B.equivFun.symm) := gd.mono le_rfl <| by
    rw [ArtinSoluble.L.Op.Ker.subs_map_eq_subs_comp]; exact Set.image_subset_iff.2 fun T m => ⟨Tᶜ, by simpa using n T m, rfl⟩
  have u := isUnit_matrixInBasis_coordVector F 𝔰.X B
  refine (cube_susp (fun T => ?_) fun t _ l n => ?_).trans ((cube_bary (c := fun t => ex 𝔈 𝔰.cut (mx (cv F 𝔰.X) B) (𝔰.κ N) (t.map v) (φ ∘ B.equivFun.symm))
    (fun t n => funext fun α => ?_) fun i t n m => funext (ex_zero (isK N 𝔰).1 u (gt n) ((isK N 𝔰).rel _ ?_))).trans ?_)
  · simp only [← B.span_eq, ← Set.image_univ, le_antisymm_iff, span_le_span, id]
  · rw [H]
    · simp only [List.map_map, comp_def, vx, map_one, one_mul, Submodule.map_equiv_eq_comap_symm, e, id, v]
    rw [show ArtinSoluble.L.Op.subs _ _ = ArtinSoluble.L.Op.subs (fun T => .span k (B '' T)) t by ext; simp [ArtinSoluble.L.Op.subs, -Prod.exists]]
    exact good_chain (h _ Set.empty_ne_univ) (l.imp (span_le_span B).2) fun T m _ => h T (n T m)
  · exact (ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ => Witt p) α) _ _).trans ((ArtinSoluble.Z.K.cob_map ..).symm.trans (cob_ex (isK N 𝔰) u (gt n) α) :)
  · rw [ArtinSoluble.L.Op.Ker.subs_map_eq_subs_comp]
    exact (Submodule.ne_bot_iff _).2 ⟨Pi.single i 1, Submodule.mem_sInf.2 (Set.forall_mem_image.2 fun T h => mem_co.2 fun j n => by
      simp [ne_of_mem_of_not_mem (m T h) n]), by simp⟩
  · simp only [List.map_ofFn, comp_def, v, compl_compl, co_single, axes, ArtinSoluble.L.Op.tup]

theorem exists_prods {ϕ : (J → k) → Witt p} (g : Good 𝔠 (ArtinSoluble.L.Op.Ker.axes k J) ϕ) : ∃ (I : Type) (_ : Fintype I) (ψ : I → J → k → ℤ) (r : I → Witt p),
    (∀ i j, Good 𝔠 (∅ : Set (Submodule k k)) (ψ i j)) ∧ ϕ = fun x => ∑ i, ((∏ j, ψ i j (x j) : ℤ) : Witt p) * r i := by
  obtain ⟨n, ψ, r, g, rfl⟩ := exists_rep g
  choose m f h e using fun i => (ArtinSoluble.L.Op.good_axes_iff _).1 (‹∀ i, Good 𝔠 _ (ψ i)› i)
  exact ⟨Σ i, Fin (m i), inferInstance, fun i => f i.1 i.2, (r ·.1), fun _ => h _ _, by simp only [e, Fintype.sum_sigma, Int.cast_sum, Finset.sum_mul]⟩

theorem ex_prods {μ κ} (h : Q.IsKernel (J := J) 𝔠 μ κ) {B} (u : IsUnit B) (g) {I : Type} [Fintype I] {ψ : I → J → k → ℤ}
    (gd : ∀ i j, Good 𝔠 (∅ : Set (Submodule k k)) (ψ i j)) (r : I → Witt p) (α) :
    ex 𝔈 𝔠 B κ (axes k J g) (fun x => ∑ i, ((∏ j, ψ i j (x j) : ℤ) : Witt p) * r i) α = ∑ i, wt 𝔈 B (fun β => ∏ j, μ (ψ i j) (subPole (fun _ => j) β)) α * r i := by
  rw [ex_eq h.1 u (ψ := fun i x => ∏ j, ψ i j (x j)) fun i => by rw [axes, ArtinSoluble.L.Op.Ker.subs_tup_eq_range]; exact ArtinSoluble.L.Op.Ker.good_prod (gd i)]
  exact Fintype.sum_congr _ _ fun i => congrArg (wt 𝔈 B · α * r i) (funext (h.prod _ _ (gd i)))

variable (p J J') in
def poleSum : Pole p (J ⊕ J') ≃ Pole p J × Pole p J' where
  toFun α := (subPole .inl α, subPole .inr α)
  invFun β := ⟨Sum.elim β.1.e β.2.e, Sum.rec β.1.pos β.2.pos⟩
  left_inv α := by simp [subPole]

theorem poleSum_apply (α) : poleSum p J J' α = (subPole .inl α, subPole .inr α) := rfl

theorem ex_tensor {s Ω μ κ κ' κ₂} (hμ : Q.IsEis s Ω μ) (h : Q.IsKernel (J := J) 𝔠 μ κ) (h' : Q.IsKernel (J := J') 𝔠 μ κ') (h₂ : Q.IsKernel (J := J ⊕ J') 𝔠 μ κ₂)
    {B B'} (u : IsUnit B) (u' : IsUnit B') {ι : Type} [Fintype ι] {ϕ : ι → (J → k) → Witt p} {ϕ' : ι → (J' → k) → Witt p}
    (gd : ∀ i, Good 𝔠 (ArtinSoluble.L.Op.Ker.axes k J) (ϕ i)) (gd' : ∀ i, Good 𝔠 (ArtinSoluble.L.Op.Ker.axes k J') (ϕ' i)) (g : ι → GL J k) (g' : ι → GL J' k) (α) :
    ex 𝔈 𝔠 (fromBlocks B 0 0 B') κ₂ (axes k _ 1) (fun x => ∑ i, ϕ i (x ∘ .inl) * ϕ' i (x ∘ .inr)) α =
      ∑ i, ex 𝔈 𝔠 B κ (axes k J (g i)) (ϕ i) (subPole .inl α) * ex 𝔈 𝔠 B' κ' (axes k J' (g' i)) (ϕ' i) (subPole .inr α) := by
  choose I _ ψ r gψ e using fun i => exists_prods (gd i)
  choose I' _ ψ' r' gψ' e' using fun i => exists_prods (gd' i)
  have u₂ : IsUnit (fromBlocks B 0 0 B') := isUnit_fromBlocks_zero₂₁.2 ⟨u, u'⟩
  have := ex_prods h₂ u₂ 1 (ψ := fun i : Σ i, I i × I' i => Sum.elim (ψ _ i.2.1) (ψ' _ i.2.2)) (fun _ => Sum.rec (gψ _ _) (gψ' _ _)) (fun i => r _ i.2.1 * r' _ i.2.2) α
  simp only [e, e', ex_prods h u _ (gψ _), ex_prods h' u' _ (gψ' _), Finset.sum_mul_sum, mul_mul_mul_comm _ (r _ _)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Fintype.prod_sum_type, Int.cast_mul] at this
  have key {μ : Pole p J → ℂ_[p]} {μ' : Pole p J' → ℂ_[p]} (w : ∀ α, μ α ∈ Witt p) (w' : ∀ α, μ' α ∈ Witt p) :
      wt 𝔈 (fromBlocks B 0 0 B') (fun β => μ (subPole .inl β) * μ' (subPole .inr β)) α = wt 𝔈 B μ (subPole .inl α) * wt 𝔈 B' μ' (subPole .inr α) := by
    have w₂ (β : Pole p (J ⊕ J')) := mul_mem (w (subPole .inl β)) (w' (subPole .inr β))
    rw [Subtype.ext_iff, Subring.coe_mul, coe_wt w u, coe_wt w' u', coe_wt w₂ u₂]
    refine ((ArtinSoluble.L.Op.Ker.hasSum_pair w _).mul_eq (ArtinSoluble.L.Op.Ker.hasSum_pair w' _) ((poleSum p J J').hasSum_iff.1
      ((ArtinSoluble.L.Op.Ker.hasSum_pair w₂ _).congr_fun fun β => ?_))).symm
    simp only [← 𝔈.coe_mat u, ← 𝔈.coe_mat u', ← 𝔈.coe_mat u₂, ArtinSoluble.L.Loc.LocalModelAction.mat_fromBlocks 𝔈 u u', MulMemClass.coe_mul, UniformSpace.Completion.coe_mul,
      Function.comp_apply, poleSum_apply]
    ring
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [Function.comp_apply, this]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => ?_
  rw [← key]
  · rfl
  all_goals exact fun β => Subring.prod_mem _ fun j _ => hμ.witt _ _

end ArtinAllFields.EF.Op.Tm
