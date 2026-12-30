import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.ZetaPairing
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.LeviKernels
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Kunneth
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.Lev
open Ch ArtinAllFields.Cx Lc Filter Function Topology
open Box (firstComponents secondComponents)
open Kron (IsTest IsDist)
attribute [-simp] Matrix.coe_units_inv
variable {p N n n' : ℕ} [Fact p.Prime] {K R W V ι ι' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] [Fintype ι] [Fintype ι']
  [NeZero n] [NeZero n'] {X : Side p K} {S S' : Set (Pl K)} {χ : Kˣ →* R} {σ : Submodule R (LA n n' K → W)} {A : Set (Pos K)} {V' : Type} [AddCommGroup V'] [Module R V']
  (μ : V →ₗ[R] V' →ₗ[R] W) {π₁ : Submodule R (GA K n → V)} {π₂ : Submodule R (GA K n' → V')} {la₁ la₂ : ι → (Af K)ˣ → R} {c₁ : Ker n n K R} {c₂ : Ker n' n' K R}
open scoped TensorProduct
set_option maxHeartbeats 800000

def bx : (Pt n n K → V) →ₗ[R] (Pt n' n' K → V') →ₗ[R] LA n n' K × LeviMatrix₃ n n' K → W := (Sh.Face.box μ).compr₂ (.funLeft R W Box.swap)

theorem boxProduct_apply (a b) (z : LA n n' K × _) : bx μ a b z = μ (a (firstComponents z)) (b (secondComponents z)) := rfl

theorem integ_prod {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [T2Space Y] [T2Space Y'] {O O'} {ν : Set Y → R} {ν' : Set Y' → R} (d : IsDist O ν)
    (d' : IsDist O' ν') {f g} (i : IsSch O f) (j : IsSch O' g) :
    (integ (fun U => integ ν fun y => ν' {y' | (y, y') ∈ U}) fun y : Y × Y' => μ (f y.1) (g y.2)) = μ (integ ν f) (integ ν' g) := by
  have D := (KernelFaces.isKer_prod d' O).bind d
  generalize e : (fun U : Set (Y × Y') => integ ν fun y => ν' {y' | (y, y') ∈ U}) = P at D
  have s {f g} (i : IsSch O f) (j : IsSch O' g) := isSchwartz_prod i j (μ · ·) (by simp) (by simp)
  have ind {Y V : Type} [TopologicalSpace Y] [T2Space Y] [AddCommGroup V] {O} {f : Y → V} (i : IsSch O f) (P : (Y → V) → Prop) (z : P fun _ => 0)
      (a : ∀ f g, IsSch O f → IsSch O g → P f → P g → P fun y => f y + g y) (t : ∀ (U : Set Y) x, IsTest O U → P fun y => if y ∈ U then x else 0) : P f :=
    (i.induction (P := fun f => IsSch O f ∧ P f) ⟨.zero, z⟩ (fun f g p q => ⟨p.1.add q.1, a f g p.1 q.1 p.2 q.2⟩) fun U _ k => ⟨.ite k _, t U _ k⟩).2
  let Q (f : Y → V) (g : Y' → V') := (integ P fun y => μ (f y.1) (g y.2)) = μ (integ ν f) (integ ν' g)
  refine ind i (Q · g) ?_ (fun _ _ a b => ?_) fun U x t => ind j (Q fun y => if y ∈ U then x else 0) ?_ (fun _ _ a b => ?_) fun U' x' _ => ?_
  · simp [Q, integ_zero D.empty, integ_zero d.empty]
  · simp +contextual [Q, integ_add d a b, integ_add D (s a j) (s b j)]
  · simp [Q, integ_zero D.empty, integ_zero d'.empty]
  · simp +contextual only [Q, map_add, integ_add d' a b, integ_add D (s (.ite t x) a) (s (.ite t x) b), implies_true]
  have k : P (U ×ˢ U') = ν U • ν' U' := by
    rw [← e, ← integ_ite d.empty]
    exact congrArg _ (funext fun y => by by_cases m : y ∈ U <;> simp [m, d'.empty])
  refine .trans (congrArg _ (funext fun y => ?_)) ((integ_ite D.empty (U ×ˢ U') (μ x x')).trans ?_)
  · by_cases m : y.1 ∈ U <;> by_cases m' : y.2 ∈ U' <;> simp [m, m']
  · rw [k, integ_ite d.empty, integ_ite d'.empty, LinearMap.map_smul₂, map_smul, smul_assoc]

variable (h₁ : (zetaSite n X S' χ).IsCocycle (dimX K n) c₁) (h₂ : (zetaSite n' X S' χ).IsCocycle (dimX K n') c₂) (hl : ∀ i, IsTwFn S' χ (la₁ i) ∧ IsTwFn S' χ (la₂ i))

include h₁ h₂ in
theorem push_boxProduct {𝒮 𝒮' a b} (i : a ∈ schwartzTensorOn (R := R) (invOn n S') 𝒮) (j : b ∈ schwartzTensorOn (R := R) (invOn n' S') 𝒮') (r) :
    push (prodKer c₁ c₂) r (bx μ a b) = aw (dimX K n') (fun t u => Sh.Face.box μ (Cx.push c₁ (t.map firstComponents) a) (Cx.push c₂ (u.map secondComponents) b)) r := funext fun m => by
  refine (integ_prod μ (h₁.dist _ trivial) (h₂.dist _ trivial) ((Tr.mem_testsOn_iff_isSch.1 i).1.comp (· m.1) rfl) ((Tr.mem_testsOn_iff_isSch.1 j).1.comp (· m.2) rfl)).trans ?_
  simp [aw, Cx.push, comp_def, leviPair, firstComponents, secondComponents]

include hl

theorem isTw_prod : IsTw S' χ fun x y => ∑ i, la₁ i x * la₂ i y := by
  simpa using IsTw.sum (S' := S') (χ := χ) (la := fun i x y => la₁ i x * la₂ i y) (fun i => .of
    (((hl i).1.smooth.comp_continuous continuous_fst).mul ((hl i).2.smooth.comp_continuous continuous_snd))
    (by simp [(hl i).1.princ, (hl i).2.princ, mul_assoc, mul_left_comm]) (by simp +contextual [(hl i).1.unram, (hl i).2.unram])) 1

theorem pair_box (ok : Ok R X S S' A) {f g} (i : f ∈ coef S (cong p K n) π₁) (j : g ∈ coef S (cong p K n') π₂) (ψ ψ') :
    pair X S' (fun x y => ∑ i, la₁ i x * la₂ i y) (Sh.Face.box μ f g) (Cx.End.box R R _ _ ψ ψ') = ∑ i, bx μ (Cx.ZetaPairing.pair X S' (la₁ i) f ψ) (Cx.ZetaPairing.pair X S' (la₂ i) g ψ') := by
  ext z
  obtain ⟨E, a⟩ := (Cx.ZetaPairing.eventually_atTop_car_of_mem_coef isLv_congruence_group ok.le ok.lev.finite i (z.1.1, z.2.1)).exists
  obtain ⟨E', b⟩ := (Cx.ZetaPairing.eventually_atTop_car_of_mem_coef isLv_congruence_group ok.le ok.lev.finite j (z.1.2, z.2.2)).exists
  have c (v) : Cx.ZetaPairing.KernelTermsIn S' (z.1.2, z.2.2) (fun y => μ v (g y)) E' := fun x n e => by simp [b x n e]
  simp only [Finset.sum_apply, boxProduct_apply, Cx.ZetaPairing.mulAt_apply, leviKer, Sh.Face.box_apply, firstComponents, secondComponents, a.zetaKernel_of_kernelTermsIn, b.zetaKernel_of_kernelTermsIn, (c _).zetaKernel_of_kernelTermsIn]
  rw [Cx.ZetaPairing.KernelTermsIn.zetaKernel_of_kernelTermsIn (E := E) X fun x n e => by simp [a x n e]]
  simp only [Finset.smul_sum, LinearMap.map_sum₂]
  rw [Finset.sum_comm (s := .univ)]; refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_mul, Finset.sum_smul, Finset.smul_sum, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Cx.End.box, LinearMap.mk₂_apply, pt, firstComponents, secondComponents, smul_eq_mul, map_smul, LinearMap.smul_apply, Pi.one_apply]; module

include h₁ h₂

theorem kunneth (ok : Ok R X S S' A) (pr : IsProd p S σ μ π₁ π₂) {f : LeviFamily n n' K} (hf : IsLFund X f) (eq : ∀ a, f [a] = CrossFund.cr (X.fund n n [a.1]) (X.fund n' n' [a.2]))
    {F : (lev X (lcoef p S σ) A).Ch →ₗ[R] (X.sys (coef S (cong p K n) π₁) A).Ch ⊗[R] (X.sys (coef S (cong p K n') π₂) ∅).Ch} (hom : IsHom 0 F)
    (of : ∀ r, ∀ f ∈ coef S (cong p K n) π₁, ∀ g ∈ coef S (cong p K n') π₂, F (Sys.of _ r (Sh.Face.box μ f g)) =
      ∑ k ∈ Finset.range r.length, Sys.of _ ((r.take (k + 1)).map Prod.fst) f ⊗ₜ Sys.of _ ((r.drop k).map Prod.snd) g) :
    Htpy R 0 (F ∘ leviZeta X S' _ _ f (prodKer c₁ c₂) fun x y => ∑ i, la₁ i x * la₂ i y)
      (⇑(∑ i, TensorProduct.map (X.zeta S' c₁ (la₁ i) (X.sys (coef S (cong p K n) π₁) A)) (X.zeta S' c₂ (la₂ i) (X.sys (coef S (cong p K n') π₂) ∅))) ∘ F) := by
  obtain ⟨e, he⟩ := pr
  have mem (f) (i : f ∈ coef S (cong p K n) π₁) (g) (j : g ∈ coef S (cong p K n') π₂) : Sh.Face.box μ f g ∈ lcoef p S σ := he ⟨f, i⟩ ⟨g, j⟩ ▸ (e _).2
  have zero {a b} (h : a = 0 ∨ b = 0) : μ a b = 0 := by rcases h with rfl | rfl <;> simp
  have b : Sys.IsCross (X.sys (coef S (cong p K n) π₁) A) (X.sys (coef S (cong p K n') π₂) ∅) (lev X (lcoef p S σ) A) id id (Sh.Face.box μ) :=
    ⟨X.valid_sys, X.valid_sys, valid, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => mem,
      fun r _ _ _ _ _ z => by rw [List.map_id]; exact mem_null.2 fun a i b j => zero (z.imp (· a i) (· b j))⟩
  have w : ArtinAllFields.Bd.LeviKunneth.IsAlexanderWhitneyProduct (Sh.Face.box μ) F := by
    refine ⟨b, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_antisymm (fun h m => ?_) (Submodule.span_le.2 fun _ ⟨f, i, g, j, e⟩ => e ▸ mem f i g j), hom,
      fun r f i g j => by rw [Cx.End.alexanderWhitney_eq_sum₂]; exact of r f i g j⟩
    obtain ⟨x, rfl⟩ : ∃ x, (e x).1 = h := (e.surjective ⟨h, m⟩).imp fun _ => congrArg Subtype.val
    clear m
    induction x with
    | zero => rw [e.map_zero]; exact zero_mem _
    | tmul f g => exact Submodule.subset_span ⟨f, f.2, g, g.2, he f g⟩
    | add _ _ a b => rw [e.map_add]; exact add_mem a b
  have even : Even (dimX K n) := (X.even_deg.mul_right n).mul_right n
  have z₁ (i) := OneFactor.data n ok.lev ok.nil (hl i).1 X
  have z₂ (i) := OneFactor.data n' ok.lev ok.nil (hl i).2 X
  have su : X.IsSupp S' ∅ := fun _ => False.elim
  have nl (s) : (lev X (lcoef p S σ) A).null s ≤ (lev X (lcoef p S σ) A).null (Cross.rect s) := fun k m a l => m a
    ⟨fun F sh => l.1 F (List.forall_mem_map.2 fun j r => sh _ (Cross.mem_rect.1 r).1), fun F sh => l.2 F (List.forall_mem_map.2 fun j r => sh _ (Cross.mem_rect.1 r).2)⟩
  have f₁ := OneFactor.isCocycle_zetaShape_correspondence (T := S) X S' χ π₁ A
  have f₂ := OneFactor.isCocycle_zetaShape_correspondence (T := S) X S' χ π₂ ∅
  have x : Sys.IsCross (X.shapeCorrespondence (X.zetaShape n S' S' χ) A (coef S (cong p K n) π₁)) (X.shapeCorrespondence (X.zetaShape n' S' S' χ) ∅ (coef S (cong p K n') π₂))
      (corr X S' χ (lcoef p S σ) A) Cross.mid Cross.mid (bx μ) := by
    have sm (r s : R) (a b) : μ (r • a) (s • b) = (r * s) • μ a b := by rw [LinearMap.map_smul₂, map_smul, mul_smul]
    refine ⟨f₁.1, f₂.1, leviTotalSystem_valid, fun _ _ => rfl, fun _ _ _ => funext fun _ => sm .., fun _ _ u i v j => ?_, fun r _ u i v j z y ⟨s₁, s₂⟩ => mem_null.2 fun a ha b hb => ?_⟩ <;>
      replace i := Tr.mem_testsOn_iff_isSch.1 i <;> replace j := Tr.mem_testsOn_iff_isSch.1 j
    · exact Tr.mem_testsOn_iff_isSch.2 ⟨(isSchwartz_prod i.1 j.1 (Sh.Face.box μ · ·) (LinearMap.map_zero₂ _) (fun _ => map_zero _) :), fun y => (mem _ (i.2 y.1) _ (j.2 y.2) :)⟩
    simp only [Side.shapeCorrespondence_null, List.map_map] at z s₁ s₂ ha hb
    exact zero (z.imp (fun z => by_contra fun ne => ne (z (a, y.1) ⟨ha, OneFactor.supp_le X ok.lev (i.1.3 fun e => ne (congrFun e a)) s₁⟩))
      fun z => by_contra fun ne => ne (z (b, y.2) ⟨hb, OneFactor.supp_le X ok.lev (j.1.3 fun e => ne (congrFun e b)) s₂⟩))
  have c := isCocycle (𝒮 := lcoef p S σ) (A := A) (prod_ker h₁ h₂)
  have P := isPairing (σ := σ) ok (isTw_prod hl)
  have H := CrossFund.htpy (leviAct X) _ (Cx.ZetaPairing.scal n X S') (Cx.ZetaPairing.scal n' X S') (X.isFund n n) (X.isFund n' n') even hf eq b (Cx.ZetaPairing.framed X) (Cx.ZetaPairing.framed X) framed P
    (fun _ _ => le_rfl) nl
  have k₁ := ZetaCoefficients.cocycle ok.lev h₁
  have k₂ := ZetaCoefficients.cocycle ok.lev h₂
  have B := w.cap (g := dimX K n) (g' := dimX K n') x (f₁.2 k₁) (f₂.2 k₂) c even (fun _ => rfl) (push_boxProduct μ h₁ h₂)
  have C := w.kunneth x (CrossFund.unitLift (Cx.ZetaPairing.scal n X S') (X.isFund n n) (Cx.ZetaPairing.framed X)) (CrossFund.unitLift (Cx.ZetaPairing.scal n' X S') (X.isFund n' n') (Cx.ZetaPairing.framed X)) even
    (fun i => OneFactor.isPairing _ (z₁ i) ok.le (isSupp ok)) (fun i => OneFactor.isPairing _ (z₂ i) ok.le su) P nl H B (c.isHom x.valid b.valid) (pair_box μ hl ok)
  rw [zeta_eq ok (isTw_prod hl) hf (prod_ker h₁ h₂), Finset.sum_congr rfl fun i _ => by rw [OneFactor.zeta_eq _ (z₁ i) ok.le (isSupp ok) k₁, OneFactor.zeta_eq _ (z₂ i) ok.le su k₂]]
  exact C

end ArtinAllFields.EF.Op.Bd.Lev
