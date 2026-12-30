import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.MapOfPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.AdmissibleFunctions.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
theorem isSemisimple_unit_of_conj_semisimple {C W : Type} [Field C] [IsAlgClosed C] [AddCommGroup W] [Module C W] [Module.Finite C W] [Nontrivial W] (z : (End C W)ˣ) {P : Polynomial C} (s : Squarefree P)
    (h : ∀ a, Polynomial.aeval (LinearMap.mulLeftRight C (z.1, z.inv)) P a = 0) : z.1.IsSemisimple := by
  obtain ⟨β, b⟩ := End.exists_eigenvalue (z.inv.dualMap : End C (Dual C W))
  obtain ⟨l, b⟩ := b.exists_hasEigenvector
  have e : ∀ w, l (z.inv w) = β * l w := LinearMap.congr_fun b.apply_eq_smul
  obtain ⟨u, u0⟩ : ∃ u, l u ≠ 0 := not_forall.1 fun o => b.2 (LinearMap.ext o)
  have β0 : β ≠ 0 := by
    rintro rfl
    exact u0 ((congrArg l (LinearMap.congr_fun z.inv_val u)).symm.trans ((e _).trans (zero_mul _)))
  refine (End.IsSemisimple_smul_iff β0).1 (End.isSemisimple_of_squarefree_aeval_eq_zero s (LinearMap.ext fun w => ?_))
  have := (map_aeval_of_intertwining₃ (LinearMap.smulRightₗ l) (N := β • z.1) (fun w => LinearMap.ext fun x => by
    change l x • β • z.1 w = z.1 (l (z.inv x) • w)
    rw [e, map_smul, mul_comm, mul_smul]) P w).trans (h _)
  exact (smul_eq_zero.1 (LinearMap.congr_fun this u)).resolve_left u0
variable {p : ℕ} [Fact p.Prime] {g n m : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O : OpenSubgroup X.F} {W : Type} [AddCommGroup W] [Module ℂ_[p] W]
  {ρ δ : X.F → End ℂ_[p] W} (e : End ℂ_[p] W ≃ₐ[ℂ_[p]] Matrix (Fin m) (Fin m) ℂ_[p])
theorem trace_eq_functionalOperator_first_order (cf : TracesAreFixed ζ) (r : IsAdmissibleRepresentation₂ O ρ) (a : IsAdmissibleFunction O fun y => (ρ y, δ y)) (d : ∀ x ∈ O, ∀ y ∈ O, δ (x * y) = δ x * ρ y + ρ x * δ y) :
    ∃ O' ≤ O, ∀ y ∈ O', (e (ρ y)).trace = FunctionalOperator ζ (fun y => (e (ρ y)).trace) y ∧ (e (δ y)).trace = FunctionalOperator ζ (fun y => (e (δ y)).trace) y := by
  have : Module.Finite ℂ_[p] (DualNumber ℂ_[p]) := inferInstanceAs (Module.Finite ℂ_[p] (ℂ_[p] × ℂ_[p]))
  let L : End ℂ_[p] W × End ℂ_[p] W →ₗ[ℂ_[p]] DualNumber (Matrix (Fin m) (Fin m) ℂ_[p]) := e.toLinearMap.prodMap e.toLinearMap
  have d1 : δ 1 = 0 := by simpa [r.2.1] using d 1 (one_mem _) 1 (one_mem _)
  obtain ⟨O', o, h⟩ := cf O (DualNumber ℂ_[p]) m (fun y => Matrix.dualNumberEquiv.symm (L (ρ y, δ y))) ⟨isAdmissibleFunction_map (Matrix.dualNumberEquiv.symm.toLinearMap ∘ₗ L) a,
    (congrArg _ (TrivSqZeroExt.ext (by change e (ρ 1) = 1; rw [r.2.1, map_one]) (by change e (δ 1) = 0; rw [d1, map_zero]))).trans (map_one _), fun x i y j =>
    (congrArg _ (TrivSqZeroExt.ext (by change e (ρ _) = e (ρ x) * e (ρ y); rw [r.2.2 x i y j, map_mul]) (by
      change e (δ _) = e (ρ x) * e (δ y) + e (δ x) * e (ρ y); rw [d x i y j, map_add, map_mul, map_mul, add_comm]))).trans (map_mul _ _ _)⟩
  refine ⟨O', o, fun y i => ⟨?_, ?_⟩⟩
  · have k : ∀ y, (TrivSqZeroExt.fstHom ℂ_[p] _ _).toLinearMap (Matrix.dualNumberEquiv.symm (L (ρ y, δ y))).trace = (e (ρ y)).trace := fun y => map_sum ..
    exact (k y).symm.trans ((h _ y i).trans (congrArg (FunctionalOperator ζ · y) (funext k)))
  · have k : ∀ y, TrivSqZeroExt.sndHom ℂ_[p] _ (Matrix.dualNumberEquiv.symm (L (ρ y, δ y))).trace = (e (δ y)).trace := fun y => map_sum ..
    exact (k y).symm.trans ((h _ y i).trans (congrArg (FunctionalOperator ζ · y) (funext k)))
def repMatrixHomOnOpen (h1 : ρ 1 = 1) (h : ∀ x ∈ O, ∀ y ∈ O, ρ (x * y) = ρ x * ρ y) : O.toSubgroup →* Matrix (Fin m) (Fin m) ℂ_[p] :=
  ⟨⟨fun y => e (ρ y), (congrArg e h1).trans (map_one e)⟩, fun x y => (congrArg e (h x x.2 y y.2)).trans (map_mul e _ _)⟩
omit e in
theorem span_range_comp_eq_top_of_surjective {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (f : End ℂ_[p] W →ₗ[ℂ_[p]] V) (s : Function.Surjective f) (h : Submodule.span ℂ_[p] (ρ '' O) = ⊤) :
    Submodule.span ℂ_[p] (Set.range fun y : O.toSubgroup => f (ρ y)) = ⊤ := by
  rw [← LinearMap.range_eq_top.2 s, ← Submodule.map_top, ← h, Submodule.map_span, Set.image_image, Set.image_eq_range]
  rfl
theorem v1_of (k3 : ProPGrothendieck.IR.J2.K3) (k4 : ProPGrothendieck.IR.J2.K4) (fa : ProPGrothendieck.IR.J2.CocycleFaithfulRestrictionLifting) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts) : ProPGrothendieck.IR.J2.V1 := by
  intro p _ g n X O p2 ζ W _ _ pz ρ cf ⟨_, r, sp⟩
  have := finite_of_module_finite_end r.1.1
  let e := LinearMap.toMatrixAlgEquiv (finBasis ℂ_[p] W)
  let t : Dual ℂ_[p] (End ℂ_[p] W) := Matrix.traceLinearMap _ _ _ ∘ₗ e.toLinearMap
  have K3 := fun O => k3 p g n X O p2 (End ℂ_[p] W) (End ℂ_[p] W) (End ℂ_[p] W)
  have rs : ∀ O' ≤ O, IsAdmissibleRepresentation₂ O' ρ := fun O' o => ⟨((K3 O ρ ρ).2 r.1).1 O' o, r.2.1, fun x i y j => r.2.2 x (o i) y (o j)⟩
  refine ⟨?_, fun z pr => ?_⟩
  · obtain ⟨-, ⟨ρ', tr⟩, -, ⟨P, P1, -, P2⟩, ml⟩ := k4 p g n X O p2 ζ _ pz ρ r.1
    have h1 : ρ' 1 = 1 := sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by
      rw [map_sub, sub_eq_zero, tr l 1 (one_mem _), Tr_const₂ (O := O) pz 1 l 1 (one_mem _)]
      exact congrArg ζ (funext fun a => congrArg l ((congrArg ρ (map_one _)).trans r.2.1)))
    have h2 : ∀ x ∈ O, ∀ y ∈ O, ρ' (x * y) = ρ' x * ρ' y := fun x i y j => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by
      rw [map_sub, sub_eq_zero, tr l _ (mul_mem i j)]
      refine .trans (point_congr_of_eventuallyEq pz (((eventually_action_mem_of_mem i).and (eventually_action_mem_of_mem j)).mono fun a o => ?_)) (ml _ _ (LinearMap.mul _ _) ρ ρ' ρ' l r.1 tr tr x i y j)
      exact congrArg l ((congrArg ρ (map_mul _ _ _)).trans (r.2.2 _ o.1 _ o.2)))
    obtain ⟨O', o, h⟩ := trace_eq_functionalOperator_first_order e cf r (δ := 0) (isAdmissibleFunction_map (LinearMap.inl ℂ_[p] (End ℂ_[p] W) (End ℂ_[p] W)) r.1 :) (by simp)
    obtain ⟨f, hf⟩ := equalTracesIntertwiner_holds _ _ _ (repMatrixHomOnOpen e r.2.1 (rs O' o).2.2) (repMatrixHomOnOpen e h1 fun x i y j => h2 x (o i) y (o j)) (span_range_comp_eq_top_of_surjective e.toLinearMap e.surjective (sp O' o))
      fun y => (h y y.2).1.trans (tr t y (o y.2)).symm
    let z : (End ℂ_[p] W)ˣ := Units.map e.symm.toMulEquiv.toMonoidHom f
    have tz : Tr ζ O' ρ fun y => z * ρ y * z.inv := fun l y i => .trans (congrArg l (by
      have : z * ρ y = ρ' y * z := e.injective (by
        rw [map_mul, map_mul, show e z = f from e.apply_symm_apply _]
        exact (hf f).2 ⟨1, (one_smul _ _).symm⟩ ⟨y, i⟩)
      simp only [this, mul_assoc, z.val_inv, mul_one])) (tr l y (o i))
    refine ⟨O', o, z, rs O' o, isSemisimple_unit_of_conj_semisimple z P1.squarefree (LinearMap.congr_fun (LinearMap.ext_on (sp O' o) (g := 0) ?_)), tz⟩
    have ae : ∀ (P : Polynomial ℂ_[p]) (l : Dual ℂ_[p] _), ∀ y ∈ O', Polynomial.aeval (FunctionalOperator ζ) P (l ∘ ρ) y = l (Polynomial.aeval (LinearMap.mulLeftRight ℂ_[p] (z.1, z.inv)) P (ρ y)) := fun P l => by
      induction P using Polynomial.induction_on with
      | C a => simp
      | add P Q a b => intro y i; simp only [map_add, LinearMap.add_apply, Pi.add_apply, a y i, b y i]
      | monomial k a b =>
        intro y i
        rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval (LinearMap.mulLeftRight _ _)), mul_comm, map_mul, Polynomial.aeval_X, Polynomial.aeval_X, End.mul_apply, functionalOperator_congr_on pz b y i]
        exact (tz (l ∘ₗ _) y i).symm
    rintro _ ⟨y, i, rfl⟩
    exact (forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => (ae P l y i).symm.trans (P2 l y (o i))
  refine ⟨((pk p g n X O p2 ζ W pz W ρ ρ r r).2 z z pr).1 pr, fun O₁ o c c' cy tr => ?_⟩
  replace pr := (((pk p g n X O p2 ζ W pz W ρ ρ r r).2 z z pr).2.2.1 O₁ o).1
  replace r := rs O₁ o
  obtain ⟨rh, ph⟩ := pk p g n X O₁ p2 ζ W pz W ρ ρ r r
  have cz := ((((pk p g n X O₁ p2 ζ _ pz _ _ _ rh rh).2 _ (hz z z) ((ph z z pr).1 pr)).2.1 c cy).1 c' tr).1
  have iv : ∀ y ∈ O₁, ρ y⁻¹ * ρ y = 1 := fun y i => by rw [← r.2.2 _ (inv_mem i) _ i, inv_mul_cancel, r.2.1]
  have lb : ∀ d : X.F → End ℂ_[p] W, IsAdmissibleCocycle O₁ (hm ρ ρ) d → ∀ x ∈ O₁, ∀ y ∈ O₁, d (x * y) * ρ (x * y) = d x * ρ x * ρ y + ρ x * (d y * ρ y) := fun d h x i y j => by
    rw [show d (x * y) = d x + ρ x * (d y * ρ x⁻¹) from h.2 x i y j, r.2.2 x i y j, add_mul, mul_assoc (ρ x), mul_assoc (d y), ← mul_assoc (ρ x⁻¹), iv x i, one_mul, mul_assoc]
  have cd : IsAdmissibleCocycle O₁ (hm ρ ρ) fun y => (hz z z).inv (c' y) - c y := ⟨isAdmissibleFunction_map (LinearMap.fst _ _ _ - LinearMap.snd _ _ _) (((K3 O₁ _ c).2 cz.1).2.2.2.2 cy.1).1, fun x i y j => by
    have := cz.2 x i y j
    beta_reduce at this ⊢
    rw [this, cy.2 x i y j, map_sub]; abel⟩
  obtain ⟨O₂, o₂, h⟩ := trace_eq_functionalOperator_first_order e cf r (δ := fun y => (c y : End _ W) * ρ y) (((K3 O₁ ρ _).2 r.1).2.2.2.2 ((((K3 O₁ c ρ).2 cy.1).2.2.2.2 r.1).2 (LinearMap.mul _ _))).1 (lb c cy)
  refine (fa p g n X O₁ p2 ζ _ pz _ _ _ rh rh).2.1 O₂ o₂ _ cd ?_
  obtain ⟨Z, hZ⟩ := b1_holds _ _ Unit _ (fun _ => repMatrixHomOnOpen e r.2.1 (rs O₂ (o₂.trans o)).2.2) (fun _ y => e (((hz z z).inv (c' y) - c y : End _ W) * ρ y))
    (span_range_comp_eq_top_of_surjective (LinearMap.pi fun _ => e.toLinearMap) (fun a => ⟨e.symm (a ()), funext fun _ => e.apply_symm_apply _⟩) (sp O₂ (o₂.trans o)))
    (fun _ x y => (congrArg e (lb _ cd x (o₂ x.2) y (o₂ y.2))).trans (by rw [map_add, map_mul, map_mul e (ρ x)]; rfl)) (fun y => by
      have a : (e (c y * ρ y)).trace = (e (c' y * (z * ρ y * z.inv))).trace := (h y y.2).2.trans
        ((k4 p g n X O₁ p2 ζ _ pz c cy.1).2.2.2.2 _ _ (LinearMap.mul _ (End ℂ_[p] W)) ρ c' _ t r.1 tr pr.2.2 y (o₂ y.2) y (o₂ y.2))
      rw [Fintype.sum_unique, sub_mul, map_sub, Matrix.trace_sub, a, ← mul_assoc, map_mul e _ z.inv, Matrix.trace_mul_comm, ← map_mul, sub_eq_zero]
      rfl) ()
  refine ⟨-e.symm Z, fun y i => ?_⟩
  have a : ((hz z z).inv (c' y) - c y : End _ W) * ρ y = e.symm Z * ρ y - ρ y * e.symm Z := e.injective ((hZ ⟨y, i⟩).trans (by simp only [map_sub, map_mul, e.apply_symm_apply]; rfl))
  have b := iv _ (inv_mem (o₂ i))
  rw [inv_inv] at b
  change ((hz z z).inv (c' y) - c y : End _ W) = ρ y * (-e.symm Z * ρ y⁻¹) - -e.symm Z
  rw [← mul_one (_ - c y), ← b, ← mul_assoc, a, sub_mul, mul_assoc, b]
  noncomm_ring
end ProPGrothendieck.IR.J2
