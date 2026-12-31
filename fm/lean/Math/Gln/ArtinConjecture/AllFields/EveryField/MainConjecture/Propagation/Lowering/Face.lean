import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.Representation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.Kunneth
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.ExpansionSums
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.OperatorCalculus (tens)
open _root_.ArtinAllFields.Pat.RankOne₂ (NullMapsInDegree comp_mem_null_of_right comp_mem_null_of_left)
open _root_.ArtinAllFields.EF.Sh.OperatorProjectors (HAt hm hr)
variable {p n n' N : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {A L : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] [Field L]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* A} (g : A →+* L) {j : ℤ}
open MonoidalCategory

variable (j) in
def homActionAddHom {Y Z : ArtinAllFields.OperatorCalculus.Cx A} (z : HAt g j Y) : (Y ⟶ Z) →+ HAt g j Z :=
  .mk' (hm g j · z) fun a b => congr($(((tens g).cx ⋙ HomologicalComplex.homologyFunctor _ _ j).map_add (f := a) (g := b)).hom z)

theorem homologyMap_eq_sum_of_expansion {Y : ArtinAllFields.OperatorCalculus.Cx A} {r} {f : Y ⟶ Y} {c : Fin r → L} {m : Fin r → (Y ⟶ Y)} (e : (hoAt g).map f = ∑ k, c k • (hoAt g).map (m k)) :
    hm g j f = ∑ k, c k • hm g j (m k) := by
  have key {Y : ArtinAllFields.OperatorCalculus.Cx L} (f : CategoryTheory.End Y) (m : Fin r → CategoryTheory.End Y) (e : ArtinAllFields.OperatorCalculus.Mod.clHom f = ∑ k, c k • ArtinAllFields.OperatorCalculus.Mod.clHom (m k)) :
      Sh.OperatorProjectors.hAlg j Y f = ∑ k, c k • Sh.OperatorProjectors.hAlg j Y (m k) := by
    simp only [← map_smul, ← map_sum] at e ⊢
    exact congrArg ModuleCat.Hom.hom ((ArtinAllFields.OperatorCalculus.Mod.cl_eq.1 e).some.homologyMap_eq j)
  exact key ((tens g).cx.map f) (fun k => (tens g).cx.map (m k)) e

variable (l : Pat.IsLim StageUltrafilter₃ x)
include l

theorem sums_eq {M V : ModuleCat.{0} L} (β : D.Ops n S R → M →ₗ[L] V) (add : ∀ T U, β (T + U) = β T + β U) (smul : ∀ (a : StageRingProduct R) T, β (a • T) = g (x a) • β T)
    (t : D.OperatorTensorSum n n' S R) {F₂ : D.Ops n' S R → M} {r r'} {c : Fin r → _} {c' : Fin r' → _} {m m'} (a : t.Expands (g.comp x) F₂ c m)
    (b : t.Expands (g.comp x) F₂ c' m') : ∑ k, β (t.comb (c k)) (m k) = ∑ k, β (t.comb (c' k)) (m' k) :=
  letI := Module.compHom M g
  letI := Module.compHom V g
  Num.OperatorTensorSum.Expands.sums' (M₂ := M) (V := V) (F₂ := F₂) (c := c) (m := m) l t a ⟨⟨fun T => ⟨(β T).toAddHom, fun a => (β T).map_smul (g a)⟩,
    fun T U => LinearMap.ext fun v => congr($(add T U) v)⟩, fun a T => LinearMap.ext fun v => congr($(smul a T) v)⟩ r' c' m' b

variable (y₁ : Datum n (StageRingProduct R) S) (y₂ : Datum n' (StageRingProduct R) S)

variable (x) in
def Acts {a b} {M : ModuleCat.{0} L} (cr : HAt g a (D.patchedFlagComplex x ⊥ y₁) →ₗ[L] HAt g b (D.patchedFlagComplex x ⊥ y₂) →ₗ[L] M) (f : M →ₗ[L] M) (t : D.OperatorTensorSum n n' S R) : Prop :=
  ∀ v w, t.Sums (g.comp x) (rep D x g b y₂ · w) (fun U u => cr (rep D x g a y₁ U v) u) (f (cr v w))

variable {y₁ y₂}

theorem face_cross {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {u} {res : Y ⟶ Y'} {op Bd e} (h : D.IsFaceOf x u res op (D.patchedOperatorEnd x ⊥ · y₁) (D.patchedOperatorEnd x ⊥ · y₂) Bd e) (un : IsUnit (p * g u))
    (f₁ : Formal ((tens g).cx.obj (D.patchedFlagComplex x ⊥ y₁))) (f₂ : Formal ((tens g).cx.obj (D.patchedFlagComplex x ⊥ y₂))) (j : ℤ) :
    ∃ cr : ∀ b, HAt g (deg D.K * (n * n') + j - b) (D.patchedFlagComplex x ⊥ y₁) →ₗ[L] HAt g b (D.patchedFlagComplex x ⊥ y₂) →ₗ[L] HAt g j (Limits.kernel res),
      (∀ f : Module.End L _, (∀ b v w, f (cr b v w) = 0) → f = 0) ∧ ∀ T t, Bd T t → ∀ b,
        Acts D x g y₁ y₂ (cr b) (hm g j (Classical.epsilon fun f => f ≫ Limits.kernel.ι res = Limits.kernel.ι res ≫ op T)) t := by
  obtain ⟨c, sp, nat⟩ := exists_cross g f₁ f₂ (deg D.K * (n * n')) j
  have su : Function.Surjective (hm g j e) := by
    obtain ⟨i, k⟩ := h.cone.isHomotopyEquivalence_coeff_map (tens g) (isUnit_of_mul_isUnit_right un)
    rw [hm, ← k]
    exact (i.toHomologyIso j).toLinearEquiv.surjective
  refine ⟨fun b => (c b).compr₂ (hm g j e), fun f z => LinearMap.ext (su.forall.2 (sp (LinearMap.ker (f ∘ₗ hm g j e)) z)), fun T t bd b v w r' c' m' ex' => ?_⟩
  obtain ⟨f, hf, r, a, s, ex, nl⟩ := h.bd L g un T t bd
  rw [(cancel_mono _).1 ((Classical.epsilon_spec (p := fun f => f ≫ Limits.kernel.ι res = Limits.kernel.ι res ≫ op T) ⟨f, hf⟩).trans hf.symm)]
  refine Eq.trans ?_ (sums_eq D g l (fun U => (c b).compr₂ (hm g j e) (rep D x g _ y₁ U v)) (fun _ _ => by simp only [map_add, LinearMap.add_apply])
    (fun _ _ => by simp only [rep_smul, map_smul, LinearMap.smul_apply]) t (c := a) (m := fun k => rep D x g b y₂ (t.pick (s k)) w)
    (fun s => by simpa only [hm_oop_eq_rep, LinearMap.sum_apply, LinearMap.smul_apply] using LinearMap.congr_fun (homologyMap_eq_sum_of_expansion g (ex s)) w) ex')
  have : homActionAddHom g j (c b v w) _ = 0 := LinearMap.congr_fun (hm_eq_zero_of_null g nl) (c b v w)
  rw [map_sub, sub_eq_zero, Functor.map_sum, Preadditive.sum_comp, map_sum] at this
  simpa only [homActionAddHom, AddMonoidHom.mk'_apply, Sh.OperatorProjectors.homologyMapAt_comp, nat, hm_oop_eq_rep, LinearMap.compr₂_apply] using this

theorem acts_hecke {z : Datum 1 (StageRingProduct R) S} (ok : z.Ok) {a b M cr f v k} (hv : v ∉ S.primes)
    (h : Acts (a := a) (b := b) (M := M) D x g y₁ z cr f ⟨fun _ => k + 1, D.hecke n S R v, fun a => D.hecke 1 S R v (k - a)⟩) (u w) :
    f (cr u w) = cr (rep D x g a y₁ (D.hecke n S R v k) u) w -
      if k = 0 then 0 else cr (rep D x g a y₁ (D.hecke n S R v (k - 1)) u) ((-rep D x g b z (D.hecke 1 S R v 1)) w) := by
  have comb (e : ℕ) : Num.OperatorTensorSum.comb ⟨fun _ => k + 1, D.hecke n S R v, fun a => D.hecke 1 S R v (k - a)⟩ (fun a _ => if k - a = e then 1 else 0) =
      if k < e then 0 else D.hecke n S R v (k - e) := funext fun i => by
    simp only [Num.OperatorTensorSum.comb, ite_smul, one_smul, zero_smul]
    split_ifs
    · exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)
    · rw [Finset.sum_eq_single_of_mem (k - e) (Finset.mem_range.2 (by omega)) fun _ m _ => if_neg (by have := Finset.mem_range.1 m; omega), if_pos (by omega)]
  rw [h u w 2 (fun e a _ => if k - a = e then 1 else 0) ![w, rep D x g b z (D.hecke 1 S R v 1) w] fun s => ?_]
  · simp only [comb]
    by_cases e : k = 0 <;> simp [e]
  let c (e : Fin 2) : StageRingProduct R := fun i => if k - s i = e then 1 else 0
  beta_reduce
  rw [rep_congr D g z l (T' := c 0 • 1 + c 1 • D.hecke 1 S R v 1) ((stOp_one D ok hv).mono fun i e => ?_), map_add, rep_smul, rep_smul, map_one, Fin.sum_univ_two]
  · rfl
  rw [RingHom.map_add, stOp_smul, stOp_smul, RingHom.map_one]
  change stOp D z i (D.hecke 1 S R v (k - s i)) = _
  simp only [c]
  rcases k - s i with _ | _ | m <;> simp [e.1, e.2]

end ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
