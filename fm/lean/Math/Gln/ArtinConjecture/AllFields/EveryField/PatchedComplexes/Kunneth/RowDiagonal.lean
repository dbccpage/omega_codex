import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowPresentation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.PatchedKunneth.Row
open Ch Function _root_.ArtinAllFields.Cx
variable {R A : Type} [CommRing R] [CommRing A] {φ : R →+* A} {t : A}

section
open CategoryTheory
variable {M M' : ℤ → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] [∀ a, DifferentialGrading (M a)] [∀ a, AddCommGroup (M' a)] [∀ a, Module R (M' a)] [∀ a, DifferentialGrading (M' a)]
  {δ : ∀ a, M a →ₗ[R] M (a + 1)} {δ' : ∀ a, M' a →ₗ[R] M' (a + 1)} {L₀ L L' : Type} [AddCommGroup L₀] [Module R L₀] [DifferentialGrading L₀] [AddCommGroup L] [Module A L] [DifferentialGrading L]
  [AddCommGroup L'] [Module A L'] [DifferentialGrading L']

variable (φ t δ L) in
structure Diag where
  i : ∀ a, M a →ₛₗ[φ] L
  p : ∀ a, L →+ M a
  smul : ∀ a r y, p a (φ r • y) = r • p a y
  hi : ∀ a, IsHom 0 (i a)
  hp : ∀ a, IsHom 0 (p a)
  pi : ∀ a x, p a (i a x) = x
  iδ : ∀ a x, i _ (δ a x) = t • i a x
  pδ : ∀ a y, p _ (t • y) = δ a (p a y)

theorem exists_diag (h : IsDifferentialGraded R L₀) (k : IsDifferentialGraded A L) (j : ∀ a, M a →ₗ[R] L₀) (q : ∀ a, L₀ →ₗ[R] M a) (U : L₀ →ₗ[R] L₀) (m : L₀ →ₛₗ[φ] L) (bij : Bijective m)
    (hj : ∀ a, IsHom 0 (j a)) (hq : ∀ a, IsHom 0 (q a)) (hm : IsHom 0 m) (qj : ∀ a x, q a (j a x) = x) (ju : ∀ a x, j _ (δ a x) = U (j a x))
    (qu : ∀ a y, q _ (U y) = δ a (q a y)) (mU : ∀ y, m (U y) = t • m y) :
    ∃ Δ : Diag φ t δ L, (∀ a x, Δ.i a x = m (j a x)) ∧ ∀ a y, Δ.p a (m y) = q a y := by
  obtain ⟨p, e⟩ : ∃ p : ∀ a, L →+ M a, ∀ a y, p a (m y) = q a y :=
    let E := AddEquiv.ofBijective m bij
    ⟨fun a => (q a).toAddMonoidHom.comp E.symm.toAddMonoidHom, fun a y => congrArg (q a) (E.symm_apply_apply y)⟩
  refine ⟨⟨fun a => m.comp (j a), p, fun a r y => ?_, fun a => hm.comp (hj a), fun a => ⟨fun n y l => ?_, fun y => ?_⟩, by simp [e, qj], by simp [ju, mU],
    fun a y => ?_⟩, fun _ _ => rfl, e⟩ <;> obtain ⟨y, rfl⟩ := bij.2 y
  · rw [← map_smulₛₗ, e, e, map_smul]
  · rw [e]; exact (hq a).deg (mem_of_inj h k m hm.deg bij.1 l)
  · rw [hm.comm, e, e, (hq a).comm]
  · rw [← mU, e, e, qu]

namespace Diag
variable (Δ : Diag φ t δ L) (Δ' : Diag φ t δ' L') {s : Set ℤ} {o o' e : ℤ} {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {P : Pres s δ o Y} {P' : Pres s δ' o' Y'} {f g : ∀ a, M a → M' a}
  {F G : Y ⟶ Y'} {f' g' : L → L'}

@[simps] def cut (f : L →ₗ[A] L') (a) : M a →ₗ[R] M' a := ⟨⟨fun x => Δ'.p a (f (Δ.i a x)), by simp⟩, by simp [Δ'.smul]⟩

theorem cut_δ (f : L →ₗ[A] L') (a x) : Δ.cut Δ' f _ (δ a x) = δ' a (Δ.cut Δ' f a x) := by simp [Δ.iδ, Δ'.pδ]

theorem htpy (l : P.Lies P' f F) (l' : P.Lies P' g G) (H : Htpy A e f' g') (q : o' + e = o) (hf : ∀ a x, f a x = Δ'.p a (f' (Δ.i a x)))
    (hg : ∀ a x, g a x = Δ'.p a (g' (Δ.i a x))) : Nonempty (Homotopy F G) := by
  obtain ⟨h, dg, eq⟩ := H
  refine l.htpy l' (Δ.cut Δ' h) (fun a n x m => by simpa using (Δ'.hp a).deg (dg ((Δ.hi a).deg m))) q (Δ.cut_δ Δ' h) fun a x => ?_
  rw [hf, hg, ← map_sub, eq]
  simp [(Δ'.hp a).comm, (Δ.hi a).comm]

theorem equiv (l : P.Lies P' f F) (H : Ch.IsEquiv A e f') (q : o' + e = o) (hi : ∀ a x, f' (Δ.i a x) = Δ'.i a (f a x))
    (hp : ∀ a y, Δ'.p a (f' y) = f a (Δ.p a y)) : ∃ E : HomotopyEquiv Y Y', E.hom = F := by
  obtain ⟨g, hg, u, v⟩ := H.inv
  obtain ⟨G, l'⟩ := P'.exists_lies P (Δ'.cut Δ g) (fun a => (Δ.hp a).comp (hg.comp (Δ'.hi a))) (by omega) (Δ'.cut_δ Δ g)
  exact ⟨⟨F, G, (Δ.htpy Δ (l.comp l') P.lies_id u (add_zero _) (by simp [hi]) (by simp [Δ.pi])).some,
    (Δ'.htpy Δ' (l'.comp l) P'.lies_id v (add_zero _) (by simp [hp]) (by simp [Δ'.pi])).some⟩, rfl⟩

end Diag

theorem htpy_inv {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} (E : HomotopyEquiv Y Y') {f g} (h : Nonempty (Homotopy (f ≫ E.hom) (E.hom ≫ g))) : ArtinAllFields.OperatorCalculus.Htpy (E.inv ≫ f) (g ≫ E.inv) := by
  let e := HomotopyCategory.isoOfHomotopyEquiv E
  have : (HomotopyCategory.quotient _ _).map f ≫ e.hom = e.hom ≫ (HomotopyCategory.quotient _ _).map g := HomotopyCategory.eq_of_homotopy _ _ h.some
  refine ⟨HomotopyCategory.homotopyOfEq _ _ (?_ : e.inv ≫ (HomotopyCategory.quotient _ _).map f = (HomotopyCategory.quotient _ _).map g ≫ e.inv)⟩
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, this]
end

variable {Γ I Y W W₂ W₃ W' W₂' : Type} [Group Γ] [AddCommGroup W] [Module R W] [AddCommGroup W₂] [Module R W₂] [AddCommGroup W₃] [Module R W₃]
  [AddCommGroup W'] [Module A W'] [AddCommGroup W₂'] [Module A W₂'] {Ψ : Sys R Γ I (Y → W)} {Ψ₂ : Sys R Γ I (Y → W₂)} {Ψ₃ : Sys R Γ I (Y → W₃)} {Ψ' : Sys A Γ I (Y → W')}
  {u : W →ₗ[R] W₂} {w : W →ₛₗ[φ] W'}

theorem change_sq {v : W₂ →ₛₗ[φ] W'} {u' : W →ₗ[R] W₃} {v' : W₃ →ₛₗ[φ] W'} (a : IsChange u Ψ Ψ₂) (b : IsChange v Ψ₂ Ψ') (c : IsChange u' Ψ Ψ₃) (e : IsChange v' Ψ₃ Ψ')
    (h : ∀ x, v (u x) = t • v' (u' x)) (x) : change v Ψ₂ Ψ' (change u Ψ Ψ₂ x) = t • change v' Ψ₃ Ψ' (change u' Ψ Ψ₃ x) := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b, smul_add]
  | of s f m =>
    rw [a.of m, c.of m, b.of (a.sub s f m), e.of (c.sub s f m), ← (Ψ'.isCo_of.lin s).smul _ _ (e.sub s _ (c.sub s f m))]
    exact congrArg _ (funext fun _ => h _)

theorem isChange_id : IsChange (LinearMap.id (R := R)) Ψ Ψ := ⟨rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ => id⟩

theorem change_id : change (LinearMap.id (R := R)) Ψ Ψ = .id := Sys.hom_ext fun _ _ _ m => isChange_id.of m

theorem change_zero (a : IsChange (0 : W →ₗ[R] W₂) Ψ Ψ₂) : change (0 : W →ₗ[R] W₂) Ψ Ψ₂ = 0 := Sys.hom_ext fun _ _ _ m => (a.of m).trans Sys.of_zero

theorem isMap_change (a : IsChange u Ψ Ψ₂) : Ψ.IsMap Ψ₂ id id (u ∘ ·) :=
  ⟨fun _ _ => by rw [a.act]; rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => map_add u _ _, fun _ _ _ => funext fun _ => map_smul u _ _⟩, fun γ _ _ f _ => a.eqv γ f,
    fun s _ f m => by rw [List.map_id]; exact a.sub s f m, fun s _ f _ m => by rw [List.map_id]; exact a.null s f m⟩

theorem map_eq_change (a : IsChange u Ψ Ψ₂) : Ψ.map Ψ₂ id (u ∘ ·) = change u Ψ Ψ₂ :=
  Sys.hom_ext fun s _ f m => by rw [a.of m, (isMap_change a).map_of m, List.map_id]

theorem change_bij (a : IsChange w Ψ Ψ') (v : Ψ.Valid) (v' : Ψ'.Valid) (bij : Bijective w) (sub : ∀ s f, w ∘ f ∈ Ψ'.sub s → f ∈ Ψ.sub s)
    (null : ∀ s f, w ∘ f ∈ Ψ'.null s → f ∈ Ψ.null s) : Bijective (change w Ψ Ψ') := by
  obtain ⟨u, r, l⟩ : ∃ u : W' →+ W, (∀ f : Y → W', w ∘ u ∘ f = f) ∧ ∀ f : Y → W, u ∘ w ∘ f = f :=
    let e := AddEquiv.ofBijective w bij
    ⟨e.symm, fun _ => funext fun _ => e.apply_symm_apply _, fun _ => funext fun _ => e.symm_apply_apply _⟩
  have S {s f} (m : f ∈ Ψ'.sub s) := sub s (u ∘ f) (by rwa [r])
  obtain ⟨F, e⟩ := ExactFreeChains.exists_addHom v' (fun s f => Ψ.of s (u ∘ f)) (by simp)
    (fun s a m b m' => by rw [map_comp_add]; exact (Ψ.isCo_of.lin s).add _ (S m) _ (S m'))
    (fun s a m => Sys.of_null (null _ _ (by rwa [r]))) fun γ s f m => by rw [← v.of_act γ (S m), a.act, ← l (Ψ.ρ γ _), a.eqv, r]
  refine ⟨LeftInverse.injective (g := F) fun x => ?_, fun x => ?_⟩
  · induction x using Sys.Ch.ind with
    | of s f m => rw [a.of m, e _ _ (a.sub s f m), l]
    | add x y a b => simp only [map_add, a, b]
  · induction x using Sys.Ch.ind with
    | of s f m => exact ⟨_, (a.of (S m)).trans (by rw [r])⟩
    | add x y a b => obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro a b; exact ⟨x + y, map_add _ _ _⟩

theorem isHom_tensor [DifferentialGrading W] [DifferentialGrading W₂] [DifferentialGrading W'] [DifferentialGrading W₂'] (h : IsDifferentialGraded R W) (k : IsDifferentialGraded R W₂) (h' : IsDifferentialGraded A W') (k' : IsDifferentialGraded A W₂') {v : W₂ →ₛₗ[φ] W₂'} (a : IsHom 0 w)
    (b : IsHom 0 v) : IsHom 0 (TensorProduct.map w v) := by
  refine ⟨fun n z m => KunnethModels.X_le h k ((DifferentialGrading.X (n + 0)).comap (TensorProduct.map w v).toAddMonoidHom)
    (fun i j e x u y v => KunnethModels.tmul_mem (a.deg u) (b.deg v) (by omega)) m, KunnethModels.ind₂ h k (fun i j x u y _ => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  rw [TensorProduct.map_tmul, d_tmul h k u, d_tmul h' k' (n := i) (a.deg u), map_add, map_zsmul, a.comm, b.comm]; rfl

theorem tensor_bij [Algebra R A] {w : W →ₛₗ[algebraMap R A] W'} {v : W₂ →ₛₗ[algebraMap R A] W₂'} (bij : Bijective w) (E : A ⊗[R] W₂ ≃ₗ[A] W₂')
    (e : ∀ y, E (1 ⊗ₜ y) = v y) : Bijective (TensorProduct.map w v) ∧ Bijective (TensorProduct.map v w) := by
  let _ := Module.compHom W' (algebraMap R A)
  have : IsScalarTower R A W' := .of_compHom ..
  let w' : W ≃ₗ[R] W' := .ofBijective (⟨⟨w, map_add w⟩, w.map_smulₛₗ⟩ : W →ₗ[R] W') bij
  have : Bijective (TensorProduct.map w v) := by
    convert ((E.lTensor W').bijective.comp (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A W' W₂).symm.bijective).comp (w'.rTensor W₂).bijective
    exact funext fun z => z.inductionOn (fun x y => by simp [e]; rfl) (by simp +contextual)
  refine ⟨this, ?_⟩
  convert ((TensorProduct.comm A W' W₂').bijective.comp this).comp (TensorProduct.comm R W₂ W).bijective
  exact funext fun z => z.inductionOn (by simp) (by simp +contextual)

end ArtinAllFields.EF.Sh.PatchedKunneth.Row
