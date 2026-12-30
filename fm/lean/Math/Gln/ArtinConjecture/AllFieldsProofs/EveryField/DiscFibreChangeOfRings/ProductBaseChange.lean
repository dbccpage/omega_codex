import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOperators
open CategoryTheory ArtinAllFields.EF.Sh.PatchedBaseChange
open scoped Classical TensorProduct
section
variable {B B' B'' M M' M'' : Type} [CommRing B] [CommRing B'] [CommRing B''] {φ : B →+* B'} {ψ : B' →+* B''}
  [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B' M'] [AddCommGroup M''] [Module B'' M'']

theorem univ_surjective (hφ : Function.Surjective φ) {f : M →ₛₗ[φ] M'} (U : Univ f) : Function.Surjective f := by
  have : RingHomSurjective φ := ⟨hφ⟩
  exact fun v => U.mem (LinearMap.range f) (fun w => LinearMap.mem_range_self f w) v

theorem univ_ker (hφ : Function.Surjective φ) {f : M →ₛₗ[φ] M'} (U : Univ f) {v : M} (h : f v = 0) : v ∈ RingHom.ker φ • (⊤ : Submodule B M) := by
  let N := M ⧸ RingHom.ker φ • (⊤ : Submodule B M)
  let e := RingHom.quotientKerEquivOfSurjective hφ
  let _ : Module B' N := Module.compHom N e.symm.toRingHom
  let g : M →ₛₗ[φ] N :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        show _ = e.symm (φ r) • Submodule.Quotient.mk x
        rw [show e.symm (φ r) = Ideal.Quotient.mk (RingHom.ker φ) r from e.symm_apply_eq.2 rfl]
        rfl }
  obtain ⟨g', hg⟩ := U.lift g
  have := hg v
  rw [h, map_zero] at this
  exact (Submodule.Quotient.mk_eq_zero _).1 this.symm

theorem univ_comp [RingHomCompTriple φ ψ (ψ.comp φ)] {f : M →ₛₗ[φ] M'} {g : M' →ₛₗ[ψ] M''} (U : Univ f) (U' : Univ g) :
    Univ (g.comp f : M →ₛₗ[ψ.comp φ] M'') := by
  refine ⟨fun {N} _ _ h => ?_, fun {N} _ _ h h' k => ?_⟩
  · let _ := Module.compHom N ψ
    let h₀ : M →ₛₗ[φ] N := { toFun := h, map_add' := h.map_add, map_smul' := fun r x => h.map_smulₛₗ r x }
    obtain ⟨h₁, e₁⟩ := U.lift h₀
    let h₂ : M' →ₛₗ[ψ] N := { toFun := h₁, map_add' := h₁.map_add, map_smul' := fun r x => h₁.map_smul r x }
    obtain ⟨h₃, e₃⟩ := U'.lift h₂
    exact ⟨h₃, fun v => (e₃ (f v)).trans (e₁ v)⟩
  · let _ := Module.compHom N ψ
    let l (u : M'' →ₗ[B''] N) : M' →ₗ[B'] N := { toFun := fun x => u (g x), map_add' := by simp, map_smul' := fun r x => (congrArg u (g.map_smulₛₗ r x)).trans (u.map_smul (ψ r) (g x)) }
    exact U'.ext h h' fun x => U.ext (l h) (l h') k x
end

theorem exists_tens_all {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') : ∃ m : ∀ Y, SemilinearChainMap₂ φ Y ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y),
    (∀ Y n, Univ ((m Y).f n)) ∧ ∀ Y Z (t : Y ⟶ Z), (m Y).IsCommutingSemilinearSquare (m Z) t ((ArtinAllFields.OperatorCalculus.tens φ).cx.map t) := by
  let _ := φ.toAlgebra
  let f (Y : ArtinAllFields.OperatorCalculus.Cx B) (n) : Y.X n →ₛₗ[algebraMap B B'] TensorProduct B B' (Y.X n) := ⟨⟨(1 ⊗ₜ[B] ·), TensorProduct.tmul_add _⟩, by simp⟩
  exact ⟨fun Y => ⟨f Y, fun _ _ _ => rfl⟩, fun Y n => univ_of_tensor (f := f Y n) (.refl _ _) fun _ => rfl, fun _ _ _ _ _ => rfl⟩

variable {I : Type} {B B' : I → Type} [∀ i, CommRing (B i)] [∀ i, CommRing (B' i)] (φ : ∀ i, B i →+* B' i)

abbrev piMap : (∀ i, B i) →+* ∀ i, B' i := RingHom.pi fun i => (φ i).comp (Pi.evalRingHom _ i)

def BddKer : Prop := ∃ (s : ℕ) (c : Fin s → ∀ i, B i), (∀ k i, φ i (c k i) = 0) ∧ ∀ i a, φ i a = 0 → ∃ b : Fin s → B i, a = ∑ k, b k * c k i

variable {φ}

theorem univ_pi (hφ : ∀ i, Function.Surjective (φ i)) (bd : BddKer φ) {M M' : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (B i) (M i)]
    [∀ i, AddCommGroup (M' i)] [∀ i, Module (B' i) (M' i)] (f : ∀ i, M i →ₛₗ[φ i] M' i) (U : ∀ i, Univ (f i)) :
    ∃ g : (∀ i, M i) →ₛₗ[piMap φ] (∀ i, M' i), (∀ v i, g v i = f i (v i)) ∧ Univ g := by
  let g : (∀ i, M i) →ₛₗ[piMap φ] (∀ i, M' i) :=
    { toFun := fun v i => f i (v i), map_add' := fun _ _ => funext fun i => (f i).map_add _ _, map_smul' := fun _ _ => funext fun i => (f i).map_smulₛₗ _ _ }
  choose sec hsec using fun i => univ_surjective (hφ i) (U i)
  obtain ⟨s, c, hc, gen⟩ := bd
  refine ⟨g, fun _ _ => rfl, fun {N} _ _ h => ?_, fun {N} _ _ h h' k v => ?_⟩
  · have kill : ∀ v, g v = 0 → h v = 0 := fun v hv => by
      have ex : ∀ i, ∃ u : Fin s → M i, v i = ∑ k, c k i • u k := fun i => by
        have m := univ_ker (hφ i) (U i) (congrFun hv i)
        refine Submodule.smul_induction_on m (fun a ha x _ => ?_) fun x y hx hy => ?_
        · obtain ⟨b, rfl⟩ := gen i a ha
          exact ⟨fun k => b k • x, by rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]⟩
        · obtain ⟨⟨u, rfl⟩, u', rfl⟩ := And.intro hx hy
          exact ⟨u + u', by simp [smul_add, Finset.sum_add_distrib]⟩
      choose u hu using ex
      have e : v = ∑ k, c k • fun i => u i k := funext fun i => by rw [hu i, Finset.sum_apply]; rfl
      rw [e, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h.map_smulₛₗ, show piMap φ (c k) = 0 from funext (hc k), zero_smul]
    have wd : ∀ v v', g v = g v' → h v = h v' := fun v v' e => sub_eq_zero.1 (by rw [← map_sub]; exact kill _ (by rw [map_sub, e, sub_self]))
    have gs (w : ∀ i, M' i) : g (fun i => sec i (w i)) = w := funext fun i => hsec i (w i)
    refine ⟨{ toFun := fun w => h fun i => sec i (w i), map_add' := fun a b => ?_, map_smul' := fun r a => ?_ }, fun v => wd _ _ (gs (g v))⟩
    · rw [← map_add]; exact wd _ _ (by rw [map_add, gs, gs, gs])
    · choose r' hr using fun i => hφ i (r i)
      have e : piMap φ r' = r := funext hr
      rw [RingHom.id_apply, ← e, ← h.map_smulₛₗ]
      exact wd _ _ (by rw [g.map_smulₛₗ, gs, gs])
  · obtain ⟨w, rfl⟩ : ∃ w, g w = v := ⟨fun i => sec i (v i), funext fun i => hsec i (v i)⟩
    exact k w

theorem exists_patched (hφ : ∀ i, Function.Surjective (φ i)) (bd : BddKer φ) {A A' : Type} [CommRing A] [CommRing A'] (x : (∀ i, B i) →+* A)
    (x' : (∀ i, B' i) →+* A') (ψ : A →+* A') (e : ψ.comp x = x'.comp (piMap φ))
    {J : Type*} (Y : J → ∀ i, ArtinAllFields.OperatorCalculus.Cx (B i)) (Y' : J → ∀ i, ArtinAllFields.OperatorCalculus.Cx (B' i)) (m : ∀ j i, SemilinearChainMap₂ (φ i) (Y j i) (Y' j i)) (U : ∀ j i n, Univ ((m j i).f n)) :
    ∃ E : ∀ j, (ArtinAllFields.OperatorCalculus.tens ψ).cx.obj ((ArtinAllFields.OperatorCalculus.tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi (Y j))) ≅ (ArtinAllFields.OperatorCalculus.tens x').cx.obj (ArtinAllFields.OperatorCalculus.pi (Y' j)),
      ∀ j l (t : ArtinAllFields.OperatorCalculus.pi (Y j) ⟶ ArtinAllFields.OperatorCalculus.pi (Y l)) (t' : ArtinAllFields.OperatorCalculus.pi (Y' j) ⟶ ArtinAllFields.OperatorCalculus.pi (Y' l)),
        (∀ n v i, (t'.f n).hom (fun i => (m j i).f n (v i)) i = (m l i).f n ((t.f n).hom v i)) →
        (ArtinAllFields.OperatorCalculus.tens ψ).cx.map ((ArtinAllFields.OperatorCalculus.tens x).cx.map t) ≫ (E l).hom = (E j).hom ≫ (ArtinAllFields.OperatorCalculus.tens x').cx.map t' := by
  choose g hg Ug using fun j n => univ_pi hφ bd (fun i => (m j i).f n) fun i => U j i n
  let P (j) : SemilinearChainMap₂ (piMap φ) (ArtinAllFields.OperatorCalculus.pi (Y j)) (ArtinAllFields.OperatorCalculus.pi (Y' j)) := ⟨g j, fun a b v => funext fun i =>
    ((congrArg ((Y' j i).d a b).hom (hg j a v i)).trans ((m j i).d a b (v i))).trans (hg j b (((ArtinAllFields.OperatorCalculus.pi (Y j)).d a b).hom v) i).symm⟩
  obtain ⟨mq, Uq₀, sq⟩ := exists_tens_all x
  obtain ⟨mq', Uq'₀, sq'⟩ := exists_tens_all x'
  obtain ⟨ms, Us₀, ss⟩ := exists_tens_all ψ
  let q (j) := mq (ArtinAllFields.OperatorCalculus.pi (Y j))
  let q' (j) := mq' (ArtinAllFields.OperatorCalculus.pi (Y' j))
  let s (j) := ms ((ArtinAllFields.OperatorCalculus.tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi (Y j)))
  have Uq (j n) : Univ ((q j).f n) := Uq₀ _ n
  have Uq' (j n) : Univ ((q' j).f n) := Uq'₀ _ n
  have Us (j n) : Univ ((s j).f n) := Us₀ _ n
  have : RingHomCompTriple x ψ (ψ.comp x) := ⟨rfl⟩
  have : RingHomCompTriple (piMap φ) x' (ψ.comp x) := ⟨e.symm⟩
  let a (j n) := ((s j).f n).comp ((q j).f n)
  let b (j n) := ((q' j).f n).comp ((P j).f n)
  have Ua (j n) : Univ (a j n) := univ_comp (Uq j n) (Us j n)
  have Ub (j n) : Univ (b j n) := by
    have : RingHomCompTriple (piMap φ) x' (x'.comp (piMap φ)) := ⟨rfl⟩
    have h := univ_comp (φ := piMap φ) (ψ := x') (Ug j n) (Uq' j n)
    refine ⟨fun {N} _ _ k => ?_, fun {N} _ _ k k' c => h.ext k k' c⟩
    exact h.lift { toFun := k, map_add' := k.map_add, map_smul' := fun r v => (k.map_smulₛₗ r v).trans (congrArg (· • k v) (RingHom.congr_fun e r)) }
  choose F hF using fun j n => (Ua j n).lift (b j n)
  choose G hG using fun j n => (Ub j n).lift (a j n)
  have FG (j n v) : F j n (G j n v) = v := (Ub j n).ext (F j n ∘ₗ G j n) .id (fun w => by simp [hG, hF]) v
  have GF (j n v) : G j n (F j n v) = v := (Ua j n).ext (G j n ∘ₗ F j n) .id (fun w => by simp [hG, hF]) v
  let Ei (j n) : ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj ((ArtinAllFields.OperatorCalculus.tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi (Y j)))).X n ≅ ((ArtinAllFields.OperatorCalculus.tens x').cx.obj (ArtinAllFields.OperatorCalculus.pi (Y' j))).X n :=
    (LinearEquiv.ofLinearMap (F j n) (G j n) (LinearMap.ext (FG j n)) (LinearMap.ext (GF j n))).toModuleIso
  refine ⟨fun j => HomologicalComplex.Hom.isoOfComponents (Ei j) fun a b' _ => ModuleCat.hom_ext (LinearMap.ext ((Ua j a).ext _ _ fun v => ?_)),
    fun j l t t' c => HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext ((Ua j n).ext _ _ fun v => ?_))⟩
  · show (((ArtinAllFields.OperatorCalculus.tens x').cx.obj _).d a b').hom (F j a _) = F j b' ((((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj _).d a b').hom ((s j).f a ((q j).f a v)))
    rw [(s j).d, (q j).d, hF]
    exact (hF j b' _).trans (by simp only [b, LinearMap.comp_apply, (q' j).d, (P j).d]) |>.symm
  · show F l n ((((ArtinAllFields.OperatorCalculus.tens ψ).cx.map _).f n).hom ((s j).f n ((q j).f n v))) = (((ArtinAllFields.OperatorCalculus.tens x').cx.map t').f n).hom (F j n (a j n v))
    rw [ss _ _ _ n, sq _ _ t n]
    refine (hF l n _).trans (Eq.trans ?_ (congrArg _ (hF j n v)).symm)
    simp only [b, LinearMap.comp_apply]
    refine Eq.trans ?_ (sq' _ _ t' n _).symm
    refine congrArg _ (funext fun i => ?_)
    show g l n ((t.f n).hom v) i = (t'.f n).hom (g j n v) i
    exact (hg l n ((t.f n).hom v) i).trans ((c n v i).symm.trans (congrArg (fun w => (t'.f n).hom w i) (funext (hg j n v)).symm))

end ArtinAllFieldsProofs.DiscComplexOperators
end
