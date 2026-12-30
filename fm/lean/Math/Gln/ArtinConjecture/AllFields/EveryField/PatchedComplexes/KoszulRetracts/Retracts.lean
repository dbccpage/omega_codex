import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
noncomputable section
namespace ArtinAllFields.EF.Sh.ScalarKoszulComplex
open CategoryTheory _root_.ArtinAllFields.OperatorCalculus IsLocalRing
open _root_.ArtinAllFields.OperatorCalculus.Mod (ho htpy_iff equiv_iff bd bd_f)
variable {A B κ : Type} [CommRing A] [CommRing B] {P Y Z : ArtinAllFields.OperatorCalculus.Cx A} {t : κ → (P ⟶ P)} {T : κ → (Y ⟶ Y)} {U : κ → (Z ⟶ Z)}

def Ret (t : κ → (P ⟶ P)) (T : κ → (Y ⟶ Y)) : Prop :=
  ∃ (ι : P ⟶ Y) (π : Y ⟶ P), Htpy (ι ≫ π) (𝟙 _) ∧ ∀ a, Htpy (t a ≫ ι) (ι ≫ T a) ∧ Htpy (T a ≫ π) (π ≫ t a)

theorem ret_iff : Ret t T ↔ ∃ (ι : (ho A).obj P ⟶ (ho A).obj Y) (π : (ho A).obj Y ⟶ (ho A).obj P), ι ≫ π = 𝟙 _ ∧
    ∀ a, (ho A).map (t a) ≫ ι = ι ≫ (ho A).map (T a) ∧ (ho A).map (T a) ≫ π = π ≫ (ho A).map (t a) := by
  simp only [Ret, htpy_iff, Functor.map_comp, CategoryTheory.Functor.map_id, ((ho A).map_surjective (X := P) (Y := Y)).exists, ((ho A).map_surjective (X := Y) (Y := P)).exists]

theorem Ret.trans (h : Ret t T) (k : Ret T U) : Ret t U := by
  obtain ⟨i, p, e, h⟩ := ret_iff.1 h
  obtain ⟨j, q, f, k⟩ := ret_iff.1 k
  exact ret_iff.2 ⟨i ≫ j, q ≫ p, by simp [reassoc_of% f, e], fun a => by simp [reassoc_of% (h a).1, (k a).1, reassoc_of% (k a).2, (h a).2]⟩

theorem ret_of_iso (e : (ho A).obj P ≅ (ho A).obj Y) (h : ∀ a, (ho A).map (t a) ≫ e.hom = e.hom ≫ (ho A).map (T a)) : Ret t T ∧ Ret T t :=
  have k (a) := (CommSq.vert_inv ⟨h a⟩).w
  ⟨ret_iff.2 ⟨_, _, e.hom_inv_id, fun a => ⟨h a, k a⟩⟩, ret_iff.2 ⟨_, _, e.inv_hom_id, fun a => ⟨k a, h a⟩⟩⟩

theorem retract_and_retract_of_homotopyEquivalence {f : P ⟶ Y} (e : IsHomotopyEquivalence f) (h : ∀ a, Htpy (t a ≫ f) (f ≫ T a)) : Ret t T ∧ Ret T t :=
  have := equiv_iff.1 e; ret_of_iso (asIso ((ho A).map f)) fun a => htpy_iff.1 (h a)

theorem ret_of_nat {𝒞 : Type*} [Category 𝒞] {Φ Ψ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A} (e : Φ ≅ Ψ) {V : 𝒞} (T : κ → (V ⟶ V)) : Ret (fun a => Φ.map (T a)) fun a => Ψ.map (T a) :=
  (retract_and_retract_of_homotopyEquivalence ⟨.ofIso (e.app V), rfl⟩ fun a => ⟨.ofEq (e.hom.naturality (T a))⟩).1

theorem ret_of_isog {φ : A →+* B} (C : Coeff φ) {ι : P ⟶ Y} {π : Y ⟶ P} {u : A} (un : IsUnit (φ u)) (e : Htpy (ι ≫ π) (u • 𝟙 _))
    (h : ∀ a, Htpy (t a ≫ ι) (ι ≫ T a) ∧ Htpy (T a ≫ π) (π ≫ t a)) : Ret (fun a => C.cx.map (t a)) fun a => C.cx.map (T a) := by
  have k {P Y : ArtinAllFields.OperatorCalculus.Cx A} {f g : P ⟶ Y} (h : Htpy f g) : (ho B).map (C.cx.map f) = (ho B).map (C.cx.map g) := htpy_iff.1 ⟨C.F.mapHomotopy h.some⟩
  have e := k e
  have h (a) := (h a).imp k k
  simp only [Functor.map_comp, C.coeffComplex_map_smul, Functor.map_smul, CategoryTheory.Functor.map_id] at e h
  obtain ⟨v, w⟩ := un.exists_left_inv
  exact ret_iff.2 ⟨(ho B).map (C.cx.map ι), v • (ho B).map (C.cx.map π), by rw [Linear.comp_smul, e, smul_smul, w, one_smul],
    fun a => ⟨(h a).1, by rw [Linear.comp_smul, Linear.smul_comp, (h a).2]⟩⟩

theorem Ret.map (h : Ret t T) {φ : A →+* B} (C : Coeff φ) : Ret (fun a => C.cx.map (t a)) fun a => C.cx.map (T a) :=
  let ⟨_, _, e, h⟩ := h; ret_of_isog C (isUnit_one.map φ) (by rwa [one_smul]) h

theorem sq_eq (a b : ∀ i j, Y.X i ⟶ Y.X j) (e : ∀ i, Y.X i ⟶ Y.X i)
    (h : ∀ i j k, i = j - 1 → k = j + 1 → e j = 𝟙 _ - a j i ≫ Y.d i j - Y.d j k ≫ b k j) (i) :
    ((𝟙 Y - bd b) ≫ (𝟙 Y - bd a)).f i = (𝟙 Y - bd b).f i ≫ e i ≫ (𝟙 Y - bd a).f i +
      (𝟙 Y - bd b).f i ≫ a i (i - 1) ≫ Y.d _ i ≫ e i + e i ≫ Y.d i (i + 1) ≫ b _ i ≫ (𝟙 Y - bd a).f i := by
  simp [h _ i _ rfl rfl, bd_f]; abel

theorem isHomotopyEquivalence_of_factor (η : Y ⟶ Z) (a b : ∀ i j, Y.X i ⟶ Y.X j) (a' b' : ∀ i j, Z.X i ⟶ Z.X j) (e : ∀ i, Z.X i ⟶ Y.X i)
    (ha : ∀ i j, η.f i ≫ a' i j = a i j ≫ η.f j) (hb : ∀ i j, η.f i ≫ b' i j = b i j ≫ η.f j)
    (h : ∀ i, η.f i ≫ e i = 𝟙 _ - a i (i - 1) ≫ Y.d _ i - Y.d i (i + 1) ≫ b _ i)
    (h' : ∀ i, e i ≫ η.f i = 𝟙 _ - a' i (i - 1) ≫ Z.d _ i - Z.d i (i + 1) ≫ b' _ i) : IsHomotopyEquivalence η := by
  have c {a a'} (ha : ∀ i j, η.f i ≫ (a' : ∀ i j, Z.X i ⟶ Z.X j) i j = (a : ∀ i j, Y.X i ⟶ Y.X j) i j ≫ η.f j) (i) :
      η.f i ≫ (𝟙 Z - bd a').f i = (𝟙 Y - bd a).f i ≫ η.f i := by simp [bd_f, ha, reassoc_of% ha]
  obtain ⟨v, v', o, o', k⟩ : ∃ (v : Y ⟶ Y) (v' : Z ⟶ Z), (ho A).map v = 𝟙 _ ∧ (ho A).map v' = 𝟙 _ ∧ ∀ i, ∃ w, η.f i ≫ w = v.f i ∧ w ≫ η.f i = v'.f i := by
    refine ⟨(𝟙 Y - bd b) ≫ (𝟙 Y - bd a), (𝟙 Z - bd b') ≫ (𝟙 Z - bd a'), by simp, by simp, fun i => ⟨(𝟙 Z - bd b').f i ≫ e i ≫ (𝟙 Y - bd a).f i +
      (𝟙 Z - bd b').f i ≫ a' i (i - 1) ≫ Z.d _ i ≫ e i + e i ≫ Y.d i (i + 1) ≫ b _ i ≫ (𝟙 Y - bd a).f i, ?_, ?_⟩⟩
    · rw [sq_eq a b (fun i => η.f i ≫ e i) (by rintro _ j _ rfl rfl; exact h j)]
      simp only [Preadditive.comp_add, Category.assoc, reassoc_of% c hb, reassoc_of% ha, η.comm_assoc]
    · rw [sq_eq a' b' (fun i => e i ≫ η.f i) (by rintro _ j _ rfl rfl; exact h' j)]
      simp only [Preadditive.add_comp, Category.assoc, c ha, reassoc_of% hb, η.comm_assoc]
  choose w l r using k
  let g : Z ⟶ Y := ⟨fun i => w i ≫ v.f i, fun i j _ => by
    rw [Category.assoc, v.comm, ← l, ← η.comm_assoc, reassoc_of% r, reassoc_of% r, v'.comm_assoc]⟩
  have x : η ≫ g = v ≫ v := HomologicalComplex.hom_ext _ _ fun i => (reassoc_of% l i) _
  have y : g ≫ η = v' ≫ v' := HomologicalComplex.hom_ext _ _ fun i => by simp [g, ← l, ← r]
  exact equiv_iff.2 ⟨(ho A).map g, by rw [← Functor.map_comp, x]; simp [o], by rw [← Functor.map_comp, y]; simp [o']⟩

theorem isHomotopyEquivalence_map_app_of_betti {φ : A →+* B} (C D : Coeff φ) (η : C.F ⟶ D.F) (iso : ∀ r, IsIso (η.app (.of A (Fin r → A)))) {u : A} {r} (h : Betti u Y r) (un : IsUnit (φ u)) :
    IsHomotopyEquivalence ((NatTrans.mapHomologicalComplex η _).app Y) := by
  choose k h using h
  choose a b s t e using fun i => Mod.rank_one Function.surjective_id (h i)
  choose v w using fun i => (un.pow (k i)).exists_left_inv
  simp only [Mod.Sm, (RingHom.injective_iff_ker_eq_bot (RingHom.id A)).1 Function.injective_id, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at e
  let α (i) : ∀ j, Y.X i ⟶ Y.X j := Pi.single (i - 1) (a i)
  let β (j) : ∀ i, Y.X i ⟶ Y.X j := Pi.single (j + 1) (b j)
  have key (C : Coeff φ) (i) : v i • C.F.map (s i ≫ t i) = 𝟙 _ - (v i • C.F.map (α i (i - 1))) ≫ C.F.map (Y.d _ i) - C.F.map (Y.d i (i + 1)) ≫ (v i • C.F.map (β i _)) := by
    rw [← e]; simp [α, β, C.smul, smul_sub, smul_smul, w]
  have n {M N} (c : B) (f : M ⟶ N) : η.app M ≫ (c • D.F.map f) = (c • C.F.map f) ≫ η.app N := by simp
  let g (i) := v i • (D.F.map (s i) ≫ inv (η.app _) ≫ C.F.map (t i))
  have l (i) : η.app _ ≫ g i = v i • C.F.map (s i ≫ t i) := by rw [Linear.comp_smul, ← η.naturality_assoc, IsIso.hom_inv_id_assoc, C.F.map_comp]
  have r (i) : g i ≫ η.app _ = v i • D.F.map (s i ≫ t i) := by simp [g]
  exact isHomotopyEquivalence_of_factor _ (fun i j => (v i • C.F.map (α i j) :)) (fun i j => (v j • C.F.map (β j i) :)) (fun i j => (v i • D.F.map (α i j) :)) (fun i j => (v j • D.F.map (β j i) :))
    g (fun _ _ => n ..) (fun _ _ => n ..) (fun i => (l i).trans (key C i)) fun i => (r i).trans (key D i)

theorem ret_compl [ArtinSoluble.CA.IsCNL A] (φ : A →+* B) {u : A} {r} (h : Betti u Y r) (un : IsUnit (φ u)) (T : κ → (Y ⟶ Y)) :
    Ret (fun a => (tens φ).cx.map ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal A)).cx.map (T a))) fun a => (tens φ).cx.map (T a) := by
  let o : 𝟭 _ ⟶ (ArtinAllFields.OperatorCalculus.compl (maximalIdeal A)).F := ⟨fun M => ModuleCat.ofHom (AdicCompletion.of (maximalIdeal A) M), fun _ _ _ => rfl⟩
  let η := Functor.whiskerRight o (tens φ).F
  refine (retract_and_retract_of_homotopyEquivalence (isHomotopyEquivalence_map_app_of_betti (tens φ) ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal A)).comp (tens φ)) η (fun r => ?_) h un)
    fun a => ⟨.ofEq ((NatTrans.mapHomologicalComplex η _).naturality (T a))⟩).2
  have : IsIso (o.app (.of A (Fin r → A))) := (ConcreteCategory.isIso_iff_bijective _).2 <|
    ((AdicCompletion.piEquivFin (maximalIdeal A) r).bijective.of_comp_iff' (AdicCompletion.of (maximalIdeal A) (Fin r → A))).1 <| by
      convert Function.Bijective.piMap fun _ : Fin r => AdicCompletion.of_bijective (maximalIdeal A) A
      funext x; exact (AdicCompletion.piEquivFin_apply ..).trans rfl
  exact (tens φ).F.map_isIso (o.app _)

end ArtinAllFields.EF.Sh.ScalarKoszulComplex
