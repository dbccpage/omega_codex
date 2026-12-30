import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexCone
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open CategoryTheory MonoidalCategory Limits CochainComplex Sh _root_.ArtinAllFields.Cx

section
variable {ι κ : Type} {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞] (F : 𝒞 ⥤ 𝒞) [F.Additive]

def koszulMap₂ (Z : Kos ι 𝒞) : Kos ι 𝒞 := ⟨(onComplexes F).obj Z.C, fun a => (onComplexes F).map (Z.U a), fun a b => by simp only [← Functor.map_comp, Z.comm a b]⟩

variable {F}

def koszulNatTrans (τ : F ⟶ F) (Z : Kos ι 𝒞) : koszulMap₂ F Z ⟶ koszulMap₂ F Z := ⟨(τ.mapHomologicalComplex _).app _, fun _ => (τ.mapHomologicalComplex _).naturality _⟩

def koszulIso₂ {Z Z' : Kos ι 𝒞} (e : Z.C ≅ Z'.C) (h : ∀ a, Z.U a ≫ e.hom = e.hom ≫ Z'.U a) : Z ≅ Z' :=
  ⟨⟨e.hom, h⟩, ⟨e.inv, fun a => (CommSq.mk (h a)).vert_inv.w⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩

theorem exists_kmap_cones_iso (τ : κ → (F ⟶ F)) {Z Z' : Kos ι 𝒞} (t : κ → (Z' ⟶ Z')) (e : koszulMap₂ F Z ≅ Z') (h : ∀ T, koszulNatTrans (τ T) Z ≫ e.hom = e.hom ≫ t T) (l) :
    ∃ e : koszulMap₂ F ((Kos.cones l).obj Z) ≅ (Kos.cones l).obj Z', ∀ T, koszulNatTrans (τ T) _ ≫ e.hom = e.hom ≫ (Kos.cones l).map (t T) := by
  induction l with
  | nil => exact ⟨e, h⟩
  | cons k l ih =>
    obtain ⟨e, h⟩ := ih
    have (Z : Kos ι 𝒞) : ∃ s : koszulMap₂ F ((Kos.cone k).obj Z) ≅ (Kos.cone k).obj (koszulMap₂ F Z), ∀ τ, koszulNatTrans τ _ ≫ s.hom = s.hom ≫ (Kos.cone k).map (koszulNatTrans τ Z) :=
      let c := (AsCone.std (Z.U k)).map F
      ⟨koszulIso₂ c.iso fun a => ((AsCone.std_hom (Z.comm k a)).map F).iso ((koszulMap₂ F Z).comm k a), fun τ => Subtype.ext (AsCone.Hom.iso (c := c) (c' := c) (a := (koszulNatTrans τ Z).1) (b := (koszulNatTrans τ Z).1)
        ⟨(τ.mapHomologicalComplex _).naturality _, fun _ _ _ => τ.naturality _⟩ ((koszulNatTrans τ Z).2 k))⟩
    obtain ⟨s, hs⟩ := this ((Kos.cones l).obj Z)
    exact ⟨(s ≪≫ (Kos.cone k).mapIso e :), fun T => (((CommSq.mk (hs (τ T))).vert_comp ((CommSq.mk (h T)).map (Kos.cone k))).w :)⟩
end

variable {p N : ℕ} {K R ι : Type} [Field K] [NumberField K] [CommRing R] {T : Set (Pl K)} {V W Y : Rep.{0} R (GA K N)}

theorem isMod_sum (h : IsMod T V) (k : IsMod T W) {i : V ⟶ Y} {j : W ⟶ Y}
    (sp : ∃ a b, i ≫ a = 𝟙 _ ∧ j ≫ b = 𝟙 _ ∧ i ≫ b = 0 ∧ j ≫ a = 0 ∧ a ≫ i + b ≫ j = 𝟙 _) : IsMod T Y := by
  obtain ⟨a, b, h₁, h₂, h₃, h₄, h₅⟩ := sp
  replace h₁ (v) : a.hom (i.hom v) = v := congr($(h₁).hom v)
  replace h₂ (v) : b.hom (j.hom v) = v := congr($(h₂).hom v)
  replace h₃ (v) : b.hom (i.hom v) = 0 := congr($(h₃).hom v)
  replace h₄ (v) : a.hom (j.hom v) = 0 := congr($(h₄).hom v)
  replace h₅ (v) : i.hom (a.hom v) + j.hom (b.hom v) = v := congr($(h₅).hom v)
  have e (g v) : Y.ρ g v = i.hom (V.ρ g (a.hom v)) + j.hom (W.ρ g (b.hom v)) := by rw [Rep.hom_comm_apply, Rep.hom_comm_apply, ← map_add, h₅]
  have := h.free
  have := k.free
  refine ⟨fun v => ((h.1 (a.hom v)).and (k.1 (b.hom v))).mono fun g x => by rw [e, x.1, x.2, h₅], ?_, fun g => LinearMap.ext fun v => by rw [e, e, h.3, k.3]⟩
  exact .of_equiv (M := V × W) (R := R) (σ := .id R) (σ' := .id R) ⟨i.hom.toLinearMap.coprod j.hom.toLinearMap, fun v => (a.hom v, b.hom v), fun v => by simp [h₁, h₂, h₃, h₄], h₅⟩

theorem isMod_one (h : IsMod T V) (a) : IsMod T ((one.obj V).X a) := by
  obtain rfl | n := eq_or_ne a 0
  · exact h
  have z := (IsZero.iff_id_eq_zero _).1 (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 V a n)
  have : Subsingleton ((one.obj V).X a) := subsingleton_of_forall_eq 0 fun v => congr($(z).hom v)
  exact ⟨fun _ => .of_forall fun _ => Subsingleton.elim _ _, inferInstance, fun _ => Subsingleton.elim _ _⟩

theorem isMod_cones {Z : Kos ι (Rep.{0} R (GA K N))} (h : ∀ a, IsMod T (Z.C.X a)) (l a) : IsMod T (((Kos.cones l).obj Z).C.X a) := by
  induction l generalizing a with
  | nil => exact h a
  | cons k l ih => exact isMod_sum (ih _) (ih a) ((AsCone.std (((Kos.cones l).obj Z).U k)).split a _ rfl)

def left (f : V ⟶ V) (C : RepCochainComplex R (GA K N)) : (onComplexes (tensorLeft V)).obj C ⟶ (onComplexes (tensorLeft V)).obj C :=
  (NatTrans.mapHomologicalComplex ((tensoringLeft _).map f) _).app C

theorem exists_swap (V W : Rep.{0} R (GA K N)) : ∃ e : (onComplexes (tensorLeft V)).obj (one.obj W) ≅ (onComplexes (tensorRight W)).obj (one.obj V),
    ∀ (a : End ((onComplexes (tensorLeft V)).obj (one.obj W))) (b : End ((onComplexes (tensorRight W)).obj (one.obj V))), a.f 0 = b.f 0 → a ≫ e.hom = e.hom ≫ b := by
  have z (V : Rep.{0} R (GA K N)) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 V
  have l (a n) := (tensorLeft V).map_isZero (z W a n)
  have r (a n) := (tensorRight W).map_isZero (z V a n)
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun a => if n : a = 0 then eqToIso (by subst n; rfl) else (l a n).iso (r a n)) fun a b (h : a + 1 = b) => ?_,
    fun a b h => HomologicalComplex.hom_ext _ _ fun k => ?_⟩
  · by_cases n : a = 0
    exacts [(r b (by omega)).eq_of_tgt _ _, (l a n).eq_of_src _ _]
  · obtain rfl | n := eq_or_ne k 0
    exacts [h, (l k n).eq_of_src _ _]

theorem exists_tame [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] (y : Datum N (StageRingProduct R) S)
    (V : ∀ i : StageIndex₂, Rep.{0} (R i.1) (GA D.K N)) (i : StageIndex₂) : ∃ (C : _) (e : (onComplexes (tensorLeft (V i))).obj C ≅ (D.sharp y).obj (fun i => one.obj (V i)) i),
    (∀ T, IsMod T (D.chartMod y i) → ∀ a, IsMod T (C.X a)) ∧ ∀ f : ∀ i, V i ⟶ V i,
      left (f i) C ≫ e.hom = e.hom ≫ (D.sharp y).map (X := fun i => one.obj (V i)) (Y := fun i => one.obj (V i)) (fun i => one.map (f i)) i := by
  obtain ⟨e, h⟩ := exists_swap (V i) (D.chartMod y i)
  let Z : Kos (Tame S × Fin N) _ := ⟨one.obj (D.chartMod y i), fun a => one.map (D.symMod y i a - y.s a.1 a.2 i • 𝟙 _), fun a b => by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      show D.symMod y i a ≫ D.symMod y i b = D.symMod y i b ≫ D.symMod y i a from commOr_comm _ a b]
    module⟩
  let Φ := Kos.ofNat (D.symAt y i) (D.symAt_comm y i) fun a => y.s a.1 a.2 i
  have lin {W} (s : W ⟶ W) (r : R i.1) : (tensorLeft (V i)).map (s - r • 𝟙 _) = (tensorLeft (V i)).map s - r • 𝟙 _ := by
    rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]
  obtain ⟨e, k⟩ := exists_kmap_cones_iso (F := tensorLeft (V i)) (fun f : ∀ i, V i ⟶ V i => (tensoringLeft _).map (f i)) (Z := Z) (fun f => Φ.map (one.map (f i)))
    (koszulIso₂ e fun a => h _ _ (lin (D.symMod y i a) (y.s a.1 a.2 i))) (fun f => Subtype.ext (h _ _ rfl)) Finset.univ.toList
  exact ⟨kos.obj Z, ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.3, congrArg Subtype.val e.4⟩, fun T m => isMod_cones (Z := Z) (isMod_one m) _, fun f => congrArg Subtype.val (k f)⟩

end ArtinAllFields.EF.An.Core
