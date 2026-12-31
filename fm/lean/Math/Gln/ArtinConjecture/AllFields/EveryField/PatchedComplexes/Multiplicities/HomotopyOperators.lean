import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
namespace ArtinAllFields.EF.Sh.HomotopyMultiplicities
open CategoryTheory Limits CochainComplex
variable {A B ι κ κ' : Type} [CommRing A] [CommRing B]

section
variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {X Y Z : 𝒞} {a : κ → (X ⟶ X)} {b : κ → (Y ⟶ Y)} {c : κ → (Z ⟶ Z)}
variable (a b) in
def Conj : Prop := ∃ e : X ≅ Y, Carries e.hom a b
theorem Conj.symm : Conj a b → Conj b a := fun ⟨e, h⟩ => ⟨e.symm, fun k => by simp [Iso.comp_inv_eq, h k]⟩
theorem Conj.trans : Conj a b → Conj b c → Conj a c := fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e ≪≫ e', fun k => by simp [reassoc_of% h k, h' k]⟩
theorem Conj.comp (h : Conj a b) (f : κ' → κ) : Conj (fun k => a (f k)) fun k => b (f k) := h.imp fun _ h _ => h _
theorem conj_of {f : X ⟶ Y} (h : Carries f a b) (Φ : 𝒞 ⥤ 𝒟) (i : IsIso (Φ.map f)) : Conj (fun k => Φ.map (a k)) fun k => Φ.map (b k) :=
  ⟨asIso (Φ.map f), fun k => by simp only [asIso_hom, ← Φ.map_comp, h k]⟩
theorem Conj.map (h : Conj a b) (Φ : 𝒞 ⥤ 𝒟) : Conj (fun k => Φ.map (a k)) fun k => Φ.map (b k) := h.elim fun _ h => conj_of h Φ inferInstance
theorem conj_nat {Φ Ψ : 𝒞 ⥤ 𝒟} (e : Φ ≅ Ψ) (a : κ → (X ⟶ X)) : Conj (fun k => Φ.map (a k)) fun k => Ψ.map (a k) :=
  ⟨e.app X, fun _ => e.hom.naturality _⟩
end

abbrev ho := HomotopyCategory.quotient (ModuleCat.{0} A) (.up ℤ)

variable {X Y Z : ArtinAllFields.OperatorCalculus.Cx A} {a : κ → (X ⟶ X)} {b : κ → (Y ⟶ Y)} {c : κ → (Z ⟶ Z)} (Φ : ModuleCat.{0} A ⥤ ModuleCat.{0} B) [Φ.Additive]

variable (a b) in
structure Like : Prop where out : Conj (fun k => ho.map (a k)) fun k => ho.map (b k)
theorem Conj.like (h : Conj a b) : Like a b := ⟨h.map _⟩
theorem Like.symm (h : Like a b) : Like b a := ⟨h.1.symm⟩
theorem Like.trans (h : Like a b) (k : Like b c) : Like a c := ⟨h.1.trans k.1⟩
theorem Like.comp (h : Like a b) (f : κ' → κ) : Like (fun k => a (f k)) fun k => b (f k) := ⟨h.1.comp f⟩
theorem Like.conj (h : Like a b) {𝒟 : Type*} [Category 𝒟] {Ψ : _ ⥤ 𝒟} {Θ} (e : ho ⋙ Ψ ≅ Θ) : Conj (fun k => Θ.map (a k)) fun k => Θ.map (b k) :=
  (conj_nat e a).symm.trans ((h.1.map Ψ).trans (conj_nat e b))
theorem Like.homology (h : Like a b) (i : ℤ) : Conj (fun k => HomologicalComplex.homologyMap (a k) i) fun k => HomologicalComplex.homologyMap (b k) i :=
  h.conj (HomotopyCategory.homologyFunctorFactors _ _ i)
theorem Like.map (h : Like a b) : Like (fun k => (onComplexes Φ).map (a k)) fun k => (onComplexes Φ).map (b k) := ⟨h.conj (Φ.mapHomotopyCategoryFactors _)⟩
theorem exists_like (e : HomotopyEquiv X Y) (b : κ → (Y ⟶ Y)) : ∃ a : κ → (X ⟶ X), Like a b :=
  have i := HomotopyCategory.isoOfHomotopyEquiv e
  ⟨fun k => ho.preimage (i.hom ≫ ho.map (b k) ≫ i.inv), ⟨i, fun k => by simp⟩⟩

variable {K K' : Kos ι (ModuleCat.{0} A)}

def koszulChangeOfCoefficients : Kos ι (ModuleCat.{0} A) ⥤ Kos ι (ModuleCat.{0} B) where
  obj K := ⟨(onComplexes Φ).obj K.C, fun a => (onComplexes Φ).map (K.U a), fun a b => by simp only [← Functor.map_comp, K.comm a b]⟩
  map f := ⟨(onComplexes Φ).map f.1, fun a => by simp only [← Functor.map_comp, f.2 a]⟩
  map_id _ := Subtype.ext ((onComplexes Φ).map_id _)
  map_comp _ _ := Subtype.ext ((onComplexes Φ).map_comp _ _)

set_option backward.isDefEq.respectTransparency false in
theorem cone_nat (u a : X ⟶ X) (h h') : (onComplexes Φ).map (mappingCone.map u u a a h) ≫ (mappingCone.mapHomologicalComplexIso u Φ).hom =
    (mappingCone.mapHomologicalComplexIso u Φ).hom ≫ mappingCone.map _ _ ((onComplexes Φ).map a) ((onComplexes Φ).map a) h' := by
  ext1 n
  have f : (mappingCone.map u u a a h).f n ≫ (mappingCone.fst u).1.v n (n + 1) rfl = (mappingCone.fst u).1.v n (n + 1) rfl ≫ a.f _ := by
    simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]
  have s : (mappingCone.map u u a a h).f n ≫ (mappingCone.snd u).v n n (add_zero _) = (mappingCone.snd u).v n n (add_zero _) ≫ a.f _ := by
    simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]
  simp only [mappingCone.mapHomologicalComplexIso, HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
    mappingCone.mapHomologicalComplexXIso, mappingCone.mapHomologicalComplexXIso'_hom, Preadditive.comp_add, Functor.mapHomologicalComplex_map_f]
  erw [← Φ.map_comp_assoc, ← Φ.map_comp_assoc, f, s]
  simp [mappingCone.map]

theorem conj_kos {t : κ → (K ⟶ K)} {t' : κ → (K' ⟶ K')} (e : K.C ≅ K'.C) (u : Carries e.hom K.U K'.U) (h : Carries e.hom (fun k => (t k).1) fun k => (t' k).1) :
    Conj t t' :=
  ⟨⟨⟨e.hom, u⟩, ⟨e.inv, fun k => by simp [Iso.comp_inv_eq, u k]⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩, fun k => Subtype.ext (h k)⟩

theorem cones_ind (P : ArtinAllFields.OperatorCalculus.Cx A → Prop) (h : P K.C) (s : ∀ X (f : X ⟶ X), P X → P (mappingCone f)) : ∀ l, P ((Kos.cones l).obj K).C
  | [] => h
  | _ :: l => s _ _ (cones_ind P h s l)
theorem betti_cones {u : A} (h : ∃ r, Betti u K.C r) (l) : ∃ r, Betti u ((Kos.cones l).obj K).C r :=
  cones_ind (fun X => ∃ r, Betti u X r) h (fun _ f ⟨_, h⟩ => ⟨_, h.cone h f⟩) l

variable [Fintype ι]

theorem kos_map (t : κ → (K ⟶ K)) : Conj (fun k => (onComplexes Φ).map (kos.map (t k))) fun k => kos.map ((koszulChangeOfCoefficients Φ).map (t k)) := by
  have s (i) {K : Kos ι (ModuleCat.{0} A)} (t : κ → (K ⟶ K)) :
      Conj (fun k => (koszulChangeOfCoefficients Φ).map ((Kos.cone i).map (t k))) fun k => (Kos.cone i).map ((koszulChangeOfCoefficients Φ).map (t k)) :=
    conj_kos (mappingCone.mapHomologicalComplexIso (K.U i) Φ) (fun j => cone_nat Φ _ _ (K.comm i j) (((koszulChangeOfCoefficients Φ).obj K).comm i j))
      fun k => cone_nat Φ _ _ ((t k).2 i) (((koszulChangeOfCoefficients Φ).map (t k)).2 i)
  have H (l) : Conj (fun k => (koszulChangeOfCoefficients Φ).map ((Kos.cones l).map (t k))) fun k => (Kos.cones l).map ((koszulChangeOfCoefficients Φ).map (t k)) := by
    induction l with
    | nil => exact conj_nat (.refl (koszulChangeOfCoefficients Φ)) t
    | cons i l h => exact (s i fun k => (Kos.cones l).map (t k)).trans (h.map (Kos.cone i))
  exact (H _).map ⟨Kos.C, Subtype.val, fun _ => rfl, fun _ _ => rfl⟩

theorem like_kos {t : κ → (K ⟶ K)} {t' : κ → (K' ⟶ K')} {f : K.C ⟶ K'.C} (e : IsHomotopyEquivalence f) (u : Carries f K.U K'.U)
    (h : Carries f (fun k => (t k).1) fun k => (t' k).1) : Like (fun k => kos.map (t k)) fun k => kos.map (t' k) := by
  let g : K ⟶ K' := ⟨f, u⟩
  have s {X Y : ArtinAllFields.OperatorCalculus.Cx A} (a b) (f : X ⟶ Y) (h) (i : IsIso (ho.map f)) : IsIso (ho.map (mappingCone.map a b f f h)) :=
    Pretriangulated.isIso₃_of_isIso₁₂ (ho.mapTriangle.map (mappingCone.triangleMap a b f f h))
      (HomotopyCategory.mappingCone_triangleh_distinguished a) (HomotopyCategory.mappingCone_triangleh_distinguished b) i i
  have H (l) : IsIso (ho.map ((Kos.cones l).map g).1) := by
    induction l with
    | nil => exact HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ f e
    | cons i l h => exact s _ _ _ (((Kos.cones l).map g).2 i) h
  exact ⟨conj_of (f := g) (fun k => Subtype.ext (h k)) (kos ⋙ ho) (H _)⟩

theorem perf_kos {u : A} (h : Perf u K.C) : Perf u (kos.obj K) :=
  cones_ind (Perf u) h (fun _ f ⟨r, h⟩ => ⟨r.equivMapDomain (Equiv.addRight 1).symm + r, h.cone h f⟩) _
theorem above_kos {b : ℤ} (h : ∀ i > b, Subsingleton (K.C.X i)) : ∀ i > b, Subsingleton ((kos.obj K).X i) :=
  cones_ind (fun X => ∀ i > b, Subsingleton (X.X i)) h (fun _ f h i l => by
    simp only [← ModuleCat.isZero_iff_subsingleton, mappingCone.isZero_X_iff] at h ⊢; exact ⟨h _ (by omega), h _ l⟩) _

variable (A ι κ) in
structure HeckeKoszulComplex where
  K : Kos ι (ModuleCat.{0} A)
  T : κ → (K ⟶ K)

namespace HeckeKoszulComplex
variable (Z Z' : HeckeKoszulComplex A ι κ) (s : ι → A)
omit [Fintype ι] in
theorem sub_comm {f : X ⟶ Y} {u u'} (h : u ≫ f = f ≫ u') (s : A) : (u - s • 𝟙 _) ≫ f = f ≫ (u' - s • 𝟙 _) := by simp [h]
def sub : Kos ι (ModuleCat.{0} A) := ⟨Z.K.C, fun a => Z.K.U a - s a • 𝟙 _, fun a b => sub_comm (sub_comm (Z.K.comm b a) _).symm _⟩
def operatorOnSub (k : κ) : Z.sub s ⟶ Z.sub s := ⟨(Z.T k).1, fun a => sub_comm ((Z.T k).2 a) _⟩
def op (k : κ) : kos.obj (Z.sub s) ⟶ kos.obj (Z.sub s) := kos.map (Z.operatorOnSub s k)
def map (f : A →+* B) : HeckeKoszulComplex B ι κ := ⟨_, fun k => (koszulChangeOfCoefficients (ArtinAllFields.OperatorCalculus.tens f).F).map (Z.T k)⟩

theorem like {f : Z.K.C ⟶ Z'.K.C} (e : IsHomotopyEquivalence f) (u : Carries f Z.K.U Z'.K.U) (h : Carries f (fun k => (Z.T k).1) fun k => (Z'.T k).1) :
    Like (Z.op s) (Z'.op s) := like_kos (t := Z.operatorOnSub s) (t' := Z'.operatorOnSub s) e (fun a => sub_comm (u a) _) h

omit [Fintype ι] in
theorem carries_refl {a b : κ → (X ⟶ X)} (h : ∀ k, a k = b k) : Carries (Iso.refl X).hom a b := fun k => by simp [h]

theorem op_map (f : A →+* B) : Conj (fun k => (ArtinAllFields.OperatorCalculus.tens f).cx.map (Z.op s k)) ((Z.map f).op (f ∘ s)) := by
  have e {X : ArtinAllFields.OperatorCalculus.Cx A} (u : X ⟶ X) (s : A) : (ArtinAllFields.OperatorCalculus.tens f).cx.map (u - s • 𝟙 _) = (ArtinAllFields.OperatorCalculus.tens f).cx.map u - f s • 𝟙 _ := by
    rw [Functor.map_sub, sub_right_inj]
    exact HomologicalComplex.hom_ext _ _ fun i => ((ArtinAllFields.OperatorCalculus.tens f).smul s (𝟙 _)).trans (congrArg _ (CategoryTheory.Functor.map_id ..))
  have : Conj (fun k => (koszulChangeOfCoefficients (ArtinAllFields.OperatorCalculus.tens f).F).map (Z.operatorOnSub s k)) ((Z.map f).operatorOnSub (f ∘ s)) :=
    conj_kos (.refl _) (carries_refl fun a => e (Z.K.U a) (s a)) (carries_refl fun _ => rfl)
  exact ((kos_map (ArtinAllFields.OperatorCalculus.tens f).F (Z.operatorOnSub s)).trans (this.map kos) :)
end HeckeKoszulComplex

end ArtinAllFields.EF.Sh.HomotopyMultiplicities
