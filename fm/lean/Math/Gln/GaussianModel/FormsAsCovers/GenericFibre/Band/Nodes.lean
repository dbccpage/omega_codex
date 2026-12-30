import Gln.GaussianModel.FormsAsCovers.GenericFibre.Band.RegularModuleImage
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound Rational Functor
open NullSerreQuotient (Q)
open GrMod (mapCoefficientsFunctor)
open scoped NNReal

variable {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {J : Type} [Fintype J] (d : J → G) {C C' K S : Type*} [Category C] [Abelian C]
  [Category C'] [Abelian C'] [Category K] [Abelian K] [SemiLength K] {w : ℕ → ℝ≥0} {μ : ℝ}

theorem isIso_desc_image {X : C} {p q : X ⟶ X} (sum : p + q = 𝟙 X) (idem : p ≫ p = p) : IsIso (biprod.desc (image.ι p) (image.ι q)) := by
  obtain rfl := eq_sub_of_add_eq' sum
  refine ⟨biprod.lift (factorThruImage _) (factorThruImage _), ?_, by simp⟩
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> rw [← cancel_epi (factorThruImage _), ← cancel_mono (image.ι _)] <;> simp [idem]

theorem len_rows [Length C] (X : Modules 𝒜 d C) : len X = ∑ a, len ((Modules.row 𝒜 d C a).obj X) := rfl

theorem row_map [Length C] (a : J) {X Y : GrMod 𝒜 C} (f : X ⟶ Y) : (Modules.row 𝒜 d C a).map ((toModules 𝒜 d C).map f) = f.app (d a) := NullSerreQuotient.lift_map ..

theorem map_map [Length C] [Length C'] (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1] {X Y : GrMod 𝒜 C}
    (f : X ⟶ Y) : (Modules.map 𝒜 d T).map ((toModules 𝒜 d C).map f) = (toModules 𝒜 d C').map ((mapCoefficientsFunctor 𝒜 T).map f) := NullSerreQuotient.lift_map ..

theorem row_comm [Length C] [Length C'] (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1] (a : J)
    {X Y : Modules 𝒜 d C} (f : X ⟶ Y) : (Modules.row 𝒜 d C' a).map ((Modules.map 𝒜 d T).map f) = T.map ((Modules.row 𝒜 d C a).map f) := by
  let i : Q _ ⋙ Modules.map 𝒜 d T ⋙ Modules.row 𝒜 d _ a ⟶ Q _ ⋙ Modules.row 𝒜 d _ a ⋙ T := ⟨fun _ => 𝟙 _, fun _ _ g => (Category.comp_id _).trans <|
    ((Modules.row 𝒜 d C' a).congr_map (map_map d T g)).trans <| (row_map ..).trans <| (T.congr_map (row_map d a g)).symm.trans (Category.id_comp _).symm⟩
  exact ((_ ≫= NullSerreQuotient.natTrans_app i Y.out).trans (Category.comp_id _)).symm.trans <| ((NullSerreQuotient.natTrans i).naturality f).trans <|
    (NullSerreQuotient.natTrans_app i X.out =≫ _).trans (Category.id_comp _)

theorem share_of_le [SemiLength C'] (ρ : C ⥤ C') [ρ.Additive] [PreservesFiniteLimits ρ] [PreservesFiniteColimits ρ] {X N : C} {p p' : X ⟶ X}
    (sum : p + p' = 𝟙 X) (q : X ⟶ N) (_ : Epi q) (h : RamanujanBound.rank (ρ.map (p ≫ q)) ≤ μ * len (ρ.obj N))
    (h' : RamanujanBound.rank (ρ.map (p' ≫ q)) ≤ (1 - μ) * len (ρ.obj N)) : len (ρ.obj (image (image.ι p ≫ q))) = μ * len (ρ.obj N) := by
  have k := rank_add_le (ρ.map (p ≫ q)) (ρ.map (p' ≫ q))
  rw [← Functor.map_add, ← Preadditive.add_comp, sum, Category.id_comp, rank_of_epi] at k
  rw [← rank_map_eq_len, ← rank_epi_comp (ρ.map (factorThruImage p)), ← map_comp, image.fac_assoc]; linarith

theorem exists_split [SemiLength C'] {D M ι : Type*} [Category D] [Category M] [Abelian M] (K : D ⥤ M) (Φ : M ⥤ C) [Φ.PreservesEpimorphisms] {F : D}
    (ρ : ι → C ⥤ C') [∀ a, (ρ a).Additive] [∀ a, PreservesFiniteLimits (ρ a)] [∀ a, PreservesFiniteColimits (ρ a)] {p p' : Φ.obj (K.obj F) ⟶ _}
    (sum : p + p' = 𝟙 _) (idem : p ≫ p = p) (h : ∀ ⦃N⦄ (q : K.obj F ⟶ N), (∀ f : F ⟶ F, ∃ c, q ≫ c = K.map f ≫ q) → ∀ a,
      RamanujanBound.rank ((ρ a).map (p ≫ Φ.map q)) ≤ μ * len ((ρ a).obj (Φ.obj N)) ∧ RamanujanBound.rank ((ρ a).map (p' ≫ Φ.map q)) ≤ (1 - μ) * len ((ρ a).obj (Φ.obj N))) :
    ∃ i : image p ⊞ image p' ≅ Φ.obj (K.obj F), ∀ a, HasShare K Φ F (len <| (ρ a).obj ·) (biprod.inl ≫ i.hom) μ ∧
      HasShare K Φ F (len <| (ρ a).obj ·) (biprod.inr ≫ i.hom) (1 - μ) := by
  refine ⟨@asIso _ _ _ _ _ (isIso_desc_image sum idem), fun a => ?_⟩
  rw [asIso_hom, biprod.inl_desc, biprod.inr_desc]
  exact ⟨fun _ q _ k => share_of_le _ sum _ inferInstance (h q k a).1 (h q k a).2,
    fun _ q _ k => share_of_le _ ((add_comm ..).trans sum) _ inferInstance (h q k a).2 (by rw [sub_sub_cancel]; exact (h q k a).1)⟩

theorem isIso_toModules [Length C] {X Y : GrMod 𝒜 C} (f : X ⟶ Y) (h : ∀ a, IsIso (f.app (d a))) : IsIso ((toModules 𝒜 d C).map f) := by
  have e : RamanujanBound.rank ((toModules 𝒜 d C).map f) = ∑ a, RamanujanBound.rank (f.app (d a)) :=
    (len_rows d _).trans (Finset.sum_congr rfl fun a _ => (rank_map_eq_len (Modules.row 𝒜 d C a) _).symm.trans (congrArg _ (row_map d a f)))
  exact (isIso_iff_rank _).2 ⟨e.trans (Finset.sum_congr rfl fun a _ => rank_of_mono _), e.trans (Finset.sum_congr rfl fun a _ => rank_of_epi _)⟩

theorem exists_back [Length C] (T : C ⥤ C') (T' : C' ⥤ C) [T.Additive] [T'.Additive] (u : 𝟭 C ≅ T ⋙ T') {X : GrMod 𝒜 C} {Y} (φ : X.map T ⟶ Y)
    (h : ∀ a, IsIso (φ.app (d a))) : ∃ e : (toModules 𝒜 d C).obj X ≅ (toModules 𝒜 d C).obj (Y.map T'),
      ∀ x y, (mapCoefficientsFunctor 𝒜 T).map x ≫ φ = φ ≫ y → (toModules 𝒜 d C).map x ≫ e.hom = e.hom ≫ (toModules 𝒜 d C).map ((mapCoefficientsFunctor 𝒜 T').map y) := by
  let v : X ⟶ (X.map T).map T' := ⟨fun a => u.hom.app _, fun _ _ _ => u.hom.naturality _⟩
  have := isIso_toModules d (v ≫ (mapCoefficientsFunctor 𝒜 T').map φ) fun a => (inferInstance : IsIso (u.hom.app (X.obj (d a)) ≫ T'.map (φ.app (d a))))
  refine ⟨@asIso _ _ _ _ _ this, fun x y k => ?_⟩
  rw [asIso_hom, ← map_comp, ← map_comp]
  exact congrArg _ <| GrMod.hom_ext fun a => (u.hom.naturality_assoc (x.app a) _).trans <|
    (_ ≫= ((T'.map_comp ..).symm.trans ((T'.congr_map (GrMod.congr_app k a)).trans (T'.map_comp ..)))).trans (Category.assoc ..).symm

variable [SemiLength C] [SemiLength C'] (E : K ⥤ C) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [Scales E 1]

abbrev value (X : GrMod 𝒜 (Family K w)) : Modules 𝒜 d (Limit C (hyperfilter ℕ) w) := (toModules 𝒜 d _).obj (X.map (terms E _ w ⋙ Q _))

variable {E} (act : S → (E ⟶ E))

structure Over (X : GrMod 𝒜 (Family K w)) {Y : Modules 𝒜 d (Limit C (hyperfilter ℕ) w)} (b : S → (Y ⟶ Y)) where
  e : value d E X ≅ Y
  comm (g : S) : (toModules 𝒜 d _).map (X.mapNat (whiskerRight (seqNat fun _ => act g) (Q _))) ≫ e.hom = e.hom ≫ b g

variable {d act} {X : GrMod 𝒜 (Family K w)} {Y : Modules 𝒜 d (Limit C (hyperfilter ℕ) w)} {b : S → (Y ⟶ Y)}

namespace Over
variable (h : Over d act X b) {T : C ⥤ C'} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1]

variable (d X) in
def onValue (p : E ⋙ T ⟶ E ⋙ T) : (Modules.map 𝒜 d (Limit.map T _ w)).obj (value d E X) ⟶ (Modules.map 𝒜 d (Limit.map T _ w)).obj (value d E X) :=
  (toModules 𝒜 d (Limit C' _ w)).map (X.mapNat (whiskerRight (farNat T p) (Q _)))

def proj (p : E ⋙ T ⟶ E ⋙ T) : (Modules.map 𝒜 d (Limit.map T _ w)).obj Y ⟶ (Modules.map 𝒜 d (Limit.map T _ w)).obj Y :=
  (Modules.map 𝒜 d (Limit.map T _ w)).map h.e.inv ≫ onValue d X p ≫ (Modules.map 𝒜 d (Limit.map T _ w)).map h.e.hom

variable {p p' : E ⋙ T ⟶ E ⋙ T}

theorem proj_add (sum : p + p' = 𝟙 _) : h.proj p + h.proj p' = 𝟙 _ := by
  have : onValue d X p + onValue d X p' = 𝟙 _ := (toModules 𝒜 d _).map_add.symm.trans <| .trans (congrArg _ <| GrMod.hom_ext fun a =>
    (Q _).map_add.symm.trans <| ((Q _).congr_map (show (farNat T p).app (X.obj a) + (farNat T p').app _ = 𝟙 _ from
      BddFamily.hom_ext fun i => NatTrans.congr_app sum ((X.obj a).obj i))).trans ((Q _).map_id _)) ((toModules 𝒜 d _).map_id _)
  rw [proj, proj, ← Preadditive.comp_add, ← Preadditive.add_comp, this, Category.id_comp, Iso.map_inv_hom_id]

theorem proj_idem (idem : p ≫ p = p) : h.proj p ≫ h.proj p = h.proj p := by
  have : onValue d X p ≫ onValue d X p = onValue d X p := ((toModules 𝒜 d _).map_comp ..).symm.trans <| congrArg _ <| GrMod.hom_ext fun a =>
    ((Q _).map_comp ..).symm.trans (congrArg _ (BddFamily.hom_ext fun i => NatTrans.congr_app idem _))
  simp only [proj, Category.assoc, Iso.map_hom_inv_id_assoc, reassoc_of% this]

variable [Nonempty S] (closed : Closed act) (gen : Generic act) (hμ : μ ∈ Set.Icc 0 1) (hp : ∀ A, RamanujanBound.rank (p.app A) ≤ μ * len A)
  {N : Modules 𝒜 d (Limit C (hyperfilter ℕ) w)} (q : Y ⟶ N) (keeps : ∀ g, ∃ c, q ≫ c = b g ≫ q) (a : J)
include closed gen hμ hp keeps

theorem rank_le : RamanujanBound.rank ((Modules.row 𝒜 d _ a).map (h.proj p ≫ (Modules.map 𝒜 d (Limit.map T _ w)).map q)) ≤
    μ * len ((Modules.row 𝒜 d _ a).obj ((Modules.map 𝒜 d (Limit.map T _ w)).obj N)) := by
  have k := Closed.rank_limit closed hp hμ gen (A := X.obj (d a)) ((Modules.row 𝒜 d _ a).map (h.e.hom ≫ q)) fun g => (keeps g).elim fun c e =>
    ⟨(Modules.row 𝒜 d _ a).map c, by rw [← map_comp, Category.assoc, e, ← reassoc_of% h.comm]; exact (map_comp ..).trans (row_map d a _ =≫ _)⟩
  have l : len ((Modules.row 𝒜 d _ a).obj ((Modules.map 𝒜 d (Limit.map T _ w)).obj N)) = 1 * len ((Modules.row 𝒜 d _ a).obj N) :=
    len_obj (Limit.map T _ w) ((Modules.row 𝒜 d _ a).obj N)
  rw [l, one_mul, proj, Category.assoc, Category.assoc, ← map_comp, map_comp (Modules.row 𝒜 d _ a), map_comp (Modules.row 𝒜 d _ a),
    row_comm d _ a (h.e.hom ≫ q)]
  exact (rank_comp_le_right ..).trans ((congrArg RamanujanBound.rank (row_map d a _ =≫ _)).trans_le (k.trans (mul_le_mul_of_nonneg_left (rank_le_tgt _) hμ.1)))

end Over

theorem Realises.exists_over [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {A : Type*} [Category.{0} A] [Abelian A] [Linear ℚ A]
    [SemiLength A] {P : Generators A} {τ : Stability (𝔸.Mod P.R)} (X : Explicit τ) {E : K ⥤ Ultra (hyperfilter ℕ) fun _ => A} [E.Additive]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E] [Scales E 1] {Up N F} (h : Realises (𝔸 := 𝔸) Up (E ⋙ P.embed) N F) (up : IsUpper 𝒜 Up)
    (k : ∀ i, Keeps Up (X.V i)) (mem : ∀ a, d a ∈ Up) : ∃ (o : Ordinarily Up N X) (e : value d E o.B ≅ (X.K d).obj F), ∀ (ν : E ⟶ E) f,
      h.Acts (whiskerRight ν P.embed) f → (toModules 𝒜 d _).map (o.B.mapNat (whiskerRight (seqNat fun _ => ν) (Q _))) ≫ e.hom = e.hom ≫ (X.K d).map f := by
  have := comp_preservesFiniteLimits E P.embed; have := comp_preservesFiniteColimits E P.embed
  have : Scales (E ⋙ P.embed) 1 := one_mul (1 : ℝ) ▸ Scales.comp E P.embed
  obtain ⟨o, φ, iso, comm⟩ := h.exists_family X up k
  obtain ⟨e, nat⟩ := exists_back d (Limit.map P.embed _ X.w) X.back (Limit.map P.embed _ X.w).asEquivalence.unitIso (X := o.B.map (terms E _ X.w ⋙ Q _))
    ((mapCoefficientsFunctor 𝒜 (Q _)).map φ) fun a => @Functor.map_isIso _ _ _ _ _ _ (Q _) _ (iso _ (mem a))
  exact ⟨o, e, fun ν f a => nat _ (X.limit.map f) (((mapCoefficientsFunctor 𝒜 (Q _)).map_comp ..).symm.trans
    (((mapCoefficientsFunctor 𝒜 (Q _)).congr_map (comm _ f a)).trans ((mapCoefficientsFunctor 𝒜 (Q _)).map_comp ..)))⟩

end FormsAsCovers.GenericFibreTheory.Bands
