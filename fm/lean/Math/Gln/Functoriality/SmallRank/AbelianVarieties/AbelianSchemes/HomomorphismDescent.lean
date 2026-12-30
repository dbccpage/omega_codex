import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.MarkingsBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open AbS Cl Md
section
variable {R T : Type} [CommRing R] [CommRing T] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'} {X' : AbS T g} {Y' : AbS T g'}
  {φ : R →+* T} {gA : X'.A ⟶ X.A} {gB : Y'.A ⟶ Y.A}
def toH (hX : IsBC φ X X' gA) (gB : Y'.A ⟶ Y.A) (u : Hom X' Y') : pullback X.f (spm φ) ⟶ Y.A :=
  hX.pb.isoPullback.inv ≫ Hom.m u ≫ gB
theorem pullbackHom_comp_structureMap (hX : IsBC φ X X' gA) (hY : IsBC φ Y Y' gB) (u : Hom X' Y') :
    toH hX gB u ≫ Y.f = pullback.snd X.f (spm φ) ≫ spm φ := by
  rw [toH, Category.assoc, Category.assoc, hY.pb.w, ← Category.assoc (Hom.m u), Hom.over, ← Category.assoc,
    hX.pb.isoPullback_inv_snd]
def IsPullbackGroupHom (X : AbS R g) (Y : AbS R g') (s : Sp T ⟶ Sp R) (F : pullback X.f s ⟶ Y.A)
    (hF : F ≫ Y.f = pullback.snd X.f s ≫ s) : Prop :=
  ∀ (W : Scheme.{0}) (t' : W ⟶ Sp T) (P Q : SchemeHomOver (t' ≫ s) X.f),
    pullback.lift (X.L.mul (t' ≫ s) P Q).1 t' (X.L.mul (t' ≫ s) P Q).2 ≫ F =
      (Y.L.mul (t' ≫ s)
        ⟨pullback.lift P.1 t' P.2 ≫ F, by rw [Category.assoc, hF, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ F, by rw [Category.assoc, hF, ← Category.assoc, pullback.lift_snd]⟩).1
theorem lift_comp_pullbackHom (hX : IsBC φ X X' gA) (hY : IsBC φ Y Y' gB) (u : Hom X' Y') {W : SmallScheme₄} (t' : W ⟶ Sp T)
    (x : X'.Pt t') :
    pullback.lift (push hX t' x).1 t' (push hX t' x).2 ≫ toH hX gB u = (push hY t' (Hom.app u t' x)).1 := by
  rw [lift_push, toH]; simp [push_val]
theorem toH_hom (hX : IsBC φ X X' gA) (hY : IsBC φ Y Y' gB) (u : Hom X' Y') :
    IsPullbackGroupHom X Y _ (toH hX gB u) (pullbackHom_comp_structureMap hX hY u) := by
  intro W t' P Q
  obtain ⟨x, rfl⟩ := push_surj hX t' P
  obtain ⟨y, rfl⟩ := push_surj hX t' Q
  have h := lift_comp_pullbackHom hX hY u t' (x + y)
  simp only [map_add] at h
  exact h.trans (AbelianSchemeRigidity.mul_congr' Y.L rfl _ _ _ _ (lift_comp_pullbackHom hX hY u t' x).symm (lift_comp_pullbackHom hX hY u t' y).symm)
theorem pullbackHom_injective (hX : IsBC φ X X' gA) (hY : IsBC φ Y Y' gB) {u v : Hom X' Y'} (h : toH hX gB u = toH hX gB v) :
    u = v :=
  Hom.ext' (hY.pb.hom_ext ((cancel_epi _).1 h) ((Hom.over u).trans (Hom.over v).symm))
theorem exists_pullbackHom_eq (hX : IsBC φ X X' gA) (hY : IsBC φ Y Y' gB) (F) (hF) (h : IsPullbackGroupHom X Y (spm φ) F hF) :
    ∃ u, toH hX gB u = F := by
  have w : (hX.pb.isoPullback.hom ≫ F) ≫ Y.f = X'.f ≫ spm φ := by
    rw [Category.assoc, hF, hX.pb.isoPullback_hom_snd_assoc]
  let m : Y'.Pt X'.f := ⟨hY.pb.lift _ _ w, hY.pb.lift_snd _ _ _⟩
  have hm : m.1 ≫ gB = hX.pb.isoPullback.hom ≫ F := hY.pb.lift_fst _ _ _
  have k : ∀ {W : SmallScheme₄} (t : W ⟶ Sp T) (x : X'.Pt t), (push hY t (Pt.res Y' x.1 x.2 m)).1 =
      pullback.lift (push hX t x).1 t (push hX t x).2 ≫ F := fun t x => by
    rw [lift_push, push_val, Pt.res_val, Category.assoc, hm, Category.assoc]
  have inj : ∀ {W : SmallScheme₄} (t : W ⟶ Sp T) (a b : Y'.Pt t), (push hY t a).1 = (push hY t b).1 → a = b :=
    fun t a b h => Subtype.ext (hY.pb.hom_ext h (by rw [a.2, b.2]))
  refine ⟨⟨m, fun t x y => inj t _ _ ?_⟩, ?_⟩
  · rw [k]
    simp only [map_add]
    exact (h _ t (push hX t x) (push hX t y)).trans (AbelianSchemeRigidity.mul_congr' Y.L rfl _ _ _ _ (k t x).symm (k t y).symm)
  · change _ ≫ m.1 ≫ gB = F
    rw [hm, Iso.inv_hom_id_assoc]
end
section
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {σ : Ω →+* Ω'} {g g' : ℕ} {X : AbS Ω g} {Y : AbS Ω g'}
  {X' : AbS Ω' g} {Y' : AbS Ω' g'} {gA : X'.A ⟶ X.A} {gB : Y'.A ⟶ Y.A}
theorem pullbackHom_naturality (hX : IsBC σ X X' gA) (u : Hom X Y) (u' : Hom X' Y') (hw : Hom.m u' ≫ gB = gA ≫ Hom.m u) (w) :
    toH hX gB u' = pullback.lift (pullback.fst X.f (spm σ)) (pullback.snd X.f (spm σ) ≫ spm σ) w ≫
      toH (IsBC.id X) (𝟙 _) u := by
  have : hX.pb.isoPullback.hom ≫ pullback.lift (pullback.fst X.f (spm σ)) (pullback.snd X.f (spm σ) ≫ spm σ) w =
      gA ≫ (IsBC.id X).pb.isoPullback.hom := by
    apply pullback.hom_ext
    · simp [pullback.lift_fst]
    · simp [pullback.lift_snd, hX.pb.w]
  rw [← cancel_epi hX.pb.isoPullback.hom, ← Category.assoc _ _ (toH _ _ u), this, toH, toH, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id_assoc, hw, Category.comp_id]

theorem hom_desc [IsAlgClosed Ω] (bh : HomBaseChange) (hX : IsBC σ X X' gA) (hY : IsBC σ Y Y' gB) (LX : X.A.Modules)
    (iX : Inv LX) (vX : Scheme.Modules.ClosedImmersionBySections LX X.f) (LY : Y.A.Modules) (iY : Inv LY)
    (vY : Scheme.Modules.ClosedImmersionBySections LY Y.f) (u' : Hom X' Y') :
    ∃ u : Hom X Y, Hom.m u' ≫ gB = gA ≫ Hom.m u := by
  obtain ⟨H, π, pt, hnat, hsurj, hinj, hsep, hlft, -, hfu, -⟩ :=
    RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections
      Ω X.f Y.f X.L Y.L X.comm Y.comm X.bundle Y.bundle LX iX vX LY iY vY
  have i1 := IsBC.id X
  have i2 := IsBC.id Y
  let x := pt Ω' (spm σ) (toH hX gB u') (pullbackHom_comp_structureMap hX hY u')
  obtain ⟨z, hz1, hz2⟩ := pt_factor σ π x.1 x.2
  obtain ⟨F, hF, hh, e⟩ := hsurj Ω (spm (RingHom.id Ω)) ⟨z, by rw [hz1, specMap_ringHom_id₆]⟩
  obtain ⟨u, rfl⟩ := exists_pullbackHom_eq i1 i2 F hF hh
  obtain ⟨b, hb⟩ := bh Ω Ω' σ g g' X X' gA Y Y' gB hX hY
  have hw := (hb u).1
  have hs : Spec.map (CommRingCat.ofHom σ) ≫ spm (RingHom.id Ω) = spm σ := by rw [specMap_ringHom_id₆, Category.comp_id]
  have h3 := hnat Ω Ω' σ (spm (RingHom.id Ω)) (spm σ) hs (toH i1 (𝟙 _) u) (pullbackHom_comp_structureMap i1 i2 u)
  have h4 := pullbackHom_naturality (gB := gB) hX u (b u) hw (by rw [Category.assoc, hs]; exact pullback.condition)
  have cg : ∀ (F F' : pullback X.f (spm σ) ⟶ Y.A) (h h'), F = F' → (pt Ω' (spm σ) F h).1 = (pt Ω' (spm σ) F' h').1 := by
    rintro F _ h h' rfl; rfl
  have h5 : b u = u' := pullbackHom_injective hX hY (hinj Ω' (spm σ) (toH hX gB (b u)) (toH hX gB u') (pullbackHom_comp_structureMap hX hY _) (pullbackHom_comp_structureMap hX hY _)
    (toH_hom hX hY (b u)) (toH_hom hX hY u')
    (Subtype.ext ((cg _ _ _ _ h4).trans (h3.trans (by rw [e]; exact hz2)))))
  exact ⟨u, h5 ▸ hw⟩
end
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelAssembly
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

def baseLevel₂ (D : Dat k) : Lev D where
  n := 3
  t := 4
  r := 0
  m := 1
  x := Fin.elim0
  hn := le_rfl
  ht := le_rfl
  hm := one_pos
  hx := fun s => s.elim0

theorem isBaseChange_comp_iso {g : ℕ} {X Y : AbS Ω g} {X' : AbS Ω' g} {h : X'.A ⟶ X.A} (hb : IsBC σ X X' h) (θ : Hom X Y)
    (hθ : IsIso (Hom.m θ)) : IsBC σ Y X' (h ≫ Hom.m θ) := by
  have := IsBC.comp (ShimuraModelExistence.isBaseChange_id_of_isIso θ hθ) hb
  rwa [RingHom.comp_id] at this

theorem exists_desc (ent : Entry) (bh : HomBaseChange) {q₁ q : InfiniteLevelPoint₂ D s} {q₁' q' : InfiniteLevelPoint₂ D (σ.comp s)} {g₁ : q₁'.X.A ⟶ q₁.X.A}
    {g₂ : q'.X.A ⟶ q.X.A} (h₁ : IsBC σ q₁.X q₁'.X g₁) (h₂ : IsBC σ q.X q'.X g₂) (θ' : Hom q₁'.X q'.X) :
    ∃ v : Hom q₁.X q.X, Hom.m θ' ≫ g₂ = g₁ ≫ Hom.m v := by
  obtain ⟨u₁, θ₁, i₁, -⟩ := ent k D Ω s (baseLevel₂ D) q₁
  obtain ⟨u₂, θ₂, i₂, -⟩ := ent k D Ω s (baseLevel₂ D) q
  obtain ⟨w, hw⟩ := hom_desc bh (isBaseChange_comp_iso h₁ θ₁ i₁) (isBaseChange_comp_iso h₂ θ₂ i₂) u₁.u.pol u₁.u.pol_isInvertible u₁.u.pol_veryAmple
    u₂.u.pol u₂.u.pol_isInvertible u₂.u.pol_veryAmple θ'
  haveI := i₂
  obtain ⟨ι, hι⟩ := Lvc.exists_inv θ₂
  refine ⟨Hom.comp ι (Hom.comp w θ₁), ?_⟩
  simp only [Hom.comp_m, hι]
  rw [← cancel_mono (Hom.m θ₂)]
  simpa [Category.assoc] using hw

theorem rel_desc (rc : RelCalc) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange) {q₁ q : InfiniteLevelPoint₂ D s}
    {q₁' q' : InfiniteLevelPoint₂ D (σ.comp s)} (h₁ : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ q₁ q₁') (h₂ : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ q q') (h : Rel 1 q₁' q') : Rel 1 q₁ q := by
  obtain ⟨g₁, b₁, e₁⟩ := h₁
  obtain ⟨g₂, b₂, e₂⟩ := h₂
  obtain ⟨θ', ⟨-, hl, hL⟩, hη⟩ := (rc k D Ω' (σ.comp s)).2.2.2.1 q₁' q' h
  obtain ⟨v, hv⟩ := exists_desc ent bh b₁.1 b₂.1 θ'
  haveI := epi_g b₁.1
  refine ⟨1, 1, 1, v, one_pos, one_pos, one_pos, fun b => Hom.ext' ?_, ?_, fun y => ?_⟩
  · have e := congrArg Hom.m (hl b)
    simp only [Hom.comp_m] at e ⊢
    rw [← cancel_epi g₁, ← Category.assoc, ← b₁.2.1, Category.assoc, ← hv, ← Category.assoc, e, Category.assoc,
      b₂.2.1, ← Category.assoc, hv, Category.assoc]
  · have iM := invertible_tensorPower (invertible_pullback (Hom.m v) q.inv) 1
    have iN := invertible_tensorPower q₁.inv 1
    refine ((cr Ω Ω' σ D.g q₁.X q₁'.X g₁ _ _ b₁.1 iM iN).2.2 inferInstance σ.injective).1 ?_
    have c1 := (lIso_iff_cl_eq (invertible_pullback g₁ q₁.inv) q₁'.inv).1 b₁.2.2
    have c2 := (lIso_iff_cl_eq (invertible_pullback g₂ q.inv) q'.inv).1 b₂.2.2
    have c3 := (lIso_iff_cl_eq (invertible_pullback _ q'.inv) q₁'.inv).1 hL
    have hc : cl _ (invertible_pullback g₁ iM) = cl _ (invertible_pullback g₁ iN) := by
      rw [cl_pullback₂ _ iM, cl_pullback₂ _ iN, cl_tensorPower (invertible_pullback _ q.inv), cl_tensorPower q₁.inv, one_smul, one_smul, cl_pullback₂ _ q.inv, picPullback_comp,
        ← hv, ← picPullback_comp, ← cl_pullback₂ g₂ q.inv (invertible_pullback _ q.inv), c2, ← cl_pullback₂ _ q'.inv (invertible_pullback _ q'.inv), c3, ← c1,
        cl_pullback₂ _ q₁.inv]
    rw [sameCl_iff (invertible_pullback g₁ iM) (invertible_pullback g₁ iN)]
    intro T t x y
    rw [hc]
  · apply pointBaseChange_injective b₂.1
    rw [one_smul, one_smul, ← app_pointBaseChange b₁.1 b₂.1 v θ' hv, ← marking_eq_pointBaseChange b₁.1 e₁, ← marking_eq_pointBaseChange b₂.1 e₂]
    have := hη y
    exact this

theorem rel_iff (hOB : ModuliObjectBaseChange) (rc : RelCalc) (act : Act) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange)
    (hs : IsUnit (s D.dis)) {p q : InfiniteLevelPoint₂ D s} {p' q' : InfiniteLevelPoint₂ D (σ.comp s)} (δ : D.G) (hp : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p')
    (hq : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ q q') : Rel δ p q ↔ Rel δ p' q' := by
  refine ⟨rel_fwd bh hp hq, fun h => ?_⟩
  obtain ⟨q₁, h₁⟩ := act k D Ω s p δ hs
  obtain ⟨q₁', b₁⟩ := exists_infiniteLevelPoint_baseChange₂ (σ := σ) hOB hs q₁
  have h₂ : Rel δ p' q₁' := rel_fwd bh hp b₁ h₁
  have R := rc k D Ω' (σ.comp s)
  have h₃ : Rel 1 q₁' q' := by
    have := R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ h₂) h
    rwa [inv_mul_cancel] at this
  have := (rc k D Ω s).2.1 _ _ _ _ _ h₁ (rel_desc rc ent cr bh b₁ hq h₃)
  rwa [mul_one] at this
end ShimuraModelAssembly

theorem towerPointCalculus_holds₂ (hOB : ModuliObjectBaseChange) (rc : RelCalc) (act : Act) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange) (rig : Rigid)
    (hD : ExistsUniqueLieDifferential) (hB : LieAlgebraBaseChange) : TowerPointCalculus := by
  intro k _ _ D Ω Ω' _ _ _ _ _ _ s s' σ hσ hs
  subst hσ
  refine ⟨fun p => ShimuraModelAssembly.exists_infiniteLevelPoint_baseChange₂ hOB hs p, fun p q p' q' δ hp hq => ShimuraModelAssembly.rel_iff hOB rc act ent cr bh hs δ hp hq,
    fun p p' p'' h h' => ShimuraModelAssembly.rel_fwd bh h h' ((rc k D Ω s).1 p), ?_, ?_⟩
  · rintro i p p' u u' g hp hu h
    exact ShimuraModelAssembly.levelImage_baseChange₂ bh hp hu h
  · rintro p p' δ m φ φ' μ μ' hp h1 h2 l1 l2
    exact ShimuraModelAssembly.lieScal_baseChange rig hD hB bh hp h1 h2 l1 l2
end UnitaryShimuraModels
end
end
