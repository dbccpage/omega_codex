import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.ValuationRingPoints
import Gln.Functoriality.SmallRank.PadicGroups.GL4.GenerationByDoubleCoset
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace LocalRingModelLevel
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG SpecMapAffineFactorization

section
variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω}
instance sub_dom : IsDominant (spm 𝒪.subtype) := by
  constructor
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical 𝒪.subtype).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]; exact bot_le)

theorem sep_ext {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) (z z' : Sp 𝒪 ⟶ X.A) (h : z ≫ X.f = z' ≫ X.f)
    (e : spm 𝒪.subtype ≫ z = spm 𝒪.subtype ≫ z') : z = z' := by
  have := X.bundle.proper
  exact ext_of_isDominant_of_isSeparated X.f h (spm 𝒪.subtype) e
end

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T T' : Type} [CommRing T] [CommRing T']
theorem levelBaseChange_precomp {σ : T →+* T'} {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A} (h : IsBaseChangeUpToBundles σ u v g)
    {e : v.X.A ⟶ v.X.A} (he : IsBaseChangeUpToBundles (RingHom.id T') v v e) : IsBaseChangeUpToBundles σ u v (e ≫ g) := by
  refine ⟨RingHom.id_comp σ ▸ h.1.comp he.1, fun b => ?_, ?_, fun j => ?_, fun s => ?_⟩
  · rw [← Category.assoc, he.2.1 b, Category.assoc, h.2.1 b, Category.assoc]
  · have h1 := UnitaryShimuraModels.ReductionValuativeLifting.lIso_pb_of_lIso e (𝟙 _) (by rw [Category.comp_id]; exact he.1.pb.w.trans (by simp [UnitaryShimuraModels.AbS.specMap_id₁₀])) h.2.2.1
    exact UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive (UnitaryShimuraModels.ReductionValuativeLifting.lIso_of_nonempty_iso ((UnitaryShimuraModels.ReductionValuativeLifting.pullback_pullback_iso e g _ rfl u.u.pol_isInvertible).map Iso.symm))
      (UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive h1 he.2.2.1)
  · have := he.2.2.2.1 j
    rw [UnitaryShimuraModels.AbS.specMap_id₁₀, Category.id_comp] at this
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ g) this).trans (h.2.2.2.1 j))
  · have := he.2.2.2.2 s
    rw [UnitaryShimuraModels.AbS.specMap_id₁₀, Category.id_comp] at this
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ g) this).trans (h.2.2.2.2 s))

theorem pt_eq {κ : Type} [Field κ] {g : ℕ} {X Y : AbS κ g} (φ : Hom X Y) (w : X.Pt (𝟙 _)) (w' : Y.Pt (𝟙 _)) (n : ℕ)
    (a : X.P κ) (b : Y.P κ) (ha : a.1 = w.1) (hb : b.1 = w'.1) (h : Hom.app φ _ a = n • b) :
    Hom.app φ _ w = n • w' := by
  have e : 𝟙 (Sp κ) ≫ 𝟙 (Sp κ) = spm (algebraMap κ κ) := by rw [UnitaryShimuraModels.ReductionValuativeLifting.specMap_algebraMap_field_self, Category.comp_id]
  have ea : a = Pt.res X (𝟙 _) e w := Subtype.ext (by rw [ha, Pt.res_val, Category.id_comp])
  have eb : b = Pt.res Y (𝟙 _) e w' := Subtype.ext (by rw [hb, Pt.res_val, Category.id_comp])
  rw [ea, eb, Hom.app_res, ← map_nsmul] at h
  have := congrArg Subtype.val h
  rw [Pt.res_val, Pt.res_val, Category.id_comp, Category.id_comp] at this
  exact Subtype.ext this
end

structure LocalAlgebraicModel (c : Cy) (q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)) (v : NaiveModuliObject₃ c.i c.κ) : Type 1 where
  T : Type
  [cr : CommRing T]
  [no : IsNoetherianRing T]
  [lo : IsLocalRing T]
  ρ : T →+* c.𝒪
  [hl : IsLocalHom ρ]
  inj : Function.Injective ρ
  nf : HasValuesInNumberField ρ
  uT : NaiveModuliObject₃ c.i T
  hk : KEq uT.X uT.u.pol c.i.t
  hv : KEq v.X v.u.pol c.i.t
  u₁ : NaiveModuliObject₃ c.i c.Ω
  θ : Hom q.X u₁.X
  lv : IsLevelImageBy c.i q u₁ θ
  g₁ : u₁.X.A ⟶ uT.X.A
  n₁ : IsBaseChangeUpToBundles (c.𝒪.subtype.comp ρ) uT u₁ g₁
  gv : v.X.A ⟶ uT.X.A
  nv : IsBaseChangeUpToBundles ((residue c.𝒪).comp ρ) uT v gv
attribute [instance] LocalAlgebraicModel.cr LocalAlgebraicModel.no LocalAlgebraicModel.lo LocalAlgebraicModel.hl

namespace LocalAlgebraicModel
variable {c : Cy} {q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)} {v : NaiveModuliObject₃ c.i c.κ} (m : LocalAlgebraicModel c q v)

def spc (sp : c.D.V →+ v.X.P c.κ) : Prop := ∀ y, ∃ z : Sp c.𝒪 ⟶ m.uT.X.A, z ≫ m.uT.X.f = spm m.ρ ∧
  spm c.𝒪.subtype ≫ z = (q.μ.η y).1 ≫ (Hom.m m.θ ≫ m.g₁) ∧ spm (residue c.𝒪) ≫ z = (sp y).1 ≫ m.gv

theorem bc : IsBC (c.𝒪.subtype.comp m.ρ) m.uT.X q.X (Hom.m m.θ ≫ m.g₁) := by
  have : IsIso (Hom.m m.θ) := m.lv.1
  exact RingHom.id_comp (c.𝒪.subtype.comp m.ρ) ▸ m.n₁.1.comp (UnitaryShimuraModels.Hf.isBaseChange_of_isIso m.θ)

theorem lin (b : c.D.O) : Hom.m (End.h (q.i b)) ≫ (Hom.m m.θ ≫ m.g₁) = (Hom.m m.θ ≫ m.g₁) ≫ Hom.m (End.h (m.uT.ι b)) := by
  have h2 := congrArg Hom.m (m.lv.2.1 b)
  rw [Hom.comp_m, Hom.comp_m] at h2
  rw [← Category.assoc, h2, Category.assoc, Category.assoc, m.n₁.2.1 b]

theorem pol : LocallyIsomorphicOnBase q.X (pb (Hom.m m.θ ≫ m.g₁) m.uT.u.pol) (tp q.L c.i.t) := by
  have h1 := UnitaryShimuraModels.ReductionValuativeLifting.lIso_pb_of_lIso (Hom.m m.θ) (𝟙 _) (by rw [Category.comp_id]; exact Hom.over m.θ) m.n₁.2.2.1
  exact UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive (UnitaryShimuraModels.ReductionValuativeLifting.lIso_of_nonempty_iso ((UnitaryShimuraModels.ReductionValuativeLifting.pullback_pullback_iso _ m.g₁ _ rfl m.uT.u.pol_isInvertible).map Iso.symm))
    (UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive h1 m.lv.2.2.1)

theorem bcv : (m.uT.toP m.hk).IsPolarisedBaseChange₂ ((residue c.𝒪).comp m.ρ) (v.toP m.hv) m.gv :=
  ⟨m.nv.1, m.nv.2.1, m.nv.2.2.1⟩

def toModel₃ (sp : c.D.V →+ v.X.P c.κ) (h : m.spc sp) : PointIntegralModel m.ρ c.i.t q where
  u := m.uT.toP m.hk
  gA := Hom.m m.θ ≫ m.g₁
  bc := m.bc
  lin := m.lin
  pol := m.pol
  v := v.toP m.hv
  gv := m.gv
  bcv := m.bcv
  sp := sp
  specialisation_spec := h

theorem exists_specialisation₂ (hS : SpecializationMapOntoTorsion) : ∃ sp, m.spc sp :=
  ((hS c.k c.D c.Ω (c.sΩ.comp c.s₀) c.𝒪 m.T m.ρ c.i.t q).1 (m.uT.toP m.hk) (Hom.m m.θ ≫ m.g₁) (v.toP m.hv) m.gv
    m.bc m.bcv).exists

theorem specialisation_val_eq_of_point {sp : c.D.V →+ v.X.P c.κ} (hs : m.spc sp) (y : c.D.V) (P : Sp m.T ⟶ m.uT.X.A) (hP : P ≫ m.uT.X.f = 𝟙 _)
    (w : Sp c.κ ⟶ v.X.A) (hw : w ≫ v.X.f = 𝟙 _)
    (e₁ : (q.μ.η y).1 ≫ (Hom.m m.θ ≫ m.g₁) = spm (c.𝒪.subtype.comp m.ρ) ≫ P)
    (e₂ : w ≫ m.gv = spm ((residue c.𝒪).comp m.ρ) ≫ P) : (sp y).1 = w := by
  obtain ⟨z, h1, h2, h3⟩ := hs y
  have hz : z = spm m.ρ ≫ P := sep_ext m.uT.X _ _ (by rw [h1, Category.assoc, hP, Category.comp_id])
    (by rw [h2, e₁, specMap_comp_ringHom₃, Category.assoc])
  have hpb := m.nv.1.pb
  refine hpb.hom_ext ?_ ?_
  · rw [← h3, e₂, hz, specMap_comp_ringHom₃, Category.assoc]
  · have := (sp y).2
    rw [this, hw, UnitaryShimuraModels.ReductionValuativeLifting.specMap_algebraMap_field_self]

theorem specialisation_inv_smul_basis {sp : c.D.V →+ v.X.P c.κ} (hs : m.spc sp) (j) : (sp ((c.i.n : ℚ)⁻¹ • c.D.e j)).1 = (v.u.P j).1 := by
  refine m.specialisation_val_eq_of_point hs _ (m.uT.u.P j).1 (m.uT.u.P j).2 _ (v.u.P j).2 ?_ (m.nv.2.2.2.1 j)
  have h1 : (q.μ.η ((c.i.n : ℚ)⁻¹ • c.D.e j)).1 ≫ Hom.m m.θ = (m.u₁.u.P j).1 :=
    (m.lv.2.2.2.1 j).trans (by rw [UnitaryShimuraModels.ReductionValuativeLifting.specMap_algebraMap_field_self, Category.id_comp])
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ m.g₁) h1).trans (m.n₁.2.2.2.1 j))

theorem specialisation_level_point {sp : c.D.V →+ v.X.P c.κ} (hs : m.spc sp) (s) : (sp (c.i.x s)).1 = (v.Q s).1 := by
  refine m.specialisation_val_eq_of_point hs _ (m.uT.Q s).1 (m.uT.Q s).2 _ (v.Q s).2 ?_ (m.nv.2.2.2.2 s)
  have h1 : (q.μ.η (c.i.x s)).1 ≫ Hom.m m.θ = (m.u₁.Q s).1 :=
    (m.lv.2.2.2.2 s).trans (by rw [UnitaryShimuraModels.ReductionValuativeLifting.specMap_algebraMap_field_self, Category.id_comp])
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ m.g₁) h1).trans (m.n₁.2.2.2.2 s))

theorem kill (hS : SpecializationMapOntoTorsion) {sp : c.D.V →+ v.X.P c.κ} (hs : m.spc sp) : ∀ y ∈ c.D.Λ, sp y = 0 :=
  ((hS c.k c.D c.Ω (c.sΩ.comp c.s₀) c.𝒪 m.T m.ρ c.i.t q).2 (m.toModel₃ sp hs)).2.1
end LocalAlgebraicModel

variable {c : Cy} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {w : c.D.I}

theorem e_pow (j) : c.i.n • ((c.i.n : ℚ)⁻¹ • c.D.e j) ∈ c.D.Λ := by
  have hn : (c.i.n : ℚ) ≠ 0 := by have := c.i.hn; exact_mod_cast (by omega : c.i.n ≠ 0)
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  exact c.D.e_mem j

theorem lvl_of (hS : SpecializationMapOntoTorsion) {q q' : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)} {u u' : NaiveModuliObject₃ c.i c.κ} (m : LocalAlgebraicModel c q u) (m' : LocalAlgebraicModel c q' u')
    {sp : c.D.V →+ u.X.P c.κ} {sp' : c.D.V →+ u'.X.P c.κ} (hs : m.spc sp) (hs' : m'.spc sp') (lw : LocalDataAtPlace₂ c.D c.L w v)
    (δ : LocalGL4 v) (r : ℕ) (hB : IsBoundedDenominator₂ c.L.l r δ) (φ : Hom u.X u'.X)
    (H : ∀ y, Hom.app φ _ (sp (lw.inc δ • y)) = sp' (c.L.l ^ r • y)) : Lvl (c.L.l ^ r) u u' φ := by
  have key := DoubleCosetGeneration.map_specialisation_eq_pow_smul_of_not_dvd lw δ r hB sp sp' (Hom.app φ _) H (m'.kill hS hs')
  refine ⟨fun j => ?_, fun s => ?_⟩
  · exact pt_eq φ _ _ _ _ _ (m.specialisation_inv_smul_basis hs j) (m'.specialisation_inv_smul_basis hs' j) (key _ c.hn _ (e_pow j))
  · exact pt_eq φ _ _ _ _ _ (m.specialisation_level_point hs s) (m'.specialisation_level_point hs' s) (key _ c.hm _ (c.i.hx s))
end LocalRingModelLevel
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace LocalRingModelExistence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG SpecMapAffineFactorization LocalRingModelLevel

variable {c : Cy}

def Has (c : Cy) (q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)) (y : Sp c.𝒪 ⟶ c.S.X) : Prop :=
  y ≫ c.S.f = spm c.r ∧ c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q (spm c.𝒪.subtype ≫ y)

theorem isUnit_discriminant_image (c : Cy) : IsUnit ((c.sΩ.comp c.s₀) c.D.dis) := c.ok.2.2.map c.sΩ

theorem sΩ_inj (c : Cy) : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj

theorem ofP_of_rel_of_mem_level (hL : LevelStructureCalculus) (hE : Entry) {q q' : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)} {a : c.D.G} (ha : a ∈ c.i.K) (h : Rel a q q')
    {x : Sp c.Ω ⟶ c.S.X} (ho : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q x) : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q' x := by
  obtain ⟨u, lu, au⟩ := ho
  obtain ⟨u', lu'⟩ := hE c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i q'
  have hi := ((hL c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_image c)).2.2 q q' u u' lu lu').2 ⟨a, ha, h⟩
  exact ⟨u', lu', (show x ≫ c.S.c = _ from au).trans ((c.S.pt_iff c.sΩ u u').2 hi)⟩

theorem moduliPoint_unique (hL : LevelStructureCalculus) (hR : RelCalc) {q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)} {x x' : Sp c.Ω ⟶ c.S.X}
    (ho : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q x) (ho' : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q x') : x = x' := by
  obtain ⟨u, lu, au⟩ := ho
  obtain ⟨u', lu', au'⟩ := ho'
  have hi := ((hL c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_image c)).2.2 q q u u' lu lu').2
    ⟨1, one_mem _, (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 q⟩
  haveI := c.S.cl
  exact (cancel_mono c.S.c).1 ((show x ≫ c.S.c = _ from au).trans (((c.S.pt_iff c.sΩ u u').2 hi).trans au'.symm))

variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {w : c.D.I}

def good (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (lw : LocalDataAtPlace₂ c.D c.L w v) : Subgroup (LocalGL4 v) where
  carrier := {g | ∀ q q' : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀), Rel (lw.inc g) q q' → ((∃ y, Has c q y) ↔ ∃ y, Has c q' y)}
  one_mem' := fun q q' h => by
    rw [map_one] at h
    have h' := (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.2.1 _ _ _ h
    exact ⟨fun ⟨y, hy, ho⟩ => ⟨y, hy, ofP_of_rel_of_mem_level hL hE (one_mem _) h ho⟩,
      fun ⟨y, hy, ho⟩ => ⟨y, hy, ofP_of_rel_of_mem_level hL hE (inv_mem (one_mem _)) h' ho⟩⟩
  mul_mem' := fun {a b} ha hb q q'' h => by
    obtain ⟨q', h1⟩ := hA c.k c.D c.Ω (c.sΩ.comp c.s₀) q (lw.inc a) (isUnit_discriminant_image c)
    have hR' := hR c.k c.D c.Ω (c.sΩ.comp c.s₀)
    have h2 := hR'.2.1 _ _ _ _ _ (hR'.2.2.1 _ _ _ h1) h
    rw [map_mul, inv_mul_cancel_left] at h2
    exact (ha q q' h1).trans (hb q' q'' h2)
  inv_mem' := fun {a} ha q q' h => by
    have hR' := hR c.k c.D c.Ω (c.sΩ.comp c.s₀)
    have h2 := hR'.2.2.1 _ _ _ h
    rw [map_inv, inv_inv] at h2
    exact (ha q' q h2).symm

theorem good_K (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (hD : IsogenyLatticeDictionary₂) (lw : LocalDataAtPlace₂ c.D c.L w v) :
    ∀ g ∈ UnitarySimilitudeShimura.IntegralGLSet v 4, g ∈ good hR hA hL hE lw := fun g hg q q' h => by
  have hd := (hD c.k c.D c.i c.L w E v lw c.Ω (c.sΩ.comp c.s₀) 1 c.hn c.ht c.hm (isUnit_discriminant_image c) le_rfl (by norm_num)).1
  have hK : ∀ g ∈ UnitarySimilitudeShimura.IntegralGLSet v 4, lw.inc g ∈ c.i.K := fun g hg => (hd g).2 (Subgroup.subset_closure hg)
  have h' := (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.2.1 _ _ _ h
  exact ⟨fun ⟨y, hy, ho⟩ => ⟨y, hy, ofP_of_rel_of_mem_level hL hE (hK g hg) h ho⟩,
    fun ⟨y, hy, ho⟩ => ⟨y, hy, ofP_of_rel_of_mem_level hL hE (inv_mem (hK g hg)) h' ho⟩⟩

theorem good_T (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (hJ : HeckeCorrespondenceExists₃) (hP : HeckeCorrGeometricPoints) (hC : HeckeCorrIntegralPoints) (lw : LocalDataAtPlace₂ c.D c.L w v) :
    ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 1, g ∈ good hR hA hL hE lw := fun g hg q q' h => by
  obtain ⟨J⟩ := hJ c.toCx w 1 (by norm_num)
  have hp := hP c.toCx w 1 J E v lw c.Ω c.sΩ le_rfl (by norm_num) (sΩ_inj c) g hg
  obtain ⟨z, hz, -⟩ := hp.1 q q' h
  obtain ⟨o₂, o₁⟩ := hp.2.1 z q q' hz
  have hc := (hC c w 1 J E v lw le_rfl (by norm_num)).2.2.2 z
  constructor
  · rintro ⟨y, hy, ho⟩
    obtain ⟨z', ⟨h1, h2⟩, -⟩ := (hc y hy).1 (moduliPoint_unique hL hR o₂ ho)
    refine ⟨z' ≫ J.c₁, ?_, ?_⟩
    · rw [Category.assoc, J.ov, ← Category.assoc, h2, hy]
    · rw [← Category.assoc, h1]; exact o₁
  · rintro ⟨y, hy, ho⟩
    obtain ⟨z', ⟨h1, h2⟩, -⟩ := (hc y hy).2 (moduliPoint_unique hL hR o₁ ho)
    refine ⟨z' ≫ J.c₂, ?_, ?_⟩
    · rw [Category.assoc, ← J.ov, ← Category.assoc, h2, hy]
    · rw [← Category.assoc, h1]; exact o₂

theorem all_good (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (hD : IsogenyLatticeDictionary₂) (hJ : HeckeCorrespondenceExists₃) (hP : HeckeCorrGeometricPoints) (hC : HeckeCorrIntegralPoints)
    (lw : LocalDataAtPlace₂ c.D c.L w v) (g : LocalGL4 v) : g ∈ good hR hA hL hE lw := by
  have h0 : ((c.L.l : ℕ) : DefiniteUnitaryGroup.Ew E v) ≠ 0 := fun e => by
    have := lw.deg.2
    rw [e, map_zero] at this
    exact WithZero.zero_ne_coe this
  exact DoubleCosetGeneration.gen _ (good_K hR hA hL hE hD lw) (good_T hR hA hL hE hJ hP hC lw) (Units.mk0 _ h0) lw.deg.2 g

theorem has_lift (y : Sp c.𝒪 ⟶ c.S.X) (hy : y ≫ c.S.f = spm c.r) : ∃ y' : c.A.Lifts, y'.1 ≫ c.a = y :=
  ⟨⟨c.sq.lift y (𝟙 _) (by rw [hy, Category.id_comp]), c.sq.lift_snd _ _ _⟩, c.sq.lift_fst _ _ _⟩

theorem lift_f (y : c.A.Lifts) : (y.1 ≫ c.a) ≫ c.S.f = spm c.r := by
  rw [Category.assoc, c.sq.w, ← Category.assoc, y.2, Category.id_comp]

theorem next_ex (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (hD : IsogenyLatticeDictionary₂) (hJ : HeckeCorrespondenceExists₃) (hP : HeckeCorrGeometricPoints) (hC : HeckeCorrIntegralPoints)
    (lw : LocalDataAtPlace₂ c.D c.L w v) (q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)) (y : c.A.Lifts)
    (h : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a)) (g : LocalGL4 v) :
    ∃ (q' : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)) (y' : c.A.Lifts), Rel (lw.inc g) q q' ∧ c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q' (spm c.𝒪.subtype ≫ y'.1 ≫ c.a) ∧
      (g = 1 → q' = q ∧ y' = y) := by
  by_cases hg : g = 1
  · subst hg
    exact ⟨q, y, by rw [map_one]; exact (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 q, h, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨q', hq⟩ := hA c.k c.D c.Ω (c.sΩ.comp c.s₀) q (lw.inc g) (isUnit_discriminant_image c)
    obtain ⟨y₁, h₁, h₂⟩ := (all_good hR hA hL hE hD hJ hP hC lw g q q' hq).1 ⟨_, lift_f y, h⟩
    obtain ⟨y', rfl⟩ := has_lift y₁ h₁
    exact ⟨q', y', hq, h₂, fun e => absurd e hg⟩

theorem polarisationKernel_eq_of_at (hO : ObjAt) {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X}
    {u : NaiveModuliObject₃ c.i T} (h : c.toCx.At s x u) : KEq u.X u.u.pol c.i.t :=
  ((hO c.toCx).2.2.2.1 T s x u h).2.1

theorem exists_baseChange_of_at (hO : ObjAt) {T T' : Type} [CommRing T] [CommRing T'] {s : c.O₀ →+* T} {s' : c.O₀ →+* T'} (σ : T →+* T')
    {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T} {v : NaiveModuliObject₃ c.i T'} (h : c.toCx.At s x u) (h' : c.toCx.At s' (spm σ ≫ x) v)
    (e : σ.comp s = s') : ∃ g, IsBaseChangeUpToBundles σ u v g := by
  subst e
  exact ((hO c.toCx).2.2.1 T T' s σ x u v h).1 h'

theorem locallyOfFiniteType_structureMap₂ (c : Cy) : LocallyOfFiniteType c.S.f := by
  have := UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  have := c.S.cl
  show LocallyOfFiniteType (c.S.c ≫ c.S.π)
  infer_instance

theorem nonempty_model_at_integral_point₂ (hO : ObjAt) {q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)} {y : Sp c.𝒪 ⟶ c.S.X} (hy : Has c q y) {u : NaiveModuliObject₃ c.i c.κ}
    (hu : c.toCx.At c.sκ (spm (residue c.𝒪) ≫ y) u) : Nonempty (LocalAlgebraicModel c q u) := by
  have := locallyOfFiniteType_structureMap₂ c
  obtain ⟨T, _, _, _, ρ, _, sT, yT, hi, hn, hc, hz, hf⟩ := loc_ex c.algQ c.r c.nf c.S.f y hy.1
  obtain ⟨uT, hT⟩ := (hO c.toCx).1 T sT yT hf
  obtain ⟨u₁, ⟨θ, lv⟩, a₁⟩ := hy.2
  obtain ⟨g₁, n₁⟩ := exists_baseChange_of_at hO (c.𝒪.subtype.comp ρ) hT (s' := c.sΩ) (v := u₁) (by rw [specMap_comp_ringHom₃, Category.assoc, hz]; exact a₁)
    (by rw [RingHom.comp_assoc, hc])
  obtain ⟨gv, nv⟩ := exists_baseChange_of_at hO ((residue c.𝒪).comp ρ) hT (s' := c.sκ) (v := u) (by rw [specMap_comp_ringHom₃, Category.assoc, hz]; exact hu)
    (by rw [RingHom.comp_assoc, hc])
  exact ⟨{ T := T, ρ := ρ, inj := hi, nf := hn, uT := uT, hk := polarisationKernel_eq_of_at hO hT, hv := polarisationKernel_eq_of_at hO hu, u₁ := u₁, θ := θ, lv := lv,
           g₁ := g₁, n₁ := n₁, gv := gv, nv := nv }⟩
end LocalRingModelExistence
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace LocalRingModelReduction
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG SpecMapAffineFactorization LocalRingModelLevel LocalRingModelExistence

variable {c : Cy} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {w : c.D.I}

theorem l_zero (c : Cy) : (c.L.l : c.κ) = 0 := by
  have h : ((c.L.l : ℕ) : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : ¬ IsUnit (c.r (c.L.l : c.O₀)) := fun hu => (mem_maximalIdeal _).1 h (isUnit_of_map_unit c.r _ hu)
  have := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 h2)
  simpa using this

theorem t_pos (c : Cy) : 0 < c.i.t := by have := c.i.ht; omega

theorem isBoundedDenominator_zero_one (l : ℕ) : IsBoundedDenominator₂ l 0 (1 : LocalGL4 v) := by
  have h : ∀ i j, Valued.v (((l : DefiniteUnitaryGroup.Ew E v)) ^ 0 * (1 : LocalGL4 v).val i j) ≤ 1 := fun i j => by
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  exact ⟨h, by simpa using h⟩

theorem rel_one (hR : RelCalc) (lw : LocalDataAtPlace₂ c.D c.L w v) (q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)) : Rel (lw.inc 1) q q := by
  rw [map_one]; exact (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 q

theorem cmp_core (hO : ObjAt) {u : NaiveModuliObject₃ c.i c.κ} {x : Sp c.κ ⟶ c.S.X} (hx : c.toCx.At c.sκ x u) (ε : Hom u.X u.X)
    (atPlace₃ : c.L.AtW w 0 (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u) (pcl u) (pcl u) ε) (hl : Lvl (c.L.l ^ 0) u u ε) :
    IsBaseChangeUpToBundles (RingHom.id _) u u (Hom.m ε) := by
  obtain ⟨f', hf⟩ := atPlace₃.qi
  have hf0 : Hom.comp f' ε = Hom.id u.X := by
    have h := hf
    simp only [SplitPlaceIdempotents₂.mul, mul_zero, pow_zero, one_nsmul] at h
    exact h
  have hf2 := (UnitaryShimuraModels.isogOf_holds c.κ c.D.g u.X u.X ε f' 1 one_pos (hf0.trans (one_nsmul _).symm)).2
  have hf3 : Hom.comp ε f' = Hom.id u.X := hf2.trans (one_nsmul _)
  have hi : IsIso (Hom.m ε) := ⟨Hom.m f', congrArg Hom.m hf0, congrArg Hom.m hf3⟩
  have hm : Mult (pcl u) (pcl u) ε (c.L.l ^ (2 * 0)) := atPlace₃.mult
  rw [mul_zero, pow_zero] at hm
  have e : c.L.l ^ 0 • ε = ε := by rw [pow_zero, one_nsmul]
  exact ((hO c.toCx).2.2.2.2.1 c.κ c.sκ x x u u ε 0 hx hx hi atPlace₃.lin hm (e.symm ▸ hl)).2

theorem cmp (hO : ObjAt) (hS : SpecializationMapOntoTorsion) (hM : IsogenyReductionAlgebraicModels₂) (hR : RelCalc) (lw : LocalDataAtPlace₂ c.D c.L w v) {q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)}
    {u : NaiveModuliObject₃ c.i c.κ} (m m₀ : LocalAlgebraicModel c q u) {sp sp₀ : c.D.V →+ u.X.P c.κ} (hs : m.spc sp) (hs₀ : m₀.spc sp₀)
    {x : Sp c.κ ⟶ c.S.X} (hx : c.toCx.At c.sκ x u) :
    ∃ ε : Hom u.X u.X, (∀ y, Hom.app ε _ (sp y) = sp₀ y) ∧ IsBaseChangeUpToBundles (RingHom.id _) u u (Hom.m ε) := by
  obtain ⟨ε, h1, h2⟩ := hM c.k c.D c.L w E v lw c.Ω (c.sΩ.comp c.s₀) c.𝒪 m.T m₀.T m.ρ m₀.ρ c.i.t q q (m.toModel₃ sp hs)
    (m₀.toModel₃ sp₀ hs₀) 1 0 c.algQ (l_zero c) m.nf m₀.nf c.ht (t_pos c) (rel_one hR lw q) (isBoundedDenominator_zero_one _)
  have hl : Lvl (c.L.l ^ 0) u u ε := lvl_of hS m m₀ hs hs₀ lw 1 0 (isBoundedDenominator_zero_one _) ε h1
  have h3 : ∀ y, Hom.app ε _ (sp y) = sp₀ y := fun y => by
    have := h1 y
    rw [map_one, one_smul, pow_zero, one_smul] at this
    exact this
  exact ⟨ε, h3, cmp_core hO hx ε h2.atPlace₃ hl⟩

@[reducible] def mk₂ {q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)} {u : NaiveModuliObject₃ c.i c.κ} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
    (ρ : T →+* c.𝒪) [IsLocalHom ρ] (hi : Function.Injective ρ) (hn : HasValuesInNumberField ρ) {uT : NaiveModuliObject₃ c.i T}
    (hk : KEq uT.X uT.u.pol c.i.t) (hv : KEq u.X u.u.pol c.i.t) {u₁ : NaiveModuliObject₃ c.i c.Ω} {θ : Hom q.X u₁.X} (lv : IsLevelImageBy c.i q u₁ θ)
    {g₁ : u₁.X.A ⟶ uT.X.A} (n₁ : IsBaseChangeUpToBundles (c.𝒪.subtype.comp ρ) uT u₁ g₁) {gv : u.X.A ⟶ uT.X.A}
    (nv : IsBaseChangeUpToBundles ((residue c.𝒪).comp ρ) uT u gv) : LocalAlgebraicModel c q u :=
  ⟨T, ρ, hi, hn, uT, hk, hv, u₁, θ, lv, g₁, n₁, gv, nv⟩

theorem red_core (hT : IsogenyReductionSameRing) {q q' : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)} {u u' : NaiveModuliObject₃ c.i c.κ} {T : Type} [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] (ρ : T →+* c.𝒪) [IsLocalHom ρ] (hi : Function.Injective ρ) (hn : HasValuesInNumberField ρ) {uT uT' : NaiveModuliObject₃ c.i T}
    (hk : KEq uT.X uT.u.pol c.i.t) (hk' : KEq uT'.X uT'.u.pol c.i.t) (hv : KEq u.X u.u.pol c.i.t) (hv' : KEq u'.X u'.u.pol c.i.t)
    {u₁ u₁' : NaiveModuliObject₃ c.i c.Ω} {θ : Hom q.X u₁.X} {θ' : Hom q'.X u₁'.X} (lv : IsLevelImageBy c.i q u₁ θ) (lv' : IsLevelImageBy c.i q' u₁' θ')
    {g₁ : u₁.X.A ⟶ uT.X.A} {g₁' : u₁'.X.A ⟶ uT'.X.A} (n₁ : IsBaseChangeUpToBundles (c.𝒪.subtype.comp ρ) uT u₁ g₁)
    (n₁' : IsBaseChangeUpToBundles (c.𝒪.subtype.comp ρ) uT' u₁' g₁') {gv : u.X.A ⟶ uT.X.A} {gv' : u'.X.A ⟶ uT'.X.A}
    (nv : IsBaseChangeUpToBundles ((residue c.𝒪).comp ρ) uT u gv) (nv' : IsBaseChangeUpToBundles ((residue c.𝒪).comp ρ) uT' u' gv') (φT : Hom uT.X uT'.X)
    (φ₁ : Hom u₁.X u₁'.X) (φ : Hom u.X u'.X) (h₁ : Hom.m φ₁ ≫ g₁' = g₁ ≫ Hom.m φT) (h₂ : Hom.m φ ≫ gv' = gv ≫ Hom.m φT)
    {sp : c.D.V →+ u.X.P c.κ} {sp' : c.D.V →+ u'.X.P c.κ} (hs : (mk₂ ρ hi hn hk hv lv n₁ nv).spc sp)
    (hs' : (mk₂ ρ hi hn hk' hv' lv' n₁' nv').spc sp') (lw : LocalDataAtPlace₂ c.D c.L w v) (δ : LocalGL4 v) (hrel : Rel (lw.inc δ) q q')
    (hB : IsBoundedDenominator₂ c.L.l 1 δ)
    (hatt : ∀ y, Hom.app φ₁ _ (Hom.app θ _ (q.μ.η (lw.inc δ • y))) = Hom.app θ' _ (q'.μ.η (c.L.l • y))) :
    IsRed c.L w 1 δ (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl _) (pcl _) (sp.comp lw.ι₁) (sp.comp lw.ι₂) (sp'.comp lw.ι₁)
      (sp'.comp lw.ι₂) φ := by
  have : IsIso (Hom.m θ') := lv'.1
  obtain ⟨ι', hι⟩ := UnitaryShimuraModels.Lvc.exists_inv θ'
  have hback : ∀ (x : q'.X.P c.Ω), Hom.app ι' _ (Hom.app θ' _ x) = x := fun x => Subtype.ext (by
    rw [Hom.app_val, Hom.app_val, hι, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have hq1 : ∀ y, Hom.app (Hom.comp ι' (Hom.comp φ₁ θ)) _ (q.μ.η (lw.inc δ • y)) = q'.μ.η (c.L.l ^ 1 • y) := fun y => by
    rw [Hom.comp_app, Hom.comp_app, hatt, hback, pow_one]
  have hq2 : Hom.m (Hom.comp ι' (Hom.comp φ₁ θ)) ≫ (Hom.m θ' ≫ g₁') = (Hom.m θ ≫ g₁) ≫ Hom.m φT := by
    rw [Hom.comp_m, Hom.comp_m, hι, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, h₁, Category.assoc]
  exact (hT c.k c.D c.L w E v lw c.Ω (c.sΩ.comp c.s₀) c.𝒪 T ρ c.i.t q q' ((mk₂ ρ hi hn hk hv lv n₁ nv).toModel₃ sp hs)
    ((mk₂ ρ hi hn hk' hv' lv' n₁' nv').toModel₃ sp' hs') δ 1 (Hom.comp ι' (Hom.comp φ₁ θ)) φT φ hi c.ht (t_pos c) hrel hB hq1 hq2 h₂).2.2

theorem eq_specMap_of_subtype_comp_eq {O₀ : Type} [CommRing O₀] {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} (f : Sp 𝒪 ⟶ Sp O₀) (r : O₀ →+* 𝒪)
    (h : spm 𝒪.subtype ≫ f = spm (𝒪.subtype.comp r)) : f = spm r := by
  obtain ⟨t, rfl⟩ : ∃ t : O₀ →+* 𝒪, f = spm t := ⟨(Spec.preimage f).hom, (Spec.map_preimage f).symm⟩
  rw [← specMap_comp_ringHom₃] at h
  have := specMap_injective₁₀ h
  congr 1
  exact RingHom.ext fun a => Subtype.ext (RingHom.congr_fun this a)

theorem locallyOfFiniteType_heckeCorrespondence₂ {j : ℕ} (J : HeckeCorrespondenceScheme₂ c.toCx w j) : LocallyOfFiniteType (J.c₂ ≫ c.S.f) := by
  have := locallyOfFiniteType_structureMap₂ c
  have := J.fin
  have e : J.c₂ = pullback.lift J.c₁ J.c₂ J.ov ≫ pullback.snd c.S.f c.S.f := (pullback.lift_snd _ _ _).symm
  rw [e, Category.assoc]
  infer_instance

theorem isRed_of_heckeCorrespondence_point (hO : ObjAt) (hS : SpecializationMapOntoTorsion) (hM : IsogenyReductionAlgebraicModels₂) (hT : IsogenyReductionSameRing) (hR : RelCalc) {q q' : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)}
    {u u' : NaiveModuliObject₃ c.i c.κ} (m : LocalAlgebraicModel c q u) (m' : LocalAlgebraicModel c q' u') {sp : c.D.V →+ u.X.P c.κ} {sp' : c.D.V →+ u'.X.P c.κ}
    (hs : m.spc sp) (hs' : m'.spc sp') (lw : LocalDataAtPlace₂ c.D c.L w v) {j : ℕ} (J : HeckeCorrespondenceScheme₂ c.toCx w j) (δ : LocalGL4 v) (hB : IsBoundedDenominator₂ c.L.l 1 δ)
    (z : Sp c.𝒪 ⟶ J.C) (φ : Hom u.X u'.X) (hpt : IsPt J c.sΩ (lw.inc δ) (spm c.𝒪.subtype ≫ z) q q')
    (hrep : J.Rep c.sκ (spm (residue c.𝒪) ≫ z) u u' φ) :
    IsRed c.L w 1 δ (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl _) (pcl _) (sp.comp lw.ι₁) (sp.comp lw.ι₂) (sp'.comp lw.ι₁)
      (sp'.comp lw.ι₂) φ := by
  obtain ⟨hrel, u₁, u₁', φ₁, ⟨θ, θ', lv, lv', hatt⟩, hrep₁⟩ := hpt
  have a₂ := J.at₂ hrep₁
  have a₁ := J.at₁ hrep₁
  have b₂ := J.at₂ hrep
  have b₁ := J.at₁ hrep
  have hz₀ : z ≫ J.c₂ ≫ c.S.f = spm c.r := eq_specMap_of_subtype_comp_eq _ c.r (by
    have := (hO c.toCx).2.1 _ _ _ _ a₂
    rw [Category.assoc, Category.assoc] at this
    exact this)
  have := locallyOfFiniteType_heckeCorrespondence₂ J
  obtain ⟨T, _, _, _, ρ, _, sT, zT, hi, hn, hc, hzT, hf⟩ := loc_ex c.algQ c.r c.nf (J.c₂ ≫ c.S.f) z hz₀
  obtain ⟨uT, aT⟩ := (hO c.toCx).1 T sT (zT ≫ J.c₂) (by rw [Category.assoc, hf])
  obtain ⟨uT', aT'⟩ := (hO c.toCx).1 T sT (zT ≫ J.c₁) (by rw [Category.assoc, J.ov, hf])
  obtain ⟨φT, hφT⟩ := J.ex sT zT uT uT' aT aT'
  have eΩ : (c.𝒪.subtype.comp ρ).comp sT = c.sΩ := by rw [RingHom.comp_assoc, hc]
  have eκ : ((residue c.𝒪).comp ρ).comp sT = c.sκ := by rw [RingHom.comp_assoc, hc]
  have zΩ : spm (c.𝒪.subtype.comp ρ) ≫ zT = spm c.𝒪.subtype ≫ z := by rw [specMap_comp_ringHom₃, Category.assoc, hzT]
  have zκ : spm ((residue c.𝒪).comp ρ) ≫ zT = spm (residue c.𝒪) ≫ z := by rw [specMap_comp_ringHom₃, Category.assoc, hzT]
  obtain ⟨g₁, n₁⟩ := exists_baseChange_of_at hO (c.𝒪.subtype.comp ρ) aT (s' := c.sΩ) (v := u₁) (by rw [← Category.assoc, zΩ]; exact a₂) eΩ
  obtain ⟨g₁', n₁'⟩ := exists_baseChange_of_at hO (c.𝒪.subtype.comp ρ) aT' (s' := c.sΩ) (v := u₁') (by rw [← Category.assoc, zΩ]; exact a₁) eΩ
  obtain ⟨g₀, n₀⟩ := exists_baseChange_of_at hO ((residue c.𝒪).comp ρ) aT (s' := c.sκ) (v := u) (by rw [← Category.assoc, zκ]; exact b₂) eκ
  obtain ⟨g₀', n₀'⟩ := exists_baseChange_of_at hO ((residue c.𝒪).comp ρ) aT' (s' := c.sκ) (v := u') (by rw [← Category.assoc, zκ]; exact b₁) eκ
  have hk := polarisationKernel_eq_of_at hO aT
  have hk' := polarisationKernel_eq_of_at hO aT'
  have hv := polarisationKernel_eq_of_at hO b₂
  have hv' := polarisationKernel_eq_of_at hO b₁
  obtain ⟨sp₀, hs₀⟩ := (mk₂ ρ hi hn hk hv lv n₁ n₀).exists_specialisation₂ hS
  obtain ⟨sp₀', hs₀'⟩ := (mk₂ ρ hi hn hk' hv' lv' n₁' n₀').exists_specialisation₂ hS
  obtain ⟨ε, he, hne⟩ := cmp hO hS hM hR lw m _ hs hs₀ b₂
  obtain ⟨ε', he', hne'⟩ := cmp hO hS hM hR lw m' _ hs' hs₀' b₁
  have nv := levelBaseChange_precomp n₀ hne
  have nv' := levelBaseChange_precomp n₀' hne'
  have hs₁ : (mk₂ ρ hi hn hk hv lv n₁ nv).spc sp := fun y => by
    obtain ⟨x, h1, h2, h3⟩ := hs₀ y
    refine ⟨x, h1, h2, h3.trans ?_⟩
    rw [← he y, Hom.app_val, Category.assoc]
  have hs₁' : (mk₂ ρ hi hn hk' hv' lv' n₁' nv').spc sp' := fun y => by
    obtain ⟨x, h1, h2, h3⟩ := hs₀' y
    refine ⟨x, h1, h2, h3.trans ?_⟩
    rw [← he' y, Hom.app_val, Category.assoc]
  obtain ⟨φ₂, h₂⟩ := UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ n₁.1 n₁'.1 φT
  obtain ⟨φ₃, h₃⟩ := UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ nv.1 nv'.1 φT
  have r₂ := J.bc (c.𝒪.subtype.comp ρ) u₁ u₁' φ₂ g₁ g₁' hφT n₁ n₁' h₂
  have r₃ := J.bc ((residue c.𝒪).comp ρ) u u' φ₃ _ _ hφT nv nv' h₃
  rw [eΩ, zΩ] at r₂
  rw [eκ, zκ] at r₃
  have e₂ : φ₁ = φ₂ := (J.eq_iff hrep₁ r₂).1 rfl
  have e₃ : φ = φ₃ := (J.eq_iff hrep r₃).1 rfl
  subst e₂ e₃
  exact red_core hT ρ hi hn hk hk' hv hv' lv lv' n₁ n₁' nv nv' φT φ₁ φ h₂ h₃ hs₁ hs₁' lw δ hrel hB hatt
structure InfiniteLevelIntegralPoint (c : Cy) : Type 1 where
  q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)
  y : c.A.Lifts
  h : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a)

theorem reduction_comp_eq_specMap_residue_comp {c : Cy} (y : c.A.Lifts) : y.red.1 ≫ c.ia = spm (residue c.𝒪) ≫ y.1 ≫ c.a := by
  have := c.A.sqs.lift_fst (spm (residue c.𝒪) ≫ y.1) (𝟙 _) (by rw [Category.assoc, y.2]; simp)
  show (c.A.sqs.lift _ _ _) ≫ c.A.i ≫ c.a = _
  rw [← Category.assoc, this, Category.assoc]

theorem κ_over {c : Cy} (y : c.A.Lifts) : (spm (residue c.𝒪) ≫ y.1 ≫ c.a) ≫ c.S.f = spm c.sκ := by
  rw [Category.assoc, lift_f, specMap_comp_ringHom₃]
end LocalRingModelReduction
open LocalRingModelReduction LocalRingModelExistence LocalRingModelLevel _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels (spm)

theorem reductionSystemExists_of_heckeCorrespondence (hO : ObjAt) (hA : Act) (hE : Entry) (hR : RelCalc) (hL : LevelStructureCalculus) (hS : SpecializationMapOntoTorsion) (hT : IsogenyReductionSameRing) (hM : IsogenyReductionAlgebraicModels₂)
    (hD : IsogenyLatticeDictionary₂) (hLat : HeckeTypeLattices) (hJ : HeckeCorrespondenceExists₃) (hP : HeckeCorrGeometricPoints) (hC : HeckeCorrIntegralPoints) : ReductionSystemExists := by
  intro c w E _ _ v lw
  have hn := next_ex hR hA hL hE hD hJ hP hC lw
  choose tq ty h₁ h₂ h₃ using fun p : InfiniteLevelIntegralPoint c × LocalGL4 v => hn p.1.q p.1.y p.1.h p.2
  have hu : ∀ p, ∃ u : NaiveModuliObject₃ c.i c.κ, c.toCx.At c.sκ (spm (residue c.𝒪) ≫ (ty p).1 ≫ c.a) u :=
    fun p => (hO c.toCx).1 _ _ _ (κ_over (ty p))
  choose u hu using hu
  have hm : ∀ p, Nonempty (LocalAlgebraicModel c (tq p) (u p)) := fun p => nonempty_model_at_integral_point₂ hO ⟨lift_f _, h₂ p⟩ (hu p)
  let m := fun p => (hm p).some
  choose sp hs using fun p => (m p).exists_specialisation₂ hS
  have hR' := hR c.k c.D c.Ω (c.sΩ.comp c.s₀)
  have hrel : ∀ (p : InfiniteLevelIntegralPoint c × LocalGL4 v) δ, Rel (lw.inc δ) (tq p) (tq (p.1, p.2 * δ)) := fun p δ => by
    have := hR'.2.1 _ _ _ _ _ (hR'.2.2.1 _ _ _ (h₁ p)) (h₁ (p.1, p.2 * δ))
    rwa [map_mul, inv_mul_cancel_left] at this
  haveI : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
  exact ⟨{
    P := InfiniteLevelIntegralPoint c × LocalGL4 v
    act := fun p g => (p.1, p.2 * g)
    act_one := fun p => Prod.ext rfl (mul_one _)
    act_mul := fun p a b => Prod.ext rfl (mul_assoc _ _ _).symm
    tpt := tq
    rel := hrel
    pt := ty
    gen := h₂
    surj := fun y q h => ⟨(⟨q, y, h⟩, 1), (h₃ (⟨q, y, h⟩, 1) rfl).1, (h₃ (⟨q, y, h⟩, 1) rfl).2⟩
    u := u
    holds_at_field := fun p => by
      show c.toCx.At c.sκ ((ty p).red.1 ≫ c.ia) (u p)
      rw [reduction_comp_eq_specMap_residue_comp]; exact hu p
    pol := fun p => ((hO c.toCx).2.2.2.1 c.κ c.sκ _ _ (hu p)).2.2
    rk := fun p => (hO c.toCx).2.2.2.2.2.2 c.κ c.sκ _ _ (hu p)
    sp := sp
    sp₁ := fun p => (((hS c.k c.D c.Ω _ c.𝒪 (m p).T (m p).ρ c.i.t (tq p)).2 ((m p).toModel₃ (sp p) (hs p))).2.2.2.2 c.L w E v lw).1
    sp₂ := fun p => (((hS c.k c.D c.Ω _ c.𝒪 (m p).T (m p).ρ c.i.t (tq p)).2 ((m p).toModel₃ (sp p) (hs p))).2.2.2.2 c.L w E v lw).2
    isog := fun p δ r hb => by
      obtain ⟨φ, h, hred⟩ := hM c.k c.D c.L w E v lw c.Ω _ c.𝒪 (m p).T (m (p.1, p.2 * δ)).T (m p).ρ (m (p.1, p.2 * δ)).ρ c.i.t
        (tq p) (tq (p.1, p.2 * δ)) ((m p).toModel₃ (sp p) (hs p)) ((m (p.1, p.2 * δ)).toModel₃ (sp _) (hs _)) δ r c.algQ (l_zero c)
        (m p).nf (m _).nf c.ht (t_pos c) (hrel p δ) hb
      exact ⟨φ, hred, lvl_of hS (m p) (m _) (hs p) (hs _) lw δ r hb φ h⟩
    redJ := fun j J p _ h4 δ hδ z φ hpt hrep =>
      isRed_of_heckeCorrespondence_point hO hS hM hT hR (m p) (m _) (hs p) (hs _) lw J δ ((hLat E v c.L.l lw.deg).2.1 j h4 δ hδ).1 z φ hpt hrep }⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
