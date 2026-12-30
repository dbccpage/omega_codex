import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ModuliSchemeExistence
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionClopen
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PolarizationKernel
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md
namespace CorrespondenceObjectBaseChange
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T T' : Type} [CommRing T] [CommRing T']
theorem moduliBaseChange_of_naiveBaseChange {σ : T →+* T'} {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A} (h : IsBaseChangeUpToBundles σ u v g) :
    MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism σ u v g :=
  ⟨⟨h.1, (locIso_iff v.u.f (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).1 h.2.2.1, h.2.2.2.1⟩, h.2.1,
    h.2.2.2.2⟩
theorem naiveBaseChange_of_moduliBaseChange {σ : T →+* T'} {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A} (h : MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism σ u v g) :
    IsBaseChangeUpToBundles σ u v g :=
  ⟨h.b.bc, h.ι, (locIso_iff v.u.f (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).2 h.b.li, h.b.P, h.Q⟩
theorem moduliBaseChange_of_baseChange₂ {σ : T →+* T'} {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A} (h : u.IsNaiveObjectBaseChange₃ σ v g) :
    MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism σ u v g :=
  ⟨⟨h.1, PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩
theorem moduliBaseChange_unique_iso {σ : T →+* T'} {u : NaiveModuliObject₃ i T} {v v' : NaiveModuliObject₃ i T'} {a : v.X.A ⟶ u.X.A} {b : v'.X.A ⟶ u.X.A}
    (h : MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism σ u v a) (h' : MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism σ u v' b) : ∃ θ, MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism (RingHom.id T') v v' θ := by
  obtain ⟨θ, e, hθ⟩ := h.b.cancel (ψ := RingHom.id T') h'.b (RingHom.id_comp _)
  obtain ⟨-, w, -⟩ := isBaseChange_id_iff.1 hθ.bc
  have w' : θ ≫ v.X.f = v'.X.f := w
  refine ⟨θ, hθ, fun c => h.b.bc.pb.hom_ext ?_ ?_, fun j => h.b.bc.pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc, e, h'.ι, Category.assoc, h.ι, ← Category.assoc, e]
  · rw [Category.assoc, Category.assoc, w', Hom.over, Hom.over, w']
  · rw [Category.assoc, e, h'.Q, Category.assoc, h.Q, AbS.specMap_id₁₀, Category.id_comp]
  · rw [Category.assoc, Category.assoc, w', (v'.Q j).2, (v.Q j).2, AbS.specMap_id₁₀]; simp
theorem pt_comp_of_moduliBaseChange (hO : ObjectBaseChangeCompatibility) {R : Type} [CommRing R] (S : Mod i R) (s : R →+* T) (σ : T →+* T') {u : NaiveModuliObject₃ i T}
    {v : NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A} (h : MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism σ u v g) : S.pt (σ.comp s) v = spm σ ≫ S.pt s u := by
  obtain ⟨u', gA, hb⟩ := (hO k D T T' σ).1 i u
  rw [← S.pt_bc s σ u u' gA hb, S.pt_iff]
  exact MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism.iso_iff.2 (moduliBaseChange_unique_iso (moduliBaseChange_of_baseChange₂ hb) h)
theorem coprime_zero {G : Type*} [AddCommGroup G] {a : G} {p q : ℕ} (h : Nat.Coprime p q) (hp : p • a = 0)
    (hq : q • a = 0) : a = 0 := by
  have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hp) (addOrderOf_dvd_of_nsmul_eq_zero hq)
  rw [h] at this
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 this)
theorem level_eq {u u' : NaiveModuliObject₃ i T} (θ : Hom u.X u'.X) (N : ℕ) (hn : Nat.Coprime N i.n) (hm : Nat.Coprime N i.m)
    (h : Lvl N u u' (N • θ)) :
    (∀ j, (u.u.P j).1 ≫ Hom.m θ = (u'.u.P j).1) ∧ ∀ s, (u.Q s).1 ≫ Hom.m θ = (u'.Q s).1 := by
  refine ⟨fun j => ?_, fun s => ?_⟩
  · have e : Hom.app θ _ (show u.X.Pt (𝟙 _) from u.u.P j) - (show u'.X.Pt (𝟙 _) from u'.u.P j) = 0 := by
      refine coprime_zero hn ?_ ?_
      · have := h.1 j
        rw [Hom.app_nsmul] at this
        rw [smul_sub, this, sub_self]
      · have h1 : i.n • (show u.X.Pt (𝟙 _) from u.u.P j) = 0 := u.u.P_torsion j
        have h2 : i.n • (show u'.X.Pt (𝟙 _) from u'.u.P j) = 0 := u'.u.P_torsion j
        rw [smul_sub, h2, ← map_nsmul, h1, map_zero, sub_zero]
    have e2 := sub_eq_zero.1 e
    exact congrArg Subtype.val e2
  · have e : Hom.app θ _ (u.Q s) - u'.Q s = 0 := by
      refine coprime_zero hm ?_ ?_
      · have := h.2 s
        rw [Hom.app_nsmul] at this
        rw [smul_sub, this, sub_self]
      · rw [smul_sub, u'.Q_tors, ← map_nsmul, u.Q_tors, map_zero, sub_zero]
    have e2 := sub_eq_zero.1 e
    exact congrArg Subtype.val e2
theorem comp_neg_one {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (θ : Hom X Y) :
    Hom.comp θ (End.h (-1 : End X)) = Hom.comp (End.h (-1 : End Y)) θ := by
  have e1 : Hom.comp θ (End.h (-1 : End X)) + θ = 0 := by
    have := Hom.comp_add θ (End.h (-1 : End X)) (Hom.id X)
    rw [Hom.comp_id] at this
    rw [← this]
    have h0 : End.h (-1 : End X) + Hom.id X = 0 := neg_add_cancel (1 : End X)
    rw [h0, Hom.comp_zero]
  have e2 : Hom.comp (End.h (-1 : End Y)) θ + θ = 0 := by
    have := Hom.add_comp (End.h (-1 : End Y)) (Hom.id Y) θ
    rw [Hom.id_comp] at this
    rw [← this]
    have h0 : End.h (-1 : End Y) + Hom.id Y = 0 := neg_add_cancel (1 : End Y)
    rw [h0, Hom.zero_comp]
  exact add_right_cancel (e1.trans e2.symm)
theorem normalisation_pullback {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (θ : Hom X Y) {α β : End X} {α' β' : End Y}
    (h1 : Hom.comp θ (End.h α) = Hom.comp (End.h α') θ) (h2 : Hom.comp θ (End.h β) = Hom.comp (End.h β') θ)
    {c : Pic Y.A} (h : PullbackClassesLocallyEqual α' β' c) : PullbackClassesLocallyEqual α β (pbc (Hom.m θ) c) := by
  have e1 : em α ≫ Hom.m θ = Hom.m θ ≫ em α' := congrArg Hom.m h1
  have e2 : em β ≫ Hom.m θ = Hom.m θ ≫ em β' := congrArg Hom.m h2
  have := picPullback_mem_loc_of_mem_loc X.f (Hom.m θ) (𝟙 _) (by rw [Hom.over, Category.comp_id]) h
  rw [map_sub, picPullback_comp, picPullback_comp, ← e1, ← e2, ← picPullback_comp, ← picPullback_comp (em β)] at this
  exact this
theorem lineBundleIso_pullback_of_multiplier_one {u u' : NaiveModuliObject₃ i T} [IsNoetherianRing T] (θ : Hom u.X u'.X) (h1 : IsOrderLinearHom u.ι u'.ι θ)
    (h2 : Mult (pcl u) (pcl u') θ 1) : LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.u.pol) u.u.pol := by
  have hM := u.u.pol_isInvertible
  have hM' := u'.u.pol_isInvertible
  have hP := invertible_pullback (Hom.m θ) hM'
  have e : cl (pb (Hom.m θ) u'.u.pol) hP = pbc (Hom.m θ) (cl u'.u.pol hM') := cl_pullback₂ _ hM' hP
  have hs : _root_.UnitaryShimuraModels.AbS.SameCl u.X (pb (Hom.m θ) u'.u.pol) u.u.pol := (sameCl_iff hP hM).2 fun T t x y => by
    rw [e, bil_picPullback_eq_bil_app]
    exact (h2 T t x y).trans (one_smul ℕ _)
  have hN : _root_.UnitaryShimuraModels.Nrm u.X u.ι (D.a : D.O) (pb (Hom.m θ) u'.u.pol) := by
    have := (nrm_iff u'.ι (D.a : D.O) hM').1 u'.nrm
    refine (nrm_iff u.ι (D.a : D.O) hP).2 ?_
    rw [e]
    exact ⟨normalisation_pullback θ (comp_neg_one θ) (by exact (Hom.comp_id θ).trans (Hom.id_comp θ).symm) this.1,
      normalisation_pullback θ (h1 _) (h1 _) this.2⟩
  exact ((_root_.UnitaryShimuraModels.Done.rosCalc T D.g u.X D.O u.ι).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _ hP hM hs hN u.nrm
theorem clause3 (hO : ObjectBaseChangeCompatibility) (c : Cx) (T T' : Type) [CommRing T] [CommRing T'] (s : c.O₀ →+* T) (σ : T →+* T')
    (x : Sp T ⟶ c.S.X) (u : NaiveModuliObject₃ c.i T) (v : NaiveModuliObject₃ c.i T') (h : c.At s x u) :
    c.At (σ.comp s) (spm σ ≫ x) v ↔ ∃ g, IsBaseChangeUpToBundles σ u v g := by
  constructor
  · intro hv
    obtain ⟨u', gA, hb⟩ := (hO c.k c.D T T' σ).1 c.i u
    have e : c.S.pt (σ.comp s) v = c.S.pt (σ.comp s) u' := by
      rw [c.S.pt_bc s σ u u' gA hb, ← (show x ≫ c.S.c = c.S.pt s u from h)]
      exact hv.symm.trans (Category.assoc _ _ _)
    obtain ⟨θ, hθ⟩ := MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism.iso_iff.1 ((c.S.pt_iff _ v u').1 e)
    exact ⟨θ ≫ gA, naiveBaseChange_of_moduliBaseChange ((moduliBaseChange_of_baseChange₂ hb).comp hθ (RingHom.id_comp _))⟩
  · rintro ⟨g, hg⟩
    refine (Category.assoc _ _ _).trans ?_
    rw [pt_comp_of_moduliBaseChange hO c.S.toMod s σ (moduliBaseChange_of_naiveBaseChange hg)]
    exact congrArg (spm σ ≫ ·) h
theorem clause5 (c : Cx) (T : Type) [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T) (x x' : Sp T ⟶ c.S.X)
    (u u' : NaiveModuliObject₃ c.i T) (θ : Hom u.X u'.X) (m : ℕ) (hx : c.At s x u) (hx' : c.At s x' u') (h0 : IsIso (Hom.m θ))
    (h1 : IsOrderLinearHom u.ι u'.ι θ) (h2 : Mult (pcl u) (pcl u') θ 1) (h3 : Lvl (c.L.l ^ m) u u' (c.L.l ^ m • θ)) :
    x = x' ∧ IsBaseChangeUpToBundles (RingHom.id T) u' u (Hom.m θ) := by
  have hl := lineBundleIso_pullback_of_multiplier_one θ h1 h2
  obtain ⟨h4, h5⟩ := level_eq θ _ (Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd c.L.prime).2 c.hn))
    (Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd c.L.prime).2 c.hm)) h3
  have hi : u.Iso u' := ⟨θ, h0, h1, hl, h4, h5⟩
  have := c.S.cl
  refine ⟨(cancel_mono c.S.c).1 ?_, isBaseChange_id_iff.2 ⟨h0, Hom.over θ, θ.2⟩, fun b => congrArg Hom.m (h1 b), hl,
    fun j => ?_, fun j => ?_⟩
  · exact hx.trans (((c.S.pt_iff s u u').2 hi).trans hx'.symm)
  · rw [AbS.specMap_id₁₀, Category.id_comp]; exact h4 j
  · rw [AbS.specMap_id₁₀, Category.id_comp]; exact h5 j
theorem clause6 (c : Cx) (T : Type) [CommRing T] (u v : NaiveModuliObject₃ c.i T) (g : v.X.A ⟶ u.X.A) (h : IsBaseChangeUpToBundles (RingHom.id T) u v g) :
    ∃ θ : Hom v.X u.X, Hom.m θ = g ∧ IsIso g ∧ IsOrderLinearHom v.ι u.ι θ ∧ Mult (pcl v) (pcl u) θ 1 ∧ Lvl 1 v u θ := by
  obtain ⟨hb, hl, hp, hP, hQ⟩ := h
  obtain ⟨h0, w, hh⟩ := isBaseChange_id_iff.1 hb
  let θ : Hom v.X u.X := ⟨⟨g, w⟩, hh⟩
  have hM := u.u.pol_isInvertible
  have hM' := v.u.pol_isInvertible
  refine ⟨θ, rfl, h0, fun b => Hom.ext' (hl b), fun T t x y => ?_,
    fun j => ?_, fun s => ?_⟩
  · have h1 := (locIso_iff v.X.f (invertible_pullback g hM) hM').1 hp
    have e : cl (pb g u.u.pol) (invertible_pullback g hM) = pbc g (cl u.u.pol hM) := cl_pullback₂ _ hM _
    rw [e] at h1
    have h2 := bil_of_mem_loc h1 x y
    rw [bil_sub, sub_eq_zero] at h2
    rw [one_smul, ← bil_picPullback_eq_bil_app θ]
    exact h2
  · have := hP j
    rw [AbS.specMap_id₁₀, Category.id_comp] at this
    rw [one_nsmul]
    exact Subtype.ext this
  · have := hQ s
    rw [AbS.specMap_id₁₀, Category.id_comp] at this
    rw [one_nsmul]
    exact Subtype.ext this
end CorrespondenceObjectBaseChange
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NumberField IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq lieEx_holds lieD_holds lieBC_holds)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md _root_.UnitaryShimuraModels.Obj
namespace KottwitzConditionOnFibres
variable {T : Type} [CommRing T] {g : ℕ}
def KernelEqTorsionOverRing (X : AbS T g) (M : X.A.Modules) (t : ℕ) {Ω : Type} [CommRing Ω] (φ : T →+* Ω) : Prop :=
  ∃ (X' : AbS Ω g) (gA : X'.A ⟶ X.A) (L' : X'.A.Modules), IsBC φ X X' gA ∧ Inv L' ∧ LocallyIsomorphicOnBase X' (pb gA M) L' ∧
    KEq X' L' t
theorem memKernel_iff_smul_eq_zero {X : AbS T g} {M : X.A.Modules} (hM : Inv M) {t : ℕ} {Ω : Type} [CommRing Ω] [Algebra T Ω]
    (h : KernelEqTorsionOverRing X M t (algebraMap T Ω)) {S : Type} [CommRing S] [Algebra T S] [Algebra Ω S] [IsScalarTower T Ω S]
    (z : X.P S) : Polarisation.MemKernel X.f X.L M _ z ↔ t • z = 0 := by
  obtain ⟨X', gA, L', hb, hL', hi, hk⟩ := h
  have hs : spm (algebraMap Ω S) ≫ spm (algebraMap T Ω) = spm (algebraMap T S) := by
    rw [← _root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, ← IsScalarTower.algebraMap_eq]
  obtain ⟨y, rfl⟩ := exists_pu_eq hb _ _ hs z
  rw [← memKernel_baseChange_iff hb hM hL' hi, ← map_nsmul, ← map_zero (pu hb _ _ hs), (pushforwardPoint_injective hb _ _ hs).eq_iff]
  exact hk S y
theorem spec_map_includeRight_comp {C Ω : Type} [CommRing C] [Algebra T C] [CommRing Ω] [Algebra T Ω] :
    spm (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := C)).toRingHom ≫ spm (algebraMap T C) =
      spm (algebraMap T (Ω ⊗[T] C)) := by
  rw [← _root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂]; congr 1
  exact (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := C)).comp_algebraMap
theorem exists_lift_of_localizations {X : AbS T g} {M : X.A.Modules} (hM : Inv M) {K : SmallScheme₄} (ι : K ⟶ X.A) [IsClosedImmersion ι]
    (hK : ∀ (R : Type) [CommRing R] (s : Sp R ⟶ Sp T) (x : X.Pt s),
      (∃ k : Sp R ⟶ K, k ≫ ι = x.1) ↔ Polarisation.MemKernel X.f X.L M s x)
    {B : Type} [CommRing B] [Algebra T B] (j : Sp B ⟶ X.A)
    (hj : j ≫ X.f = spm (algebraMap T B)) {t : ℕ} (ht : t • (show X.P B from ⟨j, hj⟩) = 0)
    (Fam : ∀ (m : Ideal T) [m.IsMaximal], KernelEqTorsionOverRing X M t (algebraMap T (Localization.AtPrime m))) :
    ∃ k : Sp B ⟶ K, k ≫ ι = j := by
  obtain ⟨J, hJ⟩ := _root_.UnitaryShimuraModels.Md.IsClosedCondition.of_closed (pullback.snd ι j) inferInstance
  have hJ0 : J = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
    by_contra ha0
    have hne : LinearMap.ker (LinearMap.toSpanSingleton T B a) ≠ ⊤ := fun h => ha0 (by
      have : (1 : T) ∈ LinearMap.ker (LinearMap.toSpanSingleton T B a) := h ▸ Submodule.mem_top
      simpa using this)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let Ω := Localization.AtPrime m
    let inc := (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := B)).toRingHom
    have hz : t • Pt.res X (spm inc) spec_map_includeRight_comp (show X.P B from ⟨j, hj⟩) = 0 := by rw [← map_nsmul, ht, map_zero]
    obtain ⟨k, hk⟩ := (hK _ _ _).2 ((memKernel_iff_smul_eq_zero hM (Fam m) (S := Ω ⊗[T] B) _).2 hz)
    have hk' : k ≫ ι = spm inc ≫ j := hk
    have h3 := (hJ (Ω ⊗[T] B) inc).1 ⟨pullback.lift k (spm inc) hk', pullback.lift_snd _ _ _⟩
    have h4 : TensorProduct.mk T Ω B 1 a = 0 := h3 ha
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff m.primeCompl (TensorProduct.mk T Ω B 1)).1 h4
    have hc' : (c : T) • a = 0 := hc
    exact c.2 (hle (by simpa using hc'))
  obtain ⟨y, hy⟩ := (hJ B (RingHom.id B)).2 (hJ0 ▸ bot_le)
  refine ⟨y ≫ pullback.fst ι j, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hy, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp]
namespace Rank
open Polynomial
variable {T' : Type} [CommRing T'] [Algebra T T'] {V : Type} [AddCommGroup V] [Module T V]
  {V' : Type} [AddCommGroup V'] [Module T' V']
theorem conj_aeval (e : T' ⊗[T] V ≃ₗ[T'] V') (A : Module.End T V) (q : T[X]) :
    Φ e (aeval A q) = aeval (Φ e A) (q.map (algebraMap T T')) := by
  rw [aeval_def, aeval_def, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun t => Φ_alg e t
theorem idem_rel {P : Module.End T V} (hP : IsIdempotentElem P) :
    (P - algebraMap T _ 1) * (P - algebraMap T _ 0) = 0 := by
  rw [map_zero, sub_zero, map_one, sub_mul, one_mul, hP.eq, sub_self]
theorem range_idem {P : Module.End T V} (hP : IsIdempotentElem P) :
    LinearMap.ker (P - algebraMap T _ 1) = LinearMap.range P := by
  rw [ker_eq_range P 1 0 (by simp) (idem_rel hP), map_zero, sub_zero]
theorem rank_eigenspace_baseChange₂ {k : Type} [Field k] [NumberField k] (D : Dat k) [Module.Finite T V] [Module.Projective T V]
    (e : T' ⊗[T] V ≃ₗ[T'] V') (s : 𝓞 k →+* T) (Dv : D.O →+* Module.End T V)
    (hs : IsUnit (s D.dis)) (j : D.I) (p : PrimeSpectrum T') :
    Module.rankAtStalk (LinearMap.ker (Φ e (Dv D.α) - algebraMap T T' (s (D.τ j D.α)) • (1 : Module.End T' V'))) p =
      Module.rankAtStalk (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T V)))
        (p.comap (algebraMap T T')) := by
  obtain ⟨q, hq0, hq1⟩ := Adm.LagrangeEigenspaceKernel.lagrange_poly D s Dv hs j
  have hP := Adm.LagrangeEigenspaceKernel.ker_lagrange _ _ _ hq0 hq1
  have hP' := Adm.LagrangeEigenspaceKernel.ker_lagrange (Φ e (Dv D.α)) (algebraMap T T' (s (D.τ j D.α))) (q.map (algebraMap T T'))
    (by rw [← Polynomial.map_X (algebraMap T T'), ← Polynomial.map_C, ← Polynomial.map_sub, ← Polynomial.map_mul,
      ← conj_aeval, hq0, map_zero])
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hq1, map_one])
  rw [hP'.2, ← conj_aeval, ← range_idem (hP.1.map (Φ e)), ← map_one (algebraMap T T'),
    rank_base_change e _ 1 0 (by simp) (idem_rel hP.1) p, range_idem hP.1, ← hP.2]
end Rank
variable {k : Type} [Field k] [NumberField k]
theorem kottwitz_of_fields (D : Dat k) (s : 𝓞 k →+* T) (hs : IsUnit (s D.dis)) (X : AbS T D.g) (ι : D.O →+* End X)
    (H : ∀ p : PrimeSpectrum T, ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω) (X' : AbS Ω D.g) (ι' : D.O →+* End X')
      (gA : X'.A ⟶ X.A), (⊥ : PrimeSpectrum Ω).comap φ = p ∧ IsBC φ X X' gA ∧
      (∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) ∧ KottwitzCondition₃ D (φ.comp s) X' ι') : KottwitzCondition₃ D s X ι := by
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds T D.g X
  obtain ⟨Dv, hD⟩ := diffHom lieD_holds d ι
  refine ⟨d, Dv, hD, fun j p => ?_⟩
  obtain ⟨Ω, _, φ, X', ι', gA, hp, hb, hl, d', Dv', hD', hR⟩ := H p
  let _ := φ.toAlgebra
  obtain ⟨e, he⟩ := lieBC_holds T Ω D.g X X' gA hb d d'
  have h1 : ∀ b, Lie.IsDifferentialOf d' d' (End.h (ι' b)) (Φ e (Dv b)) := fun b => isDifferential_baseChange hb d d' e he (hl b) _ (hD b)
  have h2 : ∀ b, Φ e (Dv b) = Dv' b := fun b => (lieD_holds Ω D.g D.g X' X' d' d' _).unique (h1 b) (hD' b)
  rw [← hp]
  refine (Rank.rank_eigenspace_baseChange₂ D e s Dv hs j ⊥).symm.trans ?_
  rw [h2]
  exact hR j ⊥
end KottwitzConditionOnFibres
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NumberField IsLocalRing
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md _root_.UnitaryShimuraModels.Obj
namespace CorrespondenceLocalPoints
theorem at_local (hS : ShEx) (c : Cx) (T : Type) [CommRing T] [IsLocalRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X)
    (u : NaiveModuliObject₃ c.i T) (h : c.At s x u) : KottwitzCondition₃ c.D (s.comp c.s₀) u.X u.ι ∧ KEq u.X u.u.pol c.i.t := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x (closedPoint T)) (by simp)
  have hle : ⊤ ≤ x ⁻¹ᵁ U := fun p _ =>
    ((specializes_closedPoint (R := T) p).map x.continuous).mem_open U.isOpen hx
  exact ((hS c.k c.D c.i c.O₀ c.s₀ c.inj c.ok).2 c.S).2 T s u x U hU hle h
theorem base (hO : ObjectBaseChangeCompatibility) (hS : ShEx) (c : Cx) (T : Type) [CommRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X)
    (u : NaiveModuliObject₃ c.i T) (h : c.At s x u) (Ω : Type) [CommRing Ω] [IsLocalRing Ω] (φ : T →+* Ω) :
    ∃ (u' : NaiveModuliObject₃ c.i Ω) (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₃ φ u' gA ∧ KottwitzCondition₃ c.D ((φ.comp s).comp c.s₀) u'.X u'.ι ∧
      KEq u'.X u'.u.pol c.i.t := by
  obtain ⟨u', gA, hb⟩ := (hO c.k c.D T Ω φ).1 c.i u
  have hA : c.At (φ.comp s) (spm φ ≫ x) u' :=
    (CorrespondenceObjectBaseChange.clause3 hO c T Ω s φ x u u' h).2 ⟨gA, CorrespondenceObjectBaseChange.naiveBaseChange_of_moduliBaseChange (CorrespondenceObjectBaseChange.moduliBaseChange_of_baseChange₂ hb)⟩
  exact ⟨u', gA, hb, at_local hS c Ω _ _ u' hA⟩
theorem clause4 (hO : ObjectBaseChangeCompatibility) (hS : ShEx) (c : Cx) (T : Type) [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T)
    (x : Sp T ⟶ c.S.X) (u : NaiveModuliObject₃ c.i T) (h : c.At s x u) :
    KottwitzCondition₃ c.D (s.comp c.s₀) u.X u.ι ∧ KEq u.X u.u.pol c.i.t ∧ IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t := by
  have hM := u.u.pol_isInvertible
  have ht0 : 0 < c.i.t := by have := c.i.ht; omega
  have htu : IsUnit (c.i.t : T) := by simpa using c.ok.2.1.map s
  have hdis : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s
  have hK : KottwitzCondition₃ c.D (s.comp c.s₀) u.X u.ι := KottwitzConditionOnFibres.kottwitz_of_fields c.D _ hdis u.X u.ι fun p => by
    let φ := algebraMap T p.asIdeal.ResidueField
    obtain ⟨u', gA, hb, hk, -⟩ := base hO hS c T s x u h p.asIdeal.ResidueField φ
    refine ⟨p.asIdeal.ResidueField, inferInstance, φ, u'.X, u'.ι, gA, PrimeSpectrum.ext ?_, hb.1, hb.2.1, hk⟩
    show Ideal.comap φ ⊥ = p.asIdeal
    rw [← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
  have hE : KEq u.X u.u.pol c.i.t := of_fib u.X hM ht0 htu
    (fun ι _ hK _ _ _ _ j hj ht => KottwitzConditionOnFibres.exists_lift_of_localizations hM ι hK j hj ht fun m _ => by
      obtain ⟨u', gA, hb, -, hk⟩ := base hO hS c T s x u h (Localization.AtPrime m) (algebraMap T _)
      exact ⟨u'.X, gA, u'.u.pol, hb.1, u'.u.pol_isInvertible, locIso_of_iso _ hb.2.2.1, hk⟩)
    fun Ω _ _ φ => by
      obtain ⟨u', gA, hb, -, hk⟩ := base hO hS c T s x u h Ω φ
      exact ⟨u'.X, gA, u'.u.pol, hb.1, u'.u.pol_isInvertible, locIso_of_iso _ hb.2.2.1, hk⟩
  refine ⟨hK, hE, ⟨fun b S t y z => ?_, fun A _ _ y H => ?_⟩⟩
  · have := (rosati_iff_isRosatiFamily u.ι hM).1 u.ros (star b) S t y z
    rw [star_star] at this
    exact this.symm
  · exact (hE A y).1 ((inK_iff_pairing_eq_zero hM y).2 fun T' ψ z => by rw [bil_comm]; exact H T' ψ z)
theorem clause7 (hO : ObjectBaseChangeCompatibility) (hS : ShEx) (hK : LocalIsogenyCalculus₂) (hH : Height) (hR : RkCalc) (c : Cx) (κ : Type) [Field κ]
    [IsAlgClosed κ] (s : c.O₀ →+* κ) [IsLocalHom s] (x : Sp κ ⟶ c.S.X) (u : NaiveModuliObject₃ c.i κ) (h : c.At s x u) :
    c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u) := by
  obtain ⟨⟨d, Dv, hD, hr⟩, -, -⟩ := clause4 hO hS c κ s x u h
  let sk := s.comp c.s₀
  have h0 : ∀ a ∈ maximalIdeal c.O₀, s a = 0 := fun a ha => by
    by_contra h1
    exact (mem_maximalIdeal a).1 ha (isUnit_of_map_unit s a (IsUnit.mk0 _ h1))
  have hl : (c.L.l : κ) = 0 := by
    have := h0 _ c.ov.1
    simpa using this
  let ρ : c.D.I → c.D.O →+* κ := fun w => sk.comp (c.D.τ w)
  have he : ∀ w w', ρ w (c.L.e w') = if w = w' then 1 else 0 := fun w w' => by
    have := h0 _ (c.ov.2.2 w w')
    rw [map_sub, sub_eq_zero] at this
    refine this.trans ?_
    split_ifs <;> simp
  have hlv : ∀ y : d.V, (c.L.l : Module.End κ d.V) y = 0 := fun y => by
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul κ, hl, zero_smul]
  have rel : ∀ (b e b' : c.D.O) (n : ℤ), b * e = n * e + (c.L.l : c.D.O) * b' → ∀ v, Dv b (Dv e v) = (n : κ) • Dv e v :=
    fun b e b' n hb v => by
      have := congrArg (fun f => Dv f v) hb
      simp only [map_mul, map_add, map_intCast, map_natCast, LinearMap.add_apply, Module.End.mul_apply, hlv, add_zero,
        Module.End.intCast_apply] at this
      rw [this, Int.cast_smul_eq_zsmul]
  have rρ : ∀ (w : c.D.I) (b e b' : c.D.O) (n : ℤ), b * e = n * e + (c.L.l : c.D.O) * b' → ρ w e = 1 → ρ w b = n :=
    fun w b e b' n hb h1 => by
      have := congrArg (ρ w) hb
      simpa only [map_mul, map_add, map_intCast, map_natCast, h1, hl, zero_mul, add_zero, mul_one] using this
  have hww : ∀ w, ρ w (c.L.e w) = 1 := fun w => by rw [he, if_pos rfl]
  have key1 : ∀ w v, Dv (c.L.e w) v = v → Dv c.D.α v = ρ w c.D.α • v := fun w v hv => by
    obtain ⟨n, b', hb⟩ := c.L.split w c.D.α
    have r1 := rel _ _ _ _ hb v
    rw [hv] at r1
    rw [rρ w _ _ _ _ hb (hww w)]
    exact r1
  have hidem : ∀ w v, Dv (c.L.e w) (Dv (c.L.e w) v) = Dv (c.L.e w) v := fun w v => by
    obtain ⟨n, b', hb⟩ := c.L.split w (c.L.e w)
    rw [rel _ _ _ _ hb v, ← rρ w _ _ _ _ hb (hww w), hww w, one_smul]
  have hcomm : ∀ (b : c.D.O) v, Dv c.D.α (Dv b v) = Dv b (Dv c.D.α v) := fun b v => by
    have := congrArg (fun f => Dv f v) (mul_comm c.D.α b)
    simpa only [map_mul, Module.End.mul_apply] using this
  have hdist : ∀ w w', w ≠ w' → ρ w c.D.α - ρ w' c.D.α ≠ 0 := fun w w' hne heq => by
    have hu : IsUnit (sk c.D.dis) := c.ok.2.2.map s
    have hd : (c.D.τ w c.D.α - c.D.τ w' c.D.α) ∣ c.D.dis := by
      unfold Dat.dis
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)).trans
        (Finset.dvd_prod_of_mem (fun j => ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α))
          (Finset.mem_univ w))) _
    have h1 := isUnit_of_dvd_unit (map_dvd sk hd) hu
    rw [map_sub, show sk (c.D.τ w c.D.α) - sk (c.D.τ w' c.D.α) = 0 from heq] at h1
    exact not_isUnit_zero h1
  have key2 : ∀ w v, Dv c.D.α v = ρ w c.D.α • v → Dv (c.L.e w) v = v := fun w v hv => by
    have hz : ∀ w', w' ≠ w → Dv (c.L.e w') v = 0 := fun w' hne => by
      have y1 := key1 w' _ (hidem w' v)
      rw [hcomm, hv, map_smul] at y1
      have y2 : (ρ w c.D.α - ρ w' c.D.α) • Dv (c.L.e w') v = 0 := by rw [sub_smul, y1, sub_self]
      exact (smul_eq_zero.1 y2).resolve_left (hdist _ _ hne.symm)
    obtain ⟨b, hb⟩ := c.L.e_sum
    have h1 := congrArg (fun f => Dv f v) hb
    simp only [map_sum, LinearMap.sum_apply, map_add, map_one, map_mul, map_natCast, LinearMap.add_apply,
      Module.End.mul_apply, Module.End.one_apply, hlv, add_zero] at h1
    rwa [Finset.sum_eq_single w (fun w' _ hne => hz w' hne) (by simp)] at h1
  have hfin : ∀ w, Module.finrank κ (c.L.LieAtPlace w (underlyingSchemeWithAction u) d) = 2 := fun w => by
    obtain ⟨X', ⟨τ⟩⟩ := (hK.tw c.D.O c.D.I c.L c.D.g κ hl).1 1 (underlyingSchemeWithAction u)
    have hv := ((hK.dz c.D.O c.D.I c.L c.D.g κ hl w (underlyingSchemeWithAction u) X' τ d).2.2 Dv hD).2
    have e : c.L.LieAtPlace w (underlyingSchemeWithAction u) d = LinearMap.ker (Dv c.D.α - sk (c.D.τ w c.D.α) • (1 : Module.End κ d.V)) := by
      ext v
      rw [hv, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, Module.End.one_apply]
      exact ⟨key1 w v, key2 w v⟩
    rw [e]
    have := hr w ⊥
    rwa [Module.rankAtStalk_eq_finrank_of_free] at this
  exact ((hR c.D.O c.D.I c.L c.D.g κ hl (underlyingSchemeWithAction u)).1 d
    fun w => hH c.D.O c.D.I c.L c.D.g κ w (underlyingSchemeWithAction u) c.D.g_pos c.D.rk).1 hfin
end CorrespondenceLocalPoints
theorem objAt (hO : ObjectBaseChangeCompatibility) (hS : ShEx) (hK : LocalIsogenyCalculus₂) (hH : Height) (hR : RkCalc) : ObjAt := fun c =>
  ⟨fun T _ s x hx => let ⟨u, hu⟩ := c.S.pt_surj s (x ≫ c.S.c) ((Category.assoc _ _ _).trans hx); ⟨u, hu.symm⟩,
   fun T _ s x u h => by
    have h' : x ≫ c.S.c = c.S.pt s u := h
    show x ≫ c.S.c ≫ c.S.π = _
    rw [← Category.assoc, h', c.S.pt_over],
   fun T T' _ _ s σ x u v h => CorrespondenceObjectBaseChange.clause3 hO c T T' s σ x u v h,
   fun T _ _ s x u h => CorrespondenceLocalPoints.clause4 hO hS c T s x u h,
   fun T _ _ s x x' u u' θ m h1 h2 h3 h4 h5 h6 => CorrespondenceObjectBaseChange.clause5 c T s x x' u u' θ m h1 h2 h3 h4 h5 h6,
   fun T _ u v _ g h => CorrespondenceObjectBaseChange.clause6 c T u v g h,
   fun κ _ _ s _ x u h => CorrespondenceLocalPoints.clause7 hO hS hK hH hR c κ s x u h⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace BaseChangeSectionCharts
theorem split_funcs (T M : Type) [CommRing T] [AddCommGroup M] [Module T M] [Module.Finite T M] [Module.Projective T M] :
    ∃ (r : ℕ) (lam : Fin r → M →ₗ[T] T), ∀ (K : Type) [CommRing K] [Algebra T K] (n : ℕ) (a : Fin n → K) (m : Fin n → M),
      (∑ j, a j • ((1 : K) ⊗ₜ[T] m j) = 0) ↔ ∀ i, ∑ j, algebraMap T K (lam i (m j)) * a j = 0 := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' T M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hs' : ∀ m, f (s m) = m := fun m => LinearMap.congr_fun hs m
  let lam : Fin r → M →ₗ[T] T := fun i => LinearMap.proj i ∘ₗ s
  let p : Fin r → M := fun i => f (Pi.single i 1)
  have hp : ∀ m, m = ∑ i, lam i m • p i := fun m => by
    conv_lhs => rw [← hs' m, pi_eq_sum_univ' (s m), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  refine ⟨r, lam, fun K _ _ n a m => ?_⟩
  let L : Fin r → (K ⊗[T] M →ₗ[K] K) := fun i =>
    (TensorProduct.AlgebraTensorModule.rid T K K).toLinearMap ∘ₗ (lam i).baseChange K
  have hL : ∀ i (b : K) (y : M), L i (b ⊗ₜ y) = algebraMap T K (lam i y) * b := fun i b y => by
    simp [L, Algebra.smul_def]
  have hrec : ∀ x : K ⊗[T] M, x = ∑ i, L i x • ((1 : K) ⊗ₜ[T] p i) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, add_smul, Finset.sum_add_distrib, ← hx, ← hy]
    | tmul b y =>
      have e : ∀ i, L i (b ⊗ₜ y) • ((1 : K) ⊗ₜ[T] p i) = b ⊗ₜ[T] (lam i y • p i) := fun i => by
        rw [hL, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def]
      simp only [e]
      rw [← TensorProduct.tmul_sum, ← hp y]
  have hsum : ∀ i, L i (∑ j, a j • ((1 : K) ⊗ₜ[T] m j)) = ∑ j, algebraMap T K (lam i (m j)) * a j := fun i => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hL, smul_eq_mul, mul_one, mul_comm]
  constructor
  · intro h i
    rw [← hsum, h, map_zero]
  · intro h
    rw [hrec (∑ j, a j • ((1 : K) ⊗ₜ[T] m j))]
    exact Finset.sum_eq_zero fun i _ => by rw [hsum, h, zero_smul]
theorem chart {κ : Type} [Field κ] {G : SmallScheme₄} (p : G ⟶ Sp κ) [LocallyOfFiniteType p] (x : G) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra κ T) (_ : IsNoetherianRing T) (u : Sp T ⟶ G) (_ : IsOpenImmersion u),
      x ∈ Set.range u ∧ u ≫ p = spm (algebraMap κ T) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let θ : CommRingCat.of κ ⟶ Γ(G, U) := Spec.preimage (hU.fromSpec ≫ p)
  letI : Algebra κ Γ(G, U) := θ.hom.toAlgebra
  have e : hU.fromSpec ≫ p = spm (algebraMap κ Γ(G, U)) := (Spec.map_preimage _).symm
  have h1 : LocallyOfFiniteType (spm (algebraMap κ Γ(G, U))) := e ▸ inferInstance
  have h2 : (algebraMap κ Γ(G, U)).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  haveI : Algebra.FiniteType κ Γ(G, U) := (RingHom.finiteType_algebraMap).1 h2
  exact ⟨Γ(G, U), inferInstance, inferInstance, Algebra.FiniteType.isNoetherianRing κ _, hU.fromSpec, inferInstance,
    by rw [hU.range_fromSpec]; exact hx, e⟩
theorem locallyOfFiniteType_fibre_leg {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j) {κ : Type} [Field κ] {x : Sp κ ⟶ c.S.X} {G : SmallScheme₄}
    {e : G ⟶ J.C} {p : G ⟶ Sp κ} (h : IsPullback e p J.c₂ x) : LocallyOfFiniteType p := by
  have := J.fin
  have := SmoothOfRelativeDimension.smooth c.D.g c.S.f
  have e2 : J.c₂ = pullback.lift J.c₁ J.c₂ J.ov ≫ pullback.snd c.S.f c.S.f := (pullback.lift_snd _ _ _).symm
  have h2 : LocallyOfFiniteType J.c₂ := by rw [e2]; infer_instance
  exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h h2
theorem ker_indep {T : Type} [CommRing T] {g g' : ℕ} {X : AbS T g} {Y : AbS T g'} {d : X.Lie} {d₁ d₂ : Y.Lie}
    {φ : Hom X Y} {D₁ : d.V →ₗ[T] d₁.V} {D₂ : d.V →ₗ[T] d₂.V} (h₁ : Lie.IsDifferentialOf d d₁ φ D₁) (h₂ : Lie.IsDifferentialOf d d₂ φ D₂)
    {v : d.V} (hv : D₁ v = 0) : D₂ v = 0 := by
  have e := (h₂ (_root_.UnitaryShimuraModels.Lie.Ex T T) (_root_.UnitaryShimuraModels.Lie.Ex.J T T) _root_.UnitaryShimuraModels.Lie.Ex.J_sq (_root_.UnitaryShimuraModels.Lie.Ex.jE T T 1) v).symm.trans
    (h₁ (_root_.UnitaryShimuraModels.Lie.Ex T T) (_root_.UnitaryShimuraModels.Lie.Ex.J T T) _root_.UnitaryShimuraModels.Lie.Ex.J_sq (_root_.UnitaryShimuraModels.Lie.Ex.jE T T 1) v)
  rw [hv, TensorProduct.tmul_zero, map_zero] at e
  have e4 : _root_.UnitaryShimuraModels.Lie.tS d₂ T (1 ⊗ₜ D₂ v) = _root_.UnitaryShimuraModels.Lie.tS d₂ T (1 ⊗ₜ 0) := by
    rw [_root_.UnitaryShimuraModels.Lie.tS_tmul_eq_tau_tmul, _root_.UnitaryShimuraModels.Lie.tS_tmul_eq_tau_tmul, e, TensorProduct.tmul_zero, map_zero]
  exact (TensorProduct.lid T _).symm.injective (by simpa using _root_.UnitaryShimuraModels.Lie.tangentPoint_injective d₂ T e4)
theorem tan_self {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} (d : X.Lie) (ψ : T →+* T) (hψ : ψ = RingHom.id T) (v : d.V) :
    _root_.UnitaryShimuraModels.Om.IsTangentVectorBaseChange ψ d d (𝟙 _) v v := by
  subst hψ
  intro A _ i J hJ a _
  let i₂ : Algebra T A := ((algebraMap T A).comp (RingHom.id T)).toAlgebra
  let m : @AlgHom T A A _ _ _ i i₂ := @AlgHom.mk T A A _ _ _ i i₂ (RingHom.id A) fun _ => rfl
  have e := congrArg Subtype.val (@Lie.nat T _ g X d A A _ i _ i₂ m J J hJ hJ a a v rfl)
  refine (Category.comp_id _).trans (Eq.trans ?_ e)
  have e2 : spm (@AlgHom.toRingHom T A A _ _ _ i i₂ m) = 𝟙 _ := AbS.specMap_id₁₀
  exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) e2.symm))
theorem sec_pt {A B S S' : SmallScheme₄} {a : A ⟶ B} {g : B ⟶ A} {fA : A ⟶ S} {fB : B ⟶ S'} {s₁ : S' ⟶ S} {s₂ : S ⟶ S'}
    (pb : IsPullback g fB fA s₁) (ha : a ≫ g = 𝟙 _) (hw : a ≫ fB = fA ≫ s₂) (hs : s₂ ≫ s₁ = 𝟙 _) {p : S ⟶ A} {q : S' ⟶ B}
    (hp : p ≫ fA = 𝟙 _) (hq : q ≫ fB = 𝟙 _) (e : q ≫ g = s₁ ≫ p) : p ≫ a = s₂ ≫ q := by
  apply pb.hom_ext
  · rw [Category.assoc, ha, Category.comp_id, Category.assoc, e, ← Category.assoc, hs, Category.id_comp]
  · rw [Category.assoc, Category.assoc, hw, hq, ← Category.assoc, hp, Category.id_comp, Category.comp_id]
theorem exists_section_naiveBaseChange {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T T' : Type} [CommRing T] [CommRing T']
    {σ₁ : T →+* T'} {σ₂ : T' →+* T} (hid : σ₂.comp σ₁ = RingHom.id T) {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A}
    (h : IsBaseChangeUpToBundles σ₁ u v g) : ∃ a : u.X.A ⟶ v.X.A, a ≫ g = 𝟙 _ ∧ IsBaseChangeUpToBundles σ₂ v u a := by
  have hb : IsBC (σ₂.comp σ₁) u.X u.X (𝟙 _) := hid ▸ IsBC.id u.X
  obtain ⟨a, ha, hab⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_baseChange_factor h.1 hb
  have hs : spm σ₂ ≫ spm σ₁ = 𝟙 _ := by rw [← AbS.specMap_comp₂₈, hid, AbS.specMap_id₁₀]
  refine ⟨a, ha, hab, fun b => h.1.pb.hom_ext ?_ ?_, ?_, fun j => ?_, fun s => ?_⟩
  · rw [Category.assoc, ha, Category.comp_id, Category.assoc, h.2.1 b, ← Category.assoc, ha, Category.id_comp]
  · rw [Category.assoc, Category.assoc, Hom.over, hab.pb.w, ← Category.assoc, Hom.over]
  · have E := Polarisation.LocIsoOnBase.equivalence (g := u.X.f)
    have s1 := Polarisation.LocIsoOnBase.pullback_of_comp_eq u.X.f a (spm σ₂) hab.pb.w h.2.2.1
    have s2 : LocallyIsomorphicOnBase u.X (pb a (pb g u.u.pol)) (pb (a ≫ g) u.u.pol) := _root_.UnitaryShimuraModels.GaloisDescentOfHomomorphisms.locIsoOnBase_pb_pb_comp _ _ _ _
    have s3 : LocallyIsomorphicOnBase u.X (pb (a ≫ g) u.u.pol) u.u.pol := by
      rw [ha]; exact _root_.UnitaryShimuraModels.Cl.locIso_of_iso _ ⟨(Scheme.Modules.pullbackId _).app _⟩
    exact E.trans (E.symm s1) (E.trans s2 s3)
  · exact sec_pt h.1.pb ha hab.pb.w hs (u.u.P j).2 (v.u.P j).2 (h.2.2.2.1 j)
  · exact sec_pt h.1.pb ha hab.pb.w hs (u.Q s).2 (v.Q s).2 (h.2.2.2.2 s)
end BaseChangeSectionCharts
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
