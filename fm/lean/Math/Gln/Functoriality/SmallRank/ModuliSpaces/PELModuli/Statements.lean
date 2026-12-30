import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv KEq IsOrderLinearHom HasQuasiInverse Sp spm tp)
open AbS
variable {k : Type} [Field k] [NumberField k]
def ModEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R],
  IsUnit (i.n : R) → IsUnit (i.t : R) → Nonempty (Mod i R)
def ObjectBaseChangeCompatibility : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (T T' : Type) [CommRing T] [CommRing T']
  (φ : T →+* T'),
  (∀ (i : Lev D) (u : NaiveModuliObject₃ i T), ∃ (u' : NaiveModuliObject₃ i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₃ φ u' gA) ∧
  (∀ (t : ℕ) (u : PObj D t T), ∃ (u' : PObj D t T') (gA : u'.X.A ⟶ u.X.A), u.IsPolarisedBaseChange₂ φ u' gA) ∧
  ∀ (X : AbS T D.g) (X' : AbS T' D.g) (gA : X'.A ⟶ X.A) (ι : D.O →+* End X) (ι' : D.O →+* End X'),
    IsBC φ X X' gA → (∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) →
    (∀ s : 𝓞 k →+* T, IsUnit (s D.dis) → KottwitzCondition₃ D s X ι → KottwitzCondition₃ D (φ.comp s) X' ι') ∧
    ∀ (L : X.A.Modules) (L' : X'.A.Modules) (t : ℕ), Inv L → Inv L' → LocallyIsomorphicOnBase X' (pb gA L) L' → KEq X L t → KEq X' L' t
def DescInj : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] (s : 𝓞 k →+* T) (u : NaiveModuliObject₃ i T), i.Ok s →
  (∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject₃ i Ω)
    (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange₃ φ u' gA ∧ KottwitzCondition₃ D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) →
  KottwitzCondition₃ D s u.X u.ι ∧ KEq u.X u.u.pol i.t
def RelCalc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω),
  (∀ p : InfiniteLevelPoint₃ D s, Rel 1 p p) ∧
  (∀ δ δ' (p p' p'' : InfiniteLevelPoint₃ D s), Rel δ p p' → Rel δ' p' p'' → Rel (δ * δ') p p'') ∧
  (∀ δ (p p' : InfiniteLevelPoint₃ D s), Rel δ p p' → Rel δ⁻¹ p' p) ∧
  (∀ p p' : InfiniteLevelPoint₃ D s, Rel 1 p p' → ∃ θ, PObj.IsIsoBy p.toPObj p'.toPObj θ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y) ∧
  (∀ (δ : D.G) (p p' : InfiniteLevelPoint₃ D s) (m : ℕ), Rel δ p p' → 0 < m → (∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) →
    ∃ φ : Hom p.X p'.X, IsOrderLinearHom p.i p'.i φ ∧ HasQuasiInverse φ ∧ (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) ∧
      ∀ (c : ℚ) (c₁ c₂ : ℕ), D.Sim δ c → 0 < c → 0 < c₂ → (c₁ : ℚ) * c = m ^ 2 * c₂ →
        SameCl p.X (tp (pb (Hom.m φ) p'.L) c₂) (tp p.L c₁)) ∧
  ∀ (i : Lev D) (a : D.G) (p : InfiniteLevelPoint₃ D s), a ∈ i.K → Rel a p p → a = 1
def Act : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint₃ D s) (δ : D.G), IsUnit (s D.dis) → ∃ p', Rel δ p p'
def Entry : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (i : Lev D) (p : InfiniteLevelPoint₃ D s), ∃ u, IsImageAtLevel₃ i p u
def LevelStructureCalculus : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (i : Lev D), IsUnit (s D.dis) →
  (∀ u : NaiveModuliObject₃ i Ω, u.Adm s ↔ ∃ p : InfiniteLevelPoint₃ D s, IsImageAtLevel₃ i p u) ∧
  (∀ u : NaiveModuliObject₃ i Ω, u.Adm s → KEq u.X u.u.pol i.t) ∧
  ∀ (p p' : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω), IsImageAtLevel₃ i p u → IsImageAtLevel₃ i p' u' → (u.Iso u' ↔ ∃ a ∈ i.K, Rel a p p')
def AdmClopen : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] [Algebra ℚ T] (s : 𝓞 k →+* T) (u : NaiveModuliObject₃ i T), IsUnit (s D.dis) →
  ∃ C : Set (PrimeSpectrum T), IsClopen C ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : T →+* Ω)
    (u' : NaiveModuliObject₃ i Ω) (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₃ φ u' gA →
    (u'.Adm (φ.comp s) ↔ PrimeSpectrum.comap φ (closedPoint Ω) ∈ C)
def ShEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R), Function.Injective s₀ → i.Ok s₀ →
  Nonempty (Sh i s₀) ∧ ∀ S : Sh i s₀,
    (∀ (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (M₀ : Submonoid R) [IsLocalization M₀ R'],
      ∃ (S' : Sh i ((algebraMap R R').comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X),
        IsPullback j S'.f S.f (spm (algebraMap R R')) ∧ j ≫ S.c = S'.c ≫ jM ∧
        ∀ (T : Type) [CommRing T] (s : R' →+* T) (u : NaiveModuliObject₃ i T),
          S'.pt s u ≫ jM = S.pt (s.comp (algebraMap R R')) u) ∧
    ∀ (T : Type) [CommRing T] (s : R →+* T) (u : NaiveModuliObject₃ i T) (x : Sp T ⟶ S.X) (U : S.X.Opens),
      IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S.c = S.pt s u →
      KottwitzCondition₃ D (s.comp s₀) u.X u.ι ∧ KEq u.X u.u.pol i.t
def Lev.full {D : Dat k} (i : Lev D) (M : ℕ) (hM : 0 < M) : Lev D where
  n := i.n
  t := i.t
  r := i.r + 2 * D.g
  m := i.m * M
  x := Fin.append i.x fun j => (M : ℚ)⁻¹ • D.e j
  hn := i.hn
  ht := i.ht
  hm := Nat.mul_pos i.hm hM
  hx := fun s => by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) s
    · rw [Fin.append_left, mul_comm, mul_smul]; exact nsmul_mem (i.hx a) _
    · rw [Fin.append_right, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ M, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
      exact nsmul_mem (D.e_mem j) _
def IsHeckeMap₃ {D : Dat k} {i j : Lev D} {K : Type} [Field K] {s₀ : 𝓞 k →+* K} (S : Sh i s₀) (S' : Sh j s₀)
    (δ : D.G) (a : S.X ⟶ S'.X) : Prop :=
  a ≫ S'.f = S.f ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
    (u : NaiveModuliObject₃ i Ω) (u' : NaiveModuliObject₃ j Ω) (x : Sp Ω ⟶ S.X), Rel δ p p' → IsImageAtLevel₃ i p u → IsImageAtLevel₃ j p' u' →
    x ≫ S.c = S.pt s u → x ≫ a ≫ S'.c = S'.pt s u'
def EtFor : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ) (hM : 0 < M)
  (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∃ a, IsHeckeMap₃ S S' 1 a ∧ IsFinite a ∧ Etale a ∧ Surjective a
def HeckeFull : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i j : Lev D) (δ : D.G),
  ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K)
    (S : Sh (i.full M hM) s₀) (S' : Sh j s₀), Function.Injective s₀ → IsProper S'.f → ∃ a, IsHeckeMap₃ S S' δ a
def HeckeMap : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (K : Type) [Field K] [CharZero K]
  (s₀ : 𝓞 k →+* K), Function.Injective s₀ → (∀ (i : Lev D) (S : Sh i s₀), IsProper S.f) →
  ∀ (i j : Lev D) (δ : D.G) (S : Sh i s₀) (S' : Sh j s₀), (∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) →
  ∃ a, IsHeckeMap₃ S S' δ a ∧ IsFinite a ∧ Etale a ∧ Surjective a ∧ ∀ a', IsHeckeMap₃ S S' δ a' → a' = a

def ExtObj : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (O : Type) [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
  (u : NaiveModuliObject₃ i K) (Y : AbS O D.g) (gY : u.X.A ⟶ Y.A), IsUnit (i.n : O) → IsUnit (i.t : O) →
  IsBC (algebraMap O K) Y u.X gY → KEq u.X u.u.pol i.t →
  ∃ (O' K' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Field K')
    (_ : Algebra O' K') (_ : IsFractionRing O' K') (φ : O →+* O') (_ : IsLocalHom φ) (χ : K →+* K')
    (v : NaiveModuliObject₃ i O') (u' : NaiveModuliObject₃ i K') (g₁ : u'.X.A ⟶ u.X.A) (g₂ : u'.X.A ⟶ v.X.A),
    χ.comp (algebraMap O K) = (algebraMap O' K').comp φ ∧ u.IsNaiveObjectBaseChange₃ χ u' g₁ ∧ v.IsNaiveObjectBaseChange₃ (algebraMap O' K') u' g₂
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open NumberField
open AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme
noncomputable section
namespace SG.TorsionPointEntries
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.LevelStructurePoints
export _root_.UnitaryShimuraModels.LevelStructurePoints (HCl HEt EulerCharacteristicProperty PolarisationKernelFinite HTh finrank_pol fld_indep fld_span ktriv locIso ofType root specMap_algebraMap_self_eq_id toId toId_val very)
open AbS UnitaryShimuraModels.Cl

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem tor_pt {X : AbS Ω D.g} (η : D.V →+ X.P Ω) (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ) (n : ℕ) (y : D.V)
    (h : n • y ∈ D.Λ) : n • toId X (η y) = 0 := by
  rw [← map_nsmul, ← map_nsmul, (hker _).2 h, map_zero]

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem mem_e (i : Lev D) (j : Fin (2 * D.g)) : i.n • (i.n : ℚ)⁻¹ • D.e j ∈ D.Λ := by
  have hn' : (i.n : ℚ) ≠ 0 := by
    have := i.hn
    exact_mod_cast (by omega : i.n ≠ 0)
  rw [← Nat.cast_smul_eq_nsmul ℚ i.n, smul_smul, mul_inv_cancel₀ hn', one_smul]
  exact D.e_mem j

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem pt_eq {X : AbS Ω D.g} (x : X.P Ω) : x.1 ≫ 𝟙 X.A = spm (algebraMap Ω Ω) ≫ (toId X x).1 := by
  have key : ∀ a : Sp Ω ⟶ X.A, a ≫ 𝟙 _ = spm (algebraMap Ω Ω) ≫ a := fun a => by
    rw [specMap_algebraMap_self_eq_id, Category.comp_id, Category.id_comp]
  rw [toId_val]
  exact key x.1

def mkU (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (p : InfiniteLevelPoint₃ D s) (i : Lev D) :
    PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n Ω where
  A := p.X.A
  f := p.X.f
  L := p.X.L
  comm := p.X.comm
  bundle := p.X.bundle
  dim_fibre := p.X.dim
  P := fun j => toId p.X (p.μ.η ((i.n : ℚ)⁻¹ • D.e j))
  P_torsion := fun j => tor_pt p.μ.η p.μ.ker i.n _ (mem_e i j)
  P_indep := fld_indep i.n _ (fun c c' => indep p.μ.η p.μ.ker i.n (by have := i.hn; omega) c c')
  P_span := fld_span i.n (by have := i.hn; omega) _ (fun j => tor_pt p.μ.η p.μ.ker i.n _ (mem_e i j))
    (fun c c' => indep p.μ.η p.μ.ker i.n (by have := i.hn; omega) c c')
  pol := tp p.L i.t
  pol_isInvertible := invertible_tensorPower p.inv i.t
  pol_veryAmple := very H3 p.inv (ktriv p.ker) p.pos i.t i.ht
  pol_finrank := fun k _ _ sk => finrank_pol H1 H2 p.inv (ktriv p.ker) p.pos i.t (by have := i.ht; omega) k sk

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem nrm_tensorPower₂ (hR : RosatiCalculus) (p : InfiniteLevelPoint₃ D s) (t : ℕ) : Nrm p.X p.i (D.a : D.O) (tp p.L t) :=
  ((hR Ω D.g p.X D.O p.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).2.1 _ t p.inv p.nrm

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem rosati_tensorPower₃ (hR : RosatiCalculus) (p : InfiniteLevelPoint₃ D s) (t : ℕ) (ht : 0 < t) : Ros p.X p.i (tp p.L t) :=
  ((hR Ω D.g p.X D.O p.i).2.1 _ t p.inv ht).2 p.ros

theorem theta_mk (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint₃ D s) (i : Lev D) :
    PolarisedAbelianScheme.ThetaTypeLocally (fun _ : Fin D.g => i.t) Ω (mkU H1 H2 H3 p i) := by
  have ht : 0 < i.t := by have := i.ht; omega
  have hn : 0 < i.n := by have := i.hn; omega
  have hK : KernelTrivial p.X.f p.X.L p.L := ktriv p.ker
  refine H5 (fun _ : Fin D.g => i.t) (by simp [Nat.sub_add_cancel (Nat.pow_pos ht)]) i.hn
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn.ne')) (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))) _
    ⟨(nrm_tensorPower₂ hR p i.t).1, ?_, ?_⟩
  · exact ofType H4 (mkU H1 H2 H3 p i) p.L p.inv hK i.t ht (IsUnit.mk0 _ (Nat.cast_ne_zero.2 ht.ne')) rfl _
      fun _ => rfl
  · exact root (mkU H1 H2 H3 p i) p.L p.inv hK i.t (by omega) ⟨Iso.refl _⟩

def mkN (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint₃ D s) (i : Lev D) :
    NaiveModuliObject₃ i Ω where
  u := mkU H1 H2 H3 p i
  theta := theta_mk H1 H2 H3 H4 H5 hR p i
  ι := p.i
  nrm := nrm_tensorPower₂ hR p i.t
  ros := rosati_tensorPower₃ hR p i.t (by have := i.ht; omega)
  Q := fun r => toId p.X (p.μ.η (i.x r))
  Q_tors := fun r => tor_pt p.μ.η p.μ.ker i.m _ (i.hx r)

theorem levelImage_mkN₂ (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint₃ D s) (i : Lev D) :
    IsImageAtLevel₃ i p (mkN H1 H2 H3 H4 H5 hR p i) := by
  refine ⟨Hom.id p.X, ?_, fun b => Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm), ?_,
    fun j => ?_, fun r => ?_⟩
  · show IsIso (𝟙 p.X.A)
    infer_instance
  · exact locIso _ ((Scheme.Modules.pullbackId _).app _)
  · exact pt_eq _
  · exact pt_eq _

theorem entry (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) : Entry :=
  fun _ _ _ _ _ _ _ _ _ i p => ⟨_, levelImage_mkN₂ H1 H2 H3 H4 H5 hR p i⟩
end SG.TorsionPointEntries

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry GoodReductionJacobian
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (RosatiCalculus)
theorem entry_of_rosatiCalculus (hR : RosatiCalculus) : Entry :=
  TorsionPointEntries.entry (fun k _ _ _ f L M hM hK => Polarisation.kernelPts_finite_of_kernelTrivial k f L M hM hK)
    (fun K _ _ f L hA 𝒦 M hM hK => AbelianSchemePropertyBundle.eulerChar_sq_eq_one_of_kernelTrivial K f L hA 𝒦 M hM hK)
    (fun k _ _ _ f L hc hA M hM hK hp n hn N e =>
      Polarisation.closedImmersionBySections_of_iso_tensorPow_of_kernelTrivial_of_finrank_pos k f L hc hA M hM hK hp n hn N e)
    (fun L hc hA g hd n hn hu δ hδ =>
      AbelianSchemePropertyBundle.exists_etale_typeGroup_nsmul_eq_one_iff_of_isUnit L hc hA g hd n hn hu δ hδ)
    (fun δ _ hδ hn _ _ hn' hd u hu =>
      PolarisedAbelianScheme.thetaTypeLocally_of_rootedSymmetricOfType δ hδ hn hn' hd u hu) hR
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Hk
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem discriminant_ne_zero₅ (D : Dat k) : D.dis ≠ 0 := by
  rw [Dat.dis]
  refine mul_ne_zero (Int.cast_ne_zero.mpr D.dZ_ne_zero) (Finset.prod_ne_zero_iff.mpr fun j _ =>
    Finset.prod_ne_zero_iff.mpr fun j' hj' => sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj') (D.sep h).symm)

theorem isUnit_discriminant₅ (hs₀ : Function.Injective s₀) {Ω : Type} [Field Ω] (s : K →+* Ω) :
    IsUnit ((s.comp s₀) D.dis) := by
  refine isUnit_iff_ne_zero.mpr fun h => discriminant_ne_zero₅ D ?_
  exact (s.injective.comp hs₀) (by simpa using h)

theorem mono_c {i : Lev D} (S : Sh i s₀) : Mono S.c := by
  have := S.cl; infer_instance

theorem ovr {i : Lev D} (S : Sh i s₀) {Ω : Type} [Field Ω] (s : K →+* Ω) (u : NaiveModuliObject₃ i Ω) (x : Sp Ω ⟶ S.X)
    (h : x ≫ S.c = S.pt s u) : x ≫ S.f = spm s := by
  show x ≫ S.c ≫ S.π = _
  rw [← Category.assoc, h, S.pt_over]

theorem pts {i : Lev D} (S : Sh i s₀) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm s) :
    ∃ (u : NaiveModuliObject₃ i Ω) (p : InfiniteLevelPoint₃ D (s.comp s₀)), S.pt s u = x ≫ S.c ∧ IsImageAtLevel₃ i p u := by
  obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have had : u.Adm (s.comp s₀) := (S.adm s u s.injective).1 ⟨x, hu.symm⟩
  obtain ⟨p, hp⟩ := ((lc k D Ω (s.comp s₀) i (isUnit_discriminant₅ hs₀ s)).1 u).1 had
  exact ⟨u, p, hu, hp⟩

theorem lift {i : Lev D} (S : Sh i s₀) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) {Ω : Type}
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p : InfiniteLevelPoint₃ D (s.comp s₀)) :
    ∃ (u : NaiveModuliObject₃ i Ω) (x : Sp Ω ⟶ S.X), IsImageAtLevel₃ i p u ∧ x ≫ S.c = S.pt s u := by
  obtain ⟨u, hu⟩ := en k D Ω (s.comp s₀) i p
  have had := ((lc k D Ω (s.comp s₀) i (isUnit_discriminant₅ hs₀ s)).1 u).2 ⟨p, hu⟩
  obtain ⟨x, hx⟩ := (S.adm s u s.injective).2 had
  exact ⟨u, x, hu, hx⟩

theorem comp {i j l : Lev D} {S₁ : Sh i s₀} {S₂ : Sh j s₀} {S₃ : Sh l s₀} (hs₀ : Function.Injective s₀)
    (en : Entry) (ac : Act) (rc : RelCalc) {δ δ' : D.G} {a : S₁.X ⟶ S₂.X} {b : S₂.X ⟶ S₃.X}
    (ha : IsHeckeMap₃ S₁ S₂ δ a) (hb : IsHeckeMap₃ S₂ S₃ δ' b) : IsHeckeMap₃ S₁ S₃ (δ * δ') (a ≫ b) := by
  refine ⟨by rw [Category.assoc, hb.1, ha.1], ?_⟩
  intro Ω _ _ _ s p q u w x hr hu hw hx
  obtain ⟨p', hp'⟩ := ac k D Ω (s.comp s₀) p δ (isUnit_discriminant₅ hs₀ s)
  obtain ⟨u', hu'⟩ := en k D Ω (s.comp s₀) j p'
  have h1 := ha.2 Ω s p p' u u' x hp' hu hu' hx
  have r := rc k D Ω (s.comp s₀)
  have h2 : Rel δ' p' q := by
    have := r.2.1 _ _ _ _ _ (r.2.2.1 _ _ _ hp') hr
    rwa [inv_mul_cancel_left] at this
  have := hb.2 Ω s p' q u' w (x ≫ a) h2 hu' hw (by rw [Category.assoc]; exact h1)
  simpa only [Category.assoc] using this

theorem uniq {i j : Lev D} {S : Sh i s₀} {S' : Sh j s₀} (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus)
    (en : Entry) (ac : Act) (gl : Glue) (hP : IsProper S.f) (hP' : IsProper S'.f) {δ : D.G}
    {a a' : S.X ⟶ S'.X} (ha : IsHeckeMap₃ S S' δ a) (ha' : IsHeckeMap₃ S S' δ a') : a = a' := by
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  refine (gl K Ω (algebraMap K Ω) S.X S'.X S.f S'.f).1 inferInstance a a' ha.1 ha'.1 fun x hx => ?_
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc (algebraMap K Ω) x hx
  obtain ⟨p', hp'⟩ := ac k D Ω _ p δ (isUnit_discriminant₅ hs₀ _)
  obtain ⟨u', hu'⟩ := en k D Ω _ j p'
  have := mono_c S'
  have e1 := ha.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  have e2 := ha'.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  rw [← cancel_mono S'.c]
  simp only [Category.assoc]
  rw [e1, e2]

end SG.Hk
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS spm)
namespace Hk
open _root_.UnitaryShimuraModels.HeckeMaps
export _root_.UnitaryShimuraModels.HeckeMaps (Desc)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem ok (hs₀ : Function.Injective s₀) (l : Lev D) : l.Ok s₀ :=
  ⟨isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by have := l.hn; omega)),
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by have := l.ht; omega)),
    isUnit_iff_ne_zero.mpr fun h => discriminant_ne_zero₅ D (hs₀ (by simpa using h))⟩

theorem nonempty_shimuraIntegralModel (se : ShEx) (hs₀ : Function.Injective s₀) (l : Lev D) : Nonempty (Sh l s₀) :=
  (se k D l K s₀ hs₀ (ok hs₀ l)).1

theorem exist (hs₀ : Function.Injective s₀) (hP : ∀ (i : Lev D) (S : Sh i s₀), IsProper S.f)
    (ef : EtFor) (hf : HeckeFull) (rc : RelCalc) (ac : Act) (en : Entry) (lc : LevelStructureCalculus)
    (se : ShEx) (ds : Desc) {i j : Lev D} {δ : D.G} (S : Sh i s₀) (S' : Sh j s₀)
    (hK : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) : ∃ a, IsHeckeMap₃ S S' δ a := by
  obtain ⟨M₀, hM₀, hM⟩ := hf k D i j δ
  obtain ⟨S₁⟩ := nonempty_shimuraIntegralModel se hs₀ (i.full M₀ hM₀)
  obtain ⟨b, hb⟩ := hM M₀ hM₀ dvd_rfl K s₀ S₁ S' hs₀ (hP j S')
  obtain ⟨π, hπ, hfin, het, hsur⟩ := ef k D i M₀ hM₀ K s₀ S₁ S hs₀
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := hP i S; have := hP j S'; have := hP _ S₁; have := S₁.red
  have hc' := mono_c S'; have hc := mono_c S
  have r := rc k D Ω ((algebraMap K Ω).comp s₀)
  obtain ⟨a, ha⟩ := ds K Ω (algebraMap K Ω) S₁.X S.X S'.X S₁.f S.f S'.f π b hπ.1 hb.1 inferInstance
    (fun x₁ x₂ hx₁ h12 => by
      have hx₂ : x₂ ≫ S₁.f = spm (algebraMap K Ω) := by
        rw [← hπ.1, ← Category.assoc, ← h12, Category.assoc, hπ.1, hx₁]
      obtain ⟨u₁, p₁, hu₁, hp₁⟩ := pts S₁ hs₀ lc _ x₁ hx₁
      obtain ⟨u₂, p₂, hu₂, hp₂⟩ := pts S₁ hs₀ lc _ x₂ hx₂
      obtain ⟨v₁, hv₁⟩ := en k D Ω _ i p₁
      obtain ⟨v₂, hv₂⟩ := en k D Ω _ i p₂
      have e₁ := hπ.2 Ω _ p₁ p₁ u₁ v₁ x₁ (r.1 p₁) hp₁ hv₁ hu₁.symm
      have e₂ := hπ.2 Ω _ p₂ p₂ u₂ v₂ x₂ (r.1 p₂) hp₂ hv₂ hu₂.symm
      have e : S.pt (algebraMap K Ω) v₁ = S.pt (algebraMap K Ω) v₂ := by
        rw [← e₁, ← e₂, ← Category.assoc, h12, Category.assoc]
      obtain ⟨c, hc, hr⟩ :=
        ((lc k D Ω _ i (isUnit_discriminant₅ hs₀ _)).2.2 p₁ p₂ v₁ v₂ hv₁ hv₂).1 ((S.pt_iff (algebraMap K Ω) v₁ v₂).1 e)
      obtain ⟨q₁, hq₁⟩ := ac k D Ω _ p₁ δ (isUnit_discriminant₅ hs₀ _)
      obtain ⟨q₂, hq₂⟩ := ac k D Ω _ p₂ δ (isUnit_discriminant₅ hs₀ _)
      obtain ⟨w₁, hw₁⟩ := en k D Ω _ j q₁
      obtain ⟨w₂, hw₂⟩ := en k D Ω _ j q₂
      have hr' : Rel (δ⁻¹ * c * δ) q₁ q₂ :=
        r.2.1 _ _ _ _ _ (r.2.1 _ _ _ _ _ (r.2.2.1 _ _ _ hq₁) hr) hq₂
      have hw := (S'.pt_iff (algebraMap K Ω) w₁ w₂).2
        (((lc k D Ω _ j (isUnit_discriminant₅ hs₀ _)).2.2 q₁ q₂ w₁ w₂ hw₁ hw₂).2 ⟨_, hK c hc, hr'⟩)
      have f₁ := hb.2 Ω _ p₁ q₁ u₁ w₁ x₁ hq₁ hp₁ hw₁ hu₁.symm
      have f₂ := hb.2 Ω _ p₂ q₂ u₂ w₂ x₂ hq₂ hp₂ hw₂ hu₂.symm
      rw [← cancel_mono S'.c, Category.assoc, Category.assoc, f₁, f₂, hw])
  have : Epi π := Flat.epi_of_flat_of_surjective π
  refine ⟨a, ?_, ?_⟩
  · rw [← cancel_epi π, ← Category.assoc, ha, hb.1, hπ.1]
  · intro Ω' _ _ _ s p p' u u' x hr hu hu' hx
    obtain ⟨u₁, x₁, hu₁, hx₁⟩ := lift S₁ hs₀ lc en s p
    have r' := rc k D Ω' (s.comp s₀)
    have e := hπ.2 Ω' s p p u₁ u x₁ (r'.1 p) hu₁ hu hx₁
    have ex : x₁ ≫ π = x := by rw [← cancel_mono S.c, Category.assoc, e, hx]
    rw [← ex, Category.assoc, ← Category.assoc π, ha]
    have := hb.2 Ω' s p p' u₁ u' x₁ hr hu₁ hu' hx₁
    simpa only [Category.assoc] using this

end Hk
end SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (EtTrick Glue)

theorem Hk.HeckeMap_of (ef : EtFor) (hf : HeckeFull) (et : EtTrick) (gl : Glue) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (se : ShEx) (ds : HeckeMaps.Desc) : HeckeMap := by
  intro k _ _ D K _ _ s₀ hs₀ hP i j δ S S' hK
  obtain ⟨a, ha⟩ := Hk.exist hs₀ hP ef hf rc ac en lc se ds S S' hK
  have hu : ∀ {l l' : Lev D} {T : Sh l s₀} {T' : Sh l' s₀} {ε : D.G} {x y : T.X ⟶ T'.X},
      IsHeckeMap₃ T T' ε x → IsHeckeMap₃ T T' ε y → x = y :=
    fun hx hy => Hk.uniq hs₀ lc en ac gl (hP _ _) (hP _ _) hx hy
  obtain ⟨M₂, hM₂, h₂⟩ := hf k D j i δ⁻¹
  obtain ⟨S₂⟩ := Hk.nonempty_shimuraIntegralModel se hs₀ (j.full M₂ hM₂)
  obtain ⟨β, hβ⟩ := h₂ M₂ hM₂ dvd_rfl K s₀ S₂ S hs₀ (hP i S)
  obtain ⟨f₂, hf₂, -, hf₂e, hf₂s⟩ := ef k D j M₂ hM₂ K s₀ S₂ S' hs₀
  have e₂ : β ≫ a = f₂ :=
    hu (by have := Hk.comp hs₀ en ac rc hβ ha; rwa [inv_mul_cancel] at this) hf₂
  obtain ⟨M₃, hM₃, h₃⟩ := hf k D i (j.full M₂ hM₂) δ
  obtain ⟨S₃⟩ := Hk.nonempty_shimuraIntegralModel se hs₀ (i.full M₃ hM₃)
  obtain ⟨α, hα⟩ := h₃ M₃ hM₃ dvd_rfl K s₀ S₃ S₂ hs₀ (hP _ S₂)
  obtain ⟨f₃, hf₃, -, hf₃e, hf₃s⟩ := ef k D i M₃ hM₃ K s₀ S₃ S hs₀
  have e₃ : α ≫ β = f₃ :=
    hu (by have := Hk.comp hs₀ en ac rc hα hβ; rwa [mul_inv_cancel] at this) hf₃
  obtain ⟨M₄, hM₄, h₄⟩ := hf k D (j.full M₂ hM₂) (i.full M₃ hM₃) δ⁻¹
  obtain ⟨S₄⟩ := Hk.nonempty_shimuraIntegralModel se hs₀ ((j.full M₂ hM₂).full M₄ hM₄)
  obtain ⟨α', hα'⟩ := h₄ M₄ hM₄ dvd_rfl K s₀ S₄ S₃ hs₀ (hP _ S₃)
  obtain ⟨f₄, hf₄, -, -, hf₄s⟩ := ef k D (j.full M₂ hM₂) M₄ hM₄ K s₀ S₄ S₂ hs₀
  have e₄ : α' ≫ α = f₄ :=
    hu (by have := Hk.comp hs₀ en ac rc hα' hα; rwa [inv_mul_cancel] at this) hf₄
  have sa : Surjective a := by
    have : Surjective (β ≫ a) := by rw [e₂]; exact hf₂s
    exact Surjective.of_comp β a
  have sb : Surjective β := by
    have : Surjective (α ≫ β) := by rw [e₃]; exact hf₃s
    exact Surjective.of_comp α β
  have sα : Surjective α := by
    have : Surjective (α' ≫ α) := by rw [e₄]; exact hf₄s
    exact Surjective.of_comp α' α
  have := hP i S; have := hP j S'; have := hP _ S₂; have := hP _ S₃
  have : LocallyOfFiniteType α := HeckeMaps.locallyOfFiniteType_of_comp_eq α hα.1
  have : LocallyOfFiniteType β := HeckeMaps.locallyOfFiniteType_of_comp_eq β hβ.1
  have : LocallyOfFiniteType a := HeckeMaps.locallyOfFiniteType_of_comp_eq a ha.1
  have : IsLocallyNoetherian S'.X := HeckeMaps.noeth S'.f
  have hea : Etale a := et S₃.X S₂.X S.X S'.X α β a sα sb (by rw [e₃]; exact hf₃e) (by rw [e₂]; exact hf₂e)
  have : IsProper a := HeckeMaps.isProper_of_comp_eq₂ a ha.1
  have : LocallyQuasiFinite a := HeckeMaps.locallyQuasiFinite_of_etale₄ a
  exact ⟨a, ha, IsFinite.of_isProper_of_locallyQuasiFinite a, hea, sa, fun a' ha' => hu ha' ha⟩
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (EtTrick Glue)

theorem heckeMap_of_shimura_existence (ef : EtFor) (hf : HeckeFull) (et : EtTrick) (gl : Glue) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (se : ShEx) : HeckeMap :=
  Hk.HeckeMap_of ef hf et gl rc ac en lc se (HeckeMaps.desc_of_glue gl)
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Hk
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
export _root_.UnitaryShimuraModels.HeckeMaps (locallyOfFiniteType_and_isSeparated_of_qProj)
variable {K : Type} [Field K]

theorem shimuraIntegralModel_finiteType_separated {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* K} {i : Lev D}
    (S : Sh i s₀) : LocallyOfFiniteType S.f ∧ IsSeparated S.f := by
  obtain ⟨h1, h2⟩ := locallyOfFiniteType_and_isSeparated_of_qProj S.qp
  have := S.cl
  exact ⟨inferInstance, inferInstance⟩
end SG.Hk

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
def Hk.ForgetEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∃ a, IsHeckeMap₃ S S' 1 a
def Hk.ForgetFE : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∀ a, IsHeckeMap₃ S S' 1 a → IsFinite a ∧ Etale a
namespace Hk
open _root_.UnitaryShimuraModels.HeckeMaps
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

end Hk

theorem etale_forget_of_forgetEx_forgetFE (fx : Hk.ForgetEx) (fe : Hk.ForgetFE) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    EtFor := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀
  obtain ⟨a, ha⟩ := fx k D i M hM K s₀ S S' hs₀
  obtain ⟨hfin, het⟩ := fe k D i M hM K s₀ S S' hs₀ a ha
  refine ⟨a, ha, hfin, het, ?_⟩
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨h2, -⟩ := Hk.shimuraIntegralModel_finiteType_separated S'
  have := Hk.mono_c S'
  refine HeckeMaps.surj_of_pts a S'.f a.isClosedMap fun z hz => ?_
  obtain ⟨u', p, hu', hp⟩ := Hk.pts S' hs₀ lc (algebraMap K Ω) z hz
  obtain ⟨u, x, hu, hx⟩ := Hk.lift S hs₀ lc en (algebraMap K Ω) p
  have e := ha.2 Ω _ p p u u' x ((rc k D Ω _).1 p) hu hp hx
  refine ⟨x, ?_⟩
  rw [← cancel_mono S'.c, Category.assoc, e, hu']
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Hk
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

def forget {i : Lev D} {M : ℕ} {hM : 0 < M} {T : Type} [CommRing T] (u : NaiveModuliObject₃ (i.full M hM) T)
    (h : ∀ s, i.m • u.Q (Fin.castAdd (2 * D.g) s) = 0) : NaiveModuliObject₃ i T where
  u := u.u
  theta := u.theta
  ι := u.ι
  nrm := u.nrm
  ros := u.ros
  Q s := u.Q (Fin.castAdd (2 * D.g) s)
  Q_tors := h

theorem iso_forget {i : Lev D} {M : ℕ} {hM : 0 < M} {T : Type} [CommRing T] {u u' : NaiveModuliObject₃ (i.full M hM) T}
    (h h') (e : u.Iso u') : (forget u h).Iso (forget u' h') := by
  obtain ⟨θ, a, b, c, d, f⟩ := e
  exact ⟨θ, a, b, c, d, fun s => f _⟩

theorem levelImage_forget₂ {i : Lev D} {M : ℕ} {hM : 0 < M} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₃ D s}
    {u : NaiveModuliObject₃ (i.full M hM) Ω} (h) (e : IsImageAtLevel₃ (i.full M hM) p u) : IsImageAtLevel₃ i p (forget u h) := by
  obtain ⟨θ, a, b, c, d, f⟩ := e
  refine ⟨θ, a, b, c, d, fun r => ?_⟩
  have := f (Fin.castAdd _ r)
  simp only [Lev.full, Fin.append_left] at this
  exact this

theorem torsion_of_levelImage {i : Lev D} {M : ℕ} {hM : 0 < M} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₃ D s}
    {u : NaiveModuliObject₃ (i.full M hM) Ω} (e : IsImageAtLevel₃ (i.full M hM) p u) (r : Fin i.r) :
    i.m • u.Q (Fin.castAdd (2 * D.g) r) = 0 := by
  obtain ⟨θ, -, -, -, -, f⟩ := e
  have hf := f (Fin.castAdd _ r)
  simp only [Lev.full, Fin.append_left] at hf
  have hs : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by rw [Algebra.algebraMap_self]; simp
  have h0 : 𝟙 (Sp Ω) ≫ spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by rw [hs, Category.id_comp]
  have hq : u.Q (Fin.castAdd _ r) = Pt.res u.X (𝟙 _) h0 (Hom.app θ _ (p.μ.η (i.x r))) := by
    apply Subtype.ext
    simp only [Pt.res_val, Hom.app_val, Category.id_comp]
    erw [hf, hs, Category.id_comp]
  rw [hq, ← map_nsmul, ← map_nsmul, ← map_nsmul, (p.μ.ker _).2 (i.hx r), map_zero, map_zero]
end SG.Hk

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Glue Sp spm)
def Hk.ForgetLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∀ (T : Type) [CommRing T] (w : Sp T ⟶ S.X), IsOpenImmersion w →
  ∃ g : Sp T ⟶ S'.X, g ≫ S'.f = w ≫ S.f ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (s : K →+* Ω) (φ : Sp Ω ⟶ Sp T) (p p' : InfiniteLevelPoint₃ D (s.comp s₀)) (u : NaiveModuliObject₃ (i.full M hM) Ω) (u' : NaiveModuliObject₃ i Ω),
    Rel 1 p p' → IsImageAtLevel₃ (i.full M hM) p u → IsImageAtLevel₃ i p' u' → φ ≫ w ≫ S.c = S.pt s u → φ ≫ g ≫ S'.c = S'.pt s u'
namespace Hk
open _root_.UnitaryShimuraModels.HeckeMaps
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

def R {i : Lev D} {M : ℕ} {hM : 0 < M} (S : Sh (i.full M hM) s₀) (S' : Sh i s₀) {Ω : Type} [Field Ω]
    (s : K →+* Ω) (x : Sp Ω ⟶ S.X) (y : Sp Ω ⟶ S'.X) : Prop :=
  ∀ (p p' : InfiniteLevelPoint₃ D (s.comp s₀)) (u : NaiveModuliObject₃ (i.full M hM) Ω) (u' : NaiveModuliObject₃ i Ω),
    Rel 1 p p' → IsImageAtLevel₃ (i.full M hM) p u → IsImageAtLevel₃ i p' u' → x ≫ S.c = S.pt s u → y ≫ S'.c = S'.pt s u'

theorem R_uniq {i : Lev D} {M : ℕ} {hM : 0 < M} {S : Sh (i.full M hM) s₀} {S' : Sh i s₀}
    (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) {x : Sp Ω ⟶ S.X} {y y' : Sp Ω ⟶ S'.X}
    (hx : x ≫ S.f = spm s) (h : R S S' s x y) (h' : R S S' s x y') : y = y' := by
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc s x hx
  obtain ⟨u', hu'⟩ := en k D Ω (s.comp s₀) i p
  have := mono_c S'
  have r1 := (rc k D Ω (s.comp s₀)).1 p
  rw [← cancel_mono S'.c, h p p u u' r1 hp hu' hu.symm, h' p p u u' r1 hp hu' hu.symm]

end Hk
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Glue Sp)

theorem Hk.forgetEx_of_forgetLoc (fl : Hk.ForgetLoc) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    Hk.ForgetEx := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let σ := algebraMap K Ω
  have key : ∀ (x : Sp Ω ⟶ S.X), ∃ y : Sp Ω ⟶ S'.X, ∀ s : K →+* Ω, Hk.R S S' s x y := by
    intro x
    obtain ⟨T, _, w, hw, x', hx'⟩ := HeckeMaps.aff x
    obtain ⟨g, -, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
    refine ⟨x' ≫ g, fun s p p' u u' h1 h2 h3 h4 => ?_⟩
    have := hgp Ω s x' p p' u u' h1 h2 h3 (by rw [← Category.assoc, hx']; exact h4)
    simpa only [Category.assoc] using this
  let F := fun x => (key x).choose
  obtain ⟨h1, -⟩ := Hk.shimuraIntegralModel_finiteType_separated S
  obtain ⟨h2, h3⟩ := Hk.shimuraIntegralModel_finiteType_separated S'
  have := S.red
  obtain ⟨a, ha1, ha2⟩ := (gl K Ω σ S.X S'.X S.f S'.f).2.1 h3 F (fun z => by
    obtain ⟨T, _, w, hw, hz, -⟩ := Hf.ex_aff z ⊤ trivial
    obtain ⟨g, hg, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
    refine ⟨w.opensRange, w.isoOpensRange.inv ≫ g, hz, ?_, fun q hq => ?_⟩
    · rw [Category.assoc, hg, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    · have hR : Hk.R S S' σ (q ≫ w.opensRange.ι) (q ≫ w.isoOpensRange.inv ≫ g) := by
        intro p p' u u' h1 h2 h3 h4
        have := hgp Ω σ (q ≫ w.isoOpensRange.inv) p p' u u' h1 h2 h3
          (by simpa only [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp_assoc] using h4)
        simpa only [Category.assoc] using this
      exact Hk.R_uniq hs₀ lc en rc σ (by simpa only [Category.assoc] using hq) hR
        ((key (q ≫ w.opensRange.ι)).choose_spec σ))
  refine ⟨a, ha1, fun Ω' _ _ _ s p p' u u' x e1 e2 e3 e4 => ?_⟩
  obtain ⟨T, _, w, hw, x', hx'⟩ := HeckeMaps.aff x
  obtain ⟨g, hg, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
  have hwa : w ≫ a = g := by
    have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
    refine (gl K Ω σ (Sp T) S'.X (w ≫ S.f) S'.f).1 h3 _ _ (by rw [Category.assoc, ha1]) hg
      fun q hq => ?_
    have f1 : q ≫ w ≫ a = F (q ≫ w) := by
      rw [← Category.assoc]; exact ha2 _ (by simpa only [Category.assoc] using hq)
    rw [f1]
    symm
    refine Hk.R_uniq hs₀ lc en rc σ (x := q ≫ w) (by simpa only [Category.assoc] using hq) ?_
      ((key (q ≫ w)).choose_spec σ)
    intro p p' u u' h1 h2 h3 h4
    have := hgp Ω σ q p p' u u' h1 h2 h3 (by simpa only [Category.assoc] using h4)
    simpa only [Category.assoc] using this
  rw [← hx', Category.assoc, ← Category.assoc w a, hwa]
  exact hgp Ω' s x' p p' u u' e1 e2 e3 (by rw [← Category.assoc, hx']; exact e4)

theorem etale_forget_of_forgetLoc (fl : Hk.ForgetLoc) (fe : Hk.ForgetFE) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry)
    (rc : RelCalc) : EtFor :=
  etale_forget_of_forgetEx_forgetFE (Hk.forgetEx_of_forgetLoc fl gl lc en rc) fe lc en rc
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Sp spm)
def Hk.TorsLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀),
  Function.Injective s₀ → ∀ (T : Type) [CommRing T] (w : Sp T ⟶ S.X), IsOpenImmersion w →
  ∀ (s : K →+* T) (u : NaiveModuliObject₃ (i.full M hM) T), S.pt s u = w ≫ S.c → ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0
namespace Hk
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem tors_iso {i : Lev D} {T : Type} [CommRing T] {u u' : NaiveModuliObject₃ i T} (e : u.Iso u') {m : ℕ} (q : Fin i.r)
    (h : m • u'.Q q = 0) : m • u.Q q = 0 := by
  obtain ⟨θ, hi, -, -, -, hq⟩ := e
  have e1 : Hom.app θ (𝟙 _) (u.Q q) = u'.Q q := Subtype.ext (by rw [Hom.app_val]; exact hq q)
  have inj : Function.Injective (Hom.app θ (𝟙 (Sp T))) := fun a b hab => by
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simp only [Hom.app_val] at this
    exact (cancel_mono _).1 this
  apply inj
  rw [map_nsmul, e1, h, map_zero]

theorem baseChange_forget₄ {i : Lev D} {M : ℕ} {hM : 0 < M} {T T' : Type} [CommRing T] [CommRing T'] {φ : T →+* T'}
    {u : NaiveModuliObject₃ (i.full M hM) T} {u' : NaiveModuliObject₃ (i.full M hM) T'} {gA : u'.X.A ⟶ u.X.A} (h h')
    (b : u.IsNaiveObjectBaseChange₃ φ u' gA) : (forget u h).IsNaiveObjectBaseChange₃ φ (forget u' h') gA :=
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, fun s => b.2.2.2.2 _⟩
end Hk

theorem Hk.ForgetLoc_of (ob : ObjectBaseChangeCompatibility) (tl : Hk.TorsLoc) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    Hk.ForgetLoc := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀ T _ w hw
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S.f)
  obtain ⟨u, hu⟩ := S.pt_surj s (w ≫ S.c) (by rw [Category.assoc]; exact hs.symm)
  have ht := tl k D i M hM K s₀ S hs₀ T w hw s u hu
  let v := Hk.forget u ht
  have hsc : ∀ {Ω' : Type} [Field Ω'] (ψ : T →+* Ω'), spm ψ ≫ w ≫ S.f = spm (ψ.comp s) := fun ψ => by
    rw [← hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have bcl : ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (ψ : T →+* Ω'),
      ∃ (u₁ : NaiveModuliObject₃ (i.full M hM) Ω') (p : InfiniteLevelPoint₃ D ((ψ.comp s).comp s₀))
        (h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0), IsImageAtLevel₃ (i.full M hM) p u₁ ∧
        S.pt (ψ.comp s) u₁ = spm ψ ≫ w ≫ S.c ∧ S'.pt (ψ.comp s) (Hk.forget u₁ h₁) = spm ψ ≫ S'.pt s v := by
    intro Ω' _ _ _ ψ
    obtain ⟨uψ, gA, hb⟩ := (ob k D T Ω' ψ).1 (i.full M hM) u
    have e1 : S.pt (ψ.comp s) uψ = spm ψ ≫ w ≫ S.c := by rw [S.pt_bc s ψ u uψ gA hb, hu]
    obtain ⟨u₁, p, hu₁, hp⟩ := Hk.pts S hs₀ lc (ψ.comp s) (spm ψ ≫ w) (by rw [Category.assoc]; exact hsc ψ)
    have iso : uψ.Iso u₁ := (S.pt_iff _ uψ u₁).1 (by rw [e1, hu₁, Category.assoc])
    have iso' : u₁.Iso uψ := (S.pt_iff _ u₁ uψ).1 (by rw [e1, hu₁, Category.assoc])
    have hψ : ∀ r, i.m • uψ.Q (Fin.castAdd _ r) = 0 := fun r => Hk.tors_iso iso _ (Hk.torsion_of_levelImage hp r)
    refine ⟨u₁, p, Hk.torsion_of_levelImage hp, hp, by rw [hu₁, Category.assoc], ?_⟩
    rw [(S'.pt_iff _ _ _).2 (Hk.iso_forget _ hψ iso')]
    exact S'.pt_bc s ψ v _ gA (Hk.baseChange_forget₄ ht hψ hb)
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  have := S'.cl
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have := S.flat
  obtain ⟨h1, -⟩ := Hk.shimuraIntegralModel_finiteType_separated S
  have : Flat (w ≫ S.f) := inferInstance
  obtain ⟨g, hg, -⟩ := IsClosedImmersion.existsUnique_comp_eq_of_forall_geometricPoint_exists_comp_eq_of_flat
    (algebraMap K Ω) (algebraMap K Ω).injective (w ≫ S.f) (i := S'.c) (S'.pt s v) (by
      intro x _
      obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq x
      obtain ⟨u₁, p, h₁, hp, -, he⟩ := bcl Ω ψ
      have had := ((lc k D Ω _ i (Hk.isUnit_discriminant₅ hs₀ (ψ.comp s))).1 _).2 ⟨p, Hk.levelImage_forget₂ h₁ hp⟩
      obtain ⟨z, hz⟩ := (S'.adm (ψ.comp s) _ (ψ.comp s).injective).2 had
      exact ⟨z, by rw [hz, he]⟩)
  refine ⟨g, ?_, fun Ω' _ _ _ s' φ p p' u₁' u' hr hl hl' hx => ?_⟩
  · show g ≫ S'.c ≫ S'.π = _
    rw [← Category.assoc, hg, S'.pt_over, hs]
  · obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq φ
    have hs' : ψ.comp s = s' := by
      have e := Hk.ovr S s' u₁' _ (by rw [Category.assoc]; exact hx)
      rw [Category.assoc, hsc ψ] at e
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
    subst hs'
    obtain ⟨u₁, p₁, h₁, hp₁, hu₁, he⟩ := bcl Ω' ψ
    rw [hg, ← he]
    have iso : u₁.Iso u₁' := (S.pt_iff _ u₁ u₁').1 (by rw [hu₁, hx])
    rw [(S'.pt_iff _ _ _).2 (Hk.iso_forget h₁ (Hk.torsion_of_levelImage hl) iso)]
    refine (S'.pt_iff _ _ _).2 (((lc k D Ω' _ i (Hk.isUnit_discriminant₅ hs₀ _)).2.2 p p' _ u'
      (Hk.levelImage_forget₂ _ hl) hl').2 ⟨1, one_mem _, hr⟩)
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Lvc
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
export _root_.UnitaryShimuraModels.Lvc (lieTransport app_orderActionOnPoints)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem den_one (c : ℚ) (j : Fin (2 * D.g)) (h : c • D.e j ∈ D.Λ) : c.den = 1 := by
  have := D.e_ind c.den (Pi.single j c.num) _ h (by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]) j
  rw [Pi.single_eq_same] at this
  exact c.reduced.symm.eq_one_of_dvd (Int.natCast_dvd.1 this)
theorem sim_one {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) :
    ∃ u : RatModInt ≃+ RatModInt, ∀ y y', D.ψ (a • y) (a • y') = u (D.ψ y y') := by
  obtain ⟨c, u, hc, h⟩ := D.G_sim a
  have key : ∀ y, c • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by
    rw [← ha y, D.perf, D.perf]
    refine ⟨fun H y' hy' => ?_, fun H y' hy' => u.injective ?_⟩
    · have := h y (a⁻¹ • y')
      rw [smul_inv_smul] at this
      rw [this, H _ ((ha _).1 (by rwa [smul_inv_smul])), map_zero]
    · rw [← h, H _ ((ha _).2 hy'), map_zero]
  let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  have h1 := den_one c j ((key _).2 (D.e_mem j))
  have h2 := den_one c⁻¹ j ((key _).1 (by rw [smul_inv_smul₀ hc.ne']; exact D.e_mem j))
  have h3 : c = 1 := by
    rw [Rat.den_inv_of_ne_zero hc.ne'] at h2
    have := Rat.num_pos.2 hc
    exact Rat.ext (by rw [Rat.num_one]; omega) h1
  exact ⟨u, by simpa [h3] using h⟩
section
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}
end
theorem kottwitzCondition_of_iso₄ {T : Type} [CommRing T] {s : 𝓞 k →+* T} {X Y : AbS T D.g} {i : D.O →+* End X} {j : D.O →+* End Y}
    (θ : Hom X Y) [IsIso (Hom.m θ)] (h : IsOrderLinearHom i j θ) (K : KottwitzCondition₃ D s X i) : KottwitzCondition₃ D s Y j := by
  obtain ⟨d, Dv, h1, h2⟩ := K
  exact ⟨lieTransport θ d, Dv, fun b T _ _ I hI a v =>
    (app_orderActionOnPoints h b _).symm.trans (congrArg (Hom.app θ _) (h1 b T I hI a v)), h2⟩
end SG.Lvc

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Lvc
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
export _root_.UnitaryShimuraModels.Lvc (W app_inj app_surj mem_polarisationKernel_iff_weilPairing locallyIso_iff_class_eq lIso_pb_iff_pbc_cl_eq app_orderActionOnPoints isOrderLinearHom_iff)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω]
theorem nsmul_inv (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
variable {X : AbS Ω D.g} {ι : D.O →+* End X} {L : X.A.Modules} {t : ℕ}
theorem eta_tors (μ : Mark D X ι L t) {m : ℕ} {y : D.V} (h : m • y ∈ D.Λ) : m • μ.η y = 0 := by
  rw [← map_nsmul, μ.ker]; exact h
theorem eta_eq (μ : Mark D X ι L t) {y z : D.V} (h : y - z ∈ D.Λ) : μ.η y = μ.η z := by
  rw [← sub_eq_zero, ← map_sub, μ.ker]; exact h
variable [IsAlgClosed Ω] [CharZero Ω]
theorem inK_marking_iff (hL : Inv L) (μ : Mark D X ι L t) (y : D.V) : MemPolarisationKernel X L (μ.η y) ↔ t • μ.η y = 0 := by
  obtain ⟨m, hm, hy⟩ := D.tors y
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  have e : ∀ z, D.ψ ((t * m) • y) z = D.ψ (t • y) (m • z) := fun z => by
    simp only [map_nsmul, AddMonoidHom.nsmul_apply, smul_smul, mul_comm]
  rw [mem_polarisationKernel_iff_weilPairing hL hm (eta_tors μ hy), ← map_nsmul, μ.ker, D.perf]
  refine ⟨fun h z hz => ?_, fun h x hx => ?_⟩
  · have hz' : m • (m : ℚ)⁻¹ • z ∈ D.Λ := by rwa [nsmul_inv m hm]
    have := (W.existsUnique_weilPairing_value hL hm (eta_tors μ hy) (eta_tors μ hz')).unique (hw m y _ hm hy hz') (h _ (eta_tors μ hz'))
    rw [e, nsmul_inv m hm, Units.val_eq_one, map_eq_one_iff ζ hζ] at this
    exact this
  · obtain ⟨z, rfl⟩ := μ.surj x m hm hx
    rw [← map_nsmul, μ.ker] at hx
    have := hw m y z hm hy hx
    rw [e, h _ hx, ofAdd_zero, map_one] at this
    exact this
variable {s : 𝓞 k →+* Ω} {i : Lev D}
theorem t_pos (i : Lev D) : 0 < i.t := by have := i.ht; omega
omit [CharZero Ω] in
theorem torsion_of_inK (u : NaiveModuliObject₃ i Ω) (x : u.X.P Ω) (hx : MemPolarisationKernel u.X u.u.pol x) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  obtain ⟨N, P, hP⟩ := u.u.pol_veryAmple
  have f1 := (Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections Ω u.X.f u.X.L u.X.comm
    u.X.bundle D.g u.X.dim u.u.pol hL ⟨N, P, ((IsClosedImmersion.iff_isFinite_and_mono _).1 hP).1⟩).1
  have f2 : {x : u.X.Pt (𝟙 _) | Polarisation.MemKernel u.X.f u.X.L u.u.pol _ x}.Finite :=
    f1.subset fun x hx => (RosatiCalculusLemmas.mem_kernelPts_iff₂ (X := u.X) hL x).2 hx
  rw [← RosatiCalculusLemmas.specMap_algebraMap_eq_id₂] at f2
  have f3 : (Set.range fun n : ℕ => n • x).Finite :=
    f2.subset (by rintro _ ⟨n, rfl⟩; exact RosatiCalculusLemmas.memKernel_nsmul (X := u.X) hL n x hx)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.1 (finite_multiples.1 f3)
theorem kEq_of_admissible (u : NaiveModuliObject₃ i Ω) (h : u.Adm s) : KEq u.X u.u.pol i.t := by
  obtain ⟨-, μ, -⟩ := h
  refine RosatiCalculusLemmas.keq i.t u.u.pol_isInvertible (t_pos i) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨n, hn, h⟩ := torsion_of_inK u x hx
    obtain ⟨y, rfl⟩ := μ.surj x n hn h
    exact (inK_marking_iff u.u.pol_isInvertible μ y).1 hx
  · obtain ⟨y, rfl⟩ := μ.surj x _ (t_pos i) hx
    exact (inK_marking_iff u.u.pol_isInvertible μ y).2 hx
theorem exists_levelImage_of_admissible₂ (bc : AbelianSchemeBaseChangeExists) (u : NaiveModuliObject₃ i Ω) (h : u.Adm s) : ∃ p : InfiniteLevelPoint₃ D s, IsImageAtLevel₃ i p u := by
  have K := kEq_of_admissible u h
  obtain ⟨hk, μ, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have ht := t_pos i
  obtain ⟨c1, c2, c3, c4, -⟩ := clCalc_of_bcEx bc Ω D.g D.g u.X u.X
  obtain ⟨r1, r2, -, -, r5⟩ := rosatiCalculus_of_clCalc (clCalc_of_bcEx bc) Ω D.g u.X D.O u.ι
  obtain ⟨r5, r6, r7⟩ := r5 D.a D.t₀ D.a.2 D.odd D.a_tr
  obtain ⟨M₀, h₀, e₀⟩ := RosatiCalculusLemmas.root i.t u.u.pol hL ht fun x => (K Ω x).2
  have ro := (r2 _ _ h₀ ht).1 (r1 _ _ hL (invertible_tensorPower h₀ _) e₀ u.ros)
  obtain ⟨M, hM, e, hn⟩ := r7 M₀ h₀ ro
  have e' : SameCl u.X u.u.pol (tp M i.t) :=
    c1.trans (x := ⟨_, hL⟩) (y := ⟨_, invertible_tensorPower h₀ _⟩) (z := ⟨_, invertible_tensorPower hM _⟩) e₀ ((c4 _ _ _ h₀ hM ht).2 e)
  have li := (locallyIso_iff_class_eq hL (invertible_tensorPower hM _)).1 (r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn))
  obtain ⟨ε⟩ := cl_eq.1 li
  have K1 : KEq u.X M 1 := RosatiCalculusLemmas.keq 1 hM one_pos fun x => by
    obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ i.t ht x
    rw [one_smul, ← K Ω y]
    exact (RosatiCalculusLemmas.memKernel_iff_nsmul_of_sameCl hL hM e' y).symm
  have hp : Pos u.X u.u.pol := fun k' _ _ sk => by
    have := u.u.pol_finrank k' sk
    exact (Nat.succ_pos _).trans_eq this.symm
  refine ⟨{ X := u.X, i := u.ι, L := M, inv := hM, ker := K1, nrm := hn, ros := r1 _ _ h₀ hM e ro,
            pos := (RosatiCalculusLemmas.pos_root _ _ hL hM ht ht K e').1 hp, kott := hk,
            μ := ⟨μ.η, μ.lin, μ.ker, μ.surj, ?_⟩ }, Hom.id u.X, (inferInstance : IsIso (𝟙 u.X.A)),
    isOrderLinearHom_iff.2 fun b => (Category.comp_id _).trans (Category.id_comp _).symm,
    (lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower hM _)).2 ((picPullback_id _).trans li),
    fun j => (Category.comp_id _).trans (h1 j), fun j => (Category.comp_id _).trans (h2 j)⟩
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have a : ∀ z : D.V, m • z ∈ D.Λ → (m * i.t) • (i.t : ℚ)⁻¹ • z ∈ D.Λ := fun z hz => by
    rwa [mul_smul, nsmul_inv _ ht]
  have := (W.root hM hm ht (eta_tors μ (a y hy)) (eta_tors μ (a y' hy'))).1
    (W.iso ε.symm (hw _ _ _ (Nat.mul_pos hm ht) (a y hy) (a y' hy')))
  rw [← map_nsmul, ← map_nsmul, nsmul_inv _ ht, nsmul_inv _ ht, mul_smul, mul_smul, nsmul_inv _ ht,
    map_nsmul D.ψ i.t, AddMonoidHom.nsmul_apply, ← map_nsmul, nsmul_inv _ ht] at this
  rw [one_mul]
  exact this
theorem admissible_of_levelImage₂ {p : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ i Ω} (h : IsImageAtLevel₃ i p u) : u.Adm s := by
  obtain ⟨θ, hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  obtain ⟨ε⟩ := cl_eq.1 ((locallyIso_iff_class_eq (invertible_pullback _ hL) (invertible_tensorPower p.inv _)).1 hp)
  refine ⟨kottwitzCondition_of_iso₄ θ hl p.kott, ⟨(Hom.app θ _).comp p.μ.η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ?_⟩, h1, h2⟩
  · exact (congrArg (Hom.app θ _) (p.μ.lin b y)).trans (app_orderActionOnPoints hl b _)
  · exact (map_eq_zero_iff _ (app_inj θ _)).trans (p.μ.ker y)
  · obtain ⟨x, rfl⟩ := app_surj θ _ x
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn (app_inj θ _ (by rw [map_nsmul, hx, map_zero]))
    exact ⟨y, rfl⟩
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have hx := eta_tors p.μ hy
  have hx' := eta_tors p.μ hy'
  obtain ⟨c, hc, -⟩ := W.existsUnique_weilPairing_value (x := Hom.app θ _ (p.μ.η y)) (y := Hom.app θ _ (p.μ.η y')) hL hm
    (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hx', map_zero])
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (t_pos i).ne'
  have h3 := W.tp p.inv hm hx hx' (hw m y y' hm hy hy') r
  rw [← Nat.succ_eq_add_one, ← hr] at h3
  have := (W.existsUnique_weilPairing_value (invertible_pullback _ hL) hm hx hx').unique (W.pb θ hx hc) (h3.iso ε)
  rw [this, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, one_mul, ← AddMonoidHom.nsmul_apply,
    ← map_nsmul, ← mul_smul] at hc
  exact hc
end SG.Lvc

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Lvc
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
export _root_.UnitaryShimuraModels.Lvc (W app_inj app_surj exists_A exists_inv exists_u lIso_pb_iff_pbc_cl_eq app_orderActionOnPoints isOrderLinearHom_iff)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}
def Mid (i : Lev D) (p p' : InfiniteLevelPoint₃ D s) (α : Hom p.X p'.X) : Prop :=
  IsIso (Hom.m α) ∧ IsOrderLinearHom p.i p'.i α ∧ pbc (Hom.m α) (i.t • cl p'.L p'.inv) = i.t • cl p.L p.inv ∧
    (∀ j, Hom.app α _ (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)) = p'.μ.η ((i.n : ℚ)⁻¹ • D.e j)) ∧
    ∀ r, Hom.app α _ (p.μ.η (i.x r)) = p'.μ.η (i.x r)
theorem iso_iff_mid {p p' : InfiniteLevelPoint₃ D s} {u u' : NaiveModuliObject₃ i Ω} (h : IsImageAtLevel₃ i p u) (h' : IsImageAtLevel₃ i p' u') :
    u.Iso u' ↔ ∃ α, Mid i p p' α := by
  obtain ⟨θ, hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨θ', hθ', hl', hp', h1', h2'⟩ := h'
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  replace hp := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp).trans (cl_tensorPower p.inv _ _)
  replace hp' := ((lIso_pb_iff_pbc_cl_eq hL' (invertible_tensorPower p'.inv _)).1 hp').trans (cl_tensorPower p'.inv _ _)
  rw [isOrderLinearHom_iff] at hl hl'
  simp only [RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp] at h1 h2 h1' h2'
  constructor
  · rintro ⟨φ, hφ, l, q, a1, a2⟩
    obtain ⟨ψ, hψ⟩ := exists_inv θ'
    rw [isOrderLinearHom_iff] at l
    replace q := (lIso_pb_iff_pbc_cl_eq hL' hL).1 q
    have e : Hom.m (Hom.comp ψ (Hom.comp φ θ)) ≫ Hom.m θ' = Hom.m θ ≫ Hom.m φ := by simp [hψ]
    refine ⟨Hom.comp ψ (Hom.comp φ θ), by simp only [Hom.comp_m, hψ]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_, ?_,
      fun j => Subtype.ext ?_, fun j => Subtype.ext ?_⟩
    · rw [← cancel_mono (Hom.m θ'), Category.assoc, Category.assoc, hl', e, reassoc_of% e, reassoc_of% hl, l]
    · rw [← hp', picPullback_comp, e, ← picPullback_comp, q, hp]
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, reassoc_of% h1, h1']
      exact a1 j
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, reassoc_of% h2, a2, h2']
  · rintro ⟨α, hα, l, q, a1, a2⟩
    obtain ⟨ψ, hψ⟩ := exists_inv θ
    rw [isOrderLinearHom_iff] at l
    have e : Hom.m θ ≫ Hom.m (Hom.comp θ' (Hom.comp α ψ)) = Hom.m α ≫ Hom.m θ' := by simp [hψ]
    refine ⟨Hom.comp θ' (Hom.comp α ψ), by simp only [Hom.comp_m, hψ]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_,
      (lIso_pb_iff_pbc_cl_eq hL' hL).2 ?_, fun j => ?_, fun j => ?_⟩
    · rw [← cancel_epi (Hom.m θ), ← reassoc_of% hl, e, reassoc_of% e, reassoc_of% l, hl']
    · rw [Hom.comp_m, Hom.comp_m, ← picPullback_comp, ← picPullback_comp, hp', q, ← hp, picPullback_comp, hψ, IsIso.inv_hom_id, picPullback_id]
    · rw [← h1, ← h1']
      refine (Category.assoc _ (Hom.m θ) _).trans ?_
      rw [e, ← a1, Hom.app_val, Category.assoc]
    · rw [← h2, ← h2', Category.assoc, e, ← a2, Hom.app_val, Category.assoc]
variable [IsAlgClosed Ω] [CharZero Ω]
theorem mid_rel {p p' : InfiniteLevelPoint₃ D s} {α : Hom p.X p'.X} (h : Mid i p p' α) : ∃ a ∈ i.K, Rel a p p' := by
  obtain ⟨hα, l, q, a1, a2⟩ := h
  have q' : cl _ (invertible_tensorPower p.inv i.t) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) i.t) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, ← map_nsmul, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm (t_pos i) ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have fix : ∀ y, Hom.app α _ (p.μ.η y) = p'.μ.η y → δ • y - y ∈ D.Λ := fun y e =>
    (Submodule.Quotient.eq _).1 ((d2 y).trans ((hA y y).2 e))
  refine ⟨δ, ⟨d1, fun j => fix _ (a1 j), fun j => fix _ (a2 j)⟩, 1, i.t, i.t, α, one_pos, t_pos i, t_pos i, l, ?_,
    fun y => ?_⟩
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
  · rw [one_smul]; exact (hA _ _).1 (d2 y).symm
omit [IsAlgClosed Ω] [CharZero Ω] in
theorem exists_twist (p : InfiniteLevelPoint₃ D s) {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) :
    ∃ μ : Mark D p.X p.i p.L 1, ∀ y, μ.η y = p.μ.η (a • y) := by
  refine ⟨⟨p.μ.η.comp (DistribSMul.toAddMonoidHom D.V a), fun b y => ?_, fun y => (p.μ.ker _).trans (ha y),
    fun x n hn hx => ?_, ?_⟩, fun _ => rfl⟩
  · exact (congrArg p.μ.η (D.G_lin a b y)).trans (p.μ.lin b _)
  · obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    exact ⟨a⁻¹ • y, congrArg p.μ.η (smul_inv_smul a y)⟩
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨v, hv⟩ := sim_one ha
  have e : ∀ (m : ℕ) (y : D.V), m • a • y = a • m • y := fun m y =>
    (map_nsmul (DistribSMul.toAddMonoidHom D.V a) m y).symm
  refine ⟨ζ.comp (AddMonoidHom.toMultiplicative v.toAddMonoidHom), hζ.comp v.injective, fun m y y' hm hy hy' => ?_⟩
  have := hw m (a • y) (a • y') hm (by rwa [e, ha]) (by rwa [e, ha])
  rw [e, hv] at this
  exact this
theorem rel_mid (rc : RelCalc) {p p' : InfiniteLevelPoint₃ D s} {a : D.G} (ha : a ∈ i.K) (h : Rel a p p') : ∃ α, Mid i p p' α := by
  obtain ⟨μ, hμ⟩ := exists_twist p ha.1
  obtain ⟨m, c, c', φ, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨θ, ⟨hθ, l, q⟩, e⟩ := (rc k D Ω s).2.2.2.1 { p with μ := μ } p'
    ⟨m, c, c', φ, h1, h2, h3, h4, h5, fun y => by rw [one_smul]; exact (congrArg (Hom.app φ _) (hμ y)).trans (h6 y)⟩
  have fix : ∀ y, a • y - y ∈ D.Λ → Hom.app θ _ (p.μ.η y) = p'.μ.η y := fun y hy =>
    (congrArg (Hom.app θ _) ((hμ y).trans (eta_eq p.μ hy)).symm).trans (e y)
  refine ⟨θ, hθ, l, ?_, fun j => fix _ (ha.2.1 j), fun j => fix _ (ha.2.2 j)⟩
  rw [map_nsmul]
  exact congrArg (i.t • ·) ((lIso_pb_iff_pbc_cl_eq p'.inv p.inv).1 q)
end SG.Lvc
open _root_.MiddleDegreeVanishing.SG.Lvc in
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos in
theorem SG.levelStructureCalculus_of_relCalc (bc : UnitaryShimuraModels.AbelianSchemeBaseChangeExists) (rc : SG.RelCalc) : SG.LevelStructureCalculus := fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun u => ⟨exists_levelImage_of_admissible₂ bc u, fun ⟨_, h⟩ => admissible_of_levelImage₂ h⟩, kEq_of_admissible, fun _ _ _ _ h h' =>
    (iso_iff_mid h h').trans ⟨fun ⟨_, h⟩ => mid_rel h, fun ⟨_, ha, h⟩ => rel_mid rc ha h⟩⟩

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (hom_app_id oLinear_comp oLinear_id sameCl_tensorPower_pullback_iff)
open AbS Cl
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}






variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

theorem rel_refl (p : InfiniteLevelPoint₃ D s) : Rel 1 p p := by
  refine ⟨1, 1, 1, Hom.id p.X, one_pos, one_pos, one_pos, oLinear_id p.i, ?_, fun y => ?_⟩
  · rw [sameCl_tensorPower_pullback_iff _ p.inv p.inv]; intro T t x y; simp [hom_app_id]
  · rw [hom_app_id, one_smul, one_smul]

theorem rel_trans {δ δ' : D.G} {p p' p'' : InfiniteLevelPoint₃ D s} (h1 : Rel δ p p') (h2 : Rel δ' p' p'') :
    Rel (δ * δ') p p'' := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h1
  obtain ⟨m', d, d', φ', hm', hd, hd', hφ', hL', hη'⟩ := h2
  refine ⟨m * m', d * c, d' * c', Hom.comp φ' φ, Nat.mul_pos hm hm', Nat.mul_pos hd hc,
    Nat.mul_pos hd' hc', oLinear_comp hφ hφ', ?_, fun y => ?_⟩
  · rw [sameCl_tensorPower_pullback_iff _ p''.inv p.inv]
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    rw [sameCl_tensorPower_pullback_iff _ p''.inv p'.inv] at hL'
    intro T t x y
    rw [Hom.comp_app, Hom.comp_app, mul_comm d' c', mul_smul, hL', smul_comm, hL, ← mul_smul]
  · rw [Hom.comp_app, mul_smul, hη, map_nsmul, map_nsmul, hη', ← map_nsmul, mul_smul]

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (IsogCrit app_nsmul_hom ker_of_sameCl oLinear_app_comm ptDet sameCl_tensorPower_pullback_iff)
open AbS Cl



variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem div_nsmul (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem exists_quasiInverse_of_marking_relation₂ (ic : IsogCrit) (isog : IsogOf) (fac : Factor) {δ : D.G} {p p' : InfiniteLevelPoint₃ D s} {m c c' : ℕ}
    {φ : Hom p.X p'.X} (hm : 0 < m) (hc : 0 < c) (hL : SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c))
    (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) :
    ∃ ψ : Hom p'.X p.X, Hom.comp ψ φ = c • Hom.id p.X ∧ Hom.comp φ ψ = c • Hom.id p'.X := by
  have hk := ker_of_sameCl φ p.inv p'.inv 1 c c' p.ker hL
  have hi : IsIsog φ := ic Ω D.g p.X p'.X φ c hc (fun T _ _ x hx => by simpa using hk T x hx) fun y n hn hy => by
    obtain ⟨z, rfl⟩ := p'.μ.surj y n hn hy
    exact ⟨_, by rw [hη, div_nsmul m hm]⟩
  obtain ⟨ψ, hψ, -⟩ := fac Ω D.g D.g D.g p.X p'.X p.X φ (c • Hom.id p.X) hi fun T _ _ x hx => by
    rw [app_nsmul_id]; simpa using hk T x hx
  exact ⟨ψ, hψ, (isog Ω D.g p.X p'.X φ ψ c hc hψ).2⟩

theorem linear_quasiInverse (rig : Rigid) {δ : D.G} {p p' : InfiniteLevelPoint₃ D s} {m c : ℕ} (hm : 0 < m) {φ : Hom p.X p'.X}
    {ψ : Hom p'.X p.X} (hφ : IsOrderLinearHom p.i p'.i φ) (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y))
    (h1 : Hom.comp ψ φ = c • Hom.id p.X) : IsOrderLinearHom p'.i p.i ψ := fun b => by
  have e : ∀ w : p.X.P Ω, Hom.app ψ _ (Hom.app φ _ w) = c • w := fun w => by
    rw [← Hom.comp_app, h1, app_nsmul_id]
  refine ptDet rig _ _ fun x n hn hx => ?_
  obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
  rw [← div_nsmul m hm y, ← hη, Hom.comp_app, Hom.comp_app, ← oLinear_app_comm hφ, e, e, map_nsmul]

theorem rel_inv (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) {δ : D.G} {p p' : InfiniteLevelPoint₃ D s}
    (h : Rel δ p p') : Rel δ⁻¹ p' p := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
  obtain ⟨ψ, h1, h2⟩ := exists_quasiInverse_of_marking_relation₂ ic isog fac hm hc hL hη
  have hψ := linear_quasiInverse rig hm hφ hη h1
  have e : ∀ w : p.X.P Ω, Hom.app ψ _ (Hom.app φ _ w) = c • w := fun w => by
    rw [← Hom.comp_app, h1, app_nsmul_id]
  have e2 : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) w, Hom.app φ t (Hom.app ψ t w) = c • w := fun t w => by
    rw [← Hom.comp_app, h2, app_nsmul_id]
  refine ⟨c, m ^ 2 * c' * c ^ 2, c, m • ψ, hc, by positivity, hc, fun b => ?_, ?_, fun y => ?_⟩
  · apply Subtype.ext
    show Hom.app (m • ψ) _ (p'.i b).1 = Hom.app (End.h (p.i b)) _ (m • ψ).1
    rw [app_nsmul_hom, AddSubgroup.coe_nsmul, map_nsmul]
    exact congrArg (m • ·) (congrArg Subtype.val (hψ b))
  · rw [sameCl_tensorPower_pullback_iff _ p.inv p'.inv]
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    intro T t u v
    have key : c • bil (cl p.L p.inv) (Hom.app ψ t u) (Hom.app ψ t v) = (c' * c * c) • bil (cl p'.L p'.inv) u v := by
      rw [← hL, e2, e2, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul]
    rw [app_nsmul_hom, app_nsmul_hom, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul,
      show c * m * m = (m * m) * c by ring, mul_smul, key, smul_smul]
    congr 1; ring
  · rw [app_nsmul_hom, ← map_nsmul (Hom.app ψ _), ← map_nsmul p'.μ.η, ← hη, e, smul_inv_smul, map_nsmul]

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}




variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

theorem dvd_of_tors {p : InfiniteLevelPoint₃ D s} {a b : ℕ} (hb : 0 < b) (h : ∀ x : p.X.P Ω, b • x = 0 → a • x = 0) : b ∣ a := by
  let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  have h1 : b • p.μ.η ((b : ℚ)⁻¹ • D.e j) = 0 := by
    rw [← map_nsmul, div_nsmul b hb, p.μ.ker]; exact D.e_mem j
  have h2 := h _ h1
  rw [← map_nsmul, p.μ.ker, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at h2
  have hden := Lvc.den_one _ j h2
  have hq := Rat.coe_int_num_of_den_eq_one hden
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (a : ℚ) = b * ((a : ℚ) * (b : ℚ)⁻¹).num := by rw [hq]; field_simp
  exact Int.natCast_dvd_natCast.1 ⟨_, by exact_mod_cast e⟩

theorem eq_of_principal {p : InfiniteLevelPoint₃ D s} {M : p.X.A.Modules} (hM : Inv M) (hK : KEq p.X M 1) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t), a • bil (cl M hM) x y = b • bil (cl p.L p.inv) x y) :
    a = b := by
  refine Nat.dvd_antisymm (dvd_of_tors (p := p) ha fun x hx => ?_) (dvd_of_tors (p := p) hb fun x hx => ?_)
  · have : MemPolarisationKernel p.X p.L (b • x) := by
      rw [inK_iff_pairing_eq_zero p.inv]; intro T ψ y
      rw [map_nsmul, bil_nsmul_right, ← h, ← bil_nsmul_right, ← map_nsmul, hx, map_zero, bil_zero_right]
    simpa using (p.ker Ω _).1 this
  · have : MemPolarisationKernel p.X M (a • x) := by
      rw [inK_iff_pairing_eq_zero hM]; intro T ψ y
      rw [map_nsmul, bil_nsmul_right, h, ← bil_nsmul_right, ← map_nsmul, hx, map_zero, bil_zero_right]
    simpa using (hK Ω _).1 this

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (IsogCrit hfac hom_app_id kEq_one_pb_of_iso neg_comm ptDet sameCl_tensorPower_pullback_iff)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem div_hom (isog : IsogOf) (fac : Factor) {p p' : InfiniteLevelPoint₃ D s} {m : ℕ} (hm : 0 < m) (φ : Hom p.X p'.X)
    (hη : ∀ y, Hom.app φ _ (p.μ.η ((1 : D.G) • y)) = p'.μ.η (m • y)) :
    ∃ θ : Hom p.X p'.X, Hom.comp θ (m • Hom.id p.X) = φ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y := by
  obtain ⟨θ, hθ, -⟩ := hfac isog fac φ m hm fun x hx => by
    obtain ⟨z, rfl⟩ := p.μ.surj x m hm hx
    rw [← one_smul D.G z, hη, (p'.μ.ker _).2]
    rw [← map_nsmul, p.μ.ker] at hx; exact hx
  refine ⟨θ, hθ, fun y => ?_⟩
  rw [← div_nsmul m hm y, map_nsmul, ← app_nsmul_id, ← Hom.comp_app, hθ, ← one_smul D.G ((m : ℚ)⁻¹ • y), hη,
    one_smul, div_nsmul m hm]

theorem rel_one_iso (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus)
    {p p' : InfiniteLevelPoint₃ D s} (h : Rel 1 p p') :
    ∃ θ, PObj.IsIsoBy p.toPObj p'.toPObj θ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
  obtain ⟨θ, hθ, hθη⟩ := div_hom isog fac hm φ hη
  obtain ⟨m₂, -, -, φ₂, hm₂, -, -, -, -, hη₂⟩ := rel_inv rig ic isog fac ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩
  rw [inv_one] at hη₂
  obtain ⟨θ', -, hθη'⟩ := div_hom isog fac hm₂ φ₂ hη₂
  have e1 : Hom.comp θ' θ = Hom.id p.X := ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    rw [Hom.comp_app, hθη, hθη', hom_app_id]
  have e2 : Hom.comp θ θ' = Hom.id p'.X := ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
    rw [Hom.comp_app, hθη', hθη, hom_app_id]
  have hiso : IsIso (Hom.m θ) := ⟨⟨Hom.m θ', congrArg Hom.m e1, congrArg Hom.m e2⟩⟩
  have hol : IsOrderLinearHom p.i p'.i θ := fun b => ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    have l1 := p.μ.lin b y
    have l2 := p'.μ.lin b y
    simp only [orderActionOnPoints] at l1 l2
    rw [Hom.comp_app, Hom.comp_app, hθη, ← l1, hθη, l2]
  refine ⟨θ, ⟨hiso, hol, ?_⟩, hθη⟩
  have hφθ : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x : p.X.Pt t), Hom.app φ t x = m • Hom.app θ t x := fun t x => by
    rw [← hθ, Hom.comp_app, app_nsmul_id, map_nsmul]
  have hbil : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t),
      (c' * m * m) • bil (cl p'.L p'.inv) (Hom.app θ t x) (Hom.app θ t y) = c • bil (cl p.L p.inv) x y := by
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    intro T t x y
    rw [← hL, hφθ, hφθ, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul]
  have hK := kEq_one_pb_of_iso e2 e1 p'.inv p'.ker
  have hcN : c' * m * m = c := eq_of_principal (p := p) (invertible_pullback _ p'.inv) hK (by positivity) hc
    fun T t x y => by rw [cl_pullback₂ _ p'.inv, bil_picPullback_eq_bil_app]; exact hbil T t x y
  have hsc : SameCl p.X (pb (Hom.m θ) p'.L) p.L := by
    refine ((cc Ω D.g D.g p.X p.X).2.2.2.1 _ _ (c' * m * m) (invertible_pullback _ p'.inv) p.inv (by positivity)).1 ?_
    rw [sameCl_tensorPower_pullback_iff θ p'.inv p.inv]; intro T t x y; rw [hbil, hcN]
  have hnrm : Nrm p.X p.i (D.a : D.O) (pb (Hom.m θ) p'.L) := by
    refine ⟨?_, ?_⟩
    · show LocallyIsomorphicOnBase p.X (pb (Polarisation.negMor p.X.f p.X.L) (pb (Hom.m θ) p'.L)) (pb (Hom.m θ) p'.L)
      rw [Lvc.locallyIso_iff_class_eq (invertible_pullback _ (invertible_pullback _ p'.inv)) (invertible_pullback _ p'.inv)]
      have h0 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p'.inv) p'.inv).1 p'.nrm.1
      change pbc _ (pbc _ (cl p'.L p'.inv)) = pbc _ (cl p'.L p'.inv)
      rw [picPullback_comp, neg_comm, ← picPullback_comp]; exact congrArg _ h0
    · rw [Lvc.locallyIso_iff_class_eq (invertible_pullback _ (invertible_pullback _ p'.inv)) (invertible_pullback _ (invertible_pullback _ p'.inv))]
      have h0 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p'.inv) (invertible_pullback _ p'.inv)).1 p'.nrm.2
      change pbc _ (pbc _ (cl p'.L p'.inv)) = pbc _ (pbc _ (cl p'.L p'.inv))
      have o1 := congrArg Hom.m (hol (D.a : D.O))
      have o2 := congrArg Hom.m (hol (star (D.a : D.O)))
      simp only [Hom.comp_m] at o1 o2
      rw [picPullback_comp, picPullback_comp, o1, o2, ← picPullback_comp, ← picPullback_comp]; exact congrArg _ h0
  exact ((rc Ω D.g p.X D.O p.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _ (invertible_pullback _ p'.inv) p.inv
    hsc hnrm p.nrm

end SG.HeckeRelationCalculus

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeMapPointExt
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

def Deep (b : D.G) (N : ℕ) : Prop := ∀ y ∈ D.Λ, ∃ z ∈ D.Λ, b • y - y = N • z

theorem nsmul_cancel {d : ℕ} (hd : 0 < d) {x y : D.V} (h : d • x = d • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0) h

theorem nsmul_inv {d : ℕ} (hd : 0 < d) (y : D.V) : d • ((d : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hd.ne'), one_smul]

theorem deep_full (i : Lev D) {N : ℕ} (hN : 0 < N) {b : D.G} (hb : b ∈ (i.full N hN).K) : Deep b N := by
  intro y hy
  obtain ⟨c, z, hz, rfl⟩ := D.e_span N y hN hy
  let f : D.V →+ D.V := DistribSMul.toAddMonoidHom D.V b - AddMonoidHom.id _
  have hf : ∀ y, f y = b • y - y := fun _ => rfl
  let w : Fin (2 * D.g) → D.V := fun j => f ((N : ℚ)⁻¹ • D.e j)
  have h1 : ∀ j, f (D.e j) = N • w j := fun j => by
    rw [← map_nsmul, nsmul_inv hN]
  have h2 : ∀ j, w j ∈ D.Λ := fun j => by
    have := hb.2.2 (Fin.natAdd i.r j)
    change b • ((N : ℚ)⁻¹ • D.e j) - (N : ℚ)⁻¹ • D.e j ∈ D.Λ
    simpa [Lev.full, Fin.append_right] using this
  refine ⟨∑ j, c j • w j + f z, D.Λ.add_mem (D.Λ.sum_mem fun j _ => D.Λ.toAddSubgroup.zsmul_mem (h2 j) (c j))
    (D.Λ.sub_mem ((hb.1 z).2 hz) hz), ?_⟩
  rw [← hf, map_add, map_sum, map_nsmul, smul_add, Finset.smul_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_zsmul, h1, smul_comm]

theorem deep_conj {M N : ℕ} (hM : 0 < M) {δ b : D.G} (hδ : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ)
    (hb : Deep b (M * M * N)) : Deep (δ * b * δ⁻¹) N := by
  intro y hy
  obtain ⟨z, hz, e⟩ := hb _ (hδ y hy).2
  refine ⟨M • δ • z, (hδ z hz).1, nsmul_cancel hM ?_⟩
  have : δ • (b • (M • δ⁻¹ • y) - M • δ⁻¹ • y) = M • ((δ * b * δ⁻¹) • y - y) := by
    rw [smul_sub, nsmul_sub, smul_comm b M, smul_comm δ M, smul_comm δ M, smul_inv_smul, mul_smul, mul_smul]
  rw [← this, e, smul_comm δ, smul_smul, smul_smul]
  congr 1
  ring

theorem deep_tors {N d : ℕ} {c : D.G} (hc : Deep c N) (hd : 0 < d) (hN : d ∣ N) {y : D.V} (hy : d • y ∈ D.Λ) :
    c • y - y ∈ D.Λ := by
  obtain ⟨z, hz, e⟩ := hc _ hy
  obtain ⟨q, rfl⟩ := hN
  have : c • y - y = q • z := nsmul_cancel hd (by rw [nsmul_sub, ← smul_comm, e, mul_nsmul'])
  rw [this]; exact nsmul_mem hz q

theorem deep_stab {N : ℕ} {c : D.G} (hc : Deep c N) {y : D.V} (hy : y ∈ D.Λ) : c • y ∈ D.Λ := by
  obtain ⟨z, hz, e⟩ := hc _ hy
  rw [sub_eq_iff_eq_add.1 e]; exact D.Λ.add_mem (nsmul_mem hz N) hy

theorem conj_mem {M : ℕ} (hM : 0 < M) {δ : D.G} (hδ : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) (i j : Lev D)
    (hN : 0 < M * M * (j.n * j.m)) {b : D.G} (hb : b ∈ (i.full _ hN).K) : δ * b * δ⁻¹ ∈ j.K := by
  have hn : 0 < j.n := by have := j.hn; omega
  have h1 := deep_conj hM hδ (deep_full i hN hb)
  have h2 : Deep (δ * b * δ⁻¹)⁻¹ (j.n * j.m) := by
    have := deep_conj hM hδ (deep_full i hN (inv_mem hb))
    simpa [mul_assoc] using this
  refine ⟨fun y => ⟨fun h => ?_, deep_stab h1⟩, fun s => ?_, fun s => ?_⟩
  · have := deep_stab h2 h
    rwa [inv_smul_smul] at this
  · exact deep_tors h1 hn (Dvd.intro _ rfl) (by rw [nsmul_inv hn]; exact D.e_mem s)
  · exact deep_tors h1 j.hm (Dvd.intro_left _ rfl) (j.hx s)

end HeckeMapPointExt
end MiddleDegreeVanishing.SG
end
end
