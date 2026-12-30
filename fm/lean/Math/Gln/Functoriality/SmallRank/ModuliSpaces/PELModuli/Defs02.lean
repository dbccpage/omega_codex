import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelStructure
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct MonoidalCategory
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
structure Dat (k : Type) [Field k] [NumberField k] : Type 1 where
  g : ℕ
  O : Type
  [ring : CommRing O]
  [str : StarRing O]
  [dom : IsDomain O]
  [free : Module.Free ℤ O]
  [fin : Module.Finite ℤ O]
  g_pos : 0 < g
  rk : 2 * Module.finrank ℤ O = g
  a : Subring.center O
  t₀ : ℤ
  m₀ : ℤ
  odd : Odd t₀
  a_tr : (a : O) + star (a : O) = t₀
  a_mul_star : (a : O) * star (a : O) = m₀
  I : Type
  [fI : Fintype I]
  [dI : DecidableEq I]
  τ : I → (O →+* 𝓞 k)
  cardI : Fintype.card I = Module.finrank ℤ O
  cI : I → I
  τ_c : ∀ j b, τ (cI j) b = τ j (star b)
  cI_ne : ∀ j, cI j ≠ j
  α : O
  sep : Function.Injective fun j => τ j α
  pol : ℤ[X]
  pol_α : aeval α pol = 0
  pol_map : pol.map (Int.castRingHom (𝓞 k)) = ∏ j, (X - C (τ j α))
  dZ : ℤ
  dZ_ne_zero : dZ ≠ 0
  gen : ∀ b : O, ∃ Q : ℤ[X], dZ • b = aeval α Q
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [modQ : Module ℚ V]
  [modO : Module O V]
  Λ : Submodule O V
  tors : ∀ y : V, ∃ n : ℕ, 0 < n ∧ n • y ∈ Λ
  e : Fin (2 * g) → V
  e_mem : ∀ j, e j ∈ Λ
  e_span : ∀ (n : ℕ) (y : V), 0 < n → y ∈ Λ → ∃ (c : Fin (2 * g) → ℤ) (z : V), z ∈ Λ ∧ y = ∑ j, c j • e j + n • z
  e_ind : ∀ (n : ℕ) (c : Fin (2 * g) → ℤ) (z : V), z ∈ Λ → ∑ j, c j • e j = n • z → ∀ j, (n : ℤ) ∣ c j
  ψ : V →+ V →+ RatModInt
  perf : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, ψ y y' = 0
  ψ_skew : ∀ y y', ψ y y' = -ψ y' y
  ψ_adj : ∀ (b : O) y y', ψ (b • y) y' = ψ y (star b • y')
  G : Type
  [grp : Group G]
  [act : DistribMulAction G V]
  G_lin : ∀ (δ : G) (b : O) (y : V), δ • b • y = b • δ • y
  G_commensurable : ∀ δ : G, ∃ n : ℕ, 0 < n ∧ ∀ y ∈ Λ, n • δ • y ∈ Λ
  G_sim : ∀ δ : G, ∃ (c : ℚ) (u : RatModInt ≃+ RatModInt), 0 < c ∧ ∀ y y', ψ (δ • y) (δ • y') = u (ψ (c • y) y')
  G_full : ∀ (α : (V ⧸ Λ) ≃ₗ[O] (V ⧸ Λ)) (u : RatModInt ≃+ RatModInt),
    (∀ (m : ℕ) (y y' z z' : V), 0 < m → m • y ∈ Λ → m • y' ∈ Λ → α (Λ.mkQ y) = Λ.mkQ z → α (Λ.mkQ y') = Λ.mkQ z' →
      ψ (m • z) z' = u (ψ (m • y) y')) →
    ∃ δ : G, (∀ y, δ • y ∈ Λ ↔ y ∈ Λ) ∧ ∀ y, Λ.mkQ (δ • y) = α (Λ.mkQ y)
  G_faith : ∀ δ : G, (∀ y, δ • y - y ∈ Λ) → δ = 1
attribute [instance] Dat.ring Dat.str Dat.dom Dat.free Dat.fin Dat.fI Dat.dI Dat.addCommGroup₂ Dat.modQ Dat.modO Dat.grp Dat.act
variable {k : Type} [Field k] [NumberField k]
namespace Dat
variable (D : Dat k)
abbrev Z : Type := Subring.center D.O
def a' : D.Z := D.t₀ - D.a
def dis : 𝓞 k := (D.dZ : 𝓞 k) * ∏ j, ∏ j' ∈ Finset.univ.erase j, (D.τ j D.α - D.τ j' D.α)
def Sim (δ : D.G) (c : ℚ) : Prop := ∃ u : RatModInt ≃+ RatModInt, ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (c • y) y')
end Dat
variable {D : Dat k}
variable (D) in
def KottwitzCondition₃ {T : Type} [CommRing T] (s : 𝓞 k →+* T) (X : AbS T D.g) (i : D.O →+* End X) : Prop :=
  ∃ (d : X.Lie) (Dv : D.O →+* Module.End T d.V), (∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b)) ∧
    ∀ (j : D.I) (𝔭 : PrimeSpectrum T), Module.rankAtStalk
      (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T d.V))) 𝔭 = 2
variable (D) in
structure PObj (t : ℕ) (T : Type) [CommRing T] : Type 1 where
  X : AbS T D.g
  i : D.O →+* End X
  L : X.A.Modules
  inv : Inv L
  ker : KEq X L t
  nrm : Nrm X i (D.a : D.O) L
  ros : Ros X i L
def PObj.IsIsoBy {t : ℕ} {T : Type} [CommRing T] (u u' : PObj D t T) (θ : Hom u.X u'.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom u.i u'.i θ ∧ LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.L) u.L
def PObj.IsPolarisedBaseChange₂ {t : ℕ} {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') (u : PObj D t T) (u' : PObj D t T')
    (gA : u'.X.A ⟶ u.X.A) : Prop :=
  IsBC φ u.X u'.X gA ∧ (∀ b, Hom.m (End.h (u'.i b)) ≫ gA = gA ≫ Hom.m (End.h (u.i b))) ∧
    LocallyIsomorphicOnBase u'.X (pb gA u.L) u'.L
variable (D) in
structure Mark {Ω : Type} [Field Ω] (X : AbS Ω D.g) (i : D.O →+* End X) (L : X.A.Modules) (t : ℕ) where
  η : D.V →+ X.P Ω
  lin : ∀ (b : D.O) y, η (b • y) = orderActionOnPoints i b (η y)
  ker : ∀ y, η y = 0 ↔ y ∈ D.Λ
  surj : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → ∃ y, η y = x
  weil : ∃ ζ : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ ∧ ∀ (m : ℕ) (y y' : D.V), 0 < m →
    m • y ∈ D.Λ → m • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X.f X.L L m (η y) (η y')
      (ζ (Multiplicative.ofAdd (D.ψ ((t * m) • y) y')) : Ωˣ)
variable (D) in
structure InfiniteLevelPoint₃ {Ω : Type} [Field Ω] (s : 𝓞 k →+* Ω) : Type 1 extends PObj D 1 Ω where
  pos : Pos X L
  kott : KottwitzCondition₃ D s X i
  μ : Mark D X i L 1
def Rel {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (δ : D.G) (p p' : InfiniteLevelPoint₃ D s) : Prop :=
  ∃ (m c c' : ℕ) (φ : Hom p.X p'.X), 0 < m ∧ 0 < c ∧ 0 < c' ∧ IsOrderLinearHom p.i p'.i φ ∧
    SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c) ∧ ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)
variable (D) in
structure Lev where
  n : ℕ
  t : ℕ
  r : ℕ
  m : ℕ
  x : Fin r → D.V
  hn : 3 ≤ n
  ht : 4 ≤ t
  hm : 0 < m
  hx : ∀ s, m • x s ∈ D.Λ
namespace Lev
variable (i : Lev D)
instance : NeZero i.t := ⟨by have := i.ht; omega⟩
def K : Subgroup D.G where
  carrier := {δ | (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ (∀ j, δ • ((i.n : ℚ)⁻¹ • D.e j) - (i.n : ℚ)⁻¹ • D.e j ∈ D.Λ) ∧
    ∀ s, δ • i.x s - i.x s ∈ D.Λ}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have h : ∀ y : D.V, a • y - y ∈ D.Λ → b • y - y ∈ D.Λ → (a * b) • y - y ∈ D.Λ := fun y h1 h2 => by
      have := D.Λ.add_mem ((ha.1 _).2 h2) h1
      rwa [smul_sub, sub_add_sub_cancel, ← mul_smul] at this
    exact ⟨fun y => by rw [mul_smul, ha.1, hb.1], fun j => h _ (ha.2.1 j) (hb.2.1 j),
      fun s => h _ (ha.2.2 s) (hb.2.2 s)⟩
  inv_mem' := fun {a} ha => by
    have h : ∀ y : D.V, a • y - y ∈ D.Λ → a⁻¹ • y - y ∈ D.Λ := fun y h1 => by
      rw [← ha.1, smul_sub, smul_inv_smul, ← neg_sub]; exact D.Λ.neg_mem h1
    exact ⟨fun y => by rw [← ha.1, smul_inv_smul], fun j => h _ (ha.2.1 j), fun s => h _ (ha.2.2 s)⟩
def Ok {R : Type} [CommRing R] (s : 𝓞 k →+* R) : Prop :=
  IsUnit (i.n : R) ∧ IsUnit (i.t : R) ∧ IsUnit (s D.dis)
end Lev
structure NaiveModuliObject₃ (i : Lev D) (T : Type) [CommRing T] : Type 1 where
  u : PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n T
  theta : PolarisedAbelianScheme.ThetaTypeLocally (fun _ : Fin D.g => i.t) T u
  ι : D.O →+* End (ofPolarisedAbelianScheme u)
  nrm : Nrm (ofPolarisedAbelianScheme u) ι (D.a : D.O) u.pol
  ros : Ros (ofPolarisedAbelianScheme u) ι u.pol
  Q : Fin i.r → (ofPolarisedAbelianScheme u).Pt (𝟙 _)
  Q_tors : ∀ s, i.m • Q s = 0
namespace NaiveModuliObject₃
variable {i : Lev D} {T T' : Type} [CommRing T] [CommRing T']
abbrev X (u : NaiveModuliObject₃ i T) : AbS T D.g := ofPolarisedAbelianScheme u.u
def Iso (u u' : NaiveModuliObject₃ i T) : Prop := ∃ θ : Hom u.X u'.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom u.ι u'.ι θ ∧
  LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.u.pol) u.u.pol ∧ (∀ j, (u.u.P j).1 ≫ Hom.m θ = (u'.u.P j).1) ∧
  ∀ s, (u.Q s).1 ≫ Hom.m θ = (u'.Q s).1
def IsNaiveObjectBaseChange₃ (φ : T →+* T') (u : NaiveModuliObject₃ i T) (u' : NaiveModuliObject₃ i T') (gA : u'.X.A ⟶ u.X.A) : Prop :=
  IsBC φ u.X u'.X gA ∧ (∀ b, Hom.m (End.h (u'.ι b)) ≫ gA = gA ≫ Hom.m (End.h (u.ι b))) ∧
    Nonempty (pb gA u.u.pol ≅ u'.u.pol) ∧ (∀ j, (u'.u.P j).1 ≫ gA = spm φ ≫ (u.u.P j).1) ∧
    ∀ s, (u'.Q s).1 ≫ gA = spm φ ≫ (u.Q s).1
def toP (u : NaiveModuliObject₃ i T) (h : KEq u.X u.u.pol i.t) : PObj D i.t T :=
  ⟨u.X, u.ι, u.u.pol, u.u.pol_isInvertible, h, u.nrm, u.ros⟩
def Adm {Ω : Type} [Field Ω] (s : 𝓞 k →+* Ω) (u : NaiveModuliObject₃ i Ω) : Prop :=
  KottwitzCondition₃ D s u.X u.ι ∧ ∃ μ : Mark D u.X u.ι u.u.pol i.t,
    (∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1
end NaiveModuliObject₃
def IsImageAtLevel₃ {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (i : Lev D) (p : InfiniteLevelPoint₃ D s) (u : NaiveModuliObject₃ i Ω) : Prop :=
  ∃ θ : Hom p.X u.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom p.i u.ι θ ∧ LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t) ∧
    (∀ j, (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (p.μ.η (i.x r)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.Q r).1
structure Mod (i : Lev D) (R : Type) [CommRing R] : Type 1 where
  M : SmallScheme₄
  π : M ⟶ Sp R
  qp : IsFiniteOverQuasiProjective π
  pt : ∀ {T : Type} [CommRing T], (R →+* T) → NaiveModuliObject₃ i T → (Sp T ⟶ M)
  pt_over : ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₃ i T), pt s u ≫ π = spm s
  pt_surj : ∀ {T : Type} [CommRing T] (s : R →+* T) (x : Sp T ⟶ M), x ≫ π = spm s → ∃ u, pt s u = x
  pt_iff : ∀ {T : Type} [CommRing T] (s : R →+* T) (u u' : NaiveModuliObject₃ i T), pt s u = pt s u' ↔ u.Iso u'
  pt_bc : ∀ {T T' : Type} [CommRing T] [CommRing T'] (s : R →+* T) (φ : T →+* T') (u : NaiveModuliObject₃ i T)
    (u' : NaiveModuliObject₃ i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₃ φ u' gA → pt (φ.comp s) u' = spm φ ≫ pt s u
structure Sh (i : Lev D) {R : Type} [CommRing R] (s₀ : 𝓞 k →+* R) : Type 1 extends Mod i R where
  X : SmallScheme₄
  c : X ⟶ M
  cl : IsClosedImmersion c
  flat : Flat (c ≫ π)
  red : IsReduced X
  adm : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (u : NaiveModuliObject₃ i Ω), Function.Injective s →
    ((∃ x : Sp Ω ⟶ X, x ≫ c = pt s u) ↔ u.Adm (s.comp s₀))
  opn : ∃ U : M.Opens, ∀ x : M, (π.base x).asIdeal = ⊥ → (x ∈ U ↔ x ∈ Set.range c.base)
abbrev Sh.f {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : S.X ⟶ Sp R := S.c ≫ S.π
end MiddleDegreeVanishing.SG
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
open AlgebraicGeometry.Polarisation
noncomputable section
namespace SG.TorsionPointEntries
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.LevelStructurePoints
export _root_.UnitaryShimuraModels.LevelStructurePoints (toId toId_inj)
open AbS UnitaryShimuraModels.Cl
variable {Ω : Type} [Field Ω] {g : ℕ}





theorem indep {k : Type} [Field k] [NumberField k] {D : Dat k} {X : AbS Ω D.g} (η : D.V →+ X.P Ω)
    (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ) (n : ℕ) (hn : 0 < n) (c c' : Fin (2 * D.g) → Fin n)
    (h : ∑ i, (c i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i)) = ∑ i, (c' i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i))) :
    c = c' := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy : ∀ i, n • (n : ℚ)⁻¹ • D.e i = D.e i := fun i => by
    rw [← Nat.cast_smul_eq_nsmul ℚ n, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have e : ∀ c : Fin (2 * D.g) → Fin n, ∑ i, (c i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i)) =
      toId X (η (∑ i, (c i : ℕ) • (n : ℚ)⁻¹ • D.e i)) := fun c => by
    simp only [map_sum, map_nsmul]
  rw [e, e] at h
  have h2 := toId_inj X h
  set z : D.V := ∑ i, (c i : ℕ) • (n : ℚ)⁻¹ • D.e i - ∑ i, (c' i : ℕ) • (n : ℚ)⁻¹ • D.e i with hz
  have hzΛ : z ∈ D.Λ := (hker z).1 (by rw [hz, map_sub, h2, sub_self])
  have hsum : ∑ j, ((c j : ℤ) - (c' j : ℤ)) • D.e j = n • z := by
    rw [hz, smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ∀ a : ℕ, n • a • (n : ℚ)⁻¹ • D.e j = a • D.e j := fun a => by rw [smul_comm n a, hy]
    rw [hj, hj, sub_smul, natCast_zsmul, natCast_zsmul]
  funext j
  have hd := D.e_ind n _ z hzΛ hsum j
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by
    have h1 := (c j).2
    have h2 := (c' j).2
    rw [abs_lt]; omega)
  exact Fin.ext (by omega)




end SG.TorsionPointEntries

end
end
end MiddleDegreeVanishing
end
end
