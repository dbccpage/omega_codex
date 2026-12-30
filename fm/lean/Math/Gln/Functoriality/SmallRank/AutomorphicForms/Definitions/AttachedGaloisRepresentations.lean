import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
structure FC (n : ℕ) where
  k : Fld
  fd : FiniteDimensional ℚ k
  π : @Cusp k _ { to_finiteDimensional := fd } (Fin n) _ _ _
instance {n : ℕ} (π : FC n) : NumberField π.k := { to_finiteDimensional := π.fd }
namespace FC
variable {n : ℕ} (π : FC n)
abbrev pt (P : Ideal Zb) (hP : P.IsMaximal) : Pt := ptP π.k π.fd P hP
def loc (P : Ideal Zb) (hP : P.IsMaximal) : Rp (GLv (Fin n) (π.pt P hP).v) := π.π.loc (π.pt P hP).v
def par (P : Ideal Zb) (hP : P.IsMaximal) : Par (π.pt P hP) := rec' (π.pt P hP) _ (π.loc P hP)
def normalizedTwistParameter (P : Ideal Zb) (hP : P.IsMaximal) : Par (π.pt P hP) :=
  rec' (π.pt P hP) _ ((π.loc P hP).tw ((1 - (n : ℂ)) / 2))
def IsRegularAlgebraicConjSelfDualCM : Prop := ∃ _ : IsCMField π.k, π.π.IsRegularAlgebraicConjSelfDual
def IsRegularAlgebraicSelfDual : Prop := IsTotallyReal π.k ∧ π.π.IsRegularAlgebraic ∧ π.π.dual = π.π
def Pol : Prop := π.IsRegularAlgebraicConjSelfDualCM ∨ π.IsRegularAlgebraicSelfDual
def RegularAlgebraicEssSelfDual (e : ℤ) : Prop := IsTotallyReal π.k ∧ π.π.IsRegularAlgebraic ∧ π.π.dual.twAbs e = π.π
end FC
variable {n l : ℕ} [Fact l.Prime]
def IsCx (c : G) : Prop := ∃ φ : Qb →+* ℂ, ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)
def PolOdd (k : Fld) (r : Rep n (Ql l)) : Prop := ∀ c, IsCx c → ∃ J : Matrix (Fin n) (Fin n) (Ql l),
  J.IsSymm ∧ J.det ≠ 0 ∧ ∀ g ∈ Gal k, eps l g ^ (n - 1) • ((r g).valᵀ * J * (r (c * g * c)).val) = J
def PolOddE (k : Fld) (e : ℤ) (r : Rep n (Ql l)) : Prop := ∀ c, IsCx c → ∃ J : Matrix (Fin n) (Fin n) (Ql l),
  J.IsSymm ∧ J.det ≠ 0 ∧
    ∀ g ∈ Gal k, eps l g ^ ((n : ℤ) - 1 - e) • ((r g).valᵀ * J * (r (c * g * c)).val) = J
def IsSemisimpleOn₂ (H : Subgroup G) (r : Rep n (Ql l)) : Prop := ∀ V : Submodule (Ql l) (Fin n → Ql l),
  (∀ g ∈ H, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) →
    ∃ V' : Submodule (Ql l) (Fin n → Ql l), (∀ g ∈ H, ∀ v ∈ V', (r g).val *ᵥ v ∈ V') ∧ IsCompl V V'
def htOf {k : Fld} (ι : Ql l ≃+* ℂ) (a : (k →+* ℂ) → Fin n → ℤ) (j : Qb →+* Ql l) : Multiset ℤ :=
  Finset.univ.val.map fun i : Fin n =>
    a (ι.toRingHom.comp (j.comp (algebraMap k Qb))) i + ((n : ℤ) - 1 - i)
def WDl (ι : Ql l ≃+* ℂ) (x : Pt) (r : Rep n (Ol l)) (φ : Par x) : Prop :=
  ∃ V, PadicHodge.wd l x.k x.P r V ∧ (V.map ι.toRingHom).par = φ
structure IsGal (π : FC n) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) : Prop where
  rep : IsRep (Gal π.k) r
  ss : IsSemisimpleOn₂ (Gal π.k) (gen r)
  pol : (π.Pol → PolOdd π.k (gen r)) ∧ ∀ e, π.RegularAlgebraicEssSelfDual e → PolOddE π.k e (gen r)
  ne : ∀ P hP, (l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP
  pure : ∃ w : ℤ, ∀ P hP, (l : Zb) ∉ P → ∀ a ∈ π.normalizedTwistParameter P hP, a.2 = -(w : ℝ) / 2
  dR : ∀ a, π.π.Wt a → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights n l π.k P r (htOf ι a)
  iw : ∀ P hP, (l : Zb) ∈ P → Fixes (π.loc P hP) (Iw _ n) → WDl ι (π.pt P hP) r (π.normalizedTwistParameter P hP) ∧
    PadicHodge.sst n l π.k P r ∧ ((π.loc P hP).Sph → PadicHodge.cris n l π.k P r)
def PolarizedGaloisRepExistence : Prop := ∀ (n : ℕ) (π : FC n) (l : ℕ) [Fact l.Prime] ι, 0 < n →
  (π.Pol ∨ ∃ e, π.RegularAlgebraicEssSelfDual e) → ∃ r, IsGal π l ι r
def FC.r (π : FC n) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) : Rep n (Ol l) :=
  Classical.epsilon (IsGal π l ι)
def Aut (k : Fld) (ι : Ql l ≃+* ℂ) (R : Rep n (Ql l)) : Prop :=
  ∃ π : FC n, π.k = k ∧ π.Pol ∧ Iso (Gal k) R (gen (π.r l ι))
def IsAutomorphicTotallyReal (k : Fld) (e : ℤ) (ι : Ql l ≃+* ℂ) (R : Rep n (Ql l)) : Prop :=
  ∃ π : FC n, π.k = k ∧ π.RegularAlgebraicEssSelfDual e ∧ Iso (Gal k) R (gen (π.r l ι))
def WBC (π π' : FC n) : Prop := π.k ≤ π'.k ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P →
  π'.par P hP = resP (π.pt P hP) (π'.pt P hP) 1 (π.par P hP)
def IsAutC {H : Type} [Group H] (σ : ℂ ≃+* ℂ) (ρ ρ' : Rp H) : Prop := ∃ e : ρ.Y ≃+ ρ'.Y,
  (∀ (c : ℂ) y, e (c • y) = σ c • e y) ∧ ∀ g y, e (ρ.π g y) = ρ'.π g (e y)
def IsAct {K : Type} [Field K] [NumberField K] (σ : ℂ ≃+* ℂ) (π π' : Cusp K (Fin n)) : Prop :=
  (∀ v, IsAutC σ (π.loc v) (π'.loc v)) ∧
  ∀ a, π.Wt a → π'.Wt fun τ => a (σ.symm.toRingHom.comp τ)
abbrev C9 (m : ℕ) : Type := {π : FC m // π.π.IsRegularAlgebraic}
def C9.or {m : ℕ} (d : C9 m) (π : Cusp d.1.k (Fin m)) : C9 m :=
  if h : π.IsRegularAlgebraic then ⟨⟨d.1.k, d.1.fd, π⟩, h⟩ else d
def IsEta (k : Fld) [NumberField k] (E₀ : Fld) (η : Hecke k) : Prop := ∃ χ : Gal k →* ℂˣ,
  (∀ g, χ g = if (g : G) ∈ Gal E₀ then 1 else -1) ∧ IsArt χ η
def Hecke.re {K : Type} [Field K] [NumberField K] (ω : Hecke K) (w : RP K) : ℝˣ →* ℂˣ :=
  ω.χ.comp ((MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => ℝˣ) w)))
def HasInertialTypeFrobeniusOrbit (x : Pt) (m : ℕ) (φ : Par x) (q : ℕ) (θ : G → ℂˣ) : Prop := ∃ V : WeilDeligneRep₂ x.k x.P ℂ m, V.par = φ ∧
  V.N = 0 ∧ ∀ g : x.W, (g : G) ∈ Ine x.P → V.ρ g = diagonal fun j : Fin m => ((θ g ^ q ^ j.val : ℂˣ) : ℂ)
def phD : LocalLiftingRing.PH := ⟨PadicHodge.cris, PadicHodge.deRhamWithHodgeTateWeights⟩
def automorphicGaloisModel (m : ℕ) : AutomorphyLiftingStatement.World m where
  Cusp := C9 m
  fld π := π.1.k
  dual π := π.or π.1.π.dual
  cj π := if h : IsCMField π.1.k then π.or (π.1.π.cj (IsCMField.complexConj π.1.k).toRingEquiv) else π
  tw E₀ π := if h : ∃ η, IsEta π.1.k E₀ η then π.or (π.1.π.tw h.choose) else π
  bc π π' := WBC π.1 π'.1
  ω π φ := if h : (InfinitePlace.mk (φ.comp (algebraMap π.1.k Qb))).IsReal ∧ ∃ ω, π.1.π.IsCC ω then
    h.2.choose.re ⟨_, h.1⟩ else 1
  act σ π := if h : ∃ π', IsAct σ π.1.π π' then π.or h.choose else π
  r π := π.1.r
  unr π P := ∃ hP, (π.1.loc P hP).Sph
  st π P := ∃ hP, IsSt (π.1.loc P hP)
  typ π P q θ := ∃ hP, HasInertialTypeFrobeniusOrbit (π.1.pt P hP) m (π.1.par P hP) q θ
  w0 π := π.1.π.Wt 0
  wt π := sSup {d : ℕ | ∃ a τ i j, π.1.π.Wt a ∧ (d : ℤ) = (a τ i - (i : ℕ)) - (a τ j - (j : ℕ))}
  sp := PadicHodge.sp m
  cris := PadicHodge.cris m
  eta := PadicHodge.eta m
  pd := LocalLiftingRing.pd phD m
  pct := PadicHodge.pct m
  simB := LocalLiftingRing.simB phD m
  sim := LocalLiftingRing.simB phD m
def twE (R : Rep n (Ql l)) (a : ℤ) : Rep n (Ql l) := fun g => toGL (eps l g ^ a • (R g).val)
def ext (m : ℕ) : TensorProductLifting.Ext (automorphicGaloisModel m) where
  V := automorphicGaloisModel (m * m)
  wl π lam := π.1.π.Wt fun _ => lam
  hw := PadicHodge.hw
  autE l _ ι F E₀ R := Aut (F ⊔ E₀) ι (twE (gen R) ((m * m - m) / 2 : ℕ))
open SymmetricPowerDeduction in
def toG {K : TotallyRealSubfield} (ι : PrimeWithPadicComplexIso) (R : Rep n (Ql ι.l)) : MatrixGaloisRep ι K :=
  if h : IsHom (Gal K.K) R then ⟨n,
    { toFun := fun g => (R g).val
      map_one' := by
        have := h 1 (one_mem _) 1 (one_mem _)
        rw [mul_one] at this
        exact congrArg Units.val (left_eq_mul.1 this)
      map_mul' := fun a b => congrArg Units.val (h a a.2 b b.2) }⟩ else ⟨n, 1⟩
open SymmetricPowerDeduction in
def ofG {K : TotallyRealSubfield} {ι : PrimeWithPadicComplexIso} (r : MatrixGaloisRep ι K) : Rep r.n (Ql ι.l) := fun g => toGL (subgroupExtendByZero₃ (fun h => r.ρ h) g)
open SymmetricPowerDeduction in
def galoisRepOfUnitaryCusp (ι : PrimeWithPadicComplexIso) {K : TotallyRealSubfield} (π : UC K.K) : MatrixGaloisRep ι K :=
  toG ι (gen (FC.r ⟨K.K, K.fd, π.1.2.twAbs (((π.1.1 : ℂ) - 1) / 2)⟩ ι.l ι.e))
end AutomorphicRepresentationsGL
