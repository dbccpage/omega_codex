import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.WeilGroupTrace
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
section
open scoped NumberField Classical Matrix
open NumberField IsDedekindDomain Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (Const Pair FactorsThroughDet IsJacquetLanglandsTransfer IsSplitPlaceComponent InSph Res)
open AutomorphicRepresentationsGL (Cusp Hecke)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open UnitarySimilitudeShimura.FromSplitPrimes (Small completionNorm)
open WeilDeligneTheory (chQ weilReciprocityMap restrictConjCharacter)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace HilbertGaloisRepresentation.A
namespace CMQuaternionData
variable (d : CMQuaternionData)
abbrev x (P : Ideal Zb) (hP : P.IsMaximal) : WeilDeligneTheory.Pt := PolarisedDeformation.pt d.K P hP
def TwistedLanglandsCharacter (π : Cusp d.F (Fin 2)) (χ : Hecke d.K) (P : Ideal Zb) (hP : P.IsMaximal) : G → ℂ :=
  restrictConjCharacter (d.x P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt d.F P hP) {AutomorphicTensorProduct.cf π two_pos}) * chQ (d.x P hP) (χ.loc (d.placeUnder₈ P hP))
structure Tr (σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ)) (χ : Hecke d.K) (π : Cusp d.F (Fin 2)) : Prop where
  cst : Const d.Q.Γ σ
  pair : Pair σ χ
  nd : ¬ FactorsThroughDet σ
  jl : IsJacquetLanglandsTransfer σ π
def SplitsInQuadraticField (l : ℕ) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal d.E₀
def hs {P : Ideal Zb} {hP : P.IsMaximal} (τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP))) : ℂ[X] :=
  ((AutomorphicTensorProduct.sat τ).map fun z : ℂ => X - Polynomial.C (((√(GaloisComparison.qq d.K P) : ℝ) : ℂ) * z)).prod
def IsAttachedAtSphericalPlaces {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ)) (χ : Hecke d.K) (r : Rep 2 (Ol l)) :
    Prop := IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ ∀ P hP, (l : Zb) ∉ P → Dec P ≤ Gal d.E₀ →
  ∀ τ, IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ → τ.Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι d.K P r (d.hs τ)
end CMQuaternionData
def EigSat : Prop := ∀ (K : Fld) [NumberField K] (w : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : UnitarySimilitudeShimura.GLw w 2 →* Module.End ℂ V) (τ : Rp (GLv (Fin 2) w)) (f : V) (α : Fin 2 → ℂ), τ.Good → f ≠ 0 →
  f ∈ Submodule.span ℂ {y | ∃ j : τ.Y →ₗ[ℂ] V, (∀ g z, j (τ.π g z) = ρ g (j z)) ∧ ∃ z, y = j z} →
  UnitarySimilitudeShimura.EigV w 2 ρ f α → τ.Sph ∧ Finset.univ.val.map α = (AutomorphicTensorProduct.sat τ).map fun z : ℂ => ((√(UnitarySimilitudeShimura.qw w) : ℝ) : ℂ) * z
def G0 : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) σ χ, Const d.Q.Γ σ → Pair σ χ → ¬ FactorsThroughDet σ → d.SplitsInQuadraticField l →
  ∃ r, d.IsAttachedAtSphericalPlaces ι σ χ r ∧ PolarisedDeformation.Pol d.F d.K (eps l) (gen r)
def SplitPlaceLocalDictionary : Prop := ∀ (d : CMQuaternionData) σ χ π P hP τ, d.Tr σ χ π → conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP →
  IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ → d.TwistedLanglandsCharacter π χ P hP = ((supp (cl (x := d.x P hP) τ)).map (LocalLanglandsCorrespondence.wc (d.x P hP))).sum ∧
  (∀ ξ : Fin 2 → BaseChangeAndInduction.Chr (d.x P hP), (∀ a, Continuous (ξ a)) →
    (supp (cl (x := d.x P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (ξ a)) ↔ d.TwistedLanglandsCharacter π χ P hP = ∑ a, chQ _ (ξ a)) ∧
    (supp (cl (x := d.x P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (ξ a)) → (∀ a b, ξ a ≠ ξ b * BaseChangeAndInduction.nu _ 1) →
      ∀ a, Small _ (ξ a))) ∧
  (∀ z : Fin 2 → ℂ, supp (cl (x := d.x P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ (z a))) →
    (∀ a, |(z a).re| < 1 / 2) → τ.Sph) ∧
  (τ.Sph → ∃ z : Fin 2 → ℂ, supp (cl (x := d.x P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ (z a))) ∧
    (∀ a, |(z a).re| < 1 / 2)) ∧
  ∀ z : Fin 2 → ℂ, τ.Sph → supp (cl (x := d.x P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ (z a))) →
    AutomorphicTensorProduct.sat τ = Finset.univ.val.map fun a => ((GaloisComparison.qq d.K P : ℕ) : ℂ) ^ (-z a)
def AeS : Prop := ∀ (d : CMQuaternionData) σ (χ : Hecke d.K), Const d.Q.Γ σ → Pair σ χ → ∀ᶠ w : Pl d.K in cofinite, ∀ τ, IsSplitPlaceComponent d.F σ χ w τ → τ.Sph
def InT : Prop := ∀ (d : CMQuaternionData) σ χ π P hP, d.Tr σ χ π → conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP → InSph d.C σ χ (d.placeUnder₈ P hP) →
  ∃ z : Fin 2 → ℂ, (∀ a, |(z a).re| < 1 / 2) ∧ d.TwistedLanglandsCharacter π χ P hP = ∑ a, chQ (d.x P hP) (BaseChangeAndInduction.nu _ (z a))
def ClassFieldCompletionExtension : Prop := ∀ (d : CMQuaternionData) (l : ℕ) (P : Ideal Zb) (hP : P.IsMaximal) (H : Subgroup (d.x P hP).Kˣ), l.Prime → d.SplitsInQuadraticField l →
  IsOpen (H : Set (d.x P hP).Kˣ) → H.index ≠ 0 → ∃ (d' : CMQuaternionData) (h : d.K ≤ d'.K), d.F ≤ d'.F ∧ d'.SplitsInQuadraticField l ∧
    Dec P ≤ Gal d'.E₀ ∧ (∀ g : (d.x P hP).W, weilReciprocityMap (d.x P hP) g ∈ H → (g : G) ∈ Gal d'.K) ∧ ∀ u, completionNorm h hP u ∈ H
def UpT : Prop := ∀ (d d' : CMQuaternionData) (h : d.K ≤ d'.K) σ χ π, d.F ≤ d'.F → d.Tr σ χ π → ∃ σ' χ' π', d'.Tr σ' χ' π' ∧
  ∀ P hP, d'.TwistedLanglandsCharacter π' χ' P hP = restrictConjCharacter (d'.x P hP).W 1 (d.TwistedLanglandsCharacter π χ P hP)
def Key : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) σ χ π (r : Rep 2 (Ol l)) P hP
  (ξ : Fin 2 → BaseChangeAndInduction.Chr (d.x P hP)), d.Tr σ χ π → d.SplitsInQuadraticField l → d.IsAttachedAtSphericalPlaces ι σ χ r → (l : Zb) ∉ P → (∀ a, Continuous (ξ a)) →
  (∀ a, Small _ (ξ a)) → d.TwistedLanglandsCharacter π χ P hP = ∑ a, chQ _ (ξ a) → (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal d.K, r g ^ e = 1) ∧
    ∀ g : (d.x P hP).W, ι (gen r g).val.trace = ∑ a, chQ _ (ξ a * BaseChangeAndInduction.nu _ (-1 / 2)) g
end HilbertGaloisRepresentation.A
end
end
section
open scoped Classical NumberField
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.SplitPlaceHeckeParameters

variable {K : Fld} [NumberField K] {w : Pl K} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : UnitarySimilitudeShimura.GLw w 2 →* Module.End ℂ V} {τ : Rp (GLv (Fin 2) w)}

def vectorStabiliser (τ : Rp (GLv (Fin 2) w)) (z : τ.Y) : Subgroup (GLv (Fin 2) w) where
  carrier := {g | τ.π g z = z}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *; rw [hb, ha]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

variable (ρ τ) in
def Im (H : Subgroup (GLv (Fin 2) w)) : Set V :=
  {y | ∃ j : τ.Y →ₗ[ℂ] V, (∀ g z, j (τ.π g z) = ρ g (j z)) ∧ ∃ z, (∀ h ∈ H, τ.π h z = z) ∧ y = j z}

theorem Im_mono {H H' : Subgroup (GLv (Fin 2) w)} (h : H' ≤ H) : Im ρ τ H ⊆ Im ρ τ H' :=
  fun _ ⟨j, hj, z, hz, e⟩ => ⟨j, hj, z, fun x hx => hz x (h hx), e⟩

theorem open_ex (hs : SymplecticTransfer.Smooth τ.π) {y : V}
    (hy : y ∈ Submodule.span ℂ {y | ∃ j : τ.Y →ₗ[ℂ] V, (∀ g z, j (τ.π g z) = ρ g (j z)) ∧ ∃ z, y = j z}) :
    ∃ H : Subgroup (GLv (Fin 2) w), IsOpen (H : Set (GLv (Fin 2) w)) ∧ y ∈ Submodule.span ℂ (Im ρ τ H) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, z, rfl⟩ := hx
    exact ⟨vectorStabiliser τ z, hs z, Submodule.subset_span ⟨j, hj, z, fun h hh => hh, rfl⟩⟩
  | zero => exact ⟨⊤, isOpen_univ, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨H, hH, hx⟩ := hx
    obtain ⟨H', hH', hy⟩ := hy
    exact ⟨H ⊓ H', hH.inter hH', add_mem (Submodule.span_mono (Im_mono inf_le_left) hx)
      (Submodule.span_mono (Im_mono inf_le_right) hy)⟩
  | smul a x _ hx =>
    obtain ⟨H, hH, hx⟩ := hx
    exact ⟨H, hH, Submodule.smul_mem _ a hx⟩

theorem avg {H : Subgroup (GLv (Fin 2) w)} (hH : IsOpen (H : Set (GLv (Fin 2) w))) {f : V}
    (hf : f ∈ Submodule.span ℂ (Im ρ τ H)) (hK : f ∈ UnitarySimilitudeShimura.subgroupFixedVectors (UnitarySimilitudeShimura.KOs w 2) ρ) :
    f ∈ Submodule.span ℂ (Im ρ τ (SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) := by
  set KK := SymplecticTransfer.IntegralGLSubgroup w (Fin 2)
  set H' := H.subgroupOf KK
  have : CompactSpace KK := isCompact_iff_compactSpace.mp SymplecticTransfer.integralGLSubgroup_compact
  have : Finite (KK ⧸ H') := Subgroup.quotient_finite_of_isOpen H' (hH.preimage continuous_subtype_val)
  let _ := Fintype.ofFinite (KK ⧸ H')
  let e : V →ₗ[ℂ] V := ∑ c : KK ⧸ H', ρ ((c.out : KK) : GLv (Fin 2) w)
  have fix : ∀ k ∈ KK, ρ k f = f := fun k hk => by
    have hk' : k ∈ UnitarySimilitudeShimura.KOs w 2 := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact hk
    exact (Representation.mem_invariants _ f).1 hK ⟨k, hk'⟩
  have h1 : e f = (Fintype.card (KK ⧸ H') : ℂ) • f := by
    simp only [e, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl fun c _ => fix _ (c.out).2]
    simp [← Nat.cast_smul_eq_nsmul ℂ]
  have h2 : ∀ y ∈ Submodule.span ℂ (Im ρ τ H), e y ∈ Submodule.span ℂ (Im ρ τ KK) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, z, hz, rfl⟩ := hx
      refine Submodule.subset_span ⟨j, hj, ∑ c : KK ⧸ H', τ.π ((c.out : KK) : GLv (Fin 2) w) z, fun k hk => ?_, ?_⟩
      · rw [map_sum]
        refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : KK)) _ _ fun c => ?_
        set a : KK := ⟨k, hk⟩
        have hc : a • c = ((a * c.out : KK) : KK ⧸ H') := by
          conv_lhs => rw [← QuotientGroup.out_eq' c]
          rfl
        obtain ⟨h, e1⟩ : ∃ h : H', (a • c).out = a * c.out * h :=
          ⟨⟨_, QuotientGroup.eq.1 (show ((a * c.out : KK) : KK ⧸ H') = ((a • c).out : KK ⧸ H') by
            rw [QuotientGroup.out_eq', hc])⟩, by simp only; group⟩
        simp only [MulAction.toPerm_apply, e1, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
        rw [hz _ (Subgroup.mem_subgroupOf.1 h.2)]
      · simp only [e, LinearMap.sum_apply, map_sum, hj]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  have c0 : (Fintype.card (KK ⧸ H') : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := Submodule.smul_mem _ (Fintype.card (KK ⧸ H') : ℂ)⁻¹ (h2 f hf)
  rwa [h1, smul_smul, inv_mul_cancel₀ c0, one_smul] at this

variable (w) in
def cc (a : Fin 2 → ℂ) (j : ℕ) : ℂ :=
  (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 j)) : ℂ) * ∑ S ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ S, a i

theorem hecke_Tj_eq_sum_coset_reps {j : ℕ} (hj : j ≤ 2) {J : Finset (GLv (Fin 2) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (SymplecticTransfer.tμ 2 w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 j))) J) {y : V}
    (hy : y ∈ UnitarySimilitudeShimura.subgroupFixedVectors (UnitarySimilitudeShimura.KOs w 2) ρ) : UnitarySimilitudeShimura.hk (UnitarySimilitudeShimura.KOs w 2) ρ (UnitarySimilitudeShimura.HeckeIndicator₂ w 2 j) y = ∑ x ∈ J, ρ x y := by
  have kk : ∀ g, g ∈ UnitarySimilitudeShimura.KOs w 2 ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun g => by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]
  have fy : ∀ k ∈ UnitarySimilitudeShimura.KOs w 2, ρ k y = y := fun k hk => (Representation.mem_invariants _ y).1 hy ⟨k, hk⟩
  have memT : ∀ x ∈ J, x ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 2 j := fun x hx => by
    obtain ⟨u, hu, v, hv, e⟩ := hJ.1 x hx
    exact (UnitarySimilitudeShimura.HeckePolynomialTransfer.mem_Tset_iff_doubleCoset_Lj hj x).2 ⟨u, hu, v, hv, e⟩
  rw [UnitarySimilitudeShimura.LocalHeckeLift.heckeOperator_eq_finsum (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j)]
  set F : UnitarySimilitudeShimura.GLw w 2 ⧸ UnitarySimilitudeShimura.KOs w 2 → V := fun δ => UnitarySimilitudeShimura.HeckeIndicator₂ w 2 j δ.out • ρ δ.out y
  have hF : ∀ x ∈ J, F (x : UnitarySimilitudeShimura.GLw w 2 ⧸ UnitarySimilitudeShimura.KOs w 2) = ρ x y := fun x hx => by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (UnitarySimilitudeShimura.KOs w 2) x
    simp only [F, e, UnitarySimilitudeShimura.HeckeIndicator₂, Set.indicator_of_mem (UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right k.2 (memT x hx)), Pi.one_apply, one_smul,
      map_mul, Module.End.mul_apply, fy _ k.2]
  have inj : Set.InjOn (QuotientGroup.mk : UnitarySimilitudeShimura.GLw w 2 → UnitarySimilitudeShimura.GLw w 2 ⧸ UnitarySimilitudeShimura.KOs w 2) J := fun x hx x' hx' e => by
    have e' := QuotientGroup.eq.1 e
    obtain ⟨u, hu, v, hv, ex⟩ := hJ.1 x hx
    have := (hJ.2 u hu v hv).unique ⟨hx, by rw [← ex, inv_mul_cancel]; exact one_mem _⟩
      ⟨hx', by rw [← ex, ← kk]; simpa using inv_mem e'⟩
    exact this
  rw [finsum_eq_sum_of_support_subset F (s := J.image (QuotientGroup.mk : UnitarySimilitudeShimura.GLw w 2 → UnitarySimilitudeShimura.GLw w 2 ⧸ UnitarySimilitudeShimura.KOs w 2)) ?_,
    Finset.sum_image inj]
  · exact Finset.sum_congr rfl hF
  intro δ hδ
  have hT : δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 2 j := by
    by_contra c
    exact hδ (by simp [F, UnitarySimilitudeShimura.HeckeIndicator₂, Set.indicator_of_notMem c])
  obtain ⟨u, hu, v, hv, e⟩ := (UnitarySimilitudeShimura.HeckePolynomialTransfer.mem_Tset_iff_doubleCoset_Lj hj _).1 hT
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hJ.2 u hu v hv
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, ?_⟩)
  rw [← QuotientGroup.out_eq' δ]
  exact QuotientGroup.eq.2 (by rw [kk, e]; exact hx')

theorem onB {α' : Fin 2 → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM τ α') {j : ℕ} (hj : j ≤ 2) {J : Finset (GLv (Fin 2) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (SymplecticTransfer.tμ 2 w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 j))) J) {y : V}
    (hy : y ∈ Submodule.span ℂ (Im ρ τ (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)))) :
    ∑ x ∈ J, ρ x y = cc w α' j • y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, z, hz, rfl⟩ := hx
    simp only [← hi, ← map_sum]
    rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.sat_rep hα hj hJ z hz, map_smul]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, smul_add]
  | smul a x _ hx => simp only [map_smul, ← Finset.smul_sum, hx, smul_comm a]

theorem cast_qw_eq_qv : (UnitarySimilitudeShimura.qw w : ℝ) = SymplecticTransfer.qv w := by
  simp [UnitarySimilitudeShimura.qw, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem cT1 (a : Fin 2 → ℂ) : cc w a 1 = ((√(UnitarySimilitudeShimura.qw w : ℝ) : ℝ) : ℂ) * (a 0 + a 1) := by
  rw [cc, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Fin.sum_univ_two]
  congr 1
  rw [cast_qw_eq_qv, Real.sqrt_eq_rpow]
  simp [SymplecticTransfer.δnh, Fin.prod_univ_two, LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]
  norm_num

theorem cT2 (a : Fin 2 → ℂ) : cc w a 2 = a 0 * a 1 := by
  have e : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
  rw [cc, e]
  simp [SymplecticTransfer.δnh, Fin.prod_univ_two, LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]
  norm_num
  rw [← Complex.ofReal_mul, ← Real.rpow_add (SymplecticTransfer.residueCard_pos₃ w)]
  norm_num

theorem ms2 {a b : Fin 2 → ℂ} (h1 : a 0 + a 1 = b 0 + b 1) (h2 : a 0 * a 1 = b 0 * b 1) :
    Finset.univ.val.map a = Finset.univ.val.map b := by
  have h1' : C (a 0) + C (a 1) = C (b 0) + C (b 1) := by rw [← map_add, ← map_add, h1]
  have h2' : C (a 0) * C (a 1) = C (b 0) * C (b 1) := by rw [← map_mul, ← map_mul, h2]
  have e : ∏ i, (X - C (a i)) = ∏ i, (X - C (b i)) := by
    simp only [Fin.prod_univ_two]; linear_combination (-X) * h1' + h2'
  have := congrArg Polynomial.roots e
  have p : ∀ c : Fin 2 → ℂ, ∏ i, (X - C (c i)) = ((Finset.univ.val.map c).map fun t => X - C t).prod :=
    fun c => by rw [Multiset.map_map]; rfl
  rwa [p, p, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

theorem eigSat : HilbertGaloisRepresentation.A.EigSat := by
  intro K _ w V _ _ ρ τ f α hg hf hspan hE
  obtain ⟨H, hH, hfH⟩ := open_ex hg.1 hspan
  have hB := avg hH hfH hE.1
  have sph : τ.Sph := by
    by_contra hn
    have z0 : ∀ y ∈ Im ρ τ (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)), y = 0 := fun y ⟨j, _, z, hz, e⟩ => by
      by_cases h0 : z = 0
      · simp [e, h0]
      · exact absurd ⟨z, h0, hz⟩ hn
    rw [Submodule.span_eq_bot.2 z0] at hB
    exact hf ((Submodule.mem_bot ℂ).1 hB)
  obtain ⟨a, ha, hsat⟩ := TameTaylorWilesSystems.sat_spec hg sph
  obtain ⟨t, ht, hp⟩ := hE.2
  have ev : ∀ j ≤ 2, t j = cc w a j := fun j hj => by
    obtain ⟨J, hJ⟩ := DefiniteUnitaryGroup.exists_isReps (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact
      (SymplecticTransfer.tμ 2 w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 j)))
    exact smul_left_injective ℂ hf ((ht j hj).symm.trans ((hecke_Tj_eq_sum_coset_reps hj hJ hE.1).trans (onB ha hj hJ hB)))
  obtain ⟨-, h1, h2⟩ := HilbertGaloisRepresentation.HeckeMaximumPrinciple.hp_coeff hp
  rw [ev 1 (by norm_num), cT1] at h1
  rw [ev 2 (by norm_num), cT2] at h2
  refine ⟨sph, ?_⟩
  rw [hsat, AutomorphicRepresentationsGL.ms, Multiset.map_map]
  have sq : ((√(UnitarySimilitudeShimura.qw w : ℝ) : ℝ) : ℂ) * ((√(UnitarySimilitudeShimura.qw w : ℝ) : ℝ) : ℂ) = UnitarySimilitudeShimura.qw w := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  exact ms2 (by simp only [Function.comp_apply]; rw [← h1]; ring)
    (by simp only [Function.comp_apply]; rw [← h2]; linear_combination (-(a 0 * a 1)) * sq)

end HilbertGaloisRepresentation.SplitPlaceHeckeParameters
end
end
section
open scoped Classical NumberField
open IsDedekindDomain NumberField Polynomial AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura (GLw KOs IntegralGLSet HeckeIndicator₂ HeckeDoubleCoset₂ EigV hk qw hpoly)
open UnitarySimilitudeShimura.CC (zs scalarUniformizer_val₂ zs_mul_comm out_mk mk_eq_iff)
open HilbertGaloisRepresentation.HeckeMaximumPrinciple (TT mem_TT sum_translate_eq_of_hecke_T_one_eigen apply_mul_zs_eq_of_hecke_T_two_eigen hp_coeff)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.SplitPlaceHeckeParameters
variable {E : Type} [Field E] [NumberField E] {w w' : Pl E} {Γ : Type} [Group Γ]

theorem n1 (x : Ew E w) : ‖x‖ = 1 ↔ Valued.v x = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, Valued.toNormedField.norm_le_one_iff, Valued.toNormedField.one_le_norm_iff]

theorem mem_maximalCompact_of_integral_det_unit {g : GLw w 2} (hi : ∀ a b, Valued.v (g.val a b) ≤ 1) (hd : Valued.v g.val.det = 1) : g ∈ KOs w 2 := by
  rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq, SymplecticTransfer.mem_integralGL_iff_norm_det]
  refine ⟨fun a b => (UnitarySimilitudeShimura.LocalHeckeLift.nv' _).2 (hi a b), ?_⟩
  exact (n1 _).2 hd

theorem kchar' {g : GLw w 2} (hg : g ∈ KOs w 2) : (∀ a b, Valued.v (g.val a b) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq, SymplecticTransfer.mem_integralGL_iff_norm_det] at hg
  exact ⟨fun a b => (UnitarySimilitudeShimura.LocalHeckeLift.nv' _).1 (hg.1 a b), (n1 _).1 hg.2⟩

theorem mem_T1 {g : GLw w 2} (h1 : g.val 0 1 = 0) (h2 : g.val 1 0 = 0)
    (h3 : Valued.v (g.val 0 0) = WithZero.exp (-1 : ℤ)) (h4 : Valued.v (g.val 1 1) = 1) : g ∈ HeckeDoubleCoset₂ w 2 1 := by
  have u0 : g.val 1 1 ≠ 0 := fun e => by simp [e] at h4
  set u : (Ew E w)ˣ := Units.mk0 _ u0
  have hu : Valued.v u.val = 1 := h4
  refine ⟨1, (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos _).1 (one_mem _), UnitarySimilitudeShimura.LocalHeckeLift.dj 2 u, (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos _).1 (UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_mem_integral 2 hu),
    g.val 0 0 * (u⁻¹).val, by simp [h3, hu], ?_⟩
  rw [UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val, Units.val_one, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [h1, h2, u, u0]

variable (w w') in
structure SimilitudeInversionIso (i : GLw w 2 →* Γ) (i' : GLw w' 2 →* Γ) where
  η : GLw w' 2 →* GLw w 2
  η' : GLw w 2 →* GLw w' 2
  l : ∀ g, η (η' g) = g
  r : ∀ h, η' (η h) = h
  c : ∀ h, i' h = i (η h)
  v : ∀ g a b, Valued.v ((η' g).val a b) * Valued.v g.val.det = Valued.v (g.val a b)
  d : ∀ g, Valued.v (η' g).val.det * Valued.v g.val.det = 1
namespace SimilitudeInversionIso
variable {i : GLw w 2 →* Γ} {i' : GLw w' 2 →* Γ} (D : SimilitudeInversionIso w w' i i')
include D

theorem hv (h : GLw w' 2) (a b) : Valued.v (h.val a b) * Valued.v (D.η h).val.det = Valued.v ((D.η h).val a b) := by
  have := D.v (D.η h) a b; rwa [D.r] at this
theorem hd (h : GLw w' 2) : Valued.v h.val.det * Valued.v (D.η h).val.det = 1 := by
  have := D.d (D.η h); rwa [D.r] at this

theorem k1 {k : GLw w 2} (hk : k ∈ KOs w 2) : D.η' k ∈ KOs w' 2 := by
  obtain ⟨a, b⟩ := kchar' hk
  refine mem_maximalCompact_of_integral_det_unit (fun x y => ?_) ?_
  · have := D.v k x y; rw [b, mul_one] at this; rw [this]; exact a x y
  · have := D.d k; rwa [b, mul_one] at this
theorem k2 {k : GLw w' 2} (hk : k ∈ KOs w' 2) : D.η k ∈ KOs w 2 := by
  obtain ⟨a, b⟩ := kchar' hk
  have e := D.hd k
  rw [b, one_mul] at e
  refine mem_maximalCompact_of_integral_det_unit (fun x y => ?_) e
  have := D.hv k x y; rw [e, mul_one] at this; rw [← this]; exact a x y

theorem core {u : (Ew E w')ˣ} (hu : Valued.v u.val = WithZero.exp (-1 : ℤ)) :
    zs w 2 * D.η (UnitarySimilitudeShimura.LocalHeckeLift.dj 1 u) ∈ HeckeDoubleCoset₂ w 2 1 := by
  set d : GLw w' 2 := UnitarySimilitudeShimura.LocalHeckeLift.dj 1 u
  set h := D.η d
  set x := Valued.v h.val.det
  have dv : d.val = Matrix.diagonal fun i : Fin 2 => if i.val < 1 then u.val else 1 := UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val 1 u
  have hx : WithZero.exp (-1 : ℤ) * x = 1 := by
    have := D.hd d
    rwa [show d.val.det = u.val by simp [dv], hu] at this
  have pe : Valued.v (UnitarySimilitudeShimura.CC.pw w).val = WithZero.exp (-1 : ℤ) := UnitarySimilitudeShimura.CC.valuation_uniformizer₃
  have ent : ∀ a b, ((zs w 2 * h).val a b) = (UnitarySimilitudeShimura.CC.pw w).val * h.val a b := fun a b => by
    simp [Units.val_mul, scalarUniformizer_val₂]
  have z0 : ∀ a b, d.val a b = 0 → (zs w 2 * h).val a b = 0 := fun a b e => by
    have := D.hv d a b
    rw [e, map_zero, zero_mul, eq_comm, map_eq_zero] at this
    rw [ent, show h.val a b = 0 from this, mul_zero]
  refine mem_T1 (z0 _ _ (by simp [dv])) (z0 _ _ (by simp [dv])) ?_ ?_
  · rw [ent, map_mul, ← D.hv d, pe, show d.val 0 0 = u.val by simp [dv], hu, ← mul_assoc, mul_comm _ (WithZero.exp (-1 : ℤ)), mul_assoc, hx, mul_one]
  · rw [ent, map_mul, ← D.hv d, pe, show d.val 1 1 = 1 by simp [dv], map_one, one_mul, hx]

theorem center_mul_map_mem_heckeCoset {h : GLw w' 2} (hh : h ∈ HeckeDoubleCoset₂ w' 2 1) : zs w 2 * D.η h ∈ HeckeDoubleCoset₂ w 2 1 := by
  obtain ⟨a, ha, b, hb, p, hp, e⟩ := hh
  have p0 : p ≠ 0 := fun e => by rw [e, map_zero] at hp; exact WithZero.exp_ne_zero hp.symm
  set u : (Ew E w')ˣ := Units.mk0 p p0
  have e' : h = a * UnitarySimilitudeShimura.LocalHeckeLift.dj 1 u * b := Units.ext (by rw [e, Units.val_mul, Units.val_mul, UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val]; rfl)
  have ha' := D.k2 ((UnitarySimilitudeShimura.LocalHeckeLift.mem_kos a).2 ha)
  have hb' := D.k2 ((UnitarySimilitudeShimura.LocalHeckeLift.mem_kos b).2 hb)
  rw [e', map_mul, map_mul, ← mul_assoc, ← mul_assoc, zs_mul_comm, mul_assoc (D.η a)]
  exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hb' (UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_left ha' (D.core hp))

theorem core' {u : (Ew E w)ˣ} (hu : Valued.v u.val = WithZero.exp (-1 : ℤ)) :
    D.η' ((zs w 2)⁻¹ * UnitarySimilitudeShimura.LocalHeckeLift.dj 1 u) ∈ HeckeDoubleCoset₂ w' 2 1 := by
  set h : GLw w 2 := (zs w 2)⁻¹ * UnitarySimilitudeShimura.LocalHeckeLift.dj 1 u
  set g := D.η' h
  set p := UnitarySimilitudeShimura.CC.pw w
  have pe : Valued.v p.val = WithZero.exp (-1 : ℤ) := UnitarySimilitudeShimura.CC.valuation_uniformizer₃
  set y := Valued.v (p⁻¹).val
  have hy : WithZero.exp (-1 : ℤ) * y = 1 := by rw [← pe, ← map_mul, Units.mul_inv, map_one]
  have y0 : y ≠ 0 := fun e => by simp [e] at hy
  have hv : h.val = Matrix.diagonal fun i : Fin 2 => (p⁻¹).val * if i.val < 1 then u.val else 1 := by
    rw [Units.val_mul, show (zs w 2)⁻¹ = UnitarySimilitudeShimura.LocalHeckeLift.dj 2 p⁻¹ from UnitarySimilitudeShimura.LocalHeckeLift.inv_dj 2 p, UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val, UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val,
      Matrix.diagonal_mul_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := i.2
    simp [this]
  have dd : Valued.v h.val.det = y := by
    rw [hv]
    simp only [Matrix.det_diagonal, Fin.prod_univ_two, map_mul]
    simp only [Fin.val_zero, Fin.val_one, Nat.lt_one_iff, if_true, one_ne_zero, if_false, map_one, mul_one, hu]
    have e3 : y * WithZero.exp (-1 : ℤ) * y = y := by rw [mul_comm y, hy, one_mul]
    rw [show Valued.v (p⁻¹).val = y from rfl]
    refine Eq.trans ?_ e3
    ac_rfl
  have z0 : ∀ a b, a ≠ b → g.val a b = 0 := fun a b ne => by
    have := D.v h a b
    rw [dd] at this
    rw [hv, Matrix.diagonal_apply_ne _ ne, map_zero, mul_eq_zero, map_eq_zero] at this
    exact this.resolve_right y0
  refine mem_T1 (z0 _ _ (by simp)) (z0 _ _ (by simp)) ?_ ?_
  · have := D.v h 0 0
    rw [dd, hv, Matrix.diagonal_apply_eq] at this
    simp only [Fin.val_zero, Nat.lt_one_iff, if_true, map_mul, hu] at this
    exact mul_right_cancel₀ y0 (this.trans (mul_comm _ _))
  · have := D.v h 1 1
    rw [dd, hv, Matrix.diagonal_apply_eq] at this
    simp only [Fin.val_one, Nat.lt_one_iff, one_ne_zero, if_false, mul_one] at this
    exact mul_right_cancel₀ y0 (this.trans (one_mul _).symm)

theorem Tmap' {g : GLw w 2} (hg : g ∈ HeckeDoubleCoset₂ w 2 1) : D.η' ((zs w 2)⁻¹ * g) ∈ HeckeDoubleCoset₂ w' 2 1 := by
  obtain ⟨a, ha, b, hb, p, hp, e⟩ := hg
  have p0 : p ≠ 0 := fun e => by rw [e, map_zero] at hp; exact WithZero.exp_ne_zero hp.symm
  set u : (Ew E w)ˣ := Units.mk0 p p0
  have e' : g = a * UnitarySimilitudeShimura.LocalHeckeLift.dj 1 u * b := Units.ext (by rw [e, Units.val_mul, Units.val_mul, UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val]; rfl)
  have ha' := D.k1 ((UnitarySimilitudeShimura.LocalHeckeLift.mem_kos a).2 ha)
  have hb' := D.k1 ((UnitarySimilitudeShimura.LocalHeckeLift.mem_kos b).2 hb)
  have c : (zs w 2)⁻¹ * a = a * (zs w 2)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, zs_mul_comm, mul_assoc, mul_inv_cancel, mul_one]
  rw [e', ← mul_assoc, ← mul_assoc, c, mul_assoc a, map_mul, map_mul]
  exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hb' (UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_left ha' (D.core' hp))

theorem core2 : zs w 2 * D.η (zs w' 2) ∈ KOs w 2 := by
  set d := zs w' 2
  set h := D.η d
  set x := Valued.v h.val.det
  set e := WithZero.exp (-1 : ℤ)
  have pe : Valued.v (UnitarySimilitudeShimura.CC.pw w).val = e := UnitarySimilitudeShimura.CC.valuation_uniformizer₃
  have pe' : Valued.v (UnitarySimilitudeShimura.CC.pw w').val = e := UnitarySimilitudeShimura.CC.valuation_uniformizer₃
  have dv : ∀ a b, d.val a b = (UnitarySimilitudeShimura.CC.pw w').val * (1 : Matrix (Fin 2) (Fin 2) (Ew E w')) a b := fun a b => by
    simp [d, scalarUniformizer_val₂]
  have hx : e * (e * x) = 1 := by
    have := D.hd d
    rw [Matrix.det_fin_two, dv, dv, dv, dv] at this
    simpa [pe', mul_assoc] using this
  have ent : ∀ a b, ((zs w 2 * h).val a b) = (UnitarySimilitudeShimura.CC.pw w).val * h.val a b := fun a b => by
    simp [Units.val_mul, scalarUniformizer_val₂]
  refine mem_maximalCompact_of_integral_det_unit (fun a b => ?_) ?_
  · rw [ent, map_mul, pe, ← D.hv d, dv, map_mul, pe']
    by_cases ab : a = b
    · subst ab
      simp only [Matrix.one_apply_eq, map_one, mul_one]
      exact hx.le
    · simp [Matrix.one_apply_ne ab]
  · rw [Units.val_mul, Matrix.det_mul, map_mul]
    have : Valued.v (zs w 2).val.det = e * e := by
      rw [scalarUniformizer_val₂, Matrix.det_smul]; simp [pe, sq]
    rw [this, mul_assoc, hx]

variable {f : Γ → ℂ}

theorem t2 (hf : ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x) {t t' : ℂ} (ht : ∀ x, f (x * i (zs w 2)) = t * f x)
    (ht' : ∀ x, f (x * i' (zs w' 2)) = t' * f x) (x : Γ) : f x = t * t' * f x := by
  have := hf _ D.core2 x
  rw [zs_mul_comm, map_mul, ← mul_assoc, ht, ← D.c, ht'] at this
  rw [mul_assoc]
  exact this.symm

theorem t1 (hf : ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x) {t s s' : ℂ} (ht : ∀ x, f (x * i (zs w 2)) = t * f x)
    (hs : ∀ x, ∑ δ ∈ TT w, f (x * i δ.out) = s * f x) (hs' : ∀ x, ∑ δ ∈ TT w', f (x * i' δ.out) = s' * f x)
    (x : Γ) : s * f x = t * s' * f x := by
  have key : ∑ δ ∈ TT w', f (x * i' δ.out) = ∑ δ ∈ TT w, f (x * i (zs w 2)⁻¹ * i δ.out) := by
    refine Finset.sum_bij (fun δ _ => ((zs w 2 * D.η δ.out : GLw w 2) : GLw w 2 ⧸ KOs w 2)) ?_ ?_ ?_ ?_
    · intro δ h
      obtain ⟨k, hk, e⟩ := out_mk (K := KOs w 2) (zs w 2 * D.η δ.out)
      rw [mem_TT, e]
      exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hk (D.center_mul_map_mem_heckeCoset (mem_TT.1 h))
    · intro a _ b _ e
      have h1 := mk_eq_iff.1 e
      have h2 : (D.η a.out)⁻¹ * D.η b.out ∈ KOs w 2 := by
        simpa [mul_assoc] using h1
      have h3 : a.out⁻¹ * b.out ∈ KOs w' 2 := by simpa [D.r] using D.k1 h2
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]
      exact mk_eq_iff.2 h3
    · intro δ h
      obtain ⟨k, hk, e⟩ := out_mk (K := KOs w' 2) (D.η' ((zs w 2)⁻¹ * δ.out))
      refine ⟨((D.η' ((zs w 2)⁻¹ * δ.out) : GLw w' 2) : GLw w' 2 ⧸ KOs w' 2), ?_, ?_⟩
      · rw [mem_TT, e]
        exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hk (D.Tmap' (mem_TT.1 h))
      · rw [e, map_mul, D.l, mul_assoc (zs w 2)⁻¹, mul_inv_cancel_left,
          QuotientGroup.mk_mul_of_mem _ (D.k2 hk), QuotientGroup.out_eq']
    · intro δ _
      obtain ⟨k, hk, e⟩ := out_mk (K := KOs w 2) (zs w 2 * D.η δ.out)
      have : x * i (zs w 2)⁻¹ * i (zs w 2 * D.η δ.out * k) = x * i (D.η δ.out) * i k := by
        simp [map_mul, mul_assoc]
      rw [e, this, hf k hk, D.c]
  have A := hs (x * i (zs w 2)⁻¹)
  rw [← key, hs' x] at A
  have B := ht (x * i (zs w 2)⁻¹)
  rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at B
  linear_combination s * B - t * A

theorem dual (hq : qw w' = qw w) (h0 : f ≠ 0) {a b : Fin 2 → ℂ} (E : EigV w 2 ((UnitarySimilitudeShimura.rt Γ).comp i) f a)
    (E' : EigV w' 2 ((UnitarySimilitudeShimura.rt Γ).comp i') f b) :
    Finset.univ.val.map b = Finset.univ.val.map fun x => (qw w : ℂ) / a x := by
  obtain ⟨fx, t, ht, hp⟩ := E
  obtain ⟨-, t', ht', hp'⟩ := E'
  have hf : ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x := fun k hk x =>
    congrFun ((Representation.mem_invariants _ f).1 fx ⟨k, hk⟩) x
  have hf' : ∀ k ∈ KOs w' 2, ∀ x, f (x * i' k) = f x := fun k hk x => by
    rw [D.c]; exact hf _ (D.k2 hk) x
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra c
    exact h0 (funext fun x => by_contra fun e => c ⟨x, e⟩)
  have z2 := apply_mul_zs_eq_of_hecke_T_two_eigen hf (ht 2 (by norm_num))
  have z2' := apply_mul_zs_eq_of_hecke_T_two_eigen hf' (ht' 2 (by norm_num))
  have e6 : t 2 * t' 2 = 1 := by
    have := D.t2 hf z2 z2' x
    exact mul_right_cancel₀ hx (by rw [one_mul]; exact this.symm)
  have e4 : t 1 = t 2 * t' 1 :=
    mul_right_cancel₀ hx (D.t1 hf z2 (sum_translate_eq_of_hecke_T_one_eigen (ht 1 (by norm_num))) (sum_translate_eq_of_hecke_T_one_eigen (ht' 1 (by norm_num))) x)
  obtain ⟨-, e3, e2⟩ := hp_coeff hp
  obtain ⟨-, e1, e5⟩ := hp_coeff hp'
  rw [hq] at e5
  have q0 : (qw w : ℂ) ≠ 0 := by
    have h : (qw w : ℝ) = SymplecticTransfer.qv w := by simp [qw, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have := SymplecticTransfer.residueCard_pos₃ w
    rw [← h] at this
    exact_mod_cast this.ne'
  have t0 : t 2 ≠ 0 := fun e => by simp [e] at e6
  have m0 : a 0 * a 1 ≠ 0 := by rw [← e2]; exact mul_ne_zero q0 t0
  have a0 := left_ne_zero_of_mul m0
  have a1 := right_ne_zero_of_mul m0
  refine ms2 ?_ ?_
  · show b 0 + b 1 = (qw w : ℂ) / a 0 + (qw w : ℂ) / a 1
    rw [div_add_div _ _ a0 a1, eq_div_iff m0]
    linear_combination (-(a 0 * a 1)) * e1 - t' 1 * e2 + (qw w : ℂ) * e3 - (qw w : ℂ) * e4
  · show b 0 * b 1 = (qw w : ℂ) / a 0 * ((qw w : ℂ) / a 1)
    rw [div_mul_div_comm, eq_div_iff m0]
    linear_combination (qw w : ℂ) ^ 2 * e6 - (qw w : ℂ) * t' 2 * e2 - a 0 * a 1 * e5
end SimilitudeInversionIso
end HilbertGaloisRepresentation.SplitPlaceHeckeParameters
end
end
section
open scoped Classical NumberField
open IsDedekindDomain NumberField Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Matrix Filter
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open QuaternionJacquetLanglands.UnitaryQuadraticExtension (tw)
open UnitarySimilitudeShimura (GLw KOs HeckeIndicator₂ EigV hk qw hpoly SplitE subgroupFixedVectors)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.SplitPlaceHeckeParameters
section tw
variable {L : Type} [Field L] [NumberField L] [IsCMField L] (C : AdConj L) {w u : Pl L}

theorem det_y (h : conjPlace L w = u) (g : GLv (Fin 2) w) :
    Valued.v (GeneralLinearGroup.det (GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h) g)).val = Valued.v g.val.det := by
  have : (GeneralLinearGroup.det (GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h) g)).val = DefiniteUnitaryGroup.cw C h g.val.det := by
    simp [RingHom.map_det]
  rw [this, DefiniteUnitaryGroup.valuation_localConj]

theorem tw_v (h : conjPlace L w = u) (g : GLv (Fin 2) w) (a b) :
    Valued.v ((tw C h g).val a b) * Valued.v g.val.det = Valued.v (g.val a b) := by
  set y := GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h) g
  have e : (tw C h g).val a b = ((GeneralLinearGroup.det y)⁻¹ : (AdelicSymplecticBasics.Fv L u)ˣ).val * y.val a b := by
    simp [tw, QuaternionJacquetLanglands.UnitaryQuadraticExtension.detInvMul_apply, GeneralLinearGroup.scalar, Matrix.diagonal_mul, y]
  have d0 : Valued.v g.val.det ≠ 0 := by
    rw [← det_y C h]; exact (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  rw [e, map_mul, Units.val_inv_eq_inv_val, map_inv₀, det_y C h, show y.val a b = DefiniteUnitaryGroup.cw C h (g.val a b) from rfl,
    DefiniteUnitaryGroup.valuation_localConj, mul_comm, ← mul_assoc, mul_inv_cancel₀ d0, one_mul]

theorem tw_d (h : conjPlace L w = u) (g : GLv (Fin 2) w) :
    Valued.v (tw C h g).val.det * Valued.v g.val.det = 1 := by
  set y := GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h) g
  have e : (tw C h g).val.det = ((GeneralLinearGroup.det y)⁻¹ : (AdelicSymplecticBasics.Fv L u)ˣ).val := by
    have : (tw C h g).val = ((GeneralLinearGroup.det y)⁻¹ : (AdelicSymplecticBasics.Fv L u)ˣ).val • y.val := by
      ext a b
      simp [tw, QuaternionJacquetLanglands.UnitaryQuadraticExtension.detInvMul_apply, GeneralLinearGroup.scalar, Matrix.diagonal_mul, y]
    rw [this, Matrix.det_smul, Fintype.card_fin, show y.val.det = (GeneralLinearGroup.det y).val from rfl, sq, mul_assoc,
      Units.inv_mul, mul_one]
  have d0 : Valued.v g.val.det ≠ 0 := by
    rw [← det_y C h]; exact (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  rw [e, Units.val_inv_eq_inv_val, map_inv₀, det_y C h, inv_mul_cancel₀ d0]
end tw
open HilbertGaloisRepresentation.A
variable {d : CMQuaternionData}

def du (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} {i' : GLw (conjPlace d.K w) 2 →* d.Γ}
    (hi : IsSplitPlaceEmbedding d.C w i) (hi' : IsSplitPlaceEmbedding d.C (conjPlace d.K w) i') : SimilitudeInversionIso w (conjPlace d.K w) i i' where
  η := tw d.C (cPl_cPl w)
  η' := tw d.C rfl
  l g := QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw_tw d.C rfl (cPl_cPl w) g
  r h := QuaternionJacquetLanglands.UnitaryQuadraticExtension.tw_tw d.C (cPl_cPl w) rfl h
  c h := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsp⟩ := hS d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two
    obtain ⟨-, H⟩ := hsp w hw
    obtain ⟨-, hU, -⟩ := H i hi
    have m : i' h ∈ LocalUnitarySubgroup d.C w := Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu =>
      MonoidHom.mem_ker.2 ((hi' h).2 u hu.2 (by rw [cPl_cPl]; exact hu.1))
    rw [hU _ m, QuaternionJacquetLanglands.UnitaryQuadraticExtension.unitaryComponent_conjPlace d.C (cPl_cPl w) (i' h), (hi' h).1]
  v g a b := tw_v d.C rfl g a b
  d g := tw_d d.C rfl g

theorem dual_U (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} {i' : GLw (conjPlace d.K w) 2 →* d.Γ}
    (hi : IsSplitPlaceEmbedding d.C w i) (hi' : IsSplitPlaceEmbedding d.C (conjPlace d.K w) i') {f : d.Γ → ℂ} (h0 : f ≠ 0) {a : Fin 2 → ℂ}
    {b : Fin 2 → ℂ} (E : EigV w 2 (d.ρ i) f a) (E' : EigV (conjPlace d.K w) 2 (d.ρ i') f b) :
    Finset.univ.val.map b = Finset.univ.val.map fun x => (qw w : ℂ) / a x :=
  (du hS hw hi hi').dual (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.card_c w) h0 E E'

def lvl {w : Pl d.K} (i : GLw w 2 →* d.Γ)
    (hc : ∀ h g, pw d.C w g = 1 → Commute (i h) g) (hi : IsSplitPlaceEmbedding d.C w i) (U₁ : Subgroup d.Γ) : Subgroup d.Γ where
  carrier := {u | pw d.C w u ∈ KOs w 2 ∧ (i (pw d.C w u))⁻¹ * u ∈ U₁}
  one_mem' := by simp [one_mem]
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [map_mul]; exact mul_mem ha.1 hb.1, ?_⟩
    have p : pw d.C w ((i (pw d.C w a))⁻¹ * a) = 1 := by
      rw [map_mul, map_inv, (hi _).1, inv_mul_cancel]
    have e : (i (pw d.C w (a * b)))⁻¹ * (a * b) =
        ((i (pw d.C w a))⁻¹ * a) * ((i (pw d.C w b))⁻¹ * b) := by
      have c := (Commute.inv_left (hc (pw d.C w b) _ p)).eq
      rw [map_mul, map_mul, _root_.mul_inv_rev]
      calc _ = (i (pw d.C w b))⁻¹ * ((i (pw d.C w a))⁻¹ * a) * b := by simp only [mul_assoc]
        _ = (i (pw d.C w a))⁻¹ * a * (i (pw d.C w b))⁻¹ * b := by rw [c]
        _ = _ := by simp only [mul_assoc]
    rw [e]
    exact mul_mem ha.2 hb.2
  inv_mem' {a} ha := by
    refine ⟨by rw [map_inv]; exact inv_mem ha.1, ?_⟩
    have p : pw d.C w ((i (pw d.C w a))⁻¹ * a) = 1 := by
      rw [map_mul, map_inv, (hi _).1, inv_mul_cancel]
    have e : (i (pw d.C w a⁻¹))⁻¹ * a⁻¹ = ((i (pw d.C w a))⁻¹ * a)⁻¹ := by
      have c := (Commute.inv_right (hc (pw d.C w a) _ p)).eq
      rw [_root_.mul_inv_rev, inv_inv] at c
      rw [map_inv, map_inv, inv_inv, _root_.mul_inv_rev, inv_inv]
      exact mul_right_cancel (by simpa [mul_assoc] using c)
    rw [e]
    exact inv_mem ha.2

section
variable {w : Pl d.K} {i : GLw w 2 →* d.Γ}
  (hc : ∀ h g, pw d.C w g = 1 → Commute (i h) g) (hi : IsSplitPlaceEmbedding d.C w i) {U₁ : Subgroup d.Γ}

theorem lvl_isOpenCompact (kit : AdelicUnitaryGroupFacts d) (c1 : Continuous i) (c2 : Continuous (pw d.C w)) (oc : d.IsOpenCompactLevel U₁) : d.IsOpenCompactLevel (lvl i hc hi U₁) := by
  have := kit.top
  have hK : IsOpen (KOs w 2 : Set (GLw w 2)) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
  have hK' : IsCompact (KOs w 2 : Set (GLw w 2)) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
  have ho : IsOpen (lvl i hc hi U₁ : Set d.Γ) :=
    (hK.preimage c2).inter (oc.1.preimage (((c1.comp c2).inv).mul continuous_id))
  refine ⟨ho, IsCompact.of_isClosed_subset ((hK'.prod oc.2).image (f := fun p : GLw w 2 × d.Γ => i p.1 * p.2)
    (by fun_prop)) (Subgroup.isClosed_of_isOpen _ ho) fun u hu => ⟨⟨pw d.C w u, _⟩, ⟨hu.1, hu.2⟩, ?_⟩⟩
  simp

theorem lvl_sk {f : d.Γ → ℂ} (h : f ∈ FormsOfLevel₃ d.Δ ℂ U₁) (hf : ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x) :
    f ∈ FormsOfLevel₃ d.Δ ℂ (lvl i hc hi U₁) := by
  refine ⟨h.1, fun u hu x => ?_⟩
  have e : x * u = x * i (pw d.C w u) * ((i (pw d.C w u))⁻¹ * u) := by group
  rw [e, h.2 _ hu.2, hf _ hu.1]

theorem lvl_at : d.At (lvl i hc hi U₁) i (KOs w 2) :=
  ⟨hi, fun _ hu => hu.1, fun k hk => ⟨by rw [(hi k).1]; exact hk, by rw [(hi k).1, inv_mul_cancel]; exact one_mem _⟩⟩
end
end HilbertGaloisRepresentation.SplitPlaceHeckeParameters
end
end
