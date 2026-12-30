import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.AnnihilatorsIdempotents
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.MiddleDegreeLemmas
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.IwahoriSystem
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.NeatCongruenceSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LiftingTheorem
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.PointsSeparate
import Gln.Functoriality.SmallRank.NumberFields.CMFields.UnramifiedPrimeNotSquare
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.SphericalOperators
section
open scoped Classical
open TameTaylorWilesSystems MvPolynomial ArithmeticGroupCohomology
open UnitaryLift (cP)
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace LocallySymmetricDeRham.HeckeIsotypicMembership
variable {F : Fld} [NumberField F] [IsCMField F]

theorem j_mem (hs : ArithmeticGroupCohomology.LocStr) {D : Shape F} (hok : D.Ok) (w : Pl F) (hne : cP (E := F) w ≠ w)
    (h : (D.J w = Kx w 4 ∧ D.J (cP (E := F) w) = Kx _ 4) ∨ (D.J w = IwahoriSubgroup₃ w 4 ∧ D.J (cP (E := F) w) = IwahoriSubgroup₃ _ 4))
    {z : Gv w 4} (hz : z ∈ D.J w) : D.j w z ∈ unitaryProductLevel₃ D.J := by
  obtain ⟨τ, hd, -, hK, hI⟩ := (hs _ w).1 4
  have hc := (hs _ w).2.2.2.1 τ hd
  have hl := hok.loc w hne
  refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_
  by_cases e1 : u = w
  · subst e1
    rw [hl.self]
    exact hz
  by_cases e2 : u = cP (E := F) w
  · subst e2
    rw [hc, hl.self]
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b]; rw [a] at hz; exact (hK z).2 hz
    · rw [b]; rw [a] at hz; exact (hI z).2 hz
  · rw [hl.other _ _ e1 e2]
    exact one_mem _

theorem chi_one {l : ℕ} [Fact l.Prime] {E : Cf l} {q N m : ℕ} (R : UnitaryCohomologyData F E q N m) (w : Pl F) {j : Gv w 4 →* UUa F}
    (hl : IsUnitaryLocalEmbedding w j) (h1 : w ∉ R.D.Y ∪ R.D.Z) (h2 : cP (E := F) w ∉ R.D.Y ∪ R.D.Z) (z : Gv w 4) (h : j z ∈ R.Y.L.K) :
    (R.Y.L.χ ⟨j z, h⟩ : Aco E q N m) = 1 := by
  have e := R.Y.hχ ⟨j z, h⟩
  have e1 := R.Y.hχ 1
  rw [map_one, Units.val_one] at e1
  rw [e, e1]
  refine Finset.prod_congr rfl fun u hu => ?_
  have a1 : u ≠ w := fun a => h1 (a ▸ hu)
  have a2 : u ≠ cP (E := F) w := fun a => h2 (a ▸ hu)
  congr 1
  exact (hl.other _ _ a1 a2).trans (map_one _).symm

theorem not_yz {D : Shape F} (hok : D.Ok) {w : Pl F} (h : w ∉ D.Y ∪ D.Z) : cP (E := F) w ∉ D.Y ∪ D.Z := fun m => by
  rcases Finset.mem_union.1 m with m | m
  · exact h (Finset.mem_union_left _ (UnitaryLift.conjPlace_conjPlace₆ w ▸ (hok.cj.1 _ m).1))
  · exact h (Finset.mem_union_right _ (UnitaryLift.conjPlace_conjPlace₆ w ▸ (hok.cj.2 _ m).1))

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N m : ℕ}

theorem key (hs : ArithmeticGroupCohomology.LocStr) (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ) (aσ : (R.Y.L.mapCharacterComplex σ).Act (MvPolynomial R.D.I ℂ))
    (θ : MvPolynomial R.D.I ℂ →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)) (hok : R.Ok) (hC : R.IsComplexSystem σ aσ)
    (hy : ∀ w j, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w j →
      ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z (h : j z ∈ (R.Y.L.mapCharacterComplex σ).K), (Pi.loc w).π z y = ((R.Y.L.mapCharacterComplex σ).χ ⟨j z, h⟩ : ℂ) • y) ∧
        ∀ t z, aσ.op t - MonoidAlgebra.mapDomain j z ∈ (R.Y.L.mapCharacterComplex σ).ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y)
    (w : Pl F) (hne : cP (E := F) w ≠ w)
    (h : (R.D.J w = Kx w 4 ∧ R.D.J (cP (E := F) w) = Kx _ 4) ∨ (R.D.J w = IwahoriSubgroup₃ w 4 ∧ R.D.J (cP (E := F) w) = IwahoriSubgroup₃ _ 4)) :
    ∃ y : (Pi.loc w).Y, y ≠ 0 ∧
      (∀ z ∈ R.D.J w, (Pi.loc w).π z y = (R.Y.L.mapCharacterComplex σ).chi (R.D.j w z) • y) ∧
      ∀ i (hi : (w, i) ∈ R.D.I), hkR (Pi.loc w).π (R.D.J w) (R.D.J w) (fun g => (R.Y.L.mapCharacterComplex σ).chi (R.D.j w g))
        (diagonalPowerOnSet (R.D.ϖ w) (firstS 4 i)) y = θ (X ⟨(w, i), hi⟩) • y := by
  obtain ⟨y, y0, ye, yh⟩ := hy w (R.D.j w) hne (hok.ok.loc w hne)
  have hK : ∀ z ∈ R.D.J w, R.D.j w z ∈ (R.Y.L.mapCharacterComplex σ).K := fun z hz => by
    show _ ∈ R.Y.L.K
    rw [R.Y.hK]
    exact j_mem hs hok.ok w hne h hz
  refine ⟨y, y0, fun z hz => ?_, fun i hi => ?_⟩
  · rw [ye z (hK z hz)]
    unfold Level.chi
    rw [dif_pos (hK z hz)]
  · have fin : Finite (R.D.J w ⧸ cap (R.D.J w) (R.D.J w) (diagonalPowerOnSet (R.D.ϖ w) (firstS 4 i))) := by
      rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> exact (ParahoricHeckeTheory.finIdx _ w 4 _ _ _).1
    rw [← asAlgebraHom_zL_eq_heckeOperator₂]
    refine yh _ _ ?_
    exact op_mem R.Y.L σ R.Y.a aσ hC _ (R.D.j w) (R.D.J w) _ (R.Y.hop ⟨(w, i), hi⟩)
end LocallySymmetricDeRham.HeckeIsotypicMembership
namespace LocallySymmetricDeRham
open HeckeIsotypicMembership
theorem chrForm_of (hs : ArithmeticGroupCohomology.LocStr) : ArithmeticGroupCohomology.ChrForm := by
  intro l _ F _ _ ι E q N m R σ aσ θ θ₀ Pi hS hok hC hres hθ halg hco hin hy
  have hscal : ∀ a, ι (θ₀ (C a) : Ql l) = σ a := fun a => by
    rw [← hθ, MvPolynomial.map_C]
    exact θ.commutes (σ a)
  have sphv : ∀ w, cP (E := F) w ≠ w → w ∉ R.D.Y ∪ R.D.Z → ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z ∈ Kx w 4, (Pi.loc w).π z y = y) ∧
      ∀ i (hi : (w, i) ∈ R.D.I), hkR (Pi.loc w).π (Kx w 4) (Kx w 4) 1 (diagonalPowerOnSet (R.D.ϖ w) (firstS 4 i)) y = θ (X ⟨(w, i), hi⟩) • y := by
    intro w hne hw
    have hw' := not_yz hok.ok hw
    have e1 : R.D.J w = Kx w 4 := hok.ok.mx w hw
    have e2 : R.D.J (cP (E := F) w) = Kx _ 4 := hok.ok.mx _ hw'
    obtain ⟨y, y0, ye, yh⟩ := key hs R σ aσ θ Pi hok hC hy w hne (Or.inl ⟨e1, e2⟩)
    have one : ∀ g, (R.Y.L.mapCharacterComplex σ).chi (R.D.j w g) = 1 := fun g => by
      rw [chi_map]
      unfold Level.chi
      split_ifs with hg
      · rw [chi_one R w (hok.ok.loc w hne) hw hw' g hg, map_one]
      · rw [map_one]
    rw [e1] at ye yh
    refine ⟨y, y0, fun z hz => ?_, fun i hi => ?_⟩
    · rw [ye z hz, one, one_smul]
    · rw [← yh i hi]
      exact LinearMap.congr_fun (heckeOperator_congr_character₂ _ _ _ _ fun g _ => (one g).symm) y
  have sph : ∀ w ∉ R.D.Y ∪ R.D.Z, (Pi.loc w).Sph := fun w hw => by
    by_cases e : cP (E := F) w = w
    · exact hin w e
    · obtain ⟨y, y0, ye, -⟩ := sphv w e hw
      exact ⟨y, y0, fun k hk => ye k (by rwa [UnitaryFormTowers.maximalCompact_eq_integralGL₃])⟩
  refine ⟨halg, hres, ⟨hco, hin⟩, sph, fun w hB hne i => ?_, fun w hw => ?_⟩
  · have hw : w ∉ R.D.Y ∪ R.D.Z := fun m => hB (hok.sub.1 m)
    obtain ⟨y, y0, ye, yh⟩ := sphv w hne hw
    let f : R.T →+* ℂ := (θ : MvPolynomial R.D.I ℂ →+* ℂ).comp (MvPolynomial.map σ)
    have hf : ∀ t, ι (θ₀ t : Ql l) = f t := fun t => (hθ t).symm
    have hX : ∀ i (hi : (w, i) ∈ R.D.I), f (X ⟨(w, i), hi⟩) = θ (X ⟨(w, i), hi⟩) := fun i hi => by
      show θ (MvPolynomial.map σ _) = _
      rw [MvPolynomial.map_X]
    have hsat := hS F Pi w (R.D.ϖ w) y (f ∘ seqAt (D := R.D) X w) (hok.ok.unif w) (sph w hw) y0
      (mem_iso _ _ _ _ fun u hu => by simpa using ye u hu)
      (by
        have : (w, 0) ∉ R.D.I := fun m => by simpa using (hok.ok.idx _ m).2.2.1
        simp [seqAt, this])
      (fun i h1 h4 => by
        have hi := hok.full.1 w hB hne i h1 h4
        have e : seqAt (D := R.D) (X : R.D.I → R.T) w i = X ⟨(w, i), hi⟩ := dif_pos hi
        rw [yh i hi, Function.comp_apply, e, hX])
    rw [hsat, hf, UnitaryCohomologyData.hp, ← Polynomial.coeff_map, UnitarySimilitudeShimura.CC.hpoly_map]
  · have cj := hok.ok.cj.1 w hw
    obtain ⟨y, y0, ye, yh⟩ := key hs R σ aσ θ Pi hok hC hy w cj.2.1 (Or.inr ⟨hok.ok.iw w hw, hok.ok.iw _ cj.1⟩)
    have hψ : (fun g => ι (θ₀ (C (R.Y.L.chi (R.D.j w g))) : Ql l)) = fun g => (R.Y.L.mapCharacterComplex σ).chi (R.D.j w g) :=
      funext fun g => by rw [hscal, chi_map]
    rw [hψ, ← hok.ok.iw w hw]
    exact ⟨y, y0, mem_iso _ _ _ _ ye, fun i h => by rw [yh i h, ← hθ, MvPolynomial.map_X]⟩
end LocallySymmetricDeRham
end
end
section
open scoped Classical
open TameTaylorWilesSystems MvPolynomial ArithmeticGroupCohomology
open UnitaryLift (cP)
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.HeckeCosetsAndCyclicCharacters
section gen
variable {S G H : Type} [CommRing S] [Group G] [Group H]

theorem chi_map (L : Level S G) (σ : S →+* ℂ) (g : G) : (L.mapCharacterComplex σ).chi g = σ (L.chi g) := by
  unfold Level.chi
  by_cases h : g ∈ L.K
  · rw [dif_pos h, dif_pos (show g ∈ (L.mapCharacterComplex σ).K from h)]
    rfl
  · rw [dif_neg h, dif_neg (show g ∉ (L.mapCharacterComplex σ).K from h), map_one]

theorem mapRingHom_hecke (L : Level S G) (σ : S →+* ℂ) (j : H →* G) (J : Subgroup H) (δ : H) [Finite (J ⧸ cap J J δ)] :
    MonoidAlgebra.mapRingHom G σ (L.hk j J δ) = (L.mapCharacterComplex σ).hk j J δ := by
  have := Fintype.ofFinite (J ⧸ cap J J δ)
  rw [Level.hk, Level.hk, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.mapRingHom_single, chi_map]

theorem mapDomain_sub_complex (f : H → G) (x y : MonoidAlgebra ℂ H) :
    MonoidAlgebra.mapDomain f (x - y) = MonoidAlgebra.mapDomain f x - MonoidAlgebra.mapDomain f y := by
  rw [eq_sub_iff_add_eq, ← MonoidAlgebra.mapDomain_add, sub_add_cancel]

theorem mapDomain_doubleCoset (j : H →* G) (Kw : Subgroup H) (δ : H) (hf : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite) :
    MonoidAlgebra.mapDomain j (dbl ℂ (MonoidHom.id H) Kw δ) = dbl ℂ j Kw δ := by
  unfold dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, HeckeIwahoriComparison.mapDomain_finset_sum₂]
  exact Finset.sum_congr rfl fun c _ => by rw [MonoidAlgebra.mapDomain_single]; rfl
end gen
section loc
variable {K : Type} [Field K] [NumberField K] {w : AdelicSymplecticBasics.Pl K}

theorem orbit_eq {a : ℕ} (J : Subgroup (Gv w a)) (t : Gv w a) :
    MulAction.orbit J (t : Gv w a ⧸ J) = Set.range (HeckeIwahoriComparison.doubleCosetMap J t) := by
  rw [HeckeIwahoriComparison.range_doubleCosetMap]
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

theorem heckeElement_four_eq_diagonalPowerOnSet (w : AdelicSymplecticBasics.Pl K) (k : ℕ) : UnitaryTraceFormula.tk w 4 k = diagonalPowerOnSet (SymplecticTransfer.unif w) (firstS 4 k) := by
  apply Units.ext
  show Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext i
  simp [firstS]

theorem finiteIndex_subgroupOf_integralGL_of_isOpen (U : Subgroup (Gv w 4)) (hU : IsOpen (U : Set (Gv w 4))) : (U.subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin 4))).FiniteIndex := by
  have : CompactSpace (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) := isCompact_iff_compactSpace.1 SymplecticTransfer.integralGLSubgroup_compact
  have o : IsOpen ((U.subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) : Subgroup _) : Set (SymplecticTransfer.IntegralGLSubgroup w (Fin 4))) :=
    hU.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ o
  exact Subgroup.finiteIndex_of_finite_quotient
end loc
section glue
variable {F : Fld} [NumberField F] [IsCMField F]

theorem glue {w : Pl F} (L' : Level ℂ (UUa F)) (j : Gv w 4 →* UUa F) (hc : LocComm) (hg : LocGlob)
    (hK : (L'.res j).K = Kx w 4) (hχ : (L'.res j).χ = 1)
    (hdec : ∀ x ∈ L'.K, ∃ k, j k ∈ L'.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h)) (ϖ : (Fv w)ˣ) (hϖ : Unif ϖ) (k : ℕ) :
    L'.hk j (Kx w 4) (diagonalPowerOnSet ϖ (firstS 4 k)) - dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (UnitaryTraceFormula.tk w 4 k) ∈ L'.ideal ∧
      Finite (Kx w 4 ⧸ cap (Kx w 4) (Kx w 4) (diagonalPowerOnSet ϖ (firstS 4 k))) := by
  have hloc : IsLocLev (L'.res j) (fun _ _ => 0) := Or.inl ⟨hK, hχ⟩
  have hd : IsDom (L'.res j) (diagonalPowerOnSet ϖ (firstS 4 k)) := ⟨fun a b h => Matrix.diagonal_apply_ne _ h, Or.inl hK⟩
  obtain ⟨fin, -, -, -, -, last⟩ := hc _ w 4 ℂ _ _ hloc _ _ hd hd
  have m := last hK hχ
  obtain ⟨hi, -, hh⟩ := hg ℂ _ _ L' j hdec
  have m2 := hi _ m
  rw [mapDomain_sub_complex, ← hh, hK] at m2
  rw [hK] at fin
  have orb : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ((diagonalPowerOnSet ϖ (firstS 4 k) : Gv w 4) : Gv w 4 ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin 4))).Finite := by
    rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃, orbit_eq]
    exact Set.finite_range _
  rw [mapDomain_doubleCoset j _ _ orb] at m2
  have q : ((diagonalPowerOnSet ϖ (firstS 4 k) : Gv w 4) : Gv w 4 ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) = ((UnitaryTraceFormula.tk w 4 k : Gv w 4) : Gv w 4 ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) := by
    refine QuotientGroup.eq.2 ?_
    rw [heckeElement_four_eq_diagonalPowerOnSet, ← UnitaryFormTowers.maximalCompact_eq_integralGL₃]
    exact HeckeIwahoriComparison.unif_quot (HeckeIwahoriComparison.unif_unif w) hϖ _ _
  have e : dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (diagonalPowerOnSet ϖ (firstS 4 k)) = dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (UnitaryTraceFormula.tk w 4 k) := by
    unfold dbl
    rw [q]
  rw [e] at m2
  exact ⟨m2, fin⟩

theorem J_le {D : Shape F} (hok : D.Ok) (w : Pl F) : D.J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := by
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]
  exact (hok.op w).2

theorem j_mem (hs : LocStr) {D : Shape F} (hok : D.Ok) (w : Pl F) (hne : cP (E := F) w ≠ w)
    (hc : D.J (cP (E := F) w) = Kx _ 4) {z : Gv w 4} (hz : z ∈ D.J w) : D.j w z ∈ unitaryProductLevel₃ D.J := by
  obtain ⟨τ, hd, -, hK, -⟩ := (hs _ w).1 4
  have hc' := (hs _ w).2.2.2.1 τ hd
  have hl := hok.loc w hne
  refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_
  by_cases e1 : u = w
  · subst e1
    rw [hl.self]
    exact hz
  by_cases e2 : u = cP (E := F) w
  · subst e2
    rw [hc', hl.self, hc]
    exact (hK z).2 ((hok.op w).2 hz)
  · rw [hl.other _ _ e1 e2]
    exact one_mem _

theorem dec (hs : LocStr) {D : Shape F} (hok : D.Ok) (w : Pl F) (hne : cP (E := F) w ≠ w)
    (hc : D.J (cP (E := F) w) = Kx _ 4) : ∀ x ∈ unitaryProductLevel₃ D.J, ∃ k, D.j w k ∈ unitaryProductLevel₃ D.J ∧
      ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h) := by
  intro x hx
  obtain ⟨τ, hd, -, -, -⟩ := (hs _ w).1 4
  have hc' := (hs _ w).2.2.2.1 τ hd
  have hinj := (hs _ w).2.2.2.2.2.1
  have hl := hok.loc w hne
  refine ⟨unitaryComponent w x, j_mem hs hok w hne hc (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hx w)), fun h => ?_⟩
  have E : ∀ h : Gv w 4, unitaryComponent w (x * (D.j w (unitaryComponent w x))⁻¹ * D.j w h) = unitaryComponent w (D.j w h * (x * (D.j w (unitaryComponent w x))⁻¹)) := fun h => by
    simp [hl.self]
  refine hinj _ _ fun u => ?_
  by_cases e1 : u = w
  · subst e1
    exact E h
  by_cases e2 : u = cP (E := F) w
  · subst e2
    rw [hc', hc', E]
  · simp [hl.other _ _ e1 e2]

theorem not_yz {D : Shape F} (hok : D.Ok) {w : Pl F} (h : w ∉ D.Y ∪ D.Z) : cP (E := F) w ∉ D.Y ∪ D.Z := fun m => by
  rcases Finset.mem_union.1 m with m | m
  · exact h (Finset.mem_union_left _ (UnitaryLift.conjPlace_conjPlace₆ w ▸ (hok.cj.1 _ m).1))
  · exact h (Finset.mem_union_right _ (UnitaryLift.conjPlace_conjPlace₆ w ▸ (hok.cj.2 _ m).1))
end glue
end LocallySymmetricDeRham.HeckeCosetsAndCyclicCharacters
end
end
section
open scoped Classical
open TameTaylorWilesSystems MvPolynomial ArithmeticGroupCohomology
open UnitaryLift (cP)
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.HeckeCosetsAndCyclicCharacters
variable {F : Fld} [NumberField F] [IsCMField F] {l : ℕ} [Fact l.Prime] {E : Cf l} {q N m : ℕ}

theorem chi_one (R : UnitaryCohomologyData F E q N m) (w : Pl F) {j : Gv w 4 →* UUa F}
    (hl : IsUnitaryLocalEmbedding w j) (h1 : w ∉ R.D.Y ∪ R.D.Z) (h2 : cP (E := F) w ∉ R.D.Y ∪ R.D.Z) (z : Gv w 4) (h : j z ∈ R.Y.L.K) :
    (R.Y.L.χ ⟨j z, h⟩ : Aco E q N m) = 1 := by
  have e := R.Y.hχ ⟨j z, h⟩
  have e1 := R.Y.hχ 1
  rw [map_one, Units.val_one] at e1
  rw [e, e1]
  refine Finset.prod_congr rfl fun u hu => ?_
  have a1 : u ≠ w := fun a => h1 (a ▸ hu)
  have a2 : u ≠ cP (E := F) w := fun a => h2 (a ▸ hu)
  congr 1
  exact (hl.other _ _ a1 a2).trans (map_one _).symm

theorem chi_w0 (R : UnitaryCohomologyData F E q N m) (hok : R.Ok) (u : R.D.J R.w₀) (h : R.D.j R.w₀ u.1 ∈ R.Y.L.K) :
    (R.Y.L.χ ⟨_, h⟩ : Aco E q N m) = AdjoinRoot.root _ ^ (Multiplicative.toAdd (R.lam u)).val := by
  have hZ := hok.fs.2.1
  have hne := (hok.ok.cj.2 _ hZ).2
  have hl := hok.ok.loc _ hne
  have hS : R.w₀ ∈ R.D.Y ∪ R.D.Z := Finset.mem_union_right _ hZ
  have e := R.Y.hχ ⟨_, h⟩
  have e1 := R.Y.hχ 1
  rw [← Finset.mul_prod_erase _ _ hS] at e e1
  have a0 : R.κ R.w₀ 1 = 1 := by simpa using hok.at₀ 1
  have p : ∏ x ∈ (R.D.Y ∪ R.D.Z).erase R.w₀, R.κ x (unitaryComponent x (R.D.j R.w₀ u.1)) =
      ∏ x ∈ (R.D.Y ∪ R.D.Z).erase R.w₀, R.κ x 1 := Finset.prod_congr rfl fun v hv => by
    have a1 := Finset.ne_of_mem_erase hv
    by_cases a2 : v = cP (E := F) R.w₀
    · subst a2
      rw [hok.atc.2]
      rfl
    · rw [hl.other _ _ a1 a2]
  rw [map_one, Units.val_one] at e1
  simp only [OneMemClass.coe_one, map_one, a0, one_mul] at e1
  rw [e]
  simp only [hl.self]
  rw [hok.at₀ u, p, ← e1, mul_one]

theorem typeAt (hs : LocStr) (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ) (hok : R.Ok) :
    TypeAt (R.Y.L.mapCharacterComplex σ) R.w₀ := by
  have hZ := hok.fs.2.1
  have hne := (hok.ok.cj.2 _ hZ).2
  have hl := hok.ok.loc _ hne
  have hn : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have : NeZero (l ^ m) := ⟨hn⟩
  have : Fact (1 < l ^ m) := ⟨Nat.one_lt_pow hok.pos.ne' (Fact.out : l.Prime).one_lt⟩
  obtain ⟨r1, r2⟩ := sig_root (S := PolarisedDeformation.DiamondGroupRing E q N) hn σ
  have z0 : σ (AdjoinRoot.root _) ≠ 0 := fun e => by
    rw [e, zero_pow hn] at r1
    exact zero_ne_one r1
  let ζ : ℂˣ := Units.mk0 _ z0
  have hζ : ζ ^ l ^ m = 1 := Units.ext (by simpa [ζ] using r1)
  have hζ1 : ζ ≠ 1 := fun e => r2 (by simpa [ζ] using congrArg Units.val e)
  refine ⟨R.D.j R.w₀, hl, fun z c hc => ?_⟩
  obtain ⟨b, hb⟩ := hc
  have hb' : c.val < b.val := hb
  obtain ⟨u, hu, hy⟩ := hok.fs.1.cusp (yChar _ ζ hζ) (yChar_ne _ ζ hζ hζ1) z (c.val + 1) (by omega)
    (by have := b.2; omega)
  have hm : R.D.j R.w₀ u.1 ∈ R.Y.L.K := by
    rw [R.Y.hK]
    exact j_mem hs hok.ok _ hne hok.atc.1 u.2
  refine ⟨u.1, hm, ?_, fun e => hy ?_⟩
  · refine SymplecticTransfer.mem_unipotentRadicalGL.2 fun a b hab => hu a b ?_
    have hab' : (if a ≤ c then (1 : ℤ) else 0) ≤ (if b ≤ c then 1 else 0) := hab
    rintro ⟨h1, h2⟩
    rw [if_pos (show a ≤ c from Fin.le_def.2 (by omega)),
      if_neg (show ¬ b ≤ c from fun h => by have := Fin.le_def.1 h; omega)] at hab'
    omega
  · have e' := congrArg Units.val e
    have e2 : (σ (AdjoinRoot.root _)) ^ (Multiplicative.toAdd (R.lam u)).val = 1 := by
      rw [← map_pow, ← chi_w0 R hok u hm]
      exact e'
    exact Units.ext (by simpa [yChar, ζ] using e2)

theorem exists_J (R : UnitaryCohomologyData F E q N m) (hok : R.Ok) : ∃ J'' : ∀ w : Pl F, Subgroup (Gv w 4), IsLev J'' ∧
    (∀ w ∉ R.D.Y ∪ R.D.Z, J'' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧ (∀ w ∉ R.D.Y ∪ R.D.Z, J'' w = R.D.J w) ∧
    ∀ k ∈ unitaryProductLevel₃ J'', ∃ h : k ∈ R.Y.L.K, R.Y.L.χ ⟨k, h⟩ = 1 := by
  obtain ⟨J', hJ', e', hk⟩ := hok.ker
  have hm : ∀ w ∉ R.D.Y ∪ R.D.Z, R.D.J w ⊓ J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w hw => by
    rw [e' w hw, hok.ok.mx w hw, UnitaryFormTowers.maximalCompact_eq_integralGL₃, inf_idem]
  refine ⟨fun w => R.D.J w ⊓ J' w, ⟨fun w => ⟨?_, inf_le_left.trans (J_le hok.ok w)⟩, ?_⟩, hm,
    fun w hw => by show R.D.J w ⊓ J' w = _; rw [hm w hw, hok.ok.mx w hw, UnitaryFormTowers.maximalCompact_eq_integralGL₃], fun k hkm => ?_⟩
  · rw [Subgroup.coe_inf]
    exact (hok.ok.op w).1.inter (hJ'.1 w).1
  · refine (Finset.finite_toSet (R.D.Y ∪ R.D.Z)).subset fun w hw => ?_
    by_contra h
    exact hw (hm w fun h' => h (Finset.mem_coe.2 h'))
  · have hmem := fun w => Subgroup.mem_inf.1 (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hkm w))
    have h : k ∈ R.Y.L.K := by
      rw [R.Y.hK]
      exact Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 (hmem w).1
    exact ⟨h, hk ⟨k, h⟩ (Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 (hmem w).2)⟩

theorem openOff (R : UnitaryCohomologyData F E q N m) (hok : R.Ok) : OpenOff R.Y.L R.B := by
  obtain ⟨J'', h1, h2, -, h5⟩ := exists_J R hok
  refine ⟨?_, J'', h1, fun w hw => h2 w fun h => hw (hok.sub.1 h), h5⟩
  rw [R.Y.hK]
  intro x hx
  exact Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2
    (J_le hok.ok w (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hx w)))

theorem fin_index (R : UnitaryCohomologyData F E q N m) (hok : R.Ok) : R.Y.L.χ.ker.FiniteIndex := by
  obtain ⟨J'', h1, -, h4, h5⟩ := exists_J R hok
  have hJ0 : ∀ y ∈ R.Y.L.K, ∀ w, unitaryComponent w y ∈ R.D.J w := fun y hy w => by
    rw [R.Y.hK] at hy
    exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hy w)
  have hJ : ∀ (x : R.Y.L.K) w, unitaryComponent w x.1 ∈ R.D.J w := fun x w => hJ0 _ x.2 w
  let f : ∀ w : Pl F, R.Y.L.K →* SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w =>
    ((unitaryComponent w).comp R.Y.L.K.subtype).codRestrict _ fun x => J_le hok.ok w (hJ x w)
  let P : Pl F → Subgroup R.Y.L.K := fun w => ((J'' w).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin 4))).comap (f w)
  have hP : ∀ w, (P w).FiniteIndex := fun w => by
    have a1 := finiteIndex_subgroupOf_integralGL_of_isOpen (J'' w) (h1.1 w).1
    have a2 : ((J'' w).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin 4))).IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_top_iff.2 a1
    have a3 : ((J'' w).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin 4))).IsFiniteRelIndex (f w).range :=
      Subgroup.isFiniteRelIndex_of_le_right (L := ⊤) _ le_top
    exact ⟨by rw [Subgroup.index_comap]; exact Subgroup.relIndex_ne_zero⟩
  have hi := Subgroup.finiteIndex_iInf' (s := R.D.Y ∪ R.D.Z) (f := P) fun w _ => hP w
  refine Subgroup.finiteIndex_of_le (H := ⨅ w ∈ R.D.Y ∪ R.D.Z, P w) fun x hx => ?_
  have hmem : x.1 ∈ unitaryProductLevel₃ J'' := Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
  · obtain ⟨h, e⟩ := h5 _ hmem
    exact MonoidHom.mem_ker.2 e
  · by_cases hw : w ∈ R.D.Y ∪ R.D.Z
    · have : x ∈ P w := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hx w) hw
      exact this
    · rw [h4 w hw]
      exact hJ x w

theorem lev22 (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ) (hok : R.Ok) : ProductLevelTwoTwo (R.Y.L.mapCharacterComplex σ) (R.D.Y ∪ R.D.Z) := by
  have hmx : ∀ w ∉ R.D.Y ∪ R.D.Z, R.D.J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w hw => by rw [hok.ok.mx w hw, UnitaryFormTowers.maximalCompact_eq_integralGL₃]
  refine ⟨⟨R.D.J, ⟨fun w => ⟨(hok.ok.op w).1, J_le hok.ok w⟩, ?_⟩, R.Y.hK, hmx⟩, ?_, fun w hw => ?_⟩
  · refine (Finset.finite_toSet (R.D.Y ∪ R.D.Z)).subset fun w hw => ?_
    by_contra h
    exact hw (hmx w fun h' => h (Finset.mem_coe.2 h'))
  · obtain ⟨J', a, b, c⟩ := hok.ker
    refine ⟨J', a, b, fun x hx => ?_⟩
    have := c x hx
    show Units.map _ (R.Y.L.χ x) = 1
    rw [this, map_one]
  · rcases Finset.mem_union.1 hw with m | m
    · exact ⟨(hok.ok.cj.1 _ m).2.1, Finset.mem_union_left _ (hok.ok.cj.1 _ m).1⟩
    · exact ⟨(hok.ok.cj.2 _ m).2, Finset.mem_union_right _ (hok.ok.cj.2 _ m).1⟩

theorem sphOp (hs : LocStr) (hc : LocComm) (hg : LocGlob) (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ)
    (aσ : (R.Y.L.mapCharacterComplex σ).Act (MvPolynomial R.D.I ℂ)) (hok : R.Ok) (hC : R.IsComplexSystem σ aσ) (x : R.D.I) (hx : x.1.1 ∉ R.D.Y) :
    SphOp aσ x.1.1 x.1.2 (X x) := by
  obtain ⟨h1, hne, h3, h4⟩ := hok.ok.idx x.1 x.2
  have hw : x.1.1 ∉ R.D.Y ∪ R.D.Z := fun h => (Finset.mem_union.1 h).elim hx h1
  have hw' := not_yz hok.ok hw
  have hJ := hok.ok.mx _ hw
  have hJ' := hok.ok.mx _ hw'
  have hl := hok.ok.loc _ hne
  refine ⟨hne, h4, R.D.j x.1.1, hl, ?_⟩
  have hKK : (R.Y.L.mapCharacterComplex σ).K = unitaryProductLevel₃ R.D.J := R.Y.hK
  have hK : ((R.Y.L.mapCharacterComplex σ).res (R.D.j x.1.1)).K = Kx _ 4 := by
    ext z
    show R.D.j x.1.1 z ∈ R.Y.L.K ↔ _
    rw [R.Y.hK]
    constructor
    · intro h
      have := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h x.1.1)
      rw [hl.self, hJ] at this
      exact this
    · intro h
      exact j_mem hs hok.ok _ hne hJ' (hJ ▸ h)
  have hχ : ((R.Y.L.mapCharacterComplex σ).res (R.D.j x.1.1)).χ = 1 := by
    ext k
    show σ (R.Y.L.χ ⟨R.D.j x.1.1 k.1, k.2⟩ : Aco E q N m) = 1
    rw [chi_one R _ hl hw hw' k.1 k.2, map_one]
  have hdec : ∀ y ∈ (R.Y.L.mapCharacterComplex σ).K, ∃ k, R.D.j x.1.1 k ∈ (R.Y.L.mapCharacterComplex σ).K ∧
      ∀ h, Commute (y * (R.D.j x.1.1 k)⁻¹) (R.D.j x.1.1 h) := by
    rw [hKK]
    exact dec hs hok.ok _ hne hJ'
  obtain ⟨g1, fin⟩ := glue (R.Y.L.mapCharacterComplex σ) _ hc hg hK hχ hdec (R.D.ϖ x.1.1) (hok.ok.unif _) x.1.2
  rw [← hJ] at g1 fin
  have hop := map_ideal R.Y.L σ (R.Y.hop x)
  rw [map_sub, mapRingHom_hecke] at hop
  have hCx := hC (X x)
  rw [MvPolynomial.map_X] at hCx
  have := add_mem (add_mem hCx hop) g1
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this
end LocallySymmetricDeRham.HeckeCosetsAndCyclicCharacters
namespace LocallySymmetricDeRham
theorem runC_holds : ComplexSystemsSatisfyHypotheses := by
  intro hA hs hc hg _ l _ F _ _ E q N m R σ hok
  obtain ⟨b, hb⟩ := HeckeCosetsAndCyclicCharacters.exists_act hA R.Y.L σ R.Y.a
  exact ⟨⟨b, HeckeCosetsAndCyclicCharacters.isC R.Y.L σ R.Y.a b hb⟩, HeckeCosetsAndCyclicCharacters.lev22 R σ hok, HeckeCosetsAndCyclicCharacters.typeAt hs R σ hok, HeckeCosetsAndCyclicCharacters.openOff R hok,
    HeckeCosetsAndCyclicCharacters.fin_index R hok, fun aσ hC x hx => HeckeCosetsAndCyclicCharacters.sphOp hs hc hg R σ aσ hok hC x hx⟩
end LocallySymmetricDeRham
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.HeckePolynomialEquality

theorem del_val {F : Fld} [NumberField F] (w : Pl F) {j : ℕ} (h1 : 1 ≤ j) (h4 : j ≤ 4) :
    (SymplecticTransfer.qv w) ^ (j * (j - 1) / 2) * SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 4 j)) = ((SymplecticTransfer.qv w) ^ (3 / 2 : ℝ)) ^ j := by
  have q0 : 0 < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  interval_cases j
  all_goals
    simp only [SymplecticTransfer.δnh, Fin.prod_univ_four, LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, Finset.mem_filter, Finset.mem_univ, true_and]
    norm_num
    try simp only [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
    try norm_num
    try ring

theorem hp_eq {F : Fld} [NumberField F] (w : Pl F) (s : Multiset ℂ) (hc : Multiset.card s = 4) (t : ℕ → ℂ) (t0 : t 0 = 1)
    (ht : ∀ i, 1 ≤ i → i ≤ 4 → t i = (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 4 i)) : ℂ) * s.esymm i) :
    UnitaryTraceFormula.NormalizedHeckePolynomial 4 w s = UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) t := by
  have q0 : 0 < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  have hq : ((LocalGlobalTorsion.qw w : ℕ) : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) := by simp [SymplecticTransfer.qv, LocalGlobalTorsion.qw]
  set c : ℂ := (SymplecticTransfer.qv w : ℂ) ^ ((((4 : ℕ) : ℂ) - 1) / 2) with hcdef
  have hcr : c = (((SymplecticTransfer.qv w) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hcdef, Complex.ofReal_cpow q0.le]
    norm_num
  have e1 : UnitaryTraceFormula.NormalizedHeckePolynomial 4 w s = ((s.map (c * ·)).map fun a => X - C a).prod := by
    rw [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]; rfl
  rw [e1, Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.card_map, hc, UnitarySimilitudeShimura.hpoly]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj4 : j ≤ 4 := by simpa [Nat.lt_succ_iff] using hj
  rw [TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.esymm_map_mul, ← C_mul_X_pow_eq_monomial]
  have key : c ^ j * s.esymm j = ((LocalGlobalTorsion.qw w : ℕ) : ℂ) ^ (j * (j - 1) / 2) * t j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [t0, Multiset.esymm]
    · rw [ht j h hj4, hq, ← mul_assoc, hcr]
      congr 1
      exact_mod_cast (del_val w h hj4).symm
  rw [key]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

end ModularityOverCMFields.HeckePolynomialEquality
namespace ArithmeticGroupCohomology
theorem heckePolynomial_sat_eq_hpoly_of_eigenvalues (G : BaseChangeAndInduction.Glob) (F : Fld) [NumberField F] (Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)) (w : Pl F) (ϖ : (Fv w)ˣ) (y : (Pi.loc w).Y)
  (t : ℕ → ℂ) : TameTaylorWilesSystems.Unif ϖ → (Pi.loc w).Sph → y ≠ 0 → y ∈ TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.Kx w 4) 1 → t 0 = 1 →
  (∀ i, 1 ≤ i → i ≤ 4 → TameTaylorWilesSystems.hkR (Pi.loc w).π (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.Kx w 4) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) y = t i • y) →
  UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat (Pi.loc w)) = UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) t := by
  intro hϖ hs hy0 hy t0 ht
  have hg := (G F 4 Pi w (by norm_num)).1
  obtain ⟨α, -, e⟩ := TameTaylorWilesSystems.sat_spec hg hs
  refine ModularityOverCMFields.HeckePolynomialEquality.hp_eq w _ (by rw [e]; simp [AutomorphicRepresentationsGL.ms]) t t0 fun i h1 h4 => ?_
  have a := TameTaylorWilesSystems.spherical_hecke_eq_esymm_satake hg hs hϖ h4 hy
  rw [ht i h1 h4] at a
  exact smul_left_injective ℂ hy0 a

theorem satakeHeckePolynomial_of_glob (G : BaseChangeAndInduction.Glob) : SatakeHeckePolynomialGL4 := fun F _ Pi w ϖ y t => heckePolynomial_sat_eq_hpoly_of_eigenvalues G F Pi w ϖ y t
end ArithmeticGroupCohomology
end
end
section
namespace LocallySymmetricDeRham
theorem midU2_of4 (G : BaseChangeAndInduction.Glob) (hL : ArithmeticGroupCohomology.LocComm) (h6 : ArithmeticGroupCohomology.FlatCoefficientCohomologyFiniteness) (hB : ArithmeticGroupCohomology.UnitaryCohomologyBaseChange) (hC : Chr) (hN : ArithmeticGroupCohomology.NoLowU) : ArithmeticGroupCohomology.SiegelMiddleDegreeResidue :=
  ArithmeticGroupCohomology.middleDegreeUnitary2_of h6 hB hC (ArithmeticGroupCohomology.satakeHeckePolynomial_of_glob G) ArithmeticGroupCohomology.cloAlg ArithmeticGroupCohomology.subQTor hN (chrForm_of ArithmeticGroupCohomology.locStr) ptAlg_holds eigC_holds redC_holds runC_holds
    coeffRingLocalFreeReduced_holds ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locStr hL ArithmeticGroupCohomology.locGlob (ArithmeticGroupCohomology.unitarySystemExists_of_local ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locGlob hL ArithmeticGroupCohomology.locStr) ArithmeticGroupCohomology.neatLevelUnitary₂
end LocallySymmetricDeRham
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.GoodDiagonalElements
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {S : Type} [CommRing S]

structure Good (Lv : Level S (UUa F)) (w : Pl F) (j : TameTaylorWilesSystems.Gv w 4 →* UUa F) : Prop where
  loc : IsUnitaryLocalEmbedding w j
  spl : cP (E := F) w ≠ w
  K : (Lv.res j).K = TameTaylorWilesSystems.Kx w 4
  ch : (Lv.res j).χ = 1
  fac : ∀ x ∈ Lv.K, ∃ k, j k ∈ Lv.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h)

def IsDiagonalElement₄ {w : Pl F} (δ : TameTaylorWilesSystems.Gv w 4) : Prop := ∀ a b, a ≠ b → δ.val a b = 0

abbrev md (S : Type) [CommRing S] {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) : MonoidAlgebra S H →+* MonoidAlgebra S 𝒢 :=
  MonoidAlgebra.mapDomainRingHom S j

variable {Lv : Level S (UUa F)} {w : Pl F} {j : TameTaylorWilesSystems.Gv w 4 →* UUa F}

theorem Good.lv (G : Good Lv w j) : IsLocLev (Lv.res j) (fun _ _ => (1 : S)) := Or.inl ⟨G.K, G.ch⟩
theorem Good.dom (G : Good Lv w j) {δ : TameTaylorWilesSystems.Gv w 4} (h : IsDiagonalElement₄ δ) : IsDom (Lv.res j) δ := ⟨h, Or.inl G.K⟩
theorem Good.hk (hG : LocGlob) (G : Good Lv w j) (δ : TameTaylorWilesSystems.Gv w 4) :
    Lv.hk j (TameTaylorWilesSystems.Kx w 4) δ = md S j ((Lv.res j).hk (MonoidHom.id _) (TameTaylorWilesSystems.Kx w 4) δ) := by
  have := (hG S _ _ Lv j G.fac).2.2 δ
  rwa [G.K] at this
theorem Good.ideal (hG : LocGlob) (G : Good Lv w j) {t} (h : t ∈ (Lv.res j).ideal) : md S j t ∈ Lv.ideal :=
  (hG S _ _ Lv j G.fac).1 t h
theorem Good.lmem (hC : LocComm) (G : Good Lv w j) {δ : TameTaylorWilesSystems.Gv w 4} (h : IsDiagonalElement₄ δ) :
    (Lv.res j).hk (MonoidHom.id _) (TameTaylorWilesSystems.Kx w 4) δ ∈ (Lv.res j).hecke := by
  have := (hC F w 4 S _ _ G.lv δ δ (G.dom h) (G.dom h)).2.1
  rwa [G.K] at this
theorem Good.mem (hG : LocGlob) (hC : LocComm) (G : Good Lv w j) {δ : TameTaylorWilesSystems.Gv w 4} (h : IsDiagonalElement₄ δ) :
    Lv.hk j (TameTaylorWilesSystems.Kx w 4) δ ∈ Lv.hecke := by
  rw [G.hk hG]
  exact (hG S _ _ Lv j G.fac).2.1 _ (G.lmem hC h)
theorem Good.comm (hG : LocGlob) (hC : LocComm) (G : Good Lv w j) {δ δ' : TameTaylorWilesSystems.Gv w 4} (h : IsDiagonalElement₄ δ) (h' : IsDiagonalElement₄ δ') :
    Lv.hk j (TameTaylorWilesSystems.Kx w 4) δ * Lv.hk j (TameTaylorWilesSystems.Kx w 4) δ' - Lv.hk j (TameTaylorWilesSystems.Kx w 4) δ' * Lv.hk j (TameTaylorWilesSystems.Kx w 4) δ ∈ Lv.ideal := by
  rw [G.hk hG, G.hk hG, ← map_mul, ← map_mul, ← map_sub]
  refine G.ideal hG ?_
  have := (hC F w 4 S _ _ G.lv δ δ' (G.dom h) (G.dom h')).2.2.1
  rwa [G.K] at this

theorem mem_cap {H : Type} [Group H] {U V : Subgroup H} {g : H} {c : U} : c ∈ TameTaylorWilesSystems.cap U V g ↔ g⁻¹ * c * g ∈ V := by
  unfold TameTaylorWilesSystems.cap
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    have : (y : H) = g⁻¹ * c * g := by
      rw [← e]; simp [MulAut.conj_apply]; group
    exact this ▸ hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply]; group⟩

theorem orbit_fin {H : Type} [Group H] (K : Subgroup H) (δ : H) [Finite (K ⧸ TameTaylorWilesSystems.cap K K δ)] :
    (MulAction.orbit K (δ : H ⧸ K)).Finite := by
  refine (Set.finite_range fun q : K ⧸ TameTaylorWilesSystems.cap K K δ => (q.out : K) • (δ : H ⧸ K)).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨(k : K ⧸ TameTaylorWilesSystems.cap K K δ), ?_⟩
  have h : (Quotient.out (QuotientGroup.mk k : K ⧸ TameTaylorWilesSystems.cap K K δ))⁻¹ * k ∈ TameTaylorWilesSystems.cap K K δ :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have h2 := mem_cap.1 h
  show (QuotientGroup.mk ((Quotient.out (QuotientGroup.mk k : K ⧸ TameTaylorWilesSystems.cap K K δ) : K).1 * δ) : H ⧸ K) = QuotientGroup.mk (k.1 * δ)
  refine QuotientGroup.eq.2 ?_
  convert h2 using 1
  simp [mul_assoc]

theorem doubleCoset_eq_mapDomain {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) (K : Subgroup H) (δ : H) [Finite (K ⧸ TameTaylorWilesSystems.cap K K δ)] :
    dbl S j K δ = md S j (dbl S (MonoidHom.id H) K δ) := by
  exact (MiddleDegreeVanishing.IdealConjugateAction.dbl_map (S := S) j (MonoidHom.id H) K δ (orbit_fin K δ)).symm

theorem tk_four_eq_diS (w : Pl F) (k : ℕ) : UnitaryTraceFormula.tk w 4 k = TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS 4 k) := by
  apply Units.ext
  show diagonal _ = diagonal _
  congr 1
  funext i
  simp [TameTaylorWilesSystems.firstS]

theorem isDiagonalElement_diagonalPowerOnSet (ϖ : (Fv w)ˣ) (s : Finset (Fin 4)) : IsDiagonalElement₄ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s) := fun a b h => by
  show (diagonal _ : Matrix (Fin 4) (Fin 4) (Fv w)) a b = 0
  exact diagonal_apply_ne _ h


theorem good_of (hP : MiddleDegreeVanishing.ProdAt j (TameTaylorWilesSystems.Kx w 4) Lv.K) (hl : IsUnitaryLocalEmbedding w j) (hs : cP (E := F) w ≠ w)
    (hχ : ∀ g (h : j g ∈ Lv.K), Lv.χ ⟨j g, h⟩ = 1) : Good Lv w j where
  loc := hl
  spl := hs
  K := Subgroup.ext fun h => hP.1 h
  ch := MonoidHom.ext fun k => hχ k.1 k.2
  fac := fun x hx => by
    obtain ⟨k, hk, hc⟩ := hP.2 x hx
    exact ⟨k, (hP.1 k).2 hk, hc⟩

theorem Good.chi (G : Good Lv w j) {u : TameTaylorWilesSystems.Gv w 4} (hu : u ∈ TameTaylorWilesSystems.Kx w 4) : (Lv.res j).chi u = 1 := by
  have h : u ∈ (Lv.res j).K := G.K ▸ hu
  unfold Level.chi
  rw [dif_pos h, G.ch]
  simp

theorem Good.dbl (hG : LocGlob) (hC : LocComm) (G : Good Lv w j) {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (k : ℕ) :
    Lv.hk j (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 k)) - ArithmeticGroupCohomology.dbl S j (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (UnitaryTraceFormula.tk w 4 k) ∈ Lv.ideal := by
  set δ := TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 k) with hδ
  set δ₁ := TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS 4 k) with hδ₁
  have hu : δ₁⁻¹ * δ ∈ TameTaylorWilesSystems.Kx w 4 := LocallySymmetricDeRham.HeckeIwahoriComparison.unif_quot hϖ (LocallySymmetricDeRham.HeckeIwahoriComparison.unif_unif w) (fun _ => 0) _
  have dgu : IsDiagonalElement₄ (δ₁⁻¹ * δ) := fun a b h => by
    show (diagonal _ * diagonal _ : Matrix (Fin 4) (Fin 4) (Fv w)) a b = 0
    rw [diagonal_mul_diagonal]
    exact diagonal_apply_ne _ h
  have c := hC F w 4 S _ _ G.lv δ₁ (δ₁⁻¹ * δ) (G.dom (isDiagonalElement_diagonalPowerOnSet _ _)) (G.dom dgu)
  have c4 := c.2.2.2.1 (G.K ▸ hu)
  have c6 := c.2.2.2.2.2 G.K G.ch
  have cf := c.1
  rw [G.K] at c4 c6 cf
  rw [G.chi hu, one_smul, mul_inv_cancel_left] at c4
  rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃, tk_four_eq_diS, ← hδ₁]
  rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at c6
  have hf : Finite (TameTaylorWilesSystems.Kx w 4 ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.Kx w 4) δ₁) := cf
  rw [G.hk hG, doubleCoset_eq_mapDomain, ← map_sub]
  refine G.ideal hG ?_
  have := add_mem c4 c6
  simpa using this

end LocallySymmetricDeRham.GoodDiagonalElements
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology ArithmeticGroupCohomology.ShrunkenLevelCoefficientChange LocallySymmetricDeRham.GoodDiagonalElements
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.LevelRestrictionIndex
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {S : Type} [CommRing S]

theorem lev_eq {H : Type} [Group H] {L : Level S H} {K : Subgroup H} (h : L.K = K) (hc : L.χ = 1) : L = Level.triv S K := by
  cases L with
  | mk K₀ χ =>
    simp only at h hc
    subst h
    rw [hc]
    rfl

variable {Lv : Level S (UUa F)} {w : Pl F} {j : TameTaylorWilesSystems.Gv w 4 →* UUa F}

theorem res_eq (G : Good Lv w j) : Lv.res j = Level.triv S (TameTaylorWilesSystems.Kx w 4) := lev_eq G.K G.ch
theorem hkY (hG : LocGlob) (G : Good Lv w j) (δ : TameTaylorWilesSystems.Gv w 4) :
    Lv.hk j (TameTaylorWilesSystems.Kx w 4) δ = MonoidAlgebra.mapDomain j (LocalSphericalOperator S w δ) := by
  rw [G.hk hG, res_eq G]
  rfl
theorem mapDomain_mem_level_ideal (hG : LocGlob) (G : Good Lv w j) {t} (h : t ∈ (Level.triv S (TameTaylorWilesSystems.Kx w 4)).ideal) :
    MonoidAlgebra.mapDomain j t ∈ Lv.ideal :=
  G.ideal hG (by rw [res_eq G]; exact h)

theorem conj [Nontrivial S] (hG : LocGlob) (hC : LocComm) (G : Good Lv w j) {j' : TameTaylorWilesSystems.Gv (cP w) 4 →* UUa F}
    (G' : Good Lv (cP w) j') (ϖ : (Fv w)ˣ) (s : Finset (Fin 4)) (δ' : TameTaylorWilesSystems.Gv (cP w) 4)
    (h' : ∀ a b, a ≠ b → δ'.val a b = 0) :
    Lv.hk j (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s) * Lv.hk j' (TameTaylorWilesSystems.Kx (cP w) 4) δ' -
      Lv.hk j' (TameTaylorWilesSystems.Kx (cP w) 4) δ' * Lv.hk j (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s) ∈ Lv.ideal := by
  set δ := TameTaylorWilesSystems.diagonalPowerOnSet ϖ s with hδ
  have hj := G.loc
  have hj' := G'.loc
  have hP : MiddleDegreeVanishing.ProdAt j (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) := prodAt_unitaryProductLevel rfl rfl hj
  have hP' : MiddleDegreeVanishing.ProdAt j' (TameTaylorWilesSystems.Kx (cP w) 4) (unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) := prodAt_unitaryProductLevel rfl rfl hj'
  rw [hkY hG G, hkY hG G']
  have ej : MonoidAlgebra.mapDomain j (LocalSphericalOperator S w δ) = MonoidAlgebra.mapDomain j' (MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) (LocalSphericalOperator S w δ)) := by
    have := MiddleDegreeVanishing.IdealConjugateAction.mapDomain_comp (S := S) (conjugatePlaceComponent₂ j) j' (LocalSphericalOperator S w δ)
    rw [← this]
    congr 1
    funext g
    exact (tau_glob hj hj' g).symm
  rw [ej]
  set Z := MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) (LocalSphericalOperator S w δ) with hZ
  have hi := Y_tau (S := S) hj hj' hP hP' δ
  obtain ⟨c1, c2⟩ := loc (S := S) hC (cP w) (δ := conjugatePlaceComponent₂ j δ) (δ' := δ') (tau_diag hj ϖ s) h'
  obtain ⟨c3, -⟩ := loc (S := S) hC (cP w) (δ := δ') (δ' := δ') h' h'
  set Y := LocalSphericalOperator S (cP w) δ' with hY
  set Y₂ := LocalSphericalOperator S (cP w) (conjugatePlaceComponent₂ j δ) with hY₂
  have key : Z * Y - Y * Z ∈ (Level.triv S (TameTaylorWilesSystems.Kx (cP w) 4)).ideal := by
    have e : Z * Y - Y * Z = (Z - Y₂) * Y + (Y₂ * Y - Y * Y₂) - Y * (Z - Y₂) := by noncomm_ring
    rw [e]
    exact sub_mem (add_mem (c3 _ hi) c2) (Ideal.mul_mem_left _ _ hi)
  have := mapDomain_mem_level_ideal hG G' key
  rw [← mapDomainRingHom_apply_eq, map_sub, map_mul, map_mul, mapDomainRingHom_apply_eq, mapDomainRingHom_apply_eq] at this
  exact this

structure Fam (Lv : Level S (UUa F)) (V : Finset (Pl F)) (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F) : Prop where
  cl : ∀ w, w ∉ V → cP (E := F) w ∉ V
  gd : ∀ w, w ∉ V → cP (E := F) w ≠ w → Good Lv w (j w)

abbrev HeckeVariableIndex (V : Finset (Pl F)) : Type := {x : Pl F × ℕ // x.1 ∉ V ∧ cP (E := F) x.1 ≠ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 4}

def oo (Lv : Level S (UUa F)) (V : Finset (Pl F)) (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F) (ϖ : ∀ w : Pl F, (Fv w)ˣ) :
    Option (HeckeVariableIndex V) → MonoidAlgebra S (UUa F)
  | none => 1
  | some x => Lv.hk (j x.1.1) (TameTaylorWilesSystems.Kx x.1.1 4) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ x.1.1) (TameTaylorWilesSystems.firstS 4 x.1.2))

variable {V : Finset (Pl F)} {jj : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F}

theorem Fam.act [Nontrivial S] (hA : ActMk) (hG : LocGlob) (hC : LocComm) (Fm : Fam Lv V jj) (ϖ : ∀ w : Pl F, (Fv w)ˣ) :
    ∃ a : Lv.Act (MvPolynomial (Option (HeckeVariableIndex V)) S), ∀ i, a.op (X i) = oo Lv V jj ϖ i := by
  have h1 : ∀ i, oo Lv V jj ϖ i ∈ Lv.hecke := fun i => by
    cases i with
    | none => exact Lv.hecke.one_mem
    | some x => exact (Fm.gd _ x.2.1 x.2.2.1).mem hG hC (isDiagonalElement_diagonalPowerOnSet _ _)
  suffices h2 : ∀ i i', oo Lv V jj ϖ i * oo Lv V jj ϖ i' - oo Lv V jj ϖ i' * oo Lv V jj ϖ i ∈ Lv.ideal by
    obtain ⟨a, -, h⟩ := (hA S _ _ Lv).1 (oo Lv V jj ϖ) h1 h2
    exact ⟨a, h⟩
  intro i i'
  · cases i with
    | none => simp [oo]
    | some x =>
      cases i' with
      | none => simp [oo]
      | some y =>
        obtain ⟨⟨u, i⟩, h1, h2, -, -⟩ := x
        obtain ⟨⟨u', i'⟩, h1', h2', -, -⟩ := y
        simp only at h1 h2 h1' h2'
        simp only [oo]
        by_cases e : u' = u
        · subst e
          exact (Fm.gd _ h1 h2).comm hG hC (isDiagonalElement_diagonalPowerOnSet _ _) (isDiagonalElement_diagonalPowerOnSet _ _)
        by_cases e' : u' = cP u
        · subst e'
          exact conj hG hC (Fm.gd _ h1 h2) (Fm.gd _ h1' h2') _ _ _ (diagonalPowerOnSet_apply_of_ne _ _)
        · rw [hkY hG (Fm.gd _ h1 h2), hkY hG (Fm.gd _ h1' h2'),
            mapDomain_mul_comm₃ (ModularityOverCMFields.LocalComponentsOrbitFinite.comm_loc u u' (jj u) (jj u') (Fm.gd _ h1 h2).loc (Fm.gd _ h1' h2').loc e e'), sub_self]
          exact zero_mem _

end LocallySymmetricDeRham.LevelRestrictionIndex
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology ArithmeticGroupCohomology.ShrunkenLevelCoefficientChange LocallySymmetricDeRham.GoodDiagonalElements LocallySymmetricDeRham.LevelRestrictionIndex
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.NeatLevelShrinking
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}

def shrinkLevelAtPlace {S : Type} [CommRing S] (L : Level S (UUa F)) (v : Pl F) : Level S (UUa F) :=
  ⟨L.K ⊓ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1).comap (unitaryComponent v), L.χ.comp (Subgroup.inclusion inf_le_left)⟩

theorem mem_prodUU₂ {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))} {g : UUa F} : g ∈ unitaryProductLevel₃ J ↔ ∀ u, unitaryComponent u g ∈ J u := by
  simp [unitaryProductLevel₃, Subgroup.mem_iInf]

theorem shrinkLevelAtPlace_eq_prodUU {S : Type} [CommRing S] {L : Level S (UUa F)} (v : Pl F) {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))}
    (h : L.K = unitaryProductLevel₃ J) : (shrinkLevelAtPlace L v).K = unitaryProductLevel₃ (Function.update J v (J v ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1)) := by
  ext x
  show x ∈ L.K ⊓ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1).comap (unitaryComponent v) ↔ _
  rw [Subgroup.mem_inf, h, mem_prodUU₂, mem_prodUU₂, Subgroup.mem_comap]
  constructor
  · rintro ⟨h1, h2⟩ u
    by_cases e : u = v
    · subst e
      rw [Function.update_self]
      exact ⟨h1 u, h2⟩
    · rw [Function.update_of_ne e]
      exact h1 u
  · intro h1
    have hv := h1 v
    rw [Function.update_self] at hv
    refine ⟨fun u => ?_, hv.2⟩
    by_cases e : u = v
    · subst e
      exact hv.1
    · have := h1 u
      rwa [Function.update_of_ne e] at this

def ExcludedPlaces (R : UnitaryCohomologyData F E q N m) (v : Pl F) : Finset (Pl F) := R.B ∪ {v, cP (E := F) v}

theorem notMem_excludedPlaces_iff {R : UnitaryCohomologyData F E q N m} {v w : Pl F} : w ∉ ExcludedPlaces R v ↔ w ∉ R.B ∧ w ≠ v ∧ w ≠ cP (E := F) v := by
  simp [ExcludedPlaces]
  tauto

theorem conjPlace_of_notMem_excludedPlaces {R : UnitaryCohomologyData F E q N m} (h : R.Ok) {v w : Pl F} (hw : w ∉ ExcludedPlaces R v) : cP (E := F) w ∉ ExcludedPlaces R v := by
  obtain ⟨h1, h2, h3⟩ := notMem_excludedPlaces_iff.1 hw
  refine notMem_excludedPlaces_iff.2 ⟨fun hb => h1 ?_, fun e => h3 ?_, fun e => h2 ?_⟩
  · have := h.sub.2.2 _ hb
    rwa [UnitaryLift.conjPlace_conjPlace₆] at this
  · rw [← e, UnitaryLift.conjPlace_conjPlace₆]
  · have := congrArg (cP (E := F)) e
    rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this

theorem chi_one {R : UnitaryCohomologyData F E q N m} (h : R.Ok) {w : Pl F} (hw : w ∉ R.B) (hc : cP (E := F) w ∉ R.B)
    (hl : IsUnitaryLocalEmbedding w (R.D.j w)) (g : TameTaylorWilesSystems.Gv w 4) (k : R.Y.L.K) (hk : k.1 = R.D.j w g) : R.Y.L.χ k = 1 := by
  apply Units.ext
  rw [R.Y.hχ k]
  have h1 := R.Y.hχ 1
  rw [map_one, Units.val_one] at h1
  rw [Units.val_one, h1]
  refine Finset.prod_congr rfl fun u hu => ?_
  have hb := h.sub.1 hu
  rw [hk, hl.other g u (fun e => hw (e ▸ hb)) (fun e => hc (e ▸ hb))]
  simp

theorem fam (R : UnitaryCohomologyData F E q N m) (h : R.Ok) (v : Pl F) : Fam (shrinkLevelAtPlace R.Y.L v) (ExcludedPlaces R v) R.D.j where
  cl := fun w hw => conjPlace_of_notMem_excludedPlaces h hw
  gd := fun w hw hs => by
    obtain ⟨h1, h2, h3⟩ := notMem_excludedPlaces_iff.1 hw
    obtain ⟨c1, c2, c3⟩ := notMem_excludedPlaces_iff.1 (conjPlace_of_notMem_excludedPlaces h hw)
    have hl := h.ok.loc w hs
    have mx : ∀ u, u ∉ R.B → R.D.J u = SymplecticTransfer.IntegralGLSubgroup u (Fin 4) := fun u hu =>
      (h.ok.mx u fun e => hu (h.sub.1 e)).trans TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃
    have hP : MiddleDegreeVanishing.ProdAt (R.D.j w) (TameTaylorWilesSystems.Kx w 4) (shrinkLevelAtPlace R.Y.L v).K := by
      rw [shrinkLevelAtPlace_eq_prodUU v R.Y.hK]
      exact prodAt_unitaryProductLevel (by rw [Function.update_of_ne h2, mx w h1]) (by rw [Function.update_of_ne c2, mx _ c1]) hl
    exact good_of hP hl hs fun g hg => chi_one h h1 c1 hl g _ rfl

theorem principalCongruenceSubgroupGL_le₃ (v : Pl F) : SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin 4) 1 ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1 := fun g hg => Subgroup.subset_closure (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg)

theorem openOff_shrinkLevelAtPlace {R : UnitaryCohomologyData F E q N m} (v : Pl F) (hO : OpenOff R.Y.L R.B) : OpenOff (shrinkLevelAtPlace R.Y.L v) (ExcludedPlaces R v) := by
  obtain ⟨hle, J, ⟨hJ1, hJ2⟩, hoff, hk⟩ := hO
  refine ⟨le_trans inf_le_left hle, Function.update J v (J v ⊓ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin 4) 1), ⟨fun w => ?_, ?_⟩, fun w hw => ?_, fun k hk' => ?_⟩
  · by_cases e : w = v
    · subst e
      rw [Function.update_self]
      exact ⟨(hJ1 w).1.inter (SymplecticTransfer.principalCongruenceSubgroupGL_open 1), inf_le_left.trans (hJ1 w).2⟩
    · rw [Function.update_of_ne e]
      exact hJ1 w
  · refine (hJ2.insert v).subset fun w hw => ?_
    by_cases e : w = v
    · exact Or.inl e
    · refine Or.inr ?_
      simpa [Function.update_of_ne e] using hw
  · obtain ⟨h1, h2, -⟩ := notMem_excludedPlaces_iff.1 hw
    rw [Function.update_of_ne h2]
    exact hoff w h1
  · have m1 := mem_prodUU₂.1 hk'
    have m2 : k ∈ unitaryProductLevel₃ J := mem_prodUU₂.2 fun u => by
      have := m1 u
      by_cases e : u = v
      · subst e
        rw [Function.update_self] at this
        exact this.1
      · rwa [Function.update_of_ne e] at this
    obtain ⟨h, hχ⟩ := hk k m2
    have m3 := m1 v
    rw [Function.update_self] at m3
    exact ⟨⟨h, principalCongruenceSubgroupGL_le₃ v m3.2⟩, hχ⟩

theorem finiteIndex_ker_shrinkLevelAtPlace {S : Type} [CommRing S] {L : Level S (UUa F)} (v : Pl F) (h : L.χ.ker.FiniteIndex) : (shrinkLevelAtPlace L v).χ.ker.FiniteIndex := by
  show (L.χ.comp (Subgroup.inclusion inf_le_left)).ker.FiniteIndex
  rw [← MonoidHom.comap_ker]
  refine ⟨?_⟩
  rw [Subgroup.index_comap]
  exact (inferInstance : (L.χ.ker.subgroupOf (Subgroup.inclusion (inf_le_left : L.K ⊓ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1).comap (unitaryComponent v) ≤ L.K)).range).FiniteIndex).index_ne_zero

theorem neat_shr_of_lrg (hN : NeatLevelUnitary) (R : UnitaryCohomologyData F E q N m) (h : R.Ok) (v : Pl F) (h2 : l ≠ 2) {C₀ : ℕ} (hL : PolarisedDeformation.Lrg C₀ l F) :
    IsTorsionFreeLevel (unitaryRationalToAdelic F) (shrinkLevelAtPlace R.Y.L v).K := by
  have hw : (l : 𝓞 F) ∈ R.w₀.asIdeal := h.fs.2.2
  refine hN F _ R.w₀ l Fact.out h2 hw (TotallyRealModularity.StableLatticeIwasawa.absNorm_eq_and_notMem_sq_of_splitsCompletely hL.2 _ hw).2 fun k hk i j => ?_
  have hk1 : k ∈ R.Y.L.K := (Subgroup.mem_inf.1 hk).1
  rw [R.Y.hK] at hk1
  exact h.neat _ (Subgroup.mem_iInf.1 hk1 R.w₀) i j

end LocallySymmetricDeRham.NeatLevelShrinking
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology ArithmeticGroupCohomology.ShrunkenLevelCoefficientChange LocallySymmetricDeRham.GoodDiagonalElements LocallySymmetricDeRham.LevelRestrictionIndex LocallySymmetricDeRham.NeatLevelShrinking
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.VariableSubstitutionFiniteQuotients
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}

def iD {R : UnitaryCohomologyData F E q N m} (h : R.Ok) {v : Pl F} (x : HeckeVariableIndex (ExcludedPlaces R v)) : R.D.I :=
  ⟨x.1, h.full.1 x.1.1 (notMem_excludedPlaces_iff.1 x.2.1).1 x.2.2.1 x.1.2 x.2.2.2.1 x.2.2.2.2⟩

def gm {T : Type} [CommRing T] {R : UnitaryCohomologyData F E q N m} (h : R.Ok) {v : Pl F} (f : R.D.I → T) : Option (HeckeVariableIndex (ExcludedPlaces R v)) → T
  | none => 1
  | some x => f (iD h x)

def ev {R : UnitaryCohomologyData F E q N m} (h : R.Ok) (v : Pl F) : MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) (Aco E q N m) →ₐ[Aco E q N m] R.T :=
  aeval (gm h X)

def rr {R : UnitaryCohomologyData F E q N m} (h : R.Ok) (v : Pl F) : MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) (Aco E q N m) →+* kl l :=
  R.res.comp (ev h v : _ →+* R.T)

def yy (R : UnitaryCohomologyData F E q N m) (v : Pl F) (w : Pl F) (i : ℕ) : Option (HeckeVariableIndex (ExcludedPlaces R v)) :=
  if hx : w ∉ ExcludedPlaces R v ∧ cP (E := F) w ≠ w ∧ 1 ≤ i ∧ i ≤ 4 then some ⟨(w, i), hx⟩ else none

theorem residueHom_X {R : UnitaryCohomologyData F E q N m} (h : R.Ok) (v : Pl F) (i) : rr h v (X i) = R.res (gm h X i) := by
  simp [rr, ev]

theorem seq_eq {R : UnitaryCohomologyData F E q N m} (h : R.Ok) {v w : Pl F} (hw : w ∉ ExcludedPlaces R v) :
    systemSequenceOfVariables (yy R v w) (rr h v) = fun i => R.res (seqAt (D := R.D) X w i) := by
  funext i
  unfold systemSequenceOfVariables seqAt
  by_cases hi : 1 ≤ i ∧ i ≤ 4
  · rw [if_pos hi]
    by_cases hs : cP (E := F) w ≠ w
    · have hx : w ∉ ExcludedPlaces R v ∧ cP (E := F) w ≠ w ∧ 1 ≤ i ∧ i ≤ 4 := ⟨hw, hs, hi⟩
      have hm : (w, i) ∈ R.D.I := h.full.1 w (notMem_excludedPlaces_iff.1 hw).1 hs i hi.1 hi.2
      rw [residueHom_X, yy, dif_pos hx, dif_pos hm]
      rfl
    · have hm : (w, i) ∉ R.D.I := fun e => hs (h.ok.idx _ e).2.1
      have hx : ¬ (w ∉ ExcludedPlaces R v ∧ cP (E := F) w ≠ w ∧ 1 ≤ i ∧ i ≤ 4) := fun e => hs e.2.1
      rw [residueHom_X, yy, dif_neg hx, dif_neg hm]
      simp [gm]
  · have hm : (w, i) ∉ R.D.I := fun e => hi (h.ok.idx _ e).2.2
    rw [if_neg hi, dif_neg hm, map_one]

theorem hp_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n c : ℕ) (t : ℕ → A) :
    (UnitarySimilitudeShimura.hpoly n c t).map f = UnitarySimilitudeShimura.hpoly n c fun i => f (t i) := by
  simp [UnitarySimilitudeShimura.hpoly, Polynomial.map_sum]

theorem avoid (u : Pl F) {p : ℕ} (hp : p.Prime) (hn : p ∉ (Ideal.absNorm u.asIdeal).primeFactors) :
    (p : 𝓞 F) ∉ u.asIdeal := by
  intro hm
  have h0 : Ideal.absNorm u.asIdeal ≠ 0 := fun e => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have hd : ¬ p ∣ Ideal.absNorm u.asIdeal := fun e => hn (Nat.mem_primeFactors.2 ⟨hp, e, h0⟩)
  have hc := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
  obtain ⟨a, b, e⟩ := hc
  have e' : (a : 𝓞 F) * (p : 𝓞 F) + (b : 𝓞 F) * (Ideal.absNorm u.asIdeal : 𝓞 F) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 F) e
  have : (1 : 𝓞 F) ∈ u.asIdeal := e' ▸ add_mem (Ideal.mul_mem_left _ _ hm)
    (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _))
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem gen_at {R : UnitaryCohomologyData F E q N m} (h : R.Ok) (v : Pl F) : GenAt (ExcludedPlaces R v) (yy R v) (rr h v) := by
  intro B'
  obtain ⟨p, hp, hpB, hdec, hw⟩ := h.gen (B' ∪ (Ideal.absNorm v.asIdeal).primeFactors ∪
    (Ideal.absNorm (cP (E := F) v).asIdeal).primeFactors)
  simp only [Finset.mem_union, not_or] at hpB
  refine ⟨p, hp, hpB.1.1, hdec, fun w hwo => ?_⟩
  obtain ⟨hB, α, hα, polarization_condition⟩ := hw w hwo
  have hV : w ∉ ExcludedPlaces R v := notMem_excludedPlaces_iff.2 ⟨hB, fun e => avoid v hp hpB.1.2 (e ▸ hwo),
    fun e => avoid _ hp hpB.2 (e ▸ hwo)⟩
  refine ⟨hV, α, hα, ?_⟩
  rw [seq_eq h hV, ← polarization_condition, UnitaryCohomologyData.hp, hp_map]

theorem residueHom_C_algebraMap {R : UnitaryCohomologyData F E q N m} (h : R.Ok) (v : Pl F) (o : OE E) :
    rr h v (C (algebraMap _ (Aco E q N m) o)) = rs E o := by
  have e : ev h v (C (algebraMap _ (Aco E q N m) o)) = R.cS (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) o) := by
    simp [ev]
    rfl
  show R.res (ev h v _) = _
  rw [e, h.resS]
  congr 1
  exact (PolarisedDeformation.aug E q N).commutes o

theorem fin_quot {O A : Type} [CommRing O] [CommRing A] [Algebra O A] [Module.Finite O A] (c : O) [Finite (O ⧸ Ideal.span {c})] :
    Finite (A ⧸ Ideal.span {algebraMap O A c}) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O A
  refine Finite.of_surjective (α := Fin n → O ⧸ Ideal.span {c})
    (fun x => Ideal.Quotient.mk _ (f fun i => (x i).out)) fun y => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨u, rfl⟩ := hf a
  refine ⟨fun i => Ideal.Quotient.mk _ (u i), ?_⟩
  have hz : ∀ i, ∃ z, (Ideal.Quotient.mk (Ideal.span {c}) (u i)).out - u i = c * z := fun i => by
    have : (Ideal.Quotient.mk (Ideal.span {c}) (u i)).out - u i ∈ Ideal.span {c} := by
      rw [← Ideal.Quotient.eq]
      exact Quotient.out_eq _
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨z, by rw [← hz, mul_comm]⟩
  choose z hz using hz
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq, ← map_sub]
  have : ((fun i => (Ideal.Quotient.mk (Ideal.span {c}) (u i)).out) - u) = c • z := by
    funext i
    simpa using hz i
  rw [this, map_smul, Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem fin_unif (fd : FiniteDimensional ℚ_[l] E) : ∃ c : OE E, c ≠ 0 ∧ rs E c = 0 ∧ Finite (OE E ⧸ Ideal.span {c}) := by
  obtain ⟨π, h0, h1, h2⟩ := unif fd
  refine ⟨π, fun e => h0 (by rw [e]; rfl), residue_eq_zero_iff_norm_lt_one₃.2 h1, ?_⟩
  have := DerivedPatching.LiftingTheoremHelpers.fin_lam (E := E) fd 1
  rwa [pow_one, DerivedPatching.LiftingTheoremHelpers.lam_eq h1 h2] at this

end LocallySymmetricDeRham.VariableSubstitutionFiniteQuotients
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open CategoryTheory
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology ArithmeticGroupCohomology.ShrunkenLevelCoefficientChange LocallySymmetricDeRham.HeckeIdealActionMap LocallySymmetricDeRham.GoodDiagonalElements LocallySymmetricDeRham.LevelRestrictionIndex LocallySymmetricDeRham.NeatLevelShrinking LocallySymmetricDeRham.VariableSubstitutionFiniteQuotients
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.HeckeEigenvalueTransfer
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]

theorem dbl_mp {A H 𝒢 : Type} [CommRing A] [Group H] [Group 𝒢] (σ : A →+* ℂ) (j : H →* 𝒢) (K : Subgroup H) (δ : H)
    (hO : (MulAction.orbit K (δ : H ⧸ K)).Finite) : mp 𝒢 σ (dbl A j K δ) = dbl ℂ j K δ := by
  unfold dbl
  have := (mp 𝒢 σ).toAddMonoidHom.map_finsum_mem (fun h : H ⧸ K => MonoidAlgebra.single (j h.out) (1 : A)) hO
  refine this.trans (finsum_mem_congr rfl fun h _ => ?_)
  simp [MonoidAlgebra.mapRingHom_single]

theorem act_one {S 𝒢 Γ T N : Type} [CommRing S] [Group 𝒢] [Group Γ] [CommRing T] [Algebra S T] [AddCommGroup N] [Module S N]
    {L : Level S 𝒢} (a : L.Act T) (ι : Γ →* 𝒢) (n : ℕ) (t : T) (ht : a.op t = 1) (x : coh a N ι n) : t • x = x := by
  have h : ∀ y : (coef a N ι).V, (𝟙 (coef a N ι) : coef a N ι ⟶ coef a N ι).hom y = t • y := fun y => by
    show y = t • y
    refine (Fn.ext (a := a) (N := N) fun g => ?_ : (y : Fn a N) = t • (y : Fn a N))
    rw [Fn.smul_val, ht, map_one]
    rfl
  have := ModularityOverCMFields.CohomologyVanishingAdicLift.coh_smul t (coef a N ι) (𝟙 _) h n x
  rw [CategoryTheory.Functor.map_id] at this
  exact this.symm


variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N m : ℕ}

def gC {R : UnitaryCohomologyData F E q N m} (h : R.Ok) (v : Pl F) : MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ →ₐ[ℂ] MvPolynomial R.D.I ℂ :=
  aeval (gm h X)

theorem gC_map {R : UnitaryCohomologyData F E q N m} (h : R.Ok) (v : Pl F) (σ : Aco E q N m →+* ℂ) (s) :
    gC h v (MvPolynomial.map σ s) = MvPolynomial.map σ (ev h v s) := by
  have : ((gC h v : _ →+* _).comp (MvPolynomial.map σ)) = (MvPolynomial.map σ).comp (VariableSubstitutionFiniteQuotients.ev h v).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · simp [gC, VariableSubstitutionFiniteQuotients.ev]
    · cases i <;> simp [gC, VariableSubstitutionFiniteQuotients.ev, gm]
  exact congrArg (fun f => f s) this

theorem eig_all {R : UnitaryCohomologyData F E q N m} (h : R.Ok) (v : Pl F) {M : Type} [AddCommGroup M]
    [Module (MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) M] (θ : MvPolynomial R.D.I ℂ →ₐ[ℂ] ℂ) (x : M)
    (h1 : (X none : MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) • x = x)
    (h2 : ∀ p, (X (some p) : MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) • x =
      algebraMap ℂ (MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) (θ (X (iD h p))) • x) (f) :
    f • x = algebraMap ℂ (MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) (θ (gC h v f)) • x := by
  induction f using MvPolynomial.induction_on with
  | C z => simp [gC, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [add_smul, hp, hq, ← add_smul, ← map_add, ← map_add, ← map_add]
  | mul_X p i hp =>
    have hi : (X i : MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) • x =
        algebraMap ℂ (MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) (θ (gC h v (X i))) • x := by
      cases i with
      | none => simp [gC, gm, h1]
      | some p => rw [h2 p]; simp [gC, gm]
    have e : θ (gC h v (p * X i)) = θ (gC h v p) * θ (gC h v (X i)) := by simp only [map_mul]
    rw [mul_smul, hi, smul_comm, hp, e, map_mul, mul_smul, smul_comm]

end LocallySymmetricDeRham.HeckeEigenvalueTransfer

open LocallySymmetricDeRham.HeckeEigenvalueTransfer in
theorem LocallySymmetricDeRham.noLowU_of (hD : DiesFiniteLengthLevel) (hB : UnitaryCohomologyBaseChange) (hA : ActMk) (hS : LocStr) (hC : LocComm) (hG : LocGlob) (hY : UnitarySystemExists)
    (hN : NeatLevelUnitary) (hR : LocallySymmetricDeRham.ComplexSystemsSatisfyHypotheses) : NoLowU := by
  obtain ⟨C₀, hD⟩ := hD
  refine ⟨max C₀ 2, ?_⟩
  intro l _ F _ _ ι E q N m R σ aσ θ θ₀ hVA hU5 hUn hL fd hOk hIC hres hθ
  have hL' : PolarisedDeformation.Lrg C₀ l F := ⟨lt_of_le_of_lt (le_max_left _ _) hL.1, hL.2⟩
  have hl2 : l ≠ 2 := by
    have := lt_of_le_of_lt (le_max_right C₀ 2) hL.1
    omega
  obtain ⟨hFL, hRd⟩ := LocallySymmetricDeRham.coeffRingLocalFreeReduced_holds l E q N m fd hOk.pos
  obtain ⟨-, -, -, hOp, hFI, hSph⟩ := hR hA hS hC hG hY l F E q N m R σ hOk
  intro v hv hsv
  have hloc : IsLocalRing (Aco E q N m) := hFL.1
  have hmf : Module.Finite (OE E) (Aco E q N m) := hFL.2.1
  have hfr : Module.Free (OE E) (Aco E q N m) := hFL.2.2
  have Fm := fam R hOk v
  obtain ⟨a', ha'⟩ := Fm.act hA hG hC R.D.ϖ
  choose b hbX hbc using fun σ' => act_map (shrinkLevelAtPlace R.Y.L v) σ' hA a'
  obtain ⟨c, hc0, hc1, hc2⟩ := fin_unif (E := E) fd
  have hfq : Finite (Aco E q N m ⧸ Ideal.span {algebraMap (OE E) (Aco E q N m) c}) := fin_quot c
  have hOpen := openOff_shrinkLevelAtPlace (R := R) v hOp
  have hreg : IsSMulRegular (Aco E q N m) (algebraMap (OE E) (Aco E q N m) c) := by
    intro x y e
    have e' : c • (x - y) = 0 := by
      rw [smul_sub, Algebra.smul_def, Algebra.smul_def]
      exact sub_eq_zero.2 e
    exact sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_left hc0)
  have hsv' : SphVar a' (ExcludedPlaces R v) R.D.j R.D.ϖ (yy R v) := fun w hw hs => by
    refine ⟨hOk.ok.loc w hs, hOk.ok.unif w, fun i h1 h2 => ?_⟩
    have hx : w ∉ ExcludedPlaces R v ∧ cP (E := F) w ≠ w ∧ 1 ≤ i ∧ i ≤ 4 := ⟨hw, hs, h1, h2⟩
    rw [yy, dif_pos hx, ha']
    simp [oo]
  have hdies : ∀ n < 4 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∃ s, s ∉ RingHom.ker (rr hOk v) ∧
      ∀ y : coh (b σ) ℂ (unitaryRationalToAdelic F) n, MvPolynomial.map σ s • y = 0 := by
    intro n hn
    have hd := hD l F E _ _ (shrinkLevelAtPlace R.Y.L v) a' (ExcludedPlaces R v) R.D.j R.D.ϖ (yy R v) (rr hOk v)
      (Aco E q N m ⧸ Ideal.span {algebraMap (OE E) (Aco E q N m) c}) hVA hU5 hUn hL' fd hFL hOpen hsv' (gen_at hOk v)
      (residueHom_C_algebraMap hOk v) inferInstance inferInstance n hn
    obtain ⟨hf, Φ, hΦ, hsp, -⟩ := hB l F E _ _ (shrinkLevelAtPlace R.Y.L v) a' (ExcludedPlaces R v) ⊤ n b fd hUn hFL hRd hOpen
      (neat_shr_of_lrg hN R hOk v hl2 hL) (finiteIndex_ker_shrinkLevelAtPlace v hFI) inferInstance hbc
    obtain ⟨s, hs, hk⟩ := LocallySymmetricDeRham.DiesLiftCoefficients.dies_coh_top_of_dies_coh_quotient a' (unitaryRationalToAdelic F) n c hreg (RingHom.ker (rr hOk v)) (RingHom.ker_isPrime _)
      (by
        show rr hOk v (C (algebraMap _ _ c)) = 0
        rw [residueHom_C_algebraMap, hc1]) hf hd
    refine ⟨s, hs, fun y => ?_⟩
    have hy := hsp σ y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      rw [← hΦ, hk, map_zero]
    | zero => simp
    | add y y' _ _ h1 h2 => rw [smul_add, h1, h2, add_zero]
    | smul t y _ h1 => rw [smul_comm, h1, smul_zero]
  refine ⟨(shrinkLevelAtPlace R.Y.L v).mapCharacterComplex σ, MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ, inferInstance, inferInstance, b σ,
    fun x hx => (Subgroup.mem_inf.1 hx).1, fun x h1 h2 => Subgroup.mem_inf.2 ⟨h1, h2⟩,
    fun x hx => (Subgroup.mem_inf.1 hx).2, fun x => rfl, HeckeVariableIndex (ExcludedPlaces R v), fun p => p.1.1, fun p => p.1.2,
    fun p => X (iD hOk p), fun p => X (some p), fun p => ?_, fun k hk x hx => ?_⟩
  · obtain ⟨p1, p2, p3, p4⟩ := p.2
    obtain ⟨h1, h2, h3⟩ := notMem_excludedPlaces_iff.1 p1
    refine ⟨fun hm => h1 (hOk.sub.1 hm), h2, h3, ?_, ?_⟩
    · exact hSph aσ hIC (iD hOk p) fun hm => h1 (hOk.sub.1 (Finset.mem_union_left _ hm))
    · refine ⟨p2, p4, R.D.j p.1.1, hOk.ok.loc _ p2, ?_⟩
      have h4 := (Fm.gd _ p1 p2).dbl hG hC (hOk.ok.unif p.1.1) p.1.2
      have h5 := map_ideal _ σ h4
      rw [map_sub, dbl_mp σ _ _ _ (by
        have := ModularityOverCMFields.LocalComponentsOrbitFinite.orb_fin p.1.1 (UnitaryTraceFormula.tk p.1.1 4 p.1.2)
        rwa [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq] at this)] at h5
      rw [hbX, ha']
      exact h5
  · obtain ⟨s, hs, hz⟩ := hdies k hk
    have h1 : (X none : MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) • x = x :=
      act_one (b σ) (unitaryRationalToAdelic F) k _ (by rw [hbX, ha']; simp [oo]) x
    have e := eig_all hOk v θ x h1 hx (MvPolynomial.map σ s)
    rw [hz x, gC_map, hθ] at e
    have hne : ι (θ₀ (VariableSubstitutionFiniteQuotients.ev hOk v s)) ≠ 0 := by
      intro e0
      have e1 : ((θ₀ (VariableSubstitutionFiniteQuotients.ev hOk v s) : Ol l) : Ql l) = 0 := by simpa using e0
      have e2 : θ₀ (VariableSubstitutionFiniteQuotients.ev hOk v s) = 0 := Subtype.ext e1
      have e3 := hres (VariableSubstitutionFiniteQuotients.ev hOk v s)
      rw [e2, map_zero] at e3
      exact hs (RingHom.mem_ker.2 e3.symm)
    have e4 := congrArg (fun y => algebraMap ℂ (MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) (ι (θ₀ (VariableSubstitutionFiniteQuotients.ev hOk v s)))⁻¹ • y) e
    simp only [smul_zero, smul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at e4
    exact e4.symm
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open CategoryTheory
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology ArithmeticGroupCohomology.ShrunkenLevelCoefficientChange LocallySymmetricDeRham.HeckeIdealActionMap LocallySymmetricDeRham.GoodDiagonalElements LocallySymmetricDeRham.LevelRestrictionIndex LocallySymmetricDeRham.NeatLevelShrinking LocallySymmetricDeRham.VariableSubstitutionFiniteQuotients
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.StratumTorsionChase
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}

theorem neat_shr_of_unramified (hN : NeatLevelUnitary) (R : UnitaryCohomologyData F E q N m) (h : R.Ok) (v : Pl F) (h2 : l ≠ 2) (hU : UnramIn l F) :
    IsTorsionFreeLevel (unitaryRationalToAdelic F) (shrinkLevelAtPlace R.Y.L v).K := by
  have hw : (l : 𝓞 F) ∈ R.w₀.asIdeal := h.fs.2.2
  refine hN F _ R.w₀ l Fact.out h2 hw (not_sq_unr Fact.out hU _ hw) fun k hk i j => ?_
  have hk1 : k ∈ R.Y.L.K := (Subgroup.mem_inf.1 hk).1
  rw [R.Y.hK] at hk1
  exact h.neat _ (Subgroup.mem_iInf.1 hk1 R.w₀) i j

end LocallySymmetricDeRham.StratumTorsionChase

open LocallySymmetricDeRham.HeckeEigenvalueTransfer in
theorem LocallySymmetricDeRham.noLowU3_of (hD : LocallySymmetricDeRham.LowDegreeVanishingCMField) (hB : UnitaryCohomologyBaseChange) (hA : ActMk) (hS : LocStr) (hC : LocComm) (hG : LocGlob) (hY : UnitarySystemExists)
    (hN : NeatLevelUnitary) (hR : LocallySymmetricDeRham.ComplexSystemsSatisfyHypotheses) : LocallySymmetricDeRham.NoLowU3 := by
  obtain ⟨C₀, hD⟩ := hD
  refine ⟨max C₀ 2, ?_⟩
  intro l _ F _ _ ι E q N m R σ aσ θ θ₀ hVA hU5 hUn hL fd hOk hIC hres hθ
  have hL' : LocallySymmetricDeRham.IsLargeUnramifiedPrime C₀ l F := ⟨lt_of_le_of_lt (le_max_left _ _) hL.1, hL.2⟩
  have hl2 : l ≠ 2 := by
    have := lt_of_le_of_lt (le_max_right C₀ 2) hL.1
    omega
  obtain ⟨hFL, hRd⟩ := LocallySymmetricDeRham.coeffRingLocalFreeReduced_holds l E q N m fd hOk.pos
  obtain ⟨-, -, -, hOp, hFI, hSph⟩ := hR hA hS hC hG hY l F E q N m R σ hOk
  intro v hv hsv
  have hloc : IsLocalRing (Aco E q N m) := hFL.1
  have hmf : Module.Finite (OE E) (Aco E q N m) := hFL.2.1
  have hfr : Module.Free (OE E) (Aco E q N m) := hFL.2.2
  have Fm := fam R hOk v
  obtain ⟨a', ha'⟩ := Fm.act hA hG hC R.D.ϖ
  choose b hbX hbc using fun σ' => act_map (shrinkLevelAtPlace R.Y.L v) σ' hA a'
  obtain ⟨c, hc0, hc1, hc2⟩ := fin_unif (E := E) fd
  have hfq : Finite (Aco E q N m ⧸ Ideal.span {algebraMap (OE E) (Aco E q N m) c}) := fin_quot c
  have hOpen := openOff_shrinkLevelAtPlace (R := R) v hOp
  have hreg : IsSMulRegular (Aco E q N m) (algebraMap (OE E) (Aco E q N m) c) := by
    intro x y e
    have e' : c • (x - y) = 0 := by
      rw [smul_sub, Algebra.smul_def, Algebra.smul_def]
      exact sub_eq_zero.2 e
    exact sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_left hc0)
  have hsv' : SphVar a' (ExcludedPlaces R v) R.D.j R.D.ϖ (yy R v) := fun w hw hs => by
    refine ⟨hOk.ok.loc w hs, hOk.ok.unif w, fun i h1 h2 => ?_⟩
    have hx : w ∉ ExcludedPlaces R v ∧ cP (E := F) w ≠ w ∧ 1 ≤ i ∧ i ≤ 4 := ⟨hw, hs, h1, h2⟩
    rw [yy, dif_pos hx, ha']
    simp [oo]
  have hdies : ∀ n < 4 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∃ s, s ∉ RingHom.ker (rr hOk v) ∧
      ∀ y : coh (b σ) ℂ (unitaryRationalToAdelic F) n, MvPolynomial.map σ s • y = 0 := by
    intro n hn
    have hd := hD l F E _ _ (shrinkLevelAtPlace R.Y.L v) a' (ExcludedPlaces R v) R.D.j R.D.ϖ (yy R v) (rr hOk v)
      (Aco E q N m ⧸ Ideal.span {algebraMap (OE E) (Aco E q N m) c}) hVA hU5 hUn hL' fd hFL hOpen hsv' (gen_at hOk v)
      (residueHom_C_algebraMap hOk v) inferInstance inferInstance n hn
    obtain ⟨hf, Φ, hΦ, hsp, -⟩ := hB l F E _ _ (shrinkLevelAtPlace R.Y.L v) a' (ExcludedPlaces R v) ⊤ n b fd hUn hFL hRd hOpen
      (LocallySymmetricDeRham.StratumTorsionChase.neat_shr_of_unramified hN R hOk v hl2 hL.2) (finiteIndex_ker_shrinkLevelAtPlace v hFI) inferInstance hbc
    obtain ⟨s, hs, hk⟩ := LocallySymmetricDeRham.DiesLiftCoefficients.dies_coh_top_of_dies_coh_quotient a' (unitaryRationalToAdelic F) n c hreg (RingHom.ker (rr hOk v)) (RingHom.ker_isPrime _)
      (by
        show rr hOk v (C (algebraMap _ _ c)) = 0
        rw [residueHom_C_algebraMap, hc1]) hf hd
    refine ⟨s, hs, fun y => ?_⟩
    have hy := hsp σ y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      rw [← hΦ, hk, map_zero]
    | zero => simp
    | add y y' _ _ h1 h2 => rw [smul_add, h1, h2, add_zero]
    | smul t y _ h1 => rw [smul_comm, h1, smul_zero]
  refine ⟨(shrinkLevelAtPlace R.Y.L v).mapCharacterComplex σ, MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ, inferInstance, inferInstance, b σ,
    fun x hx => (Subgroup.mem_inf.1 hx).1, fun x h1 h2 => Subgroup.mem_inf.2 ⟨h1, h2⟩,
    fun x hx => (Subgroup.mem_inf.1 hx).2, fun x => rfl, HeckeVariableIndex (ExcludedPlaces R v), fun p => p.1.1, fun p => p.1.2,
    fun p => X (iD hOk p), fun p => X (some p), fun p => ?_, fun k hk x hx => ?_⟩
  · obtain ⟨p1, p2, p3, p4⟩ := p.2
    obtain ⟨h1, h2, h3⟩ := notMem_excludedPlaces_iff.1 p1
    refine ⟨fun hm => h1 (hOk.sub.1 hm), h2, h3, ?_, ?_⟩
    · exact hSph aσ hIC (iD hOk p) fun hm => h1 (hOk.sub.1 (Finset.mem_union_left _ hm))
    · refine ⟨p2, p4, R.D.j p.1.1, hOk.ok.loc _ p2, ?_⟩
      have h4 := (Fm.gd _ p1 p2).dbl hG hC (hOk.ok.unif p.1.1) p.1.2
      have h5 := map_ideal _ σ h4
      rw [map_sub, dbl_mp σ _ _ _ (by
        have := ModularityOverCMFields.LocalComponentsOrbitFinite.orb_fin p.1.1 (UnitaryTraceFormula.tk p.1.1 4 p.1.2)
        rwa [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq] at this)] at h5
      rw [hbX, ha']
      exact h5
  · obtain ⟨s, hs, hz⟩ := hdies k hk
    have h1 : (X none : MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) • x = x :=
      act_one (b σ) (unitaryRationalToAdelic F) k _ (by rw [hbX, ha']; simp [oo]) x
    have e := eig_all hOk v θ x h1 hx (MvPolynomial.map σ s)
    rw [hz x, gC_map, hθ] at e
    have hne : ι (θ₀ (VariableSubstitutionFiniteQuotients.ev hOk v s)) ≠ 0 := by
      intro e0
      have e1 : ((θ₀ (VariableSubstitutionFiniteQuotients.ev hOk v s) : Ol l) : Ql l) = 0 := by simpa using e0
      have e2 : θ₀ (VariableSubstitutionFiniteQuotients.ev hOk v s) = 0 := Subtype.ext e1
      have e3 := hres (VariableSubstitutionFiniteQuotients.ev hOk v s)
      rw [e2, map_zero] at e3
      exact hs (RingHom.mem_ker.2 e3.symm)
    have e4 := congrArg (fun y => algebraMap ℂ (MvPolynomial (Option (HeckeVariableIndex (ExcludedPlaces R v))) ℂ) (ι (θ₀ (VariableSubstitutionFiniteQuotients.ev hOk v s)))⁻¹ • y) e
    simp only [smul_zero, smul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at e4
    exact e4.symm
end
end
section
namespace LocallySymmetricDeRham
theorem noLowU_of_diesFiniteLengthLevel_of_baseChange (hD : ArithmeticGroupCohomology.DiesFiniteLengthLevel) (hB : ArithmeticGroupCohomology.UnitaryCohomologyBaseChange) : ArithmeticGroupCohomology.NoLowU :=
  noLowU_of hD hB ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locStr ArithmeticGroupCohomology.locComm ArithmeticGroupCohomology.locGlob (ArithmeticGroupCohomology.unitarySystemExists_of_local ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locGlob ArithmeticGroupCohomology.locComm ArithmeticGroupCohomology.locStr) ArithmeticGroupCohomology.neatLevelUnitary₂ runC_holds
theorem midU2_fin (G : BaseChangeAndInduction.Glob) (h6 : ArithmeticGroupCohomology.FlatCoefficientCohomologyFiniteness) (hB : ArithmeticGroupCohomology.UnitaryCohomologyBaseChange) (hD : ArithmeticGroupCohomology.DiesFiniteLengthLevel) (hC : Chr) : ArithmeticGroupCohomology.SiegelMiddleDegreeResidue :=
  midU2_of4 G ArithmeticGroupCohomology.locComm h6 hB hC (noLowU_of_diesFiniteLengthLevel_of_baseChange hD hB)
end LocallySymmetricDeRham
end
section
namespace LocallySymmetricDeRham
theorem lowDegreeVanishingCMField_fin (hK : MiddleDegreeVanishing.DiesOverFiniteField) (hD : ArithmeticGroupCohomology.CharacterDevissage) (hL : ArithmeticGroupCohomology.LevDesc) : LowDegreeVanishingCMField :=
  lowDegreeVanishingCMField_of hD hL ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locGlob ArithmeticGroupCohomology.locComm hK
theorem s6int3_fin (hDL : LowDegreeVanishingCMField) (hLD : ArithmeticGroupCohomology.LevDesc) (hDC : ArithmeticGroupCohomology.CharacterDevissage) (hAbs : ArithmeticGroupCohomology.IntegralDiagramChase) (hSF : ArithmeticGroupCohomology.SteinF) (hSD : ArithmeticGroupCohomology.SteinbergDevissage)
    (hStr : ArithmeticGroupCohomology.KlingenBorelStrataDie) (hTr : ArithmeticGroupCohomology.TranspU) (hTB : ArithmeticGroupCohomology.TopBd) (hTS : ArithmeticGroupCohomology.TopSt) (hGeo : ArithmeticGroupCohomology.ConnectedGeometryUnitary) (hSh : ArithmeticGroupCohomology.ShapiroLemma₃) (hTF : ArithmeticGroupCohomology.TopFin) :
    S6int3 :=
  s6int3_of hDL hAbs hSF hSD hStr hTr hTB hTS hGeo hSh ArithmeticGroupCohomology.neatLevelUnitary₂ hTF hLD hDC ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locStr ArithmeticGroupCohomology.locGlob ArithmeticGroupCohomology.locComm coeffRingLocalFreeReduced_holds
theorem noLowU3_fin (hD : LowDegreeVanishingCMField) (hB : ArithmeticGroupCohomology.UnitaryCohomologyBaseChange) : NoLowU3 :=
  noLowU3_of hD hB ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locStr ArithmeticGroupCohomology.locComm ArithmeticGroupCohomology.locGlob (ArithmeticGroupCohomology.unitarySystemExists_of_local ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locGlob ArithmeticGroupCohomology.locComm ArithmeticGroupCohomology.locStr) ArithmeticGroupCohomology.neatLevelUnitary₂ runC_holds
theorem midU3_fin (G : BaseChangeAndInduction.Glob) (hK : MiddleDegreeVanishing.DiesOverFiniteField) (hD : ArithmeticGroupCohomology.CharacterDevissage) (hL : ArithmeticGroupCohomology.LevDesc) (hB : ArithmeticGroupCohomology.UnitaryCohomologyBaseChange) (hC : Chr)
    (hAbs : ArithmeticGroupCohomology.IntegralDiagramChase) (hSF : ArithmeticGroupCohomology.SteinF) (hSD : ArithmeticGroupCohomology.SteinbergDevissage) (hStr : ArithmeticGroupCohomology.KlingenBorelStrataDie) (hTr : ArithmeticGroupCohomology.TranspU) (hTB : ArithmeticGroupCohomology.TopBd) (hTS : ArithmeticGroupCohomology.TopSt)
    (hGeo : ArithmeticGroupCohomology.ConnectedGeometryUnitary) (hSh : ArithmeticGroupCohomology.ShapiroLemma₃) (hTF : ArithmeticGroupCohomology.TopFin) : MiddleDegreeUnitary3 :=
  have h3 := lowDegreeVanishingCMField_fin hK hD hL
  middleDegreeUnitary3_of (s6int3_fin h3 hL hD hAbs hSF hSD hStr hTr hTB hTS hGeo hSh hTF) hB hC (ArithmeticGroupCohomology.satakeHeckePolynomial_of_glob G) ArithmeticGroupCohomology.cloAlg ArithmeticGroupCohomology.subQTor
    (noLowU3_fin h3 hB) (chrForm_of ArithmeticGroupCohomology.locStr) ptAlg_holds eigC_holds redC_holds runC_holds coeffRingLocalFreeReduced_holds ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locStr
    ArithmeticGroupCohomology.locComm ArithmeticGroupCohomology.locGlob (ArithmeticGroupCohomology.unitarySystemExists_of_local ArithmeticGroupCohomology.actMk ArithmeticGroupCohomology.locGlob ArithmeticGroupCohomology.locComm ArithmeticGroupCohomology.locStr) ArithmeticGroupCohomology.neatLevelUnitary₂
end LocallySymmetricDeRham
end
