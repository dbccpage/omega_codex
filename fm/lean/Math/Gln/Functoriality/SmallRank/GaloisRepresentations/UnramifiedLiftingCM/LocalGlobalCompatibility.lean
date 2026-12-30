import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.HeckeData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
open T.HeckeDataPlaces

theorem _root_.DerivedPatching.LocalGlobalAtUnramifiedPrime.ex_large (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] : ∃ E₀ : Cf l,
    FiniteDimensional ℚ_[l] E₀ ∧ ∀ j : Qb →+* Ql l, ∀ a ∈ F, j a ∈ E₀ := by
  let b := Module.finBasis ℚ F
  have : Finite (F →ₐ[ℚ] Ql l) := inferInstance
  have hs : (Set.range fun p : (F →ₐ[ℚ] Ql l) × _ => p.1 (b p.2)).Finite := Set.finite_range _
  obtain ⟨E₀, -, f₀, h₀⟩ := PolarisedDeformation.th3.exists_finiteDimensional_ge_mem ⊥ inferInstance hs.toFinset
  refine ⟨E₀, f₀, fun j a ha => ?_⟩
  let φ : F →ₐ[ℚ] Ql l := (j.comp (algebraMap F Qb)).toRatAlgHom
  have e : j a = φ ⟨a, ha⟩ := rfl
  rw [e, ← b.sum_repr ⟨a, ha⟩, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_rat_smul, Rat.smul_def]
  exact mul_mem (SubfieldClass.ratCast_mem E₀ _) (h₀ _ (hs.mem_toFinset.2 ⟨(φ, i), rfl⟩))

theorem _root_.DerivedPatching.LocalGlobalAtUnramifiedPrime.coreU {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F] [IsCMField F] {q N m δ : ℕ}
    (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (Y Yu B' : Finset (Pl F))
    (c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N) (ϖ : ∀ w : Pl F, (Fv w)ˣ) (u : Pl F → OE E) (I J : Set (Pl F))
    (a : I → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c I ϖ) (hI : I = opI Yu B')
    (hJ : J = {w : Pl F | w ∉ B' ∧ cP (E := F) w ≠ w}) (hJI : J ⊆ I)
    (hds : ∀ (a' : opI Yu B' → OE E) (Z' : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c (opI Yu B') ϖ),
      (∀ w : opI Yu B', if w.1 ∈ Yu then a' w = u w else rs E (a' w) = ab w.1) →
      DegreeShiftingUnramified₂ ι (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u) ab
        (primaryCohomologyAnnihilator Z' (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : _ →+* OE E) a') (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m)) δ)
    (hm : ∀ 𝔞, DegreeShiftingUnramified₂ ι (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u) ab 𝔞 δ →
      TorsionLocalGlobalCompatibilityPGL2 (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u) ρb 𝔞 (2 * δ))
    (ha : ∀ w : I, if w.1 ∈ Yu then a w = u w else rs E (a w) = ab w.1)
    (hne : ∃ j, DerivedPatching.PrimaryPart (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N).toRingHom a)
      (Z.H (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) j) ≠ ⊥) :
    ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u).T₀ →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧
      MatchesHeckeType (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u) ρb A ev ρ ∧
      ∃ ev' : MvPolynomial J (PolarisedDeformation.DiamondGroupRing E q N) →ₐ[OE E] A.R, (∀ x, ev' (C x) = ev (C x)) ∧
        (∀ w : J, ∀ h : w.1 ∉ B' ∧ cP (E := F) w.1 ≠ w.1, ev' (X w) = ev (X ⟨w.1, h⟩)) ∧
        ∀ j, ∀ f ∈ RingHom.ker ev' ^ (2 * δ),
          ∀ x ∈ DerivedPatching.PrimaryPart (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N).toRingHom a) (Z.H (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) j),
            rename (Set.inclusion hJI) f • x = 0 := by
  subst hJ
  subst hI
  obtain ⟨j, hj⟩ := hne
  rcases hm _ (hds a Z ha) with htop | ⟨A, ev, ρ, hfin, -, htyp, hker⟩
  · exact absurd htop (annihilator_ne_top_of_primaryPart_ne_bot Z _ _ j hj)
  · refine ⟨A, ev, ρ, hfin, htyp, ev, fun _ => rfl, fun w h => rfl, fun j f hf x hx => ?_⟩
    have h1 : f ∈ primaryCohomologyAnnihilator Z (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : _ →+* OE E) a) (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) :=
      hker hf
    have h2 := Ideal.mem_comap.1 ((Submodule.mem_iInf _).1 h1 j)
    rw [Module.mem_annihilator] at h2
    exact congrArg Subtype.val (h2 ⟨x, hx⟩)

theorem U.localGlobalCompatibility_of_degreeShifting (hm : Main2U) (hds : DegreeShiftingUniformUnramified) (hres : ModularityOverCMFields.ResOfU) : DerivedPatching.U.WeightZeroLiftingTheorem := by
  obtain ⟨C₁, hm⟩ := hm
  obtain ⟨C₀, hds⟩ := hds
  obtain ⟨C₂, hres⟩ := hres
  refine ⟨max C₁ (max C₀ C₂), ?_⟩
  intro l _ F _ B U D R bs lrg lv hu htg
  obtain ⟨hcm, -⟩ := PolarisedDeformation.fd_cm F bs.1
  have l1 := DerivedPatching.U.largeUnramifiedSplitPrime_mono (le_max_left C₁ (max C₀ C₂)) lrg
  have l2 := DerivedPatching.U.largeUnramifiedSplitPrime_mono ((le_max_left C₀ C₂).trans (le_max_right C₁ _)) lrg
  have l3 := DerivedPatching.U.largeUnramifiedSplitPrime_mono ((le_max_right C₀ C₂).trans (le_max_right C₁ _)) lrg
  obtain ⟨δ, hδ⟩ := hds F
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨E₀, f₀, hE₀⟩ := DerivedPatching.LocalGlobalAtUnramifiedPrime.ex_large l F
  refine ⟨2 * δ, E₀, f₀, ?_⟩
  intro E q N m Q cU c ϖ a Y le fd hov hok htm hch hne
  have lar : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Large E F P := fun P _ _ j _ x hx => le (hE₀ j x hx)
  have res := hres l F E U R bs l3 htg.toTg₀ hov
  have hI := heckePolynomialComparisonPlaces_eq (B := B) hu hok
  have hJ : Q.off (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) = {w : Pl F | w ∉ TaylorWilesBadPlaces l F B D Q ∧ cP (E := F) w ≠ w} := by
    rw [hI]; exact off_eq
  have hk := hkOf_heckeData_spec fd bs lv hu hok htm hch
  let ab : Pl F → kl l := fun w => if h : w ∈ DerivedPatching.HeckePolynomialComparisonPlaces l F B U then rs E (a ⟨w, h⟩) else 0
  have hab : ∀ w : DerivedPatching.HeckePolynomialComparisonPlaces l F B U, rs E (a w) = ab w.1 := fun w =>
    (show ab w.1 = rs E (a ⟨w.1, w.2⟩) from dif_pos w.2).symm
  have ha : ∀ w : DerivedPatching.HeckePolynomialComparisonPlaces l F B U, if w.1 ∈ TaylorWilesPlaces₆ Q then a w = uQ Q a w.1 else rs E (a w) = ab w.1 := fun w => by
    have h := a_cond hch w
    split_ifs at h ⊢
    · exact h
    · exact hab w
  have hr : AbR (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) (Q.lev D) (TaylorWilesPlaces₆ Q) (TaylorWilesBadPlaces l F B D Q) c ϖ (uQ Q a)) (red R) ab :=
    fun w hw hc P φ o hφ => by
      have hwI : w ∈ Q.off (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) := hJ ▸ ⟨hw, hc⟩
      have h := a_cond hch ⟨w, hwI.1⟩
      rw [if_neg fun hy => hw (lev_sub (taylorWilesPlaces_subset_level hy))] at h
      exact (hab ⟨w, hwI.1⟩).symm.trans (h P φ o hφ)
  obtain ⟨A, ev, ρ, hfin, ht, ev', hC, hX, hann⟩ := DerivedPatching.LocalGlobalAtUnramifiedPrime.coreU (m := m) (δ := δ) ι (red R) ab (Q.lev D) (TaylorWilesPlaces₆ Q)
    (TaylorWilesBadPlaces l F B D Q) c ϖ (uQ Q a) (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (Q.off (DerivedPatching.HeckePolynomialComparisonPlaces l F B U)) a Y hI hJ (fun _ h => h.1)
    (fun a' Z' ha' => hδ l ι E q N m (Q.lev D) (TaylorWilesPlaces₆ Q) (TaylorWilesBadPlaces l F B D Q) c ϖ a' (uQ Q a) Z' ab bs res.bs.1 l2 hk ha')
    (fun 𝔞 h => hm l F ι E _ (red R) ab 𝔞 δ l1 lar hk res hr h) ha hne
  refine ⟨A, ev', ρ, hfin, ?_, fun w P φ o hφ => ?_, hann⟩
  · have e : (fun i y => ev' (MvPolynomial.C (c (Q.w i) y))) =
        fun i y => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (c (Q.w i) y)) := funext fun i => funext fun y => hC _
    rw [e]
    exact typ_of_typ_Dq bs lv hu htg res hok hch ht
  · have hw : w.1 ∉ TaylorWilesBadPlaces l F B D Q ∧ cP (E := F) w.1 ≠ w.1 := (Set.ext_iff.1 hJ w.1).1 w.2
    have h := ht.tr w.1 hw.1 hw.2 P φ o hφ
    have e : (TaylorWilesHeckeData B D Q N c ϖ a).t w.1 = MvPolynomial.X ⟨w.1, hw⟩ := dif_pos hw
    rw [e] at h
    rw [hX w hw, h]
end LocalGlobalTorsion
