import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.TrivialSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.CorrespondenceCoreFromOrbits

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence PadicSections.G.TrivialSpecialization₇

theorem coCore2_of (hDec : CoDec) (hEi : OrbitReductionCorrespondence) : PadicSections.G.EffectivePartStatement.CoCore2 := by
  have hJ8 : J8 := placeSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e j' e'
    hMd hMd' hJd hJd' hF hF' hL hL' u hu n P z hP hz hu' hfl y₁ D₁ m hzy hD₁ hℓ hiy
  have hcl := (c0_of p K k Ω hp hU).1
  obtain ⟨r, Q, μ, O, Dc, hD, hDc, hO⟩ := hDec p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ
    Φ' d' η' iJ' Fk Fk' j e j' e' hMd hMd' hJd hJd' hF hF' hL hL' u hu n P z hP hz hu' hfl
    y₁ D₁ m hzy hD₁ hℓ hiy
  have hE := fun i : Fin r => hEi p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ
    Φ' d' η' iJ' Fk Fk' j e j' e' hMd hMd' hJd hJd' hF hF' hL hL' P hP (Q i) (O i) (hO i).1 (hO i).2
  choose κ E iF iA hEF a b hab hred using hE
  refine ⟨∑ i, κ i, r, E, iF, iA, hEF, a, b, fun i => μ i * ((p ^ (∑ i', κ i' - κ i) : ℕ) : ℤ), ?_, ?_⟩
  · exact hab
  intro q q₀ s s₀ hs hs₀ w w₀ rd rd₀ rp rp₀ hR hR₀ hq hq₀ v v₀ rv rv₀ rp' rp₀' hR' hR₀' D' D'' hPD
  have hfix : ∀ (s₁ : Sp Ω) (v₁ : ValuationSubring C'.F) (rv₁ : v₁ →+* C'.F) (rp₁ : C'.CurvePlace₂ → C'.CurvePlace₂),
      s₁.IsSpecializationOver (k0 K k Ω) → C'.IsCurveReductionAlong (k0 K k Ω) s₁ v₁ rv₁ rp₁ → Finsupp.mapDomain rp₁ Dc = Dc := by
    intro s₁ v₁ rv₁ rp₁ hs₁ hR₁
    have h1 : ∀ V ∈ Dc.support, rp₁ V = V := fun V hV =>
      (hJ8 p K k Ω hp hU C' hMd'.1 s₁ v₁ rv₁ rp₁ hs₁ hR₁).2.1 (k0 K k Ω) V hs₁ hcl (hDc V hV)
    calc Finsupp.mapDomain rp₁ Dc = Finsupp.mapDomain id Dc :=
          Finsupp.mapDomain_congr (fun V hV => h1 V hV)
      _ = Dc := Finsupp.mapDomain_id
  have hi := fun i => hred i q q₀ s s₀ hs hs₀ w w₀ rd rd₀ rp rp₀ hR hR₀ hq hq₀ v v₀ rv rv₀ rp' rp₀'
    hR' hR₀' (D' i) (D'' i) (hPD i).1 (hPD i).2
  have hle : ∀ i, κ i ≤ ∑ i', κ i' := fun i =>
    Finset.single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have key : p ^ (∑ i', κ i') • (Finsupp.mapDomain rp' D₁ - Finsupp.mapDomain rp₀' D₁) =
      Finsupp.mapDomain e' (∑ i, (μ i * ((p ^ (∑ i', κ i' - κ i) : ℕ) : ℤ)) • D'' i) := by
    rw [hD, Finsupp.mapDomain_add, Finsupp.mapDomain_add, hfix s v rv rp' hs hR',
      hfix s₀ v₀ rv₀ rp₀' hs₀ hR₀', add_sub_add_left_eq_sub, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← smul_sub,
      ← hi i, mul_smul]
    have e1 : p ^ (∑ i', κ i') = p ^ (∑ i', κ i' - κ i) * p ^ κ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e1]
    simp only [← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
    congr 1
    push_cast
    ring
  rw [key, sub_self]
  exact (B.Prin Ω C'.F).zero_mem

end PadicSections.G.CorrespondenceCoreFromOrbits
