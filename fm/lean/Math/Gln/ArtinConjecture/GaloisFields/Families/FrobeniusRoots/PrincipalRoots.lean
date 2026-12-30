import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Defs
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Reduction
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.PrincipalUnitPowers
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.RootsNearOne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.CompanionMatrix

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

def LocRed : Prop := ∀ (p : ℕ) [Fact p.Prime] (T1 Sr : Type) [CommRing T1] [IsLocalRing T1] [CommRing Sr]
  (sT : Sr →+* T1), (letI := sT.toAlgebra; Module.Finite Sr T1) → ∀ (y c : T1 →+* AutomorphyLiftingStatement.Ql p), y.comp sT = c.comp sT →
  (∀ x, ‖y x‖ ≤ 1) → (∀ x, ‖c x‖ ≤ 1) → ∀ x, ‖y x‖ < 1 → ‖c x‖ < 1

def PsiConjugatesPrincipalValues : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (K0 : DworkFamily.St.Fld), d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ φ ∈ DworkFamily.St.Gal (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt), ∀ a : Fin p,
    ‖((d8.ψ ((d8.s a)⁻¹ * φ⁻¹ * d8.s a)).val 0 0 : AutomorphyLiftingStatement.Ql p) - 1‖ < 1

theorem int_of_fin {p : ℕ} [Fact p.Prime] {T1 Sr : Type} [CommRing T1] [CommRing Sr] (sT : Sr →+* T1)
    (hfin : letI := sT.toAlgebra; Module.Finite Sr T1) (φ : T1 →+* AutomorphyLiftingStatement.Ql p)
    (hφ : ∀ s, ‖φ (sT s)‖ ≤ 1) (x : T1) : ‖φ x‖ ≤ 1 := by
  letI := sT.toAlgebra
  have : Algebra.IsIntegral Sr T1 := Algebra.IsIntegral.of_finite Sr T1
  obtain ⟨q, hqm, hqx⟩ := Algebra.IsIntegral.isIntegral (R := Sr) x
  refine root_le_one (hqm.map (φ.comp sT)) (fun k => ?_) (w := φ x) ?_
  · rw [coeff_map]; exact hφ _
  · rw [IsRoot, eval_map, ← hom_eval₂]
    have : q.eval₂ sT x = 0 := hqx
    rw [this, map_zero]

theorem monic_trunc {R : Type} [CommRing R] (n : ℕ) (q : ℕ → R) :
    (X ^ n + ∑ i : Fin n, C (q i) * X ^ (i : ℕ)).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem coeff_trunc {R : Type} [CommRing R] (n : ℕ) (q : ℕ → R) (k : ℕ) :
    (X ^ n + ∑ i : Fin n, C (q i) * X ^ (i : ℕ)).coeff k = if k = n then 1 else if k < n then q k else 0 := by
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < n
  · rw [Finset.sum_eq_single (⟨k, h⟩ : Fin n) (fun b _ hb => if_neg (fun e => hb (Fin.ext e.symm)))
      (fun h' => absurd (Finset.mem_univ _) h')]
    simp [h, Nat.ne_of_lt h]
  · rw [Finset.sum_eq_zero fun b _ => if_neg (by rintro rfl; exact h b.2)]
    simp [h]

set_option maxHeartbeats 800000 in
theorem rootsAtY (hLR : LocRed) (hPs : PsiConjugatesPrincipalValues) : RootsAtY := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 E ιt Gm K0 _ hQ hSol T1 Sr _ _ _ _ sT sO u o tt H1 hF2 y hy P hP hp f hf
    z hz
  obtain ⟨hfin, ht, ho, he, -, h6, h7⟩ := hF2
  haveI := hP
  have hoI : ∀ s, ‖algebraMap E (AutomorphyLiftingStatement.Ql p) (o s)‖ ≤ 1 := by
    intro s
    rw [ho]
    have e1 : (Gm.pt0.comp sO) s = MvPowerSeries.constantCoeff (Gm.e (sO s)) := rfl
    rw [e1, he, MvPowerSeries.constantCoeff_map]
    show ‖(((MvPowerSeries.constantCoeff (u s) : OE E)) : AutomorphyLiftingStatement.Ql p)‖ ≤ 1
    exact (Valuation.mem_valuationSubring_iff _ _).1 (MvPowerSeries.constantCoeff (u s)).2.2
  set c : T1 →+* AutomorphyLiftingStatement.Ql p := (algebraMap E (AutomorphyLiftingStatement.Ql p)).comp (Gm.pt0.comp tt) with hc
  have hcs : c.comp sT = (algebraMap E (AutomorphyLiftingStatement.Ql p)).comp o := by
    rw [hc, ho, ← ht]; rfl
  have hyc : y.comp sT = c.comp sT := hy.trans hcs.symm
  have hyI : ∀ x, ‖y x‖ ≤ 1 :=
    int_of_fin sT hfin y (fun s => by rw [← RingHom.comp_apply, hy]; exact hoI s)
  have hcI : ∀ x, ‖c x‖ ≤ 1 :=
    int_of_fin sT hfin c (fun s => by rw [← RingHom.comp_apply, hcs]; exact hoI s)
  have red1 := hLR p T1 Sr sT hfin y c hyc hyI hcI
  have red2 := hLR p T1 Sr sT hfin c y hyc.symm hcI hyI
  have hm : (P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F))).IsMaximal := Ideal.IsMaximal.under _ P
  let v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F) :=
    ⟨_, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (NumberField.RingOfIntegers.not_isField _)⟩
  obtain ⟨Sm, hSm⟩ := h7 y hy
  obtain ⟨a, -, hQa⟩ := hSm P v hP hp rfl
  have hQy : (H1 P).map y = ((a.map d3.ι.symm).map fun z => X - C z).prod := by rw [hQa, map_prod_iota]
  have hmon : ((H1 P).map y).Monic := by
    rw [hQy]; exact monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  set n := ((H1 P).map y).natDegree with hn
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  have : FiniteDimensional ℚ d6.Mt := ArtinGaloisProofs.PolarizedExtensionReduction.finiteDimensional_Mt₂
  haveI : NumberField d1.L := ⟨⟩
  haveI : NumberField K0 := ArtinGaloisProofs.TameLinkPieces.nfLe hSol.1
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P
  obtain ⟨m, M, hM1, hM2⟩ := h6 P f hP hp hf φ hφ
  rw [Polynomial.map_map] at hM1
  have hcm : ((H1 P).map c).Monic := hM1 ▸ M.charpoly_monic
  have hcdeg : ((H1 P).map c).natDegree = m := by
    rw [← hM1, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hnm : n = m := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have h1 : ‖y ((H1 P).coeff n)‖ = 1 := by rw [← coeff_map, hmon.coeff_natDegree, norm_one]
      have h2 : c ((H1 P).coeff n) = 0 := by
        rw [← coeff_map]; exact coeff_eq_zero_of_natDegree_lt (hcdeg ▸ hlt)
      have := red2 ((H1 P).coeff n) (by rw [h2, norm_zero]; exact one_pos)
      rw [h1] at this; exact lt_irrefl _ this
    · by_contra hlt
      push Not at hlt
      have h1 : ‖c ((H1 P).coeff m)‖ = 1 := by rw [← coeff_map, ← hcdeg, hcm.coeff_natDegree, norm_one]
      have h2 : y ((H1 P).coeff m) = 0 := by
        rw [← coeff_map]; exact coeff_eq_zero_of_natDegree_lt hlt
      have := red1 ((H1 P).coeff m) (by rw [h2, norm_zero]; exact one_pos)
      rw [h1] at this; exact lt_irrefl _ this
  set Qm : T1[X] := X ^ n + ∑ i : Fin n, C ((H1 P).coeff i) * X ^ (i : ℕ) with hQm
  have hQmM : Qm.Monic := monic_trunc n _
  have hmapY : Qm.map y = (H1 P).map y := by
    ext k
    rw [coeff_map, hQm, coeff_trunc, coeff_map]
    split_ifs with h1 h2
    · subst h1; rw [map_one, ← coeff_map]; exact hmon.coeff_natDegree.symm
    · rfl
    · rw [map_zero, ← coeff_map]; symm; apply coeff_eq_zero_of_natDegree_lt; omega
  have hmapC : Qm.map c = (H1 P).map c := by
    ext k
    rw [coeff_map, hQm, coeff_trunc, coeff_map]
    split_ifs with h1 h2
    · subst h1; rw [map_one, ← coeff_map, hnm, ← hcdeg]; exact hcm.coeff_natDegree.symm
    · rfl
    · rw [map_zero, ← coeff_map]; symm; apply coeff_eq_zero_of_natDegree_lt; omega
  set Cm := ArtinGaloisProofs.GermFrobeniusPower.comp n Qm
  have hPy : (Cm ^ f).charpoly.map y = ((ArtinGaloisProofs.GermFrobeniusPower.comp n ((H1 P).map y)) ^ f).charpoly := by
    rw [← Matrix.charpoly_map, Matrix.map_pow, ArtinGaloisProofs.GermFrobeniusPower.comp_map y n hQmM, hmapY]
  have hPc : (Cm ^ f).charpoly.map c = (M ^ f).charpoly := by
    rw [← Matrix.charpoly_map, Matrix.map_pow, ArtinGaloisProofs.GermFrobeniusPower.comp_map c n hQmM, hmapC]
    have h := ArtinGaloisProofs.GermFrobeniusPower.charpoly_comp hcm
    rw [hcdeg, ← hnm] at h
    exact ArtinGaloisProofs.PolarizedExtensionReduction.charpoly_pow_congr (K := AutomorphyLiftingStatement.Ql p) (h.trans hM1.symm) f
  set ψs : Multiset (AutomorphyLiftingStatement.Ql p) :=
    Finset.univ.val.map fun a => ((d8.ψ ((d8.s a)⁻¹ * φ⁻¹ * d8.s a)).val 0 0 : AutomorphyLiftingStatement.Ql p) with hψs
  have hnear : Near ((M ^ f).charpoly - (X - C 1) ^ ψs.card) := by
    have h := near_prod ψs (by
      intro w hw
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hw
      exact hPs p d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ hSol φ hφ.1 a)
    rw [hM2]
    simpa [hψs, Multiset.map_map, Function.comp_def] using h
  have hB : ∀ (g : T1 →+* AutomorphyLiftingStatement.Ql p), ((X - C 1) ^ ψs.card : T1[X]).map g = (X - C 1) ^ ψs.card := by
    intro g; simp [Polynomial.map_pow, Polynomial.map_sub]
  have key : Near ((Cm ^ f).charpoly.map y - (X - C 1) ^ ψs.card) := by
    intro k
    rw [← hB y, ← Polynomial.map_sub, coeff_map]
    apply red2
    rw [← coeff_map, Polynomial.map_sub, hB c, hPc]
    exact hnear k
  have hRm : ((Cm ^ f).charpoly.map y).Monic := (Matrix.charpoly_monic _).map y
  have hRi : HasIntegralCoeffs₇ ((Cm ^ f).charpoly.map y) := fun k => by rw [coeff_map]; exact hyI _
  have hroot : ((Cm ^ f).charpoly.map y).IsRoot (z ^ f) := by
    have hr : ((Cm ^ f).charpoly.map y).roots = ((H1 P).map y).roots.map (· ^ f) := by
      rw [hPy, eigPow, ArtinGaloisProofs.GermFrobeniusPower.charpoly_comp hmon]
    have hmem : z ^ f ∈ ((Cm ^ f).charpoly.map y).roots := by
      rw [hr]; exact Multiset.mem_map_of_mem _ hz
    exact (mem_roots hRm.ne_zero).1 hmem
  exact root_near_one hRm hRi ψs.card key hroot

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
