import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.IntermediateCuspidal
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.TestElement
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeValueField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

theorem reach_le' {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => obtain ⟨e, he⟩ := h2; exact ih.trans he.1

theorem isTotallyComplex_K₂ {B : Base} (D : Datum B) : IsTotallyComplex D.K := by
  let _ : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra B.E D.K

theorem exists_place_lies_of_isMaximal (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) : ∃ w : RamanujanSelberg.Pl K, Lies P w := by
  have := hP
  have hm : (P.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 K), hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩,
    hP, rfl⟩

theorem absNorm_le' {F : Fld} [NumberField F] (q : RamanujanSelberg.Pl F) {l : ℕ} (hl : l ≠ 0) (h : (l : 𝓞 F) ∈ q.asIdeal) :
    Ideal.absNorm q.asIdeal ≤ l ^ Module.finrank ℚ F := by
  have hle : Ideal.span {(l : 𝓞 F)} ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 h
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  have e : Ideal.absNorm (Ideal.span {(l : 𝓞 F)}) = l ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)), Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hl) _) (e ▸ hd)

theorem nat_mem_under {A : Fld} [NumberField A] {P : Ideal Zb} (n : ℕ) :
    (n : 𝓞 A) ∈ P.under (𝓞 A) ↔ (n : Zb) ∈ P := by
  rw [Ideal.under, Ideal.mem_comap, map_natCast]

theorem above {B : Base} {D D' : Datum B} (hK : D.K ≤ D'.K) (hS0 : D'.S0p) (w : RamanujanSelberg.Pl D.K)
    (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) : ∃ (w' : RamanujanSelberg.Pl D'.K) (f : ℕ), LiesOverWithResidueDegree w' w f ∧ 0 < f ∧
      f ≤ Module.finrank ℚ D'.K ∧ (B.p : 𝓞 D'.K) ∉ w'.asIdeal ∧ Off D' fun _ => w' := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8T_tower.exists_lies w
  obtain ⟨w', hw'⟩ := exists_place_lies_of_isMaximal D'.K hP.1
  have hov : PlaceLiesAbove w' w := ⟨P, hP.1, hw'.2, hP.2⟩
  have hpu : w = ArtinGaloisProofs.F8T_tower.pu hK w' := ArtinGaloisProofs.F8T_tower.eq_placeUnder_of_liesOver hK hov
  have hod : LiesOverWithResidueDegree w' w (ArtinGaloisProofs.F8T_tower.dg hK w') := hpu ▸ ArtinGaloisProofs.F8T_tower.liesOverWithResidueDegree_pu hK w'
  have hmem : ∀ n : ℕ, (n : 𝓞 D'.K) ∈ w'.asIdeal ↔ (n : 𝓞 D.K) ∈ w.asIdeal := fun n => by
    rw [← hw'.2, ← hP.2, nat_mem_under, nat_mem_under]
  have hp' : (B.p : 𝓞 D'.K) ∉ w'.asIdeal := fun h => hw ((hmem _).1 h)
  refine ⟨w', _, hod, ArtinGaloisProofs.F8T_tower.residueDegree_pos₄ hK w', ?_, hp', ?_⟩
  · set N := Ideal.absNorm w.asIdeal
    have hN1 : 1 < N := NumberField.HeightOneSpectrum.one_lt_absNorm w
    have hNm : (N : 𝓞 D'.K) ∈ w'.asIdeal := (hmem N).2 (Ideal.absNorm_mem _)
    have h1 := absNorm_le' w' (by omega) hNm
    rw [hod.2] at h1
    exact (Nat.pow_le_pow_iff_right hN1).1 h1
  · refine ArtinGaloisProofs.F9_one.off_of w' fun ⟨v, hv, Q, hQ, h1, h2⟩ => hp' ?_
    have hvp := (hS0 v).1 hv
    rw [← h1, nat_mem_under]
    rw [← h2, nat_mem_under] at hvp
    exact hvp

end ArtinGaloisProofs.SatakeValueField
