import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.PlacesOverP

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UniqueSmallPlace
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGaloisProofs.F10_two (under_mono)
open ArtinGaloisProofs.DescentsExistUnique (plU lies_place_under lies_unique exists_lies)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem core [NumberField ↥(D.kF ⊔ A.M)] (t : Fin D.N → RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (ht : Function.Injective t)
    (Q : Ideal Zb) (hQ : Q.IsMaximal) (hp : (B.p : Zb) ∈ Q) (hE : LieOverSamePlace B.E Q A.Pv)
    (hov : ∀ j, ∃ P, Lies P (t j) ∧ LieOverSamePlace D.kF P Q)
    (hall : ∀ P : Ideal Zb, P.IsMaximal → LieOverSamePlace D.kF P Q → ∃ j, Lies P (t j)) :
    ∃ σ : Equiv.Perm (Fin D.N), ∀ j, (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ (t (σ j)).asIdeal ∧
      (∀ v : RamanujanSelberg.Pl D.F, v.asIdeal = Q.under (𝓞 D.F) → PlaceLiesAbove (t (σ j)) v) ∧
      (∀ P, Lies P (t (σ j)) → ¬ LieOverSamePlace A.Gv P (A.c0 • A.Pv)) ∧
      (ArtinGalois.Fam.DescentLocalUnramified.Small A (t (σ j)) ↔ (j = lastIndex₂ D ∧ LieOverSamePlace D.kk Q A.Pv)) := by
  have hkk : D.kk ≤ D.kF := D.hkk
  have hEG : B.E ≤ A.Gv := A.hE.trans A.hGv.1
  have hlie : ∀ j P, Lies P (t j) → LieOverSamePlace D.kF P Q := fun j P hP => by
    obtain ⟨P1, h1, h2⟩ := hov j
    exact (under_mono (hkF A) (show LieOverSamePlace (D.kF ⊔ A.M) P P1 from hP.2.trans h1.2.symm)).trans h2
  have gen : ∀ j, (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ (t j).asIdeal ∧
      (∀ v : RamanujanSelberg.Pl D.F, v.asIdeal = Q.under (𝓞 D.F) → PlaceLiesAbove (t j) v) ∧
      (∀ P, Lies P (t j) → ¬ LieOverSamePlace A.Gv P (A.c0 • A.Pv)) ∧
      (ArtinGalois.Fam.DescentLocalUnramified.Small A (t j) → LieOverSamePlace D.kk Q A.Pv) := by
    intro j
    obtain ⟨P, hP, hPQ⟩ := hov j
    refine ⟨?_, fun v hv => ⟨P, hP.1, hP.2, ?_⟩, fun P' hP' h => ?_, ?_⟩
    · rw [← hP.2, natCast_under, ← natCast_under (k := D.kF),
        show P.under (𝓞 D.kF) = Q.under (𝓞 D.kF) from hPQ, natCast_under]
      exact hp
    · exact (under_mono (base_field_le_compositum (D := D)) hPQ).trans hv.symm
    · exact not_c0 A A.hPv.1 (prime_mem_Pv A)
        ((hE.symm.trans (under_mono (E_le_compositum (D := D)) (hlie j P' hP')).symm).trans (under_mono hEG h))
    · rintro ⟨P', hP', h⟩
      exact (under_mono hkk (hlie j P' hP')).symm.trans (under_mono A.hGv.1 h)
  by_cases hin : LieOverSamePlace D.kk Q A.Pv
  · obtain ⟨P0, hP0, h0kF, h0s, huni⟩ := A.small Q ⟨hQ, hin.trans A.hPv.2⟩
    obtain ⟨j0, hj0⟩ := hall P0 hP0 h0kF.symm
    refine ⟨Equiv.swap (lastIndex₂ D) j0, fun j => ⟨(gen _).1, (gen _).2.1, (gen _).2.2.1, ?_, ?_⟩⟩
    · rintro ⟨P, hP, hs⟩
      refine ⟨?_, hin⟩
      have h := huni P hP.1 (hlie _ P hP).symm hs
      have e : Equiv.swap (lastIndex₂ D) j0 j = j0 :=
        ht (HeightOneSpectrum.ext ((hP.2.symm.trans h.symm).trans hj0.2))
      exact (Equiv.swap (lastIndex₂ D) j0).injective (e.trans (Equiv.swap_apply_left _ _).symm)
    · rintro ⟨rfl, -⟩
      rw [Equiv.swap_apply_left]
      exact ⟨P0, hj0, h0s⟩
  · exact ⟨1, fun j => ⟨(gen _).1, (gen _).2.1, (gen _).2.2.1, fun h => absurd ((gen _).2.2.2 h) hin,
      fun h => absurd h.2 hin⟩⟩

theorem abP_iff_samePlace (K1 : Fld) [NumberField K1] (hK : D.kF ≤ K1) {w : RamanujanSelberg.Pl K1} {P0 : Ideal Zb} (h0 : Lies P0 w) :
    (D.noR K1 hK).AbP w ↔ LieOverSamePlace B.E P0 A.Pv := by
  have hEK : B.E ≤ K1 := (E_le_compositum (D := D)).trans hK
  constructor
  · rintro ⟨e, ⟨P, hP, hP1, hP2⟩, he⟩
    have h1 : LieOverSamePlace B.E P0 P := under_mono hEK (h0.2.trans hP1.symm)
    refine h1.trans ?_
    show P.under (𝓞 B.E) = A.Pv.under (𝓞 B.E)
    rw [hP2]
    ext x
    rw [he x, mem_Pv_under_iff_norm_lt_one A]
    rfl
  · intro h
    haveI := h0.1
    refine ⟨plU B.E P0, ⟨P0, h0.1, h0.2, rfl⟩, fun x => ?_⟩
    show x ∈ P0.under (𝓞 B.E) ↔ _
    rw [show P0.under (𝓞 B.E) = A.Pv.under (𝓞 B.E) from h, mem_Pv_under_iff_norm_lt_one A]
    rfl

theorem in_iff (K1 : Fld) [NumberField K1] (hK : D.kF ≤ K1) {w : RamanujanSelberg.Pl K1} {P0 Q : Ideal Zb} (h0 : Lies P0 w)
    (hQ : Q.IsMaximal) (hp : (B.p : Zb) ∈ Q) (hE : LieOverSamePlace B.E Q A.Pv) (hF : LieOverSamePlace D.F P0 Q) :
    (D.noR K1 hK).LiesAbovePlaceSet₂ D.P w ↔ LieOverSamePlace D.kk Q A.Pv := by
  haveI : NumberField ↥D.kF := by
    have : FiniteDimensional ℚ ↥D.kF := by unfold Datum.kF; infer_instance
    exact ⟨⟩
  have hkk : D.kk ≤ D.kF := D.hkk
  have hP : D.P = {v | ∃ w : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w v ∧
      (∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ Ind (B.jp.comp (algebraMap B.E Qb)) e) ∧ PlaceLiesAbove w D.vv} := if_pos A.usesPlaceSet
  constructor
  · rintro ⟨v, hv, P, hP', hPw, hPv⟩
    rw [hP] at hv
    obtain ⟨u, ⟨Pa, hPa, hPa1, hPa2⟩, ⟨e, ⟨Pe, hPe, hPe1, hPe2⟩, he⟩, ⟨Pb, hPb, hPb1, hPb2⟩⟩ := hv
    have hPF : LieOverSamePlace D.F P P0 := under_mono ((base_field_le_compositum (D := D)).trans hK) (hPw.trans h0.2.symm)
    have hFa : LieOverSamePlace D.F Q Pa := (hF.symm.trans hPF.symm).trans (hPv.trans hPa2.symm)
    have hEa : LieOverSamePlace B.E Q Pa := by
      refine hE.trans (Eq.symm ?_)
      refine (under_mono (E_le_compositum (D := D)) (show LieOverSamePlace D.kF Pa Pe from hPa1.trans hPe1.symm)).trans ?_
      show Pe.under (𝓞 B.E) = A.Pv.under (𝓞 B.E)
      rw [hPe2]
      ext x
      rw [he x, mem_Pv_under_iff_norm_lt_one A]
      rfl
    exact ((under_mono hkk (samePlace_kF_of_samePlace A hQ hPa hp hFa hEa)).trans
      (under_mono hkk (show LieOverSamePlace D.kF Pa Pb from hPa1.trans hPb1.symm))).trans (hPb2.trans A.hPv.2.symm)
  · intro h
    haveI := h0.1
    haveI := hQ
    refine ⟨plU D.F P0, ?_, P0, h0.1, h0.2, rfl⟩
    rw [hP]
    refine ⟨plU D.kF Q, ⟨Q, hQ, rfl, hF.symm⟩, ⟨plU B.E Q, ⟨Q, hQ, rfl, rfl⟩, fun x => ?_⟩,
      ⟨Q, hQ, rfl, h.trans A.hPv.2⟩⟩
    show x ∈ Q.under (𝓞 B.E) ↔ _
    rw [show Q.under (𝓞 B.E) = A.Pv.under (𝓞 B.E) from hE, mem_Pv_under_iff_norm_lt_one A]
    rfl

end ArtinGaloisProofs.UniqueSmallPlace

open ArtinGaloisProofs.UniqueSmallPlace ArtinGalois.Data ArtinGalois.Fam in
open ArtinGaloisProofs.F10_two (under_mono) in
open ArtinGaloisProofs.DescentsExistUnique (plU exists_lies) in
theorem ArtinGalois.Fam.DescentLocalUnramified.smallPlacesAboveP_holds : ArtinGalois.Fam.DescentLocalUnramified.SmallPlacesAboveP := by
  unfold ArtinGalois.Fam.DescentLocalUnramified.SmallPlacesAboveP
  intro B D A hnf K1 _ h w hw y t hinj hyu hcov hab hnab
  obtain ⟨P0, h0⟩ := exists_lies w
  haveI := h0.1
  have hK : D.kF ≤ K1 := h.1.1
  haveI : NumberField ↥D.kF := by
    have : FiniteDimensional ℚ ↥D.kF := by unfold Datum.kF; infer_instance
    exact ⟨⟩
  have hp0 : (B.p : DworkFamily.St.Zb) ∈ P0 := by
    rw [← natCast_under (k := K1), h0.2]; exact hw
  have hyl : ∀ j, ∃ P, Lies P (y j) ∧ LieOverSamePlace D.kF P P0 := fun j => by
    obtain ⟨P, hP, h1, h2⟩ := hyu j (plU D.kF P0) ⟨P0, h0.1, h0.2, rfl⟩
    exact ⟨P, ⟨hP, h1⟩, h2⟩
  have hyc : ∀ P : Ideal DworkFamily.St.Zb, P.IsMaximal → LieOverSamePlace D.kF P P0 → ∃ j, Lies P (y j) := fun P hP hs => by
    haveI := hP
    obtain ⟨j, hj⟩ := hcov (plU (D.kF ⊔ A.M) P) ⟨plU D.kF P0, ⟨P0, h0.1, h0.2, rfl⟩, ⟨P, hP, rfl, hs⟩⟩
    exact ⟨j, hj ▸ ⟨hP, rfl⟩⟩
  have hvv : ∀ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v → v.asIdeal = P0.under (𝓞 D.F) := by
    rintro v ⟨P, -, h1, h2⟩
    exact h2.symm.trans (under_mono ((base_field_le_compositum (D := D)).trans hK) (h1.trans h0.2.symm))
  by_cases hA : (D.noR K1 h.1.1).AbP w
  · obtain rfl := hab hA
    have hE := (abP_iff_samePlace A K1 hK h0).1 hA
    obtain ⟨σ, hσ⟩ := core A _ hinj P0 h0.1 hp0 hE hyl hyc
    exact ⟨σ, fun j => ⟨(hσ j).1, fun v hv => (hσ j).2.1 v (hvv v hv), (hσ j).2.2.1,
      (hσ j).2.2.2.trans (and_congr_right' (in_iff A K1 hK h0 h0.1 hp0 hE rfl).symm)⟩⟩
  · have hE : LieOverSamePlace B.E (A.c0 • P0) A.Pv :=
      (two A h0.1 hp0).resolve_left fun hh => hA ((abP_iff_samePlace A K1 hK h0).2 hh)
    have ht := hnab hA
    have hc := hkF A
    have htinj : Function.Injective t := fun i j e => hinj <| by
      obtain ⟨P, hP, -⟩ := hyl i
      obtain ⟨P', hP', -⟩ := hyl j
      have h1 : LieOverSamePlace (D.kF ⊔ A.M) (A.c0 • P) (A.c0 • P') :=
        (ht i P hP).2.trans ((congrArg (·.asIdeal) e).trans (ht j P' hP').2.symm)
      have h2 := same_c0 A le_rfl h1
      rw [conj_smul_conj_smul_ideal, conj_smul_conj_smul_ideal] at h2
      exact HeightOneSpectrum.ext (hP.2.symm.trans (h2.trans hP'.2))
    have htl : ∀ j, ∃ P, Lies P (t j) ∧ LieOverSamePlace D.kF P (A.c0 • P0) := fun j => by
      obtain ⟨P, hP, hs⟩ := hyl j
      exact ⟨_, ht j P hP, same_c0 A hc hs⟩
    have htc : ∀ P : Ideal DworkFamily.St.Zb, P.IsMaximal → LieOverSamePlace D.kF P (A.c0 • P0) → ∃ j, Lies P (t j) := fun P hP hs => by
      obtain ⟨j, hj⟩ := hyc _ (max_smul A.c0 hP) (by
        have h2 := same_c0 A hc hs
        rwa [conj_smul_conj_smul_ideal] at h2)
      have h3 := ht j _ hj
      rw [conj_smul_conj_smul_ideal] at h3
      exact ⟨j, h3⟩
    have hm := max_smul A.c0 h0.1
    have hp1 := p_smul A.c0 hp0
    obtain ⟨σ, hσ⟩ := core A t htinj _ hm hp1 hE htl htc
    exact ⟨σ, fun j => ⟨(hσ j).1, fun v hv => (hσ j).2.1 v ((hvv v hv).trans (sameF A P0).symm), (hσ j).2.2.1,
      (hσ j).2.2.2.trans (and_congr_right' (in_iff A K1 hK h0 hm hp1 hE (sameF A P0).symm).symm)⟩⟩
