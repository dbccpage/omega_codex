import Gln.ArtinConjecture.GaloisFields.NumberFields.MarkedLimitPrimes.LocalData
import Gln.ArtinConjecture.GaloisFields.NumberFields.MarkedLimitPrimes.ResidueDegree
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModels.ModelFromMarkedPrimes
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open ArtinSoluble ArtinSoluble.Main Filter NumberField
open scoped Pointwise

namespace ArtinGaloisProofs.MarkedLimitPrimes

theorem deg_neg_one {F : DworkFamily.St.Fld} [NumberField F] (u : RamanujanSelberg.Pl F) : ∃ Φ : (LocalCorrespondence.lf u).W, LocalCorrespondence.LF.deg Φ = -1 := by
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.ArtinInductionFamilies.exists_over F u
  obtain ⟨-, -, -, -, w, -, -, -, hw, -⟩ := ArtinGaloisProofs.ArtinFiniteLevels.point u i hi
  refine ⟨w⁻¹, ?_⟩
  have : LocalCorrespondence.LF.deg w⁻¹ = -LocalCorrespondence.LF.deg w := rfl
  rw [this, hw]

theorem deg_one {F : DworkFamily.St.Fld} [NumberField F] (u : RamanujanSelberg.Pl F) : LocalCorrespondence.LF.deg (1 : (LocalCorrespondence.lf u).W) = 0 := rfl

end ArtinGaloisProofs.MarkedLimitPrimes

open ArtinGaloisProofs.MarkedLimitPrimes in
theorem ArtinGalois.ModelFromMarkedPrimes.marksEx_holds : ArtinGalois.ModelFromMarkedPrimes.MarksEx := by
  unfold ArtinGalois.ModelFromMarkedPrimes.MarksEx
  intro B Δ c G _ S hS q hqR hq
  have hK : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal G.D.K := hS.K
  obtain ⟨h0, v0, hw⟩ := q.w.exists_eq_smul_ofSeq
  obtain ⟨s, hs⟩ := LimitField.exists_ofSeq S.K h0⁻¹
  rw [inv_inv] at hs
  set g : 𝔾 B.p := (h0 * ofSeq B.p s)⁻¹ with hg_def
  have hgK : g ∈ S.K := inv_mem hs
  set v : ℕ → QPlace := fun m => (s m)⁻¹ • v0 m with hv_def
  have hgw : g • q.w = Place.ofSeq B.p v := by
    rw [hw, smul_smul, hg_def, mul_inv_rev, inv_mul_cancel_right, ← map_inv, Place.ofSeq_smul]; rfl
  have hmov : (Place.ofSeq B.p v).IsMoving := hgw ▸ Place.isMoving_smul.2 hq.moving
  have hτ : g * q.τ * g⁻¹ ∈ (Place.ofSeq B.p v).I := by
    rw [← hgw, Place.mem_I_smul]; simpa [mul_assoc] using hq.isTau.1.1
  have hτK : g * q.τ * g⁻¹ ∈ S.K := mul_mem (mul_mem hgK hq.isTau.1.2) (inv_mem hgK)
  have hφ' : (Place.ofSeq B.p v).IsFrob S.K (g * q.φ * g⁻¹) := hgw ▸ hq.isFrob.smul hgK
  obtain ⟨t, ht, htq⟩ := inertia_range hmov hτ
  choose fr hfr using fun m => (v m).exists_isFrob
  have hQ := Place.isFrobQ_ofSeq (p := B.p) hfr
  set r := (Place.ofSeq B.p v).resDeg S.K with hr_def
  obtain ⟨y, hyK, hy⟩ := (Place.Aux.resDeg_dvd_iff hQ S.K r).1 dvd_rfl
  have hyF : (Place.ofSeq B.p v).IsFrob S.K y := ⟨hyK, ofSeq B.p fr, hQ, hy⟩
  have h2 := hyF.isFrob_iff.1 hφ'
  have h3 : ((ofSeq B.p fr) ^ r)⁻¹ * (g * q.φ * g⁻¹) ∈ (Place.ofSeq B.p v).I := by
    simpa [mul_assoc] using mul_mem hy h2.1
  obtain ⟨t', ht', ht'q⟩ := inertia_range hmov h3
  set f : ℕ → GQ := fr ^ r * t' with hf_def
  have hfq : ofSeq B.p f = g * q.φ * g⁻¹ := by
    rw [hf_def, map_mul, map_pow, ht'q, mul_inv_cancel_left]
  have hfK : ofSeq B.p f ∈ S.K := hfq ▸ hφ'.1
  have evt := ev_of_mem G.D.K hK (htq ▸ hτK)
  have evf := ev_of_mem G.D.K hK hfK
  have hN := norm_eq G.D.K S.K hK hmov hfr
  have hR : Place.ofSeq B.p v ∈ S.R := hgw ▸ S.R_primeSet.stable g (S.K_galois.le hgK) q.w hqR
  obtain ⟨j, hj⟩ := (hS.R v).1 hR
  let w : ℕ → RamanujanSelberg.Pl G.D.K := fun n => haveI := (v n).isMaximal; CharactersWithLocalConditions.placeUnderMaximalIdeal₃ G.D.K (v n).ideal
  have hwP : ∀ n, (v n).ideal.under (𝓞 G.D.K) = (w n).asIdeal := fun n => rfl
  have loc : ∀ n, ∃ τn Φn : (LocalCorrespondence.lf (w n)).W, LocalCorrespondence.LF.deg τn = 0 ∧ LocalCorrespondence.LF.deg Φn = -1 ∧
      (t n ∈ DworkFamily.St.Gal G.D.K → f n ∈ DworkFamily.St.Gal G.D.K →
        Nat.card (𝓞 G.D.K ⧸ (v n).ideal.under (𝓞 G.D.K)) = (v n).char ^ r →
        ∃ i : DworkFamily.St.Qb →+* (LocalCorrespondence.lf (w n)).Kb, RegularReciprocity.St.Over (w n) i ∧
          (∀ u g', RegularReciprocity.St.IsWeilGroupImage i u g' → g' ∈ (v n).D) ∧ RegularReciprocity.St.IsWeilGroupImage i τn (t n) ∧ RegularReciprocity.St.IsWeilGroupImage i Φn (f n)) := by
    intro n
    by_cases hgood : t n ∈ DworkFamily.St.Gal G.D.K ∧ f n ∈ DworkFamily.St.Gal G.D.K ∧
        Nat.card (𝓞 G.D.K ⧸ (v n).ideal.under (𝓞 G.D.K)) = (v n).char ^ r
    · haveI := (v n).isMaximal
      obtain ⟨i, hi, hstab, hI, hF⟩ := local_data (w n) (v n).ideal (hwP n)
      obtain ⟨τn, hτ0, hτi⟩ := hI (t n) (ht n) hgood.1
      obtain ⟨Φn, hΦ0, hΦi⟩ := hF (f n) hgood.2.1 fun x => by
        rw [← card_eq_absNorm (w n) (v n).ideal (hwP n), hgood.2.2]
        exact act_frob_inertia (hfr n) (ht' n) r x
      refine ⟨τn, Φn, hτ0, hΦ0, fun _ _ _ => ⟨i, hi, fun u g' hg' => ?_, hτi, hΦi⟩⟩
      exact MulAction.mem_stabilizer_iff.2 (QPlace.ext (by rw [QPlace.smul_ideal]; exact hstab u g' hg'))
    · obtain ⟨Φn, hΦ⟩ := deg_neg_one (w n)
      exact ⟨1, Φn, deg_one (w n), hΦ, fun a b d => absurd ⟨a, b, d⟩ hgood⟩
  choose τn Φn hτ0 hΦ0 hloc using loc
  refine ⟨j, w, τn, Φn, hj.mono fun n hn => ⟨(v n).ideal, hn.1, hwP n, hn.2⟩,
    fun n => ⟨hτ0 n, hΦ0 n⟩, v, t, f, ⟨g, (hK g).1 hgK, ?_⟩, ?_⟩
  · exact Marked.ext (by simpa using hgw) (by simpa using htq.symm) (by simpa using hfq.symm)
  · filter_upwards [evt, evf, hN] with n h1 h2 h3
    exact ⟨⟨(v n).isMaximal, hwP n⟩, hloc n h1 h2 h3⟩
