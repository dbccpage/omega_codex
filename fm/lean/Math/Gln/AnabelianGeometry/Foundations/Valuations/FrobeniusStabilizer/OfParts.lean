import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.ProPElements
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.OneClass

noncomputable section

namespace PadicSections
namespace G

open HE in
theorem frobeniusPartnerConjStabilizer_of_parts (hUq : ProfinitePowerUnique) (hCm : ProfinitePowersCommute)
    (hPM : PrimaryPartsOfCommutingProduct) (hNC : PrimaryPartCommutesOfConjPow) (hNP : ConjPowOnCyclicClosure)
    (hPO : ProROfOpenNormal) (hIC : InertiaFixesConstants) (hFD : FrobeniusDegreeOnConstants)
    (hQM : FixedPrimitiveRootCongruence) (hTop : InertialAtTopTrivial) (hG0 : LevelZeroGroupEqFixing) (hDU : ConstantDegreeUnique) :
    FrobeniusPartnerConjStabilizer := by
  intro p l _ hl hpl ka K _ _ _ _ _ hF D hSR io ch hKO m t ht htk e1 MD hC hN1 hN2 hComm hN4
    hK3 s ta W hSyl hSv
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨_, hDat, _, hThetaPointConjugateUpToTwist, _, _, hC3, _⟩ := hC
  obtain ⟨hCCeq, h01, hdeg', _, _⟩ := hDat
  obtain ⟨hTG', hCp', hTD'⟩ := h01.prof'
  obtain ⟨hTG, hCp, hTD⟩ := h01.isProfinite₂
  obtain ⟨_, hOm, _⟩ := hSR
  obtain ⟨_, _, _, _, _, _, hKmono, hKfd, _, z0, hz0, hz0p⟩ := hOm
  have : FiniteDimensional K (D.Km m) := (hKfd m).1
  have hHo : IsOpen ((D.Km m).fixingSubgroup : Set (GK K)) := IntermediateField.fixingSubgroup_isOpen (D.Km m)
  obtain ⟨htaH, htaI, htaL, _⟩ := hSyl
  obtain ⟨x, hx1, hxW, hxCC0, _⟩ := hSv
  have hmem : ∀ (g : (D.Km m).fixingSubgroup) (y : RatFuncZModGaloisGroup p), (g, y) ∈ MD.CC ↔ ((g : GK K), y) ∈ PartnerPairLimitSetLevelZero p D e1 t m := by
    intro g y; rw [hCCeq]; exact Iff.rfl
  have hs : s ≠ ⊤ := by
    rintro rfl
    have h1 : ta = 1 := hTop K ta htaI
    have : ((1 : (D.Km m).fixingSubgroup), x) ∈ MD.CC := by
      rw [hmem]; rw [h1] at hxCC0; simpa using hxCC0
    exact hx1 (h01.one x this)
  have hWt : W ≠ ⊤ := by
    rintro rfl; exact hx1 (hTop _ x hxW)
  obtain ⟨ta', _, _, _, hcl, ph, hphH, n, hFr, hrel⟩ := hN4 _ hHo s hs ta htaH htaI htaL
  have : T2Space (GK K) := krullTopology_t2
  have hrelta : ph * ta * ph⁻¹ = ta ^ (p ^ n) := hNP (GK K) ph ta ta' (p ^ n) hrel hcl
  have hz0m : z0 ∈ D.Km m := hKmono (Nat.zero_le m) hz0
  have hcop : Nat.Coprime p (if l = 2 then 4 else l) := by
    split_ifs with h2
    · subst h2
      have : Nat.Coprime p 2 := (Nat.coprime_primes (Fact.out) Nat.prime_two).mpr hpl
      simpa using Nat.Coprime.pow_right 2 this
    · exact (Nat.coprime_primes Fact.out hl).mpr hpl
  obtain ⟨hz0k, hz0q⟩ := hQM p K _ z0 hcop hz0p
  have hq : p ^ n ≡ 1 [MOD (if l = 2 then 4 else l)] := by
    apply hz0q n
    have h1 := (hFD p K ph s n hFr).1 z0 hz0k
    have h2 : ph z0 = z0 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hphH z0 hz0m
    exact h1.symm.trans h2
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes (p + l + 1)
  have hrp : r ≠ p := by omega
  have hrl : r ≠ l := by omega
  let pt₁ : ℕ → (D.Km m).fixingSubgroup → (D.Km m).fixingSubgroup := fun r g =>
    if hr : r.Prime then Classical.choose (ProfiniteIntIdempotent.powEx g (ProfiniteIntIdempotent.eR hr)) else g
  let pt : ℕ → RatFuncZModGaloisGroup p → RatFuncZModGaloisGroup p := fun r g =>
    if hr : r.Prime then Classical.choose (ProfiniteIntIdempotent.powEx g (ProfiniteIntIdempotent.eR hr)) else g
  have hpt₁ : ∀ r (hr : r.Prime) g, IsProfinitePow g (ProfiniteIntIdempotent.eR hr) (pt₁ r g) := by
    intro r hr g; dsimp only [pt₁]; rw [dif_pos hr]
    exact Classical.choose_spec (ProfiniteIntIdempotent.powEx g (ProfiniteIntIdempotent.eR hr))
  have hpt : ∀ r (hr : r.Prime) g, IsProfinitePow g (ProfiniteIntIdempotent.eR hr) (pt r g) := by
    intro r hr g; dsimp only [pt]; rw [dif_pos hr]
    exact Classical.choose_spec (ProfiniteIntIdempotent.powEx g (ProfiniteIntIdempotent.eR hr))
  have hpt₁n : ∀ r, ¬ r.Prime → ∀ g, pt₁ r g = g := by
    intro r hr g; dsimp only [pt₁]; rw [dif_neg hr]
  have hptn : ∀ r, ¬ r.Prime → ∀ g, pt r g = g := by
    intro r hr g; dsimp only [pt]; rw [dif_neg hr]
  have hself : ∀ r z, Commute (pt r z) z := by
    intro r z
    by_cases hr : r.Prime
    · exact hCm (RatFuncZModGaloisGroup p) z _ z (ProfiniteIntIdempotent.eR hr) ProfiniteInteger.one (hpt r hr z) (isProfinitePow_one z)
    · rw [hptn r hr]
  let Dw : Subgroup (RatFuncZModGaloisGroup p) :=
    { carrier := {y | CKeeps y W}
      mul_mem' := by
        intro a b ha hb c
        show (a * b) c ∈ W ↔ c ∈ W
        rw [AlgEquiv.mul_apply, ha, hb]
      one_mem' := by intro c; simp
      inv_mem' := by
        intro a ha c
        have e : a (a⁻¹ c) = c := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        have := ha (a⁻¹ c)
        rw [e] at this
        exact this.symm }
  let d : ConjugacyRelationDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p) := ⟨MD.CC, pt₁, pt, Unit, fun _ => Dw, fun r z => r.Prime → IsProRElement r z⟩
  have hd : d.ConjugacyDatumHypotheses {l, r} :=
    { onto := h01.onto
      parts := by
        intro r g y hgy
        show (pt₁ r g, pt r y) ∈ MD.CC
        by_cases hr : r.Prime
        · exact h01.pow g y _ _ (ProfiniteIntIdempotent.eR hr) hgy (hpt₁ r hr g) (hpt r hr y)
        · rw [hpt₁n r hr, hptn r hr]; exact hgy
      comm := by
        intro r s z
        show Commute (pt r z) (pt s z)
        by_cases hr : r.Prime
        · by_cases hs : s.Prime
          · exact hCm (RatFuncZModGaloisGroup p) z _ _ (ProfiniteIntIdempotent.eR hr) (ProfiniteIntIdempotent.eR hs) (hpt r hr z) (hpt s hs z)
          · rw [hptn s hs]; exact hself r z
        · rw [hptn r hr]; exact (hself s z).symm
      self := hself
      pro := by
        intro r z hr
        exact ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hr z _ (hpt r hr z)
      pro_conj := by
        intro r z c h hr
        exact isProRElement_conj (h hr) c
      n2 := by
        intro r' hr' z w y hzp hz1 hzD hyz
        have hr'' : r'.Prime ∧ r' ≠ p := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr'
          rcases hr' with rfl | rfl
          · exact ⟨hl, fun h => hpl h.symm⟩
          · exact ⟨hr, hrp⟩
        exact hComm r' hr''.1 hr''.2 z hz1 (fun N hN => hPO (RatFuncZModGaloisGroup p) r' z (hzp hr''.1) N hN) W hWt
          hzD y hyz }
  have hphH' := hphH
  have hrelH : (⟨ph, hphH⟩ : (D.Km m).fixingSubgroup) * ⟨ta, htaH⟩ * (⟨ph, hphH⟩ : (D.Km m).fixingSubgroup)⁻¹ =
      (⟨ta, htaH⟩ : (D.Km m).fixingSubgroup) ^ (p ^ n) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_pow]
    exact hrelta
  have htaLH : IsProRElement l (⟨ta, htaH⟩ : (D.Km m).fixingSubgroup) := proL_sub _ hHo htaH htaL
  have hphr := hpt₁ r hr ⟨ph, hphH⟩
  have hcomm : Commute (pt₁ r ⟨ph, hphH⟩) ⟨ta, htaH⟩ :=
    hNC _ r l hr hl hrl _ _ _ (p ^ n) hrelH hq htaLH hphr
  have hphrR : IsProRElement r (pt₁ r ⟨ph, hphH⟩) := ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hr _ _ hphr
  have hPMr := hPM _ r l hr hl hrl _ _ hcomm hphrR htaLH
  have hpr : pt₁ r (pt₁ r ⟨ph, hphH⟩ * ⟨ta, htaH⟩) = pt₁ r ⟨ph, hphH⟩ :=
    hUq _ _ _ _ (ProfiniteIntIdempotent.eR hr) (hpt₁ r hr _) hPMr.1
  have hpl' : pt₁ l (pt₁ r ⟨ph, hphH⟩ * ⟨ta, htaH⟩) = ⟨ta, htaH⟩ :=
    hUq _ _ _ _ (ProfiniteIntIdempotent.eR hl) (hpt₁ l hl _) hPMr.2
  have hxCC : ((⟨ta, htaH⟩ : (D.Km m).fixingSubgroup), x) ∈ MD.CC := (hmem _ x).mpr hxCC0
  have hone : ∀ g : (D.Km m).fixingSubgroup,
      ((IsProLElement l (g : GK K) ∧ (g : GK K) ∈ barPart (K := K) p (GLa l D m 0)) ∨
      (∃ r v : ℕ, r.Prime ∧ r ≠ p ∧ IsProLElement r (g : GK K) ∧ ∀ a : ProfiniteInteger, CDegIs p (g : GK K) a →
        ∀ (j : ℕ) (n : ℕ+), (n : ℕ) = r ^ (j + v + 1) → ((r ^ j : ℕ) : ZMod n) * ProfiniteInteger.res a n ≠ 0) ∨
      (∃ d : ℕ, 0 < d ∧ CDegIs p (g : GK K) (ProfiniteInteger.ofNat d))) →
      ∀ y y', (g, y) ∈ MD.CC → (g, y') ∈ MD.CC → IsConj y y' := by
    intro g hg y y' hy hy'
    have hgL : (g : GK K) ∈ GLa l D m 0 := by rw [hG0]; exact g.2
    rw [hmem] at hy hy'
    obtain ⟨c, y0, hy0, rfl⟩ := (hThetaPointConjugateUpToTwist m 0 le_rfl _ hgL y).mp hy
    obtain ⟨c', y1, hy1, rfl⟩ := (hThetaPointConjugateUpToTwist m 0 le_rfl _ hgL y').mp hy'
    obtain ⟨e, _, he⟩ := hC3 m 0 le_rfl _ hgL hg y0 hy0 y1 hy1
    rw [isConj_iff]
    refine ⟨c' * e * c⁻¹, ?_⟩
    rw [he]; group
  have h1ta : ∀ y y', ((⟨ta, htaH⟩ : (D.Km m).fixingSubgroup), y) ∈ MD.CC →
      ((⟨ta, htaH⟩ : (D.Km m).fixingSubgroup), y') ∈ MD.CC → IsConj y y' :=
    hone ⟨ta, htaH⟩ (Or.inl ⟨htaL, by unfold barPart; exact ⟨by rw [hG0]; exact htaH, hIC p K ta s htaI⟩⟩)
  have hxl : IsProRElement l x := by
    have hta_l : IsProfinitePow (⟨ta, htaH⟩ : (D.Km m).fixingSubgroup) (ProfiniteIntIdempotent.eR hl) ⟨ta, htaH⟩ := by
      have := (hPM (D.Km m).fixingSubgroup r l hr hl hrl 1 ⟨ta, htaH⟩ (Commute.one_left _) (proR_one r) htaLH).2
      simpa using this
    have hx' := h01.pow _ x _ (pt l x) (ProfiniteIntIdempotent.eR hl) hxCC hta_l (hpt l hl x)
    obtain ⟨c, hc⟩ := isConj_iff.mp (h1ta _ _ hx' hxCC)
    rw [← hc]; exact isProRElement_conj (ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hl x _ (hpt l hl x)) c
  have hdegph : MD.deg' ⟨ph, hphH⟩ = ProfiniteInteger.ofNat n :=
    hDU p K ph _ _ (hdeg' ⟨ph, hphH⟩) (hFD p K ph s n hFr).2
  have hdegr : ∀ N : ℕ+, (MD.deg' (pt₁ r ⟨ph, hphH⟩)).1 N = (ProfiniteIntIdempotent.eR hr).1 N * (n : ZMod N) := by
    intro N; rw [freeT8_deg_epow h01.deg'_deg hphr N, hdegph]; rfl
  have heR : ∀ (e : ℕ) (N : ℕ+), (N : ℕ) = r ^ e → (ProfiniteIntIdempotent.eR hr).1 N = 1 := by
    intro e N hN
    obtain ⟨h1, _⟩ := ProfiniteIntIdempotent.profiniteIdempotent_modEq hr N ((ProfiniteIntIdempotent.eR hr).1 N).val (ZMod.natCast_zmod_val _)
    have hf : (N : ℕ).factorization r = e := by
      rw [hN, Nat.factorization_pow]; simp [hr.factorization_self]
    rw [hf, ← hN] at h1
    rw [← ZMod.natCast_zmod_val ((ProfiniteIntIdempotent.eR hr).1 N), ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  have hn0 : n ≠ 0 := by have := hFr.1; omega
  have hdegc : ∀ a : ProfiniteInteger, CDegIs p ((pt₁ r ⟨ph, hphH⟩ : (D.Km m).fixingSubgroup) : GK K) a →
      ∀ (j : ℕ) (N : ℕ+), (N : ℕ) = r ^ (j + n.factorization r + 1) →
        ((r ^ j : ℕ) : ZMod N) * ProfiniteInteger.res a N ≠ 0 := by
    intro a ha j N hN
    have hae : a = MD.deg' (pt₁ r ⟨ph, hphH⟩) := hDU p K _ _ _ ha (hdeg' _)
    rw [hae]
    show ((r ^ j : ℕ) : ZMod N) * (MD.deg' (pt₁ r ⟨ph, hphH⟩)).1 N ≠ 0
    rw [hdegr, heR _ N hN, one_mul, ← Nat.cast_mul]
    intro h0
    rw [ZMod.natCast_eq_zero_iff, hN] at h0
    apply Nat.pow_succ_factorization_not_dvd hn0 hr
    have h3 : r ^ j * r ^ (n.factorization r + 1) ∣ r ^ j * n := by
      rw [← pow_add]; rwa [show j + (n.factorization r + 1) = j + n.factorization r + 1 by ring]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hr.pos j)).mp h3
  have hProLr : IsProLElement r ((pt₁ r ⟨ph, hphH⟩ : (D.Km m).fixingSubgroup) : GK K) := by
    intro N hN
    obtain ⟨k, hk⟩ := hPO _ r _ hphrR (N.comap (D.Km m).fixingSubgroup.subtype)
      (hN.preimage continuous_subtype_val)
    exact ⟨k, by simpa [Subgroup.mem_subgroupOf] using hk⟩
  have h1r : ∀ y y', (pt₁ r ⟨ph, hphH⟩, y) ∈ MD.CC → (pt₁ r ⟨ph, hphH⟩, y') ∈ MD.CC →
      IsConj y y' :=
    hone (pt₁ r ⟨ph, hphH⟩) (Or.inr (Or.inl ⟨r, n.factorization r, hr, hrp, hProLr, hdegc⟩))
  have hne : ∀ y, (pt₁ r ⟨ph, hphH⟩, y) ∈ MD.CC → y ≠ 1 := by
    intro y hy h1
    subst h1
    have he := h01.deg_eq _ _ hy
    apply hdegc (MD.deg' (pt₁ r ⟨ph, hphH⟩)) (hdeg' _) 0
      ⟨r ^ (0 + n.factorization r + 1), pow_pos hr.pos _⟩ rfl
    rw [← he]
    have h0 := freeT8_deg_one h01.deg_deg ⟨r ^ (0 + n.factorization r + 1), pow_pos hr.pos _⟩
    show _ * (MD.deg 1).1 _ = 0
    erw [h0, mul_zero]
  have key := unitaryCharDatum_h2 d hd (l := l) (r := r) (by simp) (by simp) ⟨ph, hphH⟩ ⟨ta, htaH⟩ x ()
    hxCC hxW.1 hx1 (fun _ => hxl) hpr hpl' h1ta h1r hne
  refine ⟨ph, hphH', n, hFr, fun z hz => ?_⟩
  obtain ⟨c, hc⟩ := key z ((hmem ⟨ph, hphH⟩ z).mpr hz)
  exact ⟨c, hc⟩

end G
end PadicSections

end
