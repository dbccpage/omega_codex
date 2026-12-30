import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.ProPElements
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.FrobeniusQuotient
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.Subgroup

noncomputable section

namespace PadicSections
namespace G

open HE in
theorem frobeniusPartnerAtLevel_of_parts (hUq : ProfinitePowerUnique) (hCm : ProfinitePowersCommute)
    (hPM : PrimaryPartsOfCommutingProduct) (hNC : PrimaryPartCommutesOfConjPow) (hNP : ConjPowOnCyclicClosure)
    (hPO : ProROfOpenNormal) (hIC : InertiaFixesConstants) (hFD : FrobeniusDegreeOnConstants)
    (hQM : FixedPrimitiveRootCongruence) (hTop : InertialAtTopTrivial) (hDU : ConstantDegreeUnique) :
    FrobeniusPartnerAtLevel := by
  intro p l _ hl hpl ka K _ _ _ _ _ hF D hSR io ch hKO m t ht htk e1 MD hC hN1 hN2 hComm hN4
    hK3 s ta W hSyl hSv m' b hmm' hb ph hph n hFr ta1 hta1 hta1I hta1L hrel e he hcl x hx1 hxW
    hxCC
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨_, hDat, hBas, _, hLev, _, hC3, _⟩ := hC
  obtain ⟨hCCeq, h01, hdeg', _, _⟩ := hDat
  obtain ⟨hTG', hCp', hTD'⟩ := h01.prof'
  obtain ⟨hTG, hCp, hTD⟩ := h01.isProfinite₂
  obtain ⟨_, hOm, _⟩ := hSR
  obtain ⟨_, _, _, _, _, _, hKmono, hKfd, _, z0, hz0, hz0p⟩ := hOm
  obtain ⟨_, hObjectMapSurjective, _, hCjX, hPow⟩ := hBas m' b hmm'
  have : FiniteDimensional K (D.Km m) := (hKfd m).1
  have hHo : IsOpen ((D.Km m).fixingSubgroup : Set (GK K)) :=
    IntermediateField.fixingSubgroup_isOpen (D.Km m)
  have hmem : ∀ (g : (D.Km m).fixingSubgroup) (y : RatFuncZModGaloisGroup p),
      (g, y) ∈ MD.CC ↔ ((g : GK K), y) ∈ PartnerPairLimitSetLevelZero p D e1 t m := by
    intro g y; rw [hCCeq]; exact Iff.rfl
  have hGH : ∀ g ∈ GLa l D m' b, g ∈ (D.Km m).fixingSubgroup := by
    intro g hg
    have hg' : g ∈ (D.Km m' ⊔ adjRoots (K := K) l b).fixingSubgroup := hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg' ⊢
    intro y hy
    exact hg' y (le_sup_left (a := D.Km m') (hKmono hmm' hy))
  have hWt : W ≠ ⊤ := by
    rintro rfl; exact hx1 (hTop _ x hxW)
  obtain ⟨htaeG, hxU⟩ := LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m' b _ _ hxCC
  obtain ⟨_, htaI, htaL, _⟩ := hSyl
  have htaeH := hGH _ htaeG
  have hphH := hGH _ hph
  have : T2Space (GK K) := krullTopology_t2
  have hrelta : ph * ta ^ e * ph⁻¹ = (ta ^ e) ^ (p ^ n) := hNP (GK K) ph (ta ^ e) ta1 (p ^ n) hrel hcl
  have htaeL : IsProLElement l (ta ^ e) := by
    intro N hN
    obtain ⟨a, ha⟩ := htaL N hN
    exact ⟨a, by rw [← pow_mul, mul_comm, pow_mul]; exact N.pow_mem ha e⟩
  have htaeC : ∀ c ∈ kSet (K := K) p, (ta ^ e) c = c := by
    intro c hc
    have h1 := hIC p K ta s htaI c hc
    have : ∀ k : ℕ, (ta ^ k) c = c := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, h1, ih]
    exact this e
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
  have hA : ∀ (g g₁ : (D.Km m).fixingSubgroup) (a : ProfiniteInteger), IsProfinitePow g a g₁ →
      IsProfinitePow (g : GK K) a (g₁ : GK K) := fun g g₁ a h => AmbientProfinitePower.isProfinitePow_coe_of_subgroup _ h
  have cc : ∀ (u a b : RatFuncZModGaloisGroup p), Commute a b → Commute (u * a * u⁻¹) (u * b * u⁻¹) := by
    intro u a b h
    show u * a * u⁻¹ * (u * b * u⁻¹) = u * b * u⁻¹ * (u * a * u⁻¹)
    calc u * a * u⁻¹ * (u * b * u⁻¹) = u * (a * b) * u⁻¹ := by group
      _ = u * (b * a) * u⁻¹ := by rw [h.eq]
      _ = u * b * u⁻¹ * (u * a * u⁻¹) := by group
  let taH : (D.Km m).fixingSubgroup := ⟨ta ^ e, htaeH⟩
  let phH : (D.Km m).fixingSubgroup := ⟨ph, hphH⟩
  have hrelH : phH * taH * phH⁻¹ = taH ^ (p ^ n) := by
    apply Subtype.ext
    simp only [taH, phH, Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_pow]
    exact hrelta
  have htaLH : IsProRElement l taH := proL_sub _ hHo htaeH htaeL
  have hphr := hpt₁ r hr phH
  have hcomm : Commute (pt₁ r phH) taH := hNC _ r l hr hl hrl _ _ _ (p ^ n) hrelH hq htaLH hphr
  have hphrR : IsProRElement r (pt₁ r phH) := ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hr _ _ hphr
  have hPMr := hPM _ r l hr hl hrl _ _ hcomm hphrR htaLH
  have hpr : pt₁ r (pt₁ r phH * taH) = pt₁ r phH :=
    hUq _ _ _ _ (ProfiniteIntIdempotent.eR hr) (hpt₁ r hr _) hPMr.1
  have hpl' : pt₁ l (pt₁ r phH * taH) = taH :=
    hUq _ _ _ _ (ProfiniteIntIdempotent.eR hl) (hpt₁ l hl _) hPMr.2
  obtain ⟨y0, hy0⟩ := hObjectMapSurjective ph hph
  have hy0r : (((pt₁ r phH : (D.Km m).fixingSubgroup) : GK K), pt r y0) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b :=
    hPow _ _ _ _ (ProfiniteIntIdempotent.eR hr) hy0 (hA phH _ _ hphr) (hpt r hr y0)
  have hphrG := (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m' b _ _ hy0r).1
  have hg0G : (((pt₁ r phH * taH : (D.Km m).fixingSubgroup)) : GK K) ∈ GLa l D m' b := by
    rw [Subgroup.coe_mul]; exact Subgroup.mul_mem _ hphrG htaeG
  obtain ⟨z, hz⟩ := hObjectMapSurjective _ hg0G
  have hzl : (((taH : (D.Km m).fixingSubgroup) : GK K), pt l z) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b := by
    have := hPow _ _ _ _ (ProfiniteIntIdempotent.eR hl) hz (hA _ _ _ (hpt₁ l hl _)) (hpt l hl z)
    rwa [hpl'] at this
  have hzr : (((pt₁ r phH : (D.Km m).fixingSubgroup) : GK K), pt r z) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b := by
    have := hPow _ _ _ _ (ProfiniteIntIdempotent.eR hr) hz (hA _ _ _ (hpt₁ r hr _)) (hpt r hr z)
    rwa [hpr] at this
  obtain ⟨c, hcU, hcx⟩ := hC3 m' b hmm' (ta ^ e) htaeG
    (Or.inl ⟨htaeL, ⟨htaeG, htaeC⟩⟩) (pt l z) hzl x hxCC
  have hxL : IsProRElement l x := by
    rw [hcx]; exact isProRElement_conj (ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hl z _ (hpt l hl z)) c
  have hxPL : IsProLElement l x := fun N hN => hPO (RatFuncZModGaloisGroup p) l x hxL N hN
  have hcmz : Commute (pt l z) (pt r z) :=
    hCm (RatFuncZModGaloisGroup p) z _ _ (ProfiniteIntIdempotent.eR hl) (ProfiniteIntIdempotent.eR hr) (hpt l hl z) (hpt r hr z)
  have hcW : CKeeps (c * pt r z * c⁻¹) W := by
    have h1 := cc c _ _ hcmz
    rw [← hcx] at h1
    exact hComm l hl (fun h => hpl h.symm) x hx1 hxPL W hWt hxW.1 _ h1.symm
  have hdegph : MD.deg' phH = ProfiniteInteger.ofNat n :=
    hDU p K ph _ _ (hdeg' phH) (hFD p K ph s n hFr).2
  have hdegr : ∀ N : ℕ+, (MD.deg' (pt₁ r phH)).1 N = (ProfiniteIntIdempotent.eR hr).1 N * (n : ZMod N) := by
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
  have hdegc : ∀ a : ProfiniteInteger, CDegIs p ((pt₁ r phH : (D.Km m).fixingSubgroup) : GK K) a →
      ∀ (j : ℕ) (N : ℕ+), (N : ℕ) = r ^ (j + n.factorization r + 1) →
        ((r ^ j : ℕ) : ZMod N) * ProfiniteInteger.res a N ≠ 0 := by
    intro a ha j N hN
    have hae : a = MD.deg' (pt₁ r phH) := hDU p K _ _ _ ha (hdeg' _)
    rw [hae]
    show ((r ^ j : ℕ) : ZMod N) * (MD.deg' (pt₁ r phH)).1 N ≠ 0
    rw [hdegr, heR _ N hN, one_mul, ← Nat.cast_mul]
    intro h0
    rw [ZMod.natCast_eq_zero_iff, hN] at h0
    apply Nat.pow_succ_factorization_not_dvd hn0 hr
    have h3 : r ^ j * r ^ (n.factorization r + 1) ∣ r ^ j * n := by
      rw [← pow_add]; rwa [show j + (n.factorization r + 1) = j + n.factorization r + 1 by ring]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hr.pos j)).mp h3
  have hProLr : IsProLElement r ((pt₁ r phH : (D.Km m).fixingSubgroup) : GK K) := by
    intro N hN
    obtain ⟨k, hk⟩ := hPO _ r _ hphrR (N.comap (D.Km m).fixingSubgroup.subtype)
      (hN.preimage continuous_subtype_val)
    exact ⟨k, by simpa [Subgroup.mem_subgroupOf] using hk⟩
  obtain ⟨e', he'U, he'⟩ := hC3 m' b hmm' _ hphrG
    (Or.inr (Or.inl ⟨r, n.factorization r, hr, hrp, hProLr, hdegc⟩)) (pt r z) hzr (pt r y0) hy0r
  have hne : pt r y0 ≠ 1 := by
    intro h1
    have hy0r0 := (hmem (pt₁ r phH) (pt r y0)).mpr (hLev.2 m' b hmm' hy0r)
    rw [h1] at hy0r0
    have he0 := h01.deg_eq _ _ hy0r0
    apply hdegc (MD.deg' (pt₁ r phH)) (hdeg' _) 0
      ⟨r ^ (0 + n.factorization r + 1), pow_pos hr.pos _⟩ rfl
    rw [← he0]
    have h0 := freeT8_deg_one h01.deg_deg ⟨r ^ (0 + n.factorization r + 1), pow_pos hr.pos _⟩
    show _ * (MD.deg 1).1 _ = 0
    erw [h0, mul_zero]
  set v := c * e'⁻¹ with hv
  have hvU : v ∈ LevelConstantsFixingSubgroup p l D e1 m' b := Subgroup.mul_mem _ hcU (Subgroup.inv_mem _ he'U)
  have hvr : v * pt r y0 * v⁻¹ = c * pt r z * c⁻¹ := by rw [he', hv]; group
  have hself : Commute (pt r y0) y0 :=
    hCm (RatFuncZModGaloisGroup p) y0 _ y0 (ProfiniteIntIdempotent.eR hr) ProfiniteInteger.one (hpt r hr y0) (isProfinitePow_one y0)
  have hvne : v * pt r y0 * v⁻¹ ≠ 1 := by
    intro h0; apply hne
    have : pt r y0 = v⁻¹ * (v * pt r y0 * v⁻¹) * v := by group
    rw [this, h0]; group
  have hvPL : IsProLElement r (v * pt r y0 * v⁻¹) := fun N hN =>
    hPO (RatFuncZModGaloisGroup p) r _ (isProRElement_conj (ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hr y0 _ (hpt r hr y0)) v) N hN
  have hkeep : CKeeps (v * y0 * v⁻¹) W := by
    have h1 := cc v _ _ hself
    intro a
    exact hComm r hr hrp _ hvne hvPL W hWt (by rw [hvr]; exact hcW) _ h1.symm a
  exact ⟨v * y0 * v⁻¹, hCjX _ _ hy0 v hvU, hkeep⟩

end G
end PadicSections

end
