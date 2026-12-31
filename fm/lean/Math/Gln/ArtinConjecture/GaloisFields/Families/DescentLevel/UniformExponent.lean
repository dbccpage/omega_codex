import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.Statement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.TwoBlocks
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.DeepLevelBound
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (lf)

variable {B : Base} {D : Datum B}

theorem pow_deep {K : Fld} [NumberField K] (w : RamanujanSelberg.Pl K) {f : ℕ} (hf : 0 < f) :
    ∃ M : ℕ, ∀ x : w.adicCompletion K, Valued.v (x - 1) ≤ WithZero.exp (-(M : ℤ)) → ∃ y, y ^ f = x := by
  open scoped Valued in
  have h0 : (f : w.adicCompletion K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (w.adicCompletion K)), map_ne_zero]
    exact Nat.cast_ne_zero.2 hf.ne'
  have hn := ArtinGaloisProofs.PowerNeighbourhoods.pow_nhds (L := w.adicCompletion K) f h0
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hn
  set g := MonoidWithZeroHom.ValueGroup₀.embedding γ.val with hg
  have hg0 : g ≠ 0 := (map_ne_zero _).2 γ.ne_zero
  refine ⟨(-WithZero.log g).toNat + 1, fun x hx => hγ ((Valuation.restrict_lt_iff_lt_embedding _).2 ?_)⟩
  refine hx.trans_lt ?_
  rw [← hg]
  conv_rhs => rw [← WithZero.exp_log hg0]
  rw [WithZero.exp_lt_exp]
  omega

theorem small {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) {M : ℕ} {y : 𝓞 D.F} (hy : y ∈ v.asIdeal ^ M) :
    Valued.v (baseToCompletion w (y : D.F)) ≤ WithZero.exp (-(M : ℤ)) := by
  let g : 𝓞 D.F →+* 𝓞 D.K := RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom
  have hc : v.asIdeal.map g ≤ w.asIdeal := by
    obtain ⟨P, -, hw, hv⟩ := h
    rw [Ideal.map_le_iff_le_comap, ← hw, ← hv]
    intro a ha
    exact ha
  have hm : g y ∈ w.asIdeal ^ M := by
    have := Ideal.mem_map_of_mem g hy
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hc M this
  have := (w.intValuation_le_pow_iff_mem (g y) M).2 hm
  rw [← w.valuation_of_algebraMap (K := D.K)] at this
  rw [baseToCompletion]
  show Valued.v ((algebraMap (𝓞 D.K) D.K (g y) : D.K) : w.adicCompletion D.K) ≤ _
  rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem p_mem {v : RamanujanSelberg.Pl D.F} (h : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at h
  split at h
  · obtain ⟨w, h1, -, h3⟩ := h
    exact (ArtinGaloisProofs.LevelSubgroupCompactOpen.natCast_mem_asIdeal_iff_of_liesOver h1 B.p).1 ((ArtinGaloisProofs.LevelSubgroupCompactOpen.natCast_mem_asIdeal_iff_of_liesOver h3 B.p).2 D.hvv)
  · exact h.elim

theorem triv_pow {w : RamanujanSelberg.Pl D.K} {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    (U : LocalCorrespondence.WD (lf w) 1) {f : ℕ} (hf : 0 < f)
    (hU : ∀ (x : (lf w).Kˣ) (z : ℂ), Valued.v (x : (lf w).K) = 1 → ChV ar U x z → B.iC.symm z ^ f = 1)
    {u : (lf w).W} (hd : LocalCorrespondence.LF.deg u = 0) {y : (lf w).K}
    (hy : y ^ f = ((ar (lf w) u : (lf w).Kˣ) : (lf w).K)) : U.ρ u 0 0 = 1 := by
  have hA : LocalCorrespondence.IsArt ar := hL.1
  have hu1 := ArtinGaloisProofs.F8_blocks.v_deg0 hA u hd
  have hy1 : Valued.v y = 1 := by
    rw [← hy, map_pow] at hu1
    exact (pow_eq_one_iff_left hf.ne').1 hu1
  have hy0 : y ≠ 0 := fun e => by simp [e] at hy1
  obtain ⟨u', hu'⟩ := (hA (lf w)).1 (Units.mk0 y hy0)
  have hd' : LocalCorrespondence.LF.deg u' = 0 := ArtinGaloisProofs.F8_blocks.deg_eq_of_norm_artin hA u' (by
    rw [hu', Units.val_mk0, zpow_zero]; exact ArtinGaloisProofs.F8_blocks.v_one.1 hy1)
  have he : ar (lf w) u = ar (lf w) (u' ^ f) := by
    rw [map_pow, hu']
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hy])
  have hp : ∀ n : ℕ, ArtinGaloisProofs.F8_blocks.weilCharacterValue U (u' ^ n) = ArtinGaloisProofs.F8_blocks.weilCharacterValue U u' ^ n := by
    intro n
    induction n with
    | zero => simp [ArtinGaloisProofs.F8_blocks.weilCharacterValue_one]
    | succ n ih => rw [pow_succ, pow_succ, ArtinGaloisProofs.F8_blocks.weilCharacterValue_mul, ih]
  have hz := hU (ar (lf w) u') (ArtinGaloisProofs.F8_blocks.weilCharacterValue U u') (by rw [hu', Units.val_mk0]; exact hy1)
    fun g hg => ArtinGaloisProofs.F8_blocks.chv_eq_of_artin_eq hL U hg
  rw [← map_pow, map_eq_one_iff _ B.iC.symm.injective] at hz
  show ArtinGaloisProofs.F8_blocks.weilCharacterValue U u = 1
  rw [ArtinGaloisProofs.F8_blocks.chv_eq_of_artin_eq hL U he, hp, hz]

theorem kill {w : RamanujanSelberg.Pl D.K} {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    (U : LocalCorrespondence.WD (lf w) 1) {f : ℕ} (hf : 0 < f)
    (hU : ∀ (x : (lf w).Kˣ) (z : ℂ), Valued.v (x : (lf w).K) = 1 → ChV ar U x z → B.iC.symm z ^ f = 1)
    {M : ℕ} (hM : ∀ a : w.adicCompletion D.K, Valued.v (a - 1) ≤ WithZero.exp (-(M : ℤ)) → ∃ y, y ^ f = a)
    {v : RamanujanSelberg.Pl D.F} (hov : PlaceLiesAbove w v) {x : 𝓞 D.F} (hx : x ∈ v.asIdeal ^ (M + 1))
    {u : (lf w).W} (hu : Valued.v (((ar (lf w) u : (lf w).Kˣ) : (lf w).K) - 1) ≤ Valued.v (baseToCompletion w (x : D.F)))
    (hd : LocalCorrespondence.LF.deg u = 0) : U.ρ u 0 0 = 1 := by
  obtain ⟨y, hy⟩ := hM _ (hu.trans ((small hov hx).trans (WithZero.exp_le_exp.2 (by omega))))
  exact triv_pow hL U hf hU hd hy

theorem bound_all (S : Finset (RamanujanSelberg.Pl D.F)) {f : ℕ} (hf : 0 < f) :
    ∃ M : ℕ, ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑S \ D.P) w → ∀ x : w.adicCompletion D.K,
      Valued.v (x - 1) ≤ WithZero.exp (-(M : ℤ)) → ∃ y, y ^ f = x := by
  choose m hm using fun w : RamanujanSelberg.Pl D.K => pow_deep w hf
  have hfin := ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D := D) (S.finite_toSet.subset (Set.sdiff_subset (t := D.P)))
  refine ⟨hfin.toFinset.sup m, fun w hw x hx => hm w x (hx.trans ?_)⟩
  rw [WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le]
  exact Finset.le_sup (f := m) (hfin.mem_toFinset.2 hw)

end ArtinGaloisProofs.DeepLevelBound

open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.CyclicDescentLevel.qLev_holds : ArtinGalois.Fam.CyclicDescentLevel.DescentFixedVectorLevel := by
  unfold ArtinGalois.Fam.CyclicDescentLevel.DescentFixedVectorLevel
  intro _ hH
  unfold ArtinGalois.Fam.ForallCyclicExtensionSetting
  intro B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hSeed hS' hOm hBC hSpl hk g Q hGam hCp hQ hgQ S h hq hS hμ χ'
    x' φ' hAn hAp hQx hx hcoef φ hinv hbc htor hch
  have hI : AutomorphicInputs := hH.2.1
  have hOK : D.SatisfiesStandingConditions := hSeed.1
  have hf : 0 < f := by
    obtain ⟨k, rfl⟩ := hk
    exact pow_pos B.fp.out.pos k
  obtain ⟨M, hM⟩ := ArtinGaloisProofs.DeepLevelBound.bound_all (D := D) S hf
  let J : Ideal (𝓞 D.F) := ∏ v ∈ S.filter (fun v => v ∉ D.P), v.asIdeal
  have hJ0 : J ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have hJv : ∀ v ∈ S, v ∉ D.P → J ≤ v.asIdeal := fun v hv hP =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hv, hP⟩))
  have hnn : D.nn * J ^ (M + 1) ≠ ⊥ := mul_ne_zero D.hnn (pow_ne_zero _ hJ0)
  have hN : (D.lev S h hq _ hnn).LevelSupportedAwayFromP := by
    intro v hv
    change D.nn * J ^ (M + 1) ≤ v.asIdeal at hv
    rcases (Ideal.IsPrime.mul_le v.isPrime).1 hv with e | e
    · exact ⟨h (hOK.1 v e).1, (hOK.1 v e).2⟩
    · obtain ⟨v', hv', e'⟩ := (Ideal.IsPrime.prod_le v.isPrime).1 (v.isPrime.le_of_pow_le e)
      have : v' = v := HeightOneSpectrum.ext (v'.isMaximal.eq_of_le v.isPrime.ne_top e')
      subst this
      exact Finset.mem_filter.1 hv'
  refine ⟨_, hnn, Ideal.mul_le_left, ⟨hN, ?_⟩, ?_, ?_⟩
  · obtain ⟨w, ⟨v, ⟨hv, hP⟩, hov⟩, hk'⟩ := hOK.2
    refine ⟨w, ⟨v, ⟨h hv, hP⟩, hov⟩, fun k hkU => hk' k ⟨hkU.1, hkU.2.1, fun i j => ?_⟩⟩
    obtain ⟨x, hx, hxk⟩ := hkU.2.2 i j
    exact ⟨x, Ideal.mul_le_left hx, hxk⟩
  · intro v hv hp
    have hP : v ∉ D.P := fun e => hp (ArtinGaloisProofs.DeepLevelBound.p_mem e)
    exact Ideal.mul_le_right.trans ((Ideal.pow_le_self (Nat.succ_ne_zero M)).trans (hJv v hv hP))
  refine (hI.lev B (D.lev S h hq _ hnn) φ ⟨hbc.1, hbc.2.2.1⟩ hN htor).2 ?_
  intro ar ε r hL w hw V U hV hU u j hu hd
  obtain ⟨x, hx, hxu⟩ := hu
  obtain ⟨v, hv, hov⟩ := hw
  have hx' : x ∈ v.asIdeal ^ (M + 1) := Ideal.pow_right_mono (hJv v hv.1 hv.2) _ (Ideal.mul_le_right hx)
  refine ArtinGaloisProofs.DeepLevelBound.kill (D := D) (w := w) (v := v) (x := x) (M := M) hL (U j) hf ?_ ?_ hov hx' hxu hd
  · exact hch w ⟨v, hv, hov⟩ ar ε r hL V hV U hU j
  · exact hM w ⟨v, hv, hov⟩
