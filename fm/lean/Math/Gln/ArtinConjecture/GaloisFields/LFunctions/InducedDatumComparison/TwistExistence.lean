import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.TrivialInduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.FieldTowers ArtinGalois.InducedDatumApproximation DworkFamily.St ArtinGaloisProofs.e_adj

theorem bd_ind {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (b : Dat K) {C ϑ : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w m, 0 < m → ‖b w m‖ ≤ C * RamanujanSelberg.q w ^ ((1 / 2 - ϑ) * m)) (v : RamanujanSelberg.Pl F) (m : ℕ) (hm : 0 < m) :
    ‖ind F b v m‖ ≤ (Module.finrank F K * C) * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) := by
  have hq := qpos v
  rw [ind_eq]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ w ∈ placesOverDegreeDvd K v m, ‖(fd F w : ℂ) * b w (m / fd F w)‖ ≤
      (fd F w : ℝ) * (C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m)) := by
    intro w hw
    obtain ⟨hwv, hd⟩ := Finset.mem_filter.1 hw
    rw [Set.Finite.mem_toFinset] at hwv
    have hwv' : w.under (𝓞 F) = v := hwv
    have hfpos := fd_pos (F := F) w
    have hdm : 0 < m / fd F w := Nat.div_pos (Nat.le_of_dvd hm hd) hfpos
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((hb w _ hdm).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
    congr 1
    rw [q_under (F := F) w, hwv', ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    have : ((fd F w : ℕ) : ℝ) * ((m / fd F w : ℕ) : ℝ) = m := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [← this]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h2 : ∑ w ∈ placesOverDegreeDvd K v m, (fd F w : ℝ) ≤ Module.finrank F K := by
    rw [← sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v, Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _) (Finset.sum_le_sum fun w _ => ?_)
    exact_mod_cast Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
  calc (∑ w ∈ placesOverDegreeDvd K v m, (fd F w : ℝ)) * (C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m))
      ≤ Module.finrank F K * (C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem bd_mono {F : Type} [Field F] [NumberField F] {a : Dat F} {C ϑ ϑ' : ℝ}
    (h : ∀ v m, 0 < m → ‖a v m‖ ≤ C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m)) (hC : 0 ≤ C) (hϑ : ϑ' ≤ ϑ) (C' : ℝ)
    (hC' : C ≤ C') (v : RamanujanSelberg.Pl F) (m : ℕ) (hm : 0 < m) : ‖a v m‖ ≤ C' * RamanujanSelberg.q v ^ ((1 / 2 - ϑ') * m) := by
  refine (h v m hm).trans (mul_le_mul hC' ?_ (by have := qpos v; positivity) (hC.trans hC'))
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₁₈ v).le ?_
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem bd_step {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hLRS : LuoRudnickSarnakExponentBound) (B : RamanujanSelberg.Form K) (hB : ArtinGalois.Aut.Sph B.φ) (S : RamanujanSelberg.RealIsobaricSum F) (hS : IsSum S) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ v m, 0 < m →
      ‖ind F (cuspFormDatum B) v m‖ ≤ Cb * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) ∧
      ∀ i, ‖cuspFormDatum (S.f i) v m‖ ≤ Cb * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) := by
  obtain ⟨ϑB, hϑB, hBd⟩ := hLRS K B hB
  obtain ⟨CB, hCB, hCBb⟩ := bd_pos hBd
  have hi : ∀ i, ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v m, 0 < m → ‖cuspFormDatum (S.f i) v m‖ ≤ C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) := by
    intro i
    obtain ⟨ϑ, hϑ, hb⟩ := hLRS F (S.f i) (hS.2 i)
    obtain ⟨C, hC, hCb⟩ := bd_pos hb
    exact ⟨ϑ, hϑ, C, hC, hCb⟩
  choose ϑi hϑi Ci hCi hCib using hi
  set ϑ : ℝ := Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ (fun ι : Option (Fin S.r) => ι.elim ϑB ϑi) with hϑdef
  have hϑ0 : 0 < ϑ := by
    refine (Finset.lt_inf'_iff _).2 fun ι _ => ?_
    cases ι with
    | none => exact hϑB
    | some i => exact hϑi i
  have hϑB' : ϑ ≤ ϑB := Finset.inf'_le (fun ι : Option (Fin S.r) => ι.elim ϑB ϑi) (Finset.mem_univ none)
  have hϑi' : ∀ i, ϑ ≤ ϑi i := fun i =>
    Finset.inf'_le (fun ι : Option (Fin S.r) => ι.elim ϑB ϑi) (Finset.mem_univ (some i))
  set Cb : ℝ := Module.finrank F K * CB + ∑ i, Ci i with hCbdef
  have hsum0 : 0 ≤ ∑ i, Ci i := Finset.sum_nonneg fun i _ => hCi i
  have hCbB : Module.finrank F K * CB ≤ Cb := le_add_of_nonneg_right hsum0
  have hCbi : ∀ i, Ci i ≤ Cb := fun i =>
    le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum (fun j _ => hCi j) (Finset.mem_univ i))
  refine ⟨ϑ, hϑ0, Cb, (by positivity), fun v m hm => ⟨?_, fun i => ?_⟩⟩
  · exact bd_mono (bd_ind (cuspFormDatum B) hCB hCBb) (by positivity) hϑB' Cb hCbB v m hm
  · exact bd_mono (hCib i) (hCi i) (hϑi' i) Cb (hCbi i) v m hm

theorem alg_refl_eq {k : Fld} (h : k ≤ k) : ArtinGalois.alg h = Algebra.id k :=
  Algebra.algebra_ext _ _ fun _ => rfl

theorem setting_self (k : Fld) [NumberField k] : Setting k k k k where
  le1 := le_rfl
  le2 := le_rfl
  le3 := le_rfl
  fin := inferInstance
  gal1 := by rw [alg_refl_eq]; exact IsGalois.self k
  ab := by
    rw [alg_refl_eq]
    intro a b
    ext x
    simp only [AlgEquiv.mul_apply]
    have ha : ∀ y : k, a y = y := fun y => a.commutes y
    have hb : ∀ y : k, b y = y := fun y => b.commutes y
    rw [ha, hb, hb, ha]
  gal2 := by rw [alg_refl_eq]; exact IsGalois.self k
  galoisOverBase := by rw [alg_refl_eq]; exact IsGalois.self k


theorem exists_char {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
  have key : ∀ n : ℕ, 0 < n → (n : 𝓞 F) ∈ v.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hmem
      by_cases h1 : n = 1
      · subst h1
        rw [Nat.cast_one] at hmem
        exact absurd ((Ideal.eq_top_iff_one _).2 hmem) v.isPrime.ne_top
      · have hp := Nat.minFac_prime h1
        obtain ⟨m, hm⟩ := Nat.minFac_dvd n
        have hmem' := hmem
        rw [hm, Nat.cast_mul] at hmem'
        rcases v.isPrime.mem_or_mem hmem' with h | h
        · exact ⟨_, hp, h⟩
        · have hm0 : 0 < m := by
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · rw [h0, mul_zero] at hm; omega
            · exact h0
          have hlt : m < n := by
            rw [hm]; exact lt_mul_left hm0 hp.one_lt
          exact ih m hlt hm0 h
  exact key _ (by have := DirichletSeriesPositivity.two_le_norm F v; omega) (Ideal.absNorm_mem _)

theorem char_unique {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) {p p' : ℕ} (hp : p.Prime)
    (hp' : p'.Prime) (h : (p : 𝓞 F) ∈ v.asIdeal) (h' : (p' : 𝓞 F) ∈ v.asIdeal) : p = p' := by
  by_contra hne
  have hc : Nat.Coprime p p' := (Nat.coprime_primes hp hp').2 hne
  have e := Nat.gcd_eq_gcd_ab p p'
  rw [hc] at e
  have e' := congrArg (Int.cast : ℤ → 𝓞 F) e
  push_cast at e'
  have : (1 : 𝓞 F) ∈ v.asIdeal := by
    rw [e']
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ h) (v.asIdeal.mul_mem_right _ h')
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem over_finite {F : Type} [Field F] [NumberField F] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    {v : RamanujanSelberg.Pl F | ∃ p ∈ P, (p : 𝓞 F) ∈ v.asIdeal}.Finite := by
  have : {v : RamanujanSelberg.Pl F | ∃ p ∈ P, (p : 𝓞 F) ∈ v.asIdeal} ⊆
      ⋃ p ∈ P, {v : RamanujanSelberg.Pl F | v.asIdeal ∣ Ideal.span {(p : 𝓞 F)}} := by
    rintro v ⟨p, hp, hv⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨p, hp, Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)⟩
  refine Set.Finite.subset (Set.Finite.biUnion P.finite_toSet fun p hp => Ideal.finite_factors ?_) this
  rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  exact_mod_cast (hP p hp).ne_zero

theorem exists_bad {F : Type} [Field F] [NumberField F] (E : Set (RamanujanSelberg.Pl F)) (hE : E.Finite) (a b : Dat F)
    (h : ¬ EqAtAlmostAllPlaces a b) : ∃ w ∉ E, ∃ m, 0 < m ∧ a w m ≠ b w m := by
  rw [EqAtAlmostAllPlaces, Filter.eventually_cofinite] at h
  obtain ⟨w, hw, hwE⟩ := (Set.Infinite.diff h hE).nonempty
  simp only [Set.mem_setOf_eq, not_forall] at hw
  obtain ⟨m, hm, hne⟩ := hw
  exact ⟨w, hwE, m, hm, hne⟩

theorem floor_card {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) {e : ℕ} {t : Tw.Dat}
    (ht : t ∈ Tw.Floor e) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) : (t w).card = Tw.N := by
  obtain ⟨f, polarization_condition, -, hsat, -⟩ := ht
  rw [(hsat w).1, polarization_condition.1]


theorem alg_self_id {k : Fld} (h : k ≤ k) (x : k) : @algebraMap k k _ _ (ArtinGalois.alg h) x = x := rfl

theorem summable_norm_term_off_finset {F : Type} [Field F] [NumberField F] (Sig : Finset (RamanujanSelberg.Pl F)) (a : Dat F) {β β₀ : ℝ}
    (hβ : β ≤ β₀) (h : Summable fun p => ‖term a a (-(8 * β₀ : ℝ)) p‖) :
    Summable fun p => ‖term (fun v m => if v ∈ Sig then 0 else a v m)
      (fun v m => if v ∈ Sig then 0 else a v m) (-(8 * β : ℝ)) p‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) h
  simp only [← Complex.ofReal_neg]
  rw [norm_self, norm_self]
  unfold wt
  have hq := one_lt_residueCard₁₈ p.1
  by_cases hs : p.1 ∈ Sig
  · simp only [hs, if_true, norm_zero]
    rw [zero_pow two_ne_zero, zero_div]
    positivity
  · simp only [hs, if_false]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
    nlinarith

theorem weakBaseChangeDatum_self {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) {e : ℕ} {t : Tw.Dat}
    (ht : t ∈ Tw.Floor e) (h : k ≤ k) : WeakBCDat h t := by
  obtain ⟨f, -, -, hsat, -⟩ := ht
  letI := ArtinGalois.alg h
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, Filter.Eventually.of_forall fun w v hwv => ?_⟩
  have hw : w = v.1 := by
    have := (Finset.ext_iff.1 (placesAbove_of_algebraMap_id (F := k) (alg_self_id h) v.1) w).1
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton] at this
    exact this hwv
  subst hw
  have hf := (fd_triv (F := k) (alg_self_id h) v.1).1
  refine ⟨fun _ => t v, fun _ => hsat v, ?_⟩
  have key : ∀ n : ℕ, n = 1 → (t v).map (fun a => a ^ n) = t v := by
    rintro n rfl; simp
  convert key _ hf using 1
  · rfl
  · simp

theorem finite_setOf_not_exists_satake {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ}
    (h : ArtinGalois.Aut.Sph φ) : {w : RamanujanSelberg.Pl F | ¬ ∃ a, RamanujanSelberg.Sat w φ a}.Finite :=
  Filter.eventually_cofinite.1 h

theorem under_char {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (w : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F) (hv : w.asIdeal.under (𝓞 F) = v.asIdeal) {p : ℕ}
    (hp : (p : 𝓞 K) ∈ w.asIdeal) : (p : 𝓞 F) ∈ v.asIdeal := by
  rw [← hv, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hp

theorem ram_finite {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] :
    {P : RamanujanSelberg.Pl L | P.asIdeal.ramificationIdx (𝓞 F) ≠ 1}.Finite := by
  refine (Ideal.finite_factors (I := differentIdeal (𝓞 F) (𝓞 L)) ?_).subset ?_
  · rw [Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
  · intro P hP
    simp only [Set.mem_setOf_eq] at hP ⊢
    by_contra h
    exact hP (Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 h))

theorem conj_char {k : Fld} [NumberField k] [IsCMField k] (v v' : RamanujanSelberg.Pl k) (h : UnitaryTraceFormula.IsConjugatePlace v v') {p : ℕ}
    (hp : (p : 𝓞 k) ∈ v.asIdeal) : (p : 𝓞 k) ∈ v'.asIdeal :=
  (h (p : 𝓞 k) (p : 𝓞 k) (by simp)).1 hp

theorem sig_step (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (hS0 : Setting k k k k) (B : RamanujanSelberg.Form K) (hB : ArtinGalois.Aut.Sph B.φ)
    (S : RamanujanSelberg.RealIsobaricSum k) (hSum : IsSum S) :
    ∃ (P : Finset ℕ) (Sig : Finset (RamanujanSelberg.Pl k)), (∀ p ∈ P, p.Prime) ∧
      (∀ v, v ∈ Sig ↔ ∃ p ∈ P, (p : 𝓞 k) ∈ v.asIdeal) ∧
      (∃ T₀ : Twist k k' L K hS, T₀.B = B ∧ T₀.Sig = Sig) ∧
      ∀ i, ∃ T : Twist k k k k hS0, T.B = S.f i ∧ T.Sig = Sig := by
  choose pK hpK using fun w : RamanujanSelberg.Pl K => exists_char w
  choose pL hpL using fun w : RamanujanSelberg.Pl L => exists_char w
  choose pk hpk using fun w : RamanujanSelberg.Pl k => exists_char w
  have hL := @ram_finite k L _ _ _ _ (ArtinGalois.alg ((hS.le1.trans hS.le2).trans hS.le3))
  set A1 := (finite_setOf_not_exists_satake hB).toFinset
  set A2 := hL.toFinset
  set A3 : Finset (RamanujanSelberg.Pl k) := Finset.univ.biUnion fun i => (finite_setOf_not_exists_satake (hSum.2 i)).toFinset
  set P : Finset ℕ := A1.image pK ∪ A2.image pL ∪ A3.image pk with hPdef
  have hPp : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [hPdef, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with (⟨w, -, rfl⟩ | ⟨w, -, rfl⟩) | ⟨w, -, rfl⟩
    · exact (hpK w).1
    · exact (hpL w).1
    · exact (hpk w).1
  set Sig := (over_finite (F := k) P hPp).toFinset with hSigdef
  have hSig : ∀ v, v ∈ Sig ↔ ∃ p ∈ P, (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    rw [hSigdef, Set.Finite.mem_toFinset]; rfl
  have hconj : ∀ v ∈ Sig, ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → v' ∈ Sig := by
    intro v hv v' hc
    obtain ⟨p, hp, hpv⟩ := (hSig v).1 hv
    exact (hSig v').2 ⟨p, hp, conj_char v v' hc hpv⟩
  refine ⟨P, Sig, hPp, hSig, ⟨⟨B, hB, Sig, ?_, ?_, hconj⟩, rfl, rfl⟩, fun i =>
    ⟨⟨S.f i, hSum.2 i, Sig, ?_, ?_, hconj⟩, rfl, rfl⟩⟩
  · intro w hw v hv
    refine (hSig v).2 ⟨pK w, ?_, @under_char k K _ _ _ _ (ArtinGalois.alg (hS.le1.trans hS.le2)) w v hv _ (hpK w).2⟩
    simp only [hPdef, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl ⟨w, (Set.Finite.mem_toFinset _).2 hw, rfl⟩)
  · intro Q hQ v hv
    refine (hSig v).2 ⟨pL Q, ?_,
      @under_char k L _ _ _ _ (ArtinGalois.alg ((hS.le1.trans hS.le2).trans hS.le3)) Q v hv _ (hpL Q).2⟩
    simp only [hPdef, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨Q, (Set.Finite.mem_toFinset _).2 hQ, rfl⟩)
  · intro w hw v hv
    refine (hSig v).2 ⟨pk w, ?_, @under_char k k _ _ _ _ (ArtinGalois.alg (hS0.le1.trans hS0.le2)) w v hv _ (hpk w).2⟩
    simp only [hPdef, Finset.mem_union, Finset.mem_image]
    refine Or.inr ⟨w, ?_, rfl⟩
    simp only [A3, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, (Set.Finite.mem_toFinset _).2 hw⟩
  · intro Q hQ
    exact absurd (@fd_triv k _ _ (ArtinGalois.alg ((hS0.le1.trans hS0.le2).trans hS0.le3)) (alg_self_id _) Q).2 hQ

end ArtinGaloisProofs.TowerRankinSelbergBounds
