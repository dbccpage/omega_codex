import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ArcLemmas.Arcs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.TwoTowers
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterArcRegularity
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa ArtinAllFields.Fld PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} (T : F.Lev) {φ : F.G → ℤ_[p]} {κ : Type} [Field κ] [PComplete p κ]
  {O : Type} [CommRing O] [IsCoef p O] {N : ℕ}

theorem zetaMul_bin_zero : T.zetaMul (bin φ 0) = T.zeta := by
  rw [bin_zero]; exact (Lev.int_one _).trans (Pt.aug_taylor _ _)

theorem exists_order (hp : (p : κ) = 0) (P : HasBoundedZetaOrder T φ) (𝔭 : Ideal T.Λ) [𝔭.IsPrime] :
    ∃ o, T.zetaMul (bin φ o) ∉ 𝔭 ∧ ∀ k < o, T.zetaMul (bin φ k) ∈ 𝔭 := by
  classical
  suffices ∃ o, T.zetaMul (bin φ o) ∉ 𝔭 from ⟨Nat.find this, Nat.find_spec this, fun k hk => not_not.1 (Nat.find_min this hk)⟩
  by_contra! hk
  refine P.notMem (mem_arcIdeal T P.hom hp P.onto _ (PowerSeries.ext fun k => ?_))
  rw [map_zero, coeff_arc, padicIntHom_unique ((padicIntHom p κ).comp (RingHom.id _)) |>.symm, RingHom.comp_id]
  have h1 := hk k
  have h2 : T.zetaMul (bin φ k) ∈ IsLocalRing.maximalIdeal T.Λ := IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top' h1
  rw [Iwasawa.maximalIdeal_eq, mem_adicIdeal, PadicInt.maximalIdeal_eq_span_p] at h2
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h2
  let y : Pt ℤ_[p] T.LevelClassGroup κ := (padicIntHom p κ).comp (aug ℤ_[p] T.LevelClassGroup).toRingHom
  have e := taylor_eq_mapCoeff T hp y fun a => by simp [y]
  rw [← e, Lev.apply_zetaMul (isFn_bin T P.hom k) y |>.symm]
  show padicIntHom p κ (aug ℤ_[p] T.LevelClassGroup (T.zetaMul (bin φ k))) = 0
  rw [hc, map_mul, map_natCast, hp, zero_mul]

theorem arc_J (hp : (p : κ) = 0) (P : HasBoundedZetaOrder T φ) {μ : Iwasawa κ T.LevelClassGroup} (hμ : μ ∈ T.J κ) :
    X ^ 2 * arc T P.hom (mapCoeff T.LevelClassGroup (padicIntHom p κ) T.zeta) ∣ arc T P.hom μ := by
  rw [← Ideal.mem_span_singleton]
  let f := (arc T P.hom).comp (mapCoeff T.LevelClassGroup (padicIntHom p κ))
  have h : T.J κ ≤ (T.J ℤ_[p]).map (mapCoeff T.LevelClassGroup (padicIntHom p κ)) := by
    refine le_of_eq ?_
    have e := map_prod (Ideal.mapHom (mapCoeff T.LevelClassGroup (padicIntHom p κ))) (fun v => augIdeal ℤ_[p] (Set.range fun h => T.art (T.incl v h))) T.primes
    refine Eq.trans ?_ e.symm
    refine Finset.prod_congr rfl fun v _ => ?_
    simp [Iwasawa.augIdeal, Ideal.mapHom, Ideal.map_span, Set.image_image, mapCoeff_of]
  refine ((h.trans (Ideal.map_le_iff_le_comap.2 (P.le.trans (sup_le ?_ ?_)))) :
    T.J κ ≤ (Ideal.span {X ^ 2 * f T.zeta}).comap (arc T P.hom)) hμ
  · intro ν hν
    rw [Ideal.mem_comap, Ideal.mem_comap, show arc T P.hom (mapCoeff T.LevelClassGroup (padicIntHom p κ) ν) = 0 from arc_arcIdeal T P.hom hp hν]
    exact zero_mem _
  · show _ ≤ (Ideal.span {X ^ 2 * f T.zeta}).comap f
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
      ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
    exact Ideal.mul_mono (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (arc_aug T P.hom)) 2) le_rfl

theorem order_prod' {ι : Type} (s : Finset ι) (f : ι → κ⟦X⟧) : (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.order_mul, ih]

theorem isAdapted (hp : (p : κ) = 0) (P : HasBoundedZetaOrder T φ) (x : Pt O (T.Tor N) κ) (o : Fin N → Fin N → ℕ)
    (ho : ∀ i j, T.zetaMul (bin φ (o i j)) ∉ T.ratios x.centre i j ∧ ∀ k < o i j, T.zetaMul (bin φ k) ∈ T.ratios x.centre i j)
    (hl : ∀ j, ∑ i ∈ Finset.Iio j, o i j ≤ 1) :
    IsAdapted T x fun j g => Ring.choose (φ g) (∑ i, o i j) := by
  intro j
  have key : ∀ i μ, μ ∈ T.ratios x.centre i j ↔ (x.pull (T.glob i / T.glob j)).zp μ = 0 := fun i μ => by
    simp only [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]; rfl
  let a : Fin N → Iwasawa κ T.LevelClassGroup := fun i => (x.pull (T.glob i / T.glob j)).zp.taylor T.zeta
  have hord : ∀ i, (arc T P.hom (a i)).order = (o i j : ℕ) := fun i => by
    rw [order_eq_nat, coeff_arc_taylor T P.hom]
    exact ⟨fun h => (ho i j).1 ((key i _).2 h), fun k hk => by rw [coeff_arc_taylor T P.hom]; exact (key i _).1 ((ho i j).2 k hk)⟩
  refine ⟨?_, fun μ hμ => ?_⟩
  · show T.int (∏ i, a i) (bin φ (∑ i, o i j)) ≠ 0
    have := hord
    rw [← coeff_arc T P.hom]
    refine (order_eq_nat.1 ?_).1
    rw [map_prod, order_prod', Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hord i
  · show T.int (μ * ∏ i ∈ Finset.Ioi j, a i) (bin φ (∑ i, o i j)) = 0
    rw [← coeff_arc T P.hom, map_mul, map_prod]
    refine coeff_of_lt_order _ (lt_of_lt_of_le ?_ le_rfl)
    obtain ⟨c, hc⟩ := arc_J T hp P hμ
    have hd : a j = mapCoeff T.LevelClassGroup (padicIntHom p κ) T.zeta := by
      refine RingHom.congr_fun (taylor_eq_mapCoeff T hp _ fun b => ?_) _
      rw [← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull, div_self']
      simp
    rw [← hd] at hc
    rw [hc, order_mul, order_mul, order_mul, order_X_pow, hord, order_prod', Finset.sum_congr rfl fun i _ => hord i, ← Nat.cast_sum]
    refine lt_of_lt_of_le (b := (((2 + o j j) + ∑ i ∈ Finset.Ioi j, o i j : ℕ) : ℕ∞)) ?_ ?_
    · refine Nat.cast_lt.2 ?_
      have := hl j
      have e : (Finset.univ : Finset (Fin N)) = Finset.Iio j ∪ ({j} ∪ Finset.Ioi j) := by
        ext i; simp; omega
      rw [e, Finset.sum_union (by simp [Finset.disjoint_left]; try omega), Finset.sum_union (by simp), Finset.sum_singleton]
      omega
    · push_cast
      exact add_le_add le_self_add le_rfl

variable {S : F.Lev} {ψ ξ : F.G → ℤ_[p]}

omit [PComplete p κ] in
theorem exists_isAdapted_baseChange_choose (x : Pt O (S.Tor N) κ) (ht : IsTowers S ψ ξ) (hs : S.IsSeedPt x.centre)
    (hlk : ∀ i j, i < j → S.zeta ∈ S.ratios x.centre i j → IsTowerLink S ψ ξ (S.ratios x.centre i j))
    (hbc : ∀ (F' : Fld E) (le : F' ≤ F), (S.above le).HasSplitArtinAndInjectiveUnits →
      (S.above le).ratios (baseChangeSeed le x.centre) = fun i j => (S.ratios x.centre i j).comap (norm S le)) (n : ℕ) :
    ∃ φ ∈ S.homs ℤ_[p], (∀ g, (p : ℤ_[p]) ^ n ∣ φ g - ψ g) ∧ ∃ m : Fin N → ℕ,
      ∀ (F' : Fld E), ∀ k ≤ n, ∀ (φ' : F'.G → ℤ_[p]) (h : IsLayer φ k φ'),
        IsAdapted (S.above h.le) (bc x h.le) fun j g => Ring.choose (φ' g) (m j) := by
  classical
  have hp : (p : κ) = 0 := by
    have := hs.eis_le (Lev.p_mem_eis (S := S))
    rw [Ideal.mem_comap, map_natCast] at this
    exact Ideal.mem_bot.1 ((IsLocalRing.maximalIdeal_eq_bot (R := κ)).le this)
  have : PComplete p κ := .of_mem (⊥ : Ideal κ) (Ideal.mem_bot.2 hp)
  obtain ⟨φ₀, hL⟩ := ht.lines
  have P := hL.hasBoundedZetaOrder_of_lines n.succ_pos
  set φ : F.G → ℤ_[p] := ψ + (p : ℤ_[p]) ^ n.succ • φ₀ with hφdef
  have := hs.prime
  have hex := fun i j : Fin N => exists_order S hp P (S.ratios x.centre i j)
  choose o ho using hex
  refine ⟨φ, P.hom, fun g => ⟨p * φ₀ g, by simp [φ, pow_succ]; ring⟩, fun j => ∑ i, o i j, fun F' k hk φ' l => ?_⟩
  obtain ⟨hφ', -⟩ := l.spec P.hom P.onto
  obtain ⟨d, hd⟩ : ∃ d, n.succ = k + d := ⟨n.succ - k, by omega⟩
  have l' : IsLayer ψ k (fun g => φ' g - (p : ℤ_[p]) ^ d * φ₀ (Fld.res l.le g)) := by
    refine ⟨l.le, fun g => (l.mem_iff g).trans ?_, fun g => ?_⟩
    · refine dvd_add_left ?_
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    · rw [mul_sub, l.eq, ← mul_assoc, ← pow_add, ← hd]
      simp [φ]
  have hT : (S.above l.le).HasSplitArtinAndInjectiveUnits := hypU_of_full (ht.isTowerLayer_above l').large.toFull
  have e : (S.above l.le).ratios (bc x l.le).centre = fun i j => (S.ratios x.centre i j).comap (norm S l.le) := hbc _ _ hT
  refine isAdapted _ hp (P.layer l) (bc x l.le) o (fun i j => ?_) fun j => ?_
  · rw [e]
    have hp' : (p : S.Λ) ∈ S.ratios x.centre i j := by simpa using hs.eis_le Lev.p_mem_eis
    have h1 := (l.order P.hom P.onto hp' (o i j)).2 (ho i j).2
    refine ⟨fun h2 => (ho i j).1 ((l.order P.hom P.onto hp' (o i j + 1)).1 (fun k hk => ?_) _ (Nat.lt_succ_self _)), h1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h3 | rfl
    exacts [h1 k h3, h2]
  · have zero : ∀ i, S.zeta ∉ S.ratios x.centre i j → o i j = 0 := fun i hz => by
      by_contra h0
      exact hz (zetaMul_bin_zero (φ := φ) S ▸ (ho i j).2 0 (Nat.pos_of_ne_zero h0))
    rcases Nat.eq_zero_or_pos j.1 with hj | hj
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i hi; simp at hi; omega
    obtain ⟨i₀, hi₀, hlink, huniq⟩ := hs.seed j hj
    rw [Finset.sum_eq_single i₀]
    · by_contra h1
      have h2 := (ho i₀ j).2 1 (by omega)
      have h3 : bin φ 1 = φ := funext fun g => Ring.choose_one_right _
      rw [h3] at h2
      refine (hlk i₀ j hi₀ hlink.zeta_mem).transverse ?_
      have hd' : (p : S.Λ) ∣ S.zetaMul φ - S.zetaMul ψ :=
        Lev.IsFn.p_dvd_int_sub _ (Lev.isFn_of_mem P.hom) (Lev.isFn_of_mem ht.hom) fun g => by simp [φ, pow_succ]
      have h4 := (S.ratios x.centre i₀ j).mem_of_dvd hd' (by simpa using hs.eis_le Lev.p_mem_eis)
      simpa using sub_mem h2 h4
    · intro i hi hne
      exact zero i fun hz => hne (huniq i (by simpa using hi) hz)
    · simp [hi₀]

end ArtinAllFieldsProofs.CharacterArcRegularity
