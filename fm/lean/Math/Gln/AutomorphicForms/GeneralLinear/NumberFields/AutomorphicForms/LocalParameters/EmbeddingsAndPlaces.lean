import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.EmbeddingOrbits
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters

open NumberField Filter Complex RamanujanSelberg MeasureTheory QuaternionForms
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top EmbeddingsAndPlaces₂

namespace EmbeddingsAndPlaces₂
variable {M : Model} {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

def IsEmbeddingPlaceWeighting (g : LG p) (V : Finset (Pl K)) (n : Pl K → ℕ) (ψ : C(M.H K, ℂ)) (c : Pl K → ℂ) : Prop :=
  ∀ φ γ, M.Tr φ γ → ∑ t : K →+* PadicAlgCl p, mean (M.loc t (ψ * φ :)) g = ∑ w ∈ V, c w * ((lr γ w).map (sp (q w) (n w) g.2)).sum

theorem IsEmbeddingPlaceWeighting.prod (tr : M.TrRules K) (lc : M.LocRules K p) (l : LrTw K) {g : LG p} {V n} {ψ : C(M.H K, ℂ)} {c} (h : IsEmbeddingPlaceWeighting g V n ψ c) {χ e} (he : Chr e)
    (e1 : ∀ w, ‖e w‖ = 1) (hχ : M.Tr χ (ch e)) (a : Pl K → ℂ) (s : Finset (Pl K)) :
    IsEmbeddingPlaceWeighting g V n (ψ * ∏ x ∈ s, (χ - .const _ (a x))) fun w => c w * ∏ x ∈ s, (e w ^ n w - a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert x s hx ih =>
    intro φ γ h1
    have e0 : (fun v => ten (ch e v) (γ v)) = tw γ e := funext fun v => by simp [ten, ch, tw, mul_comm]
    have e2 : ∀ (Q : C(M.H K, ℂ)) (t : K →+* PadicAlgCl p), M.loc t (ψ * ((χ - .const _ (a x)) * Q) * φ :) =
        fun y => M.loc t (ψ * Q * (χ * φ) :) y - a x * M.loc t (ψ * Q * φ :) y := fun Q t => funext fun y => by
      obtain ⟨J, hJ⟩ := lc.hom t
      by_cases hy : y ∈ CompletionLanglandsSubgroup t
      · simp [hJ _ ⟨y, hy⟩]; ring
      · simp [lc.off t _ y hy]
    have e3 : ∀ w z, sp (q w) (n w) g.2 (z * e w) = sp (q w) (n w) g.2 z * e w ^ n w := fun w z => by
      simp only [sp, norm_mul, e1, mul_one]; ring
    simp only [Finset.prod_insert hx, e2, mean_sub (lc.cont _ _) (lc.cont _ _)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ih _ _ (e0 ▸ tr.mul _ _ _ _ hχ h1), ih _ _ h1, l γ e ((M.aut K γ).2 ⟨φ, h1⟩) he,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [tw, Multiset.map_map, Function.comp, e3, Multiset.sum_map_mul_right]
    ring

theorem finOrder {a z : ℂ} {s : Set ℂ} (hs : s.Finite) (ha : a ≠ 0) (hz : z ≠ 0) (h : ∀ n : ℕ, a * z ^ n ∈ s) : IsOfFinOrder z := by
  obtain ⟨i, j, ij, e⟩ := hs.exists_lt_map_eq_of_forall_mem h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨j - i, by omega, ?_⟩
  rw [pow_sub₀ _ hz ij.le, ← mul_left_cancel₀ ha e, mul_inv_cancel₀ (pow_ne_zero _ hz)]

end EmbeddingsAndPlaces₂

theorem embeddings_match_places : PlaceMatchingStatement := by
  intro M R K _ _ p
  obtain ⟨api, l, tr, R⟩ := R K
  obtain ⟨lc, four⟩ := R p
  have dg := s_deg (dirichletMeanRulesImplication_holds s_chr) K
  have cr := s_chr K
  have pos : ∀ w : Pl K, 0 < primeDegreeK w := fun w => (dg.deg w).1 ▸ Ideal.inertiaDeg_pos _ _
  obtain ⟨ε, hε⟩ := rational_places_aux_one
  obtain ⟨V, -, hV⟩ := dg.fib (ε p)
  replace hV : ∀ w : Pl K, ((p : ℕ) : 𝓞 K) ∈ w.asIdeal ↔ w ∈ V := fun w => (dg.mem p _ (((hε p).2 p).1.2 dvd_rfl) w).trans (hV w).symm
  obtain ⟨κ, ⟨κ1, fr⟩, hκ⟩ := s_ComplexPlaces_St_hkG K V primeDegreeK fun w _ => pos w
  have κ0 : ∀ w n, κ w ^ (n : ℕ) ≠ 0 := fun w n => pow_ne_zero _ (norm_ne_zero_iff.1 (by simp [κ1]))
  have cκ : Chr κ := (hκ 1).imp fun _ h w _ => by simpa [ch] using h w
  obtain ⟨χ, tχ, χ1, χm⟩ := tr.chr κ cκ
  have tχ' : M.Tr (star χ) (ch κ⁻¹) := by
    convert tr.star _ _ tχ
    funext w
    simp [ch, cj, inv_eq_conj (κ1 w)]
  have one : ∀ (v : Pl K) j c, ((lr (ch 1) v).map (sp (q v) j c)).sum = 1 := fun v j c => by
    obtain ⟨o, ho⟩ := cr.one
    have y : ∀ w, (⟨1, fun _ => o, 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters w (ch 1 w) := fun w => ⟨fun _ => _, fun _ => ho w (by simp), by simp [ch]⟩
    rw [(api.sat _ _ ⟨fun _ => rfl, .of_forall y⟩).2 v _ (y v)]
    simp [ch, sp, spinChar]
  choose J hJ using lc.hom
  let W : ℕ → Finset (Pl K) := fun k => V.filter (primeDegreeK · ∣ k)
  let x : ℕ → Pl K → ℂ := fun k w => κ w ^ (k / primeDegreeK w)
  have sep : ∀ k, 0 < k → ∀ v ∈ W k, ∀ w ∈ W k, IsOfFinOrder (x k v / x k w) → v = w := fun k hk v hv w hw h => by
    obtain ⟨hv, dv⟩ := Finset.mem_filter.1 hv
    obtain ⟨hw, dw⟩ := Finset.mem_filter.1 hw
    refine by_contra fun n => fr v hv w hw n (.of_pow (n := k) ?_ hk.ne')
    convert h.pow (n := primeDegreeK v * primeDegreeK w) using 1
    simp only [x, div_pow, ← pow_mul]
    rw [← mul_assoc, Nat.div_mul_cancel dv, mul_comm (primeDegreeK v) (primeDegreeK w), ← mul_assoc, Nat.div_mul_cancel dw, mul_comm k, mul_comm k]
  have sep' : ∀ k, 0 < k → ∀ v ∈ W k, ∀ w ∈ W k, x k v = x k w → v = w := fun k hk v hv w hw h =>
    sep k hk v hv w hw (by rw [h, div_self (κ0 _ _)]; exact .one)
  have w1 : ∀ (g : LG p) (k : ℕ), 0 < k → WeilGroup.deg g.1 = k → IsEmbeddingPlaceWeighting (M := M) g (W k) (k / primeDegreeK ·) 1 (primeDegreeK ·) := fun g k hk hg φ γ h => by
    rw [one_mul, (four φ γ h).2 g ⟨k, hk⟩ hg, show {v : Pl K | ((p : ℕ) : 𝓞 K) ∈ v.asIdeal} = V from Set.ext hV, finsum_mem_coe_finset, Finset.sum_filter]
    rfl
  have val : ∀ t (g : CompletionLanglandsSubgroup t) (k : ℕ), 0 < k → WeilGroup.deg g.1.1 = k → ∃ w ∈ W k, χ (J t g) = x k w := fun t g k hk hg => by
    have := (((w1 g k hk hg).prod tr lc l cκ κ1 tχ (x k) (W k)).prod tr lc l (cr.inv _ cκ) (by simp [κ1]) tχ' (fun w => conj (x k w)) (W k)) 1 _ tr.one
    rw [Finset.sum_eq_zero (s := W k) fun w hw =>
      mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right _ (Finset.prod_eq_zero hw (sub_self _))) _) _, one_mul, mul_one] at this
    choose r r0 r1 r2 using fun s => mean_normSq (g := g) (lc.cont s (∏ w ∈ W k, (χ - .const _ (x k w))))
    have z : ∑ s, r s = 0 := by
      rw [← ofReal_eq_zero, ofReal_sum, ← this]
      refine Finset.sum_congr rfl fun s _ => (r1 s).symm.trans (congrArg (mean · _) (funext fun y => ?_))
      by_cases hy : y ∈ CompletionLanglandsSubgroup s
      · rw [hJ _ _ ⟨y, hy⟩, hJ _ _ ⟨y, hy⟩, ← mul_conj]; simp
      · simp [lc.off s _ y hy]
    simpa [hJ, Finset.prod_eq_zero_iff, sub_eq_zero] using r2 t ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => r0 s).1 z t (Finset.mem_univ t))
  obtain ⟨u, d, hd, du, hu⟩ : ∃ (u : LG p) (d : ℕ), 0 < d ∧ WeilGroup.deg u.1 = d ∧ ∀ t : K →+* PadicAlgCl p, u ∈ CompletionLanglandsSubgroup t := by
    obtain ⟨Φ, hΦ⟩ := Local.deg_surjective (p := p) 1
    obtain ⟨d, hd, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_iInf_ne_zero fun t => (lc.isOpen t).2.index_ne_zero) (Φ, 1)
    exact ⟨_, d, hd, by simp [Local.Fields.deg_pow, hΦ], Subgroup.mem_iInf.1 h⟩
  choose ν νW νu using fun t => val t ⟨u, hu t⟩ d hd du
  have xp : ∀ k m, ∀ w ∈ W k, w ∈ W (k * m) ∧ x k w ^ m = x (k * m) w := fun k m w hw => by
    obtain ⟨hw, dw⟩ := Finset.mem_filter.1 hw
    exact ⟨Finset.mem_filter.2 ⟨hw, dw.mul_right m⟩, by simp only [x, ← pow_mul, Nat.div_mul_right_comm dw]⟩
  have hν : ∀ t (g : CompletionLanglandsSubgroup t) (k : ℕ), 0 < k → WeilGroup.deg g.1.1 = k → ν t ∈ W k ∧ χ (J t g) = x k (ν t) := fun t g k hk hg => by
    obtain ⟨w, hw, e⟩ := val t g k hk hg
    let c : CompletionLanglandsSubgroup t →* ℂ := .comp ⟨⟨χ, χ1⟩, χm⟩ (J t).toMonoidHom
    suffices w = ν t from this ▸ ⟨hw, e⟩
    refine sep _ (mul_pos hk hd) w (xp k d w hw).1 _ (mul_comm d k ▸ (xp d k _ (νW t)).1)
      (finOrder ((W k).finite_toSet.image (x k)) (κ0 w (k / primeDegreeK w)) (div_ne_zero (κ0 _ _) (κ0 _ _)) fun n => ?_)
    obtain ⟨w', hw', e'⟩ := val t (g * (g ^ d / ⟨u, hu t⟩ ^ k) ^ n) k hk (by
      simp [div_eq_mul_inv, Local.Fields.deg_pow, hg, du, mul_comm])
    refine ⟨w', hw', e'.symm.trans (?_ : c _ = _)⟩
    rw [map_mul, map_pow, map_div, map_pow, map_pow, ← (xp k d w hw).2, mul_comm k, ← (xp d k _ (νW t)).2, ← νu, ← e]
    exact congrArg₂ _ e rfl
  have dvd : ∀ t, ∀ g ∈ CompletionLanglandsSubgroup t, (primeDegreeK (ν t) : ℤ) ∣ WeilGroup.deg g.1 := fun t g hg => by
    have : ∀ g ∈ CompletionLanglandsSubgroup t, 0 < WeilGroup.deg g.1 → (primeDegreeK (ν t) : ℤ) ∣ WeilGroup.deg g.1 := fun g hg h => by
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h.le
      exact hk ▸ Int.natCast_dvd_natCast.2 (Finset.mem_filter.1 (hν t ⟨g, hg⟩ k (by omega) hk).1).2
    obtain h | h | h := lt_trichotomy 0 (WeilGroup.deg g.1)
    exacts [this g hg h, h ▸ dvd_zero _, dvd_neg.1 (this g⁻¹ (inv_mem hg) (neg_pos.2 h))]
  have cj : ∀ φ γ, M.Tr φ γ → ∀ (w : WeilGroup p) (t : K →+* PadicAlgCl p) g, M.loc (w • t) φ ((w, 1) * g * (w, 1)⁻¹) = M.loc t φ g :=
    fun φ γ ⟨⟨_, h⟩, _⟩ w t g => lc.conj t φ (w, 1) g h.map_conj
  have mc : ∀ φ γ, M.Tr φ γ → ∀ (w : WeilGroup p) (t : K →+* PadicAlgCl p) g, mean (M.loc (w • t) φ) g = mean (M.loc t φ) g := fun φ γ h w t g => by
    simp only [← mean_conj (lc.cont (w • t) φ) w, cj φ γ h]
  have νc : ∀ (w : WeilGroup p) t, ν (w • t) = ν t := fun w t => sep' d hd _ (νW _) _ (νW _) <| by
    have m : (w, 1) * u * (w, 1)⁻¹ ∈ CompletionLanglandsSubgroup (w • t) := mem_embeddingStabilizer_iff_smul_eq.2 (by simp [mul_smul, mem_embeddingStabilizer_iff_smul_eq.1 (hu t)])
    rw [← νu t, ← hJ t χ, ← cj _ _ tχ w, hJ _ _ ⟨_, m⟩, (hν _ ⟨_, m⟩ d hd (by simp [du])).2]
  have five : ∀ φ γ, M.Tr φ γ → ∀ v ∈ V, ∀ (g : LG p) (j : ℕ), 0 < j → WeilGroup.deg g.1 = primeDegreeK v * j →
      ∑ t with ν t = v, mean (M.loc t φ) g = primeDegreeK v * ((lr γ v).map (sp (q v) j g.2)).sum := fun φ γ h v hv g j hj hg => by
    obtain ⟨k, ek⟩ : ∃ k, k = primeDegreeK v * j := ⟨_, rfl⟩
    have hk : 0 < k := ek ▸ mul_pos (pos v) hj
    replace hg : WeilGroup.deg g.1 = k := by rw [hg, ek, Nat.cast_mul]
    have vW : v ∈ W k := Finset.mem_filter.2 ⟨hv, j, ek⟩
    have z : ∀ w ∈ W k, w ≠ v → ∏ y ∈ (W k).erase v, (x k w - x k y) = 0 := fun w hw n => Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n, hw⟩) (sub_self _)
    have := (w1 g k hk hg).prod tr lc l cκ κ1 tχ (x k) ((W k).erase v) φ γ h
    rw [Finset.sum_eq_single_of_mem v vW fun w hw n => mul_eq_zero_of_left (mul_eq_zero_of_right _ (z w hw n)) _] at this
    refine mul_left_cancel₀ (a := ∏ y ∈ (W k).erase v, (x k v - x k y)) (Finset.prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 fun e =>
      (Finset.mem_erase.1 hw).1 (sep' k hk _ vW _ (Finset.mem_erase.1 hw).2 e).symm) ?_
    rw [← Nat.mul_div_cancel_left j (pos v), ← ek, mul_left_comm, ← mul_assoc, ← this, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ite_zero_mul]
    refine (mean_congr fun y dy => ?_).symm
    by_cases hy : y ∈ CompletionLanglandsSubgroup t
    · obtain ⟨a, b⟩ := hν t ⟨y, hy⟩ k hk (dy.trans hg)
      split_ifs with e
      · simp [hJ _ _ ⟨y, hy⟩, b, e]
      · simp [hJ _ _ ⟨y, hy⟩, b, z _ a e]
    · simp [lc.off t _ y hy]
  have m1 : ∀ t, ∀ g ∈ CompletionLanglandsSubgroup t, ram t * mean (M.loc t (1 : C(M.H K, ℂ))) g = 1 := fun t g hg =>
    (avg (lc.isOpen t).1 hg (lc.off t _)).2 fun y hy => hJ _ _ ⟨y, hy⟩
  have sum : ∀ v ∈ V, ∑ t with ν t = v, (ram t : ℝ)⁻¹ = primeDegreeK v := fun v hv => by
    have := five _ _ tr.one v hv (u ^ primeDegreeK v) d hd (by simp [Local.Fields.deg_pow, du])
    simp only [one, mul_one, fun t => eq_inv_of_mul_eq_one_right (m1 t _ (pow_mem (hu t) (primeDegreeK v)))] at this
    exact ofReal_injective (by simpa using this)
  have νV : ∀ t, ν t ∈ V := fun t => (Finset.mem_filter.1 (νW t)).1
  refine ⟨ν, fun v => (hV v).trans ⟨fun hv => ?_, fun ⟨t, e⟩ => e ▸ νV t⟩, fun t => ?_⟩
  · obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum v hv).trans_ne (Nat.cast_ne_zero.2 (pos v).ne'))
    exact ⟨t, (Finset.mem_filter.1 ht).2⟩
  have orb := count (t := t) (fun w => ⟨by simp [νc], by
    have := m1 _ u (hu (w • t))
    rw [mc _ _ tr.one, ← m1 t u (hu t)] at this
    exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (m1 t u (hu t))) this⟩) (fun w h => dvd t (w, 1) (mem_embeddingStabilizer_iff_smul_eq.2 h)) (sum _ (νV t))
  have six : ∀ φ γ, M.Tr φ γ → ∀ (g : LG p) (j : ℕ), 0 < j → WeilGroup.deg g.1 = primeDegreeK (ν t) * j →
      (Finset.univ.filter (ν · = ν t)).card * mean (M.loc t φ) g = primeDegreeK (ν t) * ((lr γ (ν t)).map (sp (q (ν t)) j g.2)).sum := fun φ γ h g j hj hg => by
    rw [← five φ γ h _ (νV t) g j hj hg, ← nsmul_eq_mul]
    refine (Finset.sum_eq_card_nsmul fun s hs => ?_).symm
    obtain ⟨w, rfl⟩ := orb s hs
    exact mc φ γ h w t g
  have f0 : (primeDegreeK (ν t) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pos _).ne'
  refine ⟨⟨dvd t, by_contra fun n => ?_⟩, fun φ γ h => ⟨(four φ γ h).1 _ ((hV _).2 (νV t)), fun g hg j dj => ?_⟩⟩
  · obtain ⟨Φ, hΦ⟩ := Local.deg_surjective (p := p) (primeDegreeK (ν t))
    have := six _ _ tr.one (Φ, 1) 1 one_pos (by simpa using hΦ)
    rw [one, mean_congr (a := 0) (F' := 0) fun y dy => (lc.off t _ y fun hy => n ⟨y, hy, dy.trans hΦ⟩).trans (zero_mul _).symm] at this
    exact f0 (by simpa using this.symm)
  · have a := six _ _ tr.one g j j.pos dj
    rw [one] at a
    rw [(avg (lc.isOpen t).1 hg (lc.off t _)).1]
    refine mul_left_cancel₀ f0 ?_
    linear_combination six φ γ h g j j.pos dj - ram t * mean (M.loc t φ) g * a + (Finset.univ.filter (ν · = ν t)).card * mean (M.loc t φ) g * m1 t g hg

end GeneralLinearForms.Local
