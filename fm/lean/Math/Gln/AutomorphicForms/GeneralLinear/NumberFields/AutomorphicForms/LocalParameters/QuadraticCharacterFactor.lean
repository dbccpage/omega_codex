import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Local.PlaceOfEmbedding₆
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top LocalInverseRoots
open WhittakerExponentBound (ind)
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem lr_one (A : LocalRootRules K) : lr (ch 1 : Sys K) = ch 1 := funext fun v => by
  obtain ⟨g, hg⟩ := (s_chr K).one
  have a : ∀ w, (⟨1, fun _ => g, 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters w (ch 1 w) := fun w => ⟨fun _ => ch 1 w, fun _ => hg w (by simp), by simp⟩
  exact (A.sat _ _ ⟨fun _ => rfl, .of_forall a⟩).2 v _ (a v)

theorem lr_ind (wi : WeakInduction K E) {f : Form E} {S c} (h : Par f S c) : lr (ind E c : Sys K) = ind E (lr c) := by
  have := s_Ra_adelesLocallyCompact E
  have := s_Ra_adelesLocallyCompact K
  have ev : ∀ᶠ w in cofinite, Sat w f.φ (c w) := S.eventually_cofinite_notMem.mono h
  have ei : Eigen f := ev.mono fun w s => ⟨_, s⟩
  obtain ⟨Y, hY⟩ := wi f S c h
  have hs : Has Y (ind E c) := ⟨(s_ExactTransfers_St_c1F K E f Y ⟨c, ev, hY⟩).1, hY⟩
  choose o β ho p _ using fun w => form (v := w) ei
  obtain rfl : lr c = β := funext fun w => eq ⟨⟨1, fun _ => f, 0⟩, fun _ => o w,
    ⟨fun _ => rfl, ev.mono fun u s => (sat_iff fun _ => rfl).2 ⟨fun _ => c u, fun _ => s, by simp⟩⟩, fun _ => ho w, by simpa using p w⟩
  funext v
  choose o' ho' using fun i => s_WhittakerRays_St_o0 K v _ (eigen hs i)
  refine eq ⟨Y, o', hs, ho', fun z => ?_⟩
  obtain ⟨T, hT, -⟩ := s_GodementJacquet_St_fib K E v
  have hT : {w : Pl E | w.under (𝓞 K) = v} = T := Set.ext fun w => (hT w).symm
  have key := s_SolubleTowerLemmas_St_indT K E v f Y o o' ei ⟨c, ev, hY⟩ (fun w _ => ho w) ho' z
  have ct : ∀ w ∈ T, ((((lr c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))).count z : ℕ) : ℤ) =
      if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then o w (z ^ w.asIdeal.inertiaDeg (𝓞 K)) else 0 := fun w hw => by
    obtain ⟨h0, hq⟩ := (numberFieldPlaces_aux_holds K E).2.2 w
    rw [Proofs₂.ExactTransfers_c1F.cnt _ h0 _ _ (by simpa using p w 0), p, hq, show w.under (𝓞 K) = v from hT.ge hw, norm_pow, pow_right_comm]
    simp only [pow_ne_zero_iff h0.ne', pow_lt_pow_iff_left₀ (sq_nonneg ‖z‖) (zero_le_two.trans ((numberFieldPlaces_residueCard_holds K).1 v)) h0.ne']
  simp only [ind, hT, finsum_mem_coe_finset] at key ⊢
  rw [Multiset.count_sum', Nat.cast_sum, Finset.sum_congr rfl ct]
  split_ifs with hz
  · simpa [hs.1 _] using (key hz.1).symm
  · simp

variable {v : Pl K} {a b : 𝓞 K} (ha : a ∈ v.asIdeal) (ha' : a ∉ v.asIdeal ^ 2) (hb : b ∈ v.asIdeal)
include ha ha' hb

theorem ramified {δ : E} (h : δ ^ 2 = algebraMap K E (b ^ 2 - 4 * a : 𝓞 K)) (w : Pl E) (hw : w.under (𝓞 K) = v) : w.asIdeal.ramificationIdx (𝓞 K) ≠ 1 := by
  subst hw
  have h0 := (w.under (𝓞 K)).ne_bot
  have r : ((algebraMap K E b + δ) / 2) ^ 2 - algebraMap K E b * ((algebraMap K E b + δ) / 2) + algebraMap K E a = 0 := by
    push_cast at h
    simp only [map_ofNat] at h
    linear_combination h / 4
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 E, (α : E) = (algebraMap K E b + δ) / 2 := (IsIntegralClosure.isIntegral_iff (A := 𝓞 E) (R := 𝓞 K)).1
    ⟨.X ^ 2 - .C b * .X + .C a, by monicity!, by simpa [Polynomial.eval₂_add, Polynomial.eval₂_sub] using! r⟩
  have e : algebraMap _ _ a = algebraMap _ _ b * α - α * α := RingOfIntegers.ext (show algebraMap K E a = algebraMap K E b * α - α * α by rw [hα]; linear_combination r)
  replace hb : algebraMap _ _ b ∈ w.asIdeal := hb
  have m : α ∈ w.asIdeal := (w.isPrime.mem_or_mem ((Submodule.sub_mem_iff_right _ (Ideal.mul_mem_right _ _ hb)).1 (e ▸ Ideal.mem_comap.1 ha))).elim id id
  have g : Ideal.span {a} ⊔ (w.under (𝓞 K)).asIdeal ^ 2 = _ ^ 1 := Ideal.eq_prime_pow_of_succ_lt_of_le h0
    (le_sup_right.lt_of_ne fun x => ha' (x ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))) (sup_le (by simpa using ha) (Ideal.pow_le_pow_right one_le_two))
  have le : (w.under (𝓞 K)).asIdeal.map (algebraMap _ (𝓞 E)) ≤ w.asIdeal := Ideal.map_comap_le
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ _ h0, Ideal.ramificationIdx'_ne_one_iff le, ← pow_one (w.under (𝓞 K)).asIdeal, ← g, Ideal.map_sup, Ideal.map_pow, Ideal.map_span]
  refine sup_le ?_ (Ideal.pow_right_mono le 2)
  simpa [e, sq] using sub_mem (Ideal.mul_mem_mul hb m) (Ideal.mul_mem_mul m m)

theorem card_ind {δ : E} (h : δ ^ 2 = algebraMap K E (b ^ 2 - 4 * a : 𝓞 K)) : 2 ≤ Module.finrank K E ∧ 2 * (ind E (ch 1) v).card ≤ Module.finrank K E := by
  obtain ⟨T, hT, s, pos, e⟩ := s_GodementJacquet_St_fib K E v
  obtain ⟨w, hw⟩ := (numberFieldPlaces_aux_holds K E).2.1 v
  have two : 2 * ∑ w ∈ T, w.asIdeal.inertiaDeg (𝓞 K) ≤ Module.finrank K E := by
    rw [← s, Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw => Nat.mul_le_mul_right _ (by have := pos w hw; have := ramified ha ha' hb h w ((hT w).1 hw); omega)
  have := ((numberFieldPlaces_aux_holds K E).2.2 w).1.trans_le (Finset.single_le_sum (f := fun w : Pl E => w.asIdeal.inertiaDeg (𝓞 K)) (fun _ _ => Nat.zero_le _) ((hT w).2 hw))
  refine ⟨by omega, le_trans (Nat.mul_le_mul_left _ ?_) two⟩
  rw [show ind E (ch 1) v = _ from e _, Multiset.card_sum]
  exact Finset.sum_le_sum fun w _ => by simpa [ch] using Polynomial.card_nthRoots _ _

theorem not_square : ¬ IsSquare ((b ^ 2 - 4 * a : 𝓞 K) : K) := fun ⟨δ, h⟩ => by
  simpa using (card_ind (E := K) ha ha' hb ((sq δ).trans h.symm)).1

theorem lr_leg (A : ∀ (K : Type) [Field K] [NumberField K], LocalRootRules K) (wt : AllWeakTransfers) (w1 : IsWeaklyAutomorphic (ch 1 : Sys K)) (w2 : IsWeaklyAutomorphic (ch (leg (b ^ 2 - 4 * a)))) :
    lr (ch (leg (b ^ 2 - 4 * a))) v = 0 := by
  have ns := not_square ha ha' hb
  set d := b ^ 2 - 4 * a
  have : Fact (∀ r : K, r ^ 2 ≠ d + 0 * r) := ⟨fun r h => ns ⟨r, by linear_combination -h⟩⟩
  let E := QuadraticAlgebra K d 0
  have : NumberField E := .of_module_finite K E
  have r : Module.finrank K E = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have h : (QuadraticAlgebra.omega : E) ^ 2 = algebraMap K E d := by rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp [E]
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement K (2 * d) (mul_ne_zero two_ne_zero fun h => ns (by simp [h]))
  have e : ind E (ch 1) =ᶠ[cofinite] ch 1 + ch (leg d) := T.eventually_cofinite_notMem.mono fun u hu => by
    rcases number_field_places_sqrt_statement K E d _ r h ns T (fun u => (hT u).2) u hu with ⟨x, y⟩ | ⟨x, y⟩
    · simpa [ch, x] using! Proofs₂.QuadraticCharacterExistence.ind_split u y
    · simpa [ch, x] using! Proofs₂.QuadraticCharacterExistence.ind_inert u y
  obtain ⟨g, hg⟩ := (s_chr E).one
  have c := (card_ind ha ha' hb h).2
  rw [← lr_one (A E), ← lr_ind (c := ch 1) (wt K E).1 hg, (A K).congr _ _ e, (A K).add.2 _ _ w1 w2, lr_one (A K), r, Pi.add_apply, Multiset.card_add, ch, Multiset.card_singleton] at c
  exact Multiset.card_eq_zero.1 (by omega)

end GeneralLinearForms.Local.PlaceOfEmbedding₆
