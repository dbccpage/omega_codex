import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.FourierTransform
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.EulerProduct
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ArtinMap
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Defs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc Filter Topology
open WithZero (exp log)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem)
open ArtinAllFields.Zeta.RankOneMeasure (shell)
open EF.Op.EulerCycleRatio (detOn)
variable {K W C : Type} [Field K] [NumberField K] [CommRing W] [CommRing C] {p j : ℕ} [hp : Fact p.Prime] [hj : Fact j.Prime] {e : AddChar ℚ W} (D : Dat K j e) {S : Set (Pl K)} {z u : K}

theorem ev_wildIdele (h : z ≠ 0) (v) : ev v (atJ j z).1 = algebraMap K _ (if v ∈ wild j K then z else 1) := by
  rw [atJ, ev_part, principalIdeleOrOne, dif_neg h]; split_ifs; exacts [rfl, (map_one _).symm]

theorem wildIdele_mul (a : z ≠ 0) (b : u ≠ 0) : atJ j (z * u) = atJ j z * atJ j u := by simp [atJ, principalIdeleOrOne, a, b]

theorem Dat.map_num {R : Type} [CommRing R] (φ : R →+* C) (f χ) : φ (D.num f χ) = D.num (fun w => φ (f w)) fun z => φ (χ z) := by
  simp only [Dat.num, gs, map_sum, map_mul, map_prod, map_wt, apply_ite φ, map_zero]
theorem Dat.map_den {R : Type} [CommRing R] (φ : R →+* C) (χ) : φ (D.den χ) = D.den fun z => φ (χ z) := by simp [Dat.den]

variable (cop : ¬ p ∣ j)
include cop

theorem tame_j {v} (m : v ∈ wild j K) : v ∉ wild p K := wild_cop (hp.out.coprime_iff_not_dvd.2 cop).symm m

open EF.Op.EulerCycleRatio.RatioDeterminant in
theorem map_wildIdele_mul_of_isWildMultiple {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] {u z : K} {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] (f : (Af K)ˣ →* G) (u0 : u ≠ 0) (h : IsWildMultiple j (z - 1)) : f (atJ j (u * z)) = f (atJ j u) := by
  have z0 := (h.un fun _ _ => map_one _).ne
  rw [wildIdele_mul u0 z0, map_mul, mul_eq_left, atJ, ← Sh.FixedFieldPlaces.prod_part _ (finite_wild j K), map_prod]
  refine Finset.prod_eq_one fun v m => ArtinSoluble.IsFiniteZpModule.eq_one fun U => ?_
  rw [Set.Finite.mem_toFinset] at m
  have n : ‖(p : v.adicCompletion K)‖ = 1 := by simpa only [map_natCast] using (FinitePlace.norm_eq_one_iff_notMem K v _).2 (tame_j cop m)
  have lt : ‖(evU v (principalIdeleOrOne z)).val - 1‖ < 1 := by
    have := (h v m).trans_lt (mem_wild.1 m)
    rw [← ArtinSoluble.Z.K.Ad.v_alg, map_sub, map_one] at this
    rw [principalIdeleOrOne, dif_neg z0]; exact Valued.toNormedField.norm_lt_one_iff.2 this
  obtain ⟨i, m⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem U
  obtain ⟨y, e, -⟩ := Sh.Meta.MetaplecticWeights.exists_root (F := v.adicCompletion K) (q := p ^ i) (u := evU v (principalIdeleOrOne z)) (by rwa [Nat.cast_pow, norm_pow, n, one_pow, one_pow]) (.one_left _)
  rw [show ArtinAllFields.Cx.part {v} (principalIdeleOrOne z) = ArtinAllFields.Cx.part {v} (ArtinSoluble.L.Op.idele v y ^ p ^ i) by rw [part_eq, part_eq, map_pow, evU_idele, e], map_pow, map_pow]
  exact m _

theorem eps_wildIdele_eq_one_iff (X : Side p K) (z0 : z ≠ 0) {x : (Af K)ˣ} (h : ∀ v, v.valuation K (if v ∈ wild j K then z else 1) = val v x.1) : eps p .univ ℤ_[p] (atJ j z) = 1 ↔ EpsilonCharacter.ideleAbsoluteValue x = 1 := by
  have := X.totallyComplex
  have k := EpsilonCharacter.eps_eq (p := p) .univ (atJ j z)
  rw [part_univ, EpsilonCharacter.nm_eq_one_of_part_wild_eq_one (idele_ext fun v => by by_cases m : v ∈ wild j K <;> simp [atJ, m, tame_j cop]), one_mul,
    show EpsilonCharacter.ideleAbsoluteValue (atJ j z) = EpsilonCharacter.ideleAbsoluteValue x from finprod_congr fun v => by rw [val_of_ev (ev_wildIdele z0 v), h]] at k
  rw [← Rat.cast_inj (α := ℚ_[p]), ← k, Rat.cast_one, Units.ext_iff]; exact Subtype.ext_iff

theorem eps_wildIdele_eq_one_of_unit (X : Side p K) (h : IsWildUnit j z) : eps p .univ ℤ_[p] (atJ j z) = 1 :=
  (eps_wildIdele_eq_one_iff cop X h.ne (x := 1) fun v => by split_ifs with m <;> simp [h v, m]).2 (map_one _)

theorem Dat.eps_π (X : Side p K) (v) : eps p .univ ℤ_[p] (atJ j (D.π v : K)) ≠ 1 := by
  rw [Ne, eps_wildIdele_eq_one_iff cop X (D.π_ne v) (x := unif v.1) fun w => ?_, EpsilonCharacter.absv_unif_eq_inv_absNorm]
  · simpa using v.1.isPrime.ne_top
  by_cases m : w ∈ wild j K
  · rw [if_pos m, D.val_π v ⟨w, m⟩, valuation_unif]; simp only [Subtype.ext_iff]
  rw [if_neg m, valuation_unif, if_neg fun e : w = v.1 => m (e ▸ v.2), map_one]

variable (sj : wild j K ⊆ S) {χ : (Af K)ˣ →* C} (pr : ∀ u, χ (princ u) = 1) (unr : ∀ a, IsSUnit S a → χ (ArtinAllFields.Cx.part Sᶜ a) = 1)

variable (p S χ) in
def fn (a : (Af K)ˣ) (l : K) (y : Mat K 1 1) : C := if ∀ v ∈ wild p K, val v (y 0 0) = 1 then
  (fun y : Af K => if y ∈ shell S a then χ (EF.Op.EulerCycleRatio.cl S a⁻¹ (sc y)) else 0) (idem (wild p K) * algebraMap _ _ l + idem (wild p K)ᶜ * y 0 0) else 0

include sj pr unr in
theorem fn_pt {a : (Af K)ˣ} {l : Kˣ} {n} (hn : ideleDivisor₃ (princ l / a) = n) (z) : fn p S χ a l (pt p j l.1 (D.pw (n ·) / l * z)) =
    if IsWildUnit j z then (if Ok (wild j K) S n then χ (ArtinAllFields.Cx.part Sᶜ (ofD n)) else 0) * χ (atJ j (D.pw (n ·) * z)) else 0 := by
  rw [fn, if_pos fun v m => by rw [val_of_ev (ev_pt cop), if_neg (tame_j cop · m), if_pos m, map_one], ite_mul, zero_mul, ← ite_and]
  generalize hy : idem (wild p K) * _ + _ = y
  have ey v : ev v y = algebraMap K _ (l / if v ∈ wild j K then D.pw (n ·) * z else 1) := by
    rw [← hy, map_add, map_mul, map_mul, ev_pt cop, ev_idem, ev_idem, ev_alg, div_mul_eq_mul_div, inv_div]
    by_cases m : v ∈ wild j K
    · simp only [m, tame_j cop m, Set.mem_compl_iff, not_false_eq_true, if_true, if_false, zero_mul, zero_add, one_mul]
    by_cases k : v ∈ wild p K <;> simp [m, k]
  have vl (v : Pl K) : v.valuation K l.1 = exp (-n v) * val v a.1 := by rw [← hn, ← val_eq_exp_neg_ideleDivisor, ← map_mul, ← Units.val_mul, div_mul_cancel]; exact (val_alg _).symm
  refine if_ctx_congr (.trans (forall_congr' fun v => ?_) forall_and) (fun k => ?_) fun _ => rfl
  · rw [val_of_ev (ey v), map_div₀, vl]
    by_cases m : v ∈ wild j K
    · rw [if_pos m, map_mul, D.valuation_uniformizerPow ⟨v, m⟩, mul_div_mul_left _ _ WithZero.exp_ne_zero]
      simp +contextual [m, sj m, div_eq_mul_inv, EpsilonCharacter.val_ne]
    rw [if_neg m, map_one, div_one, val_eq_exp_neg_ideleDivisor, ← WithZero.exp_add, WithZero.exp_le_exp, WithZero.exp_inj]
    simp [m]
  have n0 := mul_ne_zero (D.uniformizerPow_ne_zero₃ (n ·)) k.1.ne
  generalize D.pw (n ·) * z = b at ey n0
  obtain rfl : y = (princ l / atJ j b).1 := ArtinSoluble.Z.K.Ad.ev_ext fun v => by
    rw [ey, ← val_evalUnits, map_div, Units.val_div_eq_div_val, val_evalUnits, val_evalUnits, ev_wildIdele n0, map_div₀]; rfl
  have dt (x : (Af K)ˣ) : detOn S (sc x.1) = ArtinAllFields.Cx.part S x := by
    have : idem S * ((sc x.1).det - 1) + 1 = (ArtinAllFields.Cx.part S x).1 := by rw [val_part', Matrix.det_fin_one, add_comm]; rfl
    rw [detOn, dif_pos ⟨_, this.symm⟩]; exact Units.ext this
  rw [EF.Op.EulerCycleRatio.cl, dt, ← one_mul (χ (ArtinAllFields.Cx.part Sᶜ (ofD n))), ← unr (princ l / a / ofD n) (isSUnit_iff_ideleDivisor.2 fun v _ => by rw [ideleDivisor_div, hn, ideleDivisor_ofDivisor, sub_self]; rfl),
    ← map_mul, ← map_mul, ← map_mul, div_mul_cancel, ← one_mul (χ (_ / _)), ← pr l, ← map_mul]
  refine congrArg χ (idele_ext fun v => ?_)
  by_cases m : v ∈ S
  · simp [m, -evalUnits_princ]
  simp [m, atJ, mt (@sj v) m, div_eq_mul_inv]

omit cop in
theorem Dat.euler {C I : Type} [Field C] [Fintype I] {ι : ℂ →+* C} {χ : (Af K)ˣ →* C} (alg : ∀ x, ∃ c, ι c = χ x) (sj : wild j K ⊆ S)
    (unr : ∀ a, IsSUnit S a → χ (ArtinAllFields.Cx.part Sᶜ a) = 1) {a : I → (Af K)ˣ} (reps : ∀ x, ∃! i, ∃ γ, IsSUnit ∅ (x * princ γ / a i))
    {f : I → Kˣ ⧸ (Units.map (algebraMap (𝓞 K) K).toMonoidHom).range → ℂ} {z : I → ℂ} (h : ∀ i, HasSum (f i) (z i)) {φ : W → C}
    (eq : ∀ i l n, ideleDivisor₃ (princ l / a i) = n → j ^ Module.finrank ℤ (𝓞 K) * ι (f i l) =
      (if Ok (wild j K) S n then χ (ArtinAllFields.Cx.part Sᶜ (ofD n)) else 0) * gs j e φ (fun z => χ (atJ j z)) (D.pw (n ·)))
    (ne : (D.num φ fun z => χ (atJ j z)) ≠ 0) : ∃ (P : {v // v ∉ S} → ℂ) (l : ℂ), l ≠ 0 ∧ HasProd P l⁻¹ ∧ (∀ v, ι (P v) = 1 - χ (unif v.1)) ∧
      (D.den fun z => χ (atJ j z)) / (D.num φ fun z => χ (atJ j z)) * ∑ i, ι (z i) = ι l := by
  choose c hc using alg
  obtain ⟨ω, s, k⟩ := sum_classes reps h
  obtain ⟨N, hN, t⟩ := sum_euler (s.mul_left (j ^ Module.finrank ℤ (𝓞 K) : ℂ)) sj (ι := ι) (X := fun n => χ (ArtinAllFields.Cx.part Sᶜ (ofD n)))
    (g := fun n => gs j e φ (fun z => χ (atJ j z)) (D.pw n)) (lo := D.lo) (t := D.t) (c := fun v => c (unif v.1)) (d := fun v => c (atJ j (D.π v : K)))
    (by simp [ofDivisor_add]) (fun n z => unr _ (by rwa [isSUnit_iff_ideleDivisor, ideleDivisor_ofDivisor]))
    (fun v => by rw [hc, ofDivisor_single, zpow_one, unif, part_part, Set.inter_singleton_of_mem (s := Sᶜ) v.2])
    (fun n v l => by rw [hc]; exact D.gs_pw_add_single_eq_mul φ (χ := fun z => χ (atJ j z)) (fun _ a _ b => by rw [wildIdele_mul a b, map_mul]) l)
    (fun n z => D.perp_mul_uniformizerPow_iff.1 (ite_ne_right_iff.1 z).1) fun n => by
      obtain ⟨i, l, a, b⟩ := k n
      rw [map_mul, map_pow, map_natCast, b, eq i l n a, ite_mul, zero_mul]
  simp only [hc] at hN
  have hN : ι N = D.num φ fun z => χ (atJ j z) := hN
  rw [← hN, map_ne_zero] at ne
  generalize hZ : (∏ v, (1 - c (atJ j (D.π v : K)))) * _ = Z at t
  have z0 : Z ≠ 0 := by rintro rfl; simp [ne.symm] at t
  refine ⟨fun v => 1 - c (unif v.1), Z / N, div_ne_zero z0 ne, ?_, by simp [hc], ?_⟩
  · rw [inv_div]; exact (t.div_const Z).congr fun _ => mul_div_cancel_right₀ _ z0
  simp only [← hZ, map_div₀, hN, map_mul, map_prod, map_sub, map_one, hc, map_pow, map_natCast, map_sum, Dat.den]; ring

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
