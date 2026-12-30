import Gln.GaussianModel.Arakelov.Digits.AdmissibleForms
import Gln.GaussianModel.Arakelov.MatrixModules.Realisation

namespace Arakelov
open GaussianVarieties
open RankTwoForms.Planes (Adm)
open NumberField IsDedekindDomain
variable {τ : Maass.Scale} {x : τ → Qbar}

theorem Admissible.adm : Admissible x → Adm x := by
  rintro ⟨y, h, eq⟩
  obtain ⟨S, n, fin, few, cost⟩ := h.cost
  obtain ⟨j, mem⟩ := ((fin.eventually_all (p := fun s j => s ∈ GaussianFoundations.Motives.Fields.layer j)).2 fun s _ => Filter.eventually_atTop.2 ((GaussianFoundations.Motives.Fields.exists_mem_layer s).imp fun _ m _ l => GaussianFoundations.Motives.Fields.layer_mono l m)).exists
  let K := GaussianFoundations.Motives.Fields.layer j
  choose z cost e using fun i => HasGeneratedWeightLeCost.lift (algebraMap K Qbar) (S := algebraMap K Qbar ⁻¹' S) ((cost i).mono fun s m => ⟨⟨s, mem s m⟩, m, rfl⟩)
  obtain ⟨M, ne, w, hw, p⟩ := (Digits.cost_digits_of_hasFewDigits (fin.preimage (algebraMap K Qbar).injective.injOn) few cost).clear (nonZeroDivisors (𝓞 K))
  let b := RingOfIntegers.basis K
  let φ := (algebraMap K Qbar).comp (algebraMap (𝓞 K) K)
  have : Adm (∑ j, fun i => b.repr (w i) j * φ (b j)) := Finset.sum_induction _ Adm (fun _ _ => .add) (.const 0) fun j _ => by
    obtain ⟨n, ⟨C, l⟩, le⟩ := ((hw.repr b j).map (Int.castRingHom ℂ)).norm_le
    refine (Adm.int (C := C * 2) (.of_forall fun i => ?_)).mul (.const _)
    calc _ ≤ (C : ℝ) ^ (τ.N i + 1) := le_trans (b := (n i : ℝ)) (by simpa using le i) (mod_cast l i)
      _ ≤ Real.exp C ^ (2 * τ.N i) := (pow_le_pow_left₀ (b := Real.exp C) (by simp) (by linarith [Real.add_one_le_exp C]) _).trans (pow_le_pow_right₀ (by simp) (by linarith [τ.N_pos i]))
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  refine ((Adm.pow (φ M)⁻¹ (n := (τ.N · + 1)) (.add ⟨1, by simp⟩ (.const 1))).mul this).congr (eq.mono fun i k => ?_)
  rw [Finset.sum_apply, show ∑ j, b.repr (w i) j * φ (b j) = φ (w i) by simpa only [map_sum, zsmul_eq_mul, map_mul, map_intCast] using congrArg φ (b.sum_repr (w i)),
    show φ (w i) = φ M ^ (τ.N i + 1) * x i by rw [← k, ← e, RingHom.comp_apply, p, map_mul, map_pow]; rfl, inv_pow, inv_mul_cancel_left₀]
  simpa [φ] using nonZeroDivisors.ne_zero ne

theorem admissible_iff_adm : Admissible x ↔ Adm x := by
  refine ⟨(·.adm), fun ⟨K, _, _, e, D, h⟩ => ?_⟩
  let v (p : HeightOneSpectrum (𝓞 K)) := HeightOneSpectrum.adicAbv K p
  have int (p) (a : 𝓞 K) : v p a ≤ 1 := p.adicAbv_coe_le_one _ a
  have this p : ∃ a : 𝓞 K, a ≠ 0 ∧ v p a ≤ Real.exp (-D (some p)) :=
    have ⟨a, m, ne⟩ := p.asIdeal.ne_bot_iff.1 p.ne_bot
    have ⟨n, l⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-D (some p))) (show v p a < 1 from (p.adicAbv_coe_lt_one_iff _ a).2 m)
    ⟨a ^ n, pow_ne_zero _ ne, by simpa using l.le⟩
  choose a ne small using this
  obtain ⟨M, ne, small⟩ : ∃ M : 𝓞 K, M ≠ 0 ∧ ∀ p, v p M ≤ Real.exp (-D (some p)) := ⟨∏ p ∈ D.some.support, a p, Finset.prod_ne_zero_iff.2 fun p _ => ne p, fun p => by
    by_cases m : p ∈ D.some.support
    · obtain ⟨b, e⟩ := Finset.dvd_prod_of_mem a m
      simpa [e] using mul_le_of_le_one_right (by simp) (int p b) |>.trans (small p)
    · exact (int ..).trans (by simp_all)⟩
  obtain ⟨C, lt⟩ := exists_nat_gt (house (M : K) * Real.exp |D none|)
  have (i : τ) : Nonempty {w : 𝓞 K // house (w : K) ≤ (C ^ τ.N i : ℕ)} := ⟨0, by simp [house]⟩
  obtain ⟨w, eq⟩ := (Filter.skolem (α := fun i => {w : 𝓞 K // house (w : K) ≤ (C ^ τ.N i : ℕ)}) (P := fun i w => e w.1 = e M ^ τ.N i * x i)).1 <| h.mono fun i ⟨y, eq, le⟩ => by
    obtain ⟨w, k : (w : K) = M ^ τ.N i * y⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (M ^ τ.N i * y) fun p =>
      (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal p)).1 <| show v p (M ^ τ.N i * y) ≤ 1 by
        grw [map_mul, map_pow, small p, show v p y ≤ _ from le (some p), ← Real.exp_nat_mul, ← Real.exp_add]; simp [mul_comm]
    have : house y ≤ Real.exp |D none| ^ τ.N i := (le_total (house y) 1).elim (·.trans (one_le_pow₀ (by simp))) fun l =>
      (le_self_pow₀ l Module.finrank_pos.ne').trans ((le none).trans (by rw [← Real.exp_nat_mul, mul_comm]; gcongr; exact le_abs_self _))
    have := house_nonneg y; have := house_nonneg (M : K)
    exact ⟨⟨w, by grw [k, house_mul_le, house_pow, ‹house y ≤ _›, ← mul_pow, lt, Nat.cast_pow]⟩, by simp [k, eq]⟩
  exact ⟨_, (Digits.power (e M)⁻¹ .refl).mul (((Digits.of_house (Short.refl.pow C) (w · |>.2)).map (algebraMap _ K)).map e), eq.mono fun i k => by
    rw [show e (algebraMap _ K (w i).1) = _ from k, inv_pow, inv_mul_cancel_left₀ (by simp [ne])]⟩

end Arakelov
