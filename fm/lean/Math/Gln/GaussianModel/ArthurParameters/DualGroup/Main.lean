import Gln.GaussianModel.ArthurParameters.DualGroup.TraceGrowth
import Gln.GaussianModel.ArthurParameters.BaseChange.HasseNorm.FieldTower

set_option backward.isDefEq.respectTransparency false
namespace ArthurParameters.Chevalley
open NumberField IsDedekindDomain Matrix Filter _root_.ArthurParameters.DualLieAlgebra
variable {ι m n E : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n}
  [Field E] [NumberField E] {v : HeightOneSpectrum (𝓞 E)} {V : DualRep C m} {g : ι → ℂˣ} {r : ℕ}

theorem eventually_pow_inj (x y : ℂ) : ∀ᶠ d : ℕ in atTop, d.Prime → x ^ d = y ^ d → x = y := by
  filter_upwards [eventually_gt_atTop (orderOf (x / y))] with d lt hd e
  have := Fact.mk hd
  obtain rfl | y0 := eq_or_ne y 0
  · simpa [hd.ne_zero] using e
  by_contra ne
  exact lt.ne (orderOf_eq_prime (by simp [div_pow, e, y0]) (by simpa [div_eq_one_iff_eq y0]))

theorem InSpectrum.bounded (h : G.InSpectrum v g) (change : G.BaseChange) (bound : ∀ P, V.IsProjector P → G.TraceBound V P r) :
    Bounded V v.asIdeal.absNorm g r := by
  intro P k proj len
  set q := v.asIdeal.absNorm
  have big : 1 < q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨p, hp, mem⟩ : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 E) ∈ v.asIdeal :=
    ⟨ringChar (𝓞 E ⧸ v.asIdeal), CharP.prime_ringChar _, Ideal.Quotient.eq_zero_iff_mem.1 (by simp)⟩
  obtain ⟨c, q₀, bound⟩ := bound P proj p k hp
  obtain ⟨N, change⟩ := change
  let Q : GaloisExtensionPrimes.Property := fun F _ _ w => (p : 𝓞 F) ∈ w.asIdeal ∧ ∃ f : ℕ, w.asIdeal.absNorm = q ^ f ∧ G.InSpectrum w (g ^ f)
  have up : Change.Ascends N Q := fun E F _ _ _ _ _ v w c lt ⟨mem, f, e, h⟩ =>
    have := c.liesOver
    ⟨by simpa using (Ideal.mem_of_liesOver w.asIdeal _ _).1 mem, f * w.asIdeal.inertiaDeg (𝓞 E),
      by rw [pow_mul, ← e, Ideal.absNorm_pow_inertiaDeg], pow_mul g _ _ ▸ change E F v w c lt _ h⟩
  refine ⟨c, (Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).mp ?_⟩
  filter_upwards [eventually_gt_atTop N, eventually_gt_atTop q, eventually_ge_atTop q₀,
    eventually_all.2 fun a => eventually_all.2 fun b => eventually_pow_inj (value g (V.wt a)) (q * value g (V.wt b))] with d hN hq h₀ inj hd
  obtain ⟨r₀, bound⟩ := bound (q ^ d) (h₀.trans (Nat.lt_pow_self big).le) (g ^ d) fun X s => len X
    ⟨s.1, diagonal_conj.2 fun a b ne => inj a b hd (by simpa [value_pow, mul_pow] using diagonal_conj.1 s.2 a b ne)⟩
  obtain ⟨_, le, F, _, _, w, ⟨mem, f, e, h⟩, norm, rfl⟩ := up.reaches (v := v) ⟨mem, 1, by simp [q], by simpa⟩ hd hN hq r₀
  obtain rfl : f = d := Nat.pow_right_injective big (e.symm.trans norm)
  refine (bound F w mem e le h).trans_eq ?_
  rw [pow_right_comm, Nat.cast_pow, Real.sqrt_eq_iff_mul_self_eq (y := √q ^ f) (by positivity) (by positivity) |>.2 (by simp [← mul_pow])]

theorem arthur_of_traceBound (change : G.BaseChange) (faithful : ∀ i, V.e i ≠ 0) {σ : Equiv.Perm m} (dual : ∀ a, V.wt (σ a) = -V.wt a)
    (bound : ∀ N P, (V.pow (Fin N)).IsProjector P → G.TraceBound (V.pow (Fin N)) P r) : G.Arthur :=
  fun _ _ _ v _ h _ _ _ _ _ _ A =>
    hasArthurForm_of_bounded A (NumberField.HeightOneSpectrum.one_lt_absNorm v) faithful dual fun N => h.bounded change (bound N)

end ArthurParameters.Chevalley
