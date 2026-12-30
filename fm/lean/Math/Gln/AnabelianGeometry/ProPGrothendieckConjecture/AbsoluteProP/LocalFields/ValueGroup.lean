import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.InertiaFixedRoots

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
variable {p : ℕ} [hp : Fact p.Prime]
theorem l1_iso (g : G0 p) (z : Qb p) : ‖g z‖ = ‖z‖ := (spectralNorm_eq_of_equiv g z).symm
theorem l1_n1 {z : Qb p} {n : ℕ} (h : n ≠ 0) (e : ‖z‖ ^ n = 1) : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) h).1 e
omit hp in
theorem l1_ne {n : ℕ} (h : ¬ p ∣ n) : n ≠ 0 := fun e => h (e ▸ dvd_zero p)
theorem l1_eq {x y : Qb p} {n : ℕ} (h : ¬ p ∣ n) (e : x ^ n = y ^ n) (o : ‖x - y‖ < ‖y‖) : x = y := by
  have c : 0 < ‖y‖ := (norm_nonneg _).trans_lt o
  have y0 := norm_pos_iff.1 c
  have a : (x / y) ^ n = 1 := by rw [div_pow, e, div_self (pow_ne_zero _ y0)]
  refine (div_eq_one_iff_eq y0).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt_one h a (l1_n1 (l1_ne h) (by rw [← norm_pow, a, norm_one])) ?_)
  rwa [div_sub_one y0, norm_div, div_lt_one c]
theorem l1_lift (z : Qb p) (h : ‖z‖ = 1) : ∃ ζ, (∃ n, ¬ p ∣ n ∧ ζ ^ n = 1) ∧ ‖z - ζ‖ < 1 :=
  let ⟨a, ⟨m, _, u⟩, v⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.exists_primeToPRootOfUnity_norm_sub_lt_one p z h
  ⟨a, ⟨m, u⟩, v⟩
theorem l1_sub {x y : Qb p} (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]; exact norm_add_lt_one_padicClosure a (by rwa [norm_neg])
theorem l1_in (g : G0 p) : g ∈ PadicInertiaSubgroup₂ p ↔ ∀ z, ‖z‖ ≤ 1 → ‖g z - z‖ < 1 := by
  rw [PadicInertiaSubgroup₂, mem_fixingSubgroup_iff]
  refine ⟨fun h z o => ?_, fun h z ⟨n, a, b⟩ => ?_⟩
  · have s : ∀ y : Qb p, ‖y‖ < 1 → ‖g y - y‖ < 1 := fun y u => l1_sub (by rwa [l1_iso]) u
    obtain o | o := o.lt_or_eq
    · exact s z o
    obtain ⟨a, u, v⟩ := l1_lift z o
    have e : g a = a := h a u
    simpa [e] using s _ v
  · have c : ‖z‖ = 1 := l1_n1 (l1_ne a) (by rw [← norm_pow, b, norm_one])
    exact l1_eq (x := g z) a (by rw [← map_pow, b, map_one]) (c ▸ h z c.le)
theorem existsUnique_teichmuller_representative (z : Qb p) (h : ‖z‖ = 1) : ∃! ζ, (∃ n, ¬ p ∣ n ∧ ζ ^ n = 1) ∧ ‖z - ζ‖ < 1 := by
  refine existsUnique_of_exists_of_unique (l1_lift z h) fun x y ⟨⟨n, a, b⟩, c⟩ ⟨⟨m, d, e⟩, f⟩ => ?_
  refine l1_eq (n := n * m) (fun u => (hp.out.dvd_mul.1 u).elim a d) (by rw [pow_mul, pow_mul', b, e, one_pow, one_pow]) ?_
  rw [l1_n1 (z := y) (l1_ne d) (by rw [← norm_pow, e, norm_one])]
  simpa using l1_sub f c
theorem l1_p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
theorem wildInertia_le_inertia : WildInertia₂ p ≤ PadicInertiaSubgroup₂ p := by
  intro g h
  rw [WildInertia₂, mem_fixingSubgroup_iff] at h
  refine (mem_fixingSubgroup_iff _).2 fun z ⟨n, a, b⟩ => ?_
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (Nat.pos_of_ne_zero (l1_ne a))
  have u : g w = w := h w ⟨n, a, e⟩
  have v : g (z * w) = z * w := h (z * w) ⟨n, a, by rw [mul_pow, b, e, one_mul]⟩
  rw [map_mul, u] at v
  exact mul_right_cancel₀ (ne_zero_pow (l1_ne a) (e ▸ l1_p0)) v
theorem l1_val {z : Qb p} (h : z ≠ 0) : ∃ d ≠ 0, ∃ k : ℤ, ‖z‖ ^ d = ‖(p : Qb p)‖ ^ k := by
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z
  have d := (minpoly.natDegree_pos i).ne'
  refine ⟨_, d, ((minpoly ℚ_[p] z).coeff 0).valuation, ?_⟩
  rw [← PadicAlgCl.spectralNorm_eq p z, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) d,
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero i h), ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, inv_zpow']
theorem l1_fr (a : ℕ) : ∀ {x : Qb p}, ‖x‖ = 1 → ‖x ^ p ^ a - 1‖ < 1 → ‖x - 1‖ < 1 := by
  induction a with
  | zero => intro x _ h; simpa using h
  | succ a i =>
    intro x o h
    exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.frobenius_norm_sub_one_lt_one_of_pow_prime hp.out norm_natCast_p_lt_one o.le (i (by rw [norm_pow, o, one_pow]) (by rwa [← pow_mul, ← pow_succ']))
theorem l1_w (g : G0 p) : g ∈ WildInertia₂ p ↔ ∀ z ≠ 0, ‖g z - z‖ < ‖z‖ := by
  refine ⟨fun h z z0 => ?_, fun h => (mem_fixingSubgroup_iff _).2 fun z ⟨n, a, b⟩ => ?_⟩
  · obtain ⟨d, d0, k, e⟩ := l1_val z0
    obtain ⟨a, m, b, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p hp.out.ne_one
    obtain ⟨w, c⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (Nat.pos_of_ne_zero (l1_ne b))
    have w0 : w ≠ 0 := ne_zero_pow (l1_ne b) (c ▸ l1_p0)
    have u : g w = w := (mem_fixingSubgroup_iff _).1 h w ⟨m, b, c⟩
    have v : ‖z ^ p ^ a / w ^ k‖ = 1 := by
      refine l1_n1 (l1_ne b) ?_
      rw [norm_div, div_pow, norm_pow, ← pow_mul, e, ← c, norm_zpow, norm_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      exact div_self (zpow_ne_zero _ (norm_ne_zero_iff.2 w0))
    have r := (l1_in g).1 (wildInertia_le_inertia h) _ v.le
    have n0 := norm_pos_iff.2 z0
    rw [map_div₀, map_pow, map_zpow₀, u, show g z ^ p ^ a / w ^ k - z ^ p ^ a / w ^ k = z ^ p ^ a / w ^ k * ((g z / z) ^ p ^ a - 1) by
      rw [div_pow]; field_simp, norm_mul, v, one_mul] at r
    have s := l1_fr a (by rw [norm_div, l1_iso, div_self n0.ne']) r
    rwa [div_sub_one z0, norm_div, div_lt_one n0] at s
  · exact l1_eq (x := g z) a (by rw [← map_pow, b, map_natCast]) (h z (ne_zero_pow (l1_ne a) (b ▸ l1_p0)))
theorem l1_mu : WildInertia₂ p ≤ RootsOfUnityFixer p p := by
  intro g h
  refine (mem_fixingSubgroup_iff _).2 fun z (b : z ^ p = 1) => ?_
  obtain rfl | z1 := eq_or_ne z 1
  · exact map_one g
  have c : ‖z‖ = 1 := l1_n1 hp.out.ne_zero (by rw [← norm_pow, b, norm_one])
  have z0 : z ≠ 0 := norm_ne_zero_iff.1 (c ▸ one_ne_zero)
  by_contra n
  have a : (g z / z) ^ p = 1 := by rw [div_pow, ← map_pow, b, map_one, div_one]
  have q : IsPrimitiveRoot (g z / z) p := by
    have := IsPrimitiveRoot.orderOf (g z / z)
    rwa [orderOf_eq_prime a fun e => n ((div_eq_one_iff_eq z0).1 e)] at this
  obtain ⟨j, -, e⟩ := q.eq_pow_of_pow_eq_one b
  have t : ‖g z / z - 1‖ < 1 := l1_fr 1 (by rw [norm_div, l1_iso, c, div_one]) (by rw [pow_one, a, sub_self, norm_zero]; exact one_pos)
  have r := (norm_pow_sub_one_and_geom_sum_le t.le j).1
  rw [e, div_sub_one z0, norm_div, c, div_one] at r
  have s := (l1_w g).1 h _ (sub_ne_zero.2 z1)
  rw [map_sub, map_one, sub_sub_sub_cancel_right] at s
  exact s.not_ge r
theorem fixingSubgroup_normal_and_isClosed {S : Set (Qb p)} (h : ∀ g : G0 p, ∀ z ∈ S, g z ∈ S) : (fixingSubgroup (G0 p) S).Normal ∧ IsClosed (fixingSubgroup (G0 p) S : Set (G0 p)) := by
  refine ⟨⟨fun x u g => (mem_fixingSubgroup_iff _).2 fun z o => ?_⟩, ?_⟩
  · rw [mul_smul, mul_smul, (mem_fixingSubgroup_iff _).1 u (g⁻¹ • z) (h _ z o), smul_inv_smul]
  · have : (fixingSubgroup (G0 p) S : Set (G0 p)) = ⋂ z ∈ S, (MulAction.stabilizer (G0 p) z : Set (G0 p)) := by
      ext g; simp [mem_fixingSubgroup_iff]
    exact this ▸ isClosed_biInter fun z _ => isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral z)
theorem rootsOfUnityFixer_normal_and_isClosed (n : ℕ) : (RootsOfUnityFixer p n).Normal ∧ IsClosed (RootsOfUnityFixer p n : Set (G0 p)) := fixingSubgroup_normal_and_isClosed fun g z (o : z ^ n = 1) => show _ ^ n = 1 by rw [← map_pow, o, map_one]
theorem l1_holds : L1 := by
  refine fun p _ => ⟨l1_in, existsUnique_teichmuller_representative, l1_w, le_inf wildInertia_le_inertia l1_mu, ?_⟩
  rintro H ((rfl | rfl | rfl) | ⟨n, rfl⟩)
  · exact fixingSubgroup_normal_and_isClosed fun g z ⟨n, a, b⟩ => ⟨n, a, by rw [← map_pow, b, map_one]⟩
  · exact fixingSubgroup_normal_and_isClosed fun g z ⟨n, a, b⟩ => ⟨n, a, by rw [← map_pow, b, map_natCast]⟩
  · exact ⟨normal_iInf_normal fun n => (rootsOfUnityFixer_normal_and_isClosed _).1, by rw [CyclotomicCharacterKernel, coe_iInf]; exact isClosed_iInter fun n => (rootsOfUnityFixer_normal_and_isClosed _).2⟩
  · exact rootsOfUnityFixer_normal_and_isClosed n
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
