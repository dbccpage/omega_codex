import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Finiteness.Part02

namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
section
variable {D T : Type} [AddCommGroup D] [AddCommGroup T] {q N : ℕ}
theorem s5_fin (s : D →+ T) (fi : {x : D | q • x = 0}.Finite) (pr : ∀ x : D, ∃ k, q ^ k • x = 0) : {t ∈ s.range | q • t = 0}.Finite := by
  by_contra n
  obtain ⟨Z, z1, z2, z3⟩ := Set.Infinite.exists_subset_ncard_eq n (Nat.card (f2_t q D) + 1)
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finite (l := Filter.atTop) z2 (p := fun t k => ∃ x, s x = t ∧ q ^ k • x = 0)).2 fun t m => (z1 m).1.elim fun x hx =>
      (pr x).elim fun k h => Filter.eventually_atTop.2 ⟨k, fun b hb => ⟨x, hx, f2_mono hb h⟩⟩).exists
  let A := f2_t (q ^ k) D ⊓ s.ker.comap (nsmulAddMonoidHom q)
  have fA : (A : Set D).Finite := Set.Finite.subset (s := (f2_t (q ^ k) D : Set D)) (f2_fin fi k) fun x hx => hx.1
  have fK : Finite (A ⊓ s.ker : AddSubgroup D) := fA.subset fun x hx => hx.1
  have h1 := (f2_cnt s A).symm.trans (f2_cnt (nsmulAddMonoidHom q) A)
  have a1 : Nat.card (A.map (nsmulAddMonoidHom q)) ≤ Nat.card (A ⊓ s.ker : AddSubgroup D) := AddSubgroup.card_le_of_le (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨A.nsmul_mem hx q, hx.2⟩)
  have fq : Finite (f2_t q D) := fi
  have a2 : Nat.card (A ⊓ (nsmulAddMonoidHom q).ker : AddSubgroup D) ≤ Nat.card (f2_t q D) := AddSubgroup.card_le_of_le inf_le_right
  have fm : Finite (A.map s) := fA.image s
  have a4 : ∀ t ∈ Z, t ∈ A.map s := fun t m => (hk t m).elim fun x o => ⟨x, ⟨o.2, (map_nsmul s q x).trans ((congrArg (q • ·) o.1).trans (z1 m).2)⟩, o.1⟩
  have a3 : Nat.card Z ≤ Nat.card (A.map s) := Nat.card_le_card_of_injective (fun t => ⟨t.1, a4 _ t.2⟩) fun _ _ e => Subtype.ext (Subtype.mk.inj e)
  rw [Nat.card_coe_set_eq] at a3
  have key : ∀ a b c d e z : ℕ, a * b = c * d → d ≤ a → c ≤ e → z ≤ b → z = e + 1 → ¬ 0 < a := fun a b c d e z i j k l m n => by
    have := Nat.le_of_mul_le_mul_left (i.trans_le ((Nat.mul_le_mul k j).trans_eq (mul_comm e a))) n
    omega
  exact key _ _ _ _ _ _ h1 a1 a2 a3 z3 Nat.card_pos
theorem s5_div {R : ℕ} (q0 : 0 < q) (c : ∀ k, {x : D | q ^ k • x = 0}.ncard = q ^ (k * R)) (pr : ∀ x : D, ∃ k, q ^ k • x = 0) (x : D) : ∃ y, q • y = x := by
  obtain ⟨k, hk⟩ := pr x
  replace c : ∀ k, Nat.card (f2_t (q ^ k) D) = q ^ (k * R) := fun k => (Nat.card_coe_set_eq _).trans (c k)
  have h := f2_cnt (nsmulAddMonoidHom q) (f2_t (q ^ (k + 1)) D)
  rw [show f2_t (q ^ (k + 1)) D ⊓ (nsmulAddMonoidHom q).ker = f2_t (q ^ 1) D from le_antisymm (fun x hx => f2_m.2 (by rw [pow_one]; exact hx.2)) fun x hx =>
    ⟨f2_mono (by omega) (f2_m.1 hx), by simpa [f2_m] using hx⟩, c, c, add_mul k, pow_add, mul_comm (q ^ (k * R))] at h
  replace h : Nat.card (f2_t (q ^ k) D) ≤ Nat.card ((f2_t (q ^ (k + 1)) D).map (nsmulAddMonoidHom q)) := ((c k).trans (Nat.eq_of_mul_eq_mul_left (pow_pos q0 _) h)).le
  have : Finite (f2_t (q ^ k) D) := Nat.finite_of_card_ne_zero (c k ▸ (pow_pos q0 _).ne')
  obtain ⟨y, -, e⟩ := (AddSubgroup.eq_of_le_of_card_ge (H := (f2_t (q ^ (k + 1)) D).map (nsmulAddMonoidHom q)) (K := f2_t (q ^ k) D) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (mul_nsmul' x _ _).symm.trans (pow_succ q k ▸ hx)) h).ge hk
  exact ⟨y, e⟩
theorem s5_int {O : Module.End ℤ D} {σ : Module.End ℤ T} (s : D →+ T) (h : ∀ x, s (O x) = σ (s x)) (f : ℤ[X]) (x : D) : s (aeval O f x) = aeval σ f (s x) := by
  induction f using Polynomial.induction_on generalizing x with
  | C a => simp
  | add f g a b => simp [a, b]
  | monomial n a i => rw [pow_succ, ← mul_assoc, f3_mul, f3_mul σ _ X, i, aeval_X, aeval_X, h]
theorem s5_e (hq : q.Prime) (nd : ¬ q ∣ N) (k : ℕ) : ∃ e : ℤ[X], ∀ (M : Type) [AddCommGroup M] (o : Module.End ℤ M) (x : M), (o ^ N = 1 → aeval o (cyclotomic N ℤ) (aeval o e x) = 0) ∧
    (q ^ k • x = 0 → aeval o (cyclotomic N ℤ) x = 0 → aeval o e x = x) := by
  have := Fact.mk hq
  obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one N ℤ
  have s := f3_sep nd
  rw [hg, map_mul] at s
  obtain ⟨u, v, w, e⟩ := f3_co s.isCoprime
  obtain ⟨z, hz⟩ := one_sub_dvd_one_sub_pow (w * q) k
  refine ⟨z * v * g, fun M _ o x => ⟨fun on => ?_, fun hx h => ?_⟩⟩
  · rw [← f3_mul, mul_left_comm, ← hg, f3_mul]; simp [on]
  · have : z * v * g = 1 - w ^ k * (q ^ k : ℕ) - z * u * cyclotomic N ℤ := by rw [Nat.cast_pow, ← mul_pow, hz, ← e]; ring
    rw [this, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, f3_q o _ _ hx, f3_mul, h]; simp
omit [AddCommGroup T] in
theorem s5_per {n : ℕ} (n0 : n ≠ 0) {u : T → T} (i : Function.Injective u) {f g : ℤ → T} (a : ∀ x, f (x + n) = u (f x)) (b : ∀ x, g (x + n) = u (g x)) (h : ∀ x : Fin n, f x.1 = g x.1) : f = g := by
  have k : ∀ (x : Fin n) (c : ℤ), f (x.1 + n * c) = g (x.1 + n * c) := fun x c => by
    induction c using Int.induction_on with
    | zero => simpa using h x
    | succ c o => rw [mul_add_one, ← add_assoc, a, b, o]
    | pred c o => exact i (by rw [← a, ← b, mul_sub_one, add_assoc, sub_add_cancel, o])
  funext x
  have n1 : (0 : ℤ) < n := by omega
  have := k ⟨(x % n).toNat, by have := Int.emod_lt_of_pos x n1; have := Int.emod_nonneg x n1.ne'; omega⟩ (x / n)
  rwa [Int.toNat_of_nonneg (Int.emod_nonneg x n1.ne'), Int.emod_add_mul_ediv] at this
variable {O : Module.End ℤ D} (hq : q.Prime) (nd : ¬ q ∣ N) (on : O ^ N = 1) (pr : ∀ x : D, ∃ k, q ^ k • x = 0) (dv : ∀ x : D, ∃ y, q • y = x)
include hq nd on pr dv
theorem exists_nsmul_eq_of_aeval_cyclotomic_eq_zero (x : D) (hx : aeval O (cyclotomic N ℤ) x = 0) : ∃ y, aeval O (cyclotomic N ℤ) y = 0 ∧ q • y = x := by
  obtain ⟨k, hk⟩ := pr x
  obtain ⟨y, rfl⟩ := dv x
  obtain ⟨e, he⟩ := s5_e hq nd k
  exact ⟨_, (he D O y).1 on, (map_nsmul _ _ _).symm.trans ((he D O _).2 hk hx)⟩
theorem s5_ker (f2 : F2) {σ : Module.End ℤ T} {k : ℕ} (s : D →+ Fin k → T) (si : ∀ i x, s (O x) i = σ (s x i)) (h : Fin k → T) (an : ∀ i, HasCyclotomicAnnihilator q N σ (h i))
    (su : ∀ t : Fin k → T, q • t = 0 → (∀ i, ∃ f : ℤ[X], t i = aeval σ f (h i)) → ∃ y, s y = t) (c : {x : D | q • x = 0 ∧ aeval O (cyclotomic N ℤ) x = 0}.ncard = q ^ (k * N.totient)) :
    {x : D | aeval O (cyclotomic N ℤ) x = 0 ∧ s x = 0}.Finite := by
  have := Fact.mk hq
  let F := (aeval O (cyclotomic N ℤ)).toAddMonoidHom.ker
  have c' : {x : F | q • x = 0}.ncard = q ^ (k * N.totient) := by
    rw [← c, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact congrArg _ (Set.ext fun x => ⟨fun ⟨y, a, b⟩ => b ▸ ⟨congrArg Subtype.val a, y.2⟩, fun o => ⟨⟨x, o.2⟩, Subtype.ext o.1, rfl⟩⟩)
  have fi := Set.finite_of_ncard_ne_zero (c' ▸ (pow_pos hq.pos _).ne')
  have pr' : ∀ x : F, ∃ k, q ^ k • x = 0 := fun x => (pr x.1).imp fun _ => Subtype.ext
  have fr : Finite {t ∈ (s.comp F.subtype).range | q • t = 0} := s5_fin _ fi pr'
  have : Set.Finite ((s.comp F.subtype).ker : Set F) := f2 q F _ (s.comp F.subtype) hq ⟨fun x => let ⟨y, a, b⟩ := exists_nsmul_eq_of_aeval_cyclotomic_eq_zero hq nd on pr dv x.1 x.2; ⟨⟨y, a⟩, Subtype.ext b⟩, fi⟩ pr' (by
    choose L hL using polynomial_reduction_mod_surjective (q := q)
    let t : (Fin k → degreeLT (ZMod q) N.totient) → Fin k → T := fun c i => aeval σ (L (c i)) (h i)
    have t1 : ∀ c, q • t c = 0 := fun c => funext fun i => by
      have : q • h i = 0 := by simpa using (an i q).2 (by simp)
      exact (map_nsmul _ _ _).symm.trans (by rw [this, map_zero]; rfl)
    have t2 : ∀ c, t c ∈ (s.comp F.subtype).range := fun c => by
      obtain ⟨y, e⟩ := su _ (t1 c) fun i => ⟨_, rfl⟩
      obtain ⟨e', he⟩ := s5_e hq nd 1
      refine ⟨⟨_, (he D O y).1 on⟩, funext fun i => (s5_int ((Pi.evalAddMonoidHom _ i).comp s) (si i) e' y).trans ?_⟩
      show aeval σ e' (s y i) = _
      rw [e]
      refine (he T σ _).2 (by rw [pow_one]; exact congrFun (t1 c) i) ?_
      rw [← f3_mul, mul_comm, f3_mul, (an i _).2 (by rw [map_cyclotomic]), map_zero]
    refine c'.trans_le (le_trans (le_of_eq ?_) (Nat.card_le_card_of_injective (β := {t ∈ (s.comp F.subtype).range | q • t = 0}) (fun c => ⟨t c, t2 c, t1 c⟩) fun a b e => funext fun i => ?_))
    · rw [Nat.card_fun, Nat.card_congr (degreeLTEquiv (ZMod q) _).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]
    · have d := (an i (L (a i) - L (b i))).1 (by rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; exact congrFun (congrArg Subtype.val e) i)
      rw [show (L (a i) - L (b i)).map (Int.castRingHom (ZMod q)) = (a i - b i).1 from (map_sub (f3_r q) _ _).trans (by rw [hL, hL]; rfl)] at d
      exact sub_eq_zero.1 (Subtype.ext (eq_zero_of_dvd_of_degree_lt d (by rw [degree_cyclotomic]; exact mem_degreeLT.1 (a i - b i).2))))
  exact (this.image Subtype.val).subset fun x o => ⟨⟨x, o.1⟩, o.2, rfl⟩
end
theorem s5_ext {G M : Type} [Group G] [AddCommGroup M] (U H : Subgroup G) (x : G → M) (ad : ∀ s ∈ U, ∀ s' ∈ U, x (s * s') = x s + x s') (w : G) (q : ℕ) (qx : q • x = 0)
    (nm : ∀ a : ℤ, ∀ s ∈ U, (w ^ a)⁻¹ * s * w ^ a ∈ U ∧ x ((w ^ a)⁻¹ * s * w ^ a) = x s) (rt : ∀ a : ℤ, w ^ (a * q) ∈ U → w ^ a ∈ U) (ge : ∀ s ∈ H, ∃ a : ℤ, (w ^ (a * q))⁻¹ * s ∈ U) :
    ∃ l : G → M, (∀ s ∈ H, ∀ s' ∈ H, l (s * s') = l s + l s') ∧ (∀ s ∉ H, l s = 0) ∧ (∀ s ∈ H, s ∈ U → l s = x s) ∧ q • l = 0 := by
  classical
  have pw : ∀ s ∈ U, ∀ n : ℕ, x (s ^ n) = n • x s := fun s m n => by
    induction n with
    | zero => simpa using ad 1 U.one_mem 1 U.one_mem
    | succ n i => rw [pow_succ, ad _ (pow_mem m n) _ m, i, succ_nsmul]
  have wd : ∀ (a b : ℤ) s, (w ^ (a * q))⁻¹ * s ∈ U → (w ^ (b * q))⁻¹ * s ∈ U → x ((w ^ (a * q))⁻¹ * s) = x ((w ^ (b * q))⁻¹ * s) := fun a b s i j => by
    have e : (w ^ (a * q))⁻¹ * s = w ^ ((b - a) * q) * ((w ^ (b * q))⁻¹ * s) := by group
    have m : w ^ ((b - a) * q) ∈ U := (U.mul_mem_cancel_right j).1 (e ▸ i)
    rw [e, ad _ m _ j, zpow_mul w (b - a), zpow_natCast, pw _ (rt _ m), show q • x _ = 0 from congrFun qx _, zero_add]
  choose! a ha using ge
  refine ⟨H.carrier.indicator fun s => x ((w ^ (a s * q))⁻¹ * s), fun s m s' m' => ?_, fun s m => Set.indicator_of_notMem m _, fun s m o => ?_, funext fun s => ?_⟩
  · rw [Set.indicator_of_mem (show s * s' ∈ H.carrier from mul_mem m m'), Set.indicator_of_mem (show s ∈ H.carrier from m), Set.indicator_of_mem (show s' ∈ H.carrier from m')]
    have e : (w ^ ((a s + a s') * q))⁻¹ * (s * s') = (w ^ (a s' * q))⁻¹ * ((w ^ (a s * q))⁻¹ * s) * w ^ (a s' * q) * ((w ^ (a s' * q))⁻¹ * s') := by group
    have n := nm (a s' * q) _ (ha s m)
    rw [wd _ (a s + a s') _ (ha _ (mul_mem m m')) (e ▸ mul_mem n.1 (ha s' m')), e, ad _ n.1 _ (ha s' m'), n.2]
  · rw [Set.indicator_of_mem (show s ∈ H.carrier from m), wd _ 0 _ (ha s m) (by simpa using o)]; simp
  · rw [Pi.smul_apply, Set.indicator_apply]
    split_ifs
    · exact congrFun qx _
    · simp
theorem exists_injective_zmod_addCircle_onto_torsion {m : ℕ} (m0 : 0 < m) : ∃ ι : ZMod m →+ AddCircle (1 : ℚ), Function.Injective ι ∧ ∀ u, m • u = 0 → ∃ a, ι a = u := by
  have o := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) m0
  refine ⟨ZMod.lift m ⟨zmultiplesHom _ ((1 / m : ℚ) : AddCircle (1 : ℚ)), by rw [zmultiplesHom_apply, natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, o]⟩, (ZMod.lift_injective m).2 fun a e => ?_, fun u e => ?_⟩
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (congrArg (fun n : ℕ => (n : ℤ) ∣ a) o).mp (addOrderOf_dvd_iff_zsmul_eq_zero.2 e)
  · obtain ⟨a, -, rfl⟩ := (AddCircle.nsmul_eq_zero_iff m0).1 e
    refine ⟨(a : ℤ), (ZMod.lift_coe _ _ _).trans ?_⟩
    rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul]
    congr 1
    simp [div_eq_mul_inv]
end ProPGrothendieck.CurvesOverTowers
