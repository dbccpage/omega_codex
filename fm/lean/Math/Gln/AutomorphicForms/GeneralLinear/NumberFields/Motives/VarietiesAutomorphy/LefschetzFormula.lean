import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.GradedOperators

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open GaussianVarieties GaussianVarieties.Weil Filter Finset Super Module Setting Ground CategoryTheory GaussianFoundations.Integers Young

variable {P : Factor}

theorem stable_one {A : Type} [CommRing A] : Stable P (1 : Matrix P.Var P.Var A) := ⟨mul_one _, fun f m => by
  have : Count.subst (1 : Matrix P.Var P.Var A) = .id _ _ := MvPolynomial.algHom_ext fun i => by simp [Count.subst, Matrix.one_apply]
  rw [this]; exact Ideal.subset_span ⟨f, m, rfl⟩⟩

theorem Stable.map {A A' : Type} [CommRing A] [CommRing A'] {M : Matrix P.Var P.Var A} (h : Stable P M) (σ : A →+* A') : Stable P (M.map σ) := by
  have e (f : MvPolynomial P.Var ℤ) : MvPolynomial.map σ (.map (Int.castRingHom A) f) = .map (Int.castRingHom A') f := by
    rw [MvPolynomial.map_map]; exact congr(MvPolynomial.map $(RingHom.ext_int ..) f)
  refine ⟨by rw [← Matrix.map_mul, h.sq, Matrix.map_one _ (map_zero _) (map_one _)], fun f m => ?_⟩
  have k (g : MvPolynomial P.Var A) : Count.subst (M.map σ) (.map σ g) = .map σ (Count.subst M g) := by
    induction g using MvPolynomial.induction_on <;> simp_all [Count.subst, Algebra.smul_def]
  have := Ideal.mem_map_of_mem (MvPolynomial.map σ) (h.mem f m)
  rw [Ideal.map_span, Set.image_image] at this
  simpa only [← k, e] using this

theorem cardFixedPointsTwistedFrobenius_congr {p : Nat.Primes} {B B' : Matrix P.Var P.Var ℤ} (h : B.map (Int.cast : ℤ → ZMod p.1) = B'.map Int.cast) (j) : cardFixedPointsTwistedFrobenius P p B j = cardFixedPointsTwistedFrobenius P p B' j := by
  have this (a b) : (B a b : ZModAlgebraicClosure p) = B' a b := by simpa using congr(algebraMap (ZMod p.1) (ZModAlgebraicClosure p) ($h a b))
  simp only [cardFixedPointsTwistedFrobenius, this]

variable [Ground]

theorem eventually_modulus (n : ℕ) : ∀ᶠ x in Ground.frobenius, modulus x.2 = x.1.1.1 ∧ n ≤ x.1.1.1 :=
  .and (mem_inf_of_right fun _ h => h.1) <| (tendsto_fst_likely.comp (tendsto_inf_left tendsto_comap)).eventually
    (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop n))

theorem exists_list {A : End ℂ (Coh P)} (h : ∀ j, ∀ y ∈ dg P j, A y ∈ dg P j) : ∃ x : (Σ j, Fin (finrank ℂ (acts.theorem1.deg P j))) → ℂ,
    (∀ a, x a ∈ (A.restrict (h a.1)).charpoly.roots) ∧ ∀ n, power Sigma.fst x n = H.str (A ^ n) := by
  have this (j) : ∃ x : Fin (finrank ℂ (dg P j)) → ℂ, univ.val.map x = (A.restrict (h j)).charpoly.roots := by
    rw [← (A.restrict (h j)).charpoly_natDegree, ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.length_toList]
    exact ⟨List.get _, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  choose x e using this
  exact ⟨fun a => x a.1 a.2, fun a => e a.1 ▸ Multiset.mem_map_of_mem _ (mem_univ_val _), fun n => .trans
    ((sum_sigma ..).trans (sum_congr rfl fun j _ => by rw [← e, GaussianCohomology.Weil.powerSum, Multiset.map_map, sum_map_val, mul_sum]; rfl)) (str_pow h n).symm⟩

theorem eventually_fix (ap : St_approx) {M} {f : obj P ⟶ obj P} (s : Stable P M) (l : IsLin (obj P).e M f.map) (one : IsLin (obj P).e 1 (𝟙 (obj P) :).map)
    (sq : pl f * pl f = 1) (dgr : ∀ j, ∀ y ∈ dg P j, pl f y ∈ dg P j) (cm : ∀ z, M.map (gal z) = M → Commute (pl f) (ac P z)) :
    ∀ᶠ x in Ground.frobenius, M.map (gal x.2) = M → ∀ B, Meets x.1 M B → ∀ j > 0, (cardFixedPointsTwistedFrobenius P x.1.1 B j : ℂ) = H.str (pl f * ac P (x.2 ^ j)) := by
  let J := {y : (PrimePlace L × Z) × Matrix P.Var P.Var ℤ × ℕ // 9 ≤ modulus y.1.2 ∧ M.map (gal y.1.2) = M ∧ Meets y.1.1 M y.2.1 ∧ 0 < y.2.2}
  let z (y : J) := y.1.1.2 ^ y.1.2.2
  have h (y : J) (j) : ∀ v ∈ dg P j, (pl f * ac P (z y)) v ∈ dg P j := fun v m => dgr j _ (ac_mem _ j v m)
  choose x root pow using fun y => exists_list (h y)
  have big (y : J) : 9 ≤ modulus (z y) := by
    rw [map_pow]; exact y.2.1.trans (le_self_pow₀ (by linarith [y.2.1]) y.2.2.2.2.ne')
  have pos (y) : 0 ≤ modulus (z y) := by linarith [big y]
  have sqrt (j) (n : ℕ) : √(modulus (z j) ^ n) = √(modulus (z j)) ^ n := by rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg (pos j) n) (by positivity), pow_right_comm, Real.sq_sqrt (pos j)]
  have A (y : J) (n : ℕ) : (pl f * ac P (z y)) ^ n = pl f ^ n * ac P (y.1.1.2 ^ (y.1.2.2 * n)) := by
    rw [pow_mul, ac_pow _ n, Commute.mul_pow]
    rw [ac_pow]; exact (cm _ y.2.2.1).pow_right _
  have := Young.eventually_eq (w := Sigma.fst) (x := x) (l := .comap (fun y : J => y.1.1) Ground.frobenius) (ρ := fun y => √(modulus (z y)))
    (N := fun y n => cardFixedPointsTwistedFrobenius P y.1.1.1.1 (y.1.2.1 ^ n) (y.1.2.2 * n)) (fun y => Real.le_sqrt_of_sq_le (by linarith [big y])) (fun y a => ?_) fun e e0 m m0 c W k => .of_bound fun ε ε0 => ?_
  · filter_upwards [eventually_comap.1 this, eventually_modulus 9] with v h ⟨a, b⟩ c B d j j0
    simpa [pow, z] using h ⟨(v, B, j), by rw [a]; exact_mod_cast b, c, d, j0⟩ rfl 1 one_pos
  · obtain ⟨v, m, n, e⟩ := exists_eigen _ (root y a)
    have : ac P (z y ^ 2) v = x y a ^ 2 • v := by
      have := LinearMap.congr_fun (A y 2) v
      rw [pow_two (pl f), sq, one_mul, pow_mul, pow_two, End.mul_apply, e, map_smul, e, smul_smul, ← pow_two] at this
      exact this.symm
    have := norm_eigen m n this
    rw [norm_pow, map_pow, pow_right_comm (modulus _), sq_eq_sq₀ (by positivity) (pow_nonneg (pos y) _)] at this
    rw [← sqrt, ← this, Real.sqrt_sq (norm_nonneg _)]
  have t : Tendsto (fun y : J => (y.1.1, y.1.2.2 * e y)) (.comap (fun y : J => y.1.1) Ground.frobenius) (Ground.frobenius ×ˢ 𝓟 (.Ioi 0)) :=
    tendsto_comap.prodMk (tendsto_principal.2 (.of_forall fun y => mul_pos y.2.2.2.2 (e0 y)))
  filter_upwards [t.eventually (ap P M f s l m m0 c W k ε ε0), t.eventually (ap P 1 (𝟙 _) stable_one one m m0 c W k ε ε0)] with y odd even
  have p : power Sigma.fst (fun i => x y i ^ e y) = fun n => H.str ((pl f ^ e y * ac P (y.1.1.2 ^ (y.1.2.2 * e y))) ^ n) := funext fun n => by
    rw [← A, ← pow_mul, ← pow]; simp only [Young.power, pow_mul]
  have b := y.2.2.2.1.1.sq
  have cast (B : Matrix P.Var P.Var ℤ) (n : ℕ) : (B ^ n).map (Int.cast : ℤ → ZMod y.1.1.1.1.1) = B.map Int.cast ^ n := map_pow (Int.castRingHom _).mapMatrix B n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) ε0.le)
  simp only [p, ← sqrt, ← map_pow, z, ← pow_mul, ← mul_assoc]
  obtain ⟨r, hr | hr⟩ := (e y).even_or_odd'
  · obtain ⟨O, a, -⟩ := y.2.2.2.1.2
    have := even 1 ⟨by rw [Matrix.map_one _ Int.cast_zero Int.cast_one]; exact stable_one, O, a, fun a b => ⟨0, zero_mem _, by simp [Matrix.one_apply]⟩⟩
    have u : pl f ^ e y = pl (𝟙 (obj P)) := by rw [hr, pow_mul, pow_two, sq, one_pow]; exact LinearMap.ext fun _ => (H.pull_id _).symm
    have v (n j : ℕ) : cardFixedPointsTwistedFrobenius P y.1.1.1.1 (y.1.2.1 ^ (e y * n)) j = cardFixedPointsTwistedFrobenius P y.1.1.1.1 (1 ^ n) j := cardFixedPointsTwistedFrobenius_congr (by
      rw [cast, cast, hr, pow_mul, pow_mul, pow_two, b, Matrix.map_one _ Int.cast_zero Int.cast_one, one_pow r]) _
    simpa only [u, v] using this
  · have u : pl f ^ e y = pl f := by rw [hr, pow_succ, pow_mul, pow_two, sq, one_pow, one_mul]
    have v (n j : ℕ) : cardFixedPointsTwistedFrobenius P y.1.1.1.1 (y.1.2.1 ^ (e y * n)) j = cardFixedPointsTwistedFrobenius P y.1.1.1.1 (y.1.2.1 ^ n) j := cardFixedPointsTwistedFrobenius_congr (by
      rw [cast, cast, hr, pow_mul, pow_succ, pow_mul, pow_two, b, one_pow, one_mul]) _
    simpa only [u, v] using odd _ y.2.2.2.1

theorem lefschetzOfLinearApprox_holds : LefschetzFormulaFromSteps := fun lin ap mv P => by
  classical
  obtain ⟨ex, uniq, one, mul⟩ := lin Qbar Unit (obj P).var P (obj P).e
  have this (M) : ∃ f : obj P ⟶ obj P, Stable P M → IsLin (obj P).e M f.map := by
    by_cases s : Stable P M
    · obtain ⟨β, h⟩ := ex M s
      exact ⟨{ map := β, linear := h.linear, moderate := RamanujanBound.Variety.Map.moderate_of_moving _ fun _ => rfl }, fun _ => h⟩
    · exact ⟨𝟙 _, (absurd · s)⟩
  choose f hf using this
  have f1 : pl (f 1) = 1 := by
    rw [show f 1 = 𝟙 _ from Hom.ext (uniq _ _ _ (hf 1 stable_one) one)]; exact LinearMap.ext fun _ => H.pull_id _
  have fm (M M') (s : Stable P M) (s' : Stable P M') (t : Stable P (M * M')) : pl (f (M * M')) = pl (f M') * pl (f M) := by
    rw [show f (M * M') = f M' ≫ f M from Hom.ext (uniq _ _ _ (hf _ t) (mul _ _ _ _ (hf M s) (hf M' s')))]; exact LinearMap.ext fun _ => (H.pull_pull ..).symm
  refine ⟨fun M => pl (f M), f1, fun M s => ?_⟩
  obtain ⟨a, b⟩ := mv P M (f M) (hf M s)
  have c (z) := b z _ (hf _ (s.map (gal z : Qbar →+* Qbar)))
  exact ⟨fun M' => fm M M' s, a, c, eventually_fix ap s (hf M s) one (by rw [← fm M M s s (s.sq ▸ stable_one), s.sq, f1]) a
    fun z e => (b z _ (by rw [e]; exact hf M s)).symm⟩

end GeneralLinearForms.Link.VarietiesAutomorphy
