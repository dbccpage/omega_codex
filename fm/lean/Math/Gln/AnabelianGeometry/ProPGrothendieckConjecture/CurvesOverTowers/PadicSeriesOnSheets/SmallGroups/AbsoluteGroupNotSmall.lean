import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.MatrixGroupsBoundedRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Lemmas

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.FinitelyGeneratedFields AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_pow_eq_of_pow_orderOf_eq_one₂ {K : Type} [Field K] {a b : K} {m : ℕ} (m0 : m ≠ 0) (e : a ^ m = 1) (h : b ^ orderOf a = 1) : ∃ i, a ^ i = b :=
  have : NeZero (orderOf a) := ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero m0, e⟩).orderOf_pos.ne'⟩
  ((IsPrimitiveRoot.orderOf a).eq_pow_of_pow_eq_one h).imp fun _ h => h.2
theorem exists_ringHom_rootOfUnity_eq_pow_char {K : Type} [Field K] [CharP K p] (s : K →+* K) {c : K} {m : ℕ} (m0 : m ≠ 0) (e : c ^ m = 1) : ∃ i, s c = c ^ p ^ i := by
  let _ := ZMod.algebra K p
  have := adjoin.finiteDimensional (K := ZMod p) (IsIntegral.of_pow (Nat.pos_of_ne_zero m0) (e ▸ isIntegral_one))
  have : Finite (ZMod p)⟮c⟯ := Module.finite_of_finite (ZMod p)
  let t : K →ₐ[ZMod p] K := ⟨s, fun a => RingHom.congr_fun (Subsingleton.elim (s.comp (algebraMap _ _)) (algebraMap _ _)) a⟩
  obtain ⟨j, h⟩ := exists_pow_eq_of_pow_orderOf_eq_one₂ m0 e (b := s c) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  have l : (ZMod p)⟮c⟯.map t ≤ (ZMod p)⟮c⟯ := by
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    exact (h : _ = t c) ▸ pow_mem (mem_adjoin_simple_self _ c) j
  obtain ⟨i, o⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) (ZMod p)⟮c⟯).2 ((t.comp (ZMod p)⟮c⟯.val).codRestrict (ZMod p)⟮c⟯.toSubalgebra fun x => l ⟨x, x.2, rfl⟩)
  have := congrArg Subtype.val (DFunLike.congr_fun o (AdjoinSimple.gen _ c))
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] at this
  exact ⟨i, this.symm⟩
theorem exists_galois_rootOfUnity_eq_pow_prime_pow (σ : padicAbsGaloisGroup p) {ζ : Qb p} {m : ℕ} (d : ¬ p ∣ m) (e : ζ ^ m = 1) : ∃ i, σ ζ = ζ ^ p ^ i := by
  have : (padicAlgClOpenUnitBall p).IsMaximal := Ideal.isMaximal_iff.2 ⟨by simp [mem_padicAlgClOpenUnitBall_iff], fun J x _ n m => by
    have o : ‖x.1‖ = 1 := le_antisymm x.2 (not_lt.1 n)
    have i : x.1⁻¹ ∈ padicAlgClUnitBall p := show ‖x.1⁻¹‖ ≤ 1 by rw [norm_inv, o, inv_one]
    convert J.mul_mem_left ⟨_, i⟩ m using 1
    exact Subtype.ext (inv_mul_cancel₀ (norm_ne_zero_iff.1 (o ▸ one_ne_zero))).symm⟩
  let _ := Ideal.Quotient.field (padicAlgClOpenUnitBall p)
  have n : ‖ζ‖ = 1 := ForallProSigmaSurfaceQuotients.l1_n1 (ForallProSigmaSurfaceQuotients.l1_ne d) (by rw [← norm_pow, e, norm_one])
  obtain ⟨i, h⟩ := exists_ringHom_rootOfUnity_eq_pow_char (p := p) (Ideal.quotientMap (padicAlgClOpenUnitBall p) (MulSemiringAction.toRingHom _ (padicAlgClUnitBall p) σ) fun z o => show ‖σ z.1‖ < 1 by rw [norm_algEquiv_padicAlgCl]; exact o) (c := Ideal.Quotient.mk _ ⟨ζ, n.le⟩) (ForallProSigmaSurfaceQuotients.l1_ne d) (by
    rw [← map_pow, show (⟨ζ, n.le⟩ : padicAlgClUnitBall p) ^ m = 1 from Subtype.ext e, map_one])
  replace h := Ideal.Quotient.eq.1 (h.trans (map_pow (Ideal.Quotient.mk (padicAlgClOpenUnitBall p)) _ _).symm)
  exact ⟨i, ForallProSigmaSurfaceQuotients.l1_eq d (by rw [← map_pow, pow_right_comm, e, map_one, one_pow]) (by rw [norm_pow, n, one_pow]; exact h)⟩
theorem isClosed_setOf_galois_fixes (a : Qb p) : IsClosed {σ : padicAbsGaloisGroup p | σ a = a} := Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) a)
section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {f : E →* padicAbsGaloisGroup p} (c : Continuous f)
include c
theorem exists_not_dvd_fixing_roots_mem_inf (b : Qb p) {N T O : Subgroup E} (t : IsOpen (T : Set E)) (o : IsOpen (O : Set E)) (l : N ⊓ T ≤ O) (h : ∀ g, (∀ m y, ¬ p ∣ m → y ^ m = b → f g y = y) → g ∈ N) :
    ∃ m, ¬ p ∣ m ∧ ∀ g ∈ T, (∀ y, y ^ m = b → f g y = y) → g ∈ O ⊓ T := by
  have : Nonempty {m // ¬ p ∣ m} := ⟨⟨1, hp.out.not_dvd_one⟩⟩
  have k : ∀ (m n : ℕ) g, ¬ p ∣ n → (∀ y, y ^ (n * m) = b → f g y = y) → ∀ y, y ^ m = b → f g y = y := fun m n g d h y e => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (Nat.pos_of_ne_zero (ForallProSigmaSurfaceQuotients.l1_ne d))
    rw [map_pow, h z (by rwa [pow_mul])]
  obtain ⟨m, h⟩ := exists_index_inter_le_open_of_directed (K := fun m : {m // ¬ p ∣ m} => {g | ∀ y, y ^ m.1 = b → f g y = y}) (fun m => by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => (isClosed_setOf_galois_fixes y).preimage c)
    (fun m n => ⟨⟨m * n, fun o => (hp.out.dvd_mul.1 o).elim m.2 n.2⟩, fun g o => k _ _ g n.2 (mul_comm m.1 n ▸ o), fun g => k _ _ g m.2⟩) t o l fun g o => h g fun m y d => o ⟨m, d⟩ y
  exact ⟨m, m.2, h⟩
theorem smG_comap_inertia_unit : smG p ((padicInertiaSubgroup p).comap f) Unit := fun T O t o l => by
  classical
  obtain ⟨m, d, h⟩ := exists_not_dvd_fixing_roots_mem_inf c 1 t o l fun g h => mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.2 fun a m => h m a
  have : NeZero m := ⟨ForallProSigmaSurfaceQuotients.l1_ne d⟩
  have : NeZero (m : Qb p) := ⟨Nat.cast_ne_zero.2 (ForallProSigmaSurfaceQuotients.l1_ne d)⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) m
  obtain ⟨x, hx⟩ := exists_choice_mem_subgroup_rel T fun (_ : Unit) g => ∃ n, f g ζ = ζ ^ p ^ (n + 1) ∧ ∀ n', ∀ g' ∈ T, f g' ζ = ζ ^ p ^ (n' + 1) → n ≤ n'
  refine ⟨x, fun i => (hx i).1, fun M a b _ g s => ?_⟩
  obtain ⟨i, e⟩ := exists_galois_rootOfUnity_eq_pow_prime_pow (f g) d z.pow_eq_one
  induction i using Nat.strong_induction_on generalizing g with | _ i ih
  rcases i with _ | i
  · refine a (h g s fun y u => ?_)
    obtain ⟨j, -, rfl⟩ := z.eq_pow_of_pow_eq_one u
    rw [map_pow, e, pow_zero, pow_one]
  have ex : ∃ n, ∃ g ∈ T, f g ζ = ζ ^ p ^ (n + 1) := ⟨i, g, s, e⟩
  obtain ⟨g', s', e'⟩ := Nat.find_spec ex
  obtain ⟨n, u, v⟩ := (hx ()).2 g' s' ⟨_, e', fun n' g m q => Nat.find_min' ex ⟨g, m, q⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (v i g s e)
  simpa using mul_mem (b ()) (ih j (by omega) _ (mul_mem (inv_mem (hx ()).1) s) (by
    rw [map_mul, map_inv, AlgEquiv.mul_apply, e]
    refine (f (x ())).symm_apply_eq.2 ?_
    rw [map_pow, u, ← pow_mul, ← pow_add, add_right_comm]))
theorem auxiliary_group_relation (i : ∀ g, f g ∈ padicInertiaSubgroup p) (w : ∀ g, IsWildElement (f g) → g = 1) : smG p (⊥ : Subgroup E) Unit := fun T O t o l => by
  obtain ⟨m, d, h⟩ := exists_not_dvd_fixing_roots_mem_inf c p t o l w
  refine ⟨1, fun _ => one_mem _, fun M a _ b g s => ?_⟩
  have := a (h _ (pow_mem s m) fun y e => by
    obtain ⟨-, ω, u, v⟩ := exists_rootOfUnity_apply_root_eq_mul (ForallProSigmaSurfaceQuotients.l1_ne d) prime_cast_padicAlgClosure_ne_zero (map_natCast (f g) p) e
    have : ∀ N, (f g ^ N) y = ω ^ N * y := fun N => by
      induction N with
      | zero => simp
      | succ N ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.1 (i g) ω _ d u, v, pow_succ, mul_assoc]
    rw [map_pow, this, u, one_mul])
  have k := mul_mem (zpow_mem (zpow_natCast g p ▸ b g s :) (Nat.gcdA p m)) (zpow_mem (zpow_natCast g m ▸ this :) (Nat.gcdB p m))
  rwa [← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, (hp.out.coprime_iff_not_dvd.2 d).gcd_eq_one, Nat.cast_one, zpow_one] at k
end
theorem exists_norm_pow_eq_prime_zpow (K : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] K] : ∃ n ≠ 0, ∀ z ∈ K, z ≠ 0 → ∃ k : ℤ, ‖z‖ ^ n = (p : ℝ) ^ k := by
  refine ⟨(Module.finrank ℚ_[p] K).factorial, Nat.factorial_ne_zero _, fun z m h => ?_⟩
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z
  obtain ⟨t, e⟩ := Nat.dvd_factorial (minpoly.natDegree_pos i) ((congrArg _ (K.minpoly_eq ⟨z, m⟩)).ge.trans (minpoly.natDegree_le _))
  refine ⟨-((minpoly ℚ_[p] z).coeff 0).valuation * t, ?_⟩
  rw [e, pow_mul, ← PadicAlgCl.spectralNorm_eq p z, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos i).ne',
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero i h), zpow_mul, zpow_natCast]
theorem not_small_bot : ¬ HasFewCyclicDegreePExtensions (p := p) ⊥ := by
  rintro ⟨D, h⟩
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have np : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (n := p * D + 2) (by omega)
  have : NeZero (p : Qb p) := ⟨prime_cast_padicAlgClosure_ne_zero⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have := finiteDimensional_adjoin (K := ℚ_[p]) (S := {y, ζ}) fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨K, _, ky, kz⟩ : ∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ y ∈ K ∧ ζ ∈ K := ⟨_, this, subset_adjoin _ _ (.inl rfl), subset_adjoin _ _ (.inr rfl)⟩
  replace e : ‖y‖ ^ (p * D + 2) = (p : ℝ)⁻¹ := by rw [← norm_pow, e, np]
  have y0 : 0 < ‖y‖ := (norm_nonneg y).lt_of_ne fun o => by simp [← o, eq_comm, hp.out.ne_zero] at e
  have y1 : ‖y‖ < 1 := lt_of_pow_lt_pow_left₀ _ zero_le_one (by rw [e, one_pow]; exact inv_lt_one_of_one_lt₀ p1)
  obtain ⟨x, kx, s, x1, x2⟩ : ∃ x ∈ K, ∃ s, ‖x‖ ^ p ^ s = ‖y‖ ∧ ∀ t ∈ K, ‖t‖ ^ p ≠ ‖x‖ := by
    by_contra! H
    obtain ⟨n, n0, v⟩ := exists_norm_pow_eq_prime_zpow K
    have : ∀ s, ∃ x ∈ K, ‖x‖ ^ p ^ s = ‖y‖ := fun s => by
      induction s with
      | zero => exact ⟨y, ky, by simp⟩
      | succ s ih =>
        obtain ⟨x, a, b⟩ := ih
        obtain ⟨t, c, d⟩ := H x a s b
        exact ⟨t, c, by rw [pow_succ', pow_mul, d, b]⟩
    obtain ⟨x, a, b⟩ := this n
    obtain ⟨k, q⟩ := v x a (by rintro rfl; simp [hp.out.ne_zero] at b; exact y0.ne b)
    have : (p : ℝ) ^ (k * (p ^ n * (p * D + 2) : ℕ)) = p ^ (-n : ℤ) := by
      rw [zpow_mul, ← q, zpow_natCast, pow_right_comm, pow_mul, b, e, inv_pow, zpow_neg, zpow_natCast]
    rw [zpow_right_inj₀ (by positivity) p1.ne'] at this
    exact (Nat.le_of_dvd n0.bot_lt ((dvd_mul_right _ _).trans (Int.natCast_dvd_natCast.1 (dvd_neg.1 (Dvd.intro_left _ this))))).not_gt (Nat.lt_pow_self hp.out.one_lt)
  have s0 : p ^ s ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have a0 : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne fun o => y0.ne (by rw [← x1, ← o, zero_pow s0])
  have a1 : ‖x‖ < 1 := lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [x1, one_pow])
  have a2 : ‖y‖ ≤ ‖x‖ := x1 ▸ pow_le_of_le_one a0.le a1.le s0
  have n1 : ∀ i, ‖1 + x ^ (p * i + 1)‖ = 1 := fun i => by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, max_eq_left] <;> simp [(pow_lt_one₀ a0.le a1 (Nat.succ_ne_zero _)).le, (pow_lt_one₀ a0.le a1 (Nat.succ_ne_zero _)).ne']
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (1 + x ^ (p * i + 1)) hp.out.pos
  have r1 : ∀ i, ‖r i‖ = 1 := fun i => ForallProSigmaSurfaceQuotients.l1_n1 hp.out.ne_zero (by rw [← norm_pow, hr, n1])
  have r0 : ∀ i, r i ≠ 0 := fun i => norm_ne_zero_iff.1 (r1 i ▸ one_ne_zero)
  let H : OpenSubgroup (padicAbsGaloisGroup p) := ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen⟩
  have fx : ∀ σ : H, ∀ a ∈ K, σ.1 a = a := fun σ a m => σ.2 ⟨a, m⟩
  let χ := (AddChar.zmodChar p z.pow_eq_one).toMonoidHom
  have cv : ∀ a, χ a = ζ ^ a.toAdd.val := fun _ => rfl
  have ci : Function.Injective χ := (injective_iff_map_eq_one χ).2 fun a o => (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt (z.dvd_of_pow_eq_one _ o) (ZMod.val_lt _))
  have ex : ∀ i (σ : H), ∃ a, σ.1 (r i) = χ a * r i := fun i σ => by
    obtain ⟨-, ω, u, v⟩ := exists_rootOfUnity_apply_root_eq_mul hp.out.ne_zero (hr i ▸ pow_ne_zero p (r0 i)) (fx σ _ (add_mem (one_mem K) (pow_mem kx _))) (hr i)
    obtain ⟨j, l, rfl⟩ := z.eq_pow_of_pow_eq_one u
    exact ⟨.ofAdd j, by rw [cv, toAdd_ofAdd, ZMod.val_cast_of_lt l, v]⟩
  choose φ hφ using ex
  let ψ : ℕ → H →* Multiplicative (ZMod p) := fun i => MonoidHom.mk' (φ i) fun σ τ => ci (mul_right_cancel₀ (r0 i) (by
    rw [← hφ, Subgroup.coe_mul, AlgEquiv.mul_apply, hφ, map_mul, hφ, cv, fx σ _ (pow_mem kz _), ← cv, map_mul, mul_left_comm, mul_assoc]))
  have key : ∀ i j, i < j → j ≤ D → ψ i ≠ ψ j := fun i j l b o => by
    have m : r j / r i ∈ K := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup K, mem_fixedField_iff]
      exact fun σ q => by rw [map_div₀, hφ i ⟨σ, q⟩, hφ j ⟨σ, q⟩, show φ i ⟨σ, q⟩ = φ j ⟨σ, q⟩ from DFunLike.congr_fun o _, mul_div_mul_left _ _ ((Group.isUnit _).map χ).ne_zero]
    have t1 : r j / r i - 1 ∈ padicAlgClUnitBall p := sub_mem (show ‖_‖ ≤ 1 by rw [norm_div, r1, r1, div_one]) (one_mem _)
    obtain ⟨w, q⟩ := exists_add_pow_prime_eq hp.out (1 : padicAlgClUnitBall p) ⟨_, t1⟩
    replace q : (1 + (r j / r i - 1)) ^ p = 1 ^ p + (r j / r i - 1) ^ p + p * 1 * (r j / r i - 1) * w.1 := congrArg Subtype.val q
    have lt : ∀ a b, a < b → ‖x ^ b‖ < ‖x ^ a‖ := fun a b l => by rw [norm_pow, norm_pow]; exact pow_lt_pow_right_of_lt_one₀ a0 a1 l
    have w1 : ‖(r j / r i) ^ p - 1‖ = ‖x ^ (p * i + 1)‖ := by
      have := lt (p * i + 1) (p * j + 1) (by have := hp.out.pos; gcongr)
      rw [div_pow, hr, hr, div_sub_one (hr i ▸ pow_ne_zero p (r0 i)), norm_div, n1, div_one, add_sub_add_left_eq_sub, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact this.ne), norm_neg, max_eq_right this.le]
    have w2 : ‖p * 1 * (r j / r i - 1) * w.1‖ < ‖x ^ (p * i + 1)‖ := by
      rw [norm_mul, norm_mul, mul_one, np, ← e, mul_assoc]
      refine ((mul_le_of_le_one_right (by positivity) (mul_le_one₀ t1 (norm_nonneg _) w.2)).trans (pow_le_pow_left₀ y0.le a2 _)).trans_lt ((norm_pow x _).ge.trans_lt (lt _ _ ?_))
      have := Nat.mul_le_mul_left p (l.le.trans b)
      omega
    refine x2 _ (div_mem (sub_mem m (one_mem K)) (pow_mem kx i)) ?_
    rw [norm_div, div_pow, ← norm_pow, show (r j / r i - 1) ^ p = (r j / r i) ^ p - 1 + -(p * 1 * (r j / r i - 1) * w.1) by rw [add_sub_cancel, one_pow] at q; rw [q]; ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, w1]; exact w2.ne'), norm_neg, w1, max_eq_left w2.le, norm_pow, norm_pow, ← pow_mul, mul_comm i, pow_succ', mul_div_cancel_right₀ _ (by positivity)]
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  have := le_trans (Set.encard_le_encard_of_injOn (s := Set.Iic D) (f := ψ) (fun i _ => And.intro (continuous_of_continuousAt_one _ (by
    refine continuousAt_const.congr (mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (r i)).preimage continuous_subtype_val).mem_nhds (one_mem (MulAction.stabilizer _ _))) fun σ o => (map_one (ψ i)).trans (ci ((map_one χ).trans (mul_right_cancel₀ (r0 i) ?_))))
    rw [one_mul]
    exact (o : _ = _).symm.trans (hφ i σ))) fun σ o => by rw [show σ = 1 from Subtype.ext o, map_one]) fun i a j b o => by_contra fun n => (lt_or_gt_of_ne n).elim (key i j · b o) (key j i · a o.symm)) (h H)
  rw [← Finset.coe_Iic, Set.encard_coe_eq_coe_finsetCard, Nat.card_Iic, Nat.cast_le] at this
  omega
theorem smallGroupProperties_holds : SmallGroupProperties := fun p _ p2 => by
  refine ⟨fun B B' h n => ?_, fun B h c => by_contra fun n => not_small_bot (p := p) ?_, ⟨1, fun H => Set.encard_le_one_iff.2 fun _ _ a b => MonoidHom.ext fun σ => (a.2 σ trivial).trans (b.2 σ trivial).symm⟩,
    fun E _ _ _ _ f f' k π c c' d h => ⟨small_map_of_small_range c h (boundedRank_ker_padicInt_generalLinearGroup p2 d), small_map_of_small_range c h (smG_comap_inertia_unit c')⟩⟩
  · have : Finite (B ⧸ B'.subgroupOf B) := Nat.finite_of_card_ne_zero n
    exact Sm_mono₂ (Subgroup.map_comap_le _ _) (small_map_of_small_range continuous_subtype_val (B.range_subtype.symm ▸ h) (smG_quotient (B'.subgroupOf B)))
  have := compactSpace_padicAbsGalois_subgroup_of_isClosed B c
  have k := small_map_of_small_range continuous_subtype_val (B.range_subtype.symm ▸ h) (smG_comap_inertia_unit (f := B.subtype) continuous_subtype_val)
  rw [Subgroup.map_comap_eq, B.range_subtype] at k
  have := compactSpace_padicAbsGalois_subgroup_of_isClosed (B ⊓ padicInertiaSubgroup p) (c.inter (padicInertiaSubgroup_closed p))
  simpa using small_map_of_small_range continuous_subtype_val ((B ⊓ padicInertiaSubgroup p).range_subtype.symm ▸ k) (auxiliary_group_relation (f := (B ⊓ padicInertiaSubgroup p).subtype) continuous_subtype_val (fun g => g.2.2) fun g w => by_contra fun o => n ⟨g, g.2.1, w, fun q => o (Subtype.ext q)⟩)
end ProPGrothendieck.CurvesOverTowers
