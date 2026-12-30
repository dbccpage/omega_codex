import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.SheetsWithZeros

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]
theorem finite_adjoin_primeFieldAlgClosure (y : PrimeFieldAlgClosure p) : Finite (ZMod p)⟮y⟯ :=
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) y)
  Module.finite_of_finite (ZMod p)
theorem exists_ringHom_apply_eq_frobenius_pow (T : PrimeFieldAlgClosure p →+* PrimeFieldAlgClosure p) (y : PrimeFieldAlgClosure p) : ∃ j, T y = y ^ p ^ j := by
  have := finite_adjoin_primeFieldAlgClosure y
  let T' : PrimeFieldAlgClosure p →ₐ[ZMod p] PrimeFieldAlgClosure p := { T with commutes' := RingHom.congr_fun (RingHom.ext_zmod (T.comp (algebraMap _ _)) (algebraMap _ _)) }
  obtain ⟨j, h⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p (ZMod p)⟮y⟯ (T'.restrictNormal' _)
  refine ⟨j, (T'.restrictNormal_commutes (ZMod p)⟮y⟯ (AdjoinSimple.gen _ y)).symm.trans ?_⟩
  rw [Nat.card_zmod] at h
  exact (congrArg Subtype.val (h _)).trans rfl
theorem ringHom_eq_self_of_iterate_eq (T : PrimeFieldAlgClosure p →+* PrimeFieldAlgClosure p) {N : ℕ} (n0 : N ≠ 0) (h : ∀ x, T^[N] x = x) (x : PrimeFieldAlgClosure p) : T x = x := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have p1 := hp.out.one_lt
  obtain ⟨f, f0, hf⟩ : ∃ f ≠ 0, x ^ p ^ f = x := by
    have := finite_adjoin_primeFieldAlgClosure x
    have := Fintype.ofFinite (ZMod p)⟮x⟯
    have : CharP (ZMod p)⟮x⟯ p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
    obtain ⟨n, -, e⟩ := FiniteField.card (ZMod p)⟮x⟯ p
    exact ⟨n, n.ne_zero, (congrArg Subtype.val (e ▸ FiniteField.pow_card (AdjoinSimple.gen (ZMod p) x)) :)⟩
  have hk : ∀ k, x ^ p ^ (f * k) = x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hf]
  have one : ∀ {y : PrimeFieldAlgClosure p} {k}, y ≠ 0 → y ^ p ^ k = y → y ^ (p ^ k - 1) = 1 := fun {y k} y0 e =>
    mul_right_cancel₀ y0 (by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), e, one_mul])
  have q1 := Nat.one_lt_pow (mul_ne_zero f0 n0) p1
  have : NeZero (p ^ (f * N) - 1) := ⟨by omega⟩
  have : NeZero ((p ^ (f * N) - 1 : ℕ) : PrimeFieldAlgClosure p) := ⟨by rw [Nat.cast_sub q1.le]; simp [f0, n0]⟩
  obtain ⟨ω, w⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PrimeFieldAlgClosure p) (p ^ (f * N) - 1)
  obtain ⟨j, hj⟩ := exists_ringHom_apply_eq_frobenius_pow T ω
  have it : ∀ k, T^[k] ω = ω ^ p ^ (j * k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_pow, hj, ← pow_mul, ← pow_add]; congr 2; ring
  have d := Nat.gcd_eq_left (w.dvd_of_pow_eq_one _ (one (w.ne_zero (NeZero.ne _)) ((it N).symm.trans (h ω))))
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at d
  have e : Nat.gcd (f * N) (j * N) = f * N := Nat.pow_right_injective p1 (by
    have := Nat.one_le_pow (Nat.gcd (f * N) (j * N)) _ hp.out.pos
    dsimp only; omega)
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero n0) (e ▸ Nat.gcd_dvd_right (f * N) (j * N))
  obtain ⟨i, -, rfl⟩ := w.eq_pow_of_pow_eq_one (one x0 (hk N))
  rw [map_pow, hj, pow_right_comm, hk]
theorem mem_padicInertiaSubgroup_of_pow_mem (wi : WildInertiaAndTameGroup) (p2 : p ≠ 2) {σ : padicAbsGaloisGroup p} {N : ℕ} (n0 : N ≠ 0) (h : σ ^ N ∈ padicInertiaSubgroup p) : σ ∈ padicInertiaSubgroup p := by
  obtain ⟨r, r1, r2, r3⟩ := (wi p p2 σ).2.2.1
  have sb : ∀ {a b : Qb p}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a - b‖ ≤ 1 := fun ha hb => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))
  have eq : ∀ {a b : Qb p}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (r a = r b ↔ ‖a - b‖ < 1) := fun {a b} ha hb => by
    have := (r2 _ _ (sb ha hb) hb).1
    rw [sub_add_cancel] at this
    rw [← (r2 _ _ (sb ha hb) hb).2.2, this, add_eq_right]
  have nm : ∀ (τ : padicAbsGaloisGroup p) {a}, ‖a‖ ≤ 1 → ‖τ a‖ ≤ 1 := fun τ a h => (isom_bar τ a).trans_le h
  choose s s1 s2 using r3
  have k : ∀ {a}, ‖a‖ ≤ 1 → r (σ (s (r a))) = r (σ a) := fun h => (eq (nm σ (s1 _)) (nm σ h)).2 (by
    rw [← map_sub, isom_bar]; exact (eq (s1 _) h).1 (s2 _))
  have r0 : r 0 = 0 := (r2 0 0 (by simp) (by simp)).2.2.2 (by simp)
  let T : PrimeFieldAlgClosure p →+* PrimeFieldAlgClosure p :=
    { toFun := fun c => r (σ (s c))
      map_one' := by rw [← r1, k (by simp), map_one]
      map_zero' := by rw [← r0, k (by simp), map_zero]
      map_mul' := fun c d => by
        rw [← (r2 _ _ (nm σ (s1 c)) (nm σ (s1 d))).2.1, ← map_mul, ← k (a := s c * s d) (by rw [norm_mul]; exact mul_le_one₀ (s1 c) (norm_nonneg _) (s1 d)), (r2 _ _ (s1 c) (s1 d)).2.1, s2, s2]
      map_add' := fun c d => by
        rw [← (r2 _ _ (nm σ (s1 c)) (nm σ (s1 d))).1, ← map_add, ← k (a := s c + s d) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (s1 c) (s1 d))), (r2 _ _ (s1 c) (s1 d)).1, s2, s2] }
  have it : ∀ n c, T^[n] c = r ((σ ^ n) (s c)) := fun n c => by
    induction n with
    | zero => simp [s2]
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; exact k (nm _ (s1 c))
  refine (wi p p2 σ).2.1.2 fun a ha => (eq (nm σ ha) ha).1 ((k ha).symm.trans (ringHom_eq_self_of_iterate_eq T n0 (fun c => ?_) _))
  rw [it, (eq (nm _ (s1 c)) (s1 c)).2 ((wi p p2 _).2.1.1 h _ (s1 c)), s2]
theorem fixes_tame_root_of_pow_fixes_tame_roots (wi : WildInertiaAndTameGroup) (p2 : p ≠ 2) {σ : padicAbsGaloisGroup p} {N : ℕ} (n0 : N ≠ 0) (h : ∀ m (y : Qb p), ¬ p ∣ m → y ^ m = p → (σ ^ N) y = y) (m) (y : Qb p) (pm : ¬ p ∣ m) (e : y ^ m = p) : σ y = y := by
  have u := mem_padicInertiaSubgroup_of_pow_mem wi p2 n0 ((wi p p2 _).1.1 h).1
  obtain ⟨a, M, pM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.out.ne_one
  have pos : ∀ {k}, ¬ p ∣ k → 0 < k := fun h => Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero _)
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (pos pM)
  have nd := hp.out.not_dvd_mul pM pm
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← pow_mul] at e
  have z0 : z ≠ 0 := fun o => p0 (by rw [← e, o, zero_pow (pos nd).ne'])
  obtain ⟨ξ, x⟩ : ∃ ξ, σ z = ξ * z := ⟨_, (div_mul_cancel₀ _ z0).symm⟩
  have x1 : ξ ^ (M * m) = 1 := mul_right_cancel₀ p0 (by rw [one_mul]; nth_rw 1 [← e]; rw [← mul_pow, ← x, ← map_pow, e, map_natCast])
  have x2 : σ ξ = ξ := padicInertiaSubgroup_fix_K0 ⟨σ, u⟩ ξ (subset_adjoin _ _ ⟨_, pos nd, nd, x1⟩)
  have it : ∀ k, (σ ^ k) z = ξ ^ k * z := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, x2, x, pow_succ, mul_assoc]
  have x3 : (ξ ^ M) ^ p ^ a = 1 := mul_right_cancel₀ z0 (by rw [← pow_mul', ← it, h _ z nd e, one_mul])
  rw [pow_mul] at x1
  have : ξ ^ M = 1 := orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes ((hp.out.coprime_iff_not_dvd.2 pm).pow_left a) (orderOf_dvd_of_pow_eq_one x3) (orderOf_dvd_of_pow_eq_one x1))
  rw [map_pow, x, mul_pow, this, one_mul]
theorem isClosed_and_relIndex_ne_zero_of_openSubgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {B C : Subgroup G} (U : OpenSubgroup G) (b : IsClosed (B : Set G)) (l : C ≤ B) (h : ∀ g ∈ B, g ∈ U → g ∈ C) :
    IsClosed (C : Set G) ∧ C.relIndex B ≠ 0 := by
  have o : IsOpen (C.subgroupOf B : Set B) := Subgroup.isOpen_mono (H₁ := U.toSubgroup.subgroupOf B) (fun g m => h g g.2 m) (U.isOpen.preimage continuous_subtype_val)
  have : CompactSpace B := isCompact_iff_compactSpace.1 b.isCompact
  have := Subgroup.quotient_finite_of_isOpen _ o
  refine ⟨?_, Subgroup.index_ne_zero_of_finite⟩
  convert b.isClosedMap_subtype_val _ (Subgroup.isClosed_of_isOpen (G := B) _ o)
  exact Set.ext fun g => ⟨fun m => ⟨⟨g, l m⟩, m, rfl⟩, by rintro ⟨g, m, rfl⟩; exact m⟩
end ProPGrothendieck.CurvesOverTowers
