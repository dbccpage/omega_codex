import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part07

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.FinitelyGeneratedFields AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]
theorem apply_eq_of_wild_pow_apply_eq {τ : padicAbsGaloisGroup p} (h : τ ∈ ForallProSigmaSurfaceQuotients.WildInertia₂ p) {m : ℕ} (d : ¬ p ∣ m) {a : Qb p} (e : (τ ^ m) a = a) : τ a = a := by
  by_contra n
  have b0 := sub_ne_zero.2 n
  have k (i : ℕ) : ‖(τ ^ i) a - a - i * (τ a - a)‖ < ‖τ a - a‖ := by
    induction i with
    | zero => simpa using b0
    | succ i ih =>
      rw [show (τ ^ (i + 1)) a - a - (i + 1 : ℕ) * (τ a - a) = (τ ^ i) a - a - i * (τ a - a) + ((τ ^ i) (τ a - a) - (τ a - a)) by
        rw [pow_succ, AlgEquiv.mul_apply, map_sub]; push_cast; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih ((ForallProSigmaSurfaceQuotients.l1_w _).1 (pow_mem h i) _ b0))
  have := k m
  rw [e, sub_self, zero_sub, norm_neg, norm_mul, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 d), one_mul] at this
  exact this.false
theorem exists_pow_mem_open_subgroup (U : Subgroup (padicAbsGaloisGroup p)) (o : IsOpen (U : Set (padicAbsGaloisGroup p))) (σ : padicAbsGaloisGroup p) : ∃ n ≠ 0, σ ^ n ∈ U := by
  have := U.quotient_finite_of_isOpen o
  obtain ⟨n, a, -, b⟩ := U.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite σ
  exact ⟨n, a.ne', b⟩
theorem fixes_tame_roots_iff_mem_inertia_and_tendsto (σ : padicAbsGaloisGroup p) : (∀ m (y : Qb p), ¬ p ∣ m → y ^ m = p → σ y = y) ↔ σ ∈ padicInertiaSubgroup p ∧ Tendsto (fun k => σ ^ p ^ k) atTop (𝓝 1) := by
  refine ⟨fun h => ?_, fun ⟨h, t⟩ m y d e => ?_⟩
  · have w : σ ∈ ForallProSigmaSurfaceQuotients.WildInertia₂ p := (_root_.mem_fixingSubgroup_iff _).2 fun z ⟨n, a, b⟩ => h n z a b
    refine ⟨(mem_padicInertiaSubgroup_iff σ).2 ((ForallProSigmaSurfaceQuotients.l1_in σ).1 (ForallProSigmaSurfaceQuotients.wildInertia_le_inertia w)), fun S s => ?_⟩
    obtain ⟨E, _, l⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 s
    obtain ⟨n, n0, u⟩ := exists_pow_mem_open_subgroup _ E.fixingSubgroup_isOpen σ
    obtain ⟨a, m, b, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.out.ne_one
    have v : σ ^ p ^ a ∈ E.fixingSubgroup := fun y => apply_eq_of_wild_pow_apply_eq (pow_mem w _) b (by rw [← pow_mul]; exact u y)
    refine mem_map.2 ((eventually_ge_atTop a).mono fun k o => l ?_)
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le o
    show σ ^ p ^ (a + c) ∈ E.fixingSubgroup
    rw [pow_add, pow_mul]
    exact pow_mem v _
  · have y0 : y ≠ 0 := ne_zero_pow (ForallProSigmaSurfaceQuotients.l1_ne d) (e ▸ ForallProSigmaSurfaceQuotients.l1_p0)
    obtain ⟨ζ, z⟩ : ∃ ζ, σ y = ζ * y := ⟨_, (div_mul_cancel₀ _ y0).symm⟩
    have z1 : ζ ^ m = 1 := mul_right_cancel₀ ForallProSigmaSurfaceQuotients.l1_p0 (by rw [one_mul, ← e, ← mul_pow, ← z, ← map_pow, e, map_natCast])
    have f : σ ζ = ζ := padicInertiaSubgroup_fix_K0 ⟨σ, h⟩ ζ (subset_adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p) ⟨m, Nat.pos_of_ne_zero (ForallProSigmaSurfaceQuotients.l1_ne d), d, z1⟩)
    have g (i : ℕ) : (σ ^ i) y = ζ ^ i * y := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, z, pow_succ, mul_assoc]
    obtain ⟨k, u⟩ := (t.eventually ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y).mem_nhds (one_mem _))).exists
    have z2 : ζ ^ p ^ k = 1 := mul_right_cancel₀ y0 ((g _).symm.trans (by rw [one_mul]; exact u))
    rw [z, (pow_eq_one_iff_of_coprime ((hp.out.coprime_iff_not_dvd.2 d).pow_left k)).1 ⟨z2, z1⟩, one_mul]
theorem exists_pow_eq_one_primeFieldAlgClosure {c : PrimeFieldAlgClosure p} (h : c ≠ 0) : ∃ n > 0, c ^ n = 1 := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) c)
  have : Finite (ZMod p)⟮c⟯ := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite (ZMod p)⟮c⟯
  exact ⟨_, Nat.sub_pos_of_lt Fintype.one_lt_card, congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one (AdjoinSimple.gen (ZMod p) c) fun e => h (congrArg Subtype.val e))⟩
theorem exists_Rd : ∃ r, IsResidueReductionMap p r := by
  classical
  let _ := ZMod.algebra (padicAlgClUnitBall p ⧸ padicAlgClOpenUnitBall p) p
  have : Algebra.IsIntegral (ZMod p) (padicAlgClUnitBall p ⧸ padicAlgClOpenUnitBall p) := ⟨fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain o | o := (show ‖x.1‖ ≤ 1 from x.2).lt_or_eq
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 o]; exact isIntegral_zero
    obtain ⟨ζ, ⟨n, d, e⟩, u⟩ := ForallProSigmaSurfaceQuotients.l1_lift _ o
    have m : ζ ∈ padicAlgClUnitBall p := (ForallProSigmaSurfaceQuotients.l1_n1 (ForallProSigmaSurfaceQuotients.l1_ne d) (by rw [← norm_pow, e, norm_one])).le
    rw [(Ideal.Quotient.eq (y := ⟨ζ, m⟩)).2 u]
    refine .of_pow (Nat.pos_of_ne_zero (ForallProSigmaSurfaceQuotients.l1_ne d)) ?_
    rw [← map_pow, show (⟨ζ, m⟩ : padicAlgClUnitBall p) ^ n = 1 from Subtype.ext e, map_one]
    exact isIntegral_one⟩
  let f : padicAlgClUnitBall p →+* PrimeFieldAlgClosure p := (IsAlgClosed.lift (R := ZMod p) (S := padicAlgClUnitBall p ⧸ padicAlgClOpenUnitBall p) (M := PrimeFieldAlgClosure p)).toRingHom.comp (Ideal.Quotient.mk _)
  have f0 : ∀ x : padicAlgClUnitBall p, ‖x.1‖ < 1 → f x = 0 := fun x o => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 o, map_zero]
  clear_value f
  obtain ⟨r, hr⟩ : ∃ r : Qb p → PrimeFieldAlgClosure p, ∀ a : padicAlgClUnitBall p, r a = f a := ⟨fun a => if h : a ∈ padicAlgClUnitBall p then f ⟨a, h⟩ else 0, fun a => dif_pos a.2⟩
  refine ⟨r, (hr 1).trans (map_one f), fun a b u v => ?_, fun c => ?_⟩
  · rw [hr ⟨a, u⟩, hr ⟨b, v⟩, ← map_add, ← map_mul]
    refine ⟨hr (⟨a, u⟩ + ⟨b, v⟩), hr (⟨a, u⟩ * ⟨b, v⟩), fun e => u.lt_of_ne fun o => ?_, f0 ⟨a, u⟩⟩
    have m : a⁻¹ ∈ padicAlgClUnitBall p := show ‖a⁻¹‖ ≤ 1 by rw [norm_inv, o, inv_one]
    have := map_mul f ⟨a, u⟩ ⟨_, m⟩
    rw [e, zero_mul, show (⟨a, u⟩ * ⟨_, m⟩ : padicAlgClUnitBall p) = 1 from Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (o ▸ one_ne_zero))), map_one] at this
    exact one_ne_zero this
  obtain rfl | c0 := eq_or_ne c 0
  · exact ⟨0, by simp, (hr 0).trans (map_zero f)⟩
  obtain ⟨n, n0, e⟩ := exists_pow_eq_one_primeFieldAlgClosure c0
  have : NeZero n := ⟨n0.ne'⟩
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  have m : ζ ∈ padicAlgClUnitBall p := (ForallProSigmaSurfaceQuotients.l1_n1 n0.ne' (by rw [← norm_pow, h.pow_eq_one, norm_one])).le
  have := congrArg (eval₂RingHom f c) (X_pow_sub_one_eq_prod n0 (IsPrimitiveRoot.of_map_of_injective (f := (padicAlgClUnitBall p).subtype) (ζ := ⟨ζ, m⟩) h Subtype.val_injective))
  rw [map_prod, map_sub, map_pow, map_one, coe_eval₂RingHom, eval₂_X, e, sub_self, eq_comm, Finset.prod_eq_zero_iff] at this
  obtain ⟨a, -, u⟩ := this
  rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at u
  exact ⟨a, a.2, (hr a).trans u.symm⟩
theorem wildInertiaAndTameGroup_holds : WildInertiaAndTameGroup := fun p _ _ σ => ⟨fixes_tame_roots_iff_mem_inertia_and_tendsto σ, mem_padicInertiaSubgroup_iff σ, exists_Rd, fun U =>
  let ⟨F, h⟩ := exists_frobenius_padicAlgCl p; let ⟨n, a, b⟩ := exists_pow_mem_open_subgroup _ U.isOpen F; ⟨_, b, n, a, norm_frobenius_pow_sub_lt_one p F h n⟩⟩
end ProPGrothendieck.CurvesOverTowers
