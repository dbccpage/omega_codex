import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative PadicInt Polynomial
@[ext] structure CochainSemidirectProduct (G A : Type) where
  f : G → A
  s : G
section
variable {G A B : Type} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
instance : Mul (CochainSemidirectProduct G A) := ⟨fun x y => ⟨fun i => x.f i + y.f (i - x.s), x.s + y.s⟩⟩
instance : One (CochainSemidirectProduct G A) := ⟨⟨0, 0⟩⟩
instance : Inv (CochainSemidirectProduct G A) := ⟨fun x => ⟨fun i => -x.f (i + x.s), -x.s⟩⟩
instance : Group (CochainSemidirectProduct G A) := Group.ofLeftAxioms (fun x y z => CochainSemidirectProduct.ext (funext fun i => show x.f i + y.f _ + z.f (i - (x.s + y.s)) = x.f i + (y.f _ + z.f (i - x.s - y.s)) by rw [sub_sub, add_assoc]) (add_assoc _ _ _))
  (fun x => CochainSemidirectProduct.ext (funext fun i => show 0 + x.f (i - 0) = _ by simp) (zero_add _)) fun x => CochainSemidirectProduct.ext (funext fun i => show -x.f (i + x.s) + x.f (i - -x.s) = 0 by simp) (neg_add_cancel _)
def CochainSemidirectProduct.e : CochainSemidirectProduct G A ≃ (G → A) × G := ⟨fun x => (x.f, x.s), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
def CochainSemidirectProduct.map (φ : A →+ B) : CochainSemidirectProduct G A →* CochainSemidirectProduct G B := MonoidHom.mk' (fun x => ⟨φ ∘ x.f, x.s⟩) fun _ _ => CochainSemidirectProduct.ext (funext fun _ => map_add φ _ _) rfl
def CochainSemidirectProduct.pr : CochainSemidirectProduct G A →* Multiplicative G := MonoidHom.mk' (fun x => ofAdd x.s) fun _ _ => rfl
end
variable {p : ℕ} [Fact p.Prime]
theorem isLocallyConstant_toZModPow₅ (k : ℕ) : IsLocallyConstant (toZModPow (p := p) k) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-k : ℤ))] with y h
  rwa [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
theorem exists_continuous_padicInt_of_compatible {X : Type} [TopologicalSpace X] (c : ∀ k, X → ZMod (p ^ k)) (l : ∀ k, IsLocallyConstant (c k)) (h : ∀ k x, ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k)) (c (k + 1) x) = c k x) :
    ∃ Φ : X → ℤ_[p], Continuous Φ ∧ ∀ k x, toZModPow k (Φ x) = c k x := by
  have d : ∀ x i, (p : ℤ) ^ i ∣ (c (i + 1) x).cast - (c i x).cast := fun x i => by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_cast, ZMod.intCast_cast, ZMod.cast_id, ← h]; rfl
  obtain ⟨Φ, e⟩ : ∃ Φ : X → ℤ_[p], ∀ k x, toZModPow k (Φ x) = c k x := ⟨fun x => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (d x)), fun k x => (toZModPow_ofIntSeq_of_pow_dvd_sub _ p (d x) k).trans ((ZMod.intCast_cast _).trans (ZMod.cast_id _ _))⟩
  refine ⟨Φ, continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff'.2 fun ε h => ?_, e⟩
  obtain ⟨k, u⟩ := exists_pow_neg_lt p h
  filter_upwards [(l k).eventually_eq x] with y v
  refine lt_of_le_of_lt ?_ u
  rw [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker, map_sub, e, e, v, sub_self]
theorem exists_shift_cocycle_with_values {P I : Type} [Group P] [TopologicalSpace P] {O : Subgroup P} {x : I → P} (fe : IsFreeProPOn p O x) {ψ : P → ℤ_[p]} (c : ContinuousOn ψ O) (a : ∀ y ∈ O, ∀ z ∈ O, ψ (y * z) = ψ y + ψ z) (M : ℕ) (v : I → ℤ_[p]) :
    ∃ Φ : P → ZMod (p ^ M) → ℤ_[p], (∀ i, ContinuousOn (Φ · i) O) ∧ (∀ y ∈ O, ∀ z ∈ O, ∀ i, Φ (y * z) i = Φ y i + Φ z (i - toZModPow M (ψ y))) ∧ ∀ j i, Φ (x j) i = if i = 0 then v j else 0 := by
  classical
  have fi : ∀ k, Finite (CochainSemidirectProduct (ZMod (p ^ M)) (ZMod (p ^ k))) := fun k => .of_equiv _ CochainSemidirectProduct.e.symm
  have pg : ∀ k, IsPGroup p (CochainSemidirectProduct (ZMod (p ^ M)) (ZMod (p ^ k))) := fun k => .of_card (n := k * p ^ M + M) (by simp [Nat.card_congr CochainSemidirectProduct.e, pow_add, pow_mul])
  choose t h un using fun k => fe.2 _ (pg k) fun j => ⟨fun i => toZModPow k (if i = 0 then v j else 0), toZModPow M (ψ (x j))⟩
  have s : ∀ k y, (t k y).s = toZModPow M (ψ y) := fun k => DFunLike.congr_fun ((fe.2 (Multiplicative (ZMod (p ^ M))) (.of_card (n := M) (by simp)) fun j => ofAdd (toZModPow M (ψ (x j)))).unique (y₁ := CochainSemidirectProduct.pr.comp (t k))
    (y₂ := MonoidHom.mk' (fun y => ofAdd (toZModPow M (ψ y))) fun y z => by rw [Subgroup.coe_mul, a _ y.2 _ z.2, map_add, ofAdd_add])
    ⟨(h k).1.comp CochainSemidirectProduct.pr, fun j y e => congrArg CochainSemidirectProduct.pr ((h k).2 j y e)⟩ ⟨((isLocallyConstant_toZModPow₅ M).comp_continuous c.domRestrict).comp ofAdd, fun j y e => congrArg (fun z => ofAdd (toZModPow M (ψ z))) e⟩)
  choose Φ b e using fun i => exists_continuous_padicInt_of_compatible (fun k y => (t k y).f i) (fun k => (h k).1.comp (·.f i)) fun k y => by
    rw [← un k ((CochainSemidirectProduct.map (ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k))).toAddMonoidHom).comp (t (k + 1))) ⟨(h _).1.comp (CochainSemidirectProduct.map _), fun j y e => by
      rw [MonoidHom.comp_apply, (h _).2 j y e]
      exact CochainSemidirectProduct.ext (funext fun i => cast_toZModPow _ _ k.le_succ _) rfl⟩]
    rfl
  refine ⟨fun y i => if m : y ∈ O then Φ i ⟨y, m⟩ else 0, fun i => continuousOn_iff_continuous_domRestrict.2 ((b i).congr fun y => (dif_pos (t := fun m => Φ i ⟨y, m⟩) y.2).symm), fun y m z n i => ?_, fun j i => ?_⟩
  · simp only [dif_pos m, dif_pos n, dif_pos (mul_mem m n)]
    refine ext_of_toZModPow.1 fun k => ?_
    rw [map_add, e, e, e, ← s k ⟨y, m⟩]
    exact congrArg (·.f i) ((t k).map_mul ⟨y, m⟩ ⟨z, n⟩)
  · simp only [dif_pos (fe.1 j)]
    exact ext_of_toZModPow.1 fun k => by rw [e, (h k).2 j _ rfl]
theorem pow_dvd_eval_one_of_primitiveRoots_vanish {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (ι : ℤ_[p] →+* K) (i : Function.Injective ι) (Q : ℤ_[p][X]) (m j : ℕ)
    (h : ∀ n, m ≤ n → n ≤ m + j → ∀ θ, IsPrimitiveRoot θ (p ^ n) → Q.eval₂ ι θ = 0) : (p : ℤ_[p]) ^ j ∣ Q.eval 1 := by
  classical
  have pp : p.Prime := Fact.out
  have mo := fun n => monic_X_pow_sub_C (1 : ℤ_[p]) (pow_ne_zero n pp.ne_zero)
  obtain rfl | q := eq_or_ne Q 0
  · simp
  have n0 := (Polynomial.map_ne_zero_iff i).2 (mul_ne_zero q (mo m).ne_zero)
  have := (map_dvd_map ι i (mo (m + j))).1 ((IsAlgClosed.splits _).dvd_of_roots_le_roots ((mo _).map ι).ne_zero ((Multiset.le_iff_subset (nodup_roots (by
    simpa using separable_X_pow_sub_C (1 : K) (n := p ^ (m + j)) (by simp [pp.ne_zero]) one_ne_zero))).2 fun θ u => (mem_roots n0).2 (by
      have u : θ ^ p ^ (m + j) = 1 := by simpa [sub_eq_zero] using (isRoot_of_mem_roots u).eq_zero
      obtain ⟨n, l, e⟩ := (Nat.dvd_prime_pow pp).1 (orderOf_dvd_of_pow_eq_one u)
      rw [IsRoot, eval_map, eval₂_mul]
      obtain w | w := le_total m n
      · rw [h n w l θ (e ▸ .orderOf θ), zero_mul]
      · simp [orderOf_dvd_iff_pow_eq_one.1 (e ▸ pow_dvd_pow p w)])))
  rw [pow_add, pow_mul, C_1, ← geom_sum_mul, mul_dvd_mul_iff_right (C_1 (R := ℤ_[p]) ▸ (mo m).ne_zero)] at this
  simpa [eval_finsetSum] using eval_dvd (x := 1) this
theorem pow_toZModPow_val_eq_pow_appr {K : Type} [Monoid K] {θ : K} {m M : ℕ} (h : θ ^ p ^ m = 1) (l : m ≤ M) (t : ℤ_[p]) : θ ^ (toZModPow M t).val = θ ^ t.appr m := by
  obtain ⟨c, e⟩ := dvd_appr_sub_appr t m M l
  rw [show (toZModPow M t).val = t.appr M from ZMod.val_cast_of_lt (appr_lt _ _), Nat.eq_add_of_sub_eq (appr_mono t l) e, pow_add, pow_mul, h, one_pow, one_mul]
theorem primitiveRoot_pow_appr_eq_one_iff₃ {K : Type} [CommMonoid K] {θ : K} {m : ℕ} (h : IsPrimitiveRoot θ (p ^ m)) (t : ℤ_[p]) : θ ^ t.appr m = 1 ↔ (p : ℤ_[p]) ^ m ∣ t := by
  rw [h.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, ← Ideal.mem_span_singleton, ← ker_toZModPow]; rfl
end ProPGrothendieck.AbsoluteGenusZero
