import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.TameKernelMaps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Multiplicative
theorem mem_of_pow_coprime_mem {E : Type} [Group E] {V : Subgroup E} {x : E} {l n : ℕ} (e : x ^ l = 1) (c : n.Coprime l) (h : x ^ n ∈ V) : x ∈ V := by
  obtain ⟨m, u⟩ := exists_pow_eq_self_of_coprime (c.coprime_dvd_right (orderOf_dvd_of_pow_eq_one e))
  exact u ▸ V.pow_mem h m
theorem sc_op {E : Type} [Group E] [TopologicalSpace E] {K : Subgroup E} {x : E} {l p : ℕ} (e : x ^ l = 1) (c : p.Coprime l) (h : x ∈ K) : x ∈ ProPResidual₃ p K :=
  ⟨⟨x, h⟩, Subgroup.mem_sInf.2 fun V ⟨_, _, a, i⟩ => mem_of_pow_coprime_mem (Subtype.ext e) (c.pow_left a) (i ▸ V.pow_index_mem _), rfl⟩
variable {p : ℕ} [hp : Fact p.Prime]
theorem padicInt_eq_of_pow_prime_eq {l : ℕ} (hl : l.Prime) (hd : ¬ l ∣ p * (p - 1)) {a b : ℤ_[p]} (b0 : b ≠ 0) (e : a ^ l = b ^ l) : a = b := by
  obtain ⟨r, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hl.ne_zero).1 (e ▸ dvd_rfl : b ^ l ∣ a ^ l)
  rw [mul_pow, mul_eq_left₀ (pow_ne_zero _ b0)] at e
  have u : PadicInt.toZMod r ^ l = 1 := by rw [← map_pow, e, map_one]
  have v := pow_gcd_eq_one.2 ⟨u, ZMod.pow_card_sub_one_eq_one (ne_zero_pow hl.ne_zero (u ▸ one_ne_zero))⟩
  rw [hl.coprime_iff_not_dvd.2 fun d => hd (d.mul_left _), pow_one] at v
  have s := geom_sum_mul r l
  rw [e, sub_self, mul_eq_zero, sub_eq_zero] at s
  refine (s.resolve_left fun s => hd (Dvd.dvd.mul_right ?_ _)) ▸ mul_one b
  have := congrArg PadicInt.toZMod s
  simp only [map_sum, map_pow, v, one_pow, Finset.sum_const, Finset.card_range, nsmul_one, map_zero, ZMod.natCast_eq_zero_iff] at this
  exact ((Nat.prime_dvd_prime_iff_eq hp.out hl).1 this).symm.dvd
theorem sc_lat {l : ℕ} [NeZero l] (hl : l.Prime) (hd : ¬ l ∣ p * (p - 1)) (M : Submodule ℤ_[p] (ZMod l → ℤ_[p])) (sh : ∀ v ∈ M, (fun c => v (c - 1)) ∈ M) (s0 : ∀ v ∈ M, ∑ c, v c = 0)
    {t : ℤ_[p]} (k : ∀ v ∈ M, v 0 + t * v (0 - 1) = 0 → v (0 - 1) = 0) : ∀ v ∈ M, ∀ c, v c = 0 := by
  have sn : ∀ v ∈ M, ∀ n : ℕ, (fun c => v (c - n)) ∈ M := fun v m n => by
    induction n with
    | zero => simpa using m
    | succ n i => simpa [sub_sub, add_comm] using sh _ i
  have z : ∀ u ∈ M, u 0 = 0 := fun u m => by
    by_contra u0
    have a : ∀ v ∈ M, u 0 * v (0 - 1) = u (0 - 1) * v 0 := fun v o => by
      have := k _ (M.sub_mem (M.smul_mem (u 0 + t * u (0 - 1)) o) (M.smul_mem (v 0 + t * v (0 - 1)) m)) (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linear_combination this
    have b : ∀ n : ℕ, u 0 ^ n * u (0 - n) = u (0 - 1) ^ n * u 0 := fun n => by
      induction n with
      | zero => simp
      | succ n i =>
        have := a _ (sn u m n)
        rw [show ((0 : ZMod l) - (n + 1 : ℕ)) = 0 - 1 - n by push_cast; ring]
        linear_combination u 0 ^ n * this + u (0 - 1) * i
    have c := b l
    rw [ZMod.natCast_self, sub_zero] at c
    have d := padicInt_eq_of_pow_prime_eq hl hd u0 (mul_right_cancel₀ u0 c).symm
    have e : ∀ c, u c = u 0 := fun c => by
      have := b (-c).val
      rw [d, ZMod.natCast_zmod_val, zero_sub, neg_neg] at this
      exact mul_left_cancel₀ (pow_ne_zero _ u0) this
    have := s0 u m
    rw [Finset.sum_congr rfl fun c _ => e c] at this
    simp [u0, hl.ne_zero] at this
  intro v m c
  simpa using z _ (sn v m (-c).val)
theorem sc_of (l1 : L1) (l4 : L4) (bu : BU) (_ : TM) (l3 : L3) (s1 : S1) (s2 : S2) (s4 : S4) : ScalingAutomorphismsExist := by
  intro p hp G hG U hU oU nU
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  have uG := hU.trans inf_le_left
  have nV : (U.subgroupOf G).Normal := ⟨fun x h g => (Subgroup.mem_normalizer_iff.1 (nU g.2) _).1 h⟩
  have := Subgroup.quotient_finite_of_isOpen (U.subgroupOf G) (oU.preimage continuous_subtype_val)
  have i0 : (U.subgroupOf G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨l, ll, hl⟩ := Nat.exists_infinite_primes ((U.subgroupOf G).index + p + 1)
  have : NeZero l := ⟨hl.ne_zero⟩
  have p2 := hp.out.two_le
  have nd : ∀ n ≠ 0, n < l → ¬ l ∣ n := fun n a b => Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero a) b
  have hd : ¬ l ∣ p * (p - 1) := fun d => (hl.dvd_mul.1 d).elim (nd _ (by omega) (by omega)) (nd _ (by omega) (by omega))
  obtain ⟨φ, -, h3⟩ := l3 p G hG
  obtain ⟨θ, lθ, θ1, -⟩ := h3 l hl.ne_zero
  have o1 : (ofAdd 1 : Multiplicative (ZMod l)) ^ l = 1 := toAdd.injective (by simp)
  obtain ⟨w, wO, w1⟩ : ∃ w : G, w.1 ∈ ProPResidual₃ p U ∧ θ w = ofAdd 1 := by
    have b := (bu p U ⊤ isClosed_univ).2.2.2.2.2.2
    have m : ofAdd 1 ∈ (⊤ : Subgroup U).map (θ.comp (Subgroup.inclusion uG)) :=
      mem_of_pow_coprime_mem o1 (hl.coprime_iff_not_dvd.2 (nd _ i0 (by omega))).symm ⟨⟨_, (U.subgroupOf G).pow_index_mem φ⟩, trivial, θ1 ▸ map_pow θ φ _⟩
    obtain ⟨x, a, e⟩ := (b _ _ (lθ.continuous.comp (continuous_subtype_val.subtype_mk _))).1.ge (sc_op o1 (hl.coprime_iff_not_dvd.2 (nd p (by omega) (by omega))).symm m)
    have c := (b _ U.subtype continuous_subtype_val).1
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype] at c
    exact ⟨_, c.le ⟨x, a, rfl⟩, e⟩
  obtain ⟨κ0, c0⟩ := s1 p G hG l θ hl.ne_one lθ fun c => ⟨φ ^ c.toAdd.val, by rw [map_pow, θ1]; exact toAdd.injective (by simp)⟩
  obtain ⟨κ, cy, -, on⟩ := s2 p G hG U hU oU nU l θ κ0 w hl hd lθ wO w1 c0
  obtain ⟨e, h4⟩ := s4 p G hG U hU oU nU l θ κ w hl hd lθ wO w1 cy on
  choose β hβ using h4
  obtain ⟨-, nN, -, cN, kW, tN, -, -, M, hM, -, sh⟩ := exists_closed_lattice_stable_twisted_shift l1 l4 bu hG hU oU nU hl hd lθ cy _ rfl
  have wN : ∀ n ∈ (WildInertia₂ p ⊓ ProPResidual₃ p U).subgroupOf G, n.1 ∈ ProPResidual₃ p U := fun _ m => m.2
  generalize (WildInertia₂ p ⊓ ProPResidual₃ p U).subgroupOf G = N at *
  have ad := fun x (m : x ∈ N) => s2_add cy (kW (wN x m)) (tN m)
  let H : Subgroup G :=
    { carrier := {n | n ∈ N ∧ κ n 0 = 0}
      mul_mem' := fun a b => ⟨N.mul_mem a.1 b.1, by rw [ad _ a.1, Pi.add_apply, a.2, b.2, add_zero]⟩
      one_mem' := ⟨N.one_mem, congrFun (s2_one cy) 0⟩
      inv_mem' := fun {x} a => ⟨N.inv_mem a.1, by simpa [s2_one cy, a.2] using (congrFun (ad x a.1 x⁻¹) 0).symm⟩ }
  have mH : ∀ j g, g ∈ H.comap (β j : G →* G) ↔ g ∈ N ∧ κ g 0 + p ^ e * j * κ g (0 - 1) = 0 := fun j g =>
    and_congr (by simpa using (N.mul_mem_cancel_left (hβ j g).1 (y := g))) (by rw [← (hβ j g).2]; rfl)
  have cj : ∀ j, ∀ g ∈ θ.ker, ∀ x ∈ H.comap (β j : G →* G), g * x * g⁻¹ ∈ H.comap (β j : G →* G) := fun j g (o : θ g = 1) x m => by
    rw [mH] at m ⊢
    have a := nN.conj_mem x m.1 g
    have b := cocycle_conj_eq_cyclotomicCharacter_mul cy g x (kW (wN _ a)) (tN m.1)
    refine ⟨a, ?_⟩
    rw [b, b, o, toAdd_one, sub_zero, sub_zero]
    linear_combination ch g.1 * m.2
  refine ⟨β, H, θ.ker, cN.inter (isClosed_eq ((continuous_apply 0).comp cy.1) continuous_const), lθ.isOpen_fiber 1, fun j => ⟨fun g => wN _ (hβ j g).1, fun g o =>
    Subgroup.mem_normalizer_iff.2 fun x => ⟨cj j g o x, fun m => by simpa [mul_assoc] using cj j _ (inv_mem o) _ m⟩⟩, fun j j' (q : _ = _) => by_contra fun ne => ?_⟩
  have mM : ∀ v ∈ M, ∃ n ∈ N, κ n = v := fun v m => hM.le m
  obtain ⟨g, c, nz⟩ := cy.2.2.2 0
  obtain ⟨n, m, en⟩ := on g
  refine nz (Eq.trans (b := 0) ?_ (by simp))
  rw [en]
  refine (sc_lat hl hd M (t := p ^ e * j) (fun v o => by simpa [mem_cyclotomicCharacterKernel_iff.1 (kW wO), w1] using sh w v o) (fun v o => ?_) (fun v o z => ?_) _ (hM.ge ⟨n, m, rfl⟩) c)
  · obtain ⟨x, -, rfl⟩ := mM v o
    exact cy.2.1 x
  · obtain ⟨x, a, rfl⟩ := mM v o
    have := ((mH j' x).1 (q.le ((mH j x).2 ⟨a, z⟩))).2
    have f : (p : ℤ_[p]) ^ e * (j - j') * κ x (0 - 1) = 0 := by linear_combination z - this
    exact (mul_eq_zero.1 f).resolve_left (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) (sub_ne_zero.2 ne))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
