import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.CommutatorPairing

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Multiplicative
section
variable {p : ℕ} [Fact p.Prime]
theorem s3_v1 (z : (Qb p)ˣ) (g : G0 p) (e : g • z = z) : g z.1 = z.1 := congrArg Units.val e
theorem s3_v2 {z : (Qb p)ˣ} {n : ℕ} (e : z ^ n = 1) : z.1 ^ n = 1 := congrArg Units.val e
theorem s3_v3 (g : G0 p) {z : (Qb p)ˣ} {n : ℕ} (e : z ^ p ^ n = 1) : g • z = z ^ (PadicInt.toZModPow n (ch g)).val := Units.ext (apply_eq_pow_cyclotomicCharacter g (s3_v2 e))
end
set_option maxHeartbeats 400000 in
theorem s3_of (l1 : L1) (l4 : L4) (bu : BU) (tm : TM) (l2 : L2) : S3 := by
  intro p hp G hG U₀ hU oU nU l _ θ κ w hl hd lθ hw tw h
  obtain ⟨nW, nN, cO, cN, kW, tN, -, co, M, hM, -, -⟩ := exists_closed_lattice_stable_twisted_shift l1 l4 bu hG hU oU nU hl hd lθ h _ rfl
  have tm := @eq_one_of_trivial_on_wildInertia p _ G U₀ l _ θ tm hG oU cO lθ (Qb p)ˣ _
  have hN : ∀ n, n ∈ (WildInertia₂ p ⊓ ProPResidual₃ p U₀).subgroupOf G ↔ n.1 ∈ WildInertia₂ p ∧ n ∈ (ProPResidual₃ p U₀).subgroupOf G := fun n => Iff.rfl
  have kW : ∀ x ∈ (ProPResidual₃ p U₀).subgroupOf G, x.1 ∈ CyclotomicCharacterKernel p := fun x m => kW m
  replace hw : w ∈ (ProPResidual₃ p U₀).subgroupOf G := hw
  generalize (WildInertia₂ p ⊓ ProPResidual₃ p U₀).subgroupOf G = N at *
  generalize (ProPResidual₃ p U₀).subgroupOf G = W at *
  obtain ⟨c, hc⟩ := inertia_fixed_primePower_roots_bounded l2 p (θ.ker.map G.subtype) (hG.isOpenMap_subtype_val _ (lθ.isOpen_fiber 1))
  obtain ⟨nI, cI⟩ := (l1 p).2.2.2.2 (WildInertia₂ p) (by simp)
  obtain ⟨cK, nK⟩ := (bu p _ (G ⊓ WildInertia₂ p) ((G.isClosed_of_isOpen hG).inter cI)).1 p
  have nK : ((CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G).Normal := ⟨fun x h g => (Subgroup.mem_normalizer_iff.1 (nK (Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer g.2, by simp [Subgroup.normalizer_eq_top]⟩)) _).1 h⟩
  have kN : ∀ n ∈ N, n.1 ∈ CyclotomicCharacterKernel p := fun n m => kW n ((hN n).1 m).2
  let k : N →* Multiplicative (ZMod l → ℤ_[p]) := MonoidHom.mk' (fun x => ofAdd (κ x)) fun x y => s2_add h (kN x x.2) (tN x.2) y
  have cj := fun g x (m : x ∈ N) => cocycle_conj_eq_cyclotomicCharacter_mul h g x (kN _ (nN.conj_mem x m g)) (tN m)
  have pc := fun x : N => pow_and_commutator_mem_characterKernelMod (p := p) (H := G ⊓ WildInertia₂ p) ⟨x.1.2, ((hN _).1 x.2).1⟩
  refine ⟨c + 1 + 1, by omega, fun T U f mU mT hf => ?_⟩
  let V := ((CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G).subgroupOf N
  have mT' : ∀ t, t ∈ T ↔ t ∈ N ∧ t.1 ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) ∧ κ t = 0 := fun t => by
    rw [mT, mU]; exact ⟨fun a => ⟨a.1.1, a.1.2.1, a.2⟩, fun a => ⟨⟨a.1, a.2.1, 1, N.one_mem, by simp [a.2.2, s2_one h]⟩, a.2.2⟩⟩
  have dT : ∀ a ∈ V, k a = 1 → a.1 ∈ T := fun a m e => (mT' _).2 ⟨a.2, m, e⟩
  have nU : U.Normal := ⟨fun u a g => let ⟨a, b, n, m, c⟩ := (mU u).1 a; (mU _).2 ⟨nN.conj_mem _ a g, nK.conj_mem _ b g, _, nN.conj_mem _ m g, funext fun i => by simp [cj g _ a, cj g _ m, c, mul_left_comm]⟩⟩
  have nT : T.Normal := ⟨fun t a g => (mT _).2 ⟨nU.conj_mem _ ((mT t).1 a).1 g, funext fun c => by simp [cj g t ((mT' t).1 a).1, ((mT t).1 a).2]⟩⟩
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  have cT : IsClosed (T : Set G) := Set.ext mT' ▸ cN.inter ((cK.preimage continuous_subtype_val).inter (isClosed_eq h.1 continuous_const))
  obtain ⟨n, hn⟩ := o3_tor (p := p) cT.isCompact (by
    have := ((bu p G T cT).2.2.2.2.2.2 _ G.subtype continuous_subtype_val).1
    refine (Subgroup.map_eq_bot_iff_of_injective _ G.subtype_injective).1 (eq_bot_iff.2 (this ▸ l4 p ▸ ((bu p _ _ cI).2.2.2.2.1 _ ?_).1))
    rintro _ ⟨t, h, rfl⟩
    exact ((hN _).1 ((mT' t).1 h).1).1) (o3_hom hf) hf.1
  have hn : ∀ t ∈ T, f t ^ p ^ (n + 1) = 1 := fun t m => by rw [pow_succ, pow_mul, show f t ^ p ^ n = 1 from hn ⟨t, m⟩, one_pow]
  have fx : ∀ x ∈ W, ∀ t ∈ T, x • f t = f t := fun x a t b => smul_eq_of_mem_cyclotomicCharacterKernel (kW x a) (hn t b)
  have cm : ∀ a ∈ N, ∀ b ∈ N, a * b * a⁻¹ * b⁻¹ ∈ T := fun a u b v => by
    have := dT (⟨a, u⟩ * ⟨b, v⟩ * ⟨a, u⟩⁻¹ * ⟨b, v⟩⁻¹) (by
      simp only [V, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]; exact (pc ⟨a, u⟩).2 b.1 ⟨b.2, ((hN _).1 v).1⟩) (by rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel])
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using this
  obtain ⟨B, B1, B2⟩ := s3_pair hf N (fun x a => fx x ((hN _).1 a).2) cm
  have B3 : ∀ x, ∀ a ∈ V, ∀ b ∈ V, k a = k b → B x a = B x b := fun x a u b v e => B2 x a b (dT (a⁻¹ * b) (V.mul_mem (V.inv_mem u) v) (by rw [map_mul, map_inv, e, inv_mul_cancel]))
  have pV : ∀ (x : N) i, x ^ p ^ (i + 1) ∈ V := fun x i => by rw [pow_succ, pow_mul]; exact (pc (x ^ p ^ i)).1
  have tB : ∀ a b, B a b ^ p ^ (n + 1) = 1 := fun a b => by rw [(B1 a b).1]; exact hn _ (cm _ a.2 _ b.2)
  have B4 : ∀ a ∈ V, ∀ b ∈ V, B a b ^ p ^ c = 1 := fun a u b v => Units.ext (hc (B a b).1 (n + 1) (by
    rintro _ ⟨⟨g, tg, rfl⟩, -⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.ker_toZModPow (p := p) (n + 1) ▸ (show ch g.1 - (PadicInt.toZModPow (n + 1) (ch g.1)).val ∈ RingHom.ker (PadicInt.toZModPow (n + 1)) by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]))
    have sp : ∀ z : (Qb p)ˣ, z ^ p ^ (n + 1) = 1 → g • z = z ^ (PadicInt.toZModPow (n + 1) (ch g.1)).val := fun z e => s3_v3 g.1 e
    generalize (PadicInt.toZModPow (n + 1) (ch g.1)).val = m at hy sp
    have r : ∀ x, ∀ a ∈ V, B x ⟨_, nN.conj_mem _ a.2 g⟩ = B x a ^ m := fun x a u => by
      obtain ⟨d, md, e⟩ := hM.le (M.smul_mem y (hM.ge ⟨a, a.2, rfl⟩))
      rw [B3 x _ (nK.conj_mem _ u g) (a ^ m * ⟨d, md⟩ ^ p ^ (n + 1)) (V.mul_mem (V.pow_mem u m) (pV _ _)), map_mul, map_pow, map_pow, tB, mul_one]
      rw [map_mul, map_pow, map_pow]
      refine funext fun i => (cj g _ a.2 i).trans ?_
      change _ = m • κ a i + p ^ (n + 1) • κ d i
      rw [show θ g = 1 from tg, e]
      simp only [toAdd_one, sub_zero, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
      linear_combination κ a i * hy
    have : g • B a b = g • g • B a b := by
      have e1 : B ⟨_, nN.conj_mem _ a.2 g⟩ ⟨_, nN.conj_mem _ b.2 g⟩ = g • B a b := by
        rw [(B1 _ _).1, (B1 _ _).1, ← (hf.2 _ (cm _ a.2 _ b.2)).2]; congr 1; group
      rw [r _ b v, (B1 _ b).2, r b a u, ← inv_pow, ← (B1 a b).2, ← sp _ (tB a b)] at e1
      rw [sp (g • B a b) (by rw [← smul_pow', tB, smul_one]), e1]
    exact s3_v1 _ g.1 (smul_left_cancel g this).symm) (s3_v2 (tB a b)))
  obtain ⟨m, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Nat.Coprime.pow_right (n + 1) co) (Nat.one_lt_pow n.succ_ne_zero hp.out.one_lt)
  refine s3_avg hf (W ⊓ θ.ker) (fun u a => ⟨((hN _).1 ((mU u).1 a).1).2, tN ((mU u).1 a).1⟩) w (fx w hw) (fun g i => ⟨W.mul_mem (W.inv_mem (W.pow_mem hw i)) (nW.conj_mem _ (W.pow_mem hw i) g), by simp⟩)
    (fun x a u b => ?_) l m (fun u a => ?_) fun t a => by rw [← pow_mul, pow_eq_pow_mod _ (hn t a), e.2, pow_one]
  · obtain ⟨b1, b2, d, b3, b4⟩ := (mU u).1 b
    have mm : ∀ x ∈ W ⊓ θ.ker, x * u * x⁻¹ * u⁻¹ ∈ T := fun x a => by
     simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using dT (⟨_, nN.conj_mem _ b1 x⟩ * ⟨u, b1⟩⁻¹) (V.mul_mem (nK.conj_mem _ b2 x) (V.inv_mem b2)) (by
      rw [map_mul, map_inv, mul_inv_eq_one]; exact funext fun i => (cj x _ b1 i).trans (by rw [mem_cyclotomicCharacterKernel_iff.1 (kW x a.1), show θ x = 1 from a.2]; simp [k]; rfl))
    refine ⟨mm x a, tm (MonoidHom.mk' (fun x => f (x * u * x.1⁻¹ * u⁻¹)) fun x y => by rw [Subgroup.coe_mul, s3_l hf (mm _ x.2) (mm _ y.2), fx _ x.2.1 _ (mm _ y.2), mul_comm])
      (o3_lc hf (by fun_prop) fun x : ↥(W ⊓ θ.ker) => mm _ x.2) (fun x => ⟨_, hn _ (mm _ x.2)⟩) (fun y i => ?_) ⟨x, a⟩⟩
    have my := (hN _).2 ⟨i, y.2.1⟩
    have := B4 _ (pV ⟨_, my⟩ 0) _ (pV ⟨d, b3⟩ 0)
    rw [map_pow, map_pow, MonoidHom.pow_apply, ← pow_mul, ← pow_mul, ← map_pow, ← pow_add, ← pow_add, show 0 + 1 + (0 + 1 + c) = c + 1 + 1 by ring] at this
    exact (B1 ⟨_, my⟩ ⟨u, b1⟩).1.symm.trans ((B3 _ _ b2 _ (pV _ _) (b4.trans (map_pow k ⟨d, b3⟩ _).symm)).trans this)
  · have : ∀ j, s3_P w j u ∈ U ∧ ∀ i, κ (s3_P w j u) i = ∑ x ∈ Finset.range j, κ u (i - x) := fun j => by
      induction j with
      | zero => simp [s3_P, s2_one h]
      | succ j ih => exact ⟨U.mul_mem ih.1 (nU.conj_mem _ a _), fun i => by
          rw [s3_P, s2_add h (kN _ ((mU _).1 ih.1).1) (tN ((mU _).1 ih.1).1), Pi.add_apply, ih.2, cj _ _ ((mU _).1 a).1, mem_cyclotomicCharacterKernel_iff.1 (kW _ (W.pow_mem hw j)), Finset.sum_range_succ]; simp [tw]⟩
    refine (mT _).2 ⟨(this l).1, funext fun i => ((this l).2 i).trans (Eq.trans ?_ (((Equiv.subLeft i).sum_comp (κ u)).trans (h.2.1 u)))⟩
    exact Finset.sum_nbij' Nat.cast ZMod.val (by simp) (fun a _ => Finset.mem_range.2 (ZMod.val_lt a)) (fun a m => ZMod.val_cast_of_lt (Finset.mem_range.1 m)) (by simp) (by simp)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
