import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.Heis

namespace AbsoluteGrothendieck.CrossedProductTowers.LN
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isCompatibleRootsOfUnity_eps₃ : isCompatibleRootsOfUnity p (eps p) := Classical.epsilon_spec (AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.exists_isCompatibleRootsOfUnity (p := p) (CC := ℂ_[p]))

theorem eps_pow_prime_pow₂ (n : ℕ) : eps p n ^ p ^ n = 1 := by
  induction n with
  | zero => simpa using (isCompatibleRootsOfUnity_eps₃ p).1
  | succ n ih => rw [pow_succ', pow_mul, (isCompatibleRootsOfUnity_eps₃ p).2.2, ih]

theorem algebraMap_algClosureRootOfUnity (n : ℕ) : algebraMap (Qb p) ℂ_[p] (algClosureRootOfUnity p n) = eps p n := by
  obtain ⟨a, ha, -⟩ := exists_padicAlgCl_coe_eq_of_pow_prime_pow_eq_one n (eps p n) (eps_pow_prime_pow₂ p n)
  exact Classical.epsilon_spec (p := fun a : Qb p => algebraMap (Qb p) ℂ_[p] a = eps p n) ⟨a, ha⟩

theorem algClosureRootOfUnity_succ (n : ℕ) : algClosureRootOfUnity p (n + 1) ^ p = algClosureRootOfUnity p n :=
  (algebraMap (Qb p) ℂ_[p]).injective (by rw [map_pow, algebraMap_algClosureRootOfUnity, algebraMap_algClosureRootOfUnity, (isCompatibleRootsOfUnity_eps₃ p).2.2])

theorem algClosureRootOfUnity_prim (n : ℕ) : IsPrimitiveRoot (algClosureRootOfUnity p n) (p ^ n) := by
  have hp : p.Prime := Fact.out
  have h1 : ∀ n, algClosureRootOfUnity p n ^ p ^ n = 1 := fun n =>
    (algebraMap (Qb p) ℂ_[p]).injective (by rw [map_pow, algebraMap_algClosureRootOfUnity, eps_pow_prime_pow₂, map_one])
  cases n with
  | zero =>
    have := h1 0
    rw [pow_zero, pow_one] at this
    rw [this, pow_zero]
    exact IsPrimitiveRoot.one
  | succ n =>
    have h2 : ¬ algClosureRootOfUnity p (n + 1) ^ p ^ n = 1 := by
      have := compatible_roots_pow_pow p (algClosureRootOfUnity p) (algClosureRootOfUnity_succ p) 1 n
      rw [add_comm] at this
      rw [this]
      intro h
      exact (isCompatibleRootsOfUnity_eps₃ p).2.1 (by rw [← algebraMap_algClosureRootOfUnity, h, map_one])
    rw [← orderOf_eq_prime_pow h2 (h1 _)]
    exact IsPrimitiveRoot.orderOf _

def rootOfUnityPadicPow₂ (u : ℤ_[p]) (n : ℕ) : Qb p := algClosureRootOfUnity p n ^ (PadicInt.toZModPow n u).val

theorem algClosureRootOfUnity_pow_val_natCast (n a : ℕ) : algClosureRootOfUnity p n ^ ((a : ZMod (p ^ n))).val = algClosureRootOfUnity p n ^ a := by
  rw [ZMod.val_natCast, (algClosureRootOfUnity_prim p n).eq_orderOf, pow_mod_orderOf]

theorem rootOfUnityPadicPow_primitive_compatible (u : ℤ_[p]ˣ) (n : ℕ) : IsPrimitiveRoot (rootOfUnityPadicPow₂ p u n) (p ^ n) ∧ rootOfUnityPadicPow₂ p u (n + 1) ^ p = rootOfUnityPadicPow₂ p u n := by
  have hp : p.Prime := Fact.out
  haveI : ∀ n, NeZero (p ^ n) := fun n => ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨(algClosureRootOfUnity_prim p n).pow_of_coprime _ ?_, ?_⟩
  · exact ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow n).toMonoidHom u)
  · unfold rootOfUnityPadicPow₂
    rw [← pow_mul, mul_comm, pow_mul, algClosureRootOfUnity_succ, ← algClosureRootOfUnity_pow_val_natCast, ZMod.natCast_val,
      PadicInt.cast_toZModPow n (n + 1) n.le_succ]

variable {p}
variable {X : Ctx p} {A : Arith X} (T : Pre0 A)

def lnA (hE : T.E = ⊤) : X.F →* RingAut T.KK :=
  T.act.comp (SemidirectProduct.inl.codRestrict T.E fun _ => hE ▸ Subgroup.mem_top _)

theorem mem_geometricSubgroup_of_eq_top (hE : T.E = ⊤) (d : X.F) : d ∈ T.D := show _ ∈ T.E from hE ▸ Subgroup.mem_top _

theorem action_eq_lineAction (hE : T.E = ⊤) (d : X.F) (z : T.KK) : T.a d z = lnA T hE d z := dif_pos (mem_geometricSubgroup_of_eq_top T hE d)

theorem eq_of_lineAction_eq (hE : T.E = ⊤) {d d' : X.F} (h : ∀ z, lnA T hE d z = lnA T hE d' z) : d = d' :=
  SemidirectProduct.inl_injective (congrArg Subtype.val (T.faith (RingEquiv.ext h)))

theorem lineAction_algebraMap (hE : T.E = ⊤) (d : X.F) (s : Qb p) :
    lnA T hE d (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := T.semi _ s

theorem exists_isOpen_lineAction_fixed (hE : T.E = ⊤) (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ N, lnA T hE d z = z := by
  obtain ⟨N, U, h1, -, h3⟩ := T.cont z
  exact ⟨N, h1, fun d hd => h3 _ hd U.one_mem⟩

theorem lineAction_padic_pow_root (hE : T.E = ⊤) {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) {s : T.KK} {k : ℕ} (h u : ℤ_[p])
    (hs : lnA T hE (e (Multiplicative.ofAdd h)) s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p k) * s) :
    lnA T hE (e (Multiplicative.ofAdd (h * u))) s = algebraMap (Qb p) T.KK (rootOfUnityPadicPow₂ p u k) * s := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, hN, hfix⟩ := exists_isOpen_lineAction_fixed T hE s
  have hpow : ∀ a : ℕ, lnA T hE (e (Multiplicative.ofAdd (h * a))) s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p k ^ a) * s := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm, ofAdd_add, map_mul, map_mul]
      show lnA T hE _ (lnA T hE _ s) = _
      rw [ih, map_mul, lineAction_algebraMap, hs, ← mul_assoc, ← map_mul, pow_succ]
  have hc : Continuous fun v : ℤ_[p] => e (Multiplicative.ofAdd (h * (v - u))) :=
    he.comp (continuous_ofAdd.comp (by fun_prop))
  have ho : IsOpen ({v : ℤ_[p] | e (Multiplicative.ofAdd (h * (v - u))) ∈ N} ∩
      Metric.ball u ((p : ℝ) ^ (-(k : ℤ)))) := (hN.preimage hc).inter Metric.isOpen_ball
  obtain ⟨a, ha1, ha2⟩ := PadicInt.denseRange_natCast.exists_mem_open ho
    ⟨u, by simp [N.one_mem], Metric.mem_ball_self (zpow_pos (by exact_mod_cast hp.pos) _)⟩
  have h1 : PadicInt.toZModPow k u = (a : ZMod (p ^ k)) := by
    rw [← map_natCast (PadicInt.toZModPow k), eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact (mem_ball_iff_norm.1 ha2).le
  have h2 : e (Multiplicative.ofAdd (h * a)) =
      e (Multiplicative.ofAdd (h * u)) * e (Multiplicative.ofAdd (h * (a - u))) := by
    rw [← map_mul, ← ofAdd_add]
    congr 2
    ring
  have h3 := hpow a
  rw [h2, map_mul] at h3
  change lnA T hE _ (lnA T hE _ s) = _ at h3
  rw [hfix _ ha1] at h3
  rw [h3, rootOfUnityPadicPow₂, h1, algClosureRootOfUnity_pow_val_natCast]

end
end AbsoluteGrothendieck.CrossedProductTowers.LN
