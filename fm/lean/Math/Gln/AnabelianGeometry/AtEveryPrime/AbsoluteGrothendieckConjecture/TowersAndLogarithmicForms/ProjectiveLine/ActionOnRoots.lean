import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.ActionOnRoots
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs


namespace AbsoluteGrothendieck.CrossedProductTowers.LN
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

def lnAAtEveryPrime (hE : T.E = ⊤) : X.F →* RingAut T.KK :=
  T.act.comp (SemidirectProduct.inl.codRestrict T.E fun _ => hE ▸ Subgroup.mem_top _)

theorem mem_geometricSubgroup_of_eq_top_atEveryPrime (hE : T.E = ⊤) (d : X.F) : d ∈ T.D := show _ ∈ T.E from hE ▸ Subgroup.mem_top _

theorem action_eq_lineAction_atEveryPrime (hE : T.E = ⊤) (d : X.F) (z : T.KK) : T.a d z = lnAAtEveryPrime T hE d z := dif_pos (mem_geometricSubgroup_of_eq_top_atEveryPrime T hE d)

theorem eq_of_lineAction_eq_atEveryPrime (hE : T.E = ⊤) {d d' : X.F} (h : ∀ z, lnAAtEveryPrime T hE d z = lnAAtEveryPrime T hE d' z) : d = d' :=
  SemidirectProduct.inl_injective (congrArg Subtype.val (T.faith (RingEquiv.ext h)))

theorem lineAction_algebraMap_atEveryPrime (hE : T.E = ⊤) (d : X.F) (s : Qb p) :
    lnAAtEveryPrime T hE d (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := T.semi _ s

theorem exists_isOpen_lineAction_fixed_atEveryPrime (hE : T.E = ⊤) (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ N, lnAAtEveryPrime T hE d z = z := by
  obtain ⟨N, U, h1, -, h3⟩ := T.cont z
  exact ⟨N, h1, fun d hd => h3 _ hd U.one_mem⟩

theorem lineAction_padic_pow_root_atEveryPrime (hE : T.E = ⊤) {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) {s : T.KK} {k : ℕ} (h u : ℤ_[p])
    (hs : lnAAtEveryPrime T hE (e (Multiplicative.ofAdd h)) s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p k) * s) :
    lnAAtEveryPrime T hE (e (Multiplicative.ofAdd (h * u))) s = algebraMap (Qb p) T.KK (rootOfUnityPadicPow₂ p u k) * s := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, hN, hfix⟩ := exists_isOpen_lineAction_fixed_atEveryPrime T hE s
  have hpow : ∀ a : ℕ, lnAAtEveryPrime T hE (e (Multiplicative.ofAdd (h * a))) s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p k ^ a) * s := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm, ofAdd_add, map_mul, map_mul]
      show lnAAtEveryPrime T hE _ (lnAAtEveryPrime T hE _ s) = _
      rw [ih, map_mul, lineAction_algebraMap_atEveryPrime, hs, ← mul_assoc, ← map_mul, pow_succ]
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
  change lnAAtEveryPrime T hE _ (lnAAtEveryPrime T hE _ s) = _ at h3
  rw [hfix _ ha1] at h3
  rw [h3, rootOfUnityPadicPow₂, h1, algClosureRootOfUnity_pow_val_natCast]

end

end AbsoluteGrothendieck.CrossedProductTowers.LN
