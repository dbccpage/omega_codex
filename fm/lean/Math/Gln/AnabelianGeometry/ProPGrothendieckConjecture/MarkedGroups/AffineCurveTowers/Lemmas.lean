import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.LocallyFiniteOrder

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem yn_holds : MarkRaisedToCyclotomicPower := by
  intro k Q _ _ _ _ _ _ _ _ _ T p _ P u σ τ κ f uc h2 h hf
  have cy : Cyc (u (.ofAdd 1)) ≤ u.range := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem ⟨_, rfl⟩) (isCompact_range uc).isClosed
  let ρ : Q →* Module.End k T.KK := ⟨⟨fun d => ⟨⟨T.af d, map_add _⟩, fun c z => by simp [Algebra.smul_def, T.lin.1]⟩, by ext; simp⟩, fun a b => by ext; simp⟩
  have o : ∀ w, ∃ n, (∀ c, (ρ (u c) ^ p ^ n) w = w) ∧ ∀ c, ρ (u (.ofAdd c)) w = (ρ (u (.ofAdd 1)) ^ (PadicInt.toZModPow n c).val) w := fun w => by
    obtain ⟨ε, e0, e⟩ := Metric.isOpen_iff.1 ((T.lin.2 w).preimage (uc.comp continuous_ofAdd)) 0 (by simp)
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p e0
    have a : ∀ c, PadicInt.toZModPow n c = 0 → ρ (u (.ofAdd c)) w = w := fun c a => e (mem_ball_zero_iff.2
      (((c.norm_le_pow_iff_mem_span_pow n).2 (PadicInt.ker_toZModPow (p := p) n ▸ a)).trans_lt hn))
    refine ⟨n, fun c => ?_, fun c => ?_⟩ <;> rw [← map_pow, ← map_pow]
    · exact a (p ^ n • c.toAdd) (by rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    · rw [← ofAdd_nsmul, ← add_sub_cancel ((PadicInt.toZModPow n c).val • (1 : ℤ_[p])) c, ofAdd_add, map_mul, map_mul, Module.End.mul_apply, a, add_sub_cancel]
      simp
  have hx := (h2 _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  let θ := T.af f⁻¹ * τ
  have hθ : ∀ d z, θ (T.af d z) = T.af ((MulAut.conj f⁻¹ * κ) d) (θ z) := fun d z => by
    show T.af _ (τ _) = T.af _ (T.af _ (τ z))
    rw [h.2.1, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]; simp
  have my : MapsPlaceTo T.af (f⁻¹ * κ (u (.ofAdd 1)) * f) P P := θ.surjective.forall.2 fun z => by
    have := hθ (u (.ofAdd 1)) z
    simp only [MulAut.mul_apply, MulAut.conj_apply, inv_inv] at this
    rw [← this]
    exact (hf z).trans ((hx z).trans (hf _).symm)
  obtain ⟨c, hc⟩ := cy ((h2 _).1 my)
  have vθ := valuation_map_eq_of_stabilizes T P θ _ hθ fun z => (hf z).symm
  set χ : ℤ_[p] := (cyclotomicCharacter k p σ).1 with hχ
  suffices u (c⁻¹ * .ofAdd χ) = 1 by rw [map_mul, map_inv, inv_mul_eq_one] at this; rw [← this, hc]; group
  refine T.inj (RingEquiv.ext fun w => ?_)
  rw [map_one]
  refine eq_self_of_locally_finite_order_of_fix_eigenvectors (ρ (u (.ofAdd 1))) (ρ _) (((Commute.all _ _).map u).map ρ) (fun v => (o v).elim fun n a => ⟨_, pow_ne_zero n (Fact.out : p.Prime).ne_zero, a.1 _, a.1 _⟩) (fun a v e => ?_) w
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨n, o1, o2⟩ := o v
  have pw : ∀ i : ℕ, (ρ (u (.ofAdd 1)) ^ i) v = a ^ i • v := fun i => Module.End.HasEigenvector.pow_apply ⟨Module.End.mem_eigenspace_iff.2 e, v0⟩ i
  have a1 : a ^ p ^ n = 1 := smul_left_injective k v0 (by simpa using (pw _).symm.trans (o1 _))
  suffices ρ (u (.ofAdd χ)) v = ρ (u c) v by rw [map_mul, map_mul, Module.End.mul_apply, this, ← Module.End.mul_apply, ← map_mul, ← map_mul]; simp
  obtain ⟨b, hb⟩ : ∃ b : k, T.af (u c) v = b • v := ⟨_, (o2 c.toAdd).trans (pw _)⟩
  rw [o2, pw, hχ, ← cyclotomicCharacter.spec p σ a a1]
  refine Eq.trans ?_ hb.symm
  have e1 : P.1.valuation (θ v / v) = 1 := by rw [map_div₀, vθ v v0, div_self (by simpa using v0)]
  obtain ⟨N, n1, n2⟩ := exists_isOpen_mem_fixed T (θ v / v)
  obtain ⟨_, -, -, -, s⟩ := valuation_discrete_and_congruentToConstant T P N n1
  obtain ⟨r, hr⟩ := (s _ n2).2.2 ((P.1.valuation_le_one_iff _).1 e1.le)
  have r0 : r ≠ 0 := by rintro rfl; simp [congruentToConstant, ← map_div₀, e1] at hr
  have e2 : T.af (u c) (θ v) = algebraMap k _ (σ a) * θ v := by
    have : T.af (u (.ofAdd 1)) v = algebraMap k _ a * v := e.trans (Algebra.smul_def _ _)
    rw [← T.lin.1 f⁻¹, ← h.1, hc]
    refine Eq.trans ?_ (map_mul θ _ _)
    rw [← this, hθ]; simp
  have e3 : congruentToConstant P.1 (T.af (u c) (θ v / v)) r := by
    have := (valuation_map_lt_one_iff_of_comap_eq₂ (T.af (u c) : T.KK →+* T.KK) (SetLike.ext fun z => (hc ▸ my z).symm) _).2 hr
    rwa [RingHom.coe_coe, map_sub, T.lin.1] at this
  have e4 := congruentToConstant_mul P.2.1 e3 (congruentToConstant_inv P.2.1 r0 hr).2
  have b0 : b ≠ 0 := by rintro rfl; simp [v0] at hb
  have θ0 : θ v ≠ 0 := by simpa using v0
  rw [map_div₀, e2, hb, Algebra.smul_def, mul_inv_cancel₀ r0, ← div_mul_div_comm, mul_inv_cancel_right₀ (div_ne_zero θ0 v0), ← map_div₀] at e4
  rw [(div_eq_one_iff_eq b0).1 (eq_of_congruentToConstant_algebraMap P.2.1 e4)]
end ProPGrothendieck.MarkedSurfaceGroups
