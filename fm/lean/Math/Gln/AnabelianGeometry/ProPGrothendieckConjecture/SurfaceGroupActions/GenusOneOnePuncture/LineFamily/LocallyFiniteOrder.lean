import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.InertiaGeneratedSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ValuationComap

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
theorem eq_self_of_locally_finite_order_of_fix_eigenvectors {V : Type} [AddCommGroup V] [Module k V] (A D : Module.End k V) (c : Commute D A) (o : ∀ v, ∃ n ≠ 0, (A ^ n) v = v ∧ (D ^ n) v = v)
    (h : ∀ (a : k) v, A v = a • v → D v = v) (v : V) : D v = v := by
  have key : ∀ f : k[X], f.Splits → f ≠ 0 → Commute D (aeval A f) ∧ ∀ v, aeval A f v = 0 → D v = v := fun f hf => by
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      intro h0
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hf
      · refine ⟨aeval_C A a ▸ (Algebra.commutes a D).symm, fun v e => ?_⟩
        simp_all
      · exact ⟨by simpa using c.add_right (Algebra.commutes a D).symm, fun v e => h (-a) v (by simpa [eq_neg_iff_add_eq_zero] using e)⟩
    | one => exact fun _ => ⟨by simp, fun v e => by simp_all⟩
    | mul f g _ _ i j =>
      intro h0
      obtain ⟨i1, i2⟩ := i (left_ne_zero_of_mul h0)
      obtain ⟨j1, j2⟩ := j (right_ne_zero_of_mul h0)
      rw [map_mul]
      refine ⟨i1.mul_right j1, fun v e => ?_⟩
      have a := j2 (D v - v) (by rw [map_sub, ← Module.End.mul_apply, ← j1.eq, Module.End.mul_apply, i2 _ e, sub_self])
      have b : ∀ n : ℕ, (D ^ n) v = v + (n : k) • (D v - v) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, a, Nat.cast_succ, add_smul, one_smul]; abel
      obtain ⟨n, n0, -, e⟩ := o v
      simpa [n0, sub_eq_zero] using (b n).symm.trans e
  obtain ⟨n, n0, e, -⟩ := o v
  exact (key _ (IsAlgClosed.splits _) (X_pow_sub_C_ne_zero n0.pos (1 : k))).2 v (by simp [e])
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (T : BranchedGaloisCover k Q) (P : Place k T.KK)
theorem valuation_discrete_and_congruentToConstant (N : Subgroup Q) (hN : IsOpen (N : Set Q)) : ∃ s ∈ fx k T.af N, s ≠ 0 ∧ P.1.valuation s < 1 ∧ ∀ z ∈ fx k T.af N,
    (P.1.valuation z < 1 → P.1.valuation z ≤ P.1.valuation s) ∧ (z ≠ 0 → ∃ j : ℤ, P.1.valuation z = P.1.valuation s ^ j) ∧ (z ∈ P.1 → ∃ c : k, congruentToConstant P.1 z c) := by
  obtain ⟨_, _, _, _, -⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 N hN).1
  obtain ⟨W, h⟩ := (level_places_extend_and_restrict T N hN).2 P
  obtain ⟨s, hs⟩ := exists_isUnif_thm W
  refine ⟨s, s.2, fun e => hs.1 (Subtype.ext e), (place_valuation_lt_one_iff_of_comap_eq₂ h s).2 hs.2.1, fun z m => ⟨fun a => (valuation_map_le_iff_of_comap_eq _ h ⟨z, m⟩ s).2 (hs.2.2 _ ((place_valuation_lt_one_iff_of_comap_eq₂ h ⟨z, m⟩).1 a)),
    fun a => ⟨_, valuation_map_eq_zpow_of_comap _ P.1 hs.1 _ (h ▸ ord_spec W (f := ⟨z, m⟩) hs fun e => a (congrArg Subtype.val e))⟩, fun a => ?_⟩⟩
  obtain ⟨c, hc⟩ := ord_value W (f := ⟨z, m⟩) (g := 1) one_ne_zero (ord_one W) (Or.inr ((mem_iff_ord W _).1 (h ▸ a)))
  refine ⟨c, (place_valuation_lt_one_iff_of_comap_eq₂ h ((⟨z, m⟩ : fx k T.af N) - algebraMap k _ c)).2 ((val_lt_one_iff W _).2 ?_)⟩
  rw [Algebra.algebraMap_eq_smul_one]
  simpa using hc
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem exists_isOpen_mem_fixed (z : T.KK) : ∃ N : Subgroup Q, IsOpen (N : Set Q) ∧ z ∈ fx k T.af N :=
  ⟨(MulAction.stabilizer (RingAut T.KK) z).comap T.af, T.lin.2 z, (tower_mem_fixedField_iff T _ z).2 fun _ h => h⟩
theorem valuation_map_eq_of_stabilizes (τ : RingAut T.KK) (κ : MulAut Q) (h : ∀ d z, τ (T.af d z) = T.af (κ d) (τ z)) (m : ∀ z, z ∈ P.1 ↔ τ z ∈ P.1) (w : T.KK) (w0 : w ≠ 0) :
    P.1.valuation (τ w) = P.1.valuation w := by
  have e : P.1.comap (τ : T.KK →+* T.KK) = P.1 := SetLike.ext fun z => (m z).symm
  have le : ∀ a b, P.1.valuation (τ a) ≤ P.1.valuation (τ b) ↔ _ := valuation_map_le_iff_of_comap_eq _ e
  have lt : ∀ a, P.1.valuation (τ a) < 1 ↔ _ := valuation_map_lt_one_iff_of_comap_eq₂ _ e
  obtain ⟨t, t1, t0, t2, t3⟩ := valuation_discrete_and_congruentToConstant T P ⊤ isOpen_univ
  have t4 := (tower_mem_fixedField_iff T _ _).1 t1
  have tt : P.1.valuation (τ t) = P.1.valuation t := by
    refine le_antisymm ((t3 _ ((tower_mem_fixedField_iff T _ _).2 fun d _ => ?_)).1 ((lt _).2 t2)) ?_
    · rw [← κ.apply_symm_apply d, ← h, t4 _ trivial]
    · simpa using (le _ _).2 ((t3 (τ.symm t) ((tower_mem_fixedField_iff T _ _).2 fun d _ => τ.injective (by simp [h, t4]))).1 ((lt _).1 (by simpa using t2)))
  obtain ⟨N, o, a⟩ := exists_isOpen_mem_fixed T w
  obtain ⟨s, -, -, -, s3⟩ := valuation_discrete_and_congruentToConstant T P N o
  obtain ⟨i, hi⟩ := (s3 _ a).2.1 w0
  obtain ⟨j, hj⟩ := (s3 _ (tower_fixedField_top_le T N t1)).2.1 t0
  have j0 : j ≠ 0 := by rintro rfl; simp [hj] at t2
  have b : P.1.valuation (w ^ j) = P.1.valuation (t ^ i) := by rw [map_zpow₀, map_zpow₀, hi, hj, ← zpow_mul, ← zpow_mul, mul_comm]
  have c := le_antisymm ((le _ _).2 b.le) ((le _ _).2 b.ge)
  simp only [map_zpow₀] at b c
  exact (zpow_left_inj₀ zero_le zero_le j0).1 (by rw [c, b, tt])
theorem loopCyclotomicPower_holds : LoopCyclotomicPower := by
  intro k Q _ _ _ _ _ _ _ _ _ T p _ g P u σ τ κ uc ⟨_, h2, h3⟩ h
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
  by_cases x1 : u (.ofAdd 1) = 1
  · refine ⟨1, T.inj (RingEquiv.ext fun w => ?_)⟩
    obtain ⟨n, -, a⟩ := o w
    simp only [x1, map_one, one_pow, one_mul, inv_one, mul_one] at a ⊢
    exact (a _).symm
  let O : Place k T.KK := ⟨P.1.comap (τ.symm : T.KK →+* T.KK), fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    rw [← h.1]; simpa [ValuationSubring.mem_comap] using P.2.1 c, fun e => P.2.2 (eq_top_iff.2 fun z _ => by
      simpa [ValuationSubring.mem_comap] using e.ge (trivial : τ z ∈ ⊤))⟩
  have hO : ∀ z, z ∈ P.1 ↔ τ z ∈ O.1 := fun z => by simp [O, ValuationSubring.mem_comap]
  have m : MapsPlaceTo T.af (κ (u (.ofAdd 1))) O O := τ.surjective.forall.2 fun z => by rw [← h.2.1, ← hO, ← hO]; exact hx z
  obtain ⟨f, hf⟩ := h3 O _ (by simpa using x1) m
  have my := quo_mul hf (quo_mul m (quo_inv hf))
  obtain ⟨c, hc⟩ := cy ((h2 _).1 my)
  let θ := T.af f⁻¹ * τ
  have hθ : ∀ d z, θ (T.af d z) = T.af ((MulAut.conj f⁻¹ * κ) d) (θ z) := fun d z => by
    show T.af _ (τ _) = T.af _ (T.af _ (τ z))
    rw [h.2.1, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]; simp
  have vθ := valuation_map_eq_of_stabilizes T P θ _ hθ fun z => (hO z).trans (quo_inv hf _)
  set χ : ℤ_[p] := (cyclotomicCharacter k p σ).1 with hχ
  suffices u (c⁻¹ * .ofAdd χ) = 1 from ⟨f, by rw [map_mul, map_inv, inv_mul_eq_one] at this; rw [← this, hc]; group⟩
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
end ProPGrothendieck.SurfaceActionWeightCriterion
