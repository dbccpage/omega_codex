import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CocycleDetectsCommutator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CommutatorInKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension MvPowerSeries Filter
open scoped MvPowerSeries.WithPiTopology commutatorElement
theorem exists_cocycle_descent_of_zero_on_generator {Q P R : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group P] [TopologicalSpace P] [Pf P] [CommRing R] [TopologicalSpace R] [T2Space R] (φ : Q →ₜ* P)
    (s : Function.Surjective φ) {c : Q} (k : (φ.toMonoidHom.ker : Set Q) = closure (Subgroup.normalClosure {c} : Set Q)) {κ : Q →* R} (cκ : Continuous κ) {z : Q → R} (cz : Continuous z)
    (h : ∀ u v, z (u * v) = z u + κ u * z v) (h1 : κ c = 1) (h0 : z c = 0) : ∃ (κ' : P →* R) (z' : P → R), Continuous κ' ∧ Continuous z' ∧
      (∀ u v, z' (u * v) = z' u + κ' u * z' v) ∧ ∀ q, κ' (φ q) = κ q ∧ z' (φ q) = z q := by
  let H : Subgroup Q :=
    { carrier := {g | κ g = 1 ∧ z g = 0}
      one_mem' := ⟨map_one κ, twisted_cocycle_map_one h⟩
      mul_mem' := fun {u v} b c => ⟨by simp [b.1, c.1], by simp [h, b.2, c.2]⟩
      inv_mem' := fun {u} b => ⟨by simpa [b.1] using (map_mul κ u⁻¹ u).symm, by simpa [b.2, twisted_cocycle_map_one h] using (h u⁻¹ u).symm⟩ }
  have : H.Normal := ⟨fun n b g => ⟨by rw [map_mul, map_mul, b.1, mul_one, ← map_mul, mul_inv_cancel, map_one], by simp [cocycle_conj_eq h, b.1, b.2]⟩⟩
  have e (a b : Q) (e : φ a = φ b) : κ a = κ b ∧ z a = z b := by
    have m : b⁻¹ * a ∈ (φ.toMonoidHom.ker : Set Q) := show φ _ = 1 by rw [map_mul, map_inv, e, inv_mul_cancel]
    have m : b⁻¹ * a ∈ H := closure_minimal (SetLike.coe_subset_coe.2 (Subgroup.normalClosure_le_normal (N := H) (Set.singleton_subset_iff.2 ⟨h1, h0⟩)))
      ((isClosed_eq cκ continuous_const).inter (isClosed_eq cz continuous_const)) (k ▸ m)
    rw [← mul_inv_cancel_left b a, map_mul, h, m.1, m.2]
    simp
  have f q := e _ q (Function.surjInv_eq s _)
  have t := φ.continuous.isClosedMap.isQuotientMap φ.continuous s
  refine ⟨⟨⟨fun g => κ (Function.surjInv s g), by rw [← map_one φ, (f 1).1, map_one]⟩, s.forall₂.2 fun a b => by simp only [← map_mul, (f _).1]⟩, fun g => z (Function.surjInv s g),
    t.continuous_iff.2 (cκ.congr fun q => (f q).1.symm), t.continuous_iff.2 (cz.congr fun q => (f q).2.symm), s.forall₂.2 fun a b => ?_, f⟩
  change z _ = z _ + κ (Function.surjInv s _) * z _
  rw [← map_mul, (f _).2, (f _).2, (f _).2, (f _).1, h]
variable {p : ℕ} [Fact p.Prime]
theorem padic_mvPowerSeries_X_one_ne_zero : (X 1 : MvPowerSeries (Fin 2) ℤ_[p]) ≠ 0 := fun h => by simpa using congrArg (coeff (Finsupp.single 1 1)) h
theorem mem_normal_of_universal_character_eq_one {P I : Type} [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (i : I) (κ : P →* MvPowerSeries I ℤ_[p]) (cκ : Continuous κ)
    (hx : κ (A.x (ofAdd 1)) = 1 + X i) (hy : κ (A.y (ofAdd 1)) = 1) {n : P} (hn : κ n = 1) : n ∈ A.N := by
  have a : (κ : P → _) = κ.comp (A.x.comp A.ex).toMonoidHom := Continuous.ext_on A.gen cκ (cκ.comp (A.x.comp A.ex).continuous) (MonoidHom.eqOn_closure (by
    rintro _ (rfl | rfl)
    · exact congrArg (fun t => κ (A.x t)) (A.xx _).symm
    · exact hy.trans (((congrArg (fun t => κ (A.x t)) (A.xy _)).trans (by simp)).symm)))
  have b (t : ℤ_[p]) : coeff (Finsupp.single i 1) (κ (A.x (ofAdd t))) = t := by
    refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq ((WithPiTopology.continuous_coeff _ _).comp (by fun_prop)) continuous_id) fun t => ?_
    rw [show ofAdd (t : ℤ_[p]) = ofAdd 1 ^ t by rw [← ofAdd_nsmul]; simp, map_pow, map_pow, hx, coeff_one_add_X_pow_eq_choose, Nat.choose_one_right]
  have c := b (A.ex n).toAdd
  rw [show κ (A.x (ofAdd (A.ex n).toAdd)) = 1 from (congrFun a n).symm.trans hn, ← pow_zero (1 + X i : MvPowerSeries I ℤ_[p]), coeff_one_add_X_pow_eq_choose] at c
  exact toAdd.injective (c.symm.trans (by simp))
variable {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (Y : MovingFourthPointWithInvolution χ)
theorem cocycle_relation_of_scalar_action {ψ : Y.Q →* ℂ_[p]} {d : Y.D} {c : ℂ_[p]} (o : Y.LiftActsBy ψ (Y.A.N.π d) (c • 1)) (k : ∀ q, ψ (KernelConj Y.A.N d q) = ψ q) : ∃ c', ∀ z : Y.Q → ℂ_[p], Continuous z →
    (∀ u v, z (u * v) = z u + ψ u * z v) → ∀ a b, (ψ a - 1) * (c' * z (KernelConj Y.A.N d b) - z b) = (ψ b - 1) * (c' * z (KernelConj Y.A.N d a) - z a) := by
  obtain ⟨e, h1, h2⟩ := o
  obtain ⟨q, hq⟩ := (Y.A.N.ex (e * d⁻¹)).1 (by simp [h1])
  refine ⟨c * ψ q, fun z cz h a b => ?_⟩
  have w : ∀ u v, c * ψ q * z (KernelConj Y.A.N d (u * v)) - z (u * v) = (c * ψ q * z (KernelConj Y.A.N d u) - z u) + ψ u * (c * ψ q * z (KernelConj Y.A.N d v) - z v) := fun u v => by
    rw [map_mul, h, h, k]; ring
  let y := commutatorInKernel Y ψ a b
  have := h2 ⟨_, p0_res Y cz h⟩ y (MulAut.conjNormal q ⟨KernelConj Y.A.N d y, (k y).trans y.2⟩) (by
    rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv, hq, j_kernelConj]; group)
  have this : c * z (q * KernelConj Y.A.N d y * q⁻¹) = z y := this
  rw [cocycle_conj_eq h, k, y.2, sub_self, zero_mul, zero_add, ← mul_assoc, ← sub_eq_zero] at this
  refine cocycle_relation_of_map_mul_comm (c := fun u => c * ψ q * z (KernelConj Y.A.N d u) - z u) w ?_
  rw [show a * b = y * (b * a) by simp [y, commutatorInKernel], w, this, y.2, zero_add, one_mul]
theorem mem_kernel_of_two_cocycle_values {κ : Y.Q →* MvPowerSeries (Fin 2) ℤ_[p]} (cκ : Continuous κ) {z : Y.Q → MvPowerSeries (Fin 2) ℤ_[p]} (cz : Continuous z) (h : ∀ u v, z (u * v) = z u + κ u * z v)
    (k0 : κ (Y.A.N.S.c 0 (ofAdd 1)) = 1 + X 1) (k1 : κ (Y.A.N.S.c 1 (ofAdd 1)) = 1) (k3 : κ (Y.A.N.S.c 3 (ofAdd 1)) = 1)
    (z0 : z (Y.A.N.S.c 0 (ofAdd 1)) = 0) (z1 : z (Y.A.N.S.c 1 (ofAdd 1)) = 1) (z3 : z (Y.A.N.S.c 3 (ofAdd 1)) = 0) {n : Y.P} {a b : Y.Q}
    (ha : Commute (n⁻¹ * Y.A.φ a) (Y.A.φ (Y.A.N.S.c 0 (ofAdd 1)))) (hb : Commute (n⁻¹ * Y.A.φ b) (Y.A.φ (Y.A.N.S.c 1 (ofAdd 1)))) (ea : z a = 0) (eb : κ b = 1) : Y.M.j n ∈ Y.K2 := by
  obtain ⟨κ', z', c1, c2, h', e⟩ := exists_cocycle_descent_of_zero_on_generator Y.A.φ Y.A.onto Y.A.ker cκ cz h k3 z3
  obtain ⟨u, hu⟩ := isConj_iff.1 (Y.A.old 0)
  obtain ⟨v, hv⟩ := isConj_iff.1 (Y.A.old 1)
  have cj (a b : Y.P) : κ' (a * b * a⁻¹) = κ' b := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hx : κ' (Y.Φ.x (ofAdd 1)) = 1 + X 1 := by rw [Y.xy.1, ← cj u, hu, (e _).1]; exact k0
  have hy : κ' (Y.Φ.y (ofAdd 1)) = 1 := by rw [Y.xy.2, ← cj v, hv, (e _).1]; exact k1
  have uy : IsUnit (z' (Y.Φ.y (ofAdd 1))) := by
    have := cocycle_conj_eq h' v (Y.Φ.y (ofAdd 1))
    rw [hy, sub_self, zero_mul, zero_add] at this
    exact .of_mul_eq_one_right _ (this.symm.trans (by rw [Y.xy.2, hv, (e _).2]; exact z1))
  have a1 := cocycle_relation_of_map_mul_comm h' (congrArg z' ha.eq)
  have b1 := cocycle_relation_of_map_mul_comm h' (congrArg z' hb.eq)
  rw [(e _).1, (e _).2] at a1 b1
  rw [z0, k0, mul_zero, add_sub_cancel_left, eq_comm, mul_eq_zero, or_iff_right padic_mvPowerSeries_X_one_ne_zero] at a1
  rw [z1, k1, mul_one, sub_self, zero_mul, sub_eq_zero] at b1
  have a2 := h' n (n⁻¹ * Y.A.φ a)
  have b2 := map_mul κ' n (n⁻¹ * Y.A.φ b)
  rw [mul_inv_cancel_left, (e _).2, ea, a1, mul_zero, add_zero] at a2
  rw [mul_inv_cancel_left, (e _).1, eb, b1, mul_one] at b2
  exact ⟨n, mem_commutator_closure_of_cocycle_eq_zero Y.Φ 1 κ' c1 hx hy c2 h' uy (mem_normal_of_universal_character_eq_one Y.Φ 1 κ' c1 hx hy b2.symm) a2.symm, rfl⟩
theorem mem_kernel_of_scalar_action (kv : ∀ F : MvPowerSeries (Fin 2) ℤ_[p], F ≠ 0 → ∀ᶠ β in atTop, ∀ᶠ m in atTop, ∀ θ : ℂ_[p], IsPrimitiveRoot θ (p ^ m) →
      ∀ ev : MvPowerSeries (Fin 2) ℤ_[p] →+* ℂ_[p], Continuous ev → ev (X 0) = θ - 1 → ev (X 1) = θ ^ β - 1 → ev F ≠ 0)
    {κ : Y.Q →* MvPowerSeries (Fin 2) ℤ_[p]} (cκ : Continuous κ) (k3 : κ (Y.A.N.S.c 3 (ofAdd 1)) = 1 + X 0) (k1 : κ (Y.A.N.S.c 1 (ofAdd 1)) * (1 + X 0) = 1)
    (k0 : κ (Y.A.N.S.c 0 (ofAdd 1)) = 1 + X 1) (ex : ∀ u v w, ∃ z, Continuous z ∧ (∀ a b, z (a * b) = z a + κ a * z b) ∧ z (Y.A.N.S.c 0 (ofAdd 1)) = u ∧
      z (Y.A.N.S.c 1 (ofAdd 1)) = v ∧ z (Y.A.N.S.c 3 (ofAdd 1)) = w) (n : Y.P)
    (H : ∃ᶠ β in atTop, ∃ᶠ m in atTop, ∃ ψ, ∃ c : ℂ_[p], Y.IsCharacterOfSlopeAndLevel ψ β m ∧ Y.LiftActsBy ψ (Y.M.j n) (c • 1)) : Y.M.j n ∈ Y.K2 := by
  obtain ⟨d, d1, d2, d3⟩ := Y.A.pt (Y.M.j n)
  have u1 : χ (Y.M.π (Y.A.N.π d)) = 1 := by rw [d1, Mx_proj_comp_j, map_one]
  have s3 : KernelConj Y.A.N d (Y.A.N.S.c 3 (ofAdd 1)) = Y.A.N.S.c 3 (ofAdd 1) := Y.A.N.inj (by
    rw [MonoidHom.id_apply, ← d1, u1] at d3
    exact (j_kernelConj _ _ _).trans d3)
  have s (i) : ∃ a, KernelConj Y.A.N d (Y.A.N.S.c i (ofAdd 1)) = a * Y.A.N.S.c i (ofAdd 1) * a⁻¹ ∧ Commute (n⁻¹ * Y.A.φ a) (Y.A.φ (Y.A.N.S.c i (ofAdd 1))) := by
    obtain ⟨a, ha⟩ := Y.fix d i
    rw [u1, ← j_kernelConj] at ha
    have ha : _ = a * Y.A.N.S.c i (ofAdd 1) * a⁻¹ := Y.A.N.inj ha
    have := phi_kernelConj_eq_kernelConj_phi Y.A d (Y.A.N.S.c i (ofAdd 1))
    rw [ha, d2, MonoidHom.id_apply, kernelConj_j_eq_conj, map_mul, map_mul, map_inv, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at this
    exact ⟨a, ha, by rw [Commute, SemiconjBy, mul_assoc, this]; group⟩
  obtain ⟨a, a1, a2⟩ := s 0
  obtain ⟨b, b1, b2⟩ := s 1
  obtain ⟨z, cz, hz, z0, z1, z3⟩ := ex 0 1 0
  obtain ⟨w, cw, hw, w0, w1, w3⟩ := ex 0 0 1
  have key (F) (hF : F = z a ∨ F = 1 + X 0 * w a - ((1 - κ (Y.A.N.S.c 1 (ofAdd 1))) * z b + κ b)) : F = 0 := by
    by_contra n0
    obtain ⟨β, h1, h2⟩ := (H.and_eventually (kv _ (mul_ne_zero padic_mvPowerSeries_X_one_ne_zero n0))).exists
    obtain ⟨m, ⟨ψ, c, ps, o⟩, h3, m1⟩ := (h1.and_eventually (h2.and (eventually_gt_atTop 0))).exists
    have k := character_conj_eq_of_prime_pow_dvd Y ps (d := d) (by simp [u1]) (σ := (KernelConj Y.A.N d).toMonoidHom) (continuous_kernelConj_apply _ continuous_const continuous_id) (j_kernelConj _ _)
    obtain ⟨c', hc⟩ := cocycle_relation_of_scalar_action Y (d1.symm ▸ o) k
    obtain ⟨lc, θ, t, t3, t1, t0⟩ := ps
    have n1 : θ - 1 ≠ 0 := sub_ne_zero.2 (t.ne_one (Nat.one_lt_pow m1.ne' (Fact.out : p.Prime).one_lt))
    obtain ⟨ev, ce, e⟩ := IR.exists_continuous_eval_X_eq ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)
      (fun z => (norm_algebraMap' ℂ_[p] z.1).trans_le z.2) ![θ - 1, θ ^ β - 1] (Fin.forall_fin_two.2
        ⟨HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (by rw [t.pow_eq_one]; simp), HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (by rw [pow_right_comm, t.pow_eq_one]; simp)⟩)
    have e0 : ev (X 0) = θ - 1 := e 0
    have e1 : ev (X 1) = θ ^ β - 1 := e 1
    have eψ : ∀ q, ev (κ q) = ψ q := p0_ext Y.A.N.S (f := ev.toMonoidHom.comp κ) (ce.comp cκ) lc.continuous (by simp [k0, e1, t0])
      ((eq_inv_of_mul_eq_one_left (by simpa [e0] using congrArg ev k1)).trans t1.symm) (by simp [k3, e0, t3])
    have Z := hc (fun q => ev (z q)) (ce.comp cz) (fun u v => by rw [hz, map_add, map_mul, eψ]) (Y.A.N.S.c 3 (ofAdd 1))
    have W := hc (fun q => ev (w q)) (ce.comp cw) (fun u v => by rw [hw, map_add, map_mul, eψ]) (Y.A.N.S.c 3 (ofAdd 1)) (Y.A.N.S.c 0 (ofAdd 1))
    have Z0 := Z (Y.A.N.S.c 0 (ofAdd 1))
    have Z1 := Z (Y.A.N.S.c 1 (ofAdd 1))
    simp only [a1, b1, s3, cocycle_conj_eq hz, cocycle_conj_eq hw, z0, z1, z3, w0, w3, t3, t0, map_add, map_mul, map_sub, map_one, map_zero, mul_zero, sub_zero, add_zero, mul_one, eψ, mul_eq_zero_iff_left n1] at Z0 Z1 W
    refine h3 θ t ev ce e0 e1 ?_
    rcases hF with rfl | rfl <;> simp only [map_add, map_mul, map_sub, map_one, e0, e1, eψ]
    · linear_combination (-((1 - ψ (Y.A.N.S.c 1 (ofAdd 1))) * ev (z b) + ψ b)) * Z0 - (θ ^ β - 1) * ev (z a) * Z1
    · linear_combination (-((1 - ψ (Y.A.N.S.c 1 (ofAdd 1))) * ev (z b) + ψ b)) * W - (θ ^ β - 1) * (1 + (θ - 1) * ev (w a)) * Z1
  obtain ⟨ev, ce, e⟩ := IR.exists_continuous_eval_mvPowerSeries (p := p) (J := Fin 2) ![0, X 1] (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  have e0 : ev (X 0) = 0 := e 0
  have e1 : ev (X 1) = X 1 := e 1
  have k1' : ev (κ (Y.A.N.S.c 1 (ofAdd 1))) = 1 := by simpa [e0] using congrArg ev k1
  refine mem_kernel_of_two_cocycle_values Y (κ := ev.toMonoidHom.comp κ) (ce.comp cκ) (z := fun q => ev (z q)) (ce.comp cz) (fun u v => by rw [hz, map_add, map_mul]; rfl) (by simp [k0, e1]) k1' (by simp [k3, e0])
    (by simp [z0]) (by simp [z1]) (by simp [z3]) a2 b2 (by simp [key _ (.inl rfl)]) ?_
  have := congrArg ev (key _ (.inr rfl))
  simp only [map_add, map_mul, map_sub, map_one, map_zero, e0, k1', zero_mul, sub_self, add_zero, zero_add, sub_eq_zero] at this
  exact this.symm
end ProPGrothendieck.FourPuncturedLine
