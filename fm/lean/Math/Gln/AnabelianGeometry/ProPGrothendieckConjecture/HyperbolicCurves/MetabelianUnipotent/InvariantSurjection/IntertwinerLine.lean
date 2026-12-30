import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Rows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Commutators

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix Pointwise
section
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
theorem z3_jump {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {d g : F} (hd : d ≠ 0) (hg : g ≠ 0) (P : Place k F) (h : 1 ≤ ord P g + formOrder₂ P d) :
    ∃ f : F, f ≠ 0 ∧ (∀ R : Place k F, min (ord R g + formOrder₂ R d) 0 ≤ ord R f + formOrder₂ R d) ∧ ord P f + formOrder₂ P d = 0 := by
  classical
  have e : ∀ R, (dw k (g * d) ⊓ 0) R = min (ord R g + formOrder₂ R d) 0 := fun R => by rw [Finsupp.inf_apply, form_divisor_apply_eq_formOrder, ordw_mul_eq_ord_add_ordw R hg hd]; rfl
  by_cases c : deg (dw k (g * d) ⊓ 0) < -1
  · obtain ⟨f, a, b, c⟩ := i4_jump hd _ P c
    exact ⟨f, a, fun R => e R ▸ b R, by rw [c, e]; omega⟩
  have := deg_mono (D := dw k (g * d) ⊓ 0 + Finsupp.single P 1) (E := dw k (g * d)) fun R => by
    rw [Finsupp.add_apply, e, form_divisor_apply_eq_formOrder, ordw_mul_eq_ord_add_ordw R hg hd, Finsupp.single_apply]
    split_ifs with o
    · subst o; omega
    · omega
  rw [deg_add, deg_single, deg_form_divisor_eq_two_genus_sub_two (mul_ne_zero hg hd)] at this
  obtain ⟨ω, o, a, b⟩ := exists_regular_differential_ord_eq_zero (k := k) (F := F) (by omega) P
  have q : ∀ R : Place k F, formOrder₂ R ω = ord R (ω / d) + formOrder₂ R d := fun R => by rw [← ordw_mul_eq_ord_add_ordw R (div_ne_zero o hd) hd, div_mul_cancel₀ _ hd]
  exact ⟨ω / d, div_ne_zero o hd, fun R => q R ▸ (min_le_right _ _).trans (a R), q P ▸ b⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {A : Cu X Q} (hp : p ≠ 2) {G : X.Ω} (gd : A.Gd ⊤ G)
include hp gd
theorem vanishingOrder_one_of_eval_eq_zero {l : Q → ℂ_[p]} (hl : ∀ V, A.bz 1 l V = X.ev V G) (V : A.P) (o : X.ev V G = 0) : A.HasZeroOfOrderAtLeast ⊤ l V 1 := by
  obtain ⟨J', j1, -, j2⟩ := (co_holds p X hp _ _ _ Q _ A.mp ⊤).1
  obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp A.mp.rc.1
  have ej : (J' : Set X.Au) = A.LayerAutomorphismSet ⊤ := Set.ext j1
  have e : ∀ W : A.P, jt D (fun _ : Fin 1 => G) (fun _ => 1) W 0 = A.bz 1 l W := fun W => by simp [jt, hl]
  obtain ⟨ρ, b, sh, bd⟩ := orderOfZeroOfForms_holds p X hp _ _ _ Q _ (j2 Q id continuousOn_id fun _ _ _ _ => rfl) 1 (fun _ => G) (fun _ => 1) D 1 hD
    (fun _ => ⟨fun s o => gd.1.1 s ((j1 s).1 o), fun W o => gd.1.2.1 ⟨W, o⟩, fun W w w' o => (gd.1.2.2 W w w' o).1⟩) V V.2 fun j hj => by
      obtain rfl : j = 0 := by omega
      simp [e, hl, o]
  exact ⟨ρ, b, ej ▸ sh, fun W o => e W ▸ bd W o⟩
theorem exists_form_ne_zero_at_zero_of_good_form (tg : A.IsProPGroupOfCurve₂) (V : A.P) (o : X.ev V G = 0) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ A.bz 1 l V ≠ 0 := by
  obtain ⟨f, lw, ne⟩ : ∃ f, A.Lw ⊤ f ∧ X.ev V f ≠ 0 := by
    obtain ⟨M, C, k, gh, hJ, hI⟩ := tg
    obtain ⟨L, -, cv, -, e, hL⟩ := mk_fld (O := ⊤) hJ hI gh isOpen_univ
    obtain ⟨n, gn⟩ := exists_genus_of_curve cv
    have eJ : A.J = X.PointwiseFixingSubgroup L := Subgroup.ext fun s => ⟨fun m => (e s).1 ⟨m, trivial⟩, fun m => ((e s).2 m).1⟩
    have := SurfaceActionWeightCriterion.isAlgebraic_of_gn gn
    obtain ⟨_, _, _, -⟩ := gn
    obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
    obtain ⟨g, rfl⟩ : ∃ g : L, g.1 = G := ⟨⟨G, hL.ge gd.1.1⟩, rfl⟩
    have ht' : Transcendental (Qb p) τ.1 := hτ ▸ A.mp.rc.1
    have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
    have := exists_place (k := Qb p) (F := L)
    choose! pl hpl using fun W : X.ValuationRings => (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := L) W).1
    have ur : ∀ W : A.P, formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W => basePoints_aux (hpl _ W.2.1) hp (hτ ▸ eJ ▸ A.mp.rc) (by rw [hτ]; exact W.2)
    have g0 : g ≠ 0 := by
      rintro rfl
      have := gd.2.2 V o
      rw [ZeroMemClass.coe_zero, map_zero, eq_comm, map_eq_zero] at this
      exact sub_const_ne_zero_of_transcendental₂ A.mp.rc.1 _ this
    have v := V.2.1
    rw [ev_eq_zero_iff_valuation_lt_one v (gd.1.2.1 V), i4_lt (hpl _ v), or_iff_right g0] at o
    obtain ⟨f, f0, h1, h2⟩ := z3_jump hd g0 (pl V) (by rw [ur]; omega)
    rw [ur] at h2
    refine ⟨f, ⟨hL.le f.2, fun W => (i4_mem (hpl _ W.2.1) f).2 ?_, fun W w w' k => ?_⟩, fun e => ?_⟩
    · have := (i4_mem (hpl _ W.2.1) g).1 (gd.1.2.1 W)
      have := h1 (pl W)
      have := ur W
      omega
    · have v := pl_of_pm_homomorphismSpace k
      have b := gd.1.2.2 W w w' k
      obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
      have a := h1 (pl W)
      rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 ‹_›, or_iff_right (mul_ne_zero u0 ‹_›)] at b ⊢
      exact ⟨by omega, b.2.imp_right fun _ => by omega⟩
    · rw [ev_eq_zero_iff_valuation_lt_one v ((i4_mem (hpl _ v) _).2 (by omega)), i4_lt (hpl _ v)] at e
      exact e.elim f0 (by omega)
  obtain ⟨m, n, -, l, H, -, a, -, b, -⟩ := weightsZeroAndOne_holds p X hp Q A tg ⟨⊤, ⟨fun _ _ _ => trivial⟩⟩
  by_contra! z
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((a f).1 lw)
  refine ne (((eval_sum_smul_of_mem V.2.1 c fun i => ((a _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 V).2).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_))
  exact (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 (((b i).2 V).symm.trans (z _ (b i).1.1))
end
theorem z3_perm {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {n : ℕ} {x : Fin n → Q} (h : Fr p O x) (e : Equiv.Perm (Fin n)) : Fr p O (x ∘ e) := by
  obtain ⟨a, b, z, c, d⟩ := h
  refine ⟨a, b, z ∘ e, fun i => c _, fun P _ _ g w => ?_⟩
  simpa only [← Function.comp_assoc, Equiv.eq_comp_symm] using d P g (w ∘ e.symm)
section
variable {K G : Type} [Field K] [Group G] {r : ℕ}
theorem z3_tr (τ : G →* Matrix (Fin r) (Fin r) K) {g h : G} {c : K} (e : τ (g * h * g⁻¹ * h⁻¹) = c • 1) : (τ g).trace • (τ g * τ h - τ h * τ g) = 0 := by
  have e2 : τ g * τ h = c • (τ h * τ g) := by
    have := congrArg (· * τ (h * g)) e
    simp only [← map_mul, smul_mul_assoc, one_mul] at this ⊢
    rw [← this]; congr 1; group
  have := congrArg (fun a => (a * τ h⁻¹).trace) e2
  simp only [smul_mul_assoc, Matrix.trace_smul] at this
  rw [Matrix.trace_mul_cycle (τ h), mul_assoc, ← map_mul, ← map_mul τ h⁻¹, mul_inv_cancel, inv_mul_cancel, map_one, mul_one, one_mul] at this
  rw [e2, smul_sub, smul_smul, mul_comm, ← smul_eq_mul, ← this, sub_self]
theorem z3_cm {S : Set (Matrix (Fin r) (Fin r) K)} (h : Submodule.span K S = ⊤) (b) (o : ∀ a ∈ S, Commute a b) (a) : Commute a b := by
  have m : a ∈ Submodule.span K S := h.ge trivial
  induction m using Submodule.span_induction with
  | mem x m => exact o x m
  | zero => exact .zero_left _
  | add _ _ _ _ u v => exact u.add_left v
  | smul t _ _ u => exact u.smul_left t
theorem not_commute_of_span_matrix_eq_top (r2 : 2 ≤ r) {S : Set (Matrix (Fin r) (Fin r) K)} (h : Submodule.span K S = ⊤) (c : ∀ a ∈ S, ∀ b ∈ S, Commute a b) : False := by
  have k := z3_cm h
  have := congrFun (congrFun (k (Matrix.single ⟨0, by omega⟩ ⟨1, r2⟩ 1) (fun a m => (k a (fun b o => c b o a m) _).symm) (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1)).eq ⟨0, by omega⟩) ⟨1, r2⟩
  simp at this
theorem z3_min {I : Type} (f : I → Matrix (Fin r) (Fin r) K) {S : Set I} (b : Submodule.span K (f '' S) = ⊤) : ∃ γ : Fin (r * r) → S,
    (Matrix.of fun k i => f (γ k) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).det ≠ 0 :=
  j1_rows (Matrix.of fun (k : S) i => f k (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) fun w o => funext fun j => by
    have k : ∀ a ∈ Submodule.span K (f '' S), ∑ i, a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 * w i = 0 := fun a m => by
      induction m using Submodule.span_induction with
      | mem x m => obtain ⟨i, m, rfl⟩ := m; exact congrFun o ⟨i, m⟩
      | zero => simp
      | add _ _ _ _ u v => simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, u, v, add_zero]
      | smul t _ _ u => simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, u, mul_zero]
    have := k (.of fun a b => if finProdFinEquiv (a, b) = j then 1 else 0) (b.ge trivial)
    simpa only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply] using this
theorem z3_top (f : Fin (r * r) → Matrix (Fin r) (Fin r) K) (P P' : Matrix (Fin r) (Fin r) K)
    (o : (Matrix.of fun k i => (P * f k * P') (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).det ≠ 0) : Submodule.span K (Set.range f) = ⊤ := by
  have li : LinearIndependent K f := .of_comp ((LinearMap.pi fun i => Matrix.entryLinearMap K K (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ∘ₗ LinearMap.mulRight K P' ∘ₗ LinearMap.mulLeft K P)
    (Matrix.linearIndependent_rows_of_det_ne_zero o)
  exact li.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])
theorem z3_fld {L E I : Type} [Field L] [Algebra K L] (ρ τ : G →* Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin r) L) (σ : E → K ≃+* K) (v W : E → Matrix (Fin r) (Fin r) K) (k : E → MulAut G)
    (y : I → Fin r → K) (w₀ : E → Fin r → K) (w : E → I → K) (n : B ≠ 0) (h : ∀ g, ∃ c : L, (ρ g).map (algebraMap K L) * B = c • B * (τ g).map (algebraMap K L))
    (sp : Submodule.span K (τ '' commutator G) = ⊤) (hv : ∀ e, Matrix.diagonal (w₀ e) * v e = 1) (hρ : ∀ e g, ρ (k e g) * v e = v e * (ρ g).map (σ e)) (hτ : ∀ e g, τ (k e g) * W e = W e * (τ g).map (σ e))
    (y0 : ∀ j, y j ≠ 0) (hy : ∀ e j, w e j • (y j ᵥ* W e) = σ e ∘ y j) : ∃ (z : I → Fin r) (f : I → Kˣ), ∀ e, ∃ c, ∀ j, σ e (f j) * w₀ e (z j) = c * w e j * f j := by
  obtain ⟨X, x0, p⟩ := exists_intertwinesOnCommutators_of_map n h
  let S : Subgroup G :=
    { carrier := {g | ρ g * X = X * τ g}
      one_mem' := by simp
      mul_mem' := fun {a b} (u : _ = _) (t : _ = _) => show _ = _ by rw [map_mul, map_mul, mul_assoc, t, ← mul_assoc, u, mul_assoc]
      inv_mem' := fun {a} (u : _ = _) => show _ = _ by
        rw [← mul_one (_ * X), ← map_one τ, ← mul_inv_cancel a, map_mul, mul_assoc, ← mul_assoc X, ← u, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] }
  have P : ∀ g ∈ commutator G, ρ g * X = X * τ g := (Subgroup.commutator_le (H₃ := S)).2 fun a _ b _ => p a b
  obtain ⟨U, rfl⟩ : IsUnit X := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit fun d => by
    obtain ⟨a, a0, o⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
    obtain ⟨j, aj⟩ := Function.ne_iff.1 a0
    have t : ∀ Y ∈ Submodule.span K (τ '' commutator G), (X * Y) *ᵥ a = 0 := fun Y m => by
      induction m using Submodule.span_induction with
      | mem x m => obtain ⟨g, m, rfl⟩ := m; rw [← P g m, ← Matrix.mulVec_mulVec, o, Matrix.mulVec_zero]
      | zero => simp
      | add _ _ _ _ u t => rw [mul_add, Matrix.add_mulVec, u, t, add_zero]
      | smul t _ _ u => rw [mul_smul_comm, Matrix.smul_mulVec, u, smul_zero]
    refine x0 (Matrix.ext fun i l => (mul_eq_zero.1 ?_).resolve_right aj)
    have := congrFun (t (Matrix.single l j 1) (sp.ge trivial)) i
    rw [← Matrix.mulVec_mulVec, Matrix.single_mulVec] at this
    simpa [Matrix.mulVec, dotProduct, Function.update_apply] using this)
  choose z hz using fun j => Function.ne_iff.1 (show y j ᵥ* U⁻¹.1 ≠ 0 from fun o => y0 j (by simpa using congrArg (· ᵥ* U.1) o))
  refine ⟨z, fun j => .mk0 _ (hz j), fun e => ?_⟩
  have ui : U.1.map (σ e) * U⁻¹.1.map (σ e) = 1 := by rw [← Matrix.map_mul, U.mul_inv]; simp
  have v' := mul_eq_one_comm.1 (hv e)
  obtain ⟨c, hc⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := W e * U⁻¹.1.map (σ e) * Matrix.diagonal (w₀ e) * U.1)).2 fun i j => z3_cm sp _ (by
    rintro _ ⟨g, m, rfl⟩
    obtain ⟨g, rfl⟩ := (k e).surjective g
    have a := congrArg (·.map (σ e)) (P g ((Subgroup.Characteristic.fixed inferInstance (k e)).le m))
    simp only [Matrix.map_mul] at a
    have b : (τ g).map (σ e) * U⁻¹.1.map (σ e) = U⁻¹.1.map (σ e) * (ρ g).map (σ e) := by
      rw [← mul_one ((ρ g).map _), ← ui, ← mul_assoc ((ρ g).map _), a, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 ui, one_mul]
    have d : (ρ g).map (σ e) * Matrix.diagonal (w₀ e) = Matrix.diagonal (w₀ e) * ρ (k e g) := by
      rw [← mul_one (ρ (k e g)), ← v', ← mul_assoc (ρ _), hρ, ← mul_assoc, ← mul_assoc, hv, one_mul]
    rw [Commute, SemiconjBy, mul_assoc _ U.1, ← P _ m, ← mul_assoc, ← mul_assoc, ← mul_assoc, hτ, mul_assoc (W e), b, ← mul_assoc, mul_assoc _ ((ρ g).map _), d]
    simp only [mul_assoc]) _
  refine ⟨c, fun j => ?_⟩
  have a := congrArg (fun M => (w e j • y j ᵥ* (M * U⁻¹.1)) (z j)) hc
  simp only [Units.mul_inv_cancel_right, ← Matrix.vecMul_vecMul, ← Matrix.smul_vecMul (w e j) (_ ᵥ* _), hy, Matrix.vecMul_diagonal] at a
  rw [Units.val_mk0]
  refine ((congrArg (· * _) (RingHom.map_vecMul (σ e).toRingHom _ _ _)).trans a.symm).trans ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun _ _ => by ring
end
end ProPGrothendieck.HyperbolicCurves
