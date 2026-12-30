import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.OrbitMeans
import Gln.GaussianModel.ArthurParameters.Statement.Ramified

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate Pointwise
variable {Γ Δ H H' J : Type} [Group Γ] [Group Δ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Γ →* H ≃ₗᵢ[ℂ] H} {ρ : Γ →* H' ≃ₗᵢ[ℂ] H'} {I : Subgroup Γ} {f : H}

variable (π) in
def cf (f : H) (g : Γ) : ℂ := ⟪f, π g f⟫_ℂ

theorem rep_mul (g h f) : π g (π h f) = π (g * h) f := by simp

theorem matrixCoeff_sum (s : Finset J) (z : J → ℂ) (γ : J → Γ) (g) :
    cf π (∑ a ∈ s, z a • π (γ a) f) g = ∑ a ∈ s ×ˢ s, conj (z a.1) * z a.2 * cf π f ((γ a.1)⁻¹ * g * γ a.2) := by
  rw [cf, sum_inner, Finset.sum_product]
  simp only [cf, map_sum, inner_sum, map_smul, inner_smul_left, inner_smul_right, inner_rep, rep_mul, mul_assoc, mul_left_comm (z _)]

variable (π) in
def stab (f : H) : Subgroup Γ := ⟨⟨⟨{g | π g f = f}, by simp +contextual⟩, by simp⟩, fun {g} h => by simpa using congr((π g).symm $h).symm⟩

variable [CompleteSpace H] [CompleteSpace H']

theorem proj_mem_convex {A : Set H} (closed : IsClosed A) (convex : Convex ℝ A) (h : ∀ k ∈ I, π k f ∈ A) : proj π I f ∈ A := by
  let := InnerProductSpace.rclikeToReal ℂ H
  let B := proj π I ⁻¹' {proj π I f} ∩ ⋂ k : I, π k ⁻¹' A
  have c : Convex ℝ B := ((convex_singleton _).linear_preimage ((proj π I).1.restrictScalars ℝ)).inter
    (convex_iInter fun k => convex.linear_preimage ((op π k).1.restrictScalars ℝ))
  obtain ⟨z, m, min⟩ := exists_norm_eq_iInf_of_complete_convex (K := B) ⟨f, by simpa [B]⟩
    ((isClosed_singleton.preimage (proj π I).2).inter (isClosed_iInter fun k : I => closed.preimage (π k).continuous)).isComplete c 0
  rw [norm_eq_iInf_iff_real_inner_le_zero c m] at min
  obtain ⟨e, m⟩ : proj π I z = proj π I f ∧ ∀ k ∈ I, π k z ∈ A := by simpa [B] using m
  rw [← e, proj_eq_self.2 fun k p => ?_]
  · simpa using m 1 (one_mem _)
  have := min (π k z) ⟨(proj_rep p z).trans e, Set.mem_iInter.2 fun l => by simpa using m _ (mul_mem l.2 p)⟩
  have sq := norm_sub_sq_real z (π k z)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this
  rw [LinearIsometryEquiv.norm_map] at sq
  exact (eq_of_norm_sub_eq_zero (by nlinarith [norm_nonneg (z - π k z)])).symm

theorem near_proj [Fintype J] {a y : J → H} {z : ℂ} {ε} (h : ∀ k ∈ I, ‖z - ∑ j, ⟪a j, π k (y j)⟫_ℂ‖ ≤ ε) : ‖z - ∑ j, ⟪a j, proj π I (y j)⟫_ℂ‖ ≤ ε := by
  let σ : Γ →* (PiLp 2 fun _ : J => H) ≃ₗᵢ[ℂ] _ := .mk' (fun g => .piLpCongrRight 2 fun _ => π g) fun _ _ => by ext; simp
  have eq (j : J) : proj σ I (.toLp 2 y) j = proj π I (y j) := (proj_eq_self.2 fun k m => congr($(proj_mem σ I (.toLp 2 y) k m) j)).symm.trans <|
    let T := proj π I ∘L PiLp.proj 2 (fun _ : J => H) j
    proj_mem_convex (π := σ) (A := T ⁻¹' {_}) (isClosed_singleton.preimage T.2) ((convex_singleton _).linear_preimage (T.1.restrictScalars ℝ)) fun k m => proj_rep m (y j)
  let T := innerSL ℂ (WithLp.toLp 2 a)
  have := proj_mem_convex (π := σ) (I := I) (f := .toLp 2 y) (A := T ⁻¹' Metric.closedBall z ε) (Metric.isClosed_closedBall.preimage T.2)
    ((convex_closedBall z ε).linear_preimage (T.1.restrictScalars ℝ)) fun k m => mem_closedBall_iff_norm'.2 (h k m)
  simpa [T, PiLp.inner_apply, eq, dist_eq_norm'] using this

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Δ] {φ : Γ → ℂ}

theorem smooth_of_fixed (o : IsOpen (I : Set Γ)) (h : f ∈ fixed π I) : Unitary.IsSmooth π f := Subgroup.isOpen_mono (H₂ := stab π f) h o

variable (π) in
def smooth : Submodule ℂ H where
  carrier := {f | Unitary.IsSmooth π f}
  zero_mem' := by simp [Unitary.IsSmooth]
  add_mem' {a b} p q := smooth_of_fixed (I := stab π a ⊓ stab π b) (p.inter q) (add_mem (fun _ => And.left) fun _ => And.right)
  smul_mem' c f p := smooth_of_fixed (I := stab π f) p (Submodule.smul_mem _ c fun _ => id)

theorem rep_smooth (g) (h : f ∈ smooth π) : π g f ∈ smooth π := by
  convert IsOpen.preimage (f := (g⁻¹ * · * g)) (by fun_prop) h
  simp [LinearIsometryEquiv.symm_apply_eq]; rfl

theorem finite_translates (h : Unitary.IsSmooth π f) {Q : Set Γ} (c : IsCompact Q) : ((π · f) '' Q).Finite := by
  have := QuotientGroup.discreteTopology (N := stab π f) h
  refine ((c.image (QuotientGroup.continuous_mk (N := stab π f))).finite_of_discrete.image (π ·.out f)).subset ?_
  rintro _ ⟨g, m, rfl⟩
  exact ⟨g, ⟨g, m, rfl⟩, KatoIdentity.rep_out (I := stab π f) (fun _ => id) g⟩

variable (ρ φ) in
def Weak : Prop := ∀ Q : Set Γ, IsCompact Q → ∀ ε > 0, ∃ (J : Type) (_ : Fintype J) (y : J → H'), ∀ g ∈ Q, ‖φ g - ∑ j, cf ρ (y j) g‖ ≤ ε

namespace Weak

theorem comp (h : Weak ρ φ) {p : Δ →* Γ} (c : Continuous p) : Weak (ρ.comp p) (φ ∘ p) := fun Q k ε pos => by simpa [cf] using h _ (k.image c) ε pos

theorem exists_near (h : Weak ρ (cf π f)) (c : IsCompact (I : Set Γ)) (fix : f ∈ fixed π I) (s : Finset J) (z : J → ℂ) (γ : J → Γ) {Q} (k : IsCompact Q) {ε}
    (pos : 0 < ε) : ∃ (J : Type) (_ : Fintype J) (y : J → H'), (∀ j, y j ∈ fixed ρ I) ∧
      ∀ g ∈ Q, ‖cf π (∑ a ∈ s, z a • π (γ a) f) g - ∑ j, cf ρ (∑ a ∈ s, z a • ρ (γ a) (y j)) g‖ ≤ ε := by
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt pos (∑ a ∈ s ×ˢ s, ‖conj (z a.1) * z a.2‖)
  let R := ⋃ a ∈ s ×ˢ s, ((γ a.1)⁻¹ * · * γ a.2) '' Q
  obtain ⟨L, _, y, h⟩ := h (I * R * I) ((c.mul ((s ×ˢ s).isCompact_biUnion fun _ _ => k.image (by fun_prop))).mul c) δ pos
  have near {g} (m : g ∈ R) : ‖cf π f g - ∑ j, cf ρ (proj ρ I (y j)) g‖ ≤ δ := by
    rw [← Complex.norm_conj]; simp only [map_sub, map_sum, cf, inner_conj_symm]
    refine near_proj fun a p => ?_
    rw [← Complex.norm_conj]; simp only [map_sub, map_sum, inner_rep ρ g, inner_conj_symm]
    refine near_proj fun b q => ?_
    simpa only [cf, ← rep_mul, ← inner_rep _ a, fix a p, fix b q, inner_rep ρ g⁻¹, inv_inv] using h (a⁻¹ * g * b) (Set.mul_mem_mul (Set.mul_mem_mul (inv_mem p) m) q)
  refine ⟨L, ‹_›, _, fun j => proj_mem ρ I (y j), fun g m => le_trans ?_ lt.le⟩
  simp only [matrixCoeff_sum]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a p => ?_
  rw [← Finset.mul_sum, ← mul_sub]
  exact norm_mul_le_of_le le_rfl (near (Set.mem_biUnion p ⟨g, m, rfl⟩))

theorem of_mem (h : Weak ρ (cf π f)) {x} (m : x ∈ (Submodule.span ℂ (Set.range (π · f))).topologicalClosure) : Weak ρ (cf π x) := fun Q c ε pos => by
  obtain ⟨y, lt, m⟩ := mem_closure_iff.1 m {y | ‖x - y‖ * ‖x‖ + ‖y‖ * ‖x - y‖ < ε / 2}
    (isOpen_lt (by fun_prop) continuous_const) (by simpa)
  obtain ⟨z, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
  obtain ⟨J, _, w, -, near⟩ := h.exists_near (I := ⊥) isCompact_singleton (by simp [fixed]) z.support z id c (half_pos pos)
  refine ⟨J, ‹_›, fun j => ∑ a ∈ z.support, z a • ρ a (w j), fun g m => ?_⟩
  have a := near g m
  rw [show ∑ a ∈ z.support, z a • π (id a) f = y from e] at a
  have b := norm_add_le_of_le (norm_inner_le_norm (𝕜 := ℂ) (x - y) (π g x)) (norm_inner_le_norm y (π g (x - y)))
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, map_sub, inner_sub_left, inner_sub_right, sub_add_sub_cancel] at b
  exact (norm_sub_le_norm_sub_add_norm_sub _ (cf π y g) _).trans ((add_le_add (b.trans (le_of_lt lt)) a).trans (add_halves ε).le)

theorem all (h : Weak ρ (cf π f)) (irr : Unitary.IsIrreducible π) (ne : f ≠ 0) (x) : Weak ρ (cf π x) := by
  let V := Submodule.span ℂ (Set.range (π · f))
  have stable (g) : V ≤ V.comap (op π g).1 := Submodule.span_le.2 (Set.range_subset_iff.2 fun h => Submodule.subset_span ⟨g * h, by simp⟩)
  have dense := (irr V.topologicalClosure isClosed_closure fun g _ m => map_mem_closure (π g).continuous m (stable g)).resolve_left
    ((Submodule.ne_bot_iff _).2 ⟨f, subset_closure (Submodule.subset_span ⟨1, by simp⟩), ne⟩)
  exact h.of_mem (dense.ge Submodule.mem_top)

end Weak

section
variable {X : Type} [MeasurableSpace X] [MulAction Δ X] [MeasurableConstSMul Δ X] {m : Measure X} [SMulInvariantMeasure Δ X m]

omit [TopologicalSpace Δ] in
theorem matrixCoeff_regular_eq_integral {y : Lp ℂ 2 m} {φ} (e : y =ᵐ[m] φ) (g : Δ) : cf (regular Δ m) y g = ∫ x, conj (φ x) * φ (g⁻¹ • x) ∂m := integral_congr_ae <| by
  filter_upwards [e, coe_regular g y, (measurePreserving_smul g⁻¹ m).quasiMeasurePreserving.ae e] with x a b c
  simp [a, b, c, mul_comm]

omit [TopologicalSpace Δ] in
theorem isWeaklyIn_iff (j : Γ →* Δ) : Unitary.IsWeaklyIn π m (j · • ·) ↔ ∀ f, Weak ((regular Δ m).comp j) (cf π f) := by
  refine ⟨fun h f Q c ε pos => ?_, fun h f Q c ε pos => ?_⟩
  · obtain ⟨k, φ, p, h⟩ := h f Q c ε pos
    simp only [map_inv, ← matrixCoeff_regular_eq_integral (p _).coeFn_toLp] at h
    exact ⟨Fin k, inferInstance, fun j => (p j).toLp, fun g m => (h g m).le⟩
  obtain ⟨J, _, y, h⟩ := h f Q c _ (half_pos pos)
  refine ⟨_, fun j => y ((Fintype.equivFin J).symm j), fun _ => Lp.memLp _, fun g m => lt_of_eq_of_lt ?_ ((h g m).trans_lt (half_lt_self pos))⟩
  simp only [map_inv, ← matrixCoeff_regular_eq_integral .rfl, ← (Fintype.equivFin J).symm.sum_comp]; rfl

end
end ArthurParameters.Ramified.Tempered
