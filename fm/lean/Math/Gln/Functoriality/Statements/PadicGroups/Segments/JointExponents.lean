import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.JointExponentGeometricLemma
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis.Jac Module LocalHarmonicAnalysis.SquareIntegrableExponents
section abs
variable {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def opL (π : Representation ℂ G V) (L : List (G × ℂ[X])) : Module.End ℂ V := (L.map fun q => aeval (π q.1) q.2).prod
def PolynomialListNonvanishing (ev : G → ℂ → Prop) (L : List (G × ℂ[X])) : Prop := ∀ q ∈ L, ∃ c, ev q.1 c ∧ q.2.eval c ≠ 0
def IsJointExponent (π : Representation ℂ G V) (U : Subgroup G) (ev : G → ℂ → Prop) : Prop :=
  ∀ L, PolynomialListNonvanishing ev L → ¬ ∀ y, opL π L y ∈ cv π U
variable {π : Representation ℂ G V} {τ : Representation ℂ G W} {U : Subgroup G} {ev : G → ℂ → Prop}
theorem operatorList_cons (q L y) : opL π (q :: L) y = aeval (π q.1) q.2 (opL π L y) := by simp [opL]
theorem operatorList_append (L L' y) : opL π (L ++ L') y = opL π L (opL π L' y) := by simp [opL]
theorem isJointExponent_of_linearForm {l : V →ₗ[ℂ] ℂ} (l0 : l ≠ 0) (h1 : ∀ u ∈ U, ∀ y, l (π u y) = l y)
    (h2 : ∀ g c, ev g c → ∀ y, l (π g y) = c * l y) : IsJointExponent π U ev := fun L ok hL => by
  obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
  have : ∀ L, PolynomialListNonvanishing ev L → l (opL π L y) ≠ 0 := fun L => by
    induction L with
    | nil => intro _; simpa [opL] using hy
    | cons q L ih =>
      intro ok
      obtain ⟨c, c1, c2⟩ := ok q (by simp)
      rw [operatorList_cons, aeval_eig (C := ⊤) (by simp) (fun y _ => h2 _ c c1 y) _ _ trivial]
      exact mul_ne_zero c2 (ih fun q hq => ok q (by simp [hq]))
  exact this L ok (map_eq_zero_of_mem_coinvariantKernel h1 (hL y))
theorem lowerL (C : ℕ → Submodule ℂ V) (N : ℕ)
    (h : ∀ i < N, ∃ q : G × ℂ[X], (∃ c, ev q.1 c ∧ q.2.eval c ≠ 0) ∧ ∀ y ∈ C (i + 1), aeval (π q.1) q.2 y ∈ C i) :
    ∃ L, PolynomialListNonvanishing ev L ∧ ∀ y ∈ C N, opL π L y ∈ C 0 := by
  induction N with
  | zero => exact ⟨[], by simp [PolynomialListNonvanishing], by simp [opL]⟩
  | succ N ih =>
    obtain ⟨p, a, b⟩ := ih fun i hi => h i (by omega)
    obtain ⟨q, c, d⟩ := h N (by omega)
    refine ⟨p ++ [q], fun z hz => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.1 hz with k | k
      · exact a z k
      · rw [List.mem_singleton.1 k]; exact c
    · rw [operatorList_append, operatorList_cons]; exact b _ (d y hy)
def GeneralisedEigenvalueModulo (C : Submodule ℂ V) (T : Module.End ℂ V) (ζ : ℂ) : Prop := ∃ N : ℕ, ∀ y, ((T - ζ • 1) ^ N) y ∈ C
theorem GeneralisedEigenvalueModulo.mul {C : Submodule ℂ V} {T T' : Module.End ℂ V} {ζ ζ' : ℂ} (cm : Commute T T') (h : GeneralisedEigenvalueModulo C T ζ) (h' : GeneralisedEigenvalueModulo C T' ζ') :
    GeneralisedEigenvalueModulo C (T * T') (ζ * ζ') := by
  obtain ⟨N, a⟩ := h
  obtain ⟨M, b⟩ := h'
  have c1 : Commute (T' - ζ' • 1) T := cm.symm.sub_left ((Commute.one_left T).smul_left _)
  have c2 : Commute (T' - ζ' • 1) (T - ζ • 1) := c1.sub_right ((Commute.one_right _).smul_right _)
  have c3 : Commute T (T - ζ • 1) := (Commute.refl T).sub_right ((Commute.one_right _).smul_right _)
  have c4 : Commute ((T' - ζ' • 1) * T) (ζ' • (T - ζ • 1)) := (c2.mul_left c3).smul_right _
  have e : T * T' - (ζ * ζ') • 1 = (T' - ζ' • 1) * T + ζ' • (T - ζ • 1) := by
    rw [sub_mul, ← cm.eq, smul_sub, smul_smul, mul_comm ζ' ζ]; simp
  refine ⟨N + M, fun y => ?_⟩
  rw [e, c4.add_pow, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun m hm => ?_
  by_cases k : M ≤ m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le k
    rw [c1.mul_pow, pow_add, mul_assoc, mul_assoc, mul_assoc, Module.End.mul_apply]; exact b _
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show N ≤ N + M - m by omega)
    rw [(c4.pow_pow _ _).eq, hr, _root_.smul_pow, pow_add (T - ζ • 1), smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc,
      LinearMap.smul_apply, Module.End.mul_apply]
    exact C.smul_mem _ (a _)
theorem GeneralisedEigenvalueModulo.ex {g : G} {ζ z : ℂ} (h : GeneralisedEigenvalueModulo (cv π U) (π g) ζ) (e : Ex π U g z) : ζ = z := by
  obtain ⟨N, a⟩ := h
  have := e ((X - C ζ) ^ N) fun y => by simpa [Algebra.algebraMap_eq_smul_one] using a y
  simp only [eval_pow, eval_sub, eval_X, eval_C] at this
  exact (sub_eq_zero.1 (pow_eq_zero_iff'.1 this).1).symm
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem IsJointExponent.inj (hU : IsExhaustedByCompactSubgroups U) (hs : Smooth π) (hs' : Smooth τ) {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) (i : Function.Injective T)
    (h : IsJointExponent π U ev) : IsJointExponent τ U ev := fun L ok hp => h L ok fun y => mem_coinvariantKernel_of_injective hU hs hs' e i (by
  have : ∀ L y, T (opL π L y) = opL τ L (T y) := fun L y => by
    induction L with
    | nil => simp [opL]
    | cons q L ih => rw [operatorList_cons, operatorList_cons, aeval_int (C := ⊤) (by simp) (e q.1) _ _ trivial, ih]
  rw [this]; exact hp _)
end abs
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {μ ν lam κ x : Fin n → ℤ} {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W} {z : ℂ}
def IsDiagonalElement₆ (D : JD v (Fin n) G) (g : G) (c : Fin n → Fv F v) : Prop := (D.φ g).val = diagonal c
theorem IsDiagonalElement₆.lev {g c} (h : IsDiagonalElement₆ D g c) (κ) : g ∈ D.L κ :=
  mem_weightLeviGL.2 fun a b e => by rw [h]; exact diagonal_apply_ne _ fun e' => e (by rw [e'])
theorem diagonal_torus_uniformizer_pow (h : IsLeviSubgroupDatum D ν) (x) : IsDiagonalElement₆ D (D.t x) fun a => (unif v ^ x a).val := by
  rw [IsDiagonalElement₆, D.φ_t (h.all _), uniformizerTorus_val]
theorem IsDiagonalElement₆.comm (gt : IsLeviSubgroupDatum D ν) {g c} (h : IsDiagonalElement₆ D g c) (hc : ∀ a b, ν a = ν b → κ a = κ b → c a = c b) {l} (hl : l ∈ D.L κ) :
    g * l = l * g := D.emb.injective (Units.ext (Matrix.ext fun a b => by
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, h, diagonal_mul, mul_diagonal]
  by_cases e : ν a = ν b
  · by_cases e' : κ a = κ b
    · rw [hc a b e e', mul_comm]
    · rw [mem_weightLeviGL.1 hl a b e']; simp
  · rw [D.blk l a b fun r => e ((gt.r a b).1 r)]; simp))
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem mod_K (gt : IsLeviSubgroupDatum D ν) {g c} (h : IsDiagonalElement₆ D g c) (hK : g ∈ D.K) (κ l) :
    (hm (D.U κ ⊓ D.P l)).map (fun x => g⁻¹ * x * g) = (1 : ℝ≥0) • hm (D.U κ ⊓ D.P l) := by
  have cW := (D.U_closed κ).inter (D.P_closed l)
  have p := D.L_le _ (h.lev l)
  refine mod_one (haarMeasure_subgroup_spec cW ((gt.big _).sub cW inf_le_left)) cW (fun x => and_congr (norm_iff (D.conj_mem_unipotentRadical₂ κ) (D.L_le _ (h.lev κ)) x) ?_)
    D.K_open D.K_cpt hK
  exact (((D.P l).mul_mem_cancel_right p).trans ((D.P l).mul_mem_cancel_left ((D.P l).inv_mem p))).symm
end AdmissibleField.JointExponentGeometricLemma
