import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.KFiniteVectors
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT.Bd
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath ContinuousLinearMap
open LocalHarmonicAnalysis.GlobalFlathSymplectic hiding ArchimedeanSymplecticGroup ArchimedeanMaximalCompactSp
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
def BoundedVectors (π : Cusp K (Fin n)) : Submodule ℂ π.1 where
  carrier := {ψ | ∃ C, ∀ g, ‖ψ.1 g‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun g => (norm_add_le _ _).trans (add_le_add (h g) (h' g))⟩
  smul_mem' := fun c _ ⟨C, h⟩ => ⟨‖c‖ * C, fun g => by
    simpa using mul_le_mul_of_nonneg_left (h g) (norm_nonneg c)⟩
set_option maxHeartbeats 1000000 in
theorem mem_map_bounded_of_kFinite (D : Dat π) (T : Tp K n) (hd : Dense (((BoundedVectors π).map D.i : Submodule ℂ D.E.E) : Set D.E.E)) {x}
    (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : x ∈ (BoundedVectors π).map D.i := by
  obtain ⟨E, ip, -, P⟩ := D.pk (flI T)
  have k2 : ∀ b ∈ Kf K (Fin n), MonoidHom.inr (ArchimedeanGeneralLinear K n) _ b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩
  have k1 : ∀ b ∈ ArchimedeanMaximalCompactGL K n, MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨hb, one_mem _⟩
  obtain ⟨J, Jo, -, hJ⟩ := T.1 _ (inter_mem (D.sm (flI T) (T.2.mem_nhds (one_mem _)) k2 hx) (T.2.mem_nhds (one_mem _)))
  obtain ⟨m, e, -, -, -, h⟩ := P.basis J Jo
  choose W w1 w2 using fun b => exists_finiteDimensional_commutant_orbit (archimedeanMatrixGroup K n) E (u := adjoint (e b).1 x) (hx.map (π' := ur E)
    (adjoint (e b).1).toLinearMap fun k hk => ⟨_, k1 k hk, (adj_tw _ _ _ ((e b).2.1 k) _).symm⟩)
  have := isCompact_iff_compactSpace.1 (isCompact_adelicMaximalCompact₄ (K := K) (n := n))
  refine mem_of D.E isCompact_adelicMaximalCompact₄ (normalizedHaar _ univ) (R := (BoundedVectors π).map D.i) hd ?_ hx
    (W := ⨆ a, ⨆ b, (W b).map (e a).1.toLinearMap) fun c hc => ?_
  · rintro α hα _ ⟨φ, ⟨C, hC⟩, rfl⟩
    obtain ⟨ψ, e1, e⟩ := D.conv (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (normalizedHaar _ univ) _ continuous_subtype_val α hα φ
    refine ⟨ψ, ?_, e.trans (by simp [fun k : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => tG_eq_zero_of_mem_KA k.2])⟩
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hα.continuousOn
    refine ⟨M * C * (normalizedHaar (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) univ).real univ, fun g => ?_⟩
    rw [e1]
    exact norm_integral_le_of_norm_le_const (.of_forall fun k => by
      rw [norm_mul]
      exact mul_le_mul (hM k (mem_univ _)) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hM k (mem_univ _))))
  · rw [← h (c x) fun k hk => by rw [← hc _ (k2 _ (hJ hk).2), (hJ hk).1]]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← h x fun k hk => (hJ hk).1, map_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b
      ⟨_, w2 b (adjoint (e a).1 ∘L c ∘L (e b).1) fun k hk y => ?_, rfl⟩)
    show adjoint (e a).1 (c ((e b).1 _)) = _
    rw [(e b).2.1, hc _ (k1 k hk), adj_tw _ _ _ ((e a).2.1 k)]; rfl
theorem dense_boundedVectors_of_ne_zero (D : Dat π) (h0 : ∃ ψ ∈ BoundedVectors π, ψ ≠ 0) :
    Dense (((BoundedVectors π).map D.i : Submodule ℂ D.E.E) : Set D.E.E) := by
  set R := (BoundedVectors π).map D.i with hR
  have inv : ∀ g, MapsTo (D.E.ρ g) (R : Set D.E.E) R := by
    rintro g _ ⟨φ, ⟨C, hC⟩, rfl⟩
    have m : D.i ⟨rt g φ.1, π.rinv g _ φ.2⟩ ∈ R := ⟨⟨rt g φ.1, π.rinv g _ φ.2⟩, ⟨C, fun x => hC _⟩, rfl⟩
    have := R.smul_mem (Complex.exp (-(D.s * tG g))) m
    rwa [D.eqv, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at this
  rcases D.E.irr R.topologicalClosure R.isClosed_topologicalClosure
    (fun g x hx => map_mem_closure (D.E.ρ g).continuous hx (inv g)) with h | h
  · obtain ⟨ψ, h1, h2⟩ := h0
    have : D.i ψ ∈ R.topologicalClosure := R.le_topologicalClosure ⟨ψ, h1, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact absurd (D.inj (this.trans (map_zero _).symm)) h2
  · exact R.dense_iff_topologicalClosure_eq_top.2 h
theorem lev (D : Dat π) (T : Tp K n) {φ : π.1} (h : φ.1 ∈ π.fin) :
    ∃ U : Subgroup (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)), IsOpen (U : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) ∧
      ∀ u ∈ U, ∀ g, φ.1 (g * ((1 : ArchimedeanGeneralLinear K n), u)) = φ.1 g := by
  have k2 : ∀ b ∈ Kf K (Fin n), MonoidHom.inr (ArchimedeanGeneralLinear K n) _ b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩
  have sm := D.sm (flI T) (T.2.mem_nhds (one_mem _)) k2 ((D.fin_iff φ).1 h)
  let U : Subgroup (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :=
    { carrier := {k | ∀ g, φ.1 (g * ((1 : ArchimedeanGeneralLinear K n), k)) = φ.1 g}
      one_mem' := fun g => by
        show φ.1 (g * 1) = _
        rw [mul_one]
      mul_mem' := fun {a b} ha hb g => by
        have : ((1 : ArchimedeanGeneralLinear K n), a * b) = ((1 : ArchimedeanGeneralLinear K n), a) * ((1 : ArchimedeanGeneralLinear K n), b) := by simp
        rw [this, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have : g = g * ((1 : ArchimedeanGeneralLinear K n), a⁻¹) * ((1 : ArchimedeanGeneralLinear K n), a) := by
          rw [mul_assoc, Prod.mk_mul_mk]; simp
        conv_rhs => rw [this, ha] }
  refine ⟨U, U.isOpen_of_mem_nhds (g := 1) ?_, fun u hu g => hu g⟩
  filter_upwards [sm, T.2.mem_nhds (one_mem _)] with k h1 h2 g
  have e := D.i_K (k2 k h2) φ
  rw [show (ur D.E).ρ (MonoidHom.inr _ _ k) (D.i φ) = D.E.ρ (MonoidHom.inr _ _ k) (D.i φ) from rfl] at h1
  rw [h1] at e
  exact congrFun (congrArg Subtype.val (D.inj e)) g
end GT.Bd
