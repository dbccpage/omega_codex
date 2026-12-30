import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.UnipotentAveraging
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.HaarMeasure.Preservation
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.MatrixEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SupportCuttingStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis

theorem avg {V : Type} [AddCommGroup V] (Λ B : AddSubgroup V) (hle : Λ ≤ B)
    (hfin : ((QuotientAddGroup.mk : V → V ⧸ Λ) '' (B : Set V)).Finite) :
    ∃ T : Finset V, T.Nonempty ∧ (∀ z ∈ T, z ∈ B) ∧ ∀ f : V → ℂ, (∀ z l, l ∈ Λ → f (z + l) = f z) → ∀ d ∈ B,
      ∑ z ∈ T, f (d + z) = ∑ z ∈ T, f z := by
  have ho : ∀ z : V, ∃ l ∈ Λ, ((QuotientAddGroup.mk z : V ⧸ Λ)).out = z + l := by
    intro z
    obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add Λ z
    exact ⟨l.1, l.2, hl⟩
  have hmem : ∀ z, z ∈ hfin.toFinset.image (Quotient.out : V ⧸ Λ → V) ↔ z ∈ B ∧ ((QuotientAddGroup.mk z : V ⧸ Λ)).out = z := by
    intro z
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨l, hl, e⟩ := ho w
      refine ⟨by rw [e]; exact B.add_mem hw (hle hl), ?_⟩
      rw [QuotientAddGroup.out_eq']
    · rintro ⟨hz, e⟩
      exact ⟨_, ⟨z, hz, rfl⟩, e⟩
  refine ⟨hfin.toFinset.image Quotient.out, ⟨((QuotientAddGroup.mk (0 : V) : V ⧸ Λ)).out, (hmem _).2 ⟨?_, ?_⟩⟩, fun z hz => ((hmem z).1 hz).1, ?_⟩
  · obtain ⟨l, hl, e⟩ := ho 0
    rw [e]; exact B.add_mem B.zero_mem (hle hl)
  · rw [QuotientAddGroup.out_eq']
  intro f hf d hd
  refine Finset.sum_nbij (fun z => ((QuotientAddGroup.mk (d + z) : V ⧸ Λ)).out) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨l, hl, e⟩ := ho (d + z)
    refine (hmem _).2 ⟨?_, by rw [QuotientAddGroup.out_eq']⟩
    rw [e]; exact B.add_mem (B.add_mem hd ((hmem z).1 hz).1) (hle hl)
  · intro z hz z' hz' e
    have e1 := congrArg (QuotientAddGroup.mk : V → V ⧸ Λ) e
    simp only [QuotientAddGroup.out_eq', QuotientAddGroup.mk_add, add_right_inj] at e1
    rw [← ((hmem z).1 hz).2, ← ((hmem z').1 hz').2, e1]
  · intro w hw
    refine ⟨((QuotientAddGroup.mk (w - d) : V ⧸ Λ)).out, ?_, ?_⟩
    · obtain ⟨l, hl, e⟩ := ho (w - d)
      refine (hmem _).2 ⟨?_, by rw [QuotientAddGroup.out_eq']⟩
      rw [e]; exact B.add_mem (B.sub_mem ((hmem w).1 hw).1 hd) (hle hl)
    · show ((QuotientAddGroup.mk (d + ((QuotientAddGroup.mk (w - d) : V ⧸ Λ)).out) : V ⧸ Λ)).out = w
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', ← QuotientAddGroup.mk_add, add_sub_cancel, ((hmem w).1 hw).2]
  · intro z _
    obtain ⟨l, hl, e⟩ := ho (d + z)
    rw [e, hf _ _ hl]

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {N : ℕ}

theorem mul_bd (X Y : Matrix (Fin N) (Fin N) K) (x y : ℝ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : ∀ a b, ‖X a b‖ ≤ x) (hy : ∀ a b, ‖Y a b‖ ≤ y) (a b) :
    ‖(X * Y) a b‖ ≤ x * y := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hx a c) (hy c b) (norm_nonneg _) hx0

theorem one_bd (a b : Fin N) : ‖(1 : Matrix (Fin N) (Fin N) K) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem add_bd (x y : K) (r : ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem sub_bd (x y : K) (r : ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r :=
  by rw [sub_eq_add_neg]; exact add_bd _ _ _ hx (by rwa [norm_neg])

def un (M : Matrix (Fin N) (Fin N) K) (h : M * M = 0) : GL (Fin N) K :=
  ⟨1 + M, 1 - M, by rw [add_mul, mul_sub, mul_sub, h]; simp, by rw [sub_mul, mul_add, mul_add, h]; simp⟩

def bal (N : ℕ) (K : Type) [NormedField K] [IsUltrametricDist K] (A : ℝ) (hA : 0 ≤ A) : AddSubgroup (Fin N → K) where
  carrier := {z | ∀ b, ‖z b‖ ≤ A}
  add_mem' := fun h h' b => add_bd _ _ _ (h b) (h' b)
  zero_mem' := fun b => by simpa using hA
  neg_mem' := fun h b => by simpa using h b

theorem finite_image_mk_bal [ProperSpace K] (A r : ℝ) (hA : 0 ≤ A) (hr : 0 < r) :
    ((QuotientAddGroup.mk : (Fin N → K) → (Fin N → K) ⧸ bal N K r hr.le) '' (bal N K A hA : Set (Fin N → K))).Finite := by
  obtain ⟨t, _, ht, hc⟩ := (isCompact_closedBall (0 : Fin N → K) A).finite_cover_balls hr
  refine (ht.image (QuotientAddGroup.mk : (Fin N → K) → (Fin N → K) ⧸ bal N K r hr.le)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ Metric.closedBall (0 : Fin N → K) A := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hA]; exact hz
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hc hz')
  refine ⟨x, hx, ?_⟩
  rw [QuotientAddGroup.eq]
  intro b
  rw [Metric.mem_ball, dist_eq_norm] at hzx
  have := (norm_le_pi_norm (z - x) b).trans hzx.le
  simpa [add_comm, sub_eq_add_neg] using this
end

theorem proper {k : Type} [Field k] [NumberField k] (hB : AdeleComponentProperties k) (v : Pl k) : ProperSpace (v.adicCompletion k) := by
  let := Valued.toNontriviallyNormedField (v.adicCompletion k) (WithZero (Multiplicative ℤ))
  have := GeneralLinearForms.Proofs₂.SphericalMeasureScaling.lc hB v
  exact ProperSpace.of_locallyCompactSpace (v.adicCompletion k)

theorem small {k : Type} [Field k] [NumberField k] (v : Pl k) (δ : ℝ) (hδ : 0 < δ) : ∃ s : v.adicCompletion k, s ≠ 0 ∧ ‖s‖ < δ := by
  obtain ⟨s, hs0, hs⟩ := @NormedField.exists_norm_lt (v.adicCompletion k) (Valued.toNontriviallyNormedField (v.adicCompletion k) (WithZero (Multiplicative ℤ))) δ hδ
  exact ⟨s, norm_pos_iff.1 hs0, hs⟩

end GeneralLinearForms.Proofs₂.SupportCuttingStep
