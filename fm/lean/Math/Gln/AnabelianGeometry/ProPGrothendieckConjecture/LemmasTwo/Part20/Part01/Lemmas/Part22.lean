import Mathlib

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Module
theorem exists_linearForm_det_map_ne_zero {K L : Type} [Field K] [Infinite K] [Field L] [Algebra K L] {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι L) (h : X.det ≠ 0) : ∃ f : L →ₗ[K] K, (X.map f).det ≠ 0 := by
  let E : Submodule K L := Submodule.span K (Set.range fun z : ι × ι => X z.1 z.2)
  have : Module.Finite K E := Module.Finite.span_of_finite K (Set.finite_range _)
  let b := Module.finBasis K E
  have m : ∀ i j, X i j ∈ E := fun i j => Submodule.subset_span ⟨(i, j), rfl⟩
  have hq : ∀ i j, X i j = ∑ t, b.repr ⟨X i j, m i j⟩ t • (b t : L) := fun i j =>
    (congrArg Subtype.val (b.sum_repr ⟨X i j, m i j⟩)).symm.trans (by rw [Submodule.coe_sum]; rfl)
  let A : Matrix ι ι (MvPolynomial (Fin (finrank K E)) K) := Matrix.of fun i j => ∑ t, MvPolynomial.C (b.repr ⟨X i j, m i j⟩ t) * MvPolynomial.X t
  have e1 : MvPolynomial.aeval (fun t => (b t : L)) A.det = X.det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    conv_rhs => rw [hq i j]
    simp [A, Algebra.smul_def]
  have ne : A.det ≠ 0 := fun o => h (by rw [← e1, o, map_zero])
  obtain ⟨c, hc⟩ : ∃ c : Fin (finrank K E) → K, MvPolynomial.eval c A.det ≠ 0 := by
    by_contra! n
    exact ne (MvPolynomial.funext fun x => by rw [n x, map_zero])
  obtain ⟨f, hf⟩ := (b.constr K c : E →ₗ[K] K).exists_extend
  refine ⟨f, ?_⟩
  convert hc using 1
  rw [RingHom.map_det]
  congr 1
  ext i j
  have : f (X i j) = b.constr K c ⟨X i j, m i j⟩ := LinearMap.congr_fun hf ⟨X i j, m i j⟩
  simp [A, this, Basis.constr_apply_fintype, Basis.equivFun_apply]
theorem exists_det_values_ne_zero_of_linearIndependent {L I ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (w : ι → I → L) (h : LinearIndependent L w) : ∃ u : ι → I, (Matrix.of fun i a => w i (u a)).det ≠ 0 := by
  let Λ : I → ι → L := fun u i => w i u
  have sp : Submodule.span L (Set.range Λ) = ⊤ := by
    by_contra n
    obtain ⟨φ, φ0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have z := Fintype.linearIndependent_iff.1 h (fun i => φ fun j => if i = j then 1 else 0) (funext fun u => by
      have := LinearMap.mem_ker.1 (le (Submodule.subset_span ⟨u, rfl⟩))
      rw [LinearMap.pi_apply_eq_sum_univ φ] at this
      simpa [Λ, Finset.sum_apply, mul_comm] using this)
    exact φ0 (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ φ v]; simp [z])
  obtain ⟨b, hb, sb, li⟩ := exists_linearIndependent L (Set.range Λ)
  let B := Basis.mk li (by rw [Subtype.range_coe, sb, sp])
  have : Finite b := Module.Finite.finite_basis B
  have e := (Finite.equivFinOfCardEq ((Module.finrank_eq_nat_card_basis B).symm.trans (Module.finrank_fintype_fun_eq_card L))).trans (Fintype.equivFin ι).symm
  choose u hu using fun a => hb (e.symm a).2
  refine ⟨u, ?_⟩
  have r : LinearIndependent L (Matrix.of fun a i => w i (u a)).row := by
    have := li.comp e.symm e.symm.injective
    rwa [show (Subtype.val ∘ e.symm : ι → ι → L) = (Matrix.of fun a i => w i (u a)).row from funext fun a => (hu a).symm] at this
  rw [← Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 r)).ne_zero
theorem finite_of_linearIndependent_bound {K M : Type} [Field K] [AddCommGroup M] [Module K M] (n : ℕ) (h : ∀ m (v : Fin m → M), LinearIndependent K v → m ≤ n) : Module.Finite K M := by
  rw [← Module.rank_lt_aleph0_iff]
  refine lt_of_le_of_lt (rank_le (n := n) fun s li => ?_) Cardinal.natCast_lt_aleph0
  exact h _ _ (li.comp s.equivFin.symm s.equivFin.symm.injective)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
