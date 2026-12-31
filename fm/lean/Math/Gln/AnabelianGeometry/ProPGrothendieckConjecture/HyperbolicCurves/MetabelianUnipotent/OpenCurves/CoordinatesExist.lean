import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.FormalCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Matrix
section
variable {Λ V : Type} [CommRing Λ] [IsDomain Λ] [AddCommGroup V] [Module Λ V] (Z : Submodule Λ V)
theorem exists_coordinates_modulo_line [IsPrincipalIdealRing Λ] {ι : Type} [Finite ι] (ev : V →ₗ[Λ] ι → Λ) (inj : ∀ d ∈ Z, ev d = 0 → d = 0) {δ : V} (m : δ ∈ Z) : ∃ (r : ℕ) (R : V →ₗ[Λ] Fin r → Λ),
    (∀ d ∈ Z, R d = 0 ↔ ∃ a ≠ (0 : Λ), ∃ b : Λ, a • d = b • δ) ∧ ∃ b : Fin r → V, (∀ k, b k ∈ Z) ∧ (Matrix.of fun j k => R (b k) j).det ≠ 0 := by
  let U := (ι → Λ) ⧸ Submodule.span Λ {ev δ}
  let W := U ⧸ Submodule.torsion Λ U
  let q : V →ₗ[Λ] W := (Submodule.torsion Λ U).mkQ ∘ₗ (Submodule.span Λ {ev δ}).mkQ ∘ₗ ev
  have hq : ∀ d ∈ Z, q d = 0 ↔ ∃ a ≠ (0 : Λ), ∃ b : Λ, a • d = b • δ := fun d o => by
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨a, e⟩ => ?_, fun ⟨a, n, b, e⟩ => ⟨⟨a, mem_nonZeroDivisors_of_ne_zero n⟩, ?_⟩⟩
    · obtain ⟨b, f⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk (a.1 • ev d) = 0 from e))
      exact ⟨a, nonZeroDivisors.coe_ne_zero a, b, sub_eq_zero.1 (inj _ (sub_mem (Z.smul_mem _ o) (Z.smul_mem _ m)) (by rw [map_sub, map_smul, map_smul, f, sub_self]))⟩
    · exact (Submodule.Quotient.mk_eq_zero (x := a • ev d) _).2 (Submodule.mem_span_singleton.2 ⟨b, by rw [← map_smul, ← map_smul, e]⟩)
  have : Module.Free Λ W := Module.free_of_finite_type_torsion_free'
  obtain ⟨r, bM, bN, f, a, snf⟩ := (Z.map q).smithNormalForm (Module.Free.chooseBasis Λ W)
  have a0 : ∀ j, a j ≠ 0 := fun j o => bN.ne_zero j (Subtype.ext (by rw [snf, o, zero_smul]; rfl))
  have e : ∀ k j, bM.repr (bN k) (f j) = diagonal a j k := fun k j => by
    classical
    rw [snf, map_smul, bM.repr_self, Finsupp.smul_apply, Finsupp.single_apply, diagonal_apply]
    by_cases o : k = j
    · simp [o]
    · simp [o, Ne.symm o]
  choose b hb b' using fun k => (bN k).2
  refine ⟨r, LinearMap.pi fun j => bM.coord (f j) ∘ₗ q, fun d o => Iff.trans ⟨fun z => ?_, fun z => funext fun j => by simp [z]⟩ (hq d o), b, hb, ?_⟩
  · have s := congrArg Subtype.val (bN.sum_repr ⟨q d, d, o, rfl⟩)
    have t : ∀ j, bN.repr ⟨q d, d, o, rfl⟩ j = 0 := fun j => by
      have := (congrArg (bM.repr · (f j)) s).trans (congrFun z j)
      generalize bN.repr _ = t at this ⊢
      simpa [e, diagonal_apply, a0] using this
    simpa [t] using s.symm
  · rw [show (Matrix.of fun j k => (LinearMap.pi fun j => bM.coord (f j) ∘ₗ q) (b k) j) = diagonal a from Matrix.ext fun j k => (congrArg (bM.repr · (f j)) (b' k)).trans (e k j), det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => a0 j
theorem form_eq_zero_of_spanning_preserves_kernel {r : ℕ} (R : V →ₗ[Λ] Fin r → Λ) (b : Fin r → V) (hb : ∀ k, b k ∈ Z) (d0 : (Matrix.of fun j k => R (b k) j).det ≠ 0) (f : V →ₗ[Λ] Λ) (hf : ∀ d ∈ Z, R d = 0 → f d = 0)
    (H : ∀ B : Matrix (Fin r) (Fin r) Λ, (∀ N, (∀ d ∈ Z, f d = 0 → ∃ d' ∈ Z, ∃ c : Λ, f d' = 0 ∧ c • R d' = N *ᵥ R d) → (B * N).trace = 0) → 3 ≤ r ∧ B = 0) : ∀ d ∈ Z, f d = 0 := by
  intro d₁ m
  by_contra n
  set M := Matrix.of fun j k => R (b k) j with hM
  have w : ∀ d ∈ Z, (f ∘ b) ᵥ* M.adjugate ⬝ᵥ R d = M.det * f d := fun d o => by
    have := hf (M.det • d - ∑ k, (M.adjugate *ᵥ R d) k • b k) (sub_mem (Z.smul_mem _ o) (sum_mem fun k _ => Z.smul_mem _ (hb k))) (by
      rw [map_sub, map_smul, sub_eq_zero, ← one_mulVec (R d), ← smul_mulVec, ← mul_adjugate, ← mulVec_mulVec, one_mulVec, map_sum]
      ext j
      simp [mulVec, dotProduct, hM, mul_comm])
    rw [map_sub, map_smul, sub_eq_zero, map_sum, smul_eq_mul] at this
    rw [this, ← dotProduct_mulVec]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have k : ∀ d ∈ Z, f d = 0 → 3 ≤ r ∧ R d = 0 := fun d o z => (H (vecMulVec (R d) ((f ∘ b) ᵥ* M.adjugate)) fun N h => by
      obtain ⟨d', o', c, z', e⟩ := h d o z
      rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, ← e, dotProduct_smul, w d' o', z', mul_zero, smul_zero]).imp_right fun e =>
    (vecMulVec_eq_zero.1 e).resolve_right fun e => mul_ne_zero d0 n (by rw [← w d₁ m, e, zero_dotProduct])
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 (by have := (k 0 Z.zero_mem (map_zero f)).1; omega)
  have e : f d₁ • M = vecMulVec (R d₁) (f ∘ b) := Matrix.ext fun j i => by
    have := congrFun (k (f d₁ • b i - f (b i) • d₁) (sub_mem (Z.smul_mem _ (hb i)) (Z.smul_mem _ m)) (by simp [mul_comm])).2 j
    simpa [hM, vecMulVec_apply, sub_eq_zero, mul_comm] using this
  have := congrArg det e
  rw [det_vecMulVec, det_smul] at this
  exact mul_ne_zero (pow_ne_zero _ n) d0 this
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {l : Q → ℂ_[p]} {d : Q → ℂ_[p]⟦X⟧} (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l)
include hl
theorem hom_map_one_eq_zero : l 1 = 0 := by simpa using map_mul_of_trivial_cocycle hl 1 1
variable (F : IsFormalCocycle l d)
include F
theorem formalCocycle_one_eq_zero : d 1 = 0 := by simpa [hom_map_one_eq_zero hl, expSeries_zero₃] using F.2 1 1
theorem exists_closed_subgroup_cocycle_zero : ∃ K : Subgroup Q, IsClosed (K : Set Q) ∧ ∀ x, x ∈ K ↔ d x = 0 :=
  ⟨⟨⟨⟨{x | d x = 0}, fun {a b} (u : d a = 0) (v : d b = 0) => show d _ = 0 by rw [F.2, u, v, mul_zero, add_zero]⟩, formalCocycle_one_eq_zero hl F⟩, fun {a} (u : d a = 0) => show d _ = 0 by
    simpa [formalCocycle_one_eq_zero hl F, u] using (F.2 a⁻¹ a).symm⟩, by
    convert isClosed_iInter fun k => isClosed_eq (F.1 k) (continuous_const (y := 0))
    ext x
    exact PowerSeries.ext_iff.trans (by simp), fun _ => Iff.rfl⟩
theorem exists_closed_normal_hom_cocycle_zero : ∃ N : Subgroup Q, IsClosed (N : Set Q) ∧ N.Normal ∧ ∀ x, x ∈ N ↔ l x = 0 ∧ d x = 0 := by
  obtain ⟨K, c, h⟩ := exists_closed_subgroup_cocycle_zero hl F
  let μ : Q →* Multiplicative ℂ_[p] := .mk' (fun x => .ofAdd (l x)) (map_mul_of_trivial_cocycle hl)
  refine ⟨μ.ker ⊓ K, (isClosed_eq (continuousOn_univ.1 hl.2.1) continuous_const).inter c, ⟨fun x o y => ⟨μ.normal_ker.conj_mem x o.1 y, (h _).2 ?_⟩⟩, fun x => and_congr_right' (h x)⟩
  rw [mul_assoc, F.2, F.2, (h x).1 o.2, show l x = 0 from o.1, expSeries_zero₃, zero_add, one_mul, ← F.2, mul_inv_cancel, formalCocycle_one_eq_zero hl F]
theorem pair_eq_of_map_eq_of_vanish_on_ker {P : Type} [Group P] {φ : Q →* P} (h : ∀ x, φ x = 1 → l x = 0 ∧ d x = 0) {x y : Q} (e : φ x = φ y) : l x = l y ∧ d x = d y := by
  obtain ⟨a, b⟩ := h (y⁻¹ * x) (by rw [map_mul, map_inv, e, inv_mul_cancel])
  have u := map_mul_of_trivial_cocycle hl y (y⁻¹ * x)
  have v := F.2 y (y⁻¹ * x)
  rw [mul_inv_cancel_left] at u v
  exact ⟨by rw [u, a, add_zero], by rw [v, b, mul_zero, add_zero]⟩
omit F in
theorem exists_isCohomologyCoordinates [IsTopologicalGroup Q] {s : Finset Q} (h : (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤) : ∃ (r : ℕ) (R : _ →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧), IsCohomologyCoordinates l R :=
  exists_coordinates_modulo_line (formalCocycleModule l) (LinearMap.funLeft _ _ ((↑) : s → Q)) (fun d o z => by
    obtain ⟨K, c, e⟩ := exists_closed_subgroup_cocycle_zero hl o
    exact funext fun x => (e x).1 (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun y m => (e y).2 (congrFun z ⟨y, m⟩)) c (h.ge trivial))) (exp_sub_one_mem_formalCocycleModule hl)
end ProPGrothendieck.HyperbolicCurves
