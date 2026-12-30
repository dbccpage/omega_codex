import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.MirabolicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.TwistedWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Translation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates GeneralLinearForms.Proofs₂.WhittakerSeriesGluing

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem nm2 {u u' v : Pl k} (h : v ∉ ((({u, u'} : Finset (Pl k)) : Finset (Pl k)) : Set (Pl k))) : v ≠ u ∧ v ≠ u' := by
  simpa [not_or] using h

theorem archComponent_eq_one_of_near₃ {S : Set (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem on_mul {T : Finset (Pl k)} {x y : G k n} (hx : IsTrivialOffPlaces T x) (hy : IsTrivialOffPlaces T y) : IsTrivialOffPlaces T (x * y) :=
  ⟨by rw [map_mul, hx.1, hy.1, one_mul], fun v hv => by rw [map_mul, hx.2 v hv, hy.2 v hv, one_mul]⟩

theorem on_mono {T T' : Finset (Pl k)} (h : T ⊆ T') {x : G k n} (hx : IsTrivialOffPlaces T x) : IsTrivialOffPlaces T' x :=
  ⟨hx.1, fun v hv => hx.2 v fun e => hv (by exact_mod_cast h (by exact_mod_cast e))⟩

theorem part (C : AdelicGLComponentProperties k n) {u u' : Pl k} (hne : u ≠ u') (g : G k n) : IsTrivialOffPlaces {u, u'} (finitePlaceEmbedding u (gv u g) * finitePlaceEmbedding u' (gv u' g)) ∧
    gv u (finitePlaceEmbedding u (gv u g) * finitePlaceEmbedding u' (gv u' g)) = gv u g ∧ gv u' (finitePlaceEmbedding u (gv u g) * finitePlaceEmbedding u' (gv u' g)) = gv u' g := by
  refine ⟨⟨by rw [map_mul, (C.jF u _).1, (C.jF u' _).1, one_mul], fun v hv => ?_⟩, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := nm2 hv
    rw [map_mul, (C.jF u _).2.2 v h1, (C.jF u' _).2.2 v h2, one_mul]
  · rw [map_mul, (C.jF u _).2.1, (C.jF u' _).2.2 u hne, mul_one]
  · rw [map_mul, (C.jF u' _).2.1, (C.jF u _).2.2 u' hne.symm, one_mul]

theorem on_eq (C : AdelicGLComponentProperties k n) {u u' : Pl k} (hne : u ≠ u') {x : G k n} (hx : IsTrivialOffPlaces {u, u'} x) : x = finitePlaceEmbedding u (gv u x) * finitePlaceEmbedding u' (gv u' x) := by
  obtain ⟨h1, h2, h3⟩ := part C hne x
  refine C.ext _ _ (by rw [hx.1, h1.1]) fun v => ?_
  by_cases e : v = u
  · subst e; rw [h2]
  by_cases e' : v = u'
  · subst e'; rw [h3]
  have hv : v ∉ ((({u, u'} : Finset (Pl k)) : Finset (Pl k)) : Set (Pl k)) := by simp [e, e']
  rw [hx.2 v hv, h1.2 v hv]

section
variable {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ}

theorem apply_eq_sh_of_spl (hS : Spl S u u' a sh shT ω) {x : G k (m + 1)} (hx : IsTrivialOffPlaces {u, u'} x) : ω x = sh x := by
  have : shT x = 1 := by
    rw [← hS.hT.one]
    refine hS.hT.dep x 1 fun v hv => ?_
    rw [map_one]
    refine hx.2 v fun e => hv ?_
    have e' : v ∈ ({u, u'} : Finset (Pl k)) := by exact_mod_cast e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e' ⊢
    tauto
  rw [hS.mul, this, one_mul]

theorem apply_uni_mul_eq_psi_mul (C : AdelicGLComponentProperties k (m + 1)) (hS : Spl S u u' a sh shT ω) (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') (y g : G k (m + 1)) (hy : Uni y) (hy' : IsTrivialOffPlaces {u, u'} y) :
    ω (y * g) = psi (sup 0 y) * ω g := by
  obtain ⟨h1, h2, h3⟩ := part C hne g
  rw [hS.dep g _ h2.symm h3.symm, hS.dep (y * g) (y * (finitePlaceEmbedding u (gv u g) * finitePlaceEmbedding u' (gv u' g))) (by rw [map_mul, map_mul, h2]) (by rw [map_mul, map_mul, h3]),
    apply_eq_sh_of_spl hS h1, apply_eq_sh_of_spl hS (on_mul hy' h1), hS.hs.typ y _ hy hy'.1 fun v hv => hy'.2 v fun e => ?_]
  · simp
  · have e' : v ∈ ({u, u'} : Finset (Pl k)) := by exact_mod_cast e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e'
    rcases e' with rfl | rfl
    · exact hu hv
    · exact hu' hv

theorem weight_mul_maximalCompact (C : AdelicGLComponentProperties k (m + 1)) (hS : Spl S u u' a sh shT ω) (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') (g κ : G k (m + 1)) (hκ : IsTrivialOffPlaces {u, u'} κ)
    (k1 : gv u κ ∈ KO u (m + 1)) (k2 : gv u' κ ∈ KO u' (m + 1)) : ω (g * κ) = ω g := by
  obtain ⟨h1, h2, h3⟩ := part C hne g
  rw [hS.dep g _ h2.symm h3.symm, hS.dep (g * κ) ((finitePlaceEmbedding u (gv u g) * finitePlaceEmbedding u' (gv u' g)) * κ) (by rw [map_mul, map_mul, h2]) (by rw [map_mul, map_mul, h3]),
    apply_eq_sh_of_spl hS h1, apply_eq_sh_of_spl hS (on_mul h1 hκ)]
  conv_lhs => rw [on_eq C hne hκ, ← mul_assoc]
  rw [(hS.hs.sat u' hu').1.2.1 _ k2, (hS.hs.sat u hu).1.2.1 _ k1]
end

theorem lev_sum {ι : Type} (T : Set (Pl k)) (s : Finset ι) (f : ι → G k n → ℂ) (h : ∀ i ∈ s, ∃ M, IsModulus₂ T M ∧ Lev T M (f i)) :
    ∃ M, IsModulus₂ T M ∧ Lev T M fun g => ∑ i ∈ s, f i g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, modulus_one₃ T, fun y g _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨M1, hM1, h1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨M2, hM2, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨M1 * M2, modulus_mul₄ hM1 hM2, fun y g hy => ?_⟩
    have n1 : Near T 0 M1 y := near_mono hy fun v => by
      rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hM2.2.1 v)
    have n2 : Near T 0 M2 y := near_mono hy fun v => by
      rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hM1.2.1 v)
    show ∑ i ∈ insert a s, f i (g * y) = ∑ i ∈ insert a s, f i g
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1 y g n1]
    exact congrArg _ (h2 y g n2)

end GeneralLinearForms.Proofs₂.CutoffFinitePlaces
