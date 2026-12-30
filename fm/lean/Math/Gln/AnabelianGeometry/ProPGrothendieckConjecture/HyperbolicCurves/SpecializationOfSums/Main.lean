import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts
theorem sq_spec (sp : CountableConstantsSpecialise) {k C I P : Type} [Field k] [IsAlgClosed k] [Uncountable k] [Field C] [Algebra k C] [Countable I]
    (n : I → ℕ) (a : ∀ j, Fin (n j) → C) (w : ∀ j, Fin (n j) → P → k) (b : I × P → C) (hb : ∀ u, b u = ∑ i, a u.1 i * algebraMap k C (w u.1 i u.2))
    (f₀ : MvPolynomial (I × P) k) (h0 : MvPolynomial.aeval b f₀ ≠ 0) :
    ∃ c : ∀ j, Fin (n j) → k, MvPolynomial.eval (fun u => ∑ i, c u.1 i * w u.1 i u.2) f₀ ≠ 0 ∧
      ∀ f : MvPolynomial (I × P) k, MvPolynomial.aeval b f = 0 → MvPolynomial.eval (fun u => ∑ i, c u.1 i * w u.1 i u.2) f = 0 := by
  let A : Set C := insert (MvPolynomial.aeval b f₀)⁻¹ (Set.range fun x : Σ j, Fin (n j) => a x.1 x.2)
  obtain ⟨φ⟩ := sp k C A ((Set.countable_range _).insert _)
  let a' : ∀ j, Fin (n j) → Algebra.adjoin k A := fun j i => ⟨a j i, Algebra.subset_adjoin (Or.inr ⟨⟨j, i⟩, rfl⟩)⟩
  let b' : I × P → Algebra.adjoin k A := fun u => ∑ i, a' u.1 i * algebraMap k _ (w u.1 i u.2)
  have h1 : ∀ f : MvPolynomial (I × P) k, ((MvPolynomial.aeval b' f : Algebra.adjoin k A) : C) = MvPolynomial.aeval b f := fun f => by
    have : (fun u => (Algebra.adjoin k A).val (b' u)) = b := funext fun u => by
      rw [hb]; simp [b', a']
    rw [← this, ← MvPolynomial.comp_aeval_apply]; rfl
  have h2 : ∀ f : MvPolynomial (I × P) k, φ (MvPolynomial.aeval b' f) = MvPolynomial.eval (fun u => ∑ i, φ (a' u.1 i) * w u.1 i u.2) f := fun f => by
    have : (fun u => φ (b' u)) = fun u => ∑ i, φ (a' u.1 i) * w u.1 i u.2 := funext fun u => by
      simp only [b', map_sum, map_mul, AlgHom.commutes]; rfl
    rw [MvPolynomial.comp_aeval_apply, this]; rfl
  refine ⟨fun j i => φ (a' j i), ?_, fun f hf => ?_⟩
  · rw [← h2]
    have : MvPolynomial.aeval b' f₀ * ⟨(MvPolynomial.aeval b f₀)⁻¹, Algebra.subset_adjoin (Or.inl rfl)⟩ = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, h1]; exact mul_inv_cancel₀ h0)
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, this, map_one])
  · rw [← h2, show MvPolynomial.aeval b' f = 0 from Subtype.ext (by rw [h1, hf]; rfl), map_zero]
theorem sq_of (sp : CountableConstantsSpecialise) : CountableFamilySpecialisation := by
  intro p _ X hp t B I _ b f₀ hb h0
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  choose n a G hG using hb
  obtain ⟨c, h1, h2⟩ := sq_spec sp n a (fun j i (V : X.PP t Bᶜ) => X.ev V (G j i)) b.uncurry (fun u => (hG u.1 u.2).2) f₀ h0
  have hm : ∀ j i (V : X.PP t Bᶜ), X.c (c j i) * G j i ∈ V.1 := fun j i V => mul_mem (bas_c_mem V.2.1 _) ((hG j V).1 i)
  have he : (fun u : I × X.PP t Bᶜ => X.ev u.2 (∑ i, X.c (c u.1 i) * G u.1 i)) = fun u => ∑ i, c u.1 i * X.ev u.2 (G u.1 i) := funext fun u => by
    rw [bas_ev_sum ev_holds₂ hp u.2.2.1 _ fun i _ => hm _ i _]
    exact Finset.sum_congr rfl fun i _ => bas_ev_c_mul ev_holds₂ hp u.2.2.1 _ ((hG _ _).1 i)
  refine ⟨fun j => ∑ i, X.c (c j i) * G j i, fun j V hV => sum_mem fun i _ => hm j i ⟨V, hV⟩, ?_, ?_⟩
  · rw [he]; exact h1
  · rw [he]; exact h2
end ProPGrothendieck.HyperbolicCurves
