import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.LeftInverse
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt cont_cAt)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)

abbrev OrbitalBlockMatrix (n r : ℕ) := Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K

example : ProperSpace Q.x.K := inferInstance

theorem c21 {A : Type} [TopologicalSpace A] (f : A → OrbitalBlockMatrix Q n r) (hf : Continuous f) (a : Fin (n - r)) (c : Fin r) :
    Continuous fun x => (f x).toBlocks₂₁ a c :=
  show Continuous fun x => f x (Sum.inr a) (Sum.inl c) from hf.matrix_elem _ _
theorem c22 {A : Type} [TopologicalSpace A] (f : A → OrbitalBlockMatrix Q n r) (hf : Continuous f) (a b : Fin (n - r)) :
    Continuous fun x => (f x).toBlocks₂₂ a b :=
  show Continuous fun x => f x (Sum.inr a) (Sum.inr b) from hf.matrix_elem _ _
theorem c11 {A : Type} [TopologicalSpace A] (f : A → OrbitalBlockMatrix Q n r) (hf : Continuous f) (a b : Fin r) :
    Continuous fun x => (f x).toBlocks₁₁ a b :=
  show Continuous fun x => f x (Sum.inl a) (Sum.inl b) from hf.matrix_elem _ _

theorem cZb {A : Type} [TopologicalSpace A] (f : A → Fin r × Fin (n - j - 1) → Q.x.K) (hf : Continuous f)
    (i : Fin r) (b : Fin (n - r)) : Continuous fun x => OrbitalUnipotentUpperRightBlock Q h (f x) i b := by
  simp only [orbitalUnipotentUpperRightBlock_apply]
  split_ifs
  · exact (continuous_apply _).comp hf
  · exact continuous_const

theorem cYb {A : Type} [TopologicalSpace A] (f : A → (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K)) (hf : Continuous f)
    (a b : Fin (n - r)) : Continuous fun x => OrbitalSectionLowerRightBlock Q h 0 (f x).1 (f x).2 a b := by
  simp only [orbitalSectionLowerRightBlock_apply]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp (continuous_snd.comp hf)
  · exact continuous_const.mul (Q.e.cont.comp ((continuous_apply _).comp (continuous_fst.comp hf)))
  · exact continuous_const

theorem cRm {A : Type} [TopologicalSpace A] (f : A → OrbitalBlockMatrix Q n r) (hf : Continuous f)
    (g : A → Fin r × Fin (n - j - 1) → Q.x.K) (hg : Continuous g) (a b : Fin (n - r)) :
    Continuous fun x => OrbitalRowRecursionMatrix Q h (f x) (g x) a b := by
  simp only [OrbitalRowRecursionMatrix, Matrix.sub_apply, Matrix.mul_apply, QL.entrywiseConjugate, Matrix.map_apply]
  exact (c22 Q f hf a b).sub (continuous_finset_sum _ fun c _ =>
    (c21 Q f hf a c).mul (Q.cont.comp (cZb Q h g hg c b)))

theorem continuous_stepZ : Continuous fun x : OrbitalBlockMatrix Q n r × (Fin r × Fin (n - j - 1) → Q.x.K) => recoverColumnStep Q h hrj h2 x.1 x.2 := by
  refine continuous_pi fun p => ?_
  simp only [recoverColumnStep]
  split_ifs
  · refine Q.cont.comp (((c22 Q _ continuous_fst _ _).sub (continuous_finset_sum _ fun c _ =>
      (c21 Q _ continuous_fst _ _).mul (Q.cont.comp (cZb Q h _ continuous_snd _ _)))).div_const _)
  all_goals exact (((continuous_const.sub (c11 Q _ continuous_fst _ _)).sub (continuous_finset_sum _ fun b _ =>
      (cZb Q h _ continuous_snd _ _).mul (c21 Q _ continuous_fst _ _)))).div_const _

theorem continuous_stepZ_comp {A : Type} [TopologicalSpace A] (f : A → OrbitalBlockMatrix Q n r) (hf : Continuous f)
    (g : A → Fin r × Fin (n - j - 1) → Q.x.K) (hg : Continuous g) :
    Continuous fun x => recoverColumnStep Q h hrj h2 (f x) (g x) := by
  have := (continuous_stepZ Q h hrj h2).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using this

theorem continuous_stepY : Continuous fun x : OrbitalBlockMatrix Q n r × (Fin r × Fin (n - j - 1) → Q.x.K) ×
    ((TYd n r j → Q.y.K) × (TYk n r j → Q.x.K)) => recoverRowStep Q h x.1 x.2.1 x.2.2 := by
  unfold recoverRowStep
  refine Continuous.prodMk (continuous_pi fun d => ?_) (continuous_pi fun e => ?_)
  · refine cont_cAt Q _ ((cRm Q h _ continuous_fst _ (continuous_fst.comp continuous_snd) _ _).add
      (continuous_finset_sum _ fun k _ => (cYb Q h _ (continuous_snd.comp continuous_snd) _ _).mul
        (cRm Q h _ continuous_fst _ (continuous_fst.comp continuous_snd) _ _))).neg
  · refine (((c21 Q _ continuous_fst _ _).add (continuous_finset_sum _ fun k _ =>
      (cYb Q h _ (continuous_snd.comp continuous_snd) _ _).mul (c21 Q _ continuous_fst _ _))).neg).div_const _

theorem continuous_recoverZ : Continuous fun Tm : OrbitalBlockMatrix Q n r => recoverZ Q h hrj h2 Tm := by
  have : ∀ L : ℕ, Continuous fun Tm : OrbitalBlockMatrix Q n r => (recoverColumnStep Q h hrj h2 Tm)^[L] 0 := by
    intro L
    induction L with
    | zero => exact continuous_const
    | succ L ih =>
      simp only [Function.iterate_succ_apply']
      exact continuous_stepZ_comp Q h hrj h2 _ continuous_id _ ih
  exact this _

theorem continuous_stepY_comp {A : Type} [TopologicalSpace A] (f : A → OrbitalBlockMatrix Q n r) (hf : Continuous f)
    (g : A → Fin r × Fin (n - j - 1) → Q.x.K) (hg : Continuous g)
    (q : A → (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K)) (hq : Continuous q) :
    Continuous fun x => recoverRowStep Q h (f x) (g x) (q x) := by
  have := (continuous_stepY Q h).comp (hf.prodMk (hg.prodMk hq))
  simpa only [Function.comp_def] using this

theorem continuous_recoverY {A : Type} [TopologicalSpace A] (f : A → OrbitalBlockMatrix Q n r) (hf : Continuous f)
    (g : A → Fin r × Fin (n - j - 1) → Q.x.K) (hg : Continuous g) :
    Continuous fun x => recoverY Q h (f x) (g x) := by
  have : ∀ L : ℕ, Continuous fun x => (recoverRowStep Q h (f x) (g x))^[L] (0, 0) := by
    intro L
    induction L with
    | zero => exact continuous_const
    | succ L ih =>
      simp only [Function.iterate_succ_apply']
      exact continuous_stepY_comp Q h _ hf _ hg _ ih
  exact this _

theorem continuous_recoverPoint : Continuous fun Tm : OrbitalBlockMatrix Q n r => orbitMapLeftInverse Q h hrj h2 hjn Tm := by
  have hz := continuous_recoverZ Q h hrj h2
  have hy := continuous_recoverY Q h _ continuous_id _ hz
  refine Continuous.prodMk ?_ (hy.fst.prodMk (hy.snd.prodMk hz))
  refine continuous_pi fun p => ?_
  simp only [recoverLowerLeftCoords]
  exact cont_cAt Q _ (continuous_finset_sum _ fun k _ =>
    (cYb Q h _ hy _ _).mul (c21 Q _ continuous_id _ _)).neg

end ArtinGaloisProofs.InertOrbitalIntegrability
