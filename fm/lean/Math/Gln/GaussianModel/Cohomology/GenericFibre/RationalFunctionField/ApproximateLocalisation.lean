import Gln.GaussianModel.Cohomology.GenericFibre.RationalFunctionField.Fractions
import Gln.GaussianModel.Cohomology.GenericFibre.Defs

noncomputable section
namespace GaussianCohomology.Extend
open GaussianFoundations.Laurent Function TensorProduct Module Submodule

variable {R Q M N : Type} [OpField R] [AddCommGroup M] [Module R M] [AddCommGroup N] {ε c : ℝ}

variable (R) in
def wt (m : M) : ℝ := rdim R (R ∙ m)

@[simp] theorem wt_nonneg (m : M) : 0 ≤ wt R m := realModuleDim_nonneg
@[simp] theorem wt_self (x : R) : wt R x = ‖x‖ := realDim_span_singleton x
theorem wt_le {A : Submodule R M} [FinDim R A] {m : M} (h : m ∈ A) : wt R m ≤ rdim R A :=
  realDim_le_of_injective _ (inclusion_injective ((span_singleton_le_iff_mem ..).2 h))
theorem wt_map_le [Module R N] (f : M →ₗ[R] N) (m : M) : wt R (f m) ≤ wt R m :=
  (wt_le (A := (R ∙ m).map f) (mem_map_of_mem (mem_span_singleton_self m))).trans (realDim_le_of_surjective _ (f.submoduleMap_surjective _))
theorem wt_smul_le (x : R) (m : M) : wt R (x • m) ≤ wt R m := wt_le (smul_mem _ x (mem_span_singleton_self m))
theorem wt_smul_le_rank (x : R) (m : M) : wt R (x • m) ≤ ‖x‖ := (wt_map_le (.toSpanSingleton R M m) x).trans (wt_self x).le
@[simp] theorem wt_zero : wt R (0 : M) = 0 := le_antisymm (by simpa using wt_smul_le_rank (0 : R) (0 : M)) (wt_nonneg _)
@[simp] theorem wt_neg (m : M) : wt R (-m) = wt R m := le_antisymm (by simpa using wt_smul_le (-1 : R) m) (by simpa using wt_smul_le (-1 : R) (-m))

theorem wt_add_le (m n : M) : wt R (m + n) ≤ wt R m + wt R n :=
  (wt_map_le ((R ∙ m).subtype.coprod (R ∙ n).subtype) (⟨m, mem_span_singleton_self m⟩, ⟨n, mem_span_singleton_self n⟩)).trans
    ((realDim_le_of_injective _ (injective_subtype _)).trans realModuleDim_prod.le)

theorem wt_sub_le (m n : M) : wt R (m - n) ≤ wt R m + wt R n := by simpa [sub_eq_add_neg] using wt_add_le (R := R) m (-n)
theorem wt_sum_le {ι : Type} (s : Finset ι) (m : ι → M) : wt R (∑ a ∈ s, m a) ≤ ∑ a ∈ s, wt R (m a) := Finset.le_sum_of_subadditive _ wt_zero.le wt_add_le ..

variable [Ring Q] [Module Q N]

structure NearFrac (e : Q →+* R) : Prop where
  dense {n : ℕ} (x : Fin n → R) {ε : ℝ} : 0 < ε → ∃ y, IsUnit y ∧ ∀ a, ∃ p, ‖x a - y * e p‖ < ε
  kill (p : Q) {ε : ℝ} : 0 < ε → ∃ q, q * p = 0 ∧ 1 - ‖e p‖ - ε < ‖e q‖

namespace NearFrac
variable {e : Q →+* R} (h : NearFrac e)
include h

theorem exists_near (f : N →ₛₗ[e] M) {v : M} (m : v ∈ span R (.range f)) (pos : 0 < ε) : ∃ (y : R) (w : N), IsUnit y ∧ wt R (v - y • f w) < ε := by
  obtain ⟨n, x, v, rfl⟩ := mem_span_set'.1 m
  choose w hw using fun a => (v a).2
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt pos n
  obtain ⟨y, u, l⟩ := h.dense x pos
  choose p l using l
  refine ⟨y, ∑ a, p a • w a, u, lt_of_le_of_lt ?_ lt⟩
  simp only [map_sum, map_smulₛₗ, hw, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
  exact (wt_sum_le ..).trans ((Finset.sum_le_sum fun a _ => (wt_smul_le_rank ..).trans (l a).le).trans (by simp))

theorem baer : letI := Module.compHom R e; Baer Q R := by
  let _ := Module.compHom R e
  intro I f
  let F : I →ₛₗ[e] R × R := ⟨⟨fun p => (e p, f p), by simp⟩, fun q p => Prod.ext (map_mul ..) (f.map_smul q p)⟩
  have le (p : I) : ‖f p‖ ≤ ‖e p‖ := le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨q, z, l⟩ := h.kill p pos
    have := rank_sylvester (e q) (f p)
    rw [show e q * f p = f 0 from (f.map_smul q p).symm.trans (congrArg f (Subtype.ext z)), map_zero, norm_zero] at this
    linarith
  let Γ := span R (.range F)
  have inj : (LinearMap.fst R R R ∘ₗ Γ.subtype).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v (z : v.1.1 = 0) =>
    Subtype.ext <| Prod.ext z <| norm_le_zero_iff.1 <| le_of_forall_pos_le_add fun ε pos => by
      obtain ⟨y, p, u, l⟩ := h.exists_near F v.2 (half_pos pos)
      have a : ‖e p‖ < ε / 2 := by simpa [z, F, rank_unit_mul u] using (wt_map_le (.fst R R R) _).trans_lt l
      have b : ‖v.1.2 - y * f p‖ < ε / 2 := by simpa [F] using (wt_map_le (.snd R R R) _).trans_lt l
      linarith [norm_sub_norm_le v.1.2 (y * f p), rank_unit_mul u (f p), le p]
  obtain ⟨g, q⟩ := exists_extend (LinearMap.fst R R R ∘ₗ Γ.subtype) (by rw [inj]; simp) (.snd R R R ∘ₗ Γ.subtype)
  exact ⟨⟨⟨fun p => g (e p), by simp⟩, fun a b => (congrArg g (map_mul e a b)).trans (g.map_smul (e a) (e b))⟩,
    fun p m => LinearMap.congr_fun q ⟨F ⟨p, m⟩, subset_span ⟨_, rfl⟩⟩⟩

theorem exists_smul_eq_zero {m : N} (b : ∀ f : N →ₛₗ[e] R, ‖f m‖ < ε) : ∃ (y : R) (q : Q), IsUnit y ∧ q • m = 0 ∧ ‖1 - y * e q‖ < ε := by
  suffices ∃ q : Q, q • m = 0 ∧ 1 - ‖e q‖ < ε from let ⟨q, z, l⟩ := this; let ⟨y, u, r⟩ := exists_near_inverse (e q); ⟨y, q, u, z, r.trans_lt l⟩
  by_contra! c
  let I := (LinearMap.toSpanSingleton Q N m).ker
  let F : I →ₛₗ[e] R := e.toSemilinearMap.domRestrict I
  have small : rdim R (span R (.range F)) ≤ 1 - ε := realDim_ideal_le fun x hx => le_of_forall_pos_le_add fun η pos => by
    obtain ⟨y, p, u, l⟩ := h.exists_near F hx pos
    have l : ‖x - y * e p‖ < η := (wt_self _).symm.trans_lt l
    linarith [norm_sub_norm_le x (y * e p), rank_unit_mul u (e p), c p p.2]
  obtain ⟨B, le, fin, eq⟩ := exists_closure (span R (.range F))
  obtain ⟨p, mem, fix⟩ := exists_retraction_of_fg (Module.Finite.iff_fg.1 fin)
  let _ := Module.compHom R e
  obtain ⟨f, q⟩ := h.baer.extension_property (I.liftQ (.toSpanSingleton Q N m) le_rfl) (LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ _ _ le_rfl))
    (I.liftQ (.toSpanSingleton Q R (1 - p 1)) fun q z => show e q * (1 - p 1) = 0 by
      rw [mul_sub, ← smul_eq_mul _ (p 1), ← p.map_smul, smul_eq_mul, mul_one, fix (e q) (le (subset_span ⟨⟨q, z⟩, rfl⟩)), sub_self])
  have a : ‖f m‖ < ε := b ⟨f.toAddHom, f.map_smul⟩
  have q : f ((1 : Q) • m) = (1 : Q) • (1 - p 1) := LinearMap.congr_fun q (Submodule.Quotient.mk 1)
  rw [one_smul, one_smul] at q
  rw [q] at a
  linarith [wt_le (mem 1), wt_self (p 1), norm_sub_norm_le 1 (p 1), norm_one (α := R)]

end NearFrac

variable {k K R' σ : Type} [Field k] [Field K] [Algebra k K] [OpField R'] [Algebra k R] [Algebra k R'] [Algebra K R'] [IsScalarTower k K R']
  {i : R →ₒ[k] R'} {t : σ → K}

theorem _root_.GaussianCohomology.Variables.exists_den (v : Variables k t) (c : K) : ∃ p q : MvPolynomial σ k, q.aeval t ≠ 0 ∧ q.aeval t * c = p.aeval t := by
  obtain ⟨p, q, rfl⟩ := v.frac c
  by_cases z : q.aeval t = 0
  exacts [⟨0, 1, by simp [z]⟩, ⟨p, q, z, mul_div_cancel₀ _ z⟩]

variable (i t) in
def evAt : R ⊗[k] MvPolynomial σ k →+* R' := ((ev K i).comp (Algebra.TensorProduct.map (.id k R) (MvPolynomial.aeval t))).toRingHom

@[simp] theorem evAt_tmul (r : R) (p : MvPolynomial σ k) : evAt i t (r ⊗ₜ p) = p.aeval t • i r := ev_tmul ..

theorem nearFrac_evAt (h : IsRational K i) (v : Variables k t) : NearFrac (evAt i t) := by
  let f := Algebra.TensorProduct.map (.id k R) (MvPolynomial.aeval (R := k) t)
  have more {p q} (s s' : MvPolynomial σ k) (e : f (1 ⊗ₜ s) * p = f q) : f (1 ⊗ₜ (s' * s)) * p = f (1 ⊗ₜ s' * q) := by
    rw [map_mul, ← e, ← mul_assoc, ← map_mul]; simp
  have den p : ∃ (s : MvPolynomial σ k) (q : _), s.aeval t ≠ 0 ∧ f (1 ⊗ₜ s) * p = f q := by
    induction p using TensorProduct.inductionOn with
    | tmul r c => obtain ⟨p, s, z, e⟩ := v.exists_den c; exact ⟨s, r ⊗ₜ p, z, by simp [f, e]⟩
    | add x y a b =>
      obtain ⟨s, q, z, e⟩ := a; obtain ⟨s', q', z', e'⟩ := b
      exact ⟨s' * s, _, by simp [z, z'], by rw [mul_add, more s s' e, mul_comm s', more s' s e', ← map_add]⟩
  choose s q z e using den
  have ev_q {p q} {s : MvPolynomial σ k} (e : f (1 ⊗ₜ s) * p = f q) : evAt i t q = algebraMap K R' (s.aeval t) * ev K i p :=
    (congrArg (ev K i) e).symm.trans (by simp [f, Algebra.smul_def])
  refine ⟨fun x ε pos => ?_, fun p ε pos => ?_⟩
  · obtain ⟨y, u, l⟩ := exists_near_ev h x pos
    choose p l using l
    have n : (∏ a, s (p a)).aeval t ≠ 0 := by simp [Finset.prod_eq_zero_iff, z]
    refine ⟨y * algebraMap K R' _, u.mul ((inv_ne_zero n).isUnit.map _), fun a => ?_⟩
    have := more _ (∏ b ∈ Finset.univ.erase a, s (p b)) (e (p a))
    rw [Finset.prod_erase_mul _ (fun b => s (p b)) (Finset.mem_univ a)] at this
    exact ⟨_, by rw [ev_q this, mul_assoc, ← mul_assoc (algebraMap K R' _), ← map_mul, inv_mul_cancel₀ n]; simpa using l a⟩
  · obtain ⟨a, zero, l⟩ := exists_kill h.indep (f p) pos
    have inj : Injective f := Flat.lTensor_preserves_injective_linearMap (M := R) (MvPolynomial.aeval (R := k) t).toLinearMap v.indep
    exact ⟨q a, inj (by rw [map_mul, ← e, mul_assoc, zero]; simp), by rwa [ev_q (e a), rank_unit_mul ((z a).isUnit.map _)]⟩

end GaussianCohomology.Extend
