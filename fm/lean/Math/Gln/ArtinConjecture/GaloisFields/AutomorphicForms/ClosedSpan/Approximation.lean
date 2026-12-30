import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.FiniteNorm
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate

def Appr {F : Type} [Field F] [NumberField F] (G : Set (Dat F)) (x : Dat F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (r : ℕ) (c : Fin r → ℂ) (y : Fin r → Dat F), (∀ i, y i ∈ G) ∧
    ‖ip (x - ∑ i, c i • y i) (x - ∑ i, c i • y i)‖ < ε

section
variable (hip : IsSemidefiniteInnerProduct) {F : Type} [Field F] [NumberField F]

theorem closure_of_appr (G : Set (Dat F)) (hG : ∀ y ∈ G, HasFiniteNorm y) (x : FiniteNormSubmodule hip F) (hx : Appr G x.1) :
    x ∈ @closure (FiniteNormSubmodule hip F) (dataSeminormedAddCommGroup hip F).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (Submodule.span ℂ {y : FiniteNormSubmodule hip F | y.1 ∈ G} : Set (FiniteNormSubmodule hip F)) := by
  let _ := dataSeminormedAddCommGroup hip F; let _ := dataInnerProductSpace hip F
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, c, y, hy, hsm⟩ := hx (ε ^ 2) (by positivity)
  let y' : Fin r → FiniteNormSubmodule hip F := fun i => ⟨y i, hG _ (hy i)⟩
  refine ⟨∑ i, c i • y' i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hy i)), ?_⟩
  rw [dist_eq_norm]
  have hcoe : (x - ∑ i, c i • y' i).1 = x.1 - ∑ i, c i • y i := by simp [y']
  have h2 := norm_sq_eq_re_scalar_product (x - ∑ i, c i • y' i)
  rw [hcoe, ← norm_scalar_product_self hip (by rw [← hcoe]; exact (x - ∑ i, c i • y' i).2)] at h2
  rw [← h2] at hsm
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hsm

theorem norm_one_of (x : FiniteNormSubmodule hip F) (h : ip x.1 x.1 = 1) : @norm (FiniteNormSubmodule hip F) (dataSeminormedAddCommGroup hip F).toNorm x = 1 := by
  have h2 := norm_sq_eq_re_scalar_product x
  rw [h, Complex.one_re] at h2
  let _ := dataSeminormedAddCommGroup hip F
  exact (pow_left_inj₀ (norm_nonneg x) zero_le_one two_ne_zero).1 (h2.trans (one_pow 2).symm)

end

theorem closed_span_hilbert_approximation (hip : IsSemidefiniteInnerProduct) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (G A : Set (Dat K)) (hGA : G ⊆ A) (hA : ∀ y ∈ A, HasFiniteNorm y)
    (x : Dat K) (hxF : HasFiniteNorm x) (hx1 : ip x x = 1)
    (η : ℕ → Dat K) (hη : ∀ i v m, ‖η i v m‖ ≤ 1)
    (hiso : ∀ y ∈ A, ∀ y' ∈ A, ∀ᶠ i in atTop, ip (ind F (η i * y)) (ind F (η i * y')) = ip y y')
    (π : ℕ → Dat F) (hπF : ∀ i, HasFiniteNorm (π i)) (hπ1 : ∀ i, ip (π i) (π i) = 1)
    (hn : ∀ i, 1 ≤ (ip (ind F (η i * x)) (π i)).re)
    (hint : ∀ i, ∃ N : ℤ, (ip (ind F (η i * x)) (ind F (η i * x))).re = N)
    (h1 : ∀ i, Appr A (star (η i) * res K (π i)))
    (h2 : ∀ i, (ip (ind F (η i * x) - π i) (ind F (η i * x) - π i)).re = 0 →
      Appr G (star (η i) * res K (π i))) :
    Appr G x := by
  let _ := dataSeminormedAddCommGroup hip K; let _ := dataInnerProductSpace hip K; let _ := dataSeminormedAddCommGroup hip F; let _ := dataInnerProductSpace hip F
  let xF : FiniteNormSubmodule hip K := ⟨x, hxF⟩
  let T : ℕ → FiniteNormSubmodule hip K →ₗ[ℂ] FiniteNormSubmodule hip F := fun i => TwistedInductionMap hip (η i) (hη i)
  let S : ℕ → FiniteNormSubmodule hip F →ₗ[ℂ] FiniteNormSubmodule hip K := fun i => TwistedRestrictionMap hip (η i) (hη i)
  let πF : ℕ → FiniteNormSubmodule hip F := fun i => ⟨π i, hπF i⟩
  set d : ℝ := (Module.finrank F K : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have sq_bd : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a ^ 2 ≤ d * b ^ 2 → a ≤ Real.sqrt d * b := by
    intro a b ha hb h
    rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, ← Real.sqrt_mul hd]
    exact Real.sqrt_le_sqrt h
  have hT : ∀ i y, ‖T i y‖ ≤ Real.sqrt d * ‖y‖ := by
    intro i y
    refine sq_bd _ _ (norm_nonneg _) (norm_nonneg _) ?_
    rw [norm_sq_eq_re_scalar_product, norm_sq_eq_re_scalar_product]; exact ip_Tmap_bound hip (η i) (hη i) y
  have hS : ∀ i w, ‖S i w‖ ≤ Real.sqrt d * ‖w‖ := by
    intro i w
    refine sq_bd _ _ (norm_nonneg _) (norm_nonneg _) ?_
    rw [norm_sq_eq_re_scalar_product, norm_sq_eq_re_scalar_product]; exact ip_Smap_bound hip (η i) (hη i) w
  have hadj : ∀ i y w, ⟪T i y, w⟫_ℂ = ⟪y, S i w⟫_ℂ := by
    intro i y w
    rw [inner_fn, inner_fn, herm hip (T i y).2 w.2, twistedInductionMap_adjoint hip (η i) (hη i) y w, ← herm hip y.2 (S i w).2]
  have hiso' : ∀ y ∈ {y : FiniteNormSubmodule hip K | y.1 ∈ A}, ∀ y' ∈ {y : FiniteNormSubmodule hip K | y.1 ∈ A},
      ∀ᶠ i in atTop, ⟪T i y, T i y'⟫_ℂ = ⟪y, y'⟫_ℂ := by
    intro y hy y' hy'
    filter_upwards [hiso y'.1 hy' y.1 hy] with i hi
    rw [inner_fn, inner_fn]; exact hi
  have hcl := core xF (norm_one_of hip xF hx1) {y : FiniteNormSubmodule hip K | y.1 ∈ G} {y : FiniteNormSubmodule hip K | y.1 ∈ A}
    (fun y hy => hGA hy) T S (Real.sqrt d) (Real.sqrt_nonneg _) hT hS hadj hiso' πF
    (fun i => norm_one_of hip (πF i) (hπ1 i))
    (fun i => by rw [inner_fn, RCLike.re_to_complex]; exact hn i)
    (fun i => by obtain ⟨N, hN⟩ := hint i; exact ⟨N, by rw [norm_sq_eq_re_scalar_product]; exact hN⟩)
    (fun i => closure_of_appr hip A hA (S i (πF i)) (h1 i))
    (fun i hi => closure_of_appr hip G (fun y hy => hA y (hGA hy)) (S i (πF i)) (h2 i (by
      have := norm_sq_eq_re_scalar_product (T i xF - πF i)
      rw [hi] at this
      have e : ((T i xF - πF i : FiniteNormSubmodule hip F) : Dat F) = ind F (η i * x) - π i := rfl
      rw [e] at this
      simpa using this.symm)))
  exact approx_of_closure G xF hcl

end ArtinGaloisProofs.e_s3
