import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.Approximation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.InducedBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.BoundedOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate

section appr
variable {F : Type} [Field F] [NumberField F]

theorem appr_add' (hip : IsSemidefiniteInnerProduct) (G : Set (Dat F)) (hG : ∀ y ∈ G, HasFiniteNorm y) {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b)
    (h1 : Appr G a) (h2 : Appr G b) : Appr G (a + b) := by
  let _ := dataSeminormedAddCommGroup hip F; let _ := dataInnerProductSpace hip F
  have h1' := closure_of_appr hip G hG ⟨a, ha⟩ h1
  have h2' := closure_of_appr hip G hG ⟨b, hb⟩ h2
  have h3 := cl_add_eq _ (c := (⟨a + b, (FiniteNormSubmodule hip F).add_mem ha hb⟩ : FiniteNormSubmodule hip F)) (Subtype.ext rfl) h1' h2'
  have h4 := approx_of_closure G _ h3
  exact h4

theorem appr_smul' (hip : IsSemidefiniteInnerProduct) (G : Set (Dat F)) (hG : ∀ y ∈ G, HasFiniteNorm y) {a : Dat F} (ha : HasFiniteNorm a) (z : ℂ)
    (h1 : Appr G a) : Appr G (z • a) := by
  let _ := dataSeminormedAddCommGroup hip F; let _ := dataInnerProductSpace hip F
  have h1' := closure_of_appr hip G hG ⟨a, ha⟩ h1
  have h3 := cl_smul_eq _ (c := (⟨z • a, (FiniteNormSubmodule hip F).smul_mem z ha⟩ : FiniteNormSubmodule hip F)) z (Subtype.ext rfl) h1'
  have h4 := approx_of_closure G _ h3
  exact h4

theorem appr_zero' (hip : IsSemidefiniteInnerProduct) (G : Set (Dat F)) : Appr G 0 :=
  approx_of_closure (hip := hip) G 0 (@cl_zero (FiniteNormSubmodule hip F) (dataSeminormedAddCommGroup hip F) (dataInnerProductSpace hip F) _)

theorem appr_self (hip : IsSemidefiniteInnerProduct) (G : Set (Dat F)) (hG : ∀ y ∈ G, HasFiniteNorm y) {y : Dat F} (hy : y ∈ G) : Appr G y :=
  approx_of_closure (hip := hip) G ⟨y, hG y hy⟩
    (@subset_closure (FiniteNormSubmodule hip F) (dataSeminormedAddCommGroup hip F).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _
      (Submodule.subset_span hy))

theorem appr_sum' (hip : IsSemidefiniteInnerProduct) (G : Set (Dat F)) (hG : ∀ y ∈ G, HasFiniteNorm y) {ι : Type} (s : Finset ι) (a : ι → Dat F)
    (ha : ∀ i ∈ s, HasFiniteNorm (a i)) (h : ∀ i ∈ s, Appr G (a i)) : Appr G (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using appr_zero' hip G
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs : HasFiniteNorm (∑ j ∈ s, a j) :=
      Submodule.sum_mem (FiniteNormSubmodule hip F) (t := s) (f := a) (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    exact appr_add' hip G hG (ha i (Finset.mem_insert_self _ _)) hs (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem appr_null (hip : IsSemidefiniteInnerProduct) (G : Set (Dat F)) (hG : ∀ y ∈ G, HasFiniteNorm y) {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b)
    (h : Appr G a) (h0 : (ip (b - a) (b - a)).re = 0) : Appr G b := by
  have hn : @norm (FiniteNormSubmodule hip F) (dataSeminormedAddCommGroup hip F).toNorm (⟨b, hb⟩ - ⟨a, ha⟩) = 0 := by
    have := norm_sq_eq_re_scalar_product (hip := hip) (⟨b, hb⟩ - ⟨a, ha⟩ : FiniteNormSubmodule hip F)
    rw [show ((⟨b, hb⟩ - ⟨a, ha⟩ : FiniteNormSubmodule hip F) : Dat F) = b - a from rfl, h0] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  exact approx_of_closure G ⟨b, hb⟩ (@cl_null (FiniteNormSubmodule hip F) (dataSeminormedAddCommGroup hip F) (dataInnerProductSpace hip F) _ _ _
    (closure_of_appr hip G hG ⟨a, ha⟩ h) hn)

def Mmap (hip : IsSemidefiniteInnerProduct) (η : Dat F) (hη : ∀ v m, ‖η v m‖ ≤ 1) : FiniteNormSubmodule hip F →ₗ[ℂ] FiniteNormSubmodule hip F where
  toFun y := ⟨η * y.1, ((hip F F).2.2.2.1 y.1 η 1 y.2 hη).1⟩
  map_add' x y := Subtype.ext (mul_add η x.1 y.1)
  map_smul' z x := Subtype.ext (mul_smul_comm z η x.1)

theorem appr_mul (hip : IsSemidefiniteInnerProduct) (G : Set (Dat F)) (hG : ∀ y ∈ G, HasFiniteNorm y) (η : Dat F) (hη : ∀ v m, ‖η v m‖ ≤ 1)
    (hgen : ∀ y ∈ G, Appr G (η * y)) {x : Dat F} (hx : HasFiniteNorm x) (h : Appr G x) : Appr G (η * x) := by
  let _ := dataSeminormedAddCommGroup hip F; let _ := dataInnerProductSpace hip F
  have hb : ∀ y : FiniteNormSubmodule hip F, ‖Mmap hip η hη y‖ ≤ 1 * ‖y‖ := by
    intro y
    have c4 := ((hip F F).2.2.2.1 y.1 η 1 y.2 hη).2.1
    rw [one_pow, one_mul, norm_scalar_product_self hip y.2,
      norm_scalar_product_self hip ((hip F F).2.2.2.1 y.1 η 1 y.2 hη).1] at c4
    rw [one_mul]
    have e1 := norm_sq_eq_re_scalar_product (Mmap hip η hη y)
    have e2 := norm_sq_eq_re_scalar_product y
    have : ‖Mmap hip η hη y‖ ^ 2 ≤ ‖y‖ ^ 2 := by rw [e1, e2]; exact c4
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hS := fun (y : FiniteNormSubmodule hip F) (hy : y.1 ∈ G) => closure_of_appr hip G hG (Mmap hip η hη y) (hgen y.1 hy)
  have h1 := closure_of_appr hip G hG ⟨x, hx⟩ h
  have h3 := cl_map _ (Mmap hip η hη) 1 hb hS h1
  have h4 := approx_of_closure G _ h3
  exact h4

theorem scalar_product_zero_left (b : Dat F) : ip 0 b = 0 := by
  have hz : ∀ z p, term (0 : Dat F) b z p = 0 := by intro z p; simp [term]
  simp only [ip, Z, hz, tsum_zero, zero_div]
  exact tendsto_const_nhds.limUnder_eq

theorem ip_self_eq_zero_of_ae_zero (hip : IsSemidefiniteInnerProduct) {d : Dat F} {ϑ : ℝ} (hϑ : 0 < ϑ) (hd : HasFiniteNorm d) (hbd : Bd ϑ d) (hae : EqAtAlmostAllPlaces d 0) :
    ip d d = 0 := by
  have := ip_eq_of_ae_eq_left hip hϑ (bd_zero ϑ) hbd hbd (ae_symm' hae) finN_zero hd
  rw [this.2, scalar_product_zero_left]

theorem appr_ae (hip : IsSemidefiniteInnerProduct) (G : Set (Dat F)) (hG : ∀ y ∈ G, HasFiniteNorm y) {a b : Dat F} {ϑ : ℝ} (hϑ : 0 < ϑ)
    (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) (hba : Bd ϑ a) (hbb : Bd ϑ b) (hae : EqAtAlmostAllPlaces a b) (h : Appr G a) : Appr G b := by
  refine appr_null hip G hG ha hb h ?_
  have hd : HasFiniteNorm (b - a) := (FiniteNormSubmodule hip F).sub_mem hb ha
  have hae' : EqAtAlmostAllPlaces (b - a) 0 := by
    filter_upwards [hae] with v hv m hm
    simp [Pi.sub_apply, hv m hm]
  rw [ip_self_eq_zero_of_ae_zero hip hϑ hd (bd_sub hbb hba) hae']
  simp

end appr
end ArtinGaloisProofs.e_s3
