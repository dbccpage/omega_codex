import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.ApproximateOrthogonality
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate

section fn
variable {F : Type} [Field F] [NumberField F]

theorem finN_zero : HasFiniteNorm (0 : Dat F) := by
  have ht : ∀ z p, term (0 : Dat F) 0 z p = 0 := by intro z p; simp [term]
  refine ⟨fun x _ => by simp [ht], 0, fun x _ _ => by simp [Z, ht]⟩

variable (hip : IsSemidefiniteInnerProduct)
include hip

def FiniteNormSubmodule (F : Type) [Field F] [NumberField F] : Submodule ℂ (Dat F) where
  carrier := {a | HasFiniteNorm a}
  zero_mem' := finN_zero
  add_mem' := fun {a b} ha hb => ((hip F F).1 a b a 1 ha hb ha).1
  smul_mem' := fun z a ha => ((hip F F).1 a a a z ha ha ha).2.1

theorem herm {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ip b a = star (ip a b) :=
  ((hip F F).1 a b a 1 ha hb ha).2.2.2.2.1

theorem addl {a b c : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) (hc : HasFiniteNorm c) : ip (a + b) c = ip a c + ip b c :=
  ((hip F F).1 a b c 1 ha hb hc).2.2.1

theorem smull {a b : Dat F} (z : ℂ) (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ip (z • a) b = z * ip a b :=
  ((hip F F).1 a b b z ha hb hb).2.2.2.1

@[instance_reducible]
def dataPreInnerProductCore (F : Type) [Field F] [NumberField F] : PreInnerProductSpace.Core ℂ (FiniteNormSubmodule hip F) where
  inner x y := ip y.1 x.1
  conj_inner_symm x y := by
    show star (ip x.1 y.1) = ip y.1 x.1
    rw [herm hip x.2 y.2]
  re_inner_nonneg x := ((hip F F).1 x.1 x.1 x.1 1 x.2 x.2 x.2).2.2.2.2.2.1
  add_left x y z := by
    show ip z.1 (x.1 + y.1) = ip z.1 x.1 + ip z.1 y.1
    have hxy : HasFiniteNorm (x.1 + y.1) := (FiniteNormSubmodule hip F).add_mem x.2 y.2
    rw [herm hip hxy z.2, addl hip x.2 y.2 z.2, star_add, ← herm hip x.2 z.2, ← herm hip y.2 z.2]
  smul_left x y r := by
    show ip y.1 (r • x.1) = (starRingEnd ℂ) r * ip y.1 x.1
    have hrx : HasFiniteNorm (r • x.1) := (FiniteNormSubmodule hip F).smul_mem r x.2
    rw [herm hip hrx y.2, smull hip r x.2 y.2, star_mul', ← herm hip x.2 y.2]
    rfl

theorem datum_ip_self_eq_re {a : Dat F} (ha : HasFiniteNorm a) : ip a a = ((ip a a).re : ℂ) := by
  have h := herm hip ha ha
  apply Complex.ext
  · simp
  · have : (ip a a).im = -(ip a a).im := by
      conv_lhs => rw [h]
      simp 
    simp; linarith

theorem norm_scalar_product_self {a : Dat F} (ha : HasFiniteNorm a) : ‖ip a a‖ = (ip a a).re := by
  rw [datum_ip_self_eq_re hip ha, Complex.norm_real, Real.norm_of_nonneg]
  · simp
  · exact ((hip F F).1 a a a 1 ha ha ha).2.2.2.2.2.1

end fn

section inst
variable (hip : IsSemidefiniteInnerProduct) (F : Type) [Field F] [NumberField F]

@[instance_reducible]
def dataSeminormedAddCommGroup : SeminormedAddCommGroup (FiniteNormSubmodule hip F) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ) (c := dataPreInnerProductCore hip F)

@[instance_reducible]
def dataInnerProductSpace : @InnerProductSpace ℂ (FiniteNormSubmodule hip F) _ (dataSeminormedAddCommGroup hip F) :=
  InnerProductSpace.ofCore (dataPreInnerProductCore hip F)

variable {hip F}

theorem inner_fn (x y : FiniteNormSubmodule hip F) :
    @inner ℂ (FiniteNormSubmodule hip F) (@InnerProductSpace.toInner ℂ (FiniteNormSubmodule hip F) _ (dataSeminormedAddCommGroup hip F) (dataInnerProductSpace hip F)) x y = ip y.1 x.1 := rfl

theorem norm_sq_eq_re_scalar_product (x : FiniteNormSubmodule hip F) : @norm (FiniteNormSubmodule hip F) (dataSeminormedAddCommGroup hip F).toNorm x ^ 2 = (ip x.1 x.1).re := by
  let _ := dataSeminormedAddCommGroup hip F; let _ := dataInnerProductSpace hip F
  rw [@norm_sq_eq_re_inner ℂ, inner_fn]
  exact RCLike.re_to_complex


theorem approx_of_closure (G : Set (Dat F)) (x : FiniteNormSubmodule hip F)
    (hx : x ∈ @closure (FiniteNormSubmodule hip F) (dataSeminormedAddCommGroup hip F).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (Submodule.span ℂ {y : FiniteNormSubmodule hip F | y.1 ∈ G} : Set (FiniteNormSubmodule hip F))) :
    ∀ ε : ℝ, 0 < ε → ∃ (r : ℕ) (c : Fin r → ℂ) (y : Fin r → Dat F), (∀ i, y i ∈ G) ∧
      ‖ip (x.1 - ∑ i, c i • y i) (x.1 - ∑ i, c i • y i)‖ < ε := by
  let _ := dataSeminormedAddCommGroup hip F; let _ := dataInnerProductSpace hip F
  intro ε hε
  obtain ⟨u, hu, hxu⟩ := Metric.mem_closure_iff.1 hx (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  obtain ⟨r, c, g, hg⟩ := Submodule.mem_span_set'.1 hu
  refine ⟨r, c, fun i => (g i).1.1, fun i => (g i).2, ?_⟩
  have hcoe : x.1 - ∑ i, c i • (g i).1.1 = (x - u).1 := by
    rw [← hg]; simp
  rw [hcoe, norm_scalar_product_self hip (x - u).2, ← norm_sq_eq_re_scalar_product]
  rw [dist_eq_norm] at hxu
  have := pow_lt_pow_left₀ hxu (norm_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt hε.le] at this

theorem datum_ip_sub_sub_self (hip : IsSemidefiniteInnerProduct) {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) :
    ip (a - b) (a - b) = ip a a - ip a b - ip b a + ip b b := by
  let _ := dataSeminormedAddCommGroup hip F; let _ := dataInnerProductSpace hip F
  have := inner_sub_sub_self (𝕜 := ℂ) (⟨a, ha⟩ : FiniteNormSubmodule hip F) ⟨b, hb⟩
  rw [inner_fn, inner_fn, inner_fn, inner_fn, inner_fn] at this
  rw [show a - b = ((⟨a, ha⟩ - ⟨b, hb⟩ : FiniteNormSubmodule hip F) : Dat F) from rfl, this]
  ring

end inst

section ops
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_add (a b : Dat K) : ind F (a + b) = ind F a + ind F b := by
  funext v m
  simp only [ind, Pi.add_apply]
  rw [← finsum_mem_add_distrib (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v)]
  refine finsum_mem_congr rfl fun w _ => ?_
  split_ifs <;> ring

theorem ind_smul (z : ℂ) (a : Dat K) : ind F (z • a) = z • ind F a := by
  funext v m
  simp only [ind, Pi.smul_apply, smul_eq_mul]
  rw [finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v),
    finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

variable (hip : IsSemidefiniteInnerProduct)

def TwistedInductionMap (η : Dat K) (hη : ∀ v m, ‖η v m‖ ≤ 1) : FiniteNormSubmodule hip K →ₗ[ℂ] FiniteNormSubmodule hip F where
  toFun y := ⟨ind F (η * y.1), ((hip F K).2.2.2.2 0 (η * y.1) finN_zero
    ((hip K K).2.2.2.1 y.1 η 1 y.2 hη).1).1⟩
  map_add' x y := by
    apply Subtype.ext
    show ind F (η * (x.1 + y.1)) = ind F (η * x.1) + ind F (η * y.1)
    rw [mul_add, ind_add]
  map_smul' z x := by
    apply Subtype.ext
    show ind F (η * (z • x.1)) = z • ind F (η * x.1)
    rw [mul_smul_comm, ind_smul]

def TwistedRestrictionMap (η : Dat K) (hη : ∀ v m, ‖η v m‖ ≤ 1) : FiniteNormSubmodule hip F →ₗ[ℂ] FiniteNormSubmodule hip K where
  toFun w := ⟨star η * res K w.1, ((hip K K).2.2.2.1 (res K w.1) (star η) 1
    ((hip F K).2.2.2.2 w.1 0 w.2 finN_zero).2.1 (fun v m => by simpa using hη v m)).1⟩
  map_add' x y := by
    apply Subtype.ext
    show star η * res K (x.1 + y.1) = star η * res K x.1 + star η * res K y.1
    rw [← mul_add]; rfl
  map_smul' z x := by
    apply Subtype.ext
    show star η * res K (z • x.1) = z • (star η * res K x.1)
    funext w m; simp [res, Pi.mul_apply, Pi.smul_apply]; ring

theorem ip_Tmap_bound (η : Dat K) (hη : ∀ v m, ‖η v m‖ ≤ 1) (y : FiniteNormSubmodule hip K) :
    (ip (TwistedInductionMap (F := F) hip η hη y).1 (TwistedInductionMap (F := F) hip η hη y).1).re ≤ Module.finrank F K * (ip y.1 y.1).re := by
  have c4 := (hip K K).2.2.2.1 y.1 η 1 y.2 hη
  have c5 := (hip F K).2.2.2.2 0 (η * y.1) finN_zero c4.1
  have h1 : (ip (TwistedInductionMap (F := F) hip η hη y).1 (TwistedInductionMap (F := F) hip η hη y).1).re ≤
      ‖ip (TwistedInductionMap (F := F) hip η hη y).1 (TwistedInductionMap (F := F) hip η hη y).1‖ := Complex.re_le_norm _
  have h2 : ‖ip (TwistedInductionMap (F := F) hip η hη y).1 (TwistedInductionMap (F := F) hip η hη y).1‖ ≤ Module.finrank F K * ‖ip (η * y.1) (η * y.1)‖ :=
    c5.2.2.2.1
  have h3 := c4.2.1
  rw [one_pow, one_mul, norm_scalar_product_self hip y.2] at h3
  have hd : (0 : ℝ) ≤ Module.finrank F K := Nat.cast_nonneg _
  nlinarith

theorem ip_Smap_bound (η : Dat K) (hη : ∀ v m, ‖η v m‖ ≤ 1) (w : FiniteNormSubmodule hip F) :
    (ip (TwistedRestrictionMap (F := F) hip η hη w).1 (TwistedRestrictionMap (F := F) hip η hη w).1).re ≤ Module.finrank F K * (ip w.1 w.1).re := by
  have c5 := (hip F K).2.2.2.2 w.1 0 w.2 finN_zero
  have c4 := (hip K K).2.2.2.1 (res K w.1) (star η) 1 c5.2.1 (fun v m => by simpa using hη v m)
  have h1 : (ip (TwistedRestrictionMap (F := F) hip η hη w).1 (TwistedRestrictionMap (F := F) hip η hη w).1).re ≤
      ‖ip (TwistedRestrictionMap (F := F) hip η hη w).1 (TwistedRestrictionMap (F := F) hip η hη w).1‖ := Complex.re_le_norm _
  have h3 := c4.2.1
  rw [one_pow, one_mul] at h3
  have h2 := c5.2.2.2.2
  rw [norm_scalar_product_self hip w.2] at h2
  have hd : (0 : ℝ) ≤ Module.finrank F K := Nat.cast_nonneg _
  exact h1.trans (h3.trans h2)

theorem twistedInductionMap_adjoint (η : Dat K) (hη : ∀ v m, ‖η v m‖ ≤ 1) (y : FiniteNormSubmodule hip K) (w : FiniteNormSubmodule hip F) :
    ip (TwistedInductionMap (F := F) hip η hη y).1 w.1 = ip y.1 (TwistedRestrictionMap (F := F) hip η hη w).1 := by
  have c4 := (hip K K).2.2.2.1 y.1 η 1 y.2 hη
  have c5 := (hip F K).2.2.2.2 w.1 (η * y.1) w.2 c4.1
  show ip (ind F (η * y.1)) w.1 = ip y.1 (star η * res K w.1)
  rw [c5.2.2.1, c4.2.2]

end ops
end ArtinGaloisProofs.e_s3
