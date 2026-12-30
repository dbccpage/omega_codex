import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GroupRingStageLimit
open TensorProduct

variable {Q : Type} [CommGroup Q] {d : ℕ} (s : Fin d → Q)

def mon {S : Type} [CommRing S] {k : ℕ} (y : Fin d → S) (e : Fin d → Fin k) : S := ∏ t, y t ^ (e t : ℕ)

theorem map_mon {S S' : Type} [CommRing S] [CommRing S'] {k : ℕ} (f : S →+* S') (y : Fin d → S) (e : Fin d → Fin k) :
    f (mon y e) = mon (fun t => f (y t)) e := by simp [mon, map_prod, map_pow]

def intAugmentationIdeal : Ideal (MonoidAlgebra ℤ Q) := Ideal.span (Set.range fun t => MonoidAlgebra.of ℤ Q (s t) - 1)

def intAugmentationMonomial {k : ℕ} (e : Fin d → Fin k) : MonoidAlgebra ℤ Q := mon (fun t => MonoidAlgebra.of ℤ Q (s t) - 1) e

variable (k : ℕ)

def monomialToAugmentationQuotient : ((Fin d → Fin k) → ℤ) →ₗ[ℤ] MonoidAlgebra ℤ Q ⧸ intAugmentationIdeal s ^ k :=
  Fintype.linearCombination ℤ fun e => Ideal.Quotient.mk (intAugmentationIdeal s ^ k) (intAugmentationMonomial s e)

theorem monomialToAugmentationQuotient_surjective [Finite Q] (hs : Subgroup.closure (Set.range s) = ⊤) : Function.Surjective (monomialToAugmentationQuotient s k) := by
  classical
  rw [← LinearMap.range_eq_top, monomialToAugmentationQuotient, Fintype.range_linearCombination, eq_top_iff]
  let mk := Ideal.Quotient.mk (intAugmentationIdeal s ^ k)
  let y : Fin d → MonoidAlgebra ℤ Q ⧸ intAugmentationIdeal s ^ k := fun t => mk (MonoidAlgebra.of ℤ Q (s t) - 1)
  have hA : ∀ q, mk (MonoidAlgebra.of ℤ Q q) ∈ Algebra.adjoin ℤ (Set.range y) := fun q => by
    have : q ∈ Submonoid.closure (Set.range s) := by
      rw [← Subgroup.closure_toSubmonoid_of_finite, hs]; trivial
    induction this using Submonoid.closure_induction with
    | mem q hq =>
      obtain ⟨t, rfl⟩ := hq
      rw [show MonoidAlgebra.of ℤ Q (s t) = (MonoidAlgebra.of ℤ Q (s t) - 1) + 1 by abel, map_add, map_one]
      exact add_mem (Algebra.subset_adjoin ⟨t, rfl⟩) (one_mem _)
    | one => rw [map_one, map_one]; exact one_mem _
    | mul a b _ _ ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
  have hall : ∀ z, mk z ∈ Algebra.adjoin ℤ (Set.range y) := fun z => by
    induction z using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | single q c =>
      rw [show MonoidAlgebra.single q c = c • MonoidAlgebra.of ℤ Q q by simp, map_zsmul]
      exact zsmul_mem (hA q) c
  rintro z -
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have := hall z
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
  refine Submodule.span_le.2 ?_ this
  intro m hm
  obtain ⟨a, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hm
  by_cases h : ∀ t, a t < k
  · refine Submodule.subset_span ⟨fun t => ⟨a t, h t⟩, ?_⟩
    simp only [intAugmentationMonomial, map_mon]; rfl
  · obtain ⟨t, ht⟩ := not_forall.1 h
    have : y t ^ a t = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_le_pow_right (not_lt.1 ht) (Ideal.pow_mem_pow (show MonoidAlgebra.of ℤ Q (s t) - 1 ∈ intAugmentationIdeal s from Ideal.subset_span (Set.mem_range_self t)) _)
    rw [Finset.prod_eq_zero (Finset.mem_univ t) this]
    exact zero_mem _

theorem exists_rho : ∃ ρ : Fin (Fintype.card (Fin d → Fin k)) → (Fin d → Fin k) → ℤ,
    LinearMap.range (Fintype.linearCombination ℤ ρ) = LinearMap.ker (monomialToAugmentationQuotient s k) := by
  classical
  let N := LinearMap.ker (monomialToAugmentationQuotient s k)
  have le : Module.finrank ℤ N ≤ Fintype.card (Fin d → Fin k) :=
    (Submodule.finrank_le N).trans (Module.finrank_fintype_fun_eq_card ℤ).le
  let b := Module.finBasis ℤ N
  refine ⟨fun l => if h : (l : ℕ) < Module.finrank ℤ N then (b ⟨l, h⟩ : (Fin d → Fin k) → ℤ) else 0, ?_⟩
  rw [Fintype.range_linearCombination]
  refine le_antisymm (Submodule.span_le.2 (Set.forall_mem_range.2 fun l => ?_)) fun v hv => ?_
  · split_ifs
    exacts [(b _).2, zero_mem _]
  · have : v = ∑ l, b.repr ⟨v, hv⟩ l • (b l : (Fin d → Fin k) → ℤ) := by
      have e := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at e
      exact e.symm
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨l, l.2.trans_le le⟩, by simp only [dif_pos l.2, Fin.eta]⟩)

section stage
variable {R S V : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup V] [Module R V]
  (ω : Q →* S) (b : Module.Basis Q R S)

def intGroupRingLift : MonoidAlgebra ℤ Q →+* S := (MonoidAlgebra.lift ℤ S Q ω).toRingHom

@[simp] theorem intGroupRingLift_of (q : Q) : intGroupRingLift ω (MonoidAlgebra.of ℤ Q q) = ω q := by simp [intGroupRingLift]

@[simp] theorem intGroupRingLift_single (q : Q) : intGroupRingLift ω (MonoidAlgebra.single q 1) = ω q := intGroupRingLift_of ω q

def imageAugmentationIdeal : Ideal S := Ideal.span (Set.range fun t => ω (s t) - 1)

def imageAugmentationMonomial {k : ℕ} (e : Fin d → Fin k) : S := mon (fun t => ω (s t) - 1) e

theorem intGroupRingLift_intAugmentationMonomial (e : Fin d → Fin k) : intGroupRingLift ω (intAugmentationMonomial s e) = imageAugmentationMonomial s ω e := by
  rw [intAugmentationMonomial, map_mon]; simp [imageAugmentationMonomial]

theorem map_intAugmentationIdeal : (intAugmentationIdeal s).map (intGroupRingLift ω) = imageAugmentationIdeal s ω := by
  rw [intAugmentationIdeal, imageAugmentationIdeal, Ideal.map_span, ← Set.range_comp]
  congr 2; funext t; simp

variable {s k} in
theorem rho_mem {ρ : Fin (Fintype.card (Fin d → Fin k)) → (Fin d → Fin k) → ℤ}
    (hρ : LinearMap.range (Fintype.linearCombination ℤ ρ) = LinearMap.ker (monomialToAugmentationQuotient s k)) (l) :
    ∑ e, (ρ l e : S) * imageAugmentationMonomial s ω e ∈ imageAugmentationIdeal s ω ^ k := by
  classical
  have m : ρ l ∈ LinearMap.ker (monomialToAugmentationQuotient s k) := hρ.le ⟨Pi.single l 1, by simp⟩
  rw [LinearMap.mem_ker, monomialToAugmentationQuotient, Fintype.linearCombination_apply] at m
  have m' : ∑ e, (ρ l e : MonoidAlgebra ℤ Q) * intAugmentationMonomial s e ∈ intAugmentationIdeal s ^ k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← m]
    exact Finset.sum_congr rfl fun e _ => by rw [map_mul, map_intCast, zsmul_eq_mul]
  have := Ideal.mem_map_of_mem (intGroupRingLift ω) m'
  rw [Ideal.map_pow, map_intAugmentationIdeal, map_sum] at this
  simpa [map_mul, intGroupRingLift_intAugmentationMonomial] using this

variable [Finite Q] (hs : Subgroup.closure (Set.range s) = ⊤) (hb : ∀ q, b q = ω q)
include hs hb

theorem exists_approx (y : S) : ∃ a : (Fin d → Fin k) → R, y - ∑ e, algebraMap R S (a e) * imageAugmentationMonomial s ω e ∈ imageAugmentationIdeal s ω ^ k := by
  classical
  have := Fintype.ofFinite Q
  have h : ∀ q, ∃ c : (Fin d → Fin k) → ℤ, ω q - ∑ e, (c e : S) * imageAugmentationMonomial s ω e ∈ imageAugmentationIdeal s ω ^ k := fun q => by
    obtain ⟨c, hc⟩ := monomialToAugmentationQuotient_surjective s k hs (Ideal.Quotient.mk _ (MonoidAlgebra.of ℤ Q q))
    rw [monomialToAugmentationQuotient, Fintype.linearCombination_apply] at hc
    have m' : MonoidAlgebra.of ℤ Q q - ∑ e, (c e : MonoidAlgebra ℤ Q) * intAugmentationMonomial s e ∈ intAugmentationIdeal s ^ k := by
      rw [← Ideal.Quotient.eq, ← hc, map_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [map_mul, map_intCast, zsmul_eq_mul]
    have := Ideal.mem_map_of_mem (intGroupRingLift ω) m'
    rw [Ideal.map_pow, map_intAugmentationIdeal, map_sub, map_sum] at this
    exact ⟨c, by simpa [map_mul, intGroupRingLift_intAugmentationMonomial, -MonoidAlgebra.of_apply] using this⟩
  choose c hc using h
  refine ⟨fun e => ∑ q, b.repr y q * (c q e : R), ?_⟩
  have : y - ∑ e, algebraMap R S (∑ q, b.repr y q * (c q e : R)) * imageAugmentationMonomial s ω e =
      ∑ q, algebraMap R S (b.repr y q) * (ω q - ∑ e, (c q e : S) * imageAugmentationMonomial s ω e) := by
    conv_lhs => arg 1; rw [← b.sum_repr y]
    simp only [mul_sub, Finset.sum_sub_distrib, map_sum, map_mul, map_intCast, Finset.sum_mul, Finset.mul_sum, mul_assoc,
      hb, Algebra.smul_def]
    rw [Finset.sum_comm]
  rw [this]
  exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ (hc q)

variable {s k} in
theorem exists_rel {ρ : Fin (Fintype.card (Fin d → Fin k)) → (Fin d → Fin k) → ℤ}
    (hρ : LinearMap.range (Fintype.linearCombination ℤ ρ) = LinearMap.ker (monomialToAugmentationQuotient s k)) (v : (Fin d → Fin k) → V)
    (h : ∑ e, imageAugmentationMonomial s ω e ⊗ₜ[R] v e ∈ (imageAugmentationIdeal s ω ^ k) • (⊤ : Submodule S (S ⊗[R] V))) :
    ∃ z : Fin (Fintype.card (Fin d → Fin k)) → V, ∀ e, v e = ∑ l, ρ l e • z l := by
  classical
  let M := MonoidAlgebra ℤ Q ⧸ intAugmentationIdeal s ^ k
  let T : S ⊗[R] V →ₗ[R] V ⊗[ℤ] M := TensorProduct.lift (b.constr R fun q =>
    ({ toFun := fun v => v ⊗ₜ Ideal.Quotient.mk (intAugmentationIdeal s ^ k) (MonoidAlgebra.of ℤ Q q)
       map_add' := fun _ _ => add_tmul _ _ _
       map_smul' := fun _ _ => rfl } : V →ₗ[R] V ⊗[ℤ] M))
  have T_ω : ∀ q v, T (ω q ⊗ₜ v) = v ⊗ₜ Ideal.Quotient.mk (intAugmentationIdeal s ^ k) (MonoidAlgebra.of ℤ Q q) := fun q v => by
    rw [← hb]
    simp [T, -MonoidAlgebra.of_apply]
    rfl
  have T_lift : ∀ z v, T (intGroupRingLift ω z ⊗ₜ v) = v ⊗ₜ Ideal.Quotient.mk (intAugmentationIdeal s ^ k) z := fun z v => by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp [add_tmul, tmul_add, ha, hb]
    | single q c =>
      rw [show MonoidAlgebra.single q c = c • MonoidAlgebra.of ℤ Q q by simp, map_zsmul, map_zsmul, intGroupRingLift_of, ← smul_tmul',
        map_zsmul, T_ω, tmul_smul]
  have kill : ∀ j ∈ imageAugmentationIdeal s ω ^ k, ∀ w, T (j • w) = 0 := by
    rw [← map_intAugmentationIdeal, ← Ideal.map_pow]
    intro j hj
    induction hj using Submodule.span_induction with
    | mem j hj =>
      obtain ⟨z, hz, rfl⟩ := hj
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp [smul_add, ha, hc]
      | tmul y v =>
        rw [smul_tmul', smul_eq_mul]
        have : (T.comp ((TensorProduct.mk R S V).flip v)).comp (LinearMap.mulLeft R (intGroupRingLift ω z)) = 0 :=
          b.ext fun q => by
            change T ((intGroupRingLift ω z * b q) ⊗ₜ v) = 0
            rw [hb, ← intGroupRingLift_of ω q, ← map_mul, T_lift, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ hz), tmul_zero]
        exact congr($this y)
    | zero => simp
    | add a c _ _ ha hc => intro w; simp [add_smul, ha, hc]
    | smul c j _ ha => intro w; rw [smul_eq_mul, mul_comm, mul_smul]; exact ha _
  have e0 : ∑ e, v e ⊗ₜ[ℤ] monomialToAugmentationQuotient s k (Pi.single e 1) = 0 := by
    have : T (∑ e, imageAugmentationMonomial s ω e ⊗ₜ[R] v e) = 0 :=
      Submodule.smul_induction_on h (fun j hj w _ => kill j hj w) fun a c ha hc => by rw [map_add, ha, hc, add_zero]
    rw [← this, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [← intGroupRingLift_intAugmentationMonomial, T_lift]; simp [monomialToAugmentationQuotient]
  have ex : Function.Exact (Fintype.linearCombination ℤ ρ) (monomialToAugmentationQuotient s k) := LinearMap.exact_iff.2 hρ.symm
  obtain ⟨w, hw⟩ := (lTensor_exact V ex (monomialToAugmentationQuotient_surjective s k hs) (∑ e, v e ⊗ₜ[ℤ] Pi.single e 1)).1 (by simpa using e0)
  let ev {ι : Type} (e : ι) : V ⊗[ℤ] (ι → ℤ) →ₗ[ℤ] V :=
    (TensorProduct.rid ℤ V).toLinearMap.comp (LinearMap.lTensor V (LinearMap.proj e))
  have ev_tmul : ∀ {ι : Type} (e : ι) (v : V) (f : ι → ℤ), ev e (v ⊗ₜ f) = f e • v := fun _ _ _ => rfl
  refine ⟨fun l => ev l w, fun e => ?_⟩
  have h1 : ev e (∑ e', v e' ⊗ₜ[ℤ] Pi.single e' 1) = v e := by rw [map_sum]; simp only [ev_tmul]; simp [Pi.single_apply, ite_smul]
  have h2 : ∀ w, ev e (LinearMap.lTensor V (Fintype.linearCombination ℤ ρ) w) = ∑ l, ρ l e • ev l w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v c =>
      rw [LinearMap.lTensor_tmul]
      simp only [ev_tmul]
      simp [Fintype.linearCombination_apply, Finset.sum_apply, Finset.sum_smul, smul_smul, mul_comm]
    | add a c ha hc => simp only [map_add, ha, hc, smul_add, Finset.sum_add_distrib]
  rw [← h1, ← hw, h2]

end stage

theorem exists_sum_of_mem_smul {S M ι : Type} [CommRing S] [AddCommGroup M] [Module S M] [Fintype ι] {g : ι → S} {w : M}
    (h : w ∈ Ideal.span (Set.range g) • (⊤ : Submodule S M)) : ∃ z : ι → M, w = ∑ l, g l • z l := by
  refine Submodule.smul_induction_on h (fun r hr m _ => ?_) fun a c ⟨za, ha⟩ ⟨zc, hc⟩ => ?_
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
    exact ⟨fun l => c l • m, by simp only [Finset.sum_smul, smul_smul, mul_comm]⟩
  · exact ⟨fun l => za l + zc l, by simp [ha, hc, smul_add, Finset.sum_add_distrib]⟩

section product
variable {I : Type} {R S V : I → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)] {Qs : I → Type} [∀ i, CommGroup (Qs i)] [∀ i, Finite (Qs i)]
  (σ : ∀ i, Fin d → Qs i) (hσ : ∀ i, Subgroup.closure (Set.range (σ i)) = ⊤)
  (ω : ∀ i, Qs i →* S i) (hω : ∀ i, ∃ b : Module.Basis (Qs i) (R i) (S i), ∀ q, b q = ω i q)

@[instance_reducible] def piAlg {I : Type} (R S : I → Type) [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)] :
    Algebra (∀ i, R i) (∀ i, S i) :=
  Algebra.ofModule (fun r x y => funext fun i => smul_mul_assoc (r i) (x i) (y i))
    (fun r x y => funext fun i => mul_smul_comm (r i) (x i) (y i))

attribute [local instance] piAlg

theorem piAlg_apply {I : Type} {R S : I → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)]
    (a : ∀ i, R i) (i : I) : algebraMap (∀ i, R i) (∀ i, S i) a i = algebraMap (R i) (S i) (a i) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl

def piAugmentationIdeal : Ideal (∀ i, S i) := Ideal.span (Set.range fun t i => ω i (σ i t) - 1)

theorem mem_piAugmentationIdeal_pow {a : ∀ i, S i} (h : ∀ i, a i ∈ imageAugmentationIdeal (σ i) (ω i) ^ k) : a ∈ piAugmentationIdeal σ ω ^ k := by
  have fg : (piAugmentationIdeal σ ω ^ k).FG := Ideal.FG.pow (Submodule.fg_span (Set.finite_range _))
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have : ∀ i, imageAugmentationIdeal (σ i) (ω i) ^ k = Ideal.span (Set.range fun l => g l i) := fun i => by
    have e : (piAugmentationIdeal σ ω ^ k).map (Pi.evalRingHom S i) = Ideal.span (Set.range fun l => g l i) := by
      rw [← hg]; change (Ideal.span (Set.range g)).map _ = _; rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← e, Ideal.map_pow, piAugmentationIdeal, Ideal.map_span, ← Set.range_comp]; rfl
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 ((this i).le (h i))
  exact hg.le (Ideal.mem_span_range_iff_exists_fun.2 ⟨fun l i => c i l, funext fun i => (Finset.sum_apply ..).trans (hc i)⟩)

theorem mem_piAugmentationIdeal_pow_smul_top_iff {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (S i) (M i)] {u : ∀ i, M i} :
    u ∈ piAugmentationIdeal σ ω ^ k • (⊤ : Submodule (∀ i, S i) (∀ i, M i)) ↔ ∀ i, u i ∈ imageAugmentationIdeal (σ i) (ω i) ^ k • (⊤ : Submodule (S i) (M i)) := by
  have fg : (piAugmentationIdeal σ ω ^ k).FG := Ideal.FG.pow (Submodule.fg_span (Set.finite_range _))
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  change Ideal.span (Set.range g) = _ at hg
  have e : ∀ i, imageAugmentationIdeal (σ i) (ω i) ^ k = Ideal.span (Set.range fun l => g l i) := fun i => by
    have e : (Ideal.span (Set.range g)).map (Pi.evalRingHom S i) = Ideal.span (Set.range fun l => g l i) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← e, hg, Ideal.map_pow, piAugmentationIdeal, Ideal.map_span, ← Set.range_comp]; rfl
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · rw [← hg] at h
    obtain ⟨z, rfl⟩ := exists_sum_of_mem_smul h
    rw [Finset.sum_apply]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Pi.smul_apply', e]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self l)) Submodule.mem_top
  · choose z hz using fun i => exists_sum_of_mem_smul (g := fun l => g l i) (e i ▸ h i)
    rw [← hg, show u = ∑ l, g l • fun i => z i l from funext fun i => by simp only [Finset.sum_apply, Pi.smul_apply']; exact hz i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self l)) Submodule.mem_top

def piAugmentationMonomial (e : Fin d → Fin k) : ∀ i, S i := fun i => imageAugmentationMonomial (σ i) (ω i) e

variable (Lam : (∀ i, S i) ⊗[∀ i, R i] (∀ i, V i) →ₗ[∀ i, S i] ∀ i, S i ⊗[R i] V i)
  (hLam : ∀ a v i, Lam (a ⊗ₜ v) i = a i ⊗ₜ v i)
include hσ hω hLam

theorem lam_surj (u : ∀ i, S i ⊗[R i] V i) :
    ∃ P, u - Lam P ∈ piAugmentationIdeal σ ω ^ k • (⊤ : Submodule (∀ i, S i) (∀ i, S i ⊗[R i] V i)) := by
  classical
  have h : ∀ i, ∃ v : (Fin d → Fin k) → V i, u i - ∑ e, imageAugmentationMonomial (σ i) (ω i) e ⊗ₜ[R i] v e ∈
      imageAugmentationIdeal (σ i) (ω i) ^ k • (⊤ : Submodule (S i) (S i ⊗[R i] V i)) := fun i => by
    obtain ⟨b, hb⟩ := hω i
    induction u i using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul y w =>
      obtain ⟨a, ha⟩ := exists_approx (σ i) k (ω i) b (hσ i) hb y
      refine ⟨fun e => a e • w, ?_⟩
      have : y ⊗ₜ[R i] w - ∑ e, imageAugmentationMonomial (σ i) (ω i) e ⊗ₜ[R i] (a e • w) =
          (y - ∑ e, algebraMap (R i) (S i) (a e) * imageAugmentationMonomial (σ i) (ω i) e) • ((1 : S i) ⊗ₜ[R i] w) := by
        simp only [tmul_smul, sub_smul, Finset.sum_smul, smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def]
      rw [this]
      exact Submodule.smul_mem_smul ha trivial
    | add a c ha hc =>
      obtain ⟨va, ha⟩ := ha
      obtain ⟨vc, hc⟩ := hc
      exact ⟨va + vc, by simpa [tmul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_mem ha hc⟩
  choose v hv using h
  refine ⟨∑ e, piAugmentationMonomial k σ ω e ⊗ₜ fun i => v i e, (mem_piAugmentationIdeal_pow_smul_top_iff k σ ω).2 fun i => ?_⟩
  simpa [map_sum, hLam, piAugmentationMonomial] using hv i

theorem lam_inj (P : (∀ i, S i) ⊗[∀ i, R i] (∀ i, V i))
    (h : Lam P ∈ piAugmentationIdeal σ ω ^ k • (⊤ : Submodule (∀ i, S i) (∀ i, S i ⊗[R i] V i))) :
    P ∈ piAugmentationIdeal σ ω ^ k • (⊤ : Submodule (∀ i, S i) ((∀ i, S i) ⊗[∀ i, R i] (∀ i, V i))) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : (Fin d → Fin k) → ∀ i, V i, P - ∑ e, piAugmentationMonomial k σ ω e ⊗ₜ[∀ i, R i] v e ∈
      piAugmentationIdeal σ ω ^ k • (⊤ : Submodule (∀ i, S i) ((∀ i, S i) ⊗[∀ i, R i] (∀ i, V i))) := by
    clear h
    induction P using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul y w =>
      choose b hb using hω
      choose a ha using fun i => exists_approx (σ i) k (ω i) (b i) (hσ i) (hb i) (y i)
      refine ⟨fun e => (fun i => a i e) • w, ?_⟩
      have : y ⊗ₜ[∀ i, R i] w - ∑ e, piAugmentationMonomial k σ ω e ⊗ₜ[∀ i, R i] ((fun i => a i e) • w) =
          (y - ∑ e, algebraMap (∀ i, R i) (∀ i, S i) (fun i => a i e) * piAugmentationMonomial k σ ω e) • ((1 : ∀ i, S i) ⊗ₜ[∀ i, R i] w) := by
        simp only [tmul_smul, sub_smul, Finset.sum_smul, smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def]
      rw [this]
      refine Submodule.smul_mem_smul (mem_piAugmentationIdeal_pow k σ ω fun i => ?_) trivial
      simpa [piAlg_apply, piAugmentationMonomial] using ha i
    | add a c ha hc =>
      obtain ⟨va, ha⟩ := ha
      obtain ⟨vc, hc⟩ := hc
      exact ⟨va + vc, by simpa [tmul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_mem ha hc⟩
  have hL : Lam (∑ e, piAugmentationMonomial k σ ω e ⊗ₜ[∀ i, R i] v e) ∈ piAugmentationIdeal σ ω ^ k • (⊤ : Submodule (∀ i, S i) (∀ i, S i ⊗[R i] V i)) := by
    have := Submodule.smul_mono (le_refl (piAugmentationIdeal σ ω ^ k)) (le_top (a := Submodule.map Lam ⊤))
      ((Submodule.map_smul'' (piAugmentationIdeal σ ω ^ k) ⊤ Lam).le (Submodule.mem_map_of_mem hv))
    simpa [map_sub] using sub_mem h this
  choose ρ hρ using fun i => exists_rho (σ i) k
  choose b hb using hω
  choose z hz using fun i => exists_rel (ω i) (b i) (hσ i) (hb i) (hρ i) (fun e => v e i)
    (by simpa [map_sum, hLam, piAugmentationMonomial] using (mem_piAugmentationIdeal_pow_smul_top_iff k σ ω).1 hL i)
  let c (l : Fin (Fintype.card (Fin d → Fin k))) (e : Fin d → Fin k) : ∀ i, R i := fun i => (ρ i l e : R i)
  have e1 : ∀ e, v e = ∑ l, c l e • fun i => z i l := fun e => funext fun i => by
    rw [hz i e, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply', Int.cast_smul_eq_zsmul]
  have e2 : ∑ e, piAugmentationMonomial k σ ω e ⊗ₜ[∀ i, R i] v e =
      ∑ l, (∑ e, algebraMap (∀ i, R i) (∀ i, S i) (c l e) * piAugmentationMonomial k σ ω e) • ((1 : ∀ i, S i) ⊗ₜ[∀ i, R i] fun i => z i l) := by
    simp only [e1, tmul_sum, tmul_smul, Finset.sum_smul, smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def]
    exact Finset.sum_comm
  refine (Submodule.sub_mem_iff_left _ ?_).1 hv
  rw [e2]
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem_smul (mem_piAugmentationIdeal_pow k σ ω fun i => ?_) trivial
  simpa [piAlg_apply, c, piAugmentationMonomial] using rho_mem (ω i) (hρ i) l

end product

section tensor
variable {R₀ S O D : Type} [CommRing R₀] [CommRing S] [CommRing O] [CommRing D] [Algebra R₀ S] [Algebra R₀ O] [Algebra O D]
  [Algebra S D] [Algebra R₀ D] [IsScalarTower R₀ S D] [IsScalarTower R₀ O D]
  {V W : Type} [AddCommGroup V] [Module R₀ V] [AddCommGroup W] [Module S W]

variable (O D) in
def etaLin (Lam : S ⊗[R₀] V →ₗ[S] W) : D ⊗[O] (O ⊗[R₀] V) →ₗ[D] D ⊗[S] W :=
  (Lam.baseChange D).comp ((AlgebraTensorModule.cancelBaseChange R₀ S D D V).symm.toLinearMap.comp
    (AlgebraTensorModule.cancelBaseChange R₀ O D D V).toLinearMap)

theorem etaLin_tmul (Lam : S ⊗[R₀] V →ₗ[S] W) (a : D) (o : O) (v : V) :
    etaLin O D Lam (a ⊗ₜ (o ⊗ₜ v)) = (o • a) ⊗ₜ Lam (1 ⊗ₜ v) := by
  simp [etaLin]

theorem bijective_of_mod {B P : Type} [AddCommGroup B] [Module S B] [AddCommGroup P] [Module S P] (J : Ideal S) (Lam : P →ₗ[S] W)
    (hB : ∀ j ∈ J, ∀ b : B, j • b = 0) (hs : ∀ w, ∃ x, w - Lam x ∈ J • (⊤ : Submodule S W))
    (hi : ∀ x, Lam x ∈ J • (⊤ : Submodule S W) → x ∈ J • (⊤ : Submodule S P)) :
    Function.Bijective (LinearMap.lTensor B Lam) := by
  let F : P ⧸ J • (⊤ : Submodule S P) →ₗ[S] W ⧸ J • (⊤ : Submodule S W) := Submodule.mapQ _ _ Lam
    (Submodule.smul_le.2 fun j hj m _ => by rw [Submodule.mem_comap, map_smul]; exact Submodule.smul_mem_smul hj trivial)
  have hF : Function.Bijective F := ⟨(injective_iff_map_eq_zero F).2 fun x => Submodule.Quotient.induction_on _ x fun x hx =>
      (Submodule.Quotient.mk_eq_zero _).2 (hi x ((Submodule.Quotient.mk_eq_zero _).1 hx)),
    fun w => Submodule.Quotient.induction_on _ w fun w => let ⟨x, hx⟩ := hs w;
      ⟨Submodule.Quotient.mk x, ((Submodule.Quotient.eq _).2 hx).symm⟩⟩
  let θ : P ⧸ J • (⊤ : Submodule S P) →ₗ[S] B →ₗ[S] B ⊗[S] P := Submodule.liftQ _ (TensorProduct.mk S B P).flip
    (Submodule.smul_le.2 fun j hj m _ => LinearMap.ext fun b => by
      simp [smul_tmul', hB j hj b])
  let inv : B ⊗[S] W →ₗ[S] B ⊗[S] P :=
    TensorProduct.lift ((θ.comp ((LinearEquiv.ofBijective F hF).symm.toLinearMap.comp (Submodule.mkQ _))).flip)
  have h1 : inv.comp (LinearMap.lTensor B Lam) = LinearMap.id := TensorProduct.ext' fun b x => by
    have : (LinearEquiv.ofBijective F hF).symm (Submodule.Quotient.mk (Lam x)) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp [inv, θ, this]
  refine ⟨Function.LeftInverse.injective (g := inv) fun z => congr($h1 z), fun z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul b w =>
    obtain ⟨x, hx⟩ := hs w
    have : b ⊗ₜ[S] (w - Lam x) = 0 := Submodule.smul_induction_on hx
      (fun j hj m _ => by rw [← smul_tmul, hB j hj b, zero_tmul]) fun a c ha hc => by rw [tmul_add, ha, hc, add_zero]
    exact ⟨b ⊗ₜ x, by rw [LinearMap.lTensor_tmul]; exact (sub_eq_zero.1 (by rw [← tmul_sub]; exact this)).symm⟩
  | add a c ha hc =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨c', rfl⟩ := hc
    exact ⟨a' + c', map_add _ _ _⟩

theorem etaLin_bijective {B : Type} [AddCommGroup B] [Module D B] (J : Ideal S) (Lam : S ⊗[R₀] V →ₗ[S] W)
    (hB : ∀ j ∈ J, ∀ b : B, algebraMap S D j • b = 0) (hs : ∀ w, ∃ x, w - Lam x ∈ J • (⊤ : Submodule S W))
    (hi : ∀ x, Lam x ∈ J • (⊤ : Submodule S W) → x ∈ J • (⊤ : Submodule S (S ⊗[R₀] V))) :
    Function.Bijective (LinearMap.lTensor B (etaLin O D Lam)) := by
  let e : (D ⊗[O] (O ⊗[R₀] V)) ≃ₗ[D] D ⊗[S] (S ⊗[R₀] V) :=
    (AlgebraTensorModule.cancelBaseChange R₀ O D D V).trans (AlgebraTensorModule.cancelBaseChange R₀ S D D V).symm
  letI : Module S B := Module.compHom B (algebraMap S D)
  haveI : IsScalarTower S D B := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have key : Function.Bijective (LinearMap.lTensor B (Lam.baseChange D)) := by
    let eP := AlgebraTensorModule.cancelBaseChange S D D B (S ⊗[R₀] V)
    let eW := AlgebraTensorModule.cancelBaseChange S D D B W
    have comm : ∀ z, eW (LinearMap.lTensor B (Lam.baseChange D) z) = LinearMap.lTensor B Lam (eP z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp only [map_add, ha, hc]
      | tmul b y =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a c ha hc => simp only [tmul_add, map_add, ha, hc]
        | tmul a m => simp [eP, eW]
    have : ⇑(LinearMap.lTensor B (Lam.baseChange D)) = ⇑eW.symm ∘ (⇑(LinearMap.lTensor B Lam) ∘ ⇑eP) :=
      funext fun z => eW.eq_symm_apply.2 (comm z)
    rw [this]
    exact eW.symm.bijective.comp ((bijective_of_mod J Lam hB hs hi).comp eP.bijective)
  rw [show etaLin O D Lam = (Lam.baseChange D).comp e.toLinearMap from rfl, LinearMap.lTensor_comp]
  exact key.comp (LinearEquiv.lTensor B e).bijective

end tensor
end ArtinAllFieldsProofs.GroupRingStageLimit
