import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.InvariantCutoffs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.StarShapedExhaustion
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D]

theorem van_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : van Λ V q ≤ van Λ U q :=
  fun _ hf p hp => hf p (h hp)

def compactSupportSubmodule₂ (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) where
  carrier := {f | ∃ C, Cpc C ∧ f ∈ van Λ Cᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨C', hC', hg⟩
    refine ⟨C ∪ C', ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_union₂ hC hC', Submodule.add_mem _ ?_ ?_⟩
    · exact van_anti (Set.compl_subset_compl.2 Set.subset_union_left) q hf
    · exact van_anti (Set.compl_subset_compl.2 Set.subset_union_right) q hg
  zero_mem' := ⟨∅, ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_empty₂, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨C, hC, hf⟩
    exact ⟨C, hC, Submodule.smul_mem _ c hf⟩

theorem mem_compactCochains₂ {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} : f ∈ compactCochains S D Λ q ↔ ∃ C, Cpc C ∧ f ∈ van Λ Cᶜ q := by
  constructor
  · intro hf
    have hle : compactCochains S D Λ q ≤ compactSupportSubmodule₂ (S := S) (D := D) (Λ := Λ) q := iSup₂_le fun C hC g hg => ⟨C, hC, hg⟩
    exact hle hf
  · rintro ⟨C, hC, hf⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C}) => van Λ Cᶜ q) C hC le_rfl) hf

theorem vanishing_le_compactCochains₂ (q : ℕ) : van Λ (Set.univ : Set (S × D)) q ≤ compactCochains S D Λ q := fun f hf =>
  mem_compactCochains₂.2 ⟨∅, ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_empty₂, by simpa using hf⟩

theorem dif_mem_ccs {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ compactCochains S D Λ q) : dif q f ∈ compactCochains S D Λ (q + 1) := by
  obtain ⟨C, hC, h⟩ := mem_compactCochains₂.1 hf
  exact mem_compactCochains₂.2 ⟨C, hC, ArithmeticGroupCohomology.CoboundaryZigzag.dif_van h⟩

theorem dif_dif' (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) : dif (q + 1) (dif q f) = 0 := (alg S S D D Λ).1 q f

section ker
variable (φ : S → S → Λ) (hrow : ∀ σ, {τ | φ σ τ ≠ 0}.Finite)
include hrow

theorem finite_support_kernel_mul {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ q) (σ : S) (x : Fin (q + 1) → D) :
    (Function.support fun τ => φ σ τ * f τ x).Finite :=
  (hrow σ).subset fun τ h h' => h (by simp [show φ σ τ = 0 by simpa using h'])

def kernelOperatorLinear (q : ℕ) : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q where
  toFun := kernelOperator₂ φ
  map_add' f g := by
    funext σ x
    simp only [kernelOperator₂, Pi.add_apply, mul_add]
    exact finsum_add_distrib (finite_support_kernel_mul φ hrow f σ x) (finite_support_kernel_mul φ hrow g σ x)
  map_smul' a f := by
    funext σ x
    simp only [kernelOperator₂, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ a]
    have e1 := finsum_eq_sum_of_support_subset (fun τ => a * (φ σ τ * f τ x))
      (s := (hrow σ).toFinset) (by intro τ h; simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]; intro h0; exact h (by simp [h0]))
    have e2 := finsum_eq_sum_of_support_subset (fun τ => φ σ τ * f τ x)
      (s := (hrow σ).toFinset) (by intro τ h; simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]; intro h0; exact h (by simp [h0]))
    rw [e1, e2, Finset.mul_sum]

theorem kernelOperatorLinear_apply {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ q) : kernelOperatorLinear φ hrow q f = kernelOperator₂ φ f := rfl

theorem eventually_kop_eq_zero {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} {σ : S} {y : D}
    (h : ∀ τ, φ σ τ ≠ 0 → ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), f τ x = 0) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), kernelOperator₂ φ f σ x = 0 := by
  have := (hrow σ).eventually_all.2 (fun τ (hτ : τ ∈ {τ | φ σ τ ≠ 0}) => h τ hτ)
  filter_upwards [this] with x hx
  unfold kernelOperator₂
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro τ
  by_cases h0 : φ σ τ = 0
  · simp [h0]
  · simp [hx τ h0]

theorem kop_mem_van {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ (Set.univ : Set (S × D)) q) :
    kernelOperator₂ φ f ∈ van Λ (Set.univ : Set (S × D)) q := fun p _ =>
  eventually_kop_eq_zero φ hrow fun τ _ => hf (τ, p.2) trivial

theorem kernelOperator_mem_compactSupport (hcol : ∀ τ, {σ | φ σ τ ≠ 0}.Finite) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ compactCochains S D Λ q) :
    kernelOperator₂ φ f ∈ compactCochains S D Λ q := by
  obtain ⟨C, hC, h⟩ := mem_compactCochains₂.1 hf
  refine mem_compactCochains₂.2 ⟨{p | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}, ⟨?_, fun σ => ?_⟩, fun p hp => ?_⟩
  · refine (hC.1.biUnion fun τ _ => hcol τ).subset ?_
    rintro _ ⟨p, ⟨τ, hτ, hp⟩, rfl⟩
    exact Set.mem_biUnion ⟨(τ, p.2), hp, rfl⟩ hτ
  · have : {x | (σ, x) ∈ {p : S × D | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}} =
        ⋃ τ ∈ {τ | φ σ τ ≠ 0}, {x | (τ, x) ∈ C} := by ext x; simp
    rw [this]
    exact (hrow σ).isCompact_biUnion fun τ _ => hC.2 τ
  · refine eventually_kop_eq_zero φ hrow fun τ hτ => h (τ, p.2) fun hc => hp ⟨τ, hτ, hc⟩

theorem kernelOperator_differential {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ q) : kernelOperator₂ φ (dif q f) = dif q (kernelOperator₂ φ f) :=
  ((alg S S D D Λ).2.2.2.2.2.2 φ q f hrow).symm

end ker

section grp
variable [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem trans_apply (q : ℕ) (γ : Γ) (f : AlexanderSpanierCochain₂ S D Λ q) (σ : S) (x : Fin (q + 1) → D) :
    trans Λ Γ q γ f σ x = f (γ⁻¹ • σ) (fun i => γ⁻¹ • x i) := rfl

theorem trans_dif (q : ℕ) (γ : Γ) (f : AlexanderSpanierCochain₂ S D Λ q) :
    trans Λ Γ (q + 1) γ (dif q f) = dif q (trans Λ Γ q γ f) := rfl

variable {φ : S → S → Λ} (hφ : IsKer Γ φ)
include hφ

theorem kernelOperator_translate {q : ℕ} (γ : Γ) (f : AlexanderSpanierCochain₂ S D Λ q) : kernelOperator₂ φ (trans Λ Γ q γ f) = trans Λ Γ q γ (kernelOperator₂ φ f) := by
  funext σ x
  rw [trans_apply]
  simp only [kernelOperator₂]
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
  congr 1; funext τ
  simp only [MulAction.toPerm_apply, trans_apply, inv_smul_smul]
  rw [← hφ.inv γ⁻¹ σ (γ • τ), inv_smul_smul]

theorem kop_mem_invt₂ {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) : kernelOperator₂ φ f ∈ invt Λ Γ q := by
  intro γ σ x
  simp only [kernelOperator₂]
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
  congr 1; funext τ
  simp [MulAction.toPerm, hφ.inv, hf γ τ x]

theorem kop_mem_neg {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ neg Λ Γ (Set.univ : Set (S × D)) q) :
    kernelOperator₂ φ f ∈ neg Λ Γ (Set.univ : Set (S × D)) q :=
  ⟨kop_mem_invt₂ hφ hf.1, kop_mem_van φ hφ.row hf.2⟩

theorem kop_mem_cpt {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ cpt Λ Γ (Set.univ : Set (S × D)) q) :
    kernelOperator₂ φ f ∈ cpt Λ Γ (Set.univ : Set (S × D)) q := by
  obtain ⟨C, hC, -, hf⟩ := ArithmeticGroupCohomology.DiagonalVanishingSplitting.mem_cpt.1 hf
  refine ArithmeticGroupCohomology.DiagonalVanishingSplitting.mem_cpt.2 ⟨{p | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}, ⟨?_, fun σ => ?_⟩, Set.subset_univ _,
    kop_mem_invt₂ hφ hf.1, fun p hp => ?_⟩
  · refine (hC.1.biUnion fun τ _ => hφ.col τ).subset ?_
    rintro _ ⟨p, ⟨τ, hτ, hp⟩, rfl⟩
    exact Set.mem_biUnion ⟨(τ, p.2), hp, rfl⟩ hτ
  · have : {x | (σ, x) ∈ {p : S × D | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}} =
        ⋃ τ ∈ {τ | φ σ τ ≠ 0}, {x | (τ, x) ∈ C} := by ext x; simp
    rw [this]
    exact (hφ.row σ).isCompact_biUnion fun τ _ => hC.2 τ
  · refine eventually_kop_eq_zero φ hφ.row fun τ hτ => hf.2 (τ, p.2) fun ⟨γ, hγ⟩ => hp ⟨γ, ?_⟩
    refine ⟨γ • τ, ?_, hγ⟩
    show φ (γ • p.1) (γ • τ) ≠ 0
    rw [hφ.inv]; exact hτ

end grp
end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.GermExactnessChase
open ArithmeticGroupCohomology.Top
section gen
variable {S S' D Λ Γ : Type} [CommRing Λ]

theorem dif_pull (π : S' → S) (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) : dif q (pull π q f) = pull π (q + 1) (dif q f) :=
  rfl

theorem dif_kernelOp (φ : S → S' → Λ) (hφ : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) (q : ℕ) (f : AlexanderSpanierCochain₂ S' D Λ q) :
    dif q (kernelOperator₂ φ f) = kernelOperator₂ φ (dif q f) :=
  (alg S S' D D Λ).2.2.2.2.2.2 φ q f hφ

theorem kop_eq_sum (φ : S → S' → Λ) (hφ : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ} (f : AlexanderSpanierCochain₂ S' D Λ q) (σ : S)
    (x : Fin (q + 1) → D) : kernelOperator₂ φ f σ x = ∑ τ ∈ (hφ σ).toFinset, φ σ τ * f τ x :=
  finsum_eq_sum_of_support_subset _ fun τ hτ => by
    simp only [Function.mem_support] at hτ
    simpa using left_ne_zero_of_mul hτ

theorem kernelOp_add (φ : S → S' → Λ) (hφ : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ} (f g : AlexanderSpanierCochain₂ S' D Λ q) :
    kernelOperator₂ φ (f + g) = kernelOperator₂ φ f + kernelOperator₂ φ g := by
  funext σ x
  simp only [Pi.add_apply, kop_eq_sum φ hφ, mul_add, Finset.sum_add_distrib]

theorem kernelOperator_neg (φ : S → S' → Λ) (hφ : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ} (f : AlexanderSpanierCochain₂ S' D Λ q) :
    kernelOperator₂ φ (-f) = -kernelOperator₂ φ f := by
  funext σ x
  simp only [Pi.neg_apply, kop_eq_sum φ hφ, mul_neg, Finset.sum_neg_distrib]

theorem kernelOperator_sub₃ (φ : S → S' → Λ) (hφ : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ} (f g : AlexanderSpanierCochain₂ S' D Λ q) :
    kernelOperator₂ φ (f - g) = kernelOperator₂ φ f - kernelOperator₂ φ g := by
  rw [sub_eq_add_neg, kernelOp_add φ hφ, kernelOperator_neg φ hφ, sub_eq_add_neg]

theorem kernelOperator_zero₃ (φ : S → S' → Λ) {q : ℕ} : kernelOperator₂ φ (0 : AlexanderSpanierCochain₂ S' D Λ q) = 0 := by
  funext σ x
  simp [kernelOperator₂]

variable [Group Γ] [MulAction Γ S] [MulAction Γ S'] [MulAction Γ D]

theorem dif_invt {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) : dif q f ∈ invt Λ Γ (q + 1) := by
  intro γ σ x
  simp only [dif, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by rw [← hf γ σ]

theorem pull_invt {π : S' → S} (hπ : ∀ (γ : Γ) p, π (γ • p) = γ • π p) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q}
    (hf : f ∈ invt Λ Γ q) : pull π q f ∈ invt Λ Γ q := by
  intro γ σ x
  show f (π (γ • σ)) _ = f (π σ) x
  rw [hπ]
  exact hf γ _ x

theorem kop_mem_invt_of_isKer {φ : S → S' → Λ} (hφ : IsKer (Λ := Λ) Γ φ) {q : ℕ} {f : AlexanderSpanierCochain₂ S' D Λ q}
    (hf : f ∈ invt Λ Γ q) : kernelOperator₂ φ f ∈ invt Λ Γ q := by
  intro γ σ x
  show (∑ᶠ τ, φ (γ • σ) τ * f τ _) = ∑ᶠ τ, φ σ τ * f τ x
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S')]
  refine finsum_congr fun τ => ?_
  simp only [MulAction.toPerm_apply]
  rw [hφ.inv, hf γ τ x]

theorem kprod_ker {A : Type} [MulAction Γ A] {φ : S → S → Λ} (hφ : IsKer (Λ := Λ) Γ φ) :
    IsKer (Λ := Λ) Γ (diagonalProductKernel A φ) where
  inv γ p p' := by
    simp only [diagonalProductKernel, Prod.smul_fst, Prod.smul_snd, hφ.inv]
    by_cases e : p.1 = p'.1
    · rw [if_pos e, if_pos (congrArg _ e)]
    · rw [if_neg e, if_neg fun h => e (MulAction.injective γ h)]
  row p := by
    refine (((Set.finite_singleton p.1).prod (hφ.row p.2))).subset ?_
    rintro ⟨a, τ⟩ h
    simp only [diagonalProductKernel, Set.mem_ofPred_eq] at h
    by_cases e : p.1 = a
    · simp only [e, if_true] at h
      simpa [e] using h
    · simp [e] at h
  col p := by
    refine (((Set.finite_singleton p.1).prod (hφ.col p.2))).subset ?_
    rintro ⟨a, τ⟩ h
    simp only [diagonalProductKernel, Set.mem_ofPred_eq] at h
    by_cases e : a = p.1
    · simp only [e, if_true] at h
      simpa [e] using h
    · simp [e] at h

theorem kop_kprod_apply {A : Type} (φ : S → S → Λ) {q : ℕ} (f : AlexanderSpanierCochain₂ (A × S) D Λ q) (a : A) (σ : S)
    (x : Fin (q + 1) → D) : kernelOperator₂ (diagonalProductKernel A φ) f (a, σ) x = ∑ᶠ τ, φ σ τ * f (a, τ) x := by
  show (∑ᶠ p : A × S, diagonalProductKernel A φ (a, σ) p * f p x) = _
  have hinj : Function.Injective fun τ : S => (a, τ) := fun _ _ h => (Prod.ext_iff.1 h).2
  have hs : Function.support (fun p : A × S => diagonalProductKernel A φ (a, σ) p * f p x) ⊆ Set.range fun τ : S => (a, τ) := by
    rintro ⟨b, τ⟩ h
    by_cases e : a = b
    · exact ⟨τ, by rw [e]⟩
    · exfalso
      apply h
      simp [diagonalProductKernel, e]
  calc (∑ᶠ p : A × S, diagonalProductKernel A φ (a, σ) p * f p x)
      = ∑ᶠ p, (Set.range fun τ : S => (a, τ)).indicator (fun p : A × S => diagonalProductKernel A φ (a, σ) p * f p x) p := by
        rw [Set.indicator_eq_self.2 hs]
    _ = ∑ᶠ p ∈ Set.range fun τ : S => (a, τ), diagonalProductKernel A φ (a, σ) p * f p x := (finsum_mem_def _ _).symm
    _ = ∑ᶠ τ, diagonalProductKernel A φ (a, σ) (a, τ) * f (a, τ) x := finsum_mem_range hinj
    _ = _ := finsum_congr fun τ => by simp [diagonalProductKernel]

theorem kop_kprod_pull_snd {A : Type} (φ : S → S → Λ) {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ q) :
    kernelOperator₂ (diagonalProductKernel A φ) (pull (Prod.snd : A × S → S) q f) = pull Prod.snd q (kernelOperator₂ φ f) := by
  funext ⟨a, σ⟩ x
  exact kop_kprod_apply φ _ a σ x

theorem kop_kprod_pull {A B : Type} (m : A → B) (φ : S → S → Λ) {π : A × S → B × S} (hπ : ∀ a σ, π (a, σ) = (m a, σ))
    {q : ℕ} (f : AlexanderSpanierCochain₂ (B × S) D Λ q) : kernelOperator₂ (diagonalProductKernel A φ) (pull π q f) = pull π q (kernelOperator₂ (diagonalProductKernel B φ) f) := by
  funext ⟨a, σ⟩ x
  show kernelOperator₂ (diagonalProductKernel A φ) (pull π q f) (a, σ) x = kernelOperator₂ (diagonalProductKernel B φ) f (π (a, σ)) x
  rw [hπ, kop_kprod_apply, kop_kprod_apply]
  exact finsum_congr fun τ => by
    show φ σ τ * f (π (a, τ)) x = _
    rw [hπ]

theorem coboundaryFamily_mono₂ {P Q : Fam S D Λ} (h : ∀ q, P q ≤ Q q) (q : ℕ) : coboundaryFamily₂ P q ≤ coboundaryFamily₂ Q q := by
  cases q with
  | zero => exact bot_le
  | succ q => exact Submodule.map_mono (h q)

theorem dif_eq_zero_of_mem_bnd₂ {P : Fam S D Λ} {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ coboundaryFamily₂ P q) : dif q f = 0 := by
  cases q with
  | zero =>
    have : f = 0 := hf
    rw [this, map_zero]
  | succ q =>
    obtain ⟨g, -, rfl⟩ := hf
    exact ArithmeticGroupCohomology.CoboundaryZigzag.dif_dif q g

theorem mem_invt_of_mem_bnd_invt {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ coboundaryFamily₂ (invt Λ Γ) q) : f ∈ invt Λ Γ q := by
  cases q with
  | zero =>
    have : f = 0 := hf
    rw [this]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨g, hg, rfl⟩ := hf
    exact dif_invt hg

theorem kop_mem_bnd₂ {φ : S → S' → Λ} (hφ : IsKer (Λ := Λ) Γ φ) {q : ℕ} {f : AlexanderSpanierCochain₂ S' D Λ q}
    (hf : f ∈ coboundaryFamily₂ (invt Λ Γ) q) : kernelOperator₂ φ f ∈ coboundaryFamily₂ (invt Λ Γ) q := by
  cases q with
  | zero =>
    have : f = 0 := hf
    rw [this, kernelOperator_zero₃]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨g, hg, rfl⟩ := hf
    exact ⟨kernelOperator₂ φ g, kop_mem_invt_of_isKer hφ hg, dif_kernelOp φ hφ.row q g⟩

end gen
end ArithmeticGroupCohomology.GermExactnessChase
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.GermExactnessChase
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)
  {Λ : Type} [CommRing Λ]

theorem kop_kprod_pull_snd_coset {A : Type} (φ : Cos ι K → Cos ι K → Λ) {q : ℕ} (f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q) :
    kernelOperator₂ (diagonalProductKernel A φ) (pull (snd' (Y := A)) q f) = pull snd' q (kernelOperator₂ φ f) :=
  kop_kprod_pull_snd φ f

theorem kop_kprod_pull_flL (φ : Cos ι K → Cos ι K → Λ) {q : ℕ} (f : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q) :
    kernelOperator₂ (diagonalProductKernel X.Flag φ) (pull (flL X) q f) = pull (flL X) q (kernelOperator₂ (diagonalProductKernel X.Lin φ) f) :=
  kop_kprod_pull (fun F => F.1.1) φ (fun _ _ => rfl) f

theorem kop_kprod_pull_flagToPlane (φ : Cos ι K → Cos ι K → Λ) {q : ℕ} (f : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ q) :
    kernelOperator₂ (diagonalProductKernel X.Flag φ) (pull (flagToPlane X) q f) = pull (flagToPlane X) q (kernelOperator₂ (diagonalProductKernel X.Pln φ) f) :=
  kop_kprod_pull (fun F => F.1.2) φ (fun _ _ => rfl) f

theorem snd_invt {A : Type} [MulAction Γ A] {q : ℕ} {f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q} (hf : f ∈ invt Λ Γ q) :
    pull (snd' (Y := A)) q f ∈ invt Λ Γ q :=
  pull_invt (fun _ _ => rfl) hf

theorem pull_flL_mem_invt {q : ℕ} {f : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q} (hf : f ∈ invt Λ Γ q) :
    pull (flL X) q f ∈ invt Λ Γ q :=
  pull_invt (fun _ _ => rfl) hf

theorem pull_flagToPlane_mem_invt {q : ℕ} {f : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ q} (hf : f ∈ invt Λ Γ q) :
    pull (flagToPlane X) q f ∈ invt Λ Γ q :=
  pull_invt (fun _ _ => rfl) hf

theorem thinPart_mono {ε ε' : ℝ} (h : ε ≤ ε') : thinPart X ε ⊆ thinPart X ε' :=
  fun _ ⟨ℓ, hℓ⟩ => ⟨ℓ, lt_of_lt_of_le hℓ h⟩

theorem thinPartPlanes_mono {ε ε' : ℝ} (h : ε ≤ ε') : thinPartPlanes X ε ⊆ thinPartPlanes X ε' :=
  fun _ ⟨ℓ, ℓ', hn, h₁, h₂, h₃, h₄⟩ =>
    ⟨ℓ, ℓ', hn, h₁, h₂, lt_of_lt_of_le h₃ h, lt_of_lt_of_le h₄ h⟩

theorem cpt_invt {S D : Type} [TopologicalSpace D] [MulAction Γ S] [MulAction Γ D] (O : Set (S × D)) (q : ℕ) :
    cpt Λ Γ O q ≤ invt Λ Γ q :=
  iSup₂_le fun _ _ => inf_le_left

theorem neg_cpt {q : ℕ} {f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q} (hf : f ∈ neg Λ Γ (thinPart X 1) q) :
    f ∈ cpt Λ Γ (Set.univ : Set (Cos ι K × X.D)) q := by
  obtain ⟨C, hC, hsub⟩ := (geometricDatumNice₂ Γ 𝒢 ι K n X).2.2.2 1 one_pos
  have h : neg Λ Γ (thinPart X 1) q ≤ neg Λ Γ (sat Γ C)ᶜ q :=
    ArithmeticGroupCohomology.DiagonalVanishingSplitting.neg_anti (Set.compl_subset_comm.1 hsub) q
  exact (le_iSup₂_of_le (f := fun C _ => neg Λ Γ (sat Γ C)ᶜ q) C ⟨hC, Set.subset_univ _⟩ h) hf

def thin (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q) where
  carrier := {f | ∃ ε : ℝ, 0 < ε ∧ f ∈ neg Λ Γ (thinPart X ε) q}
  add_mem' := by
    rintro f g ⟨ε, h, hf⟩ ⟨ε', h', hg⟩
    exact ⟨min ε ε', lt_min h h',
      Submodule.add_mem _ (ArithmeticGroupCohomology.DiagonalVanishingSplitting.neg_anti (thinPart_mono X (min_le_left _ _)) q hf)
        (ArithmeticGroupCohomology.DiagonalVanishingSplitting.neg_anti (thinPart_mono X (min_le_right _ _)) q hg)⟩
  zero_mem' := ⟨1, one_pos, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨ε, h, hf⟩
    exact ⟨ε, h, Submodule.smul_mem _ c hf⟩

theorem cpt_small {q : ℕ} {f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q} (hf : f ∈ cpt Λ Γ (Set.univ : Set (Cos ι K × X.D)) q) :
    ∃ ε : ℝ, 0 < ε ∧ f ∈ neg Λ Γ (thinPart X ε) q := by
  have h : cpt Λ Γ (Set.univ : Set (Cos ι K × X.D)) q ≤ thin X q := by
    refine iSup₂_le fun C hC g hg => ?_
    obtain ⟨ε, hε, he⟩ := (geometricDatumNice₂ Γ 𝒢 ι K n X).2.2.1 C hC.1
    refine ⟨ε, hε, ArithmeticGroupCohomology.DiagonalVanishingSplitting.neg_anti ?_ q hg⟩
    intro p hp hs
    have : p ∈ sat Γ C ∩ thinPart X ε := ⟨hs, hp⟩
    rw [he] at this
    exact this
  exact h hf

theorem pull_snd_mem_neg_thinPartPlanes {ε : ℝ} {q : ℕ} {f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q} (hf : f ∈ neg Λ Γ (thinPart X ε) q) :
    pull (snd' (Y := X.Pln)) q f ∈ neg Λ Γ (thinPartPlanes X ε) q :=
  ⟨snd_invt X hf.1, fun p ⟨ℓ, _, _, _, _, h, _⟩ => hf.2 (p.1.2, p.2) ⟨ℓ, h⟩⟩

theorem mv_flags (hm : MayerVietorisThinPart) {q : ℕ} {E : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ q} (hE : E ∈ coboundaryFamily₂ (invt Λ Γ) q) :
    ∃ A ∈ coboundaryFamily₂ (invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D)) q,
    ∃ B ∈ coboundaryFamily₂ (invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D)) q,
      pull (flL X) q A - pull (flagToPlane X) q B - E ∈ van Λ (thinPartFlags X 1) q := by
  cases q with
  | zero =>
    have h0 : E = 0 := hE
    refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
    rw [h0, map_zero, map_zero, sub_zero, sub_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨e, he, rfl⟩ := hE
    obtain ⟨a, ha, b, hb, h⟩ := (hm Γ 𝒢 ι K n X Λ 1 one_pos le_rfl).2.2.2.2.2.2 q e he
    refine ⟨dif q a, ⟨a, ha, rfl⟩, dif q b, ⟨b, hb, rfl⟩, ?_⟩
    have h' := ArithmeticGroupCohomology.CoboundaryZigzag.dif_van h
    rwa [map_sub, map_sub, dif_pull, dif_pull] at h'

end ArithmeticGroupCohomology.GermExactnessChase
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.GermExactnessChase
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)
  {Λ : Type} [CommRing Λ]

theorem chase_inj (hm : MayerVietorisThinPart) (φ₁ φ₂ φ₃ : Cos ι K → Cos ι K → Λ) (q : ℕ)
    (k₁ : IsKer Γ φ₁) (k₂ : IsKer Γ φ₂) (k₃ : IsKer Γ φ₃)
    (h₁ : ∀ c ∈ cyc (cpt Λ Γ (Set.univ : Set (Cos ι K × X.D))) (q + 1), kernelOperator₂ φ₁ c ∈ coboundaryFamily₂ (cpt Λ Γ Set.univ) (q + 1))
    (h₂ : ∀ c ∈ cyc (invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D)) (q + 1),
      kernelOperator₂ (diagonalProductKernel X.Lin φ₂) c ∈ coboundaryFamily₂ (invt Λ Γ) (q + 1))
    (h₃ : ∀ c ∈ cyc (invt Λ Γ (S := X.Flag × Cos ι K) (D := X.D)) q, kernelOperator₂ (diagonalProductKernel X.Flag φ₃) c ∈ coboundaryFamily₂ (invt Λ Γ) q)
    (f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (q + 1)) (hf : f ∈ cyc (invt Λ Γ (S := Cos ι K) (D := X.D)) (q + 1))
    (hb : pull (snd' (Y := X.Pln)) (q + 1) f ∈ coboundaryFamily₂ (invt Λ Γ) (q + 1)) :
    kernelOperator₂ φ₁ (kernelOperator₂ φ₃ (kernelOperator₂ φ₂ f)) ∈ coboundaryFamily₂ (invt Λ Γ) (q + 1) := by
  obtain ⟨hfi, hfd⟩ := hf
  have hfd' : dif (q + 1) f = 0 := hfd
  obtain ⟨b, hbi, hbd⟩ := hb
  have kL₂ := kprod_ker (A := X.Lin) k₂
  have kP₂ := kprod_ker (A := X.Pln) k₂
  have kL₃ := kprod_ker (A := X.Lin) k₃
  have kP₃ := kprod_ker (A := X.Pln) k₃
  have kF₃ := kprod_ker (A := X.Flag) k₃
  have hc : pull (snd' (Y := X.Lin)) (q + 1) f ∈ cyc (invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D)) (q + 1) :=
    ⟨snd_invt X hfi, by
      show dif (q + 1) (pull snd' (q + 1) f) = 0
      rw [dif_pull, hfd', map_zero]⟩
  obtain ⟨a, ha, hda⟩ := h₂ _ hc
  rw [kop_kprod_pull_snd_coset] at hda
  have hdb₂ : dif q (kernelOperator₂ (diagonalProductKernel X.Pln φ₂) b) = pull snd' (q + 1) (kernelOperator₂ φ₂ f) := by
    rw [dif_kernelOp _ kP₂.row, hbd, kop_kprod_pull_snd_coset]
  have hw : pull (flL X) q a - pull (flagToPlane X) q (kernelOperator₂ (diagonalProductKernel X.Pln φ₂) b) ∈
      cyc (invt Λ Γ (S := X.Flag × Cos ι K) (D := X.D)) q := by
    refine ⟨Submodule.sub_mem _ (pull_flL_mem_invt X ha) (pull_flagToPlane_mem_invt X (kop_mem_invt_of_isKer kP₂ hbi)), ?_⟩
    show dif q _ = 0
    rw [map_sub, dif_pull, dif_pull, hda, hdb₂]
    exact sub_self _
  have hE := h₃ _ hw
  obtain ⟨A, hA, B, hB, hAB⟩ := mv_flags X hm hE
  rw [kernelOperator_sub₃ _ kF₃.row, kop_kprod_pull_flL, kop_kprod_pull_flagToPlane] at hAB
  obtain ⟨m₁, -, -, -, m₅, m₆, -⟩ := hm Γ 𝒢 ι K n X Λ 1 one_pos le_rfl
  have hglue : pull (flL X) q (kernelOperator₂ (diagonalProductKernel X.Lin φ₃) a - A) -
      pull (flagToPlane X) q (kernelOperator₂ (diagonalProductKernel X.Pln φ₃) (kernelOperator₂ (diagonalProductKernel X.Pln φ₂) b) - B) ∈ van Λ (thinPartFlags X 1) q := by
    have := Submodule.neg_mem _ hAB
    convert this using 1
    simp only [map_sub]
    abel
  obtain ⟨h, hh, hl, -⟩ := m₆ q _ (Submodule.sub_mem _ (kop_mem_invt_of_isKer kL₃ ha) (mem_invt_of_mem_bnd_invt hA)) _
    (Submodule.sub_mem _ (kop_mem_invt_of_isKer kP₃ (kop_mem_invt_of_isKer kP₂ hbi)) (mem_invt_of_mem_bnd_invt hB)) hglue
  have hgi : kernelOperator₂ φ₃ (kernelOperator₂ φ₂ f) - dif q h ∈ invt Λ Γ (q + 1) :=
    Submodule.sub_mem _ (kop_mem_invt_of_isKer k₃ (kop_mem_invt_of_isKer k₂ hfi)) (dif_invt hh)
  have hgl : pull (snd' (Y := X.Lin)) (q + 1) (kernelOperator₂ φ₃ (kernelOperator₂ φ₂ f) - dif q h) ∈ van Λ (thinPartLines X 1) (q + 1) := by
    have h' := ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hl
    rw [map_sub, map_sub, dif_kernelOp _ kL₃.row, hda, dif_eq_zero_of_mem_bnd₂ hA, kop_kprod_pull_snd_coset, dif_pull, sub_zero, ← map_sub] at h'
    exact h'
  have hgn : kernelOperator₂ φ₃ (kernelOperator₂ φ₂ f) - dif q h ∈ neg Λ Γ (thinPart X 1) (q + 1) := ⟨hgi, (m₅ _ _ hgi).2 hgl⟩
  have hgd : dif (q + 1) (kernelOperator₂ φ₃ (kernelOperator₂ φ₂ f) - dif q h) = 0 := by
    rw [map_sub, dif_kernelOp _ k₃.row, dif_kernelOp _ k₂.row, hfd', kernelOperator_zero₃, kernelOperator_zero₃, ArithmeticGroupCohomology.CoboundaryZigzag.dif_dif, sub_zero]
  obtain ⟨c, hc', hdc⟩ := h₁ _ ⟨neg_cpt X hgn, hgd⟩
  refine ⟨c + kernelOperator₂ φ₁ h, Submodule.add_mem _ (cpt_invt _ _ hc') (kop_mem_invt_of_isKer k₁ hh), ?_⟩
  rw [map_add, hdc, dif_kernelOp _ k₁.row, ← kernelOp_add _ k₁.row, sub_add_cancel]

theorem chase_surj (hm : MayerVietorisThinPart) (φ₁ φ₃ : Cos ι K → Cos ι K → Λ) (q : ℕ)
    (k₁ : IsKer Γ φ₁) (k₃ : IsKer Γ φ₃)
    (hK : ∃ c : ℝ, 1 ≤ c ∧ ∀ f ∈ neg Λ Γ (thinPartPlanes X 1) q, kernelOperator₂ (diagonalProductKernel X.Pln φ₁) f ∈ neg Λ Γ (thinPartPlanes X (1 / c)) q)
    (h₁ : ∀ c ∈ cyc (cpt Λ Γ (Set.univ : Set (Cos ι K × X.D))) (q + 1), kernelOperator₂ φ₁ c ∈ coboundaryFamily₂ (cpt Λ Γ Set.univ) (q + 1))
    (h₃ : ∀ c ∈ cyc (invt Λ Γ (S := X.Flag × Cos ι K) (D := X.D)) q, kernelOperator₂ (diagonalProductKernel X.Flag φ₃) c ∈ coboundaryFamily₂ (invt Λ Γ) q)
    (b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ q) (hb : b ∈ cyc (invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D)) q) :
    ∃ f ∈ cyc (invt Λ Γ (S := Cos ι K) (D := X.D)) q,
      kernelOperator₂ (diagonalProductKernel X.Pln φ₁) (kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b) - pull snd' q f ∈ coboundaryFamily₂ (invt Λ Γ) q := by
  obtain ⟨hbi, hbd⟩ := hb
  have hbd' : dif q b = 0 := hbd
  have kP₁ := kprod_ker (A := X.Pln) k₁
  have kP₃ := kprod_ker (A := X.Pln) k₃
  have hw : pull (flagToPlane X) q b ∈ cyc (invt Λ Γ (S := X.Flag × Cos ι K) (D := X.D)) q :=
    ⟨pull_flagToPlane_mem_invt X hbi, by
      show dif q _ = 0
      rw [dif_pull, hbd', map_zero]⟩
  have hE := h₃ _ hw
  obtain ⟨A, hA, B, hB, hAB⟩ := mv_flags X hm hE
  rw [kop_kprod_pull_flagToPlane] at hAB
  obtain ⟨m₁, -, -, -, m₅, m₆, -⟩ := hm Γ 𝒢 ι K n X Λ 1 one_pos le_rfl
  have hglue : pull (flL X) q A - pull (flagToPlane X) q (B + kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b) ∈ van Λ (thinPartFlags X 1) q := by
    convert hAB using 1
    simp only [map_add]
    abel
  have hBi : B + kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b ∈ invt Λ Γ q :=
    Submodule.add_mem _ (mem_invt_of_mem_bnd_invt hB) (kop_mem_invt_of_isKer kP₃ hbi)
  obtain ⟨f₀, hf₀, hl, hp⟩ := m₆ q A (mem_invt_of_mem_bnd_invt hA) _ hBi hglue
  have hdl : pull (snd' (Y := X.Lin)) (q + 1) (dif q f₀) ∈ van Λ (thinPartLines X 1) (q + 1) := by
    have h' := Submodule.neg_mem _ (ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hl)
    rw [map_sub, dif_eq_zero_of_mem_bnd₂ hA, dif_pull, zero_sub, neg_neg] at h'
    exact h'
  have hdi := dif_invt hf₀
  have hdn : dif q f₀ ∈ neg Λ Γ (thinPart X 1) (q + 1) := ⟨hdi, (m₅ _ _ hdi).2 hdl⟩
  obtain ⟨c, hc, hdc⟩ := h₁ _ ⟨neg_cpt X hdn, ArithmeticGroupCohomology.CoboundaryZigzag.dif_dif q f₀⟩
  obtain ⟨ε, hε, hcε⟩ := cpt_small X hc
  obtain ⟨c₁, hc₁, hKc⟩ := hK
  have hf'i : kernelOperator₂ φ₁ f₀ - c ∈ invt Λ Γ q := Submodule.sub_mem _ (kop_mem_invt_of_isKer k₁ hf₀) (cpt_invt _ _ hc)
  have hf'd : dif q (kernelOperator₂ φ₁ f₀ - c) = 0 := by
    rw [map_sub, dif_kernelOp _ k₁.row, hdc, sub_self]
  set δ : ℝ := min (1 / c₁) ε with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) hε
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by linarith)]
    exact hc₁)
  have hpn : B + kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b - pull snd' q f₀ ∈ neg Λ Γ (thinPartPlanes X 1) q :=
    ⟨Submodule.sub_mem _ hBi (snd_invt X hf₀), hp⟩
  have hwn : -kernelOperator₂ (diagonalProductKernel X.Pln φ₁) (B + kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b - pull snd' q f₀) - pull snd' q c ∈
      neg Λ Γ (thinPartPlanes X δ) q :=
    Submodule.sub_mem _ (Submodule.neg_mem _
        (ArithmeticGroupCohomology.DiagonalVanishingSplitting.neg_anti (thinPartPlanes_mono X (min_le_left _ _)) q (hKc _ hpn)))
      (ArithmeticGroupCohomology.DiagonalVanishingSplitting.neg_anti (thinPartPlanes_mono X (min_le_right _ _)) q (pull_snd_mem_neg_thinPartPlanes X hcε))
  have hid : -kernelOperator₂ (diagonalProductKernel X.Pln φ₁) (B + kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b - pull snd' q f₀) - pull snd' q c =
      pull snd' q (kernelOperator₂ φ₁ f₀ - c) - kernelOperator₂ (diagonalProductKernel X.Pln φ₁) (kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b) -
        kernelOperator₂ (diagonalProductKernel X.Pln φ₁) B := by
    rw [kernelOperator_sub₃ _ kP₁.row, kernelOp_add _ kP₁.row, kop_kprod_pull_snd_coset, map_sub]
    abel
  rw [hid] at hwn
  have hkB := kop_mem_bnd₂ kP₁ hB
  have hwd : dif q (pull snd' q (kernelOperator₂ φ₁ f₀ - c) - kernelOperator₂ (diagonalProductKernel X.Pln φ₁) (kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b) -
      kernelOperator₂ (diagonalProductKernel X.Pln φ₁) B) = 0 := by
    rw [map_sub, map_sub, dif_pull, hf'd, dif_eq_zero_of_mem_bnd₂ hkB, dif_kernelOp _ kP₁.row, dif_kernelOp _ kP₃.row, hbd',
      kernelOperator_zero₃, kernelOperator_zero₃, map_zero, sub_zero, sub_zero]
  have hex := (hm Γ 𝒢 ι K n X Λ δ hδ0 hδ1).2.2.1 q ⟨hwn, hwd⟩
  have hex' := coboundaryFamily_mono₂ (fun q => (inf_le_left : neg Λ Γ (thinPartPlanes X δ) q ≤ invt Λ Γ q)) q hex
  refine ⟨kernelOperator₂ φ₁ f₀ - c, ⟨hf'i, hf'd⟩, ?_⟩
  have := Submodule.sub_mem _ (Submodule.neg_mem _ hex') hkB
  convert this using 1
  abel

end ArithmeticGroupCohomology.GermExactnessChase
namespace ArithmeticGroupCohomology.Top
theorem rawBd_of (hm : MayerVietorisThinPart) : BoundaryAnnihilatorChase := by
  intro Γ 𝒢 _ _ ι K n X Λ _ φ₁ φ₂ φ₃ q k₁ k₂ k₃ hs h₁ h₂ h₃
  refine ⟨fun b hb => ArithmeticGroupCohomology.GermExactnessChase.chase_surj X hm φ₁ φ₃ q k₁ k₃ ?_ h₁ h₃ b hb,
    fun f hf hb => ArithmeticGroupCohomology.GermExactnessChase.chase_inj X hm φ₁ φ₂ φ₃ q k₁ k₂ k₃ h₁ h₂ h₃ f hf hb⟩
  obtain ⟨c, hc, hK⟩ := hs φ₁ (by simp)
  exact ⟨c, hc, fun f hf => (hK 1 one_pos q).2.2.1 f hf⟩
end ArithmeticGroupCohomology.Top
end
end
section
set_option linter.unusedSectionVars false
namespace ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.MinimalHeightLines

theorem mvGeo : MayerVietorisThinPart := fun _ _ _ _ _ _ _ X Λ _ ε hε hε1 =>
  ⟨exact_neg_univ X Λ acyc, exact_neg_lines X Λ acyc hε, exact_neg_planes X Λ acyc hε hε1, exact_neg_flags X Λ acyc hε hε1,
    fun q f _ => mvOne X Λ ε q f, fun q a ha b _ hab => mvTwo X Λ hε1 q a ha b hab,
    fun q e he => mvThree X Λ hε1 q e he⟩

end ArithmeticGroupCohomology.Top
end
section
namespace ArithmeticGroupCohomology.Top
theorem epsSurj : EpsSurj := ThinPartSurjectivity.epsSurj_of mvGeo
end ArithmeticGroupCohomology.Top
end
section
namespace ArithmeticGroupCohomology.Top
theorem rawBd : BoundaryAnnihilatorChase := rawBd_of mvGeo
end ArithmeticGroupCohomology.Top
end
