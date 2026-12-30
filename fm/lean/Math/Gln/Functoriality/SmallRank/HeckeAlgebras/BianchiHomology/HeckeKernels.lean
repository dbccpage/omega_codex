import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.HeckeInvariantKernels
open ArithmeticGroupCohomology ArithmeticGroupCohomology.Top

section kernels
variable {Γ S S' D Λ : Type} [Group Γ] [CommRing Λ] [TopologicalSpace D] [MulAction Γ S] [MulAction Γ S']
  [MulAction Γ D]

theorem kernelOperator_mem_negligible (φ : S → S' → Λ) (hi : ∀ (γ : Γ) σ τ, φ (γ • σ) (γ • τ) = φ σ τ)
    (hr : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) (U : Set (S × D)) (U' : Set (S' × D))
    (h : ∀ σ x τ, (σ, x) ∈ U → φ σ τ ≠ 0 → (τ, x) ∈ U') (q : ℕ) (f : AlexanderSpanierCochain₂ S' D Λ q)
    (hf : f ∈ neg Λ Γ U' q) : kernelOperator₂ φ f ∈ neg Λ Γ U q := by
  have hf' := Submodule.mem_inf.1 (show f ∈ invt Λ Γ q ⊓ van Λ U' q from hf)
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · intro γ σ x
    show ∑ᶠ τ, φ (γ • σ) τ * f τ (fun i => γ • x i) = ∑ᶠ τ, φ σ τ * f τ x
    rw [← finsum_comp_equiv (MulAction.toPerm γ)]
    refine finsum_congr fun τ => ?_
    rw [MulAction.toPerm_apply, hi, hf'.1 γ τ x]
  · rintro ⟨σ, x⟩ hp
    have h1 : ∀ᶠ y in 𝓝 (fun _ : Fin (q + 1) => x), ∀ τ ∈ {τ | φ σ τ ≠ 0}, f τ y = 0 :=
      (Filter.eventually_all_finite (hr σ)).2 fun τ hτ => hf'.2 (τ, x) (h σ x τ hp hτ)
    filter_upwards [h1] with y hy
    show ∑ᶠ τ, φ σ τ * f τ y = 0
    refine finsum_eq_zero_of_forall_eq_zero fun τ => ?_
    by_cases h0 : φ σ τ = 0
    · simp [h0]
    · simp [hy τ h0]

theorem kprod_ne {A : Type} {φ : S → S → Λ} {p p' : A × S} (h : diagonalProductKernel A φ p p' ≠ 0) :
    p.1 = p'.1 ∧ φ p.2 p'.2 ≠ 0 := by
  classical
  unfold diagonalProductKernel at h
  by_cases e : p.1 = p'.1
  · exact ⟨e, by simpa [e] using h⟩
  · simp [e] at h

theorem kprod_inv {A : Type} [MulAction Γ A] {φ : S → S → Λ}
    (hi : ∀ (γ : Γ) σ τ, φ (γ • σ) (γ • τ) = φ σ τ) (γ : Γ) (p p' : A × S) :
    diagonalProductKernel A φ (γ • p) (γ • p') = diagonalProductKernel A φ p p' := by
  have e : γ • p.1 = γ • p'.1 ↔ p.1 = p'.1 := (MulAction.injective γ).eq_iff
  unfold diagonalProductKernel
  simp only [Prod.smul_fst, Prod.smul_snd, hi]
  by_cases h : p.1 = p'.1
  · rw [if_pos h, if_pos (e.2 h)]
  · rw [if_neg h, if_neg fun h' => h (e.1 h')]

theorem kprod_row {A : Type} {φ : S → S → Λ} (hr : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) (p : A × S) :
    {p' | diagonalProductKernel A φ p p' ≠ 0}.Finite := by
  refine ((hr p.2).image fun τ => (p.1, τ)).subset fun p' hp => ?_
  obtain ⟨e, h⟩ := kprod_ne hp
  exact ⟨p'.2, h, Prod.ext e rfl⟩
end kernels

section coef
variable {𝒢 Λ : Type} [Group 𝒢] [CommRing Λ] {K : Subgroup 𝒢}

open Classical in
def lin (K : Subgroup 𝒢) (x : 𝒢) : MonoidAlgebra Λ 𝒢 →ₗ[Λ] Λ :=
  Finsupp.linearCombination Λ (fun h : 𝒢 => if x⁻¹ * h ∈ K then (1 : Λ) else 0) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv Λ).toLinearMap

open Classical in
theorem lin_apply (c : MonoidAlgebra Λ 𝒢) (x : 𝒢) : lin K x c = cosetCoef K c x := by
  show Finsupp.linearCombination Λ _ c.coeff = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, cosetCoef, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs <;> simp

open Classical in
theorem lin_single (x h : 𝒢) (c : Λ) :
    lin K x (MonoidAlgebra.single h c) = if x⁻¹ * h ∈ K then c else 0 := by
  show Finsupp.linearCombination Λ _ (MonoidAlgebra.single h c).coeff = _
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
  split_ifs <;> simp

theorem lin_gen (u : 𝒢) (k : 𝒢) (hk : k ∈ K) (b : MonoidAlgebra Λ 𝒢) :
    lin K u (b * (MonoidAlgebra.single k (1 : Λ) - MonoidAlgebra.single 1 (1 : Λ))) = 0 := by
  classical
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | single h c =>
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, map_sub, lin_single,
      lin_single]
    have : u⁻¹ * (h * k) ∈ K ↔ u⁻¹ * (h * 1) ∈ K := by
      rw [← mul_assoc, ← mul_assoc, mul_one]; exact Subgroup.mul_mem_cancel_right K hk
    simp [this]

theorem lin_ideal (u : 𝒢) {y : MonoidAlgebra Λ 𝒢} (hy : y ∈ (Level.triv Λ K).ideal) : lin K u y = 0 := by
  have key : ∀ b : MonoidAlgebra Λ 𝒢, lin K u (b * y) = 0 := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      intro b
      exact lin_gen u k.1 k.2 b
    | zero => simp
    | add x y _ _ hx hy => intro b; rw [mul_add, map_add, hx, hy, add_zero]
    | smul a y _ hy => intro b; rw [smul_eq_mul, ← mul_assoc]; exact hy _
  simpa using key 1

theorem lin_mul (k x : 𝒢) (t : MonoidAlgebra Λ 𝒢) :
    lin K x (MonoidAlgebra.single k (1 : Λ) * t) = lin K (k⁻¹ * x) t := by
  classical
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [mul_add, map_add, map_add, hs, ht]
  | single h c =>
    rw [MonoidAlgebra.single_mul_single, lin_single, lin_single]
    simp [mul_assoc]

theorem coef_left {t : MonoidAlgebra Λ 𝒢} (ht : t ∈ (Level.triv Λ K).hecke) {k : 𝒢} (hk : k ∈ K) (x : 𝒢) :
    cosetCoef K t (k * x) = cosetCoef K t x := by
  have hg : MonoidAlgebra.single k⁻¹ (1 : Λ) - MonoidAlgebra.single 1 (1 : Λ) ∈ (Level.triv Λ K).ideal :=
    Ideal.subset_span ⟨⟨k⁻¹, K.inv_mem hk⟩, rfl⟩
  have h0 := lin_ideal (K := K) x (ht _ hg)
  rw [sub_mul, map_sub, lin_mul, lin_mul, inv_inv, inv_one, one_mul, sub_eq_zero, lin_apply, lin_apply] at h0
  exact h0

theorem coef_right (t : MonoidAlgebra Λ 𝒢) {k : 𝒢} (hk : k ∈ K) (x : 𝒢) :
    cosetCoef K t (x * k) = cosetCoef K t x := by
  classical
  unfold cosetCoef
  refine Finset.sum_congr (Finset.filter_congr fun h _ => ?_) fun _ _ => rfl
  rw [mul_inv_rev, mul_assoc]
  exact Subgroup.mul_mem_cancel_left K (K.inv_mem hk)

theorem coef_ne {c : MonoidAlgebra Λ 𝒢} {x : 𝒢} (h : cosetCoef K c x ≠ 0) :
    ∃ h' ∈ c.coeff.support, x⁻¹ * h' ∈ K := by
  classical
  obtain ⟨h', hm, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨h', (Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2⟩
end coef

section hecke
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}
variable {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T]

def cosetOf (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (x : 𝒢) : Cos ι K := (QuotientGroup.mk x : 𝒢 ⧸ K)

theorem cosetOf_rep (σ : Cos ι K) : cosetOf ι K (rep σ) = σ := QuotientGroup.out_eq' (s := K) σ

theorem cosetOf_eq {x y : 𝒢} : cosetOf ι K x = cosetOf ι K y ↔ x⁻¹ * y ∈ K := QuotientGroup.eq

theorem smul_cosetOf (γ : Γ) (x : 𝒢) : γ • cosetOf ι K x = cosetOf ι K (ι γ * x) := rfl

theorem coef_bi {t : MonoidAlgebra Λ 𝒢} (ht : t ∈ (Level.triv Λ K).hecke) {u u' v v' : 𝒢}
    (hu : u⁻¹ * u' ∈ K) (hv : v⁻¹ * v' ∈ K) : cosetCoef K t (u⁻¹ * v) = cosetCoef K t (u'⁻¹ * v') := by
  have e : u'⁻¹ * v' = (u⁻¹ * u')⁻¹ * ((u⁻¹ * v) * (v⁻¹ * v')) := by group
  rw [e, coef_left ht (K.inv_mem hu), coef_right t hv]

theorem rep_smul (γ : Γ) (σ : Cos ι K) : (rep (γ • σ))⁻¹ * (ι γ * rep σ) ∈ K := by
  apply cosetOf_eq (ι := ι).1
  rw [cosetOf_rep, ← smul_cosetOf, cosetOf_rep]

theorem heckeKernel_smul_smul (a : (Level.triv Λ K).Act T) (t : T) (γ : Γ) (σ τ : Cos ι K) :
    hk a t (γ • σ) (γ • τ) = hk a t σ τ := by
  unfold hk
  rw [coef_bi (a.mem t) (rep_smul γ σ) (rep_smul γ τ)]
  congr 1
  group

theorem exists_support_of_heckeKernel_ne_zero {a : (Level.triv Λ K).Act T} {t : T} {σ τ : Cos ι K} (h : hk a t σ τ ≠ 0) :
    ∃ g ∈ (a.op t).coeff.support, cosetOf ι K (rep σ * g) = τ := by
  obtain ⟨g, hg, hm⟩ := coef_ne h
  refine ⟨g, hg, ?_⟩
  rw [← cosetOf_rep τ, cosetOf_rep τ]
  conv_rhs => rw [← cosetOf_rep τ]
  refine (cosetOf_eq.2 ?_).symm
  simpa [mul_assoc] using hm

theorem finite_support_hk_row (a : (Level.triv Λ K).Act T) (t : T) (σ : Cos ι K) : {τ | hk a t σ τ ≠ 0}.Finite := by
  refine ((a.op t).coeff.support.finite_toSet.image fun g => cosetOf ι K (rep σ * g)).subset fun τ hτ => ?_
  obtain ⟨g, hg, e⟩ := exists_support_of_heckeKernel_ne_zero hτ
  exact ⟨g, hg, e⟩

theorem hk_eq_hk_swap_of_transp {a a' : (Level.triv Λ K).Act T} (h : Transp a a') (t : T) (σ τ : Cos ι K) :
    hk a t σ τ = hk a' t τ σ := by
  unfold hk
  rw [h t, mul_inv_rev, inv_inv]

def bound (X : Geom ι K n) (s : Finset 𝒢) : ℝ := 1 + ∑ g ∈ s, Classical.choose (X.shift g)

theorem bound_ge (X : Geom ι K n) (s : Finset 𝒢) {g : 𝒢} (hg : g ∈ s) :
    Classical.choose (X.shift g) ≤ bound X s := by
  have hp : ∀ g' ∈ s, 0 ≤ Classical.choose (X.shift g') := fun g' _ =>
    (Classical.choose_spec (X.shift g')).1.le
  have := Finset.single_le_sum hp hg
  unfold bound
  linarith

theorem one_le_bound (X : Geom ι K n) (s : Finset 𝒢) : 1 ≤ bound X s := by
  have hp : ∀ g' ∈ s, 0 ≤ Classical.choose (X.shift g') := fun g' _ =>
    (Classical.choose_spec (X.shift g')).1.le
  have := Finset.sum_nonneg hp
  unfold bound
  linarith

theorem short_step (X : Geom ι K n) (a : (Level.triv Λ K).Act T) (t : T) {ε : ℝ} (hε : 0 < ε)
    {σ τ : Cos ι K} (h : hk a t σ τ ≠ 0) {ℓ : X.Lin} {x : X.D}
    (hs : Short X (ε / bound X (a.op t).coeff.support) ℓ σ x) : Short X ε ℓ τ x := by
  obtain ⟨g, hg, e⟩ := exists_support_of_heckeKernel_ne_zero h
  obtain ⟨hc, hsh⟩ := Classical.choose_spec (X.shift g)
  have hle := bound_ge X _ hg
  have hb : 0 < bound X (a.op t).coeff.support := lt_of_lt_of_le one_pos (one_le_bound X _)
  have hK : (rep σ * g)⁻¹ * rep τ ∈ K := cosetOf_eq (ι := ι).1 (by rw [cosetOf_rep, e])
  have h1 := X.invK ℓ (rep σ * g) x _ hK
  rw [mul_inv_cancel_left] at h1
  have h2 := hsh ℓ (rep σ) x
  have hS : X.ht ℓ (rep σ) x < ε / bound X (a.op t).coeff.support := hs
  show X.ht ℓ (rep τ) x < ε
  rw [h1]
  calc _ ≤ _ := h2
    _ < Classical.choose (X.shift g) * (ε / bound X (a.op t).coeff.support) := mul_lt_mul_of_pos_left hS hc
    _ ≤ bound X (a.op t).coeff.support * (ε / bound X (a.op t).coeff.support) :=
        mul_le_mul_of_nonneg_right hle (div_pos hε hb).le
    _ = ε := mul_div_cancel₀ _ hb.ne'
end hecke
end ModularityOverCMFields.HeckeInvariantKernels

open ModularityOverCMFields.HeckeInvariantKernels in
theorem ArithmeticGroupCohomology.Top.hkProp : ArithmeticGroupCohomology.Top.HeckeKernelProperties := by
  intro Γ 𝒢 _ _ ι K n X Λ T _ _ _ a a' hT t
  have hi := heckeKernel_smul_smul (ι := ι) a t
  have hr := finite_support_hk_row (ι := ι) a t
  refine ⟨⟨hi, hr, fun τ => ?_⟩, bound X (a.op t).coeff.support, one_le_bound X _, fun ε hε q =>
    ⟨fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩⟩
  · refine (finite_support_hk_row (ι := ι) a' t τ).subset fun σ hσ => ?_
    show hk a' t τ σ ≠ 0
    rw [← hk_eq_hk_swap_of_transp hT]; exact hσ
  · refine kernelOperator_mem_negligible (Γ := Γ) _ hi hr _ _ (fun σ x τ hp h0 => ?_) q f hf
    obtain ⟨ℓ, hℓ⟩ := hp
    exact ⟨ℓ, short_step X a t hε h0 hℓ⟩
  · refine kernelOperator_mem_negligible (Γ := Γ) _ (kprod_inv hi) (kprod_row hr) _ _ (fun p x p' hp h0 => ?_) q f hf
    obtain ⟨e, h1⟩ := kprod_ne h0
    obtain ⟨ℓ, σ⟩ := p
    obtain ⟨ℓ', τ⟩ := p'
    obtain rfl : ℓ = ℓ' := e
    exact short_step X a t hε h1 hp
  · refine kernelOperator_mem_negligible (Γ := Γ) _ (kprod_inv hi) (kprod_row hr) _ _ (fun p x p' hp h0 => ?_) q f hf
    obtain ⟨e, h1⟩ := kprod_ne h0
    obtain ⟨W, σ⟩ := p
    obtain ⟨W', τ⟩ := p'
    obtain rfl : W = W' := e
    obtain ⟨l₁, l₂, hne, i₁, i₂, s₁, s₂⟩ := hp
    exact ⟨l₁, l₂, hne, i₁, i₂, short_step X a t hε h1 s₁, short_step X a t hε h1 s₂⟩
  · refine kernelOperator_mem_negligible (Γ := Γ) _ (kprod_inv hi) (kprod_row hr) _ _ (fun p x p' hp h0 => ?_) q f hf
    obtain ⟨e, h1⟩ := kprod_ne h0
    obtain ⟨F, σ⟩ := p
    obtain ⟨F', τ⟩ := p'
    obtain rfl : F = F' := e
    obtain ⟨hl, l₁, l₂, hne, i₁, i₂, s₁, s₂⟩ := hp
    exact ⟨short_step X a t hε h1 hl, l₁, l₂, hne, i₁, i₂, short_step X a t hε h1 s₁,
      short_step X a t hε h1 s₂⟩

end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CosetChainFunctionals
open ArithmeticGroupCohomology ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢}
variable {Λ T : Type} [Field Λ] [CommRing T] [Algebra Λ T]

def cs (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (x : 𝒢) : Cos ι K := (QuotientGroup.mk x : 𝒢 ⧸ K)

theorem cs_rep (σ : Cos ι K) : cs ι K (rep σ) = σ := QuotientGroup.out_eq' (s := K) σ

theorem cs_eq {x y : 𝒢} : cs ι K x = cs ι K y ↔ x⁻¹ * y ∈ K := QuotientGroup.eq

theorem smul_cs (γ : Γ) (x : 𝒢) : γ • cs ι K x = cs ι K (ι γ * x) := rfl

variable (a' : (Level.triv Λ K).Act T)

theorem val_inv (f : Fn a' Λ) (x : 𝒢) (k : 𝒢) (hk : k ∈ K) : f.val (x * k) = f.val x := by
  have h := f.2 ⟨k, hk⟩ x
  have e : (Level.triv Λ K).χ ⟨k, hk⟩ = 1 := rfl
  rw [e, Units.val_one, one_smul] at h
  exact h

theorem val_rep (f : Fn a' Λ) (x : 𝒢) : f.val (rep (cs ι K x)) = f.val x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K x
  have : rep (cs ι K x) = x * h := hh
  rw [this]; exact val_inv a' f x h h.2

def cosetEvalFunctional (f : Fn a' Λ) : MonoidAlgebra Λ (Cos ι K) →ₗ[Λ] Λ :=
  Finsupp.linearCombination Λ (fun σ : Cos ι K => f.val (rep σ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv Λ).toLinearMap

theorem cosetEvalFunctional_apply (f : Fn a' Λ) (m : MonoidAlgebra Λ (Cos ι K)) :
    cosetEvalFunctional a' f m = Finsupp.linearCombination Λ (fun σ : Cos ι K => f.val (rep σ)) m.coeff := rfl

theorem cosetEvalFunctional_single (f : Fn a' Λ) (x : 𝒢) :
    cosetEvalFunctional a' f (MonoidAlgebra.single (cs ι K x) 1) = f.val x := by
  rw [cosetEvalFunctional_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, one_smul, val_rep]

def un (l : MonoidAlgebra Λ (Cos ι K) →ₗ[Λ] Λ) : Fn a' Λ :=
  ⟨fun x => l (MonoidAlgebra.single (cs ι K x) 1), fun k g => by
    have h1 : cs ι K (g * k) = cs ι K g := cs_eq.2 (by
      have : (k : 𝒢) ∈ K := k.2
      simpa using this)
    have e : (Level.triv Λ K).χ k = 1 := rfl
    rw [e]
    simp [h1]⟩

theorem functionOfFunctional_val (l : MonoidAlgebra Λ (Cos ι K) →ₗ[Λ] Λ) (x : 𝒢) :
    (un a' l).val x = l (MonoidAlgebra.single (cs ι K x) 1) := rfl

theorem lin_ext {X : Type} {l l' : MonoidAlgebra Λ X →ₗ[Λ] Λ}
    (h : ∀ τ, l (MonoidAlgebra.single τ 1) = l' (MonoidAlgebra.single τ 1)) : l = l' := by
  refine LinearMap.ext fun m => ?_
  induction m using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single τ c =>
    have : (MonoidAlgebra.single τ c : MonoidAlgebra Λ X) = c • MonoidAlgebra.single τ 1 := by simp
    rw [this, map_smul, map_smul, h]

theorem evf_un_eq_self (l : MonoidAlgebra Λ (Cos ι K) →ₗ[Λ] Λ) : cosetEvalFunctional a' (un a' l) = l := by
  refine lin_ext fun τ => ?_
  have := cosetEvalFunctional_single (ι := ι) a' (un a' l) (rep τ)
  rw [cs_rep] at this
  rw [this, functionOfFunctional_val, cs_rep]

theorem transl_eq (c : MonoidAlgebra Λ 𝒢) (f : 𝒢 → Λ) (y : 𝒢) :
    transl Λ c f y = Finsupp.linearCombination Λ (fun h => f (y * h)) c.coeff := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [transl_single]

theorem col_eq (c : MonoidAlgebra Λ 𝒢) (y : 𝒢) (σ : Cos ι K) :
    (Finsupp.mapDomain (fun h => cs ι K (y * h)) c.coeff) σ = cosetCoef K c (y⁻¹ * rep σ) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, cosetCoef, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  have : cs ι K (y * h) = σ ↔ (y⁻¹ * rep σ)⁻¹ * h ∈ K := by
    conv_lhs => rw [← cs_rep σ]
    rw [cs_eq, ← Subgroup.inv_mem_iff]
    simp [mul_assoc]
  by_cases hh : cs ι K (y * h) = σ
  · rw [Finsupp.single_apply, if_pos hh, if_pos (this.1 hh)]
  · rw [Finsupp.single_apply, if_neg hh, if_neg fun q => hh (this.2 q)]

end ModularityOverCMFields.CosetChainFunctionals
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CosetChainFunctionals
open ArithmeticGroupCohomology ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢}
variable {Λ T : Type} [Field Λ] [CommRing T] [Algebra Λ T]
variable (a' : (Level.triv Λ K).Act T)

abbrev CosetPermutationRep₃ (Λ : Type) [Field Λ] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) : Rep Λ Γ := Rep.ofMulAction Λ Γ (Cos ι K)

def pr {n : ℕ} (ψ : (Fin n → Γ) → Fn a' Λ) : ((Fin n → Γ) →₀ (CosetPermutationRep₃ Λ ι K)) →ₗ[Λ] Λ :=
  Finsupp.lsum Λ fun g => cosetEvalFunctional (ι := ι) a' (ψ g)

theorem cochainPairing_single {n : ℕ} (ψ : (Fin n → Γ) → Fn a' Λ) (g : Fin n → Γ) (m : CosetPermutationRep₃ Λ ι K) :
    pr a' ψ (Finsupp.single g m) = cosetEvalFunctional (ι := ι) a' (ψ g) m := by
  simp [pr]

def evalAtElement (x : 𝒢) : Fn a' Λ →ₗ[Λ] Λ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem neg_pow_smul (m : ℕ) (f : Fn a' Λ) : ((-1 : T) ^ m) • f = ((-1 : Λ) ^ m) • f := by
  rcases Nat.even_or_odd m with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow]

theorem d_val {n : ℕ} (ψ : (Fin n → Γ) → Fn a' Λ) (g : Fin (n + 1) → Γ) (x : 𝒢) :
    Fn.val (a := a') (N := Λ) (inhomogeneousCochains.d (coef a' Λ ι) n ψ g) x =
      (ψ fun i => g i.succ).val ((ι (g 0))⁻¹ * x) +
        ∑ j : Fin (n + 1), (-1 : Λ) ^ ((j : ℕ) + 1) * (ψ (Fin.contractNth j (· * ·) g)).val x := by
  have e : Fn.val (a := a') (N := Λ) (inhomogeneousCochains.d (coef a' Λ ι) n ψ g) x =
      evalAtElement a' x ((coef a' Λ ι).ρ (g 0) (ψ fun i => g i.succ) + ∑ j : Fin (n + 1),
        (-1 : T) ^ ((j : ℕ) + 1) • ψ (Fin.contractNth j (· * ·) g)) := rfl
  rw [e, map_add, map_sum]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [neg_pow_smul, map_smul]
  rfl

theorem adj {n : ℕ} (ψ : (Fin n → Γ) → Fn a' Λ) :
    pr (ι := ι) a' (inhomogeneousCochains.d (coef a' Λ ι) n ψ) =
      pr a' ψ ∘ₗ (groupHomology.inhomogeneousChains.d (CosetPermutationRep₃ Λ ι K) n).hom := by
  refine Finsupp.lhom_ext' fun g => lin_ext fun τ => ?_
  obtain ⟨x, rfl⟩ : ∃ x, τ = cs ι K x := ⟨rep τ, (cs_rep τ).symm⟩
  have h1 : (groupHomology.inhomogeneousChains.d (CosetPermutationRep₃ Λ ι K) n).hom (Finsupp.single g (MonoidAlgebra.single (cs ι K x) 1)) = _ :=
    groupHomology.inhomogeneousChains.d_single n g _
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [h1, cochainPairing_single, cosetEvalFunctional_single, d_val, map_add, map_sum, cochainPairing_single]
  have h2 : (CosetPermutationRep₃ Λ ι K).ρ (g 0)⁻¹ (MonoidAlgebra.single (cs ι K x) 1) =
      MonoidAlgebra.single (cs ι K ((ι (g 0))⁻¹ * x)) 1 := by
    have := Representation.ofMulAction_single (k := Λ) (G := Γ) (H := Cos ι K) (g 0)⁻¹ (cs ι K x) 1
    rw [smul_cs] at this
    rw [← map_inv ι (g 0)]
    exact this
  rw [h2, cosetEvalFunctional_single]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, cochainPairing_single, cosetEvalFunctional_single, smul_eq_mul]

theorem cochainPairing_surjective {n : ℕ} (L : ((Fin n → Γ) →₀ (CosetPermutationRep₃ Λ ι K)) →ₗ[Λ] Λ) :
    pr a' (fun g => un (ι := ι) a' (L ∘ₗ Finsupp.lsingle g)) = L := by
  refine Finsupp.lhom_ext fun g m => ?_
  rw [cochainPairing_single, evf_un_eq_self]
  rfl

theorem cochainPairing_injective {n : ℕ} (ψ : (Fin n → Γ) → Fn a' Λ) (h : pr (ι := ι) a' ψ = 0) : ψ = 0 := by
  refine funext fun g => Fn.ext fun x => ?_
  have := cochainPairing_single (ι := ι) a' ψ g (MonoidAlgebra.single (cs ι K x) 1)
  rw [h, cosetEvalFunctional_single] at this
  exact this.symm

theorem cochainPairing_zero {n : ℕ} : pr (ι := ι) a' (0 : (Fin n → Γ) → Fn a' Λ) = 0 := by
  refine Finsupp.lhom_ext fun g m => ?_
  rw [cochainPairing_single]
  have : cosetEvalFunctional (ι := ι) a' ((0 : (Fin n → Γ) → Fn a' Λ) g) = 0 := lin_ext fun τ => by
    obtain ⟨x, rfl⟩ : ∃ x, τ = cs ι K x := ⟨rep τ, (cs_rep τ).symm⟩
    rw [cosetEvalFunctional_single]; rfl
  rw [this]; simp

variable {a'} in
theorem cosetEvalFunctional_hecke {a : (Level.triv Λ K).Act T} (hT : Transp a a') (t : T)
    (F : CosetPermutationRep₃ Λ ι K ⟶ CosetPermutationRep₃ Λ ι K)
    (hF : ∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = hk (ι := ι) a t σ τ) (f : Fn a' Λ)
    (m : CosetPermutationRep₃ Λ ι K) : cosetEvalFunctional (ι := ι) a' (t • f) m = cosetEvalFunctional (ι := ι) a' f (F.hom m) := by
  have : cosetEvalFunctional (ι := ι) a' (t • f) = cosetEvalFunctional (ι := ι) a' f ∘ₗ F.hom.toLinearMap := lin_ext fun τ => by
    obtain ⟨x, hx⟩ : ∃ x, τ = cs ι K x := ⟨rep τ, (cs_rep τ).symm⟩
    have h1 : (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff =
        Finsupp.mapDomain (fun h => cs ι K (rep τ * h)) (a'.op t).coeff := by
      refine Finsupp.ext fun σ => ?_
      rw [hF, col_eq, hk, hT]
      simp
    have h2 : cosetEvalFunctional (ι := ι) a' (t • f) (MonoidAlgebra.single τ 1) = transl Λ (a'.op t) f.val (rep τ) := by
      have := cosetEvalFunctional_single (ι := ι) a' (t • f) (rep τ)
      rw [cs_rep] at this
      exact this
    show _ = cosetEvalFunctional (ι := ι) a' f (F.hom (MonoidAlgebra.single τ 1))
    have h3 : (fun h => f.val (rep τ * h)) = (fun σ => f.val (rep σ)) ∘ fun h => cs ι K (rep τ * h) :=
      funext fun h => (val_rep a' f _).symm
    rw [h2, transl_eq, cosetEvalFunctional_apply, h1, Finsupp.linearCombination_mapDomain, h3]
  rw [this]; rfl

end ModularityOverCMFields.CosetChainFunctionals
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CosetChainFunctionals
open ArithmeticGroupCohomology ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢}
variable {Λ T : Type} [Field Λ] [CommRing T] [Algebra Λ T]
variable (a' : (Level.triv Λ K).Act T)

theorem pi_zero {R J : Type} [Ring R] {c : ComplexShape J} (C : HomologicalComplex (ModuleCat.{0} R) c)
    (i j : J) (hi : c.prev j = i) (z : C.cycles j) (h : C.homologyπ j z = 0) :
    ∃ x : C.X i, C.toCycles i j x = z := by
  have hS := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (C.toCycles i j) (C.homologyπ j) (C.toCycles_comp_homologyπ i j))
    (C.homologyIsCokernel i j hi)
  exact (ShortComplex.moduleCat_exact_iff _).1 hS z h

theorem to_i {R J : Type} [Ring R] {c : ComplexShape J} (C : HomologicalComplex (ModuleCat.{0} R) c)
    (i j : J) (x : C.X i) : C.iCycles j (C.toCycles i j x) = C.d i j x := by
  rw [← C.toCycles_i i j]; rfl

theorem to_pi {R J : Type} [Ring R] {c : ComplexShape J} (C : HomologicalComplex (ModuleCat.{0} R) c)
    (i j : J) (x : C.X i) : C.homologyπ j (C.toCycles i j x) = 0 := by
  have := C.toCycles_comp_homologyπ i j
  exact congrArg (fun f => f.hom x) this

theorem i_d {R J : Type} [Ring R] {c : ComplexShape J} (C : HomologicalComplex (ModuleCat.{0} R) c)
    (i j : J) (z : C.cycles i) : C.d i j (C.iCycles i z) = 0 := by
  have := C.iCycles_d i j
  exact congrArg (fun f => f.hom z) this

theorem killed {r : ℕ} (t : T) (ht : ∀ x : coh a' Λ ι r, t • x = 0) (φ : (Fin r → Γ) → Fn a' Λ)
    (hφ : inhomogeneousCochains.d (coef a' Λ ι) r φ = 0)
    (z : groupHomology.cycles (CosetPermutationRep₃ Λ ι K) r) :
    pr a' (t • φ) (groupHomology.iCycles (CosetPermutationRep₃ Λ ι K) r z) = 0 := by
  set ζ := groupCohomology.cocyclesMk (A := coef a' Λ ι) φ hφ with hζ
  have h1 : groupCohomology.π (coef a' Λ ι) r (t • ζ) = 0 := by
    rw [map_smul]; exact ht _
  have h2 : groupCohomology.iCocycles (coef a' Λ ι) r (t • ζ) = t • φ := by
    rw [map_smul, hζ, groupCohomology.iCocycles_mk]
  cases r with
  | zero =>
    obtain ⟨x, hx⟩ := pi_zero _ 0 0 (ComplexShape.prev_eq_self _ _ (by simp)) _ h1
    have h3 := to_i (groupCohomology.inhomogeneousCochains (coef a' Λ ι)) 0 0 x
    rw [hx, h2, HomologicalComplex.shape _ _ _ (by simp)] at h3
    have h4 : t • φ = 0 := h3
    rw [h4, cochainPairing_zero]; rfl
  | succ r =>
    obtain ⟨x, hx⟩ := pi_zero _ r (r + 1) (by simp) _ h1
    have h3 := to_i (groupCohomology.inhomogeneousCochains (coef a' Λ ι)) r (r + 1) x
    rw [hx, h2, groupCohomology.inhomogeneousCochains.d_def] at h3
    have h4 : t • φ = inhomogeneousCochains.d (coef a' Λ ι) r x := h3
    have h5 := i_d (groupHomology.inhomogeneousChains (CosetPermutationRep₃ Λ ι K)) (r + 1) r z
    rw [groupHomology.inhomogeneousChains.d_def] at h5
    rw [h4, adj]
    show pr a' x ((groupHomology.inhomogeneousChains.d (CosetPermutationRep₃ Λ ι K) r).hom _) = 0
    exact (congrArg (pr (ι := ι) a' x) h5).trans (map_zero _)

theorem ext_left {r : ℕ} (l : groupHomology (CosetPermutationRep₃ Λ ι K) r →ₗ[Λ] Λ) :
    ∃ L : ((Fin r → Γ) →₀ (CosetPermutationRep₃ Λ ι K)) →ₗ[Λ] Λ,
      (∀ w, L (groupHomology.iCycles (CosetPermutationRep₃ Λ ι K) r w) = l (groupHomology.π (CosetPermutationRep₃ Λ ι K) r w)) ∧
      ∀ c, L ((groupHomology.inhomogeneousChains.d (CosetPermutationRep₃ Λ ι K) r).hom c) = 0 := by
  have hinj : Function.Injective (groupHomology.iCycles (CosetPermutationRep₃ Λ ι K) r) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  obtain ⟨s, hs⟩ := (groupHomology.iCycles (CosetPermutationRep₃ Λ ι K) r).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  have hs' : ∀ w, s (groupHomology.iCycles (CosetPermutationRep₃ Λ ι K) r w) = w := fun w => LinearMap.congr_fun hs w
  refine ⟨l ∘ₗ (groupHomology.π (CosetPermutationRep₃ Λ ι K) r).hom ∘ₗ s, fun w => ?_, fun c => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [hs']
  · have h1 := to_i (groupHomology.inhomogeneousChains (CosetPermutationRep₃ Λ ι K)) (r + 1) r c
    rw [groupHomology.inhomogeneousChains.d_def] at h1
    have h2 : (groupHomology.inhomogeneousChains.d (CosetPermutationRep₃ Λ ι K) r).hom c =
        groupHomology.iCycles (CosetPermutationRep₃ Λ ι K) r (groupHomology.toCycles (CosetPermutationRep₃ Λ ι K) (r + 1) r c) := h1.symm
    simp only [LinearMap.comp_apply]
    rw [h2, hs']
    have h3 := to_pi (groupHomology.inhomogeneousChains (CosetPermutationRep₃ Λ ι K)) (r + 1) r c
    exact (congrArg l h3).trans (map_zero _)

theorem cocycle_of {r : ℕ} (L : ((Fin r → Γ) →₀ (CosetPermutationRep₃ Λ ι K)) →ₗ[Λ] Λ)
    (hL : ∀ c, L ((groupHomology.inhomogeneousChains.d (CosetPermutationRep₃ Λ ι K) r).hom c) = 0) :
    ∃ φ : (Fin r → Γ) → Fn a' Λ, pr (ι := ι) a' φ = L ∧
      inhomogeneousCochains.d (coef a' Λ ι) r φ = 0 := by
  refine ⟨_, cochainPairing_surjective a' L, cochainPairing_injective (ι := ι) a' _ ?_⟩
  rw [adj, cochainPairing_surjective]
  exact LinearMap.ext hL

variable {a'} in
theorem pr_hecke_of_transp {r : ℕ} {a : (Level.triv Λ K).Act T} (hT : Transp a a') (t : T)
    (F : CosetPermutationRep₃ Λ ι K ⟶ CosetPermutationRep₃ Λ ι K)
    (hF : ∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = hk (ι := ι) a t σ τ)
    (φ : (Fin r → Γ) → Fn a' Λ) (c : (Fin r → Γ) →₀ (CosetPermutationRep₃ Λ ι K)) :
    pr a' (t • φ) c = pr a' φ ((groupHomology.chainsMap (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F).f r c) := by
  have : pr (ι := ι) a' (t • φ) =
      pr a' φ ∘ₗ ((groupHomology.chainsMap (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F).f r).hom := by
    refine Finsupp.lhom_ext fun g m => ?_
    rw [cochainPairing_single, LinearMap.comp_apply]
    have h1 : ((groupHomology.chainsMap (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F).f r).hom (Finsupp.single g m) =
        Finsupp.single g (F.hom m) := groupHomology.chainsMap_f_single _ _ r g m
    rw [h1, cochainPairing_single]
    exact cosetEvalFunctional_hecke hT t F hF _ m
  rw [this]; rfl

theorem map_pi {r : ℕ} (F : CosetPermutationRep₃ Λ ι K ⟶ CosetPermutationRep₃ Λ ι K) (z : groupHomology.cycles (CosetPermutationRep₃ Λ ι K) r) :
    groupHomology.map (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F r (groupHomology.π _ r z) =
      groupHomology.π _ r (groupHomology.cyclesMap (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F r z) :=
  congrArg (fun f => f.hom z) (groupHomology.π_map (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F r)

theorem i_map {r : ℕ} (F : CosetPermutationRep₃ Λ ι K ⟶ CosetPermutationRep₃ Λ ι K) (z : groupHomology.cycles (CosetPermutationRep₃ Λ ι K) r) :
    groupHomology.iCycles _ r (groupHomology.cyclesMap (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F r z) =
      (groupHomology.chainsMap (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F).f r (groupHomology.iCycles _ r z) :=
  congrArg (fun f => f.hom z) (HomologicalComplex.cyclesMap_i (groupHomology.chainsMap (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F) r)

theorem core {r : ℕ} {a : (Level.triv Λ K).Act T} (t : T) (hT : Transp a a')
    (ht : ∀ x : coh a' Λ ι r, t • x = 0) (F : CosetPermutationRep₃ Λ ι K ⟶ CosetPermutationRep₃ Λ ι K)
    (hF : ∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = hk (ι := ι) a t σ τ)
    (z : groupHomology.cycles (CosetPermutationRep₃ Λ ι K) r) :
    groupHomology.map (MonoidHom.id Γ) (B := CosetPermutationRep₃ Λ ι K) F r (groupHomology.π _ r z) = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff Λ _).1 fun l => ?_
  obtain ⟨L, hL, hd⟩ := ext_left l
  obtain ⟨φ, rfl, hφ⟩ := cocycle_of a' L hd
  rw [map_pi, ← hL, i_map, ← pr_hecke_of_transp hT t F hF]
  exact killed a' t ht φ hφ z

end ModularityOverCMFields.CosetChainFunctionals

namespace ArithmeticGroupCohomology.Top

theorem algDual : AlgDual := by
  intro Γ 𝒢 _ _ ι K Λ T _ _ _ a a' r t hT ht F hF y
  induction y using groupHomology_induction_on with
  | h z => exact ModularityOverCMFields.CosetChainFunctionals.core a' t hT ht F hF z

end ArithmeticGroupCohomology.Top
end
end
