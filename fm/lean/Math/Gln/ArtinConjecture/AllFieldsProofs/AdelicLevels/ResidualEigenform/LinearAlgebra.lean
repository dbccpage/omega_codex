import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Defs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open scoped Classical Matrix

section field
variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W] {β : Type*}

theorem common_kernel (S : β → W →ₗ[F] W) (hc : ∀ a b x, S a (S b x) = S b (S a x)) (Φ : W →ₗ[F] F)
    (X : Submodule F W) (hX : ∀ b, ∀ x ∈ X, S b x ∈ X) (hΦ : ∀ b, ∀ x ∈ X, Φ (S b x) = 0)
    (hne : ∃ x ∈ X, Φ x ≠ 0) : ∃ h ∈ X, h ≠ 0 ∧ ∀ b, S b h = 0 := by
  let P : Set (Submodule F W) := {U | U ≤ X ∧ (∀ b, ∀ x ∈ U, S b x ∈ U) ∧ ∃ x ∈ U, Φ x ≠ 0}
  obtain ⟨U, ⟨hUX, hUS, hUΦ⟩, hmin⟩ := wellFounded_lt.has_min P ⟨X, le_rfl, hX, hne⟩
  have nil : ∀ b, ∃ N : ℕ, ∀ x ∈ U, ((S b) ^ N) x = 0 := by
    intro b
    let T : U →ₗ[F] U := (S b).restrict (hUS b)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 T.eventually_isCompl_ker_pow_range_pow
    refine ⟨N + 1, ?_⟩
    have hcm : ∀ a m x, ((S b) ^ m) (S a x) = S a (((S b) ^ m) x) := by
      intro a m
      induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← hc a b x, ih]
    have hTp : ∀ m (x : U), ((T ^ m) x : W) = ((S b) ^ m) x := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
    let U' : Submodule F W := U ⊓ LinearMap.ker ((S b) ^ (N + 1))
    have hU' : U' = U := by
      by_contra hne'
      refine hmin U' ⟨le_trans inf_le_left hUX, ?_, ?_⟩ (lt_of_le_of_ne inf_le_left hne')
      · intro a x hx
        refine ⟨hUS a x hx.1, ?_⟩
        show ((S b) ^ (N + 1)) (S a x) = 0
        rw [hcm, LinearMap.mem_ker.1 hx.2, map_zero]
      · obtain ⟨x, hxU, hx0⟩ := hUΦ
        obtain ⟨y, hy, z, ⟨w, rfl⟩, hyz⟩ := Submodule.mem_sup.1
          ((hN (N + 1) (Nat.le_succ N)).sup_eq_top ▸ Submodule.mem_top : (⟨x, hxU⟩ : U) ∈
            LinearMap.ker (T ^ (N + 1)) ⊔ LinearMap.range (T ^ (N + 1)))
        refine ⟨y, ⟨y.2, ?_⟩, ?_⟩
        · show ((S b) ^ (N + 1)) (y : W) = 0
          rw [← hTp, LinearMap.mem_ker.1 hy]; rfl
        · intro h0
          apply hx0
          have e : (y : W) + ((T ^ (N + 1)) w : U) = x := congrArg Subtype.val hyz
          rw [← e, map_add, h0, zero_add, pow_succ', Module.End.mul_apply]
          exact hΦ b _ (hUX ((T ^ N) w).2)
    intro x hx
    have : x ∈ U' := hU'.symm ▸ hx
    exact LinearMap.mem_ker.1 this.2
  let Q : Set (Submodule F W) := {V | V ≤ U ∧ (∀ b, ∀ x ∈ V, S b x ∈ V) ∧ V ≠ ⊥}
  have hU0 : U ≠ ⊥ := by
    rintro rfl
    obtain ⟨x, hx, hx0⟩ := hUΦ
    exact hx0 (by rw [(Submodule.mem_bot F).1 hx, map_zero])
  obtain ⟨V, ⟨hVU, hVS, hV0⟩, hVmin⟩ := wellFounded_lt.has_min Q ⟨U, le_rfl, hUS, hU0⟩
  obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  refine ⟨h, hUX (hVU hh), hh0, fun b => ?_⟩
  let V' : Submodule F W := V ⊓ LinearMap.ker (S b)
  have : V' = V := by
    by_contra hne'
    refine hVmin V' ⟨le_trans inf_le_left hVU, ?_, ?_⟩ (lt_of_le_of_ne inf_le_left hne')
    · intro a x hx
      refine ⟨hVS a x hx.1, ?_⟩
      show S b (S a x) = 0
      rw [hc, LinearMap.mem_ker.1 hx.2, map_zero]
    · obtain ⟨N, hN⟩ := nil b
      intro hbot
      have : ∀ m, ((S b) ^ m) h ∈ V := by
        intro m
        induction m with
        | zero => exact hh
        | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact hVS b _ ih
      have key : ∀ m, ((S b) ^ m) h ≠ 0 := by
        intro m
        induction m with
        | zero => exact hh0
        | succ m ih =>
          intro hz
          rw [pow_succ', Module.End.mul_apply] at hz
          have : ((S b) ^ m) h ∈ V' := ⟨this m, hz⟩
          rw [hbot] at this
          exact ih ((Submodule.mem_bot F).1 this)
      exact key N (hN h (hVU hh))
  exact LinearMap.mem_ker.1 ((this.symm ▸ hh : h ∈ V')).2

theorem common_eig [IsAlgClosed F] [Nontrivial W] (S : β → W →ₗ[F] W) (hc : ∀ a b x, S a (S b x) = S b (S a x)) :
    ∃ h : W, h ≠ 0 ∧ ∀ b, ∃ μ : F, S b h = μ • h := by
  let Q : Set (Submodule F W) := {V | (∀ b, ∀ x ∈ V, S b x ∈ V) ∧ V ≠ ⊥}
  obtain ⟨V, ⟨hVS, hV0⟩, hVmin⟩ := wellFounded_lt.has_min Q ⟨⊤, fun _ _ _ => Submodule.mem_top, top_ne_bot⟩
  obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  refine ⟨h, hh0, fun b => ?_⟩
  haveI : Nontrivial V := ⟨⟨⟨h, hh⟩, 0, fun e => hh0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((S b).restrict (hVS b) : Module.End F V)
  obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, ?_⟩
  let V' : Submodule F W := V ⊓ LinearMap.ker (S b - μ • LinearMap.id)
  have hmem : ∀ y, y ∈ LinearMap.ker (S b - μ • LinearMap.id) ↔ S b y = μ • y := fun y => by simp [sub_eq_zero]
  have : V' = V := by
    by_contra hne
    refine hVmin V' ⟨fun a y hy => ⟨hVS a y hy.1, (hmem _).2 ?_⟩, ?_⟩ (lt_of_le_of_ne inf_le_left hne)
    · rw [hc, (hmem _).1 hy.2, map_smul]
    · intro hbot
      have : (x : W) ∈ V' := ⟨x.2, (hmem _).2 (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx))⟩
      rw [hbot] at this
      exact hx0 (Subtype.ext ((Submodule.mem_bot F).1 this))
  exact (hmem h).1 ((this.symm ▸ hh : h ∈ V')).2

end field

theorem kernel_descent {K L : Type*} [Field K] [Field L] (f : K →+* L) {ι β : Type*} [Fintype ι]
    (A : β → Matrix ι ι K) (v : ι → L) (hv : v ≠ 0) (h : ∀ b, (A b).map f *ᵥ v = 0) :
    ∃ w : ι → K, w ≠ 0 ∧ ∀ b, A b *ᵥ w = 0 := by
  letI := f.toAlgebra
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hv
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : L →ₗ[K] K, ℓ (v r) ≠ 0 := Module.Projective.exists_dual_ne_zero K hr
  refine ⟨fun i => ℓ (v i), fun e => hℓ (congrFun e r), fun b => funext fun i => ?_⟩
  have := congrArg ℓ (congrFun (h b) i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Pi.zero_apply, map_zero] at this
  rw [Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  show A b i j * ℓ (v j) = ℓ (f (A b i j) * v j)
  rw [show f (A b i j) * v j = A b i j • v j from (Algebra.smul_def _ _).symm, map_smul]
  rfl

section lift
variable {L : Type*} [NormedField L] [IsUltrametricDist L] [IsAlgClosed L] {β : Type*}

theorem sum_le_one {α : Type*} (s : Finset α) (f : α → L) (h : ∀ a ∈ s, ‖f a‖ ≤ 1) : ‖∑ a ∈ s, f a‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem sum_lt_one {α : Type*} (s : Finset α) (f : α → L) (h : ∀ a ∈ s, ‖f a‖ < 1) : ‖∑ a ∈ s, f a‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem add_lt_one {a b : L} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)

theorem sub_le_max' (a b : L) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem norm_scale {ι : Type*} [Fintype ι] {v : ι → L} (hv : v ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ (∀ i, ‖(c • v) i‖ ≤ 1) ∧ ∃ r, ‖(c • v) r‖ = 1 := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) ⟨i0, Finset.mem_univ _⟩
  have hpos : 0 < ‖v r‖ := lt_of_lt_of_le (norm_pos_iff.2 hi0) (hr i0 (Finset.mem_univ _))
  refine ⟨(v r)⁻¹, inv_ne_zero (norm_pos_iff.1 hpos), fun i => ?_, r, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
    exact hr i (Finset.mem_univ _)
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (norm_pos_iff.1 hpos), norm_one]

theorem eig_lift {ι : Type*} [Fintype ι] (S : β → Matrix ι ι L) (hS : ∀ b i j, ‖S b i j‖ ≤ 1)
    (hc : ∀ a b, S a * S b = S b * S a) (u : ι → L) (hu : ∀ i, ‖u i‖ ≤ 1) (hu1 : ∃ r, ‖u r‖ = 1)
    (hk : ∀ b i, ‖(S b *ᵥ u) i‖ < 1) :
    ∃ h : ι → L, h ≠ 0 ∧ ∀ b, ∃ μ : L, ‖μ‖ < 1 ∧ S b *ᵥ h = μ • h := by
  suffices H : ∀ (N : ℕ) (ι : Type _) [Fintype ι], Fintype.card ι = N → ∀ (S : β → Matrix ι ι L),
      (∀ b i j, ‖S b i j‖ ≤ 1) → (∀ a b, S a * S b = S b * S a) → ∀ (u : ι → L), (∀ i, ‖u i‖ ≤ 1) →
      (∃ r, ‖u r‖ = 1) → (∀ b i, ‖(S b *ᵥ u) i‖ < 1) →
      ∃ h : ι → L, h ≠ 0 ∧ ∀ b, ∃ μ : L, ‖μ‖ < 1 ∧ S b *ᵥ h = μ • h from H _ ι rfl S hS hc u hu hu1 hk
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ι _ hN S hS hc u hu hu1 hk
    obtain ⟨r0, hr0⟩ := hu1
    haveI : Nonempty ι := ⟨r0⟩
    obtain ⟨h₀, hh₀, heig₀⟩ := common_eig (fun b => Matrix.mulVecLin (S b)) (fun a b x => by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc])
    obtain ⟨c, hc0, hle, r, hr⟩ := norm_scale hh₀
    choose μ₀ hμ₀ using heig₀
    have heig' : ∀ b, S b *ᵥ (c • h₀) = μ₀ b • (c • h₀) := fun b => by
      have : S b *ᵥ h₀ = μ₀ b • h₀ := hμ₀ b
      rw [Matrix.mulVec_smul, this, smul_comm]
    obtain ⟨h, hle, hr, heig, hne⟩ : ∃ h : ι → L, (∀ i, ‖h i‖ ≤ 1) ∧ ‖h r‖ = 1 ∧
        (∀ b, S b *ᵥ h = μ₀ b • h) ∧ h ≠ 0 := ⟨c • h₀, hle, hr, heig', smul_ne_zero hc0 hh₀⟩
    by_cases hall : ∀ b, ‖μ₀ b‖ < 1
    · exact ⟨h, hne, fun b => ⟨μ₀ b, hall b, heig b⟩⟩
    push_neg at hall
    obtain ⟨b0, hb0⟩ := hall
    have hr0' : h r ≠ 0 := norm_pos_iff.1 (hr ▸ one_pos)
    let ι' := {i : ι // i ≠ r}
    have hcard : Fintype.card ι' < N := hN ▸ Fintype.card_subtype_lt (x := r) (by simp)
    let ext : (ι' → L) → ι → L := fun x i => if hi : i = r then 0 else x ⟨i, hi⟩
    let pr : (ι → L) → ι' → L := fun x i => x i.1 - x r / h r * h i.1
    have hext : ∀ (x : ι' → L) (M : Matrix ι ι L) i, (M *ᵥ ext x) i = ∑ j : ι', M i j.1 * x j := by
      intro x M i
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_erase Finset.univ (f := fun j => M i j * ext x j) (a := r) (by simp [ext]),
        Finset.sum_subtype (p := fun j => j ≠ r) (Finset.univ.erase r) (by simp)]
      exact Finset.sum_congr rfl fun j _ => by simp [ext, j.2]
    let S' : β → Matrix ι' ι' L := fun b => Matrix.of fun i j => S b i.1 j.1 - S b r j.1 / h r * h i.1
    have hS'v : ∀ b x, S' b *ᵥ x = pr (S b *ᵥ ext x) := by
      intro b x; funext i
      simp only [pr, hext]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply, Finset.sum_div, Finset.sum_mul, sub_mul,
        Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
    have hdec : ∀ y : ι → L, ext (pr y) = y - (y r / h r) • h := by
      intro y; funext i
      by_cases hi : i = r
      · subst hi; simp [ext, hr0']
      · simp [ext, pr, hi]
    have hprh : ∀ a : L, pr (a • h) = 0 := fun a => by funext i; simp [pr, hr0']
    have hpra : ∀ x y, pr (x + y) = pr x + pr y := fun x y => by funext i; simp [pr]; ring
    have hprb : ∀ x y, pr (x - y) = pr x - pr y := fun x y => by funext i; simp [pr]; ring
    have hc' : ∀ a b, S' a * S' b = S' b * S' a := by
      have key : ∀ a b x, (S' a * S' b) *ᵥ x = pr ((S a * S b) *ᵥ ext x) := by
        intro a b x
        rw [← Matrix.mulVec_mulVec, hS'v, hS'v, hdec, Matrix.mulVec_sub, Matrix.mulVec_smul, heig, hprb, smul_smul,
          hprh, sub_zero, Matrix.mulVec_mulVec]
      intro a b
      refine Matrix.ext_of_mulVec_single fun j => ?_
      rw [key, key, hc]
    have hdiv : ∀ a : L, ‖a / h r‖ = ‖a‖ := fun a => by rw [norm_div, hr, div_one]
    have hS' : ∀ b i j, ‖S' b i j‖ ≤ 1 := by
      intro b i j
      refine le_trans (sub_le_max' _ _) (max_le (hS _ _ _) ?_)
      rw [norm_mul, hdiv]
      exact mul_le_one₀ (hS _ _ _) (norm_nonneg _) (hle _)
    have hple : ∀ y : ι → L, (∀ i, ‖y i‖ ≤ 1) → ∀ i, ‖pr y i‖ ≤ 1 := by
      intro y hy i
      refine le_trans (sub_le_max' _ _) (max_le (hy _) ?_)
      rw [norm_mul, hdiv]
      exact mul_le_one₀ (hy _) (norm_nonneg _) (hle _)
    have hu'1 : ∃ i, ‖pr u i‖ = 1 := by
      by_contra hno
      push_neg at hno
      have hlt : ∀ i, ‖ext (pr u) i‖ < 1 := by
        intro i
        by_cases hi : i = r
        · simp [ext, hi]
        · simp only [ext, hi, dite_false]; exact lt_of_le_of_ne (hple u hu _) (hno _)
      have ha : ‖u r / h r‖ < 1 := by
        have h1 := congrArg (fun x => S b0 *ᵥ x) (hdec u)
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, heig] at h1
        have h2 := congrFun h1 r
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
        have h3 : (u r / h r) * (μ₀ b0 * h r) = (S b0 *ᵥ u) r - (S b0 *ᵥ ext (pr u)) r := by rw [h2]; ring
        have h4 : ‖(u r / h r) * (μ₀ b0 * h r)‖ < 1 := by
          rw [h3, sub_eq_add_neg]
          refine add_lt_one (hk b0 r) ?_
          rw [norm_neg]
          refine sum_lt_one _ _ fun j _ => ?_
          rw [norm_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hS _ _ _)) (hlt j)
        rw [norm_mul, norm_mul, hr, mul_one] at h4
        exact lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) hb0) h4
      have : u r0 = ext (pr u) r0 + u r / h r * h r0 := by rw [hdec]; simp
      have h5 : ‖u r0‖ < 1 := by
        rw [this]
        refine add_lt_one (hlt r0) ?_
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hle r0)) ha
      exact absurd hr0 h5.ne
    have hk' : ∀ b i, ‖(S' b *ᵥ pr u) i‖ < 1 := by
      intro b i
      rw [hS'v, hdec, Matrix.mulVec_sub, Matrix.mulVec_smul, heig, hprb, smul_smul, hprh, sub_zero]
      show ‖(S b *ᵥ u) i.1 - (S b *ᵥ u) r / h r * h i.1‖ < 1
      rw [sub_eq_add_neg]
      refine add_lt_one (hk b _) ?_
      rw [norm_neg, norm_mul, hdiv]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hle _)) (hk b r)
    obtain ⟨h', hh', heig'⟩ := ih _ hcard ι' rfl S' hS' hc' (pr u) (hple u hu) hu'1 hk'
    choose μ hμ using heig'
    have hβ : ∀ b, S b *ᵥ ext h' = μ b • ext h' + ((S b *ᵥ ext h') r / h r) • h := by
      intro b
      have := hdec (S b *ᵥ ext h')
      rw [← hS'v, (hμ b).2] at this
      have e : ext (μ b • h') = μ b • ext h' := by
        funext i; by_cases hi : i = r <;> simp [ext, hi]
      rw [e] at this
      rw [this]; abel
    set t := ((S b0 *ᵥ ext h') r / h r) / (μ b0 - μ₀ b0) with ht
    have hd : μ b0 - μ₀ b0 ≠ 0 := sub_ne_zero.2 fun e => absurd (e ▸ (hμ b0).1) (not_lt.2 hb0)
    let h'' := ext h' + t • h
    have hb0' : S b0 *ᵥ h'' = μ b0 • h'' := by
      have ht' : (S b0 *ᵥ ext h') r / h r + t * μ₀ b0 = μ b0 * t := by rw [ht]; field_simp; ring
      simp only [h'', Matrix.mulVec_add, Matrix.mulVec_smul, heig, smul_add, smul_smul]
      rw [hβ, add_assoc, ← add_smul, ht']
    have hh'' : h'' ≠ 0 := by
      intro e
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hh'
      have hr' := congrFun e r
      simp [h'', ext, hr0'] at hr'
      apply hi
      have := congrFun e i.1
      simpa [h'', ext, hr', i.2] using this
    refine ⟨h'', hh'', fun b => ⟨μ b, (hμ b).1, ?_⟩⟩
    set γ := (S b *ᵥ ext h') r / h r + t * μ₀ b - μ b * t with hγ
    have hb : S b *ᵥ h'' = μ b • h'' + γ • h := by
      simp only [h'', Matrix.mulVec_add, Matrix.mulVec_smul, heig, smul_add, smul_smul, hγ, sub_smul, add_smul]
      conv_lhs => rw [hβ b]
      abel
    have e1 : (S b * S b0) *ᵥ h'' = (S b0 * S b) *ᵥ h'' := by rw [hc]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb0', Matrix.mulVec_smul, hb, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hb0', heig, smul_add, smul_comm (μ b) (μ b0), add_left_cancel_iff,
      smul_smul, smul_smul] at e1
    have : (μ b0 * γ - γ * μ₀ b0) • h = 0 := by rw [sub_smul, e1, sub_self]
    rcases smul_eq_zero.1 this with h0 | h0
    · have : γ = 0 := by
        rcases mul_eq_zero.1 (show γ * (μ b0 - μ₀ b0) = 0 by linear_combination h0) with x | x
        · exact x
        · exact absurd x hd
      rw [hb, this, zero_smul, add_zero]
    · exact absurd h0 hne

end lift
end ArtinAllFieldsProofs.ResidualEigenfunction
