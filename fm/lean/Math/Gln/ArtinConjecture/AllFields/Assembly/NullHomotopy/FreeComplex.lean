import Mathlib
noncomputable section
open TensorProduct IsLocalRing Submodule
namespace ArtinAllFields.Top.HomotopyCayleyHamilton
variable {Λ A B C : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]

theorem exists_lift [Module.Projective Λ A] (f : A →ₗ[Λ] C) (g : B →ₗ[Λ] C) (h : ∀ x, ∃ y, g y = f x) :
    ∃ l : A →ₗ[Λ] B, ∀ x, g (l x) = f x := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g.rangeRestrict (f.codRestrict (LinearMap.range g) h) g.surjective_rangeRestrict
  exact ⟨l, fun x => congr(($hl x).1)⟩

theorem exists_pow_eq_bot (Λ : Type) [CommRing Λ] [IsArtinianRing Λ] [IsLocalRing Λ] : ∃ n : ℕ, maximalIdeal Λ ^ n = ⊥ := by
  have := IsArtinianRing.isNilpotent_jacobson_bot (R := Λ)
  rwa [jacobson_eq_maximalIdeal _ bot_ne_top] at this

theorem nakayama [IsArtinianRing Λ] [IsLocalRing Λ] {Q S : Submodule Λ B} (h : Q ≤ S ⊔ maximalIdeal Λ • Q) : Q ≤ S := by
  have : ∀ n : ℕ, Q ≤ S ⊔ maximalIdeal Λ ^ n • Q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ((smul_mono_right _ h).trans ?_))
      rw [Submodule.smul_sup, _root_.pow_succ, Submodule.mul_smul]
      exact sup_le_sup_right smul_le_right _
  obtain ⟨n, hn⟩ := exists_pow_eq_bot Λ
  simpa [hn] using this n

theorem one_tmul_eq_zero (I : Ideal Λ) (x : B) : (1 : Λ ⧸ I) ⊗ₜ[Λ] x = 0 ↔ x ∈ I • (⊤ : Submodule Λ B) := by
  rw [← quotTensorEquivQuotSMul_symm_mk, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]

theorem tmul_one_eq_zero (I : Ideal Λ) (x : B) : x ⊗ₜ[Λ] (1 : Λ ⧸ I) = 0 ↔ x ∈ I • (⊤ : Submodule Λ B) := by
  rw [← one_tmul_eq_zero, ← (TensorProduct.comm Λ _ _).map_eq_zero_iff, comm_tmul]

theorem free_of_flat [IsArtinianRing Λ] [IsLocalRing Λ] [Module.Flat Λ B] : Module.Free Λ B := by
  let w := Module.Free.chooseBasis (ResidueField Λ) (ResidueField Λ ⊗[Λ] B)
  obtain ⟨v, eq⟩ := (TensorProduct.mk_surjective Λ B (ResidueField Λ) Ideal.Quotient.mk_surjective).comp_left w
  beta_reduce at eq
  refine .of_basis (.mk (Module.IsLocalRing.linearIndependent_of_flat v (eq ▸ w.linearIndependent)) (nakayama fun x _ => ?_))
  have : (span Λ (Set.range v)).map (TensorProduct.mk Λ (ResidueField Λ) B 1) = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, eq, ← restrictScalars_span Λ (ResidueField Λ) Ideal.Quotient.mk_surjective, w.span_eq]
    rfl
  obtain ⟨y, hy, e⟩ := this.ge (mem_top (x := 1 ⊗ₜ x))
  refine mem_sup.2 ⟨y, hy, x - y, (one_tmul_eq_zero _ _).1 ?_, by abel⟩
  rw [tmul_sub]
  exact sub_eq_zero.2 e.symm

variable (a : A →ₗ[Λ] B) (b : B →ₗ[Λ] C)

def nullHomotopicEndomorphisms : Submodule Λ (Module.End Λ B) where
  carrier := {t | ∃ (h : C →ₗ[Λ] B) (h' : B →ₗ[Λ] A), t = h ∘ₗ b + a ∘ₗ h'}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨h, h', rfl⟩ ⟨l, l', rfl⟩
    exact ⟨h + l, h' + l', by ext; simp; abel⟩
  smul_mem' := by
    rintro c _ ⟨h, h', rfl⟩
    exact ⟨c • h, c • h', by ext; simp⟩

def chn : Subalgebra Λ (Module.End Λ B) where
  carrier := {t | ∀ n ∈ nullHomotopicEndomorphisms a b, t * n ∈ nullHomotopicEndomorphisms a b ∧ n * t ∈ nullHomotopicEndomorphisms a b}
  mul_mem' {s t} hs ht n hn := ⟨(hs _ (ht n hn).1).1, (ht _ (hs n hn).2).2⟩
  add_mem' {s t} hs ht n hn := by
    rw [add_mul, mul_add]; exact ⟨add_mem (hs n hn).1 (ht n hn).1, add_mem (hs n hn).2 (ht n hn).2⟩
  algebraMap_mem' c n hn := by
    rw [← Algebra.commutes, ← Algebra.smul_def, and_self]; exact smul_mem _ _ hn

variable {a b}

theorem mem_chn_of_commutes {t : Module.End Λ B} (u : Module.End Λ A) (v : Module.End Λ C) (hu : ∀ x, t (a x) = a (u x))
    (hv : ∀ x, b (t x) = v (b x)) : t ∈ chn a b := by
  rintro _ ⟨h, h', rfl⟩
  exact ⟨⟨t ∘ₗ h, u ∘ₗ h', by ext; simp [hu]⟩, ⟨h ∘ₗ v, h' ∘ₗ t, by ext; simp [hv]⟩⟩

theorem mem_chn_of_sub_mem_nul (hab : ∀ x, b (a x) = 0) {s t : Module.End Λ B} (hs : s ∈ chn a b) (h : s - t ∈ nullHomotopicEndomorphisms a b) : t ∈ chn a b := by
  obtain ⟨h, h', e⟩ := h
  have : s - t ∈ chn a b := e ▸ mem_chn_of_commutes (h' ∘ₗ a) (b ∘ₗ h) (by simp [hab]) (by simp [hab])
  simpa using (chn a b).sub_mem hs this

theorem pow_sub_mem (hab : ∀ x, b (a x) = 0) {s t : Module.End Λ B} (hs : s ∈ chn a b) (h : s - t ∈ nullHomotopicEndomorphisms a b) (n : ℕ) :
    s ^ n - t ^ n ∈ nullHomotopicEndomorphisms a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := add_mem (mem_chn_of_sub_mem_nul hab hs h _ ih).2 ((chn a b).pow_mem hs n _ h).1
    convert this using 1
    noncomm_ring

theorem aeval_sub_mem (hab : ∀ x, b (a x) = 0) {s t : Module.End Λ B} (hs : s ∈ chn a b) (h : s - t ∈ nullHomotopicEndomorphisms a b) (f : Polynomial Λ) :
    Polynomial.aeval s f - Polynomial.aeval t f ∈ nullHomotopicEndomorphisms a b := by
  simp only [Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib, ← smul_sub]
  exact sum_mem fun i _ => smul_mem _ _ (pow_sub_mem hab hs h i)

theorem exists_approx [IsLocalRing Λ] [Module.Projective Λ B] [Module.Projective Λ C] (S : Submodule Λ B)
    (h : ∀ x, b x ∈ maximalIdeal Λ • (⊤ : Submodule Λ C) → ∃ y, x - a y ∈ S) : ∃ E, 1 - E ∈ nullHomotopicEndomorphisms a b ∧ ∀ x, E x ∈ S := by
  let q := (maximalIdeal Λ • (⊤ : Submodule Λ C)).mkQ
  have : IsSemisimpleModule Λ (C ⧸ maximalIdeal Λ • (⊤ : Submodule Λ C)) := by
    letI := Ideal.Quotient.field (maximalIdeal Λ)
    exact (Module.isTorsionBySet_quotient_ideal_smul C (maximalIdeal Λ)).isSemisimpleModule_iff.1 inferInstance
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (LinearMap.range (q ∘ₗ b)).subtype (injective_subtype _) LinearMap.id
  obtain ⟨l, hl⟩ := exists_lift ((LinearMap.range (q ∘ₗ b)).subtype ∘ₗ r ∘ₗ q) (q ∘ₗ b) fun x => (r (q x)).2
  obtain ⟨l', hl'⟩ := exists_lift (S.mkQ ∘ₗ (1 - l ∘ₗ b)) (S.mkQ ∘ₗ a) fun x => by
    obtain ⟨y, hy⟩ := h (x - l (b x)) (by
      rw [map_sub, ← Submodule.Quotient.eq]
      exact ((hl (b x)).trans congr(($hr ⟨_, x, rfl⟩).1)).symm)
    exact ⟨y, ((Submodule.Quotient.eq _).2 hy).symm⟩
  exact ⟨1 - l ∘ₗ b - a ∘ₗ l', ⟨l, l', by abel⟩, fun x => (Submodule.Quotient.eq _).1 (hl' x).symm⟩

theorem exists_pow_range [IsArtinianRing Λ] [IsLocalRing Λ] {S : Submodule Λ B} (hS : S.FG) {E : Module.End Λ B}
    (h : ∀ x, E x ∈ S ⊔ maximalIdeal Λ • ⊤) : ∃ n : ℕ, LinearMap.range (E ^ n) ≤ S.map (E ^ n) := by
  have step (n : ℕ) : LinearMap.range (E ^ (n + 1)) ≤ S.map (E ^ n) ⊔ maximalIdeal Λ • LinearMap.range (E ^ n) := by
    rintro _ ⟨x, rfl⟩
    have := mem_map_of_mem (f := E ^ n) (h x)
    rwa [Submodule.map_sup, map_smul'', Submodule.map_top] at this
  have fg (n : ℕ) : ∃ F : Submodule Λ B, F.FG ∧ LinearMap.range (E ^ n) ≤ F ⊔ maximalIdeal Λ ^ n • ⊤ := by
    induction n with
    | zero => exact ⟨S, hS, by simp⟩
    | succ n ih =>
      obtain ⟨F, hF, ih⟩ := ih
      refine ⟨S.map (E ^ n) ⊔ F, (hS.map _).sup hF, (step n).trans ?_⟩
      rw [sup_assoc]
      refine sup_le_sup_left ((smul_mono_right _ ih).trans ?_) _
      rw [Submodule.smul_sup, _root_.pow_succ', Submodule.mul_smul]
      exact sup_le_sup_right smul_le_right _
  obtain ⟨n, hn⟩ := exists_pow_eq_bot Λ
  obtain ⟨F, hF, le⟩ := fg n
  rw [hn, bot_smul, sup_bot_eq] at le
  have := isArtinian_of_fg_of_artinian F hF
  have anti {i j : ℕ} (hij : i ≤ j) : LinearMap.range (E ^ j) ≤ LinearMap.range (E ^ i) := E.iterateRange.monotone hij
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes (R := Λ) (M := F)
    ⟨fun i => OrderDual.toDual ((LinearMap.range (E ^ (n + i))).comap F.subtype), fun i j hij => OrderDual.toDual_le_toDual.2 (comap_mono (anti (by omega)))⟩
  refine ⟨n + m, nakayama (le_trans (fun x hx => ?_) (step _))⟩
  have e : (LinearMap.range (E ^ (n + m))).comap F.subtype = (LinearMap.range (E ^ (n + m + 1))).comap F.subtype := hm (m + 1) (by omega)
  exact e.le (x := ⟨x, le (anti (by omega) hx)⟩) hx

theorem eq_zero_of_dual [Module.Free Λ C] {M ι : Type} [AddCommGroup M] [Module Λ M] [Fintype ι] (c : ι → C) (m : ι → M)
    (h : ∀ l : C →ₗ[Λ] Λ, ∑ i, l (c i) • m i = 0) : ∑ i, c i ⊗ₜ[Λ] m i = 0 := by
  classical
  let e := Module.Free.chooseBasis Λ C
  apply (TensorProduct.equivFinsuppOfBasisLeft e).injective
  ext j
  simpa [Finsupp.finset_sum_apply] using h (e.coord j)

variable (a b) in
def Kills (I : Ideal Λ) (T : Module.End Λ B) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], (∀ c ∈ I, ∀ m : M, c • m = 0) →
    ∀ z, b.rTensor M z = 0 → ∃ w, a.rTensor M w = T.rTensor M z

theorem Kills.map_eq_zero [Finite Λ] [Module.Projective Λ B] [Module.Free Λ C] {I : Ideal Λ} {T E : Module.End Λ B} (hT : Kills a b I T)
    (hab : ∀ x, b (a x) = 0) (hE : 1 - E ∈ nullHomotopicEndomorphisms a b) {ι : Type} [Fintype ι] (v : ι → B) (hv : ∀ x, E x ∈ span Λ (Set.range v))
    {Q : Type} [AddCommGroup Q] [Module Λ Q] (π : Module.End Λ B →ₗ[Λ] Q) (hI : ∀ c ∈ I, ∀ m : Q, c • m = 0)
    (hπ : ∀ n ∈ nullHomotopicEndomorphisms a b, π n = 0) : π (T * E) = 0 := by
  obtain ⟨p, hp⟩ := exists_lift E (Fintype.linearCombination Λ v) fun x => (mem_span_range_iff_exists_fun Λ).1 (hv x)
  simp only [Fintype.linearCombination_apply] at hp
  let μ (i : ι) : B →ₗ[Λ] Q := π ∘ₗ LinearMap.smulRightₗ (LinearMap.proj i ∘ₗ p)
  let M := span Λ (Set.range μ)
  have : Module.Finite Λ M := Module.Finite.span_of_finite Λ (Set.finite_range μ)
  have : Finite M := Module.finite_of_finite Λ
  let m (i : ι) : M := ⟨μ i, subset_span ⟨i, rfl⟩⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Module.End Λ C, ∀ x, E' (b x) = b (E x) := by
    obtain ⟨h, h', e⟩ := hE
    refine ⟨1 - b ∘ₗ h, fun x => ?_⟩
    rw [← sub_sub_cancel 1 E, e]
    simp [hab]
  obtain ⟨w, hw⟩ := hT M (fun c hc m => by ext x; exact hI c hc _) (∑ i, v i ⊗ₜ m i) (by
    simp only [map_sum, LinearMap.rTensor_tmul]
    refine eq_zero_of_dual _ _ fun l => ?_
    ext y
    have := hπ (∑ i, l (b (v i)) • LinearMap.smulRightₗ (LinearMap.proj i ∘ₗ p) y) ⟨(l ∘ₗ E').smulRight y, 0, by
      ext x; simp [hE', ← hp, Finset.sum_smul, smul_smul, _root_.mul_comm]⟩
    simpa [m, μ] using this)
  let ev : B ⊗[Λ] M →ₗ[Λ] Q := TensorProduct.lift M.subtype.flip
  have h0 : ev ∘ₗ a.rTensor M = 0 := TensorProduct.ext' fun y n => by
    have : M ≤ LinearMap.ker (LinearMap.applyₗ (R := Λ) (M₂ := Q) (a y)) := span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact hπ _ ⟨0, (LinearMap.proj i ∘ₗ p).smulRight y, by ext; simp⟩)
    exact this n.2
  have h1 : ev (a.rTensor M w) = 0 := congr($h0 w)
  have h2 : T * E = ∑ i, LinearMap.smulRightₗ (LinearMap.proj i ∘ₗ p) (T (v i)) := by ext x; simp [← hp]
  rw [hw, map_sum, map_sum] at h1
  rw [h2, map_sum]
  exact h1

open Polynomial in
theorem cayley [Nontrivial Λ] {ι : Type} [Fintype ι] (v : ι → B) {g : ℕ} (hg : Fintype.card ι ≤ g) (I : Ideal Λ) (T : Module.End Λ B)
    (h : ∀ x, T x ∈ I • span Λ (Set.range v)) :
    ∃ f : Λ[X], (f.natDegree ≤ g ∧ ∀ i, (f - X ^ g).coeff i ∈ I) ∧ ∀ x ∈ span Λ (Set.range v), aeval T f x = 0 := by
  classical
  choose c hc e using fun j => (mem_ideal_smul_span_iff_exists_sum I v _).1 (h (v j))
  let M : Matrix ι ι Λ := .of fun i j => c j i
  have comm : T ∘ₗ Fintype.linearCombination Λ v = Fintype.linearCombination Λ v ∘ₗ Matrix.toLinAlgEquiv' M := by
    ext j
    simp [← e, Finsupp.sum_fintype, Fintype.linearCombination_apply, M, Pi.single_apply]
  have comm' (f : Λ[X]) (y) : aeval T f (Fintype.linearCombination Λ v y) =
      Fintype.linearCombination Λ v (aeval (Matrix.toLinAlgEquiv' M) f y) := by
    simp only [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, _root_.map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute comm i) y)
  refine ⟨X ^ (g - Fintype.card ι) * M.charpoly, ⟨natDegree_mul_le.trans (by simp; omega), fun i => ?_⟩, fun x hx => ?_⟩
  · have : M.map (Ideal.Quotient.mk I) = 0 := by ext i j; exact Ideal.Quotient.eq_zero_iff_mem.2 (hc j i)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, Polynomial.map_sub, Polynomial.map_mul, ← Matrix.charpoly_map, this]
    simp [← _root_.pow_add, Nat.sub_add_cancel hg]
  · obtain ⟨y, rfl⟩ : ∃ y, Fintype.linearCombination Λ v y = x := (mem_span_range_iff_exists_fun Λ).1 hx
    rw [comm', aeval_algHom_apply]
    simp [Matrix.aeval_self_charpoly]

open Polynomial in
theorem Kills.exists_polynomial_aeval_mem_nul [Finite Λ] [IsLocalRing Λ] [Module.Projective Λ B] [Module.Free Λ C] {I : Ideal Λ} {T : Module.End Λ B}
    (hT : Kills a b I T) (hc : T ∈ chn a b) (hab : ∀ x, b (a x) = 0) {ι : Type} [Fintype ι] (v : ι → B) {g : ℕ} (hg : Fintype.card ι ≤ g)
    (hv : ∀ x, b x ∈ maximalIdeal Λ • (⊤ : Submodule Λ C) → ∃ i y, x - v i - a y ∈ maximalIdeal Λ • (⊤ : Submodule Λ B)) :
    ∃ f : Λ[X], (f.natDegree ≤ g ∧ ∀ i, (f - X ^ g).coeff i ∈ I) ∧ aeval T f ∈ nullHomotopicEndomorphisms a b := by
  have : IsArtinianRing Λ := isArtinian_of_finite
  obtain ⟨E, u, hE, hu⟩ : ∃ (E : Module.End Λ B) (u : ι → B), 1 - E ∈ nullHomotopicEndomorphisms a b ∧ ∀ x, E x ∈ span Λ (Set.range u) := by
    obtain ⟨E, hE, h⟩ := exists_approx (a := a) (b := b) (span Λ (Set.range v) ⊔ maximalIdeal Λ • ⊤) fun x hx => by
      obtain ⟨i, y, h⟩ := hv x hx
      exact ⟨y, mem_sup.2 ⟨v i, subset_span ⟨i, rfl⟩, _, h, by abel⟩⟩
    obtain ⟨n, hn⟩ := exists_pow_range (fg_span (Set.finite_range v)) h
    rw [Submodule.map_span, ← Set.range_comp] at hn
    exact ⟨E ^ n, _, by simpa using pow_sub_mem hab (one_mem _) hE n, fun x => hn ⟨x, rfl⟩⟩
  have := hT.map_eq_zero hab hE u hu (nullHomotopicEndomorphisms a b ⊔ I • ⊤).mkQ
    (by rintro c hc ⟨m⟩; exact (Submodule.Quotient.mk_eq_zero _).2 (mem_sup_right (smul_mem_smul hc mem_top)))
    fun n hn => (Submodule.Quotient.mk_eq_zero _).2 (mem_sup_left hn)
  obtain ⟨n, hn, R, hR, e⟩ := mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
  have h1 : T - R ∈ nullHomotopicEndomorphisms a b := by
    convert add_mem (hc _ hE).1 hn using 1
    rw [mul_sub, ← e]; noncomm_ring
  have h2 : T - E * R ∈ nullHomotopicEndomorphisms a b := by
    convert add_mem h1 (mem_chn_of_sub_mem_nul hab hc h1 _ hE).2 using 1
    noncomm_ring
  obtain ⟨f, hf, h0⟩ := cayley u hg I (E * R) fun x => by
    refine smul_induction_on (p := fun R => (E * R) x ∈ I • span Λ (Set.range u)) hR (fun c hc m _ => ?_) fun s t hs ht => ?_
    · simpa using smul_mem_smul hc (hu (m x))
    · simpa using add_mem hs ht
  have h3 : aeval (E * R) f * E = 0 := LinearMap.ext fun x => h0 _ (hu x)
  have h4 : aeval T f ∈ chn a b := Algebra.adjoin_le (Set.singleton_subset_iff.2 hc) (aeval_mem_adjoin_singleton Λ T)
  refine ⟨f, hf, ?_⟩
  convert add_mem (h4 _ hE).1 (mem_chn_of_sub_mem_nul hab (one_mem _) hE _ (aeval_sub_mem hab hc h2 f)).2 using 1
  rw [sub_mul, h3]; noncomm_ring
end ArtinAllFields.Top.HomotopyCayleyHamilton
