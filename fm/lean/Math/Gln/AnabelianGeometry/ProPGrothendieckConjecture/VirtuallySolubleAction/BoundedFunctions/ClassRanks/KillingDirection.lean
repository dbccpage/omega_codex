import Mathlib

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MonoidAlgebra Function
open scoped Classical
structure MatrixRepresentation (Γ S : Type) [Monoid Γ] [CommRing S] where
  d : ℕ
  r : Γ →* Matrix (Fin d) (Fin d) S
variable {Γ R S S' ι ι' : Type} [Monoid Γ] [CommRing R] [CommRing S] [CommRing S'] [Fintype ι] [Fintype ι']
def t0l (f : R →+* S) (T : Γ → S) : R[Γ] →+ S := liftNC f.toAddMonoidHom T
omit [Monoid Γ] in
@[simp] theorem semilinearExtension_single (f : R →+* S) (T : Γ → S) (g a) : t0l f T (single g a) = f a * T g := liftNC_single ..
omit [Monoid Γ] in
theorem semilinearExtension_sum (f : R →+* S) (T : ι → Γ → S) (b) : t0l f (∑ j, T j) b = ∑ j, t0l f (T j) b := by
  induction b using induction_linear <;> simp_all [Finset.sum_add_distrib, Finset.mul_sum]
namespace MatrixRepresentation
variable (ρ : MatrixRepresentation Γ S)
def ch (g : Γ) : S := (ρ.r g).trace
abbrev mp (f : S →+* S') : MatrixRepresentation Γ S' := ⟨ρ.d, f.mapMatrix.toMonoidHom.comp ρ.r⟩
def ev (f : R →+* S) : R[Γ] →+* Matrix (Fin ρ.d) (Fin ρ.d) S := liftNCRingHom ((algebraMap S _).comp f) ρ.r fun _ _ => Algebra.commutes _ _
@[simp] theorem ev_s (f : R →+* S) (g a) : ρ.ev f (single g a) = f a • ρ.r g := (liftNCRingHom_single ..).trans (Algebra.smul_def (f a) (ρ.r g)).symm
def IsAbsolutelyIrreducible₂ : Prop := ρ.d ≠ 0 ∧ Surjective (ρ.ev (.id S))
theorem ch_mp_apply (f : S →+* S') (g) : (ρ.mp f).ch g = f (ρ.ch g) := (AddMonoidHom.map_trace f _).symm
theorem character_one_eq_dim₄ : ρ.ch 1 = ρ.d := by simp [ch]
theorem tl (f : R →+* S) (b) : t0l f ρ.ch b = (ρ.ev f b).trace := by
  induction b using induction_linear <;> simp_all [ch]
theorem ev_mp (f : R →+* S) (π : S →+* S') (b) : (ρ.mp π).ev (π.comp f) b = π.mapMatrix (ρ.ev f b) := by
  induction b using induction_linear with
  | single => ext; simp
  | _ => simp_all only [map_zero, map_add]
theorem ev_map (f : R →+* S) (e : S' →+* R) (b) : ρ.ev f (mapRingHom Γ e b) = ρ.ev (f.comp e) b := by
  induction b using induction_linear <;> simp_all
theorem matrixRepresentation_ev_smul (f : R →+* S) (a : R) (b) : ρ.ev f (a • b) = f a • ρ.ev f b := by
  induction b using induction_linear <;> simp_all [mul_smul]
theorem isAbsolutelyIrreducible_of_single_mem_range (n : ρ.d ≠ 0) (h : ∀ r s, ∃ c, ρ.ev (.id S) c = .single r s 1) : ρ.IsAbsolutelyIrreducible₂ := by
  choose c e using h
  exact ⟨n, fun M => ⟨∑ r, ∑ s, M r s • c r s, by simp [matrixRepresentation_ev_smul, e, ← Matrix.matrix_eq_sum_single]⟩⟩
theorem mp_s (π : S →+* S') {r s c} (e : ρ.ev (.id S) c = .single r s 1) : (ρ.mp π).ev (.id S') (mapRingHom Γ π c) = .single r s 1 := by
  rw [ev_map]; refine (ρ.ev_mp (.id S) π c).trans ?_
  rw [e]; ext; simp [Matrix.single_apply]
theorem IsAbsolutelyIrreducible₂.mp {ρ : MatrixRepresentation Γ S} (h : ρ.IsAbsolutelyIrreducible₂) (π : S →+* S') : (ρ.mp π).IsAbsolutelyIrreducible₂ := isAbsolutelyIrreducible_of_single_mem_range _ h.1 fun r s => (h.2 (.single r s 1)).elim fun _ e => ⟨_, ρ.mp_s π e⟩
end MatrixRepresentation
open MatrixRepresentation
theorem t0_tr {ρ : ι → MatrixRepresentation Γ S} {T} (h : T = ∑ j, (ρ j).ch) (f : R →+* S) (b) : t0l f T b = ∑ j, ((ρ j).ev f b).trace := by simp only [h, semilinearExtension_sum, tl]
theorem t0_ker {ρ ρ' : MatrixRepresentation Γ S} (i : ρ.IsAbsolutelyIrreducible₂) (e : ρ.ch = ρ'.ch) {b} (h : ρ'.ev (.id S) b = 0) : ρ.ev (.id S) b = 0 :=
  Matrix.ext_iff_trace_mul_right.2 (i.2.forall.2 fun z => by rw [← map_mul, ← tl, e, tl, map_mul, h]; simp)
variable {Ω C : Type} [Field Ω] [Field C]
theorem t0_k0 {ρ ρ' : MatrixRepresentation Γ Ω} (i : ρ.IsAbsolutelyIrreducible₂) (i' : ρ'.IsAbsolutelyIrreducible₂) (n : ρ'.ch ≠ ρ.ch) : ∃ b, ρ.ev (.id Ω) b = 1 ∧ ρ'.ev (.id Ω) b = 0 := by
  have := NeZero.mk i.1
  have := NeZero.mk i'.1
  by_cases z : RingHom.ker (ρ'.ev (.id Ω)) ≤ RingHom.ker (ρ.ev (.id Ω))
  · let f := RingHom.liftOfSurjective _ i'.2 ⟨_, z⟩
    have e : ∀ b, f (ρ'.ev (.id Ω) b) = ρ.ev (.id Ω) b := RingHom.liftOfSurjective_comp_apply _ _ _
    let φ := AlgEquiv.ofRingEquiv (R := Ω) (f := RingEquiv.ofBijective f ⟨f.injective, i.2.forall.2 fun b => ⟨_, e b⟩⟩) fun a => show f _ = _ by simpa [Algebra.algebraMap_eq_smul_one] using e (single 1 a)
    exact (n (funext fun g => (Matrix.trace_map φ _).symm.trans (congrArg _ (show f _ = _ by simpa using e (single g 1))))).elim
  · obtain ⟨b, m, o⟩ := SetLike.not_le_iff_exists.1 z
    have := IsSimpleRing.one_mem_of_ne_zero_mem (.mk' {x | ∃ b, ρ.ev (.id Ω) b = x ∧ ρ'.ev (.id Ω) b = 0} ⟨0, by simp⟩ (by rintro _ _ ⟨a, rfl, u⟩ ⟨b, rfl, v⟩; exact ⟨a + b, by simp [u, v]⟩) (by rintro _ ⟨a, rfl, u⟩; exact ⟨-a, by simp [u]⟩)
      (by rintro x _ ⟨a, rfl, u⟩; obtain ⟨x, rfl⟩ := i.2 x; exact ⟨x * a, by simp [u]⟩) (by rintro _ x ⟨a, rfl, u⟩; obtain ⟨x, rfl⟩ := i.2 x; exact ⟨a * x, by simp [u]⟩)) o ((TwoSidedIdeal.mem_mk' ..).2 ⟨b, rfl, m⟩)
    rwa [TwoSidedIdeal.mem_mk'] at this
variable {ρ : ι → MatrixRepresentation Γ Ω} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂)
include I
theorem t0_k1 (j) : ∃ b, (ρ j).ev (.id Ω) b = 1 ∧ ∀ i, (ρ i).ch ≠ (ρ j).ch → (ρ i).ev (.id Ω) b = 0 := by
  suffices ∀ s : Finset ι, ∃ b, (ρ j).ev (.id Ω) b = 1 ∧ ∀ i ∈ s, (ρ i).ch ≠ (ρ j).ch → (ρ i).ev (.id Ω) b = 0 by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert k s _ h =>
    obtain ⟨b, u, v⟩ := h
    by_cases n : (ρ k).ch = (ρ j).ch
    · exact ⟨b, u, by simpa [n] using v⟩
    obtain ⟨c, u', v'⟩ := t0_k0 (I j) (I k) n
    exact ⟨b * c, by simp [u, u'], by simpa [v'] using fun i m o => by rw [v i m o, zero_mul]⟩
theorem t0_k2 (F : (Γ → Ω) → Prop) : ∃ b, ∀ i, (ρ i).ev (.id Ω) b = if F (ρ i).ch then 1 else 0 := by
  suffices ∀ s : Finset ι, ∃ b, ∀ i, (¬ F (ρ i).ch → (ρ i).ev (.id Ω) b = 0) ∧ (i ∈ s → F (ρ i).ch → (ρ i).ev (.id Ω) b = 1) from (this .univ).imp fun b h i => by
    split_ifs with o
    exacts [(h i).2 (by simp) o, (h i).1 o]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert k s _ h =>
    obtain ⟨b, u⟩ := h
    by_cases n : F (ρ k).ch
    · obtain ⟨c, u', v'⟩ := t0_k1 I k
      refine ⟨b + c - b * c, fun i => ⟨fun o => by simp [(u i).1 o, v' i fun e => o (e ▸ n)], fun m o => ?_⟩⟩
      obtain rfl | m := Finset.mem_insert.1 m
      · simp [u']
      · simp [(u i).2 m o]
    · exact ⟨b, fun i => ⟨(u i).1, fun m o => (u i).2 ((Finset.mem_insert.1 m).resolve_left (by rintro rfl; exact n o)) o⟩⟩
omit I in
def dimOfCharacterType (F : (Γ → S) → Prop) (ρ : ι → MatrixRepresentation Γ S) : ℕ := ∑ j, if F (ρ j).ch then (ρ j).d else 0
variable [CharZero Ω]
theorem dimOfCharacterType_eq_of_sum_character_eq {ρ' : ι' → MatrixRepresentation Γ Ω} (I' : ∀ j, (ρ' j).IsAbsolutelyIrreducible₂) (h : ∑ j, (ρ j).ch = ∑ j, (ρ' j).ch) (F) : dimOfCharacterType F ρ = dimOfCharacterType F ρ' := by
  obtain ⟨b, e⟩ := t0_k2 (ρ := Sum.elim ρ ρ') (Sum.rec I I') F
  have := (t0_tr rfl (.id Ω) b).symm.trans (t0_tr h _ b)
  have e1 : ∀ j, (ρ j).ev (.id Ω) b = if F (ρ j).ch then 1 else 0 := fun j => e (.inl j)
  have e2 : ∀ j, (ρ' j).ev (.id Ω) b = if F (ρ' j).ch then 1 else 0 := fun j => e (.inr j)
  apply Nat.cast_injective (R := Ω)
  simpa [dimOfCharacterType, e1, e2, apply_ite Matrix.trace] using this
theorem t0_mem {ρ' : ι' → MatrixRepresentation Γ Ω} (I' : ∀ j, (ρ' j).IsAbsolutelyIrreducible₂) (h : ∑ j, (ρ j).ch = ∑ j, (ρ' j).ch) (j) : ∃ i, (ρ' i).ch = (ρ j).ch := by
  by_contra! n
  have := dimOfCharacterType_eq_of_sum_character_eq I I' h (· = (ρ j).ch)
  simp only [dimOfCharacterType, n, if_false, Finset.sum_const_zero, Finset.sum_eq_zero_iff] at this
  exact (I j).1 (by simpa using this j)
omit I in
theorem t0_mu (A : Type) [AddCommGroup A] [Module Ω A] (j) : ∃ m : Ω, m ≠ 0 ∧ ∀ x : A, ∑ i, (if (ρ i).ch = (ρ j).ch then x else 0) = m • x :=
  ⟨(Finset.univ.filter fun i => (ρ i).ch = (ρ j).ch).card, Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨j, by simp⟩), fun x => by simp [← Finset.sum_filter, Nat.cast_smul_eq_nsmul]⟩
theorem entries_mem_of_sum_character_mem : ∃ F : Set Ω, F.Finite ∧ ∀ A : AddSubgroup Ω, (∀ x ∈ F, ∀ g, x * (∑ j, (ρ j).ch) g ∈ A) → ∀ j g r s, (ρ j).r g r s ∈ A := by
  have : ∀ j r s, ∃ b, ∀ g, t0l (.id Ω) (∑ j, (ρ j).ch) (b * single g 1) = (ρ j).r g r s := fun j r s => by
    obtain ⟨b, u, v⟩ := t0_k1 I j
    obtain ⟨m, m0, e⟩ := t0_mu (ρ := ρ) Ω j
    obtain ⟨c, w⟩ := (I j).2 (.single s r m⁻¹)
    refine ⟨b * c, fun g => ?_⟩
    rw [semilinearExtension_sum, Finset.sum_congr rfl (g := fun i => if (ρ i).ch = (ρ j).ch then m⁻¹ * (ρ j).r g r s else 0) fun i _ => ?_, e, smul_eq_mul, mul_inv_cancel_left₀ m0]
    split_ifs with o
    · simp [o, tl, u, w, Matrix.trace_single_mul]
    · simp [tl, v i o]
  choose b e using this
  refine ⟨⋃ j, ⋃ r, ⋃ s, Set.range (b j r s).coeff, Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Finsupp.finite_range _, fun A h j g r s => ?_⟩
  rw [← e, ← sum_coeff_single (b j r s), Finsupp.sum, Finset.sum_mul, map_sum]
  exact sum_mem fun k _ => by simpa only [single_mul_single, semilinearExtension_single, mul_one] using h _ (by simp only [Set.mem_iUnion]; exact ⟨j, r, s, k, rfl⟩) _
omit I in
theorem t0_sub (ρ : MatrixRepresentation Γ S) (A : Subring S) (h : ∀ g r s, ρ.r g r s ∈ A) : ∃ σ : MatrixRepresentation Γ A, σ.mp A.subtype = ρ :=
  ⟨⟨ρ.d, ⟨fun g => .of fun r s => ⟨_, h g r s⟩, by ext; simp [Matrix.one_apply, apply_ite Subtype.val]⟩, fun _ _ => by ext; simp [Matrix.mul_apply]⟩, rfl⟩
theorem t0_fs : ∃ F : Set Ω, F.Finite ∧ ∀ A : Subring Ω, F ⊆ A → (∀ g, (∑ j, (ρ j).ch) g ∈ A) → ∃ σ : ι → MatrixRepresentation Γ A, (∀ j, (σ j).mp A.subtype = ρ j) ∧
    ∀ (C : Type) [Field C] (π : A →+* C), (∀ j, ((σ j).mp π).IsAbsolutelyIrreducible₂) ∧ ∀ i j, ((σ i).mp π).ch = ((σ j).mp π).ch → (σ i).ch = (σ j).ch := by
  obtain ⟨F, f, h⟩ := entries_mem_of_sum_character_mem I
  choose c e using fun j r s => (I j).2 (.single r s 1)
  choose! g n using fun i j (o : (ρ i).ch ≠ (ρ j).ch) => ne_iff.1 o
  refine ⟨F ∪ (⋃ j, ⋃ r, ⋃ s, Set.range (c j r s).coeff) ∪ ⋃ i, ⋃ j, {((ρ i).ch (g i j) - (ρ j).ch (g i j))⁻¹}, (f.union (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Finsupp.finite_range _)).union (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _), fun A m t => ?_⟩
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff] at m
  choose σ s using fun j => t0_sub (ρ j) A (h A.toAddSubgroup (fun x a g => A.mul_mem (m.1.1 a) (t g)) j)
  obtain rfl := funext s
  refine ⟨σ, fun _ => rfl, fun C _ π => ⟨fun j => IsAbsolutelyIrreducible₂.mp (isAbsolutelyIrreducible_of_single_mem_range (σ j) (I j).1 fun r s => ⟨∑ k ∈ (c j r s).coeff.support, single k ⟨_, m.1.2 j r s k⟩, ?_⟩) π, fun i j o => by_contra fun q => ?_⟩⟩
  · apply Matrix.map_injective A.subtype_injective
    have := e j r s
    rw [← sum_coeff_single (c j r s)] at this
    refine (((σ j).ev_mp _ _ _).symm.trans (Eq.trans ?_ this)).trans (by ext; simp [Matrix.single_apply, apply_ite Subtype.val])
    simp [Finsupp.sum]
  · have k := sub_ne_zero.2 (n i j fun w => q (funext fun g => Subtype.ext (by simpa [ch_mp_apply] using congrFun w g)))
    have : ((σ i).ch (g i j) - (σ j).ch (g i j)) * ⟨_, m.2 i j⟩ = 1 := Subtype.ext (by simpa [ch_mp_apply] using mul_inv_cancel₀ k)
    simpa [← ch_mp_apply, o] using congrArg π this
omit I [CharZero Ω] in
theorem t0_ex [IsAlgClosed C] [Algebra R S] [Algebra.IsIntegral R S] (e : R →+* C) (h : ∀ x, algebraMap R S x = 0 → e x = 0) : ∃ π : S →+* C, ∀ x, π (algebraMap R S x) = e x := by
  have := RingHom.ker_isPrime e
  obtain ⟨Q, -, q, k⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker e) (⊥ : Ideal S) h
  have : Q.LiesOver (RingHom.ker e) := ⟨k.symm⟩
  let := e.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ RingHom.ker e) C := Module.isTorsionFree_iff_algebraMap_injective.2 e.kerLift_injective
  have : Module.IsTorsionFree (R ⧸ RingHom.ker e) (S ⧸ Q) := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  have : Algebra.IsIntegral (R ⧸ RingHom.ker e) (S ⧸ Q) := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := R) x).tower_top⟩
  have : Algebra.IsAlgebraic (R ⧸ RingHom.ker e) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let π : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker e] C := IsAlgClosed.lift
  exact ⟨π.toRingHom.comp (Ideal.Quotient.mk Q), fun x => π.commutes (Ideal.Quotient.mk _ x)⟩
omit I [CharZero Ω] in
theorem exists_ringHom_retraction_of_finiteType [IsAlgClosed C] [Algebra C S] [Algebra.FiniteType C S] [Nontrivial S] : ∃ π : S →+* C, ∀ x, π (algebraMap C S x) = x := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing C (S ⧸ m)
  obtain ⟨π, h⟩ := t0_ex (S := S ⧸ m) (.id C) fun x => (map_eq_zero _).1
  exact ⟨π.comp (Ideal.Quotient.mk m), h⟩
theorem t0_dn [IsAlgClosed C] (i : C →+* Ω) (T : Γ → C) (h : i ∘ T = ∑ j, (ρ j).ch) : ∃ σ : ι → MatrixRepresentation Γ C, (∀ j, (σ j).IsAbsolutelyIrreducible₂) ∧ T = ∑ j, (σ j).ch := by
  obtain ⟨F, f, k⟩ := t0_fs I
  let := i.toAlgebra
  let A := Algebra.adjoin C F
  have : Algebra.FiniteType C A := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨F, f, rfl⟩)
  obtain ⟨π, z⟩ := exists_ringHom_retraction_of_finiteType (C := C) (S := A)
  obtain ⟨σ, s, q⟩ := k A.toSubring Algebra.subset_adjoin fun g => h ▸ A.algebraMap_mem (T g)
  refine ⟨_, (q C π).1, funext fun g => (z (T g)).symm.trans ?_⟩
  simp only [Finset.sum_apply, ch_mp_apply, ← map_sum]
  exact congrArg π (Subtype.ext ((congrFun h g).trans (by simp [← s, ch_mp_apply]; rfl)))
omit I
theorem direction_kills_iff_snd_character_eq_zero (τ : ι → MatrixRepresentation Γ (DualNumber Ω)) (f : DualNumber Ω →+* Ω) (hf : ∀ x, f x = x.fst) (I : ∀ j, ((τ j).mp f).IsAbsolutelyIrreducible₂) (e : ∀ i j, ((τ i).mp f).ch = ((τ j).mp f).ch → (τ i).ch = (τ j).ch) (j) :
    (∀ b b', (∀ i, ((τ i).mp f).ch ≠ ((τ j).mp f).ch → ((τ i).mp f).ev (.id Ω) b = 0 ∧ ((τ i).mp f).ev (.id Ω) b' = 0) → (t0l (algebraMap Ω _) (∑ i, (τ i).ch) (b * b')).snd = 0) ↔ ∀ g, ((τ j).ch g).snd = 0 := by
  have a : ∀ i b, ((τ i).mp f).ev (.id Ω) b = f.mapMatrix ((τ i).ev (algebraMap Ω _) b) := fun i b => by rw [← ev_mp]; congr; ext; simp [hf, TrivSqZeroExt.algebraMap_eq_inl]
  have z : ∀ i b b', ((τ i).mp f).ev (.id Ω) b = 0 → ((τ i).mp f).ev (.id Ω) b' = 0 → (τ i).ev (algebraMap Ω _) (b * b') = 0 := fun i b b' u v => by
    simp only [a, ← Matrix.ext_iff, RingHom.mapMatrix_apply, Matrix.map_apply, hf, Matrix.zero_apply] at u v
    ext <;> simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, u, v]
  obtain ⟨m, m0, k⟩ := t0_mu (ρ := fun i => (τ i).mp f) (DualNumber Ω) j
  rw [forall₃_congr (q := fun b b' _ => (t0l (algebraMap Ω _) (τ j).ch (b * b')).snd = 0) fun b b' h => ?_]
  · refine ⟨fun h g => ?_, fun h b b' _ => ?_⟩
    · obtain ⟨b, u, v⟩ := t0_k1 I j
      have h1 := h b (single g 1 * b) fun i o => by simp [v i o]
      have h2 := h (b * b) (single g 1 * b) fun i o => by simp [v i o]
      have h3 := z j (1 - b) (1 - b) (by simp [u]) (by simp [u])
      simp only [tl, map_mul, map_sub, map_one, ev_s, one_smul] at h1 h2 h3
      rw [Matrix.trace_mul_comm] at h1 h2
      generalize (τ j).ev _ b = E at h1 h2 h3
      rw [ch, show (τ j).r g = 3 • ((τ j).r g * E * E) - 2 • ((τ j).r g * E * (E * E)) by linear_combination (norm := noncomm_ring) (τ j).r g * h3 * (1 + E + E), Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_smul, h1, h2]
      simp
    · induction b * b' using induction_linear <;> simp_all [TrivSqZeroExt.algebraMap_eq_inl]
  · rw [semilinearExtension_sum, Finset.sum_congr rfl fun i _ => ?_, k, TrivSqZeroExt.snd_smul, smul_eq_zero_iff_right m0]
    split_ifs with o
    · rw [e i j o]
    · rw [tl, z i b b' (h i o).1 (h i o).2, Matrix.trace_zero]
end ProPGrothendieck.VirtuallySolubleAction
