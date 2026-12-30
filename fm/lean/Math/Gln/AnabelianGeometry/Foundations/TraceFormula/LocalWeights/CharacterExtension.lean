import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

theorem exists_tensorProduct_ringHom_tmul_eq_mul {F F' A Q : Type} [Field F] [CommRing F'] [CommRing A] [Ring Q] [Algebra F F'] [Algebra F A]
    (f : F' →+* Q) (g : A →+* Q) (hc : ∀ a z, f a * z = z * f a) (h : ∀ c, f (algebraMap F F' c) = g (algebraMap F A c)) :
    ∃ ψ : F' ⊗[F] A →+* Q, ∀ a b, ψ (a ⊗ₜ b) = f a * g b := by
  letI : Algebra F Q := (f.comp (algebraMap F F')).toAlgebra' fun c z => hc _ z
  exact ⟨(Algebra.TensorProduct.lift (S := F) ⟨f, fun _ => rfl⟩ ⟨g, fun c => (h c).symm⟩ fun a b => hc a _).toRingHom, fun a b => rfl⟩

theorem monoidHom_map_nm_of_semiconj {M M' : Type} [Monoid M] [Monoid M'] (φ : M →* M') (t : M → M) (t' : M' → M') (h : ∀ z, φ (t z) = t' (φ z)) (n : ℕ) (δ : M) :
    φ (nm t n δ) = nm t' n (φ δ) := by
  unfold nm
  rw [map_list_prod, List.map_map]
  congr 2
  funext i
  exact (Function.Semiconj.iterate_right h i) δ

theorem nm_eq_prod_range_iterate {M : Type} [CommMonoid M] (t : M → M) (n : ℕ) (δ : M) : nm t n δ = ∏ i ∈ Finset.range n, t^[i] δ := by
  unfold nm
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

theorem iterate_tensorProduct_map_tmul_eq_pow_tmul {F F' A : Type} [Field F] [Field F'] [CommRing A] [Algebra F F'] [Algebra F A] (s : F' →ₐ[F] F') (q : ℕ)
    (hs : ∀ c, s c = c ^ q) (i : ℕ) (a : F') (b : A) :
    (Algebra.TensorProduct.map s (AlgHom.id F A))^[i] (a ⊗ₜ b) = (a ^ q ^ i) ⊗ₜ b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, Algebra.TensorProduct.map_tmul, hs, ← pow_mul, ← pow_succ]; rfl

theorem exists_nm_frobenius_eq_one_tmul {F F' A : Type} [Field F] [Field F'] [Finite F'] [CommRing A] [Algebra F F'] [Algebra F A] (s : F' →ₐ[F] F')
    (hs : ∀ c, s c = c ^ Nat.card F) (w : F' ⊗[F] A) :
    ∃ γ : A, nm (Algebra.TensorProduct.map s (AlgHom.id F A)) (Module.finrank F F') w = 1 ⊗ₜ γ := by
  have : Finite F := Finite.of_injective _ (algebraMap F F').injective
  set t := Algebra.TensorProduct.map s (AlgHom.id F A) with ht
  set n := Module.finrank F F' with hn
  have h1 : ∀ z, t^[n] z = z := fun z => by
    induction z with
    | zero => exact iterate_map_zero _ _
    | add a b ha hb => rw [iterate_map_add, ha, hb]
    | tmul a b =>
      rw [iterate_tensorProduct_map_tmul_eq_pow_tmul s _ hs, ← Module.natCard_eq_pow_finrank]
      have := Fintype.ofFinite F'
      rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h2 : ∀ (a : F') (b : A), ∑ i ∈ Finset.range n, t^[i] (a ⊗ₜ b) = 1 ⊗ₜ (Algebra.trace F F' a • b) := fun a b => by
    rw [← smul_tmul, ← Algebra.algebraMap_eq_smul_one, FiniteField.algebraMap_trace_eq_sum_pow, sum_tmul]
    exact Finset.sum_congr rfl fun i _ => iterate_tensorProduct_map_tmul_eq_pow_tmul s _ hs i a b
  have h3 : ∀ z, ∃ γ : A, ∑ i ∈ Finset.range n, t^[i] z = 1 ⊗ₜ γ := fun z => by
    induction z with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by simp only [iterate_map_add, Finset.sum_add_distrib, hx, hy, tmul_add]⟩
    | tmul a b => exact ⟨_, h2 a b⟩
  have h4 : t (nm t n w) = nm t n w := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
    rw [hm] at h1
    rw [nm_eq_prod_range_iterate, map_prod, hm, Finset.prod_range_succ, Finset.prod_range_succ', ← Function.iterate_succ_apply' t, h1]
    simp only [Function.iterate_succ_apply']; rfl
  obtain ⟨c, hc⟩ := Algebra.trace_surjective F F' 1
  obtain ⟨γ, hγ⟩ := h3 (c ⊗ₜ 1 * nm t n w)
  refine ⟨γ, ?_⟩
  simp only [iterate_map_mul, Function.iterate_fixed h4] at hγ
  rwa [← Finset.sum_mul, h2, hc, one_smul, ← Algebra.TensorProduct.one_def, one_mul] at hγ

theorem nm_one_add_sum_tmul_map_eq_one_tmul {F F' A B : Type} [Field F] [Field F'] [CommRing A] [CommRing B] [Algebra F F'] [Algebra F A] [Algebra F B] (s : F' →ₐ[F] F')
    (π : A →ₐ[F] B) {n r : ℕ} {a : Fin r → F'} {b : Fin r → A} {γ : A}
    (h : nm (Algebra.TensorProduct.map s (AlgHom.id F A)) n (1 + ∑ u, a u ⊗ₜ[F] b u) = 1 ⊗ₜ γ) :
    nm (Algebra.TensorProduct.map s (AlgHom.id F B)) n (1 + ∑ u, a u ⊗ₜ[F] π (b u)) = 1 ⊗ₜ π γ := by
  have := monoidHom_map_nm_of_semiconj (Algebra.TensorProduct.map (AlgHom.id F F') π : F' ⊗[F] A →* F' ⊗[F] B) (Algebra.TensorProduct.map s (AlgHom.id F A))
    (Algebra.TensorProduct.map s (AlgHom.id F B)) (fun z => by
      simp only [MonoidHom.coe_coe]
      induction z with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp) n (1 + ∑ u, a u ⊗ₜ[F] b u)
  rw [h] at this
  simpa [map_sum] using this.symm

theorem sub_one_mem_of_nm_one_add_sum_tmul_eq {F F' A : Type} [Field F] [Field F'] [CommRing A] [Algebra F F'] [Algebra F A] (s : F' →ₐ[F] F')
    (c : Ideal A) {n r : ℕ} {a : Fin r → F'} {b : Fin r → A} {γ : A} (hb : ∀ u, b u ∈ c)
    (h : nm (Algebra.TensorProduct.map s (AlgHom.id F A)) n (1 + ∑ u, a u ⊗ₜ[F] b u) = 1 ⊗ₜ γ) : γ - 1 ∈ c := by
  have h1 := nm_one_add_sum_tmul_map_eq_one_tmul s (Ideal.Quotient.mkₐ F c) h
  have h2 : ∀ u, Ideal.Quotient.mkₐ F c (b u) = 0 := fun u => Ideal.Quotient.eq_zero_iff_mem.2 (hb u)
  simp only [h2, tmul_zero, Finset.sum_const_zero, add_zero, nm_eq_prod_range_iterate, iterate_map_one, Finset.prod_const_one] at h1
  exact Ideal.Quotient.eq.1 (Algebra.TensorProduct.includeRight_injective (R := F) (A := F') (algebraMap F F').injective h1.symm)

theorem exists_units_character_extending_one_add {A R Om : Type} [CommRing A] [CommRing R] [Finite R] [Field Om] [IsAlgClosed Om] [CharZero Om] (π : A →+* R) (hπ : Function.Surjective π)
    (c : Ideal A) (θ : A → Om) (h0 : θ 0 = 1) (h1 : ∀ y ∈ c, ∀ z ∈ c, θ (y + z + y * z) = θ y * θ z) (h2 : ∀ y ∈ c, ∀ z ∈ c, π y = π z → θ y = θ z) :
    ∃ Θ : Rˣ →* Om, ∀ y ∈ c, ∀ u : Rˣ, (u : R) = 1 + π y → Θ u = θ y := by
  let H : Subgroup Rˣ := (Units.map (Ideal.Quotient.mk (c.map π)).toMonoidHom).ker
  have hH : ∀ u : Rˣ, u ∈ H ↔ ∃ y ∈ c, π y = u - 1 := fun u => by
    rw [← Ideal.mem_map_iff_of_surjective π hπ, ← Ideal.Quotient.eq, MonoidHom.mem_ker, Units.ext_iff]; rfl
  choose y hy e using fun u : H => (hH u).1 u.2
  let φ : H →* Om :=
    { toFun := fun u => θ (y u)
      map_one' := by rw [← h0]; exact h2 _ (hy _) _ c.zero_mem (by simp [e])
      map_mul' := fun u v => by
        rw [← h1 _ (hy u) _ (hy v)]
        refine h2 _ (hy _) _ (add_mem (add_mem (hy u) (hy v)) (c.mul_mem_left _ (hy v))) ?_
        simp only [map_add, map_mul, e, Subgroup.coe_mul, Units.val_mul]; ring }
  have : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Rˣ : ℕ) : Om) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨Θ, hΘ⟩ := MonoidHom.restrict_surjective Om H φ.toHomUnits
  refine ⟨(Units.coeHom Om).comp Θ, fun z hz u hu => ?_⟩
  have hu' : u ∈ H := (hH u).2 ⟨z, hz, by rw [hu]; ring⟩
  have := congrArg Units.val (DFunLike.congr_fun hΘ ⟨u, hu'⟩)
  refine this.trans (h2 _ (hy _) _ hz ?_)
  rw [e, hu]; ring
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
