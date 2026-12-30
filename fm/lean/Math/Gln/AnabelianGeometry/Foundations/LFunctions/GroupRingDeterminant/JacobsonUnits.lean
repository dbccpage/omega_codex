import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.JacobsonUnits
variable {l : ℕ} [Fact l.Prime]
theorem lm {Λ : Type} [Ring Λ] [Algebra ℤ_[l] Λ] [Module.Finite ℤ_[l] Λ] (m : Ideal Λ) (hm : m.IsMaximal) (x : Λ) : x * l ∈ m := by
  refine m.mul_mem_left x ?_
  by_contra h
  obtain ⟨y, c, hc, e⟩ := hm.exists_inv h
  have : (⊤ : Submodule ℤ_[l] Λ) ≤ m.restrictScalars ℤ_[l] := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal ℤ_[l]) Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson _) fun a _ => ?_
    have : a = a * c + (l : ℤ_[l]) • (a * y) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul', mul_assoc, ← mul_add, add_comm, e, mul_one]
    rw [this]
    exact Submodule.add_mem_sup (m.mul_mem_left a hc) (Submodule.smul_mem_smul
      (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _) trivial)
  exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (this trivial))
variable {O : Type} [CommRing O]
theorem loc [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (h : (Ideal.span {(l : O)}).IsMaximal) : IsLocalRing O :=
  IsLocalRing.of_unique_max_ideal ⟨_, h, fun m hm => (h.eq_of_le hm.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using lm (l := l) m hm 1))).symm⟩
theorem exists_ne_zero_fixed_of_isPGroup₂ {P V : Type} [Group P] [Finite P] (hP : IsPGroup l P) [AddCommGroup V] [DistribMulAction P V] (hl : ∀ v : V, l • v = 0)
    (v : V) (hv : v ≠ 0) : ∃ w : V, w ≠ 0 ∧ ∀ p : P, p • w = w := by
  let A : AddSubgroup V := AddSubgroup.closure (Set.range fun p : P => p • v)
  have : AddGroup.FG A := AddGroup.closure_finite_fg _
  have : Finite A := AddCommGroup.finite_of_fg_torsion A fun a =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨l, (Fact.out : l.Prime).pos, Subtype.ext (hl _)⟩
  let S : SubMulAction P V := ⟨A, fun p a ha => by
    induction ha using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨q, rfl⟩ := hx; exact AddSubgroup.subset_closure ⟨p * q, mul_smul _ _ _⟩
    | zero => rw [smul_zero]; exact A.zero_mem
    | add a b _ _ ha hb => rw [smul_add]; exact A.add_mem ha hb
    | neg a _ ha => rw [smul_neg]; exact A.neg_mem ha⟩
  have hd : l ∣ Nat.card S := by
    let a : A := ⟨v, AddSubgroup.subset_closure ⟨1, one_smul _ _⟩⟩
    have : addOrderOf a = l := addOrderOf_eq_prime (Subtype.ext (hl _)) fun h => hv (congrArg Subtype.val h)
    rw [← this]; exact addOrderOf_dvd_natCard a
  have : Finite S := ‹Finite A›
  obtain ⟨b, hb, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hd (a := ⟨0, A.zero_mem⟩) fun p => Subtype.ext (smul_zero p)
  exact ⟨b, fun h => hne (Subtype.ext h.symm), fun p => congrArg Subtype.val (hb p)⟩
theorem jac [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] {P : Type} [Group P] [Finite P] (hP : IsPGroup l P) (ε : MonoidAlgebra O P →ₐ[O] O)
    (hε : ∀ p, ε (MonoidAlgebra.of O P p) = 1) (x) (hx : ε x = 0) : x ∈ (⊥ : Ideal (MonoidAlgebra O P)).jacobson := by
  rw [Ideal.jacobson, Submodule.mem_sInf]
  rintro m ⟨-, hm⟩
  have : Module.Finite ℤ_[l] (MonoidAlgebra O P) := Module.Finite.trans O _
  let _ : DistribMulAction P (MonoidAlgebra O P ⧸ m) := DistribMulAction.compHom _ (MonoidAlgebra.of O P)
  have hs : IsSimpleModule (MonoidAlgebra O P) (MonoidAlgebra O P ⧸ m) := isSimpleModule_iff_isCoatom.2 hm.out
  obtain ⟨w, hw, hf⟩ := exists_ne_zero_fixed_of_isPGroup₂ hP (V := MonoidAlgebra O P ⧸ m) (fun v => by
    obtain ⟨a, rfl⟩ := m.mkQ_surjective v
    rw [← map_nsmul, nsmul_eq_mul']; exact (Submodule.Quotient.mk_eq_zero _).2 (lm m hm a)) (m.mkQ 1)
    fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 ((Submodule.Quotient.mk_eq_zero _).1 h))
  have e : ∀ a : MonoidAlgebra O P, a • w = ε a • w := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of p => rw [hε, one_smul]; exact hf p
    | add a b ha hb => rw [map_add, add_smul, add_smul, ha, hb]
    | smul c a ha => rw [map_smul, smul_assoc, smul_assoc, ha]
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective (MonoidAlgebra O P) hw (m.mkQ 1)
  have : m.mkQ (x • 1) = 0 := by
    rw [map_smul, ← ha, LinearMap.toSpanSingleton_apply, smul_smul, e, map_mul, hx, zero_mul, zero_smul]
  simpa using this
theorem fac [IsLocalRing O] {J : Type} [Fintype J] (δ : Matrix J J O) (h : δ * δ = δ) :
    ∃ (m : ℕ) (p : Matrix J (Fin m) O) (q : Matrix (Fin m) J O), p * q = δ ∧ q * p = 1 := by
  let f := Matrix.toLin' δ
  have e : f.rangeRestrict ∘ₗ (LinearMap.range f).subtype = LinearMap.id := by
    ext ⟨_, v, rfl⟩ : 2
    simp [f, h]
  have := Module.Projective.of_split _ _ e
  have : Module.Free O (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  let b := (Module.finBasis O (LinearMap.range f)).equivFun
  refine ⟨_, LinearMap.toMatrix' ((LinearMap.range f).subtype ∘ₗ b.symm.toLinearMap), LinearMap.toMatrix' (b.toLinearMap ∘ₗ f.rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_toLin' δ]; congr 1; ext; simp [f]
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ f.rangeRestrict, e]; simp
variable {Λ : Type} [Ring Λ]
theorem isUnit_of_sub_one_mem_jacobson (r : Λ) (h : r - 1 ∈ (⊥ : Ideal Λ).jacobson) : IsUnit r := by
  obtain ⟨s, hs⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson r h
  rw [Ideal.mem_bot, sub_eq_zero] at hs
  obtain ⟨t, ht⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson s (I := ⊥) (by
    have := Ideal.mul_mem_left _ (-s) h
    rwa [neg_mul, mul_sub, hs, mul_one, neg_sub] at this)
  rw [Ideal.mem_bot, sub_eq_zero] at ht
  have : t = r := left_inv_eq_right_inv ht hs
  exact ⟨⟨r, s, this ▸ ht, hs⟩, rfl⟩
theorem unit (ε : Λ →+* O) (hε : ∀ x, ε x = 0 → x ∈ (⊥ : Ideal Λ).jacobson) {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J Λ)
    (h : A.map ε = 1) : IsUnit A := by
  refine isUnit_of_sub_one_mem_jacobson _ ?_
  rw [← Ideal.matrix_bot]
  refine Ideal.matrix_jacobson_le _ fun i j => hε _ ?_
  have : ε.mapMatrix (A - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact h
  exact congrFun (congrFun this i) j
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.JacobsonUnits
