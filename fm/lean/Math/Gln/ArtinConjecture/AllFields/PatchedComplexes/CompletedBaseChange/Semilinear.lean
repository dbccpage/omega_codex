import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients.Basic
noncomputable section
namespace ArtinAllFields.Pat.Ex
open CategoryTheory OperatorCalculus Function TensorProduct IsLocalRing
variable {A B M N P : Type} [CommRing A] [CommRing B] {φ : A →+* B} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [AddCommGroup P] [Module B P] {η : M →ₛₗ[φ] N}

variable (η) in
structure IsTens : Prop where
  span : Submodule.span B (Set.range η) = ⊤
  lift : ∀ (P : Type) [AddCommGroup P] [Module B P] (g : M →ₛₗ[φ] P), ∃ k : N →ₗ[B] P, ∀ y, k (η y) = g y

variable (φ) in
theorem isTens_one (M : ModuleCat.{0} A) : IsTens (CoefficientChange.one φ M) := by
  refine ⟨?_, fun P _ _ g => ?_⟩
  · let _ := φ.toAlgebra
    have := Submodule.baseChange_span (R := A) B (Set.univ : Set M)
    rw [Submodule.span_univ, Submodule.baseChange_top, Set.image_univ] at this
    exact this.symm
  · obtain ⟨k, hk⟩ := (CoefficientChange.one_bijective φ M (.of B P)).2 g
    exact ⟨k.hom, LinearMap.congr_fun hk⟩

namespace IsTens
variable (h : IsTens η)
include h

theorem equiv (e : N ≃ₗ[B] P) {θ : M →ₛₗ[φ] P} (k : ∀ m, e (η m) = θ m) : IsTens θ := by
  refine ⟨?_, fun Z _ _ g => ?_⟩
  · rw [← show e.toLinearMap ∘ η = θ from funext k, Set.range_comp, Submodule.span_image, h.span]; simp
  · obtain ⟨l, hl⟩ := h.lift Z g
    exact ⟨l ∘ₗ e.symm.toLinearMap, by simp [← k, hl]⟩

theorem exists_sum {κ : Type} [Fintype κ] {β : κ → B} {J : Ideal B} (gen : ∀ b, ∃ a : κ → A, ∑ k, φ (a k) * β k - b ∈ J) (v : N) :
    ∃ m : κ → M, ∑ k, β k • η (m k) - v ∈ J • (⊤ : Submodule B N) := by
  have hv : v ∈ Submodule.span B (Set.range η) := h.span.ge trivial
  induction hv using Submodule.closure_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨m, a⟩ := a
    obtain ⟨m', b⟩ := b
    exact ⟨m + m', by simpa [Finset.sum_add_distrib, add_sub_add_comm] using add_mem a b⟩
  | smul_mem b _ hm =>
    obtain ⟨m, rfl⟩ := hm
    obtain ⟨a, ha⟩ := gen b
    exact ⟨(a · • m), by simpa [sub_smul, Finset.sum_smul, smul_smul, mul_comm] using Submodule.smul_mem_smul (N := ⊤) (n := η m) ha trivial⟩

theorem surjective (s : Surjective φ) : Surjective η := fun v => by
  obtain ⟨m, hm⟩ := h.exists_sum (β := fun _ : Unit => 1) (J := ⊥) (s.forall.2 fun a => ⟨fun _ => a, by simp⟩) v
  exact ⟨m (), by simpa [sub_eq_zero] using hm⟩

theorem exists_rel {κ : Type} [Fintype κ] {β : κ → B} {J : Ideal B} (gen : ∀ b, ∃ a : κ → A, ∑ k, φ (a k) * β k - b ∈ J) {m : κ → M}
    (z : ∑ k, β k • η (m k) ∈ J • (⊤ : Submodule B N)) :
    ∃ (r : ℕ) (a : Fin r → κ → A) (w : Fin r → M), (∀ k, m k = ∑ j, a j k • w j) ∧ ∀ j, ∑ k, φ (a j k) * β k ∈ J := by
  let _ := φ.toAlgebra
  have e (a : κ → A) : ∑ k, a k • Ideal.Quotient.mk J (β k) = Ideal.Quotient.mk J (∑ k, φ (a k) * β k) := by rw [map_sum]; rfl
  obtain ⟨l, hl⟩ := h.lift ((B ⧸ J) ⊗[A] M) ⟨⟨fun y => 1 ⊗ₜ y, tmul_add _⟩, fun a _ => (tmul_smul a _ _).trans (algebraMap_smul B a _).symm⟩
  have z : l _ = 0 := (Submodule.smul_le (P := l.ker)).2 (fun b hb v _ => by
    rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul (B ⧸ J), Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hb, zero_smul]) z
  obtain ⟨r, a, w, h₁, h₂⟩ := vanishesTrivially_of_sum_tmul_eq_zero A (m := fun k => Ideal.Quotient.mk J (β k)) (n := m)
    (Submodule.eq_top_iff'.2 (Ideal.Quotient.mk_surjective.forall.2 fun b => by
      simpa only [Submodule.mem_span_range_iff_exists_fun, e, Ideal.Quotient.eq] using gen b))
    (by simpa [hl, smul_tmul', ← Algebra.algebraMap_eq_smul_one] using z)
  exact ⟨r, swap a, w, h₁, fun j => by simpa only [e, Ideal.Quotient.eq_zero_iff_mem] using h₂ j⟩

end IsTens

variable {Y : Cx A} {Y' : Cx B}

theorem exists_semilinear (L : Lift φ Y Y') (hL : L.C = tens φ) : ∃ η : ∀ i, Y.X i →ₛₗ[φ] Y'.X i, (∀ i, IsTens (η i)) ∧
    (∀ i j y, η j ((Y.d i j).hom y) = (Y'.d i j).hom (η i y)) ∧ ∀ (f : Y ⟶ Y) i y, η i ((f.f i).hom y) = ((L.map f).f i).hom (η i y) := by
  obtain ⟨C, e⟩ := L
  subst hL
  exact ⟨fun i => (e.hom.f i).hom.comp (CoefficientChange.one φ (Y.X i)),
    fun i => (isTens_one φ (Y.X i)).equiv (HomologicalComplex.Hom.isoApp e i).toLinearEquiv fun _ => rfl,
    fun i j y => congr($((e.hom.comm i j).symm).hom (CoefficientChange.one φ _ y)), fun f i y => (CoefficientChange.map_eq_iff ⟨_, e⟩ f _).1 rfl i (CoefficientChange.one φ _ y)⟩

theorem bijective_map {J : Ideal B} (F : N →ₗ[B] P) (inj : ∀ (n : ℕ) v, F v ∈ J ^ n • (⊤ : Submodule B P) → v ∈ J ^ n • (⊤ : Submodule B N))
    (surj : ∀ w, ∃ v, F v - w ∈ J • (⊤ : Submodule B P)) : Bijective (AdicCompletion.map J F) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, AdicCompletion.map_surjective_of_mkQ_comp_surjective
    ((Submodule.mkQ_surjective _).forall.2 fun w => (surj w).imp fun _ => (Submodule.Quotient.eq _).2)⟩
  obtain ⟨v, rfl⟩ := AdicCompletion.mk_surjective J N v
  exact AdicCompletion.ext fun n => (Submodule.Quotient.mk_eq_zero _).2 (inj n (v n) ((Submodule.Quotient.mk_eq_zero _).1 congr($(hv).1 n)))

theorem exists_hat [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] (η : ∀ i, Y.X i →ₛₗ[φ] Y'.X i)
    (d : ∀ i j y, η j ((Y.d i j).hom y) = (Y'.d i j).hom (η i y)) (c : ∀ i, IsAdicComplete (maximalIdeal B) (Y'.X i))
    (bij : ∀ i (F : (tens φ).F.obj (Y.X i) →ₗ[B] Y'.X i), (∀ y, F (CoefficientChange.one φ _ y) = η i y) → Bijective (AdicCompletion.map (maximalIdeal B) F)) :
    ∃ L : Lift φ Y Y', L.C = hat φ ∧ ∀ (f : Y ⟶ Y) (f' : Y' ⟶ Y'), (∀ i y, η i ((f.f i).hom y) = (f'.f i).hom (η i y)) → L.map f = f' := by
  choose F hF using fun i => (isTens_one φ (Y.X i)).lift _ (η i)
  have (i : ℤ) : ∃ E : _ ≃ₗ[B] Y'.X i, ∀ v, AdicCompletion.map (maximalIdeal B) (F i) v = .of _ _ (E v) :=
    ⟨(LinearEquiv.ofBijective ((AdicCompletion.map (maximalIdeal B) (F i)).restrictScalars B) (bij i _ (hF i))).trans
      (AdicCompletion.ofLinearEquiv _ _).symm, fun v => ((AdicCompletion.ofLinearEquiv _ _).apply_symm_apply _).symm⟩
  choose E hE using this
  have nat (i j) (g : Y.X i ⟶ Y.X j) (g' : Y'.X i ⟶ Y'.X j) (e : ∀ y, η j (g.hom y) = g'.hom (η i y)) (v) :
      E j (AdicCompletion.map _ ((tens φ).F.map g).hom v) = g'.hom (E i v) := by
    have : F j ∘ₗ ((tens φ).F.map g).hom = g'.hom ∘ₗ F i := LinearMap.ext_on_range (isTens_one φ _).span fun y =>
      (hF j (g.hom y)).trans ((e y).trans (congrArg g'.hom (hF i y).symm))
    apply AdicCompletion.of_injective (maximalIdeal B)
    rw [← hE, ← AdicCompletion.map_of, ← hE, AdicCompletion.map_comp_apply, AdicCompletion.map_comp_apply, this]
  exact ⟨⟨hat φ, HomologicalComplex.Hom.isoOfComponents (fun i => (E i).toModuleIso) fun i j _ =>
    ModuleCat.hom_ext (LinearMap.ext fun v => (nat i j _ _ (d i j) v).symm)⟩, rfl, fun f f' e => (CoefficientChange.map_eq_iff _ f f').2 fun i => nat i i _ _ (e i)⟩

end ArtinAllFields.Pat.Ex
