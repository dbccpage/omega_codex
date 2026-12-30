import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.GroupChains
noncomputable section
open CategoryTheory MonoidalCategory groupHomology IsLocalRing
namespace ArtinAllFields.Top.InductionDescent₂
open HomotopyCayleyHamilton
variable {Λ Λ' Γ : Type} [CommRing Λ] [CommRing Λ'] [Group Γ]

section
variable {X Y : ChainComplex (ModuleCat.{0} Λ) ℕ} {k : ℕ}
theorem class_eq_zero (z : X.cycles k) (y) (h : X.d (k + 1) k y = X.iCycles k z) : X.homologyπ k z = 0 := by
  obtain rfl : X.toCycles (k + 1) k y = z := (ModuleCat.mono_iff_injective (X.iCycles k)).1 inferInstance (by
    rw [← h, ← ConcreteCategory.comp_apply, X.toCycles_i])
  rw [← ConcreteCategory.comp_apply, X.toCycles_comp_homologyπ]; rfl

theorem d_cycle (z : X.cycles k) : X.d k (k - 1) (X.iCycles k z) = 0 := by rw [← ConcreteCategory.comp_apply, X.iCycles_d]; rfl

theorem homologyMap_of_boundary {φ : X ⟶ Y} (h : ∀ x, X.d k (k - 1) x = 0 → ∃ y, Y.d (k + 1) k y = φ.f k x) :
    HomologicalComplex.homologyMap φ k = 0 := by
  rw [← cancel_epi (X.homologyπ k), HomologicalComplex.homologyπ_naturality, Limits.comp_zero]
  ext z
  obtain ⟨y, hy⟩ := h _ (d_cycle z)
  exact class_eq_zero _ y (hy.trans (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ k) z).symm)

theorem card_homology_le {Y : ChainComplex (ModuleCat.{0} Λ') ℕ} (a : ∀ i, X.X i →+ Y.X i) (b : ∀ i, Y.X i →+ X.X i)
    (ha : ∀ i j x, a j (X.d i j x) = Y.d i j (a i x)) (hb : ∀ i j x, b j (Y.d i j x) = X.d i j (b i x)) (h : ∀ x, b k (a k x) = x) :
    ENat.card (X.homology k) ≤ ENat.card (Y.homology k) := by
  choose s hs using (ModuleCat.epi_iff_surjective (X.homologyπ k)).1 inferInstance
  choose t ht using fun z : X.cycles k => exists_cycle (a k (X.iCycles k z)) (by rw [← ha, d_cycle, map_zero])
  refine ENat.card_le_card_of_injective (f := fun x => Y.homologyπ k (t (s x))) fun x x' e => ?_
  obtain ⟨y, hy⟩ := exists_boundary (t (s x) - t (s x')) (by rw [map_sub]; exact sub_eq_zero.2 e)
  have := class_eq_zero (s x - s x') (b _ y) (by rw [← hb, hy, map_sub, ht, ht, map_sub, h, h, map_sub])
  rwa [map_sub, hs, hs, sub_eq_zero] at this
end

structure AddMap (P : Rep.{0} Λ Γ) (P' : Rep.{0} Λ' Γ) where
  f : P.V →+ P'.V
  eqv : ∀ γ x, f (P.ρ γ x) = P'.ρ γ (f x)

section
variable {P : Rep.{0} Λ Γ} {P' : Rep.{0} Λ' Γ} (a : AddMap P P') (b : AddMap P' P)
def AddMap.ch (i : ℕ) : ((Fin i → Γ) →₀ P.V) →+ (Fin i → Γ) →₀ P'.V := Finsupp.mapRange.addMonoidHom a.f

theorem AddMap.ch_dd_comm (i j x) : a.ch j (dd P.ρ i j x) = dd P'.ρ i j (a.ch i x) := by
  have s (i g x) : a.ch i (.single g x) = .single g (a.f x) := Finsupp.mapRange_single (hf := map_zero _)
  by_cases e : j + 1 = i
  · subst e
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g x => simp only [s, groupBoundary_single, map_add, map_sum, map_zsmul, a.eqv]
  · simp [dd_eq_zero_of_ne _ e]

theorem card_le (h : ∀ x, b.f (a.f x) = x) (k : ℕ) : ENat.card (groupHomology P k) ≤ ENat.card (groupHomology P' k) :=
  card_homology_le (X := inhomogeneousChains P) (Y := inhomogeneousChains P') a.ch b.ch a.ch_dd_comm b.ch_dd_comm fun _ => Finsupp.ext fun _ => h _

theorem map_eq_zero_of {T : P ⟶ P} {T' : P' ⟶ P'} (h : ∀ x, T.hom x = b.f (T'.hom (a.f x))) {k : ℕ}
    (z : (groupHomology.functor Λ' Γ k).map T' = 0) : (groupHomology.functor Λ Γ k).map T = 0 := by
  refine homologyMap_of_boundary (φ := (chainsFunctor Λ Γ).map T) fun (x : (Fin k → Γ) →₀ P.V) (hx : dd P.ρ k (k - 1) x = 0) => ?_
  obtain ⟨y, hy⟩ := boundary_of_homologyMap (φ := (chainsFunctor Λ' Γ).map T') z (a.ch k x)
    ((a.ch_dd_comm k (k - 1) x).symm.trans (by rw [hx]; exact map_zero _))
  have e : b.ch k (cm T' k (a.ch k x)) = cm T k x := Finsupp.ext fun g => (h _).symm
  exact ⟨b.ch _ y, (b.ch_dd_comm (k + 1) k y).symm.trans ((congrArg (b.ch k) (hy.trans (cm_eq T' k _))).trans (e.trans (cm_eq T k x).symm))⟩
end

theorem exists_iso (P Q : Rep.{0} Λ Γ) {M : Type} [AddCommGroup M] [Module Λ M] (φ : TensorProduct Λ P.V M →ₗ[Λ] Q.V)
    (bij : Function.Bijective φ) (h : ∀ γ x m, φ (P.ρ γ x ⊗ₜ m) = Q.ρ γ (φ (x ⊗ₜ m))) :
    ∃ e : P ⊗ Rep.trivial Λ Γ M ≅ Q, (∀ z : TensorProduct Λ P.V M, e.hom.hom z = φ z) ∧ ∀ (T : P ⟶ P) (T' : Q ⟶ Q),
      (∀ x m, φ (T.hom x ⊗ₜ m) = T'.hom (φ (x ⊗ₜ m))) → (T ▷ Rep.trivial Λ Γ M) ≫ e.hom = e.hom ≫ T' :=
  ⟨Rep.mkIso (ρ := (P ⊗ Rep.trivial Λ Γ M).ρ) (σ := Q.ρ) (.mk (.ofBijective φ bij) fun γ => TensorProduct.ext' (h γ)), fun _ => rfl,
    fun _ _ h => Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' h))⟩

variable {R O : Type} [CommRing R] [CommRing O] {r : R →+* O}

theorem exists_dual [IsDomain R] [IsDomain O] [Algebra R O] [FaithfulSMul R O] [Module.Finite R O] {x : O} (hx : x ≠ 0) :
    ∃ f : O →ₗ[R] R, f x ≠ 0 := by
  let _ := FractionRing.liftAlgebra R (FractionRing O)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (FractionRing R) (x := algebraMap O (FractionRing O) x) (by simpa using hx)
  let g : O →ₗ[R] FractionRing R := f.restrictScalars R ∘ₗ (IsScalarTower.toAlgHom R O (FractionRing O)).toLinearMap
  obtain ⟨a, ha, h⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R) (Submodule.fg_range g)
  choose ℓ hℓ using fun y => RingHom.mem_rangeS.1 (h (g y) ⟨y, rfl⟩)
  have inj := IsFractionRing.injective R (FractionRing R)
  refine ⟨⟨⟨ℓ, fun y z => inj (by simp only [hℓ, map_add, smul_add])⟩, fun b y => inj ?_⟩, fun (e : ℓ x = 0) => ?_⟩
  · simp only [hℓ, map_smul, RingHom.id_apply, smul_eq_mul, map_mul]
    rw [← Algebra.smul_def, smul_comm]
  · exact smul_ne_zero (nonZeroDivisors.ne_zero ha) hf ((hℓ x).symm.trans (by rw [e, map_zero]))

structure IsForm (r : R →+* O) (ℓ : O → R) : Prop where
  add : ∀ a b, r (ℓ (a + b)) = r (ℓ a + ℓ b)
  mul : ∀ a b, r (ℓ (r a * b)) = r (a * ℓ b)

theorem exists_form [IsDomain O] (fin : r.Finite) {x : O} (hx : x ≠ 0) : ∃ ℓ, IsForm r ℓ ∧ r (ℓ x) ≠ 0 := by
  have : Module.Finite r.range O := RingHom.finite_algebraMap.1 (RingHom.Finite.of_comp_finite (f := r.rangeRestrict) fin)
  obtain ⟨f, hf⟩ := exists_dual (R := r.range) hx
  choose ℓ hℓ using fun y => RingHom.mem_range.1 (f y).2
  refine ⟨ℓ, ⟨by simp [hℓ], fun a b => ?_⟩, by simpa [hℓ] using hf⟩
  rw [map_mul, hℓ, hℓ]
  exact congrArg Subtype.val (f.map_smul (r.rangeRestrict a) b)

theorem IsForm.exists_module {ℓ : O → R} (hℓ : IsForm r ℓ) (fin : r.Finite) (π : R →+* Λ) (M : Type) [AddCommGroup M] [Module Λ M]
    [Finite M] (hM : ∀ a ∈ (RingHom.ker r).map π, ∀ m : M, a • m = 0) :
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module O M') (_ : Finite M') (α : M →+ M') (β : M' →+ M),
      (∀ a m, α (π a • m) = r a • α m) ∧ (∀ a m, β (r a • m) = π a • β m) ∧ ∀ o m, β (o • α m) = π (ℓ o) • m := by
  let _ := r.toAlgebra
  let _ : Module R M := .compHom M π
  have : Module.Finite R O := fin
  have eq {a b : R} (h : r a = r b) (m : M) : a • m = b • m := by
    rw [← sub_eq_zero, ← sub_smul]
    exact hM _ (Ideal.mem_map_of_mem π ((RingHom.sub_mem_ker_iff r).2 h)) m
  let β : TensorProduct R O M →ₗ[R] M := TensorProduct.lift (LinearMap.mk₂ R (fun o m => ℓ o • m)
    (fun a b m => (eq (hℓ.add a b) m).trans (add_smul _ _ _)) (fun a b m => (eq (hℓ.mul a b) m).trans (mul_smul _ _ _))
    (fun _ _ _ => smul_add _ _ _) fun _ _ _ => smul_comm _ _ _)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' R O
  have : Finite (TensorProduct R (Fin n → R) M) :=
    .of_equiv _ ((TensorProduct.comm R _ M).trans (TensorProduct.piScalarRight R R M (Fin n))).symm.toEquiv
  refine ⟨TensorProduct R O M, inferInstance, inferInstance, .of_surjective _ (LinearMap.rTensor_surjective M hs),
    (TensorProduct.mk R O M 1).toAddMonoidHom, β.toAddMonoidHom,
    fun a m => ((TensorProduct.mk R O M 1).map_smul a m).trans (algebraMap_smul O a _).symm,
    fun a m => (congrArg β (algebraMap_smul O a m)).trans (β.map_smul a m), fun o m => ?_⟩
  exact congrArg (fun o => ℓ o • m) (mul_one o)

theorem exists_residue [IsLocalRing O] [IsLocalRing Λ] (fin : r.Finite) {π : R →+* Λ} (surj : Function.Surjective π)
    (top : (RingHom.ker r).map π ≠ ⊤) : ∃ (α : ResidueField Λ →+ ResidueField O) (β : ResidueField O →+ ResidueField Λ),
      (∀ a m, α (π a • m) = r a • α m) ∧ (∀ a m, β (r a • m) = π a • β m) ∧ ∀ m, β (α m) = m := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ResidueField Λ →+* ResidueField O, ∀ a, σ (residue Λ (π a)) = residue O (r a) := by
    let _ := r.toAlgebra
    have : Module.Finite R O := fin
    have s : Function.Surjective ((residue Λ).comp π) := residue_surjective.comp surj
    have := RingHom.ker_isMaximal_of_surjective _ s
    obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O) (RingHom.ker ((residue Λ).comp π))
      fun a ha => (residue_eq_zero_iff _).2 (le_maximalIdeal top (Ideal.mem_map_of_mem π ha))
    exact ⟨RingHom.liftOfSurjective _ s ⟨(residue O).comp r, fun a ha => (residue_eq_zero_iff _).2 (le_maximalIdeal hQ.ne_top (e.ge ha))⟩,
      fun a => RingHom.liftOfRightInverse_comp_apply ((residue Λ).comp π) _ _ _ a⟩
  let _ := σ.toAlgebra
  obtain ⟨β, hβ⟩ := (Algebra.linearMap (ResidueField Λ) (ResidueField O)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 σ.injective)
  refine ⟨σ.toAddMonoidHom, β.toAddMonoidHom, fun a m => ?_, fun a m => ?_, LinearMap.congr_fun hβ⟩ <;>
    simp only [Algebra.smul_def, ResidueField.algebraMap_eq, ← hσ]
  · exact map_mul σ _ _
  · exact β.map_smul _ _
end ArtinAllFields.Top.InductionDescent₂
