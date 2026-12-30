import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.AugmentationDecomposition
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.AugmentationDecomposition
namespace PadicSections.G.IntegralLogarithm
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O} {Γ T : Type} [Group Γ] [Ring T] [Algebra O T]
theorem algebraMap_injective_of_unramified (h : IsUnramifiedWithFrobenius l O si) : Function.Injective (algebraMap ℤ_[l] O) := by
  obtain ⟨_, _, _, _⟩ := h
  exact FaithfulSMul.algebraMap_injective _ _
theorem natCast_ne_zero_of_unramified (h : IsUnramifiedWithFrobenius l O si) : (l : O) ≠ 0 := by
  intro e
  have : ((l : ℕ) : ℤ_[l]) = 0 := algebraMap_injective_of_unramified h (by simpa using e)
  exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast this)
theorem tr_pow (h : IsUnramifiedWithFrobenius l O si) : ∃ (e : ℕ) (b : O), Algebra.trace ℤ_[l] O b = (l : ℤ_[l]) ^ e := by
  obtain ⟨_, _, _, _⟩ := h
  have h0 : ((Module.finrank ℤ_[l] O : ℕ) : ℤ_[l]) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  refine ⟨PadicInt.valuation ((Module.finrank ℤ_[l] O : ℕ) : ℤ_[l]), algebraMap _ _ ((PadicInt.unitCoeff h0)⁻¹).1, ?_⟩
  rw [Algebra.trace_algebraMap, nsmul_eq_mul]
  conv_lhs => enter [1]; rw [PadicInt.unitCoeff_spec h0]
  rw [mul_right_comm, Units.mul_inv, one_mul]
theorem trace_frobenius_eq₂ (h : IsUnramifiedWithFrobenius l O si) (a : O) : Algebra.trace ℤ_[l] O (si a) = Algebra.trace ℤ_[l] O a :=
  Algebra.trace_eq_of_algEquiv (⟨si.toEquiv, si.map_mul, si.map_add, h.2.2.2.2.1⟩ : O ≃ₐ[ℤ_[l]] O) a
variable (O) in
def dn (χ : Γ →* Multiplicative ℤ_[l]) : Γ →* TrivSqZeroExt O O where
  toFun g := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (algebraMap ℤ_[l] O (χ g).toAdd)
  map_one' := by simp
  map_mul' a b := by ext <;> simp [add_comm, add_smul, Algebra.algebraMap_eq_smul_one]
theorem lam (h : IsUnramifiedWithFrobenius l O si) {m : Γ →* Tˣ} {n : ℕ} (hT : IsTruncatedGroupRing O m n) (χ : Γ →* Multiplicative ℤ_[l]) :
    ∃ L : T →ₗ[O] O, (∀ g, L (m g) = algebraMap ℤ_[l] O (χ g).toAdd) ∧ (∀ z ∈ AugmentationPower O m 2, L z = 0) ∧ (∀ z ∈ CommutatorSubmodule O T, L z = 0) ∧
      ∀ j u a, mp O m u - 1 ∈ AugmentationPower O m 1 → IsFrobeniusPowerQuotient O si l j u a → Algebra.trace ℤ_[l] O (L (mp O m a)) = 0 := by
  let m' := (dn O χ).toHomUnits
  have h1 : ∀ z ∈ AugmentationPower O m' 1, z.fst = 0 := by
    have : AugmentationPower O m' 1 ≤ LinearMap.ker (TrivSqZeroExt.fstHom O O O).toLinearMap := by
      rw [AugmentationPower, pow_one, Submodule.span_le]; rintro _ ⟨g, rfl⟩; simp [m', dn]
    exact fun z hz => this hz
  have h2 : AugmentationPower O m' 2 = ⊥ := by
    rw [AugmentationPower, pow_one] at h1
    rw [AugmentationPower, pow_two, eq_bot_iff, Submodule.mul_le]
    intro a ha b hb
    rw [Submodule.mem_bot]
    ext <;> simp [h1 a ha, h1 b hb]
  obtain ⟨f, hf⟩ := factor hT m' (ik_eq_bot_of_le h2 hT.1)
  refine ⟨(TrivSqZeroExt.sndHom O O).comp f.toLinearMap, fun g => by simp [hf, m', dn, Algebra.algebraMap_eq_smul_one], fun z hz => ?_, fun z hz => ?_, ?_⟩
  · have : f z ∈ AugmentationPower O m' 2 := by rw [← map_augmentationPower f hf]; exact ⟨z, hz, rfl⟩
    rw [h2, Submodule.mem_bot] at this
    simp [this]
  · simp [Cm_comm (Cm_map f hz)]
  intro j u a hu ha
  have h3 : (monoidAlgebraLiftUnits O m' u).fst = 1 := by
    have : f (mp O m u - 1) ∈ AugmentationPower O m' 1 := by rw [← map_augmentationPower f hf]; exact ⟨_, hu, rfl⟩
    have := h1 _ this
    rw [map_sub, mp_eq, algHom_monoidAlgebraLiftUnits f hf, map_one] at this
    simpa [sub_eq_zero] using this
  have h4 : ∀ v, (monoidAlgebraLiftUnits O m' (MonoidAlgebraFrobeniusPower O si l v)).snd = l * si (monoidAlgebraLiftUnits O m' v).snd := by
    intro v
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebraFrobeniusPower]
    | add a b ha hb => simp only [groupRingFrobenius_add, map_add, TrivSqZeroExt.snd_add, ha, hb, mul_add]
    | single g c =>
      rw [groupRingFrobenius_single, monoidAlgebraLiftUnits_single, monoidAlgebraLiftUnits_single]
      simp only [m', MonoidHom.coe_toHomUnits, dn, MonoidHom.coe_mk, OneHom.coe_mk]
      simp
      rw [Algebra.smul_def (χ g).toAdd c, map_mul, h.2.2.2.2.1]; ring
  have h5 := congrArg TrivSqZeroExt.snd (Cm_comm (Cm_map (monoidAlgebraLiftUnits O m') ha))
  rw [map_sub, map_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_sub, h4, map_pow, map_pow, map_smul,
    TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_pow, h3] at h5
  have h6 : (monoidAlgebraLiftUnits O m' a).snd = (monoidAlgebraLiftUnits O m' u).snd - si (monoidAlgebraLiftUnits O m' u).snd := by
    have := h.1
    apply mul_left_cancel₀ (pow_ne_zero (j + 1) (natCast_ne_zero_of_unramified h))
    simp at h5
    linear_combination -h5
  have h7 : f (mp O m a) = monoidAlgebraLiftUnits O m' a := by rw [mp_eq, algHom_monoidAlgebraLiftUnits f hf]
  simp [h7, h6, trace_frobenius_eq₂ h]
theorem gam_phi (hN : UnramifiedGroupAlgebraFact) (h : IsUnramifiedWithFrobenius l O si) {m : Γ →* Tˣ} {n : ℕ} (hT : IsTruncatedGroupRing O m n) {γ : T → T ⧸ CommutatorSubmodule O T} (hγ : Gam O si l m γ)
    (φ : Γ →* Γ) (f : T →ₐ[O] T) (hf : ∀ g, f (m g) = m (φ g)) (c : ℕ) {v y : T} (hv : v - 1 ∈ AugmentationPower O m 1)
    (hy : γ v = (CommutatorSubmodule O T).mkQ y) : f v - 1 ∈ AugmentationPower O m 1 ∧ ∃ z, γ (f v) - (CommutatorSubmodule O T).mkQ (f y) = (l : O) ^ c • z := by
  have h0 : f v - 1 ∈ AugmentationPower O m 1 := by
    apply ik_comp_hom_le m φ
    rw [← map_augmentationPower f hf]; exact ⟨_, hv, by simp⟩
  refine ⟨h0, ?_⟩
  obtain ⟨j, hj⟩ := hγ c
  obtain ⟨u, rfl⟩ := hT.2.2.1 v
  obtain ⟨a, ha⟩ := hN l O si h Γ j u
  have e : ∀ w, mp O m (MonoidAlgebra.mapDomainAlgHom O O φ w) = f (mp O m w) := fun w => by
    rw [mp_eq, mp_eq, monoidAlgebraLiftUnits_mapDomain, algHom_monoidAlgebraLiftUnits (m' := m.comp φ) f hf]
  obtain ⟨z, hz⟩ := hj j le_rfl u a hv ha
  obtain ⟨z', hz'⟩ := hj j le_rfl _ _ (by rw [e]; exact h0) (Am_push si l j φ ha)
  rw [e, e] at hz'
  obtain ⟨z, rfl⟩ := (CommutatorSubmodule O T).mkQ_surjective z
  rw [hy, ← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hz
  have h2 : (CommutatorSubmodule O T).mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Cm_map f hz)
  simp only [map_sub, map_smul] at h2
  refine ⟨z' - (CommutatorSubmodule O T).mkQ (f z), ?_⟩
  rw [smul_sub, ← hz', ← sub_eq_zero.1 h2]; abel
end PadicSections.G.IntegralLogarithm
