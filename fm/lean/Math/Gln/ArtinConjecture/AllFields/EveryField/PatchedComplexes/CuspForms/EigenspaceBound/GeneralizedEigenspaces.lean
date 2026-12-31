import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Defs
noncomputable section
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.EigenspaceBound
open Module
variable {T : Type} [CommRing T] [Algebra ℂ T]
section
variable {M X Y : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (o : T →ₐ[ℂ] Module.End ℂ M) (θ : T →ₐ[ℂ] ℂ)

theorem rank_le [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] (f : X →ₗ[ℂ] M) (g : M →ₗ[ℂ] Y) (ex : ∀ y, g y = 0 → ∃ x, f x = y) :
    FiniteDimensional ℂ M ∧ finrank ℂ M ≤ finrank ℂ X + finrank ℂ Y := by
  have le : LinearMap.ker g ≤ LinearMap.range f := ex
  have := Submodule.finiteDimensional_of_le le
  have := Module.Finite.equiv g.quotKerEquivRange.symm
  have fin : FiniteDimensional ℂ M := Module.Finite.of_submodule_quotient (LinearMap.ker g)
  refine ⟨fin, ?_⟩
  rw [← g.finrank_range_add_finrank_ker, add_comm]
  exact add_le_add ((Submodule.finrank_mono le).trans f.finrank_range_le) (Submodule.finrank_le _)

def eig : Submodule ℂ M := ⨅ t, (o t).maxGenEigenspace (θ t)

theorem mem_gen {x t c} : x ∈ (o t).maxGenEigenspace c ↔ ∃ n : ℕ, o ((t - algebraMap ℂ T c) ^ n) x = 0 := by
  simp only [Module.End.mem_maxGenEigenspace, map_pow, map_sub, AlgHom.commutes]
  rw [Algebra.algebraMap_eq_smul_one]

theorem mem_eig {x} : x ∈ eig o θ ↔ ∀ t, θ t = 0 → ∃ n : ℕ, o (t ^ n) x = 0 := by
  simp only [eig, Submodule.mem_iInf, mem_gen]
  exact ⟨fun h t z => by simpa only [z, map_zero, sub_zero] using h t, fun h t => h _ (by simp)⟩

theorem edim_X_eq_edim_eval {ι : Type} (o : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M) (c : ι → ℂ) :
    genEigenspaceDim (fun i => o (.X i)) c = genEigenspaceDim o (MvPolynomial.eval c) := by
  refine congrArg (fun p : Submodule ℂ M => finrank ℂ p) (Submodule.ext fun x => ?_)
  simp only [Submodule.mem_iInf, mem_gen]
  refine ⟨fun h t => ?_, fun h i => by simpa only [MvPolynomial.eval_X] using h (.X i)⟩
  let _ := Module.compHom M o.toRingHom
  obtain ⟨J, hJ⟩ : ∃ J : Ideal (MvPolynomial ι ℂ), ∀ t, t ∈ J ↔ ∃ n : ℕ, o (t ^ n) x = 0 :=
    ⟨(Ideal.torsionOf (MvPolynomial ι ℂ) M x).radical, fun _ => Iff.rfl⟩
  have : Ideal.Quotient.mk J = (Ideal.Quotient.mk J).comp (MvPolynomial.C.comp (MvPolynomial.eval c)) :=
    MvPolynomial.ringHom_ext (by simp) fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval_X]; exact Ideal.Quotient.eq.2 ((hJ _).2 (h i))
  exact (hJ _).1 (Ideal.Quotient.eq.1 (RingHom.congr_fun this t))

theorem edim_comp_of_surjective {ι κ : Type} (o : ι → Module.End ℂ M) (c : ι → ℂ) {σ : κ → ι} (s : Function.Surjective σ) :
    genEigenspaceDim (o ∘ σ) (c ∘ σ) = genEigenspaceDim o c :=
  congrArg (fun p : Submodule ℂ M => finrank ℂ p) (s.iInf_comp fun a => (o a).maxGenEigenspace (c a))

def Cut (e : T) : Prop := θ e ≠ 0 ∧ ∀ t, θ t = 0 → ∃ n : ℕ, o (t ^ n * e) = 0

theorem exists_cut [FiniteDimensional ℂ M] : ∃ e, Cut o θ e := by
  obtain ⟨e, he, mn⟩ := exists_minimalFor_of_wellFoundedLT (fun e => θ e ≠ 0) (fun e => LinearMap.range (o e)) ⟨1, by simp⟩
  refine ⟨e, he, fun t ht => ?_⟩
  obtain ⟨g, hg, nd⟩ := (LinearMap.charpoly (o t)).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (LinearMap.charpoly_monic _).ne_zero 0
  generalize Polynomial.rootMultiplicity 0 (LinearMap.charpoly (o t)) = n at hg
  have z := LinearMap.aeval_self_charpoly (o t)
  rw [hg, Polynomial.aeval_algHom_apply, Polynomial.C_0, sub_zero, Polynomial.aeval_mul, Polynomial.aeval_X_pow] at z
  have ne : θ (Polynomial.aeval t g) ≠ 0 := by
    rw [← Polynomial.aeval_algHom_apply, ht, Polynomial.coe_aeval_eq_eval]; exact fun h => nd (Polynomial.dvd_iff_isRoot.2 h)
  have le : LinearMap.range (o (Polynomial.aeval t g * e)) ≤ LinearMap.range (o e) := by
    rw [mul_comm, map_mul]; exact LinearMap.range_comp_le_range _ _
  refine ⟨n, LinearMap.ext fun x => ?_⟩
  obtain ⟨y, hy⟩ := mn ((map_mul θ _ _).trans_ne (mul_ne_zero ne he)) le ⟨x, rfl⟩
  rw [map_mul, Module.End.mul_apply, ← hy, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, map_mul, z]; rfl

variable {o θ} in
theorem Cut.eq {e} (h : Cut o θ e) : eig o θ = LinearMap.range (o e) := by
  ext x
  rw [mem_eig]
  constructor
  · intro m
    obtain ⟨n, hn⟩ := m (1 - e * algebraMap ℂ T (θ e)⁻¹) (by simp [h.1])
    obtain ⟨c, hc⟩ := one_sub_dvd_one_sub_pow (1 - e * algebraMap ℂ T (θ e)⁻¹) n
    rw [sub_sub_cancel, mul_assoc] at hc
    refine ⟨o (algebraMap ℂ T (θ e)⁻¹ * c) x, ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, ← hc, map_sub, LinearMap.sub_apply, hn]; simp
  · rintro ⟨y, rfl⟩ t ht
    exact (h.2 t ht).imp fun n hn => by rw [← Module.End.mul_apply, ← map_mul, hn]; rfl

theorem dual_ext {x y : X} (Φ : M ≃ₗ[ℂ] Module.Dual ℂ X) (h : ∀ m, Φ m x = Φ m y) : x = y :=
  Module.eval_apply_injective ℂ (LinearMap.ext (Φ.surjective.forall.2 h))

theorem edim_eq_of_dual [FiniteDimensional ℂ M] (p : T →ₐ[ℂ] Module.End ℂ X) (Φ : M ≃ₗ[ℂ] Module.Dual ℂ X) (h : ∀ t m x, Φ m (p t x) = Φ (o t m) x) :
    genEigenspaceDim p θ = genEigenspaceDim o θ := by
  obtain ⟨e, c⟩ := exists_cut o θ
  have c' : Cut p θ e := ⟨c.1, fun t z => (c.2 t z).imp fun n hn => LinearMap.ext fun x => dual_ext Φ fun m => by rw [h, hn]; simp⟩
  have : LinearMap.dualMap (p e) ∘ₗ Φ.toLinearMap = Φ.toLinearMap ∘ₗ o e := LinearMap.ext₂ (h e)
  change finrank ℂ (eig p θ) = finrank ℂ (eig o θ)
  rw [c.eq, c'.eq, ← Φ.finrank_map_eq, ← LinearMap.range_comp, ← this, LinearEquiv.range_comp]
  exact (LinearMap.finrank_range_dualMap_eq_finrank_range _).symm

theorem edim_X_eq_of_dual [FiniteDimensional ℂ M] {ι : Type} (p : MvPolynomial ι ℂ → Module.End ℂ X) (c : ι → ℂ) (σ : T →ₐ[ℂ] MvPolynomial ι ℂ)
    (s : Function.Surjective σ) (hθ : ∀ t, MvPolynomial.eval c (σ t) = θ t) (Φ : M ≃ₗ[ℂ] Module.Dual ℂ X)
    (h : ∀ t m x, Φ m (p (σ t) x) = Φ (o t m) x) : genEigenspaceDim (fun i => p (.X i)) c = genEigenspaceDim o θ := by
  have ex {f g : Module.End ℂ X} (e : ∀ m x, Φ m (f x) = Φ m (g x)) : f = g := LinearMap.ext fun x => dual_ext Φ (e · x)
  let P : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ X :=
    { toFun := p
      map_one' := ex fun m x => by simpa using h 1 m x
      map_zero' := ex fun m x => by simpa using h 0 m x
      map_mul' := s.forall₂.2 fun a b => ex fun m x => by rw [mul_comm, ← map_mul, h]; simp [h]
      map_add' := s.forall₂.2 fun a b => ex fun m x => by simpa [h] using h (a + b) m x
      commutes' := fun a => ex fun m x => by simpa using h (algebraMap ℂ T a) m x }
  refine (edim_X_eq_edim_eval P c).trans ((edim_comp_of_surjective _ _ s).symm.trans (Eq.trans ?_ (edim_eq_of_dual o θ (P.comp σ) Φ h)))
  exact congrArg (genEigenspaceDim (p ∘ σ)) (funext hθ)
end

open ModuleCat.Algebra
variable (θ : T →ₐ[ℂ] ℂ) {A B C : ModuleCat.{0} T} (f : A →ₗ[T] B) (g : B →ₗ[T] C)

variable (A) in
abbrev act : T →ₐ[ℂ] Module.End ℂ A := Algebra.lsmul ℂ ℂ A

variable (A) in
def IsKilledOffCharacter : Prop := ∃ t, θ t ≠ 0 ∧ ∀ x : A, t • x = 0

def eigMap : eig (act A) θ →ₗ[ℂ] eig (act B) θ := (f.restrictScalars ℂ).restrict fun x m =>
  (mem_eig _ _).2 fun t z => ((mem_eig _ _).1 m t z).imp fun n (hn : t ^ n • x = 0) => show t ^ n • f x = 0 by rw [← map_smul, hn, map_zero]

theorem of_inj (_ : FiniteDimensional ℂ B) (i : Function.Injective f) : FiniteDimensional ℂ A ∧ characterEigenspaceDim A θ ≤ characterEigenspaceDim B θ :=
  ⟨.of_injective (f.restrictScalars ℂ) i, LinearMap.finrank_le_finrank_of_injective (f := eigMap θ f) fun _ _ h => Subtype.ext (i (congrArg Subtype.val h))⟩

theorem of_exact (_ : FiniteDimensional ℂ A) (_ : FiniteDimensional ℂ C) (ex : ∀ y, g y = 0 → ∃ x, f x = y) :
    FiniteDimensional ℂ B ∧ characterEigenspaceDim B θ ≤ characterEigenspaceDim A θ + characterEigenspaceDim C θ := by
  refine ⟨(rank_le (f.restrictScalars ℂ) (g.restrictScalars ℂ) ex).1, (rank_le (eigMap θ f) (eigMap θ g) ?_).2⟩
  rintro ⟨y, m⟩ z
  obtain ⟨x, rfl⟩ := ex y (congrArg Subtype.val z)
  obtain ⟨e, h⟩ := exists_cut (act A) θ
  obtain ⟨n, hn⟩ := (mem_eig _ _).1 m (1 - e * algebraMap ℂ T (θ e)⁻¹) (by simp [h.1])
  obtain ⟨c, hc⟩ := one_sub_dvd_one_sub_pow (1 - e * algebraMap ℂ T (θ e)⁻¹) n
  rw [sub_sub_cancel, mul_assoc] at hc
  refine ⟨⟨e • (algebraMap ℂ T (θ e)⁻¹ * c) • x, h.eq.ge ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
  change f (e • _) = f x
  rw [smul_smul, ← hc, map_smul, sub_smul, one_smul, sub_eq_self]; exact hn

variable {θ}
theorem IsKilledOffCharacter.inj (h : IsKilledOffCharacter θ B) (i : Function.Injective f) : IsKilledOffCharacter θ A := h.imp fun t h => ⟨h.1, fun x => i (by rw [map_smul, h.2, map_zero])⟩

theorem IsKilledOffCharacter.exact (a : IsKilledOffCharacter θ A) (c : IsKilledOffCharacter θ C) (ex : ∀ y, g y = 0 → ∃ x, f x = y) : IsKilledOffCharacter θ B := by
  obtain ⟨s, hs, a⟩ := a
  obtain ⟨t, ht, c⟩ := c
  refine ⟨s * t, by simp [hs, ht], fun y => ?_⟩
  obtain ⟨x, hx⟩ := ex (t • y) (by rw [map_smul, c])
  rw [mul_smul, ← hx, ← map_smul, a, map_zero]

theorem IsKilledOffCharacter.back (a : IsKilledOffCharacter θ A) (_ : FiniteDimensional ℂ B) {u} (z : θ u = 0) (ex : ∀ y, u • y = 0 → ∃ x, f x = y) : IsKilledOffCharacter θ B := by
  obtain ⟨s, hs, a⟩ := a
  obtain ⟨e, he, h⟩ := exists_cut (act B) θ
  have key (n : ℕ) : ∀ y : B, u ^ n • y = 0 → s ^ n • y = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      obtain ⟨x, hx⟩ := ex (u ^ n • y) (by rwa [smul_smul, ← pow_succ'])
      rw [pow_succ, mul_smul]
      exact ih _ (by rw [smul_comm, ← hx, ← map_smul, a, map_zero])
  obtain ⟨n, hn⟩ := h u z
  exact ⟨s ^ n * e, by simp [hs, he], fun y => (mul_smul _ _ _).trans (key n _ ((mul_smul _ _ _).symm.trans (LinearMap.congr_fun hn y)))⟩

variable (θ) in
structure Step (n : ℕ) (H H' : ℕ → ModuleCat.{0} T) : Prop where
  dead : (∀ k, IsKilledOffCharacter θ (H k)) → ∀ k, IsKilledOffCharacter θ (H' k)
  le : (∀ k, FiniteDimensional ℂ (H k)) → ∀ k, FiniteDimensional ℂ (H' k) ∧ characterEigenspaceDim (H' k) θ ≤ ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k, n.choose j.1 * characterEigenspaceDim (H j.2) θ
  back : (∀ k, FiniteDimensional ℂ (H k)) → ∀ k, IsKilledOffCharacter θ (H' k) → IsKilledOffCharacter θ (H k)

theorem dead_iff_characterEigenspaceDim_eq_zero (_ : FiniteDimensional ℂ A) : IsKilledOffCharacter θ A ↔ characterEigenspaceDim A θ = 0 := by
  refine Iff.trans ?_ (Submodule.finrank_eq_zero (S := eig (act A) θ)).symm
  refine ⟨fun ⟨e, he, h⟩ => ?_, fun h => ?_⟩
  · have z : act A e = 0 := LinearMap.ext h
    have c : Cut (act A) θ e := ⟨he, fun t _ => ⟨0, by rw [map_mul, z, mul_zero]⟩⟩
    rw [c.eq, z, LinearMap.range_zero]
  · obtain ⟨e, c⟩ := exists_cut (act A) θ
    exact ⟨e, c.1, LinearMap.congr_fun (LinearMap.range_eq_bot.1 (c.eq.symm.trans h))⟩

variable {n : ℕ} {H H₁ H₂ : ℕ → ModuleCat.{0} T}

theorem Step.ne (h : Step θ n H H₁) (fin : ∀ k, FiniteDimensional ℂ (H k)) {k} (ne : characterEigenspaceDim (H k) θ ≠ 0) : characterEigenspaceDim (H₁ k) θ ≠ 0 :=
  fun z => ne ((dead_iff_characterEigenspaceDim_eq_zero (fin k)).1 (h.back fin k ((dead_iff_characterEigenspaceDim_eq_zero (h.le fin k).1).2 z)))

theorem Step.refl : Step θ 0 H H :=
  ⟨id, fun fin k => ⟨fin k, by cases k <;> simp [Finset.Nat.sum_antidiagonal_succ]⟩, fun _ _ => id⟩

theorem Step.sub (h : Step θ n H H₁) (f : ∀ k, H₂ k →ₗ[T] H₁ k) (i : ∀ k, Function.Injective (f k)) {e} (he : θ e ≠ 0)
    (s : ∀ k (y : H₁ k), ∃ x, f k x = e • y) : Step θ n H H₂ := by
  refine ⟨fun d k => (h.dead d k).inj _ (i k), fun fin k => (of_inj θ _ (h.le fin k).1 (i k)).imp_right (·.trans (h.le fin k).2),
    fun fin k ⟨t, ht, z⟩ => h.back fin k ⟨t * e, by simp [ht, he], fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := s k y
  rw [mul_smul, ← hx, ← map_smul, z, map_zero]

theorem Step.succ (h : Step θ n H H₁) (f : ∀ k, H₂ k →ₗ[T] H₁ k) (i : Function.Injective (f 0)) (δ : ∀ k, H₁ k →ₗ[T] H₂ (k + 1))
    (ex : ∀ k y, f (k + 1) y = 0 → ∃ x, δ k x = y) {u} (z : θ u = 0) (s : ∀ k (y : H₁ k), u • y = 0 → ∃ x, f k x = y) : Step θ (n + 1) H H₂ := by
  refine ⟨fun d k => ?_, fun fin k => ?_, fun fin k d => h.back fin k (d.back _ (h.le fin k).1 z (s k))⟩ <;> rcases k with _ | k
  · exact (h.dead d 0).inj _ i
  · exact (h.dead d k).exact _ _ (h.dead d _) (ex k)
  · exact (of_inj θ _ (h.le fin 0).1 i).imp_right (·.trans (by simpa using (h.le fin 0).2))
  · refine (of_exact θ _ _ (h.le fin k).1 (h.le fin _).1 (ex k)).imp_right fun l => l.trans ((add_le_add (h.le fin k).2 (h.le fin _).2).trans ?_)
    simp only [Finset.Nat.sum_antidiagonal_succ, Nat.choose_zero_right, Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib]
    omega

end ArtinAllFields.EF.Sh.PatchedCuspForms.EigenspaceBound
