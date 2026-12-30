import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Covers.Admissible

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G : Type} [Fintype G] {n : ℕ} {A B K : Type} [CommRing A] [CommRing B] [Field K]

namespace Covers

open TensorProduct in
theorem exists_smul_mem {M : Type} [AddCommGroup M] [Module A M] (t : A →+* K) (N : Submodule A M)
    [Module.Finite A (M ⧸ N)] (h : ∀ l : M →ₛₗ[t] K, (∀ y ∈ N, l y = 0) → ∀ y, l y = 0) :
    ∃ a, t a ≠ 0 ∧ ∀ y, a • y ∈ N := by
  by_contra hc
  let p : PrimeSpectrum A := ⟨RingHom.ker t, RingHom.ker_isPrime t⟩
  have := p.isPrime
  have := (Module.mem_support_iff_nontrivial_residueField_tensorProduct (M := M ⧸ N) p).1
    (Module.mem_support_iff_of_finite.2 fun a ha => of_not_not fun h0 => hc ⟨a, h0, fun y =>
      (Submodule.Quotient.mk_eq_zero N).1 (Module.mem_annihilator.1 ha (N.mkQ y))⟩)
  obtain ⟨z, hz⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[A] (M ⧸ N))
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero p.asIdeal.ResidueField hz
  let ι := Ideal.ResidueField.lift p.asIdeal t le_rfl fun a ha => Ne.isUnit ha
  have hι (a) : ι (algebraMap A _ a) = t a := Ideal.ResidueField.lift_algebraMap ..
  have := h ⟨⟨fun y => ι (l (1 ⊗ₜ N.mkQ y)), by simp [tmul_add]⟩, by simp [Algebra.smul_def, hι]⟩
    fun y hy => by simp [(Submodule.Quotient.mk_eq_zero N).2 hy]
  obtain rfl : l = 0 := by ext y; simpa using this y
  exact hl rfl

variable {φ : A →+* B} {S T : Submodule A (Series G n A)}

variable (φ S) in
def orthogonal : Submodule B (Series G n B) where
  carrier := {f | ∀ s ∈ S, residue (f * Series.map φ s) = 0}
  zero_mem' := by simp
  add_mem' hf hh s hs := by simp [add_mul, hf s hs, hh s hs]
  smul_mem' a f hf s hs := by simp [hf s hs]

theorem mem_orthogonal {f : Series G n B} :
    f ∈ orthogonal φ S ↔ S ≤ LinearMap.ker ((residue ∘ₗ LinearMap.mulLeft B f).comp (Series.mapₛₗ φ)) := .rfl

theorem orthogonal_sup : orthogonal φ (S ⊔ T) = orthogonal φ S ⊓ orthogonal φ T := by
  ext; simp only [Submodule.mem_inf, mem_orthogonal, sup_le_iff]

theorem orthogonal_degreeLE {l m : ℤ} (h : l + m = -2) :
    orthogonal φ (degreeLE G n A l) = degreeLE G n B m :=
  le_antisymm (fun f hf i j hj => by
    simpa [residue_mul_monomialAt] using hf _ (monomialAt_mem_degreeLE i (j := 1 - j) (by omega)))
    fun _ hf _ hs => residue_mul_eq_zero hf (map_mem_degreeLE φ hs) (by omega)

theorem orthogonal_eq_bot {a : A} (h : ∀ f, a • f ∈ S) (ha : IsUnit (φ a)) : orthogonal φ S = ⊥ :=
  eq_bot_iff.2 fun f hf => Series.ext fun i j => by
    simpa [residue_mul_monomialAt, ha.mul_right_eq_zero] using hf _ (h (monomialAt i (1 - j)))

variable [Group G] (W : Cover G n A)

theorem orthogonal_ring : orthogonal φ W.ring.toSubmodule = (W.map φ).dualizing :=
  Submodule.ext fun _ => mem_dualizing_map.symm

theorem orthogonal_dualizing : orthogonal φ W.dualizing = (W.map φ).ring.toSubmodule :=
  Submodule.ext fun f => by simp only [Subalgebra.mem_toSubmodule, mem_ring_map, mul_comm _ f]; rfl

theorem exists_of_orthogonal_eq_bot {t : A →+* K} {l : ℤ} (h : orthogonal t (S ⊔ degreeLE G n A l) = ⊥)
    (hS : W.ring.toSubmodule ≤ S) : ∃ a, t a ≠ 0 ∧ ∀ f, a • f ∈ S ⊔ degreeLE G n A l := by
  obtain ⟨ρ, m, hρ, -, hm⟩ := W.exists_projection
  have := finite_of_degreeLE (S ⊔ degreeLE G n A l).mkQ (l := l) (m := m)
    (fun _ hf => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right hf)) (by
      rintro ⟨f⟩
      exact ⟨_, hm f, (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left (by simpa using hS (hρ.map_mem f)))⟩)
  refine exists_smul_mem t _ fun F hF y => ?_
  obtain ⟨f, hf⟩ := exists_residue_mul_eq F fun f hf => hF f (Submodule.mem_sup_right hf)
  obtain rfl : f = 0 := h.le fun s hs => (hf s).trans (hF s hs)
  simp [← hf]

theorem connected_iff (i : G × Fin n) : (W.map φ).ring.toSubmodule ⊓ degreeLE G n B 0 = 1 ↔
    orthogonal φ (W.dualizing ⊔ (A ∙ monomialAt i 1) ⊔ degreeLE G n A (-2)) = ⊥ := by
  rw [orthogonal_sup, orthogonal_sup, orthogonal_dualizing, orthogonal_degreeLE (add_zero _), inf_right_comm]
  have hi {f} : f ∈ orthogonal φ (A ∙ monomialAt i 1) ↔ coeff i 0 f = 0 := by
    simp [mem_orthogonal, residue_mul_monomialAt]
  have h1 : 1 ∈ (W.map φ).ring.toSubmodule ⊓ degreeLE G n B 0 :=
    ⟨Subalgebra.one_mem _, by simpa using poly_mem_degreeLE (G := G) (n := n) (1 : B[X])⟩
  generalize (W.map φ).ring.toSubmodule ⊓ degreeLE G n B 0 = N at h1 ⊢
  rw [Submodule.one_eq_span, Submodule.eq_bot_iff]
  constructor
  · rintro rfl f ⟨hf, h0⟩
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hf
    obtain rfl : b = 0 := by simpa [coeff_one_eq] using hi.1 h0
    exact zero_smul _ _
  · refine fun h => le_antisymm (fun f hf => Submodule.mem_span_singleton.2 ⟨coeff i 0 f, ?_⟩) (by simpa)
    exact sub_eq_zero.1 (h _ ⟨N.sub_mem (N.smul_mem _ h1) hf, hi.2 (by simp [coeff_one_eq])⟩)

theorem orthogonal_span_smul_sub : orthogonal φ
    (.span A (Set.range fun p : G × Series G n A => p.1 • p.2 - p.2)) = invariants G n B := by
  ext f
  have e (γ : G) (s) : residue (f * γ • s) = residue (γ⁻¹ • f * s) := by
    rw [← residue_group_smul γ⁻¹, smul_mul', inv_smul_smul]
  rw [mem_orthogonal, Submodule.span_le, Set.range_subset_iff]
  refine ⟨fun h γ => Series.ext fun i j => ?_, fun h p => by simp [mul_sub, e, mem_invariants.1 h]⟩
  simpa [mul_sub, e, sub_eq_zero, residue_mul_monomialAt] using h (γ⁻¹, monomialAt i (1 - j))

theorem mem_orthogonal_mul_deriv {ξ : Series G n B} :
    ξ ∈ orthogonal φ (W.ring.toSubmodule.map Series.deriv * W.dualizing) ↔
      ∀ w ∈ (W.map φ).ring, ξ * deriv w ∈ (W.map φ).ring := by
  trans ∀ w ∈ W.ring, ξ * deriv (Series.map φ w) ∈ (W.map φ).ring
  · refine (mem_orthogonal.trans Submodule.mul_le).trans (Set.forall_mem_image.trans (forall₂_congr fun w _ => ?_))
    rw [mem_ring_map]
    exact forall₂_congr fun h _ => by rw [mul_comm (Series.map φ h), mul_assoc]; simp [map_deriv]
  · exact ⟨fun h _ => apply_mem (W.ring_map φ) (LinearMap.mulLeft B ξ ∘ₗ Series.deriv)
      (W.map φ).ring.toSubmodule h, fun h _ hw => h _ (W.map_mem φ hw)⟩

structure FibreConditions : Prop where
  connected : W.ring.toSubmodule ⊓ degreeLE G n A 0 = 1
  nonspecial : W.dualizing ⊓ invariants G n A ⊓ degreeLE G n A (-3) = ⊥
  vectorField : ∀ ξ ∈ degreeLE G n A 2, (∀ w ∈ W.ring, ξ * deriv w ∈ W.ring) → ξ = 0

variable {W}

theorem FibreConditions.nearby {t : A →+* K} (h : FibreConditions (W.map t)) (hn : 0 < n) :
    ∃ a, t a ≠ 0 ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), IsUnit (φ a) → FibreConditions (W.map φ) := by
  have e2 {B : Type} [CommRing B] (φ : A →+* B) : orthogonal φ (W.ring.toSubmodule ⊔
      .span A (Set.range fun p : G × Series G n A => p.1 • p.2 - p.2) ⊔ degreeLE G n A 1) =
      (W.map φ).dualizing ⊓ invariants G n B ⊓ degreeLE G n B (-3) := by
    rw [orthogonal_sup, orthogonal_sup, orthogonal_ring, orthogonal_span_smul_sub,
      orthogonal_degreeLE (m := -3) rfl]
  have e3 {B : Type} [CommRing B] (φ : A →+* B) :
      orthogonal φ (W.ring.toSubmodule.map Series.deriv * W.dualizing ⊔ degreeLE G n A (-4)) = ⊥ ↔
      ∀ ξ ∈ degreeLE G n B 2, (∀ w ∈ (W.map φ).ring, ξ * deriv w ∈ (W.map φ).ring) → ξ = 0 := by
    rw [orthogonal_sup, orthogonal_degreeLE (m := 2) rfl, inf_comm]
    simp only [Submodule.eq_bot_iff, Submodule.mem_inf, mem_orthogonal_mul_deriv, and_imp]
  obtain ⟨a, ha, h1⟩ := exists_of_orthogonal_eq_bot W ((connected_iff W (1, ⟨0, hn⟩)).1 h.connected)
    (W.ring_le_dualizing.trans le_sup_left)
  obtain ⟨b, hb, h2⟩ := exists_of_orthogonal_eq_bot W ((e2 t).trans h.nonspecial) le_sup_left
  obtain ⟨c, hc, h3⟩ := exists_of_orthogonal_eq_bot W ((e3 t).2 h.vectorField) fun w hw =>
    one_mul w ▸ Submodule.mul_mem_mul ⟨coord, W.coord_mem, deriv_coord⟩ (W.ring_le_dualizing hw)
  refine ⟨a * b * c, by simp [ha, hb, hc], fun B _ φ hφ => ?_⟩
  simp only [map_mul, IsUnit.mul_iff] at hφ
  exact ⟨(connected_iff W _).2 (orthogonal_eq_bot h1 hφ.1.1), (e2 φ).symm.trans (orthogonal_eq_bot h2 hφ.1.2),
    (e3 φ).1 (orthogonal_eq_bot h3 hφ.2)⟩

omit [Group G] in
theorem HasProjection.finite_projective (h : HasProjection S) {m : ℤ} (hS : S ≤ degreeLE G n A m) :
    Module.Finite A S ∧ Module.Projective A S := by
  obtain ⟨ρ, l, hρ, hl⟩ := h
  have h0 (f) (hf : f ∈ degreeLE G n A l) : hρ.codRestrict f = 0 := Subtype.ext (hl f hf)
  refine ⟨finite_of_degreeLE _ h0 fun y => ⟨y, hS y.2, by simp⟩, .of_split
    (LinearMap.pi fun p : (G × Fin n) × Finset.Ico (-m) (-l) => coeff p.1 p.2 ∘ₗ S.subtype)
    (Fintype.linearCombination A fun p => hρ.codRestrict (monomialAt p.1 p.2)) (LinearMap.ext fun y => ?_)⟩
  refine Eq.trans ?_ (hρ.codRestrict_apply_cod y)
  rw [apply_eq_sum _ h0 (hS y.2), LinearMap.comp_apply, Fintype.linearCombination_apply,
    Fintype.sum_prod_type (α₁ := G × Fin n)]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_coe_sort _ fun j => coeff i j y.1 • hρ.codRestrict (monomialAt i j)

theorem exists_mittagLeffler {g : ℕ} {Δ : A[X]} (h : W.IsStable g Δ) : ∃ σ : Series G n A →ₗ[A] Series G n A,
    (∀ f ∈ degreeLE G n A (-2), σ f = 0) ∧ (∀ f, σ f ∈ W.dualizing) ∧
      ∀ f, residue f = 0 → f - σ f ∈ degreeLE G n A (-2) := by
  let i₀ : G × Fin n := (1, ⟨0, h.pos⟩)
  have h0 {f} (hf : f ∈ degreeLE G n A (-2)) : residue f = 0 := by simp [residue_apply, hf _ 1]
  have key (f : Series G n A) : ∃ v ∈ W.dualizing, (f ∈ degreeLE G n A (-2) → v = 0) ∧
      f - v - residue f • monomialAt i₀ 1 ∈ degreeLE G n A (-2) := by
    by_cases hf : f ∈ degreeLE G n A (-2)
    · exact ⟨0, zero_mem _, fun _ => rfl, by simpa [h0 hf]⟩
    have : f ∈ W.dualizing ⊔ (A ∙ monomialAt i₀ 1) ⊔ degreeLE G n A (-2) := by
      by_contra hc
      obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal
        ((W.dualizing ⊔ (A ∙ monomialAt i₀ 1) ⊔ degreeLE G n A (-2)).comap (LinearMap.toSpanSingleton A _ f))
        ((Ideal.ne_top_iff_one _).2 (by simpa using hc))
      obtain ⟨a, ha, h1⟩ := exists_of_orthogonal_eq_bot W
        ((connected_iff W i₀).1 (h.connected _ (algebraMap A I.ResidueField)))
        (W.ring_le_dualizing.trans le_sup_left)
      exact ha (Ideal.algebraMap_residueField_eq_zero.2 (hle (h1 f)))
    simp only [Submodule.mem_sup, Submodule.mem_span_singleton] at this
    obtain ⟨_, ⟨v, hv, _, ⟨a, rfl⟩, rfl⟩, d, hd, rfl⟩ := this
    have h1 : residue (monomialAt i₀ 1 : Series G n A) = 1 := by
      simpa [coeff_one_eq] using residue_mul_monomialAt (1 : Series G n A) i₀ 1
    exact ⟨v, hv, fun h => (hf h).elim, by simpa [h1, h0 hd, residue_dualizing hv, sub_sub] using hd⟩
  choose v h1 h2 h3 using key
  obtain ⟨σ, hσ, hv⟩ := exists_linearMap (B := A) (m := -2) (fun i j => v (monomialAt i j))
    fun i j hj => h2 _ (monomialAt_mem_degreeLE i hj)
  refine ⟨σ, hσ, mem_of_monomialAt_mem (M := W.dualizing.comap σ) (m := -2) (fun f hf => by simp [hσ f hf])
    (by simp [hv, h1]), fun f hf => ?_⟩
  let F : Series G n A →ₗ[A] Series G n A := .id - σ - (residue (A := A)).smulRight (monomialAt i₀ 1)
  simpa [F, hf] using mem_of_monomialAt_mem (m := -2) (M := (degreeLE G n A (-2)).comap F)
    (fun f hf => by simpa [F, hσ f hf, h0 hf]) (by simp [F, hv, h3]) f

end Covers

open Covers in
theorem Cover.IsStable.differentials_one [Group G] {W : Cover G n A} (φ : A →+* B) {g : ℕ} {Δ : A[X]}
    (h : W.IsStable g Δ) :
    Module.Finite A (W.differentials 1) ∧ Module.Projective A (W.differentials 1) ∧
      IsBaseChangeOf ((W.map φ).differentials 1) φ (W.differentials 1) := by
  have e {A : Type} [CommRing A] {W : Cover G n A} {f} :
      f ∈ W.differentials 1 ↔ f ∈ W.dualizing ∧ f ∈ degreeLE G n A (-2) := by simp [Cover.differentials]
  obtain ⟨σ, h0, h1, h2⟩ := exists_mittagLeffler h
  obtain ⟨ρ, m, hρ, hm⟩ := hasProjection_dualizing W
  have hσ {f} (hf : f ∈ W.dualizing) : f - σ f ∈ W.differentials 1 :=
    e.2 ⟨sub_mem hf (h1 f), h2 f (residue_dualizing hf)⟩
  have hP : HasProjection (W.differentials 1) := ⟨(.id - σ) ∘ₗ ρ, m, ⟨fun f => hσ (hρ.map_mem f),
    fun f hf => by simp [hρ.map_id f (e.1 hf).1, h0 f (e.1 hf).2]⟩, fun f hf => by simp [hm f hf]⟩
  refine and_assoc.1 ⟨hP.finite_projective inf_le_right,
    hP.isBaseChangeOf (le_antisymm (fun f hf => ?_) (Submodule.span_le.2 ?_))⟩
  · obtain ⟨σ', h0', hσ'⟩ := exists_linearMap_map (m := -2) ((Series.mapₛₗ φ).comp σ)
      fun f hf => by simp [h0 f hf]
    let F : Series G n B →ₗ[B] Series G n B := .id - σ'
    have := apply_mem (W.dualizing_map φ) F (.span B (Series.map φ '' W.differentials 1))
      (fun f hf => Submodule.subset_span ⟨_, hσ hf, by simp [F, hσ']⟩) (e.1 hf).1
    rwa [show F f = f by simp [F, h0' f (e.1 hf).2]] at this
  · rintro _ ⟨f, hf, rfl⟩
    exact e.2 ⟨map_dualizing φ (e.1 hf).1, map_mem_degreeLE φ (e.1 hf).2⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli
