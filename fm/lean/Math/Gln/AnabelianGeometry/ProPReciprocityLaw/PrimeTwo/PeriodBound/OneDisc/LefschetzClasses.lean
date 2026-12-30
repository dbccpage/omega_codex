import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.OneDisc

open Matrix Module MumfordTateTateForms.LG Two.Dyadic
open MumfordTateTateForms (StandardAlternatingMatrix₂ slotwiseTensorAction)
open ProP.Count (algebraicOver)
open ProP.Count.Periods (HasExponent tensor sandwich sandwich_tensor raise lower lower_raise raise_mem
  tensorAction_raise_of_similitude isLefschetzClass_raise transport legendre)

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {ι : ℂ ≃+* ℂ_[2]}

theorem exists_subspace {I J : Type} [Finite J] {E : IntermediateField ℚ ℂ} (L : IntermediateField E ℂ)
    [FiniteDimensional E L] {E' : IntermediateField ℚ ℂ_[2]} (le : ∀ c ∈ E, ι c ∈ E') (f : J → ℂ)
    (v : I → ℂ_[2]) (hv : ∀ s, ι.symm (v s) ∈ Submodule.span L (Set.range f)) :
    ∃ U : Submodule E' (I → E'),
      finrank E' U ≤ finrank E L * finrank ℚ (Submodule.span ℚ (Set.range f)) ∧
      v ∈ Submodule.span ℂ_[2] ((fun w s => (w s : ℂ_[2])) '' (U : Set (I → E'))) := by
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range f)
  obtain ⟨b, -, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range f)
  rw [← Submodule.span_span_of_tower ℚ, ← span, Submodule.span_span_of_tower] at hv
  choose c hc using fun s => (Submodule.mem_span_range_iff_exists_fun L).1 (hv s)
  let e := finBasis E L
  let u (i : _ × _) (s : I) : E' := ⟨_, le _ (e.repr (c s i.2) i.1).2⟩
  refine ⟨.span E' (Set.range u), (finrank_range_le_card u).trans (by simp), ?_⟩
  have : v = ∑ i : _ × _, ι (e i.1 * b i.2) • fun s => (u i s : ℂ_[2]) := funext fun s => by
    rw [← ι.eq_symm_apply.1 (hc s), Finset.sum_apply, Fintype.sum_prod_type_right, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← e.sum_repr (c s i), Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_assoc]
    exact (map_mul ι _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨u i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)

theorem exists_extension {S : Set ℂ} {M N : Mx g ℂ} (hM : ∀ i j, M i j ∈ algebraicOver S)
    (hN : ∀ i j, N i j ∈ algebraicOver S) :
    ∃ L : IntermediateField (IntermediateField.adjoin ℚ S) ℂ,
      FiniteDimensional (IntermediateField.adjoin ℚ S) L ∧ ∀ (δ t : ℕ) (X : Fin t → Fin δ → Mx g ℂ) u,
        tensor (fun b a => M * X b a * N) u ∈ Submodule.span L (Set.range (tensor X)) := by
  let entries := Set.range (Sum.elim (fun i : _ × _ => M i.1 i.2) fun i : _ × _ => N i.1 i.2)
  let L := IntermediateField.adjoin (IntermediateField.adjoin ℚ S) entries
  have mem := Set.range_subset_iff.1 (IntermediateField.subset_adjoin _ entries : _ ⊆ (L : Set ℂ))
  refine ⟨L, IntermediateField.finiteDimensional_adjoin ?_, fun δ t X u => ?_⟩
  · rintro _ ⟨i | i, rfl⟩
    exacts [IsAlgebraic.isIntegral (hM _ _), IsAlgebraic.isIntegral (hN _ _)]
  rw [← sandwich_tensor (fun _ => M) fun _ => N, sandwich, mulVecLin_apply, mulVec, dotProduct]
  refine sum_mem fun v _ => ?_
  exact Submodule.smul_mem _ (⟨_, prod_mem (t := .univ) fun a _ =>
    L.mul_mem (mem (.inl ((u a).1, (v a).1))) (mem (.inr ((v a).2, (u a).2)))⟩ : L)
    (Submodule.subset_span (Set.mem_range_self v))

def IsSimilitude (γ : Mx g ℤ_[l]) : Prop :=
  ∃ χ : ℤ_[l], IsUnit χ ∧ γᵀ * StandardAlternatingMatrix₂ ℤ_[l] g * γ = χ • StandardAlternatingMatrix₂ ℤ_[l] g

theorem similitude_mul {k : Type} [CommRing k] {F T : Mx g k} {χ : k}
    (hF : Fᵀ * StandardAlternatingMatrix₂ k g * F = χ • StandardAlternatingMatrix₂ k g) (hT : Tᵀ * StandardAlternatingMatrix₂ k g * T = StandardAlternatingMatrix₂ k g) :
    (F * T)ᵀ * StandardAlternatingMatrix₂ k g * (F * T) = χ • StandardAlternatingMatrix₂ k g := by
  conv_rhs => rw [← hT, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hF]
  simp only [transpose_mul, Matrix.mul_assoc]

theorem IsSimilitude.conj {γ Γ : Mx g ℤ_[l]} (h : IsSimilitude γ)
    (hΓ : Γᵀ * StandardAlternatingMatrix₂ ℤ_[l] g * Γ = StandardAlternatingMatrix₂ ℤ_[l] g) : IsSimilitude (Γ⁻¹ * γ * Γ) := by
  refine h.imp fun χ k => ⟨k.1, ?_⟩
  rw [← similitude_mul k.2 hΓ, ← mul_nonsing_inv_cancel_left _ (γ * Γ) (Disc.isUnit_det_of_symplectic hΓ)]
  conv_lhs => rw [← hΓ]
  simp only [transpose_mul, Matrix.mul_assoc]

variable {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g} {s v : Fin n → ℂ} {Γ : Mx g ℤ_[l]} {T : Mx g ℂ}

theorem value_deRham_raise (hS : LevelRing.Std Φ Z 0) (hF : Φ.Fam l) (hs : s ∈ Φ.T) (slow : ∃ C, Φ.Slow ι.toRingHom C s)
    (near : Φ.Near ι.toRingHom s (ι ∘ Φ.y v)) (c : Carries ι Φ s v Γ T) {δ t : ℕ}
    (ψ : Fin t → Fin δ → Mx g ℤ) (u) : ι.symm (Φ.val ι.toRingHom s (ι ∘ Φ.y v) (Φ.deRhamFormOfTensor (raise ψ) u)) =
      raise (fun b a => Φ.per v * T * (ψ b a).map (Int.cast : ℤ → ℂ) * (Φ.per v * T)⁻¹) u := by
  have leg := legendre hS hF v c.mem
  rw [MumfordTateTateForms.AH.Leg, Matrix.mul_smul, smul_right_inj Complex.two_pi_I_ne_zero, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, ← eq_inv_smul_iff₀ Complex.two_pi_I_ne_zero] at leg
  have e := tensorAction_raise_of_similitude (inv_ne_zero Complex.two_pi_I_ne_zero).isUnit
    (similitude_mul leg c.deRham_symplectic) ψ
  rw [inv_pow, eq_inv_smul_iff₀ (pow_ne_zero _ Complex.two_pi_I_ne_zero)] at e
  obtain ⟨C, slow⟩ := slow
  rw [← e, (hF.value_deRham_eq_tensorPower hs slow near _ u).2, ← c.transport, transport, tensorPower_mul₃, ← LevelRing.Z.tensorProdAction_smul, slotwiseTensorAction,
    slotwiseTensorAction, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_prod]
  exact congrArg (_ * ·) (ι.symm_apply_apply _)

theorem bound_lefschetz (bound : DyadicPeriodBound) (seed : LevelRing.Seed) (hS : LevelRing.Std (invertTwo Φ) Z 0)
    (hΦ : IsDyadicFamily Φ l) (hg : 0 < g) (hs : LevelRing.Alg (invertTwo Φ) s) (good : Φ.Good ι.toRingHom s)
    (sheet : ‖ι (Φ.a s)‖ < 1) (near : Φ.Near ι.toRingHom s (ι ∘ Φ.y v))
    (c : Carries ι (invertTwo Φ) s v Γ T) (hv : ∀ i, IsAlgebraic ℚ_[2] (ι (Φ.y v i)))
    (A : ProP.Bound.Approximation (ι ∘ Φ.y v)) {d : ℕ}
    (hd : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (ι ∘ Φ.y v))) ≤ d) {F : Mx g ℂ}
    (hF : IsUnit F.det) (forth : ∀ i j, ((invertTwo Φ).per v * F⁻¹) i j ∈ algebraicOver (Set.range (Φ.y v)))
    (back : ∀ i j, (F * ((invertTwo Φ).per v)⁻¹) i j ∈ algebraicOver (Set.range (Φ.y v))) (Θ : ℕ) :
    ∃ C : ℕ, ∀ (δ t : ℕ) (ψ : Fin t → Fin δ → Mx g ℤ), (∀ b a, LevelRing.Hom (invertTwo Φ) s s (ψ b a)) →
      ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ (ρ : ℕ)
        (q : ((Fin δ → Fin (g + g) × Fin (g + g)) → ℤ_[l]) →ₗ[ℤ_[l]] Fin ρ → ℤ_[l]),
        (∀ᶠ j in A.filter, HasExponent (A.scale j ^ (Θ * (δ + 1)))
          ((fun γ => q (tensor fun b a => γ * Γ * (ψ b a).map (Int.cast : ℤ → ℤ_[l]) * (γ * Γ)⁻¹)) ''
            {γ | IsSimilitude γ ∧ Γ⁻¹ * γ * Γ ∈ Φ.Gal ι.toRingHom K s (A.point j)})) →
        ρ ≤ C * (δ + 1) ^ d * finrank ℚ (Submodule.span ℚ (Set.range
          (tensor fun b a => F * T * (ψ b a).map (Int.cast : ℤ → ℂ) * (F * T)⁻¹))) := by
  obtain ⟨C, hC⟩ := bound K₀ n g l Φ hΦ hg ι.toRingHom s _ A d Θ good sheet near hd
  obtain ⟨L, _, hL⟩ := exists_extension forth back
  refine ⟨C * finrank (IntermediateField.adjoin ℚ (Set.range (Φ.y v))) L, fun δ t ψ hψ => ?_⟩
  obtain ⟨K₁, _, seeded⟩ := seed _ _ _ _ Z 0 l hS hΦ.fam δ s _ hs (isLefschetzClass_raise hψ)
  obtain ⟨K₂, _, complete⟩ := LevelRing.O.ex_K ι (LevelRing.Z.dense 2 ι) (ι ∘ Φ.y v) fun i => (hv i).isIntegral
  have l0 : 16 * l ≠ 0 := mul_ne_zero (by norm_num) (Fact.out : l.Prime).ne_zero
  have root : IsPrimitiveRoot (MumfordTateTateForms.ee (1 / (16 * l))) (16 * l) := by
    convert Complex.isPrimitiveRoot_exp _ l0 using 1
    rw [MumfordTateTateForms.ee]; congr 1; push_cast; ring
  obtain ⟨K, fin, le⟩ : ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      K₁ ⊔ (K₂ ⊔ .adjoin ℚ {MumfordTateTateForms.ee (1 / (16 * l))}) ≤ K := by
    have := IntermediateField.adjoin.finiteDimensional (K := ℚ)
      (root.isIntegral (Nat.pos_of_ne_zero l0)).tower_top
    refine ⟨_, ?_, le_rfl⟩
    infer_instance
  simp only [sup_le_iff, IntermediateField.adjoin_simple_le_iff] at le
  refine ⟨K, fin, fun ρ q orbit => ?_⟩
  have : NumberField K := {}
  have contains : IntermediateField.adjoin ℚ (Set.range (Φ.y v)) ≤
      (Φ.Kx ι.toRingHom K s (ι ∘ Φ.y v)).comap ι.toRingHom.toRatAlgHom :=
    IntermediateField.adjoin_le_iff.2 <| Set.range_subset_iff.2 fun i =>
      IntermediateField.subset_adjoin ℚ _ (.inr (.inr ⟨i, rfl⟩))
  obtain ⟨U, rank, hU⟩ := exists_subspace (ι := ι) L (E' := Φ.Kx ι.toRingHom K s (ι ∘ Φ.y v)) contains
    (tensor fun b a => F * T * (ψ b a).map (Int.cast : ℤ → ℂ) * (F * T)⁻¹)
    (fun u => (invertTwo Φ).val ι.toRingHom s (ι ∘ Φ.y v) ((invertTwo Φ).deRhamFormOfTensor (raise ψ) u)) fun u => by
      rw [value_deRham_raise hS hΦ.fam hs.1 good.2.2.2 near c]
      refine raise_mem (Submodule.span L (_ : Set ℂ)).toAddSubgroup (fun u => ?_) u
      refine Set.mem_of_eq_of_mem ?_ (hL _ _ _ u)
      simp only [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hF]
  rw [mul_right_comm C, mul_assoc]
  refine (hC K δ ρ (raise ψ) U (q ∘ₗ sandwich (fun _ => Γ) (fun _ => Γ⁻¹) ∘ₗ lower _ δ g) le.2.2
    (fun i => closure_mono (Set.image_mono le.2.1) (complete i)) (seeded K le.1 fin) hU
    (orbit.mono fun j h => h.of_subset_span ?_)).trans (Nat.mul_le_mul_left _ rank)
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨χ, unit, hχ⟩ := hγ.1.conj c.tate_symplectic
  refine (Submodule.smul_mem_iff_of_isUnit _ (unit.pow δ)).1 (Submodule.subset_span ⟨_, hγ.2, ?_⟩)
  simp only [Raw.act, tensorAction_raise_of_similitude unit hχ, LinearMap.comp_apply, map_smul, lower_raise, sandwich_tensor]
  rw [← mul_nonsing_inv_cancel_left _ (γ * Γ) c.isUnit_det_tate]
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.OneDisc
