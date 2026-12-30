import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.InducedSubstitution
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.SubstitutionInverse
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.SemilinearParameterImage
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.SemilinearExpansion
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6Q
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem discSubstitution_extends_semilinear (hK : IsCompleteUltrametricRing K) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (hs : OnK s g) (σ : ℂ_[l] →+* ℂ_[l])
    (hσg : ∀ x, b.j (g x) = σ (b.j x)) (hσn : ∀ z, ‖σ z‖ = ‖z‖) (he : PreservesIntegralConstants b M.t s.σ)
    (he' : PreservesIntegralConstants b M.t s.inv.σ) :
    ∃ (U : Kˣ) (c : ℝ) (hy : UnitZpowCoeffBounds C.toLr c U),
      (∀ j i, i < 0 → C.co U j i = 0) ∧ (∀ j, ‖C.co U j 0‖ < 1 ∧ ‖C.co U j 1‖ = 1) ∧ (∀ j i, ‖C.co U j i‖ ≤ 1) ∧
      (∀ j, C.co (U : K) j = C.co (X.ex (s.σ (X.ta (DiscPermutation X s he he' j)))) j) ∧
      ∀ a, DiscSubstitutionRingHom C.toLr (DiscPermutation X s he he') σ U hy hσn (X.ex a) = X.ex (s.σ a) := by
  have ht : ∀ j, (∀ n < (0 : ℤ), ImageParameterCoeffFamily X s he' j n = 0) ∧ (∀ n, ‖ImageParameterCoeffFamily X s he' j n‖ ≤ 1) ∧
      ‖ImageParameterCoeffFamily X s he' j 0‖ < 1 ∧ ‖ImageParameterCoeffFamily X s he' j 1‖ = 1 := norm_coeff_semilinear_image_discParameter X s he he'
  obtain ⟨U, hco, hU, hU', hW⟩ := exists_unit_hasGeometricCoeffBound C.toLr hK (ImageParameterCoeffFamily X s he') (fun j i hi => (ht j).1 i hi)
    (fun j => (ht j).2.2.1) (fun j => (ht j).2.2.2) (fun j i => (ht j).2.1 i)
  obtain ⟨c, hc0, hc1, htc⟩ := exists_lt_one_norm_constCoeff_le (ImageParameterCoeffFamily X s he') (fun j => (ht j).2.2.1)
  have hWc := hW c hc0 hc1.le htc
  have hy := unitZpowCoeffBounds_of_geometricCoeffBound C.toLr hK.2.2 hc0 hc1 U hU hU' hWc.1 hWc.2
  have hUt : ∀ j, C.co (U : K) j = ImageParameterCoeffFamily X s he' j := fun j => congrFun hco j
  refine ⟨U, c, hy, fun j i hi => by rw [hUt]; exact (ht j).1 i hi, fun j => by rw [hUt]; exact (ht j).2.2,
    fun j i => by rw [hUt]; exact (ht j).2.1 i, fun j => hUt j, fun a => ?_⟩
  set π := DiscPermutation X s he he'
  apply laurentCoeff_injective₂ C.toLr
  funext j
  have hπj : π j = ImageDisc X he' j := rfl
  have hreg : ∀ x, (∀ P, M.PlaceReducesTo₂ P (X.w (π j)) → x ∈ P.1) → ∀ P, M.PlaceReducesTo₂ P (X.w j) → s.σ x ∈ P.1 :=
    fun x hx P hP => map_mem_of_mem_push_inv s P x (hx _ (push_place_over_imageDisc X s.inv he' j P hP))
  have hV : ∀ x, x ∈ M.V (X.w (π j)).1 → s.σ x ∈ M.V (X.w j).1 := fun x hx => by
    have := map_mem_valuationRing_imageDisc X he (π j) x hx
    rwa [hπj, imageDisc_imageDisc_inv X s he he' j] at this
  have hone : ∀ x, (∀ P, M.PlaceReducesTo₂ P (X.w (π j)) → x ∈ P.1) →
      C.co (DiscSubstitutionRingHom C.toLr π σ U hy hσn (X.ex x)) j = C.co (X.ex (s.σ x)) j := by
    intro x hx
    have hUj : C.co (U : K) j = C.co (X.ex (s.σ (X.ta (π j)))) j := by rw [hUt j]; rfl
    refine coeff_semilinear_substitution_eq_expansion X s g hs σ hσg hσn (π j) j hreg hV U hy hUj _ x (((X.xp.2.2 x).2.2.2 (π j)).2.1.1 hx) (fun m => ?_)
    rw [discSubstitutionRingHom_co]
    exact hasSum_substitutedCoeffFamily (π := π) (φ := σ) hy hσn (X.ex x) j m
  obtain ⟨a1, a2, h0, rfl, h1, h2⟩ := exists_div_regular_on_disc X (π j) a
  have e1 := hone a1 h1
  have e2 := hone a2 h2
  have e3 := coeff_disc_inv_congr C.toLr j (x := DiscSubstitutionRingHom C.toLr π σ U hy hσn (X.ex a2))
    (x' := DiscSubstitutionRingHom C.toLr π σ U hy hσn (X.ex a2⁻¹)) (y := X.ex (s.σ a2)) (y' := X.ex (s.σ a2⁻¹))
    (by rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one])
    (by rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]) e2
  calc C.co (DiscSubstitutionRingHom C.toLr π σ U hy hσn (X.ex (a1 * a2⁻¹))) j
      = C.co (DiscSubstitutionRingHom C.toLr π σ U hy hσn (X.ex a1) *
          DiscSubstitutionRingHom C.toLr π σ U hy hσn (X.ex a2⁻¹)) j := by
        rw [map_mul X.ex, map_mul (DiscSubstitutionRingHom C.toLr π σ U hy hσn)]
    _ = C.co (X.ex (s.σ a1) * X.ex (s.σ a2⁻¹)) j := coeff_disc_mul_congr C.toLr j e1 e3
    _ = C.co (X.ex (s.σ (a1 * a2⁻¹))) j := by rw [map_mul s.σ, map_mul X.ex]


end O6Q

section O6Q2
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] {L : Lr r ℂ_[l] K}
  {π : Equiv.Perm (Fin (r + 1))} {φ : ℂ_[l] →+* ℂ_[l]} {U : Kˣ} {c : ℝ}

theorem discSubstitutionRingHom_const₂ (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (s : ℂ_[l]) :
    DiscSubstitutionRingHom L π φ U hy hφ (L.c s) = L.c (φ s) := by
  apply laurentCoeff_injective₂ L
  funext j m
  rw [discSubstitutionRingHom_co]
  have h := hasSum_substitutedCoeffFamily (π := π) hy hφ (L.c s) j m
  have h2 : HasSum (fun n : ℤ => if n = 0 then φ s * L.co ((U ^ (0 : ℤ) : Kˣ) : K) j m else 0)
      (φ s * L.co ((U ^ (0 : ℤ) : Kˣ) : K) j m) := hasSum_ite_eq 0 _
  have e := h.unique (h2.congr_fun (fun n => ?_))
  · rw [e, zpow_zero, Units.val_one, laurentCoeff_one₂, laurentCoeff_const]
    split_ifs <;> simp
  · rw [laurentCoeff_const]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]

theorem coeff_discSubstitutionRingHom_monomial (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (i : Fin (r + 1)) (n : ℤ) (j : Fin (r + 1)) (m : ℤ) :
    L.co (DiscSubstitutionRingHom L π φ U hy hφ (DiscMonomial L i n)) j m = if π j = i then L.co ((U ^ n : Kˣ) : K) j m else 0 := by
  have h := hasSum_substitutedCoeffFamily (π := π) hy hφ (DiscMonomial L i n) j m
  rw [discSubstitutionRingHom_co]
  rw [coeff_discMonomial] at h
  by_cases hj : π j = i
  · rw [if_pos hj]
    refine h.unique ((hasSum_ite_eq n (L.co ((U ^ n : Kˣ) : K) j m)).congr_fun (fun k => ?_))
    rw [hj, Pi.single_eq_same]
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk]
  · rw [if_neg hj]
    refine h.unique (hasSum_zero.congr_fun (fun k => ?_))
    rw [Pi.single_eq_of_ne hj]; simp

end O6Q2

section O6Q3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem discSubstitutionRingHom_comp_eq_self₂ (s0 s1 : ConstantPreservingAut₃ Ω F) (hs10 : ∀ x, s1.σ (s0.σ x) = x) (π0 π1 : Equiv.Perm (Fin (r + 1)))
    (hπ : ∀ j, π0 (π1 j) = j) (φ0 φ1 : ℂ_[l] →+* ℂ_[l]) (hφ0 : ∀ z, ‖φ0 z‖ = ‖z‖) (hφ1 : ∀ z, ‖φ1 z‖ = ‖z‖)
    (hφ10 : ∀ z, φ1 (φ0 z) = z) (U0 U1 : Kˣ) {c0 c1 : ℝ} (hy0 : UnitZpowCoeffBounds C.toLr c0 U0) (hy1 : UnitZpowCoeffBounds C.toLr c1 U1)
    (hU0 : ∀ j, C.co (U0 : K) j = C.co (X.ex (s0.σ (X.ta (π0 j)))) j)
    (hex1 : ∀ a, DiscSubstitutionRingHom C.toLr π1 φ1 U1 hy1 hφ1 (X.ex a) = X.ex (s1.σ a)) (x : K) :
    DiscSubstitutionRingHom C.toLr π1 φ1 U1 hy1 hφ1 (DiscSubstitutionRingHom C.toLr π0 φ0 U0 hy0 hφ0 x) = x := by
  obtain ⟨ζ0, hζ0⟩ : ∃ f : K →+* K, f = DiscSubstitutionRingHom C.toLr π0 φ0 U0 hy0 hφ0 := ⟨_, rfl⟩
  obtain ⟨ζ1, hζ1⟩ : ∃ f : K →+* K, f = DiscSubstitutionRingHom C.toLr π1 φ1 U1 hy1 hφ1 := ⟨_, rfl⟩
  rw [← hζ0, ← hζ1]
  rw [← hζ1] at hex1
  have hs1 : ∀ x j m, HasSum (fun n : ℤ => φ1 (C.co x (π1 j) n) * C.co ((U1 ^ n : Kˣ) : K) j m) (C.co (ζ1 x) j m) := by
    intro x j m; rw [hζ1, discSubstitutionRingHom_co]; exact hasSum_substitutedCoeffFamily hy1 hφ1 x j m
  have hV : ∀ j', C.co ((Units.map ζ1.toMonoidHom U0 : Kˣ) : K) j' = Pi.single 1 1 := by
    intro j'
    funext m
    rw [Units.coe_map]
    have h1 := hs1 (U0 : K) j' m
    have h2 := hs1 (X.ex (s0.σ (X.ta j'))) j' m
    rw [hex1, hs10, coeff_expansion_discParameter] at h2
    refine (h1.unique (h2.congr_fun (fun n => ?_)))
    rw [hU0, hπ]
  have hψ : ∀ y, ζ1 (ζ0 y) = y := by
    intro y
    have := eq_self_of_fix_const_discMonomial C.toLr (ζ1.comp ζ0) ?_ ?_ ?_ y
    · simpa using this
    · have := isCoeffwiseContinuous_comp (isCoeffwiseContinuous_discSubstitutionRingHom (π := π0) hy0 hφ0) (isCoeffwiseContinuous_discSubstitutionRingHom (π := π1) hy1 hφ1) (discSubstitutionRingHom_le (π := π0) hy0 hφ0)
      rw [hζ0, hζ1]; exact this
    · intro s; simp only [RingHom.coe_comp, Function.comp]
      rw [hζ0, hζ1, discSubstitutionRingHom_const₂, discSubstitutionRingHom_const₂, hφ10]
    · intro i n
      apply laurentCoeff_injective₂ C.toLr
      funext j' m
      simp only [RingHom.coe_comp, Function.comp]
      have h1 := hs1 (ζ0 (DiscMonomial C.toLr i n)) j' m
      rw [coeff_discMonomial]
      by_cases hj : j' = i
      · subst hj
        rw [Pi.single_eq_same]
        have h2 := hs1 ((U0 ^ n : Kˣ) : K) j' m
        have e3 : ζ1 ((U0 ^ n : Kˣ) : K) = ((Units.map ζ1.toMonoidHom U0 ^ n : Kˣ) : K) := by
          rw [← map_zpow, Units.coe_map]; rfl
        rw [e3, coeff_zpow_eq_single j' _ (hV j') n] at h2
        refine h1.unique (h2.congr_fun (fun k' => ?_))
        rw [hζ0, coeff_discSubstitutionRingHom_monomial, if_pos (hπ j')]
      · rw [Pi.single_eq_of_ne hj]
        refine h1.unique (hasSum_zero.congr_fun (fun k' => ?_))
        rw [hζ0, coeff_discSubstitutionRingHom_monomial, if_neg (by rw [hπ j']; exact hj), map_zero, zero_mul]
  exact hψ x

end O6Q3

section O6Q4
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

def IsSemilinearSubstitution (S : Sv P r) (φ : ℂ_[l] →+* ℂ_[l]) (ζ : S.K →+* S.K) : Prop := ∃ (π : Equiv.Perm (Fin (r + 1))) (U : S.Kˣ),
  (∀ j i, i < 0 → S.C.co U j i = 0) ∧ (∀ j, ‖S.C.co U j 0‖ < 1 ∧ ‖S.C.co U j 1‖ = 1) ∧ (∀ j i, ‖S.C.co U j i‖ ≤ 1) ∧
    ∀ x j m, HasSum (fun n : ℤ => φ (S.C.co x (π j) n) * S.C.co ((U ^ n : S.Kˣ) : S.K) j m) (S.C.co (ζ x) j m)

def IsIsometricSubstitutionExtension₂ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (σ : Au l) (ζ : S.K ≃+* S.K) : Prop :=
  (∀ x, X.ex (s.σ x) = ζ (X.ex x)) ∧ (∀ x, ‖ζ x‖ ≤ ‖x‖ ∧ ‖ζ.symm x‖ ≤ ‖x‖) ∧ (∀ c, ζ (S.C.c c) = S.C.c (σ c)) ∧
    IsCoeffwiseContinuous S.C.toLr ζ ∧ IsCoeffwiseContinuous S.C.toLr ζ.symm ∧ IsSemilinearSubstitution S σ.toRingHom ζ.toRingHom ∧ IsSemilinearSubstitution S σ.symm.toRingHom ζ.symm.toRingHom
end O6Q4

def ExistsSemilinearSubstitution : Prop := ∀ (l r f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l),
  OnK s g → (∀ c, b.j (g c) = σ (b.j c)) → Iso σ → s.σ M.t = M.t → ∃ ζ : S.K ≃+* S.K, IsIsometricSubstitutionExtension₂ S X s σ ζ

theorem existsSemilinearSubstitution_isAwayFromConstantTerms (hL1 : L1) : ExistsSemilinearSubstitution := by
  intro l r f _ k ρ R Ω κ F _ _ _ _ _ P b M τ S X s g σ hs hg hσ ht
  have hK : IsCompleteUltrametricRing S.K := (hL1 r ℂ_[l] S.K S.C.toLr).1
  have he := preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht
  have he' : PreservesIntegralConstants b M.t s.inv.σ := preservesIntegralConstants_symm he
  have he'' : PreservesIntegralConstants b M.t s.inv.inv.σ := preservesIntegralConstants_symm he'
  have hs' : OnK s.inv g.symm := fun c => by
    show s.σ.symm (algebraMap Ω F c) = algebraMap Ω F (g.symm c)
    rw [RingEquiv.symm_apply_eq, hs, RingEquiv.apply_symm_apply]
  have hg' : ∀ c, b.j (g.symm c) = σ.symm (b.j c) := fun c => by
    rw [RingEquiv.eq_symm_apply, ← hg, RingEquiv.apply_symm_apply]
  have hσn : ∀ z, ‖σ.toRingHom z‖ = ‖z‖ := fun z => hσ z
  have hσn' : ∀ z, ‖σ.symm.toRingHom z‖ = ‖z‖ := fun z => by
    show ‖σ.symm z‖ = ‖z‖
    conv_rhs => rw [← RingEquiv.apply_symm_apply σ z]
    exact (hσ _).symm
  obtain ⟨U0, c0, hy0, n0, a0, b0, hU0, eq_zero_of_refineMap_eq_zero_of_cocycle⟩ := discSubstitution_extends_semilinear X hK s g hs σ.toRingHom hg hσn he he'
  obtain ⟨U1, c1, hy1, n1, a1, b1, hU1, hex1⟩ := discSubstitution_extends_semilinear X hK s.inv g.symm hs' σ.symm.toRingHom hg' hσn' he' he''
  have hsg : ImageDisc X he'' = ImageDisc X he := rfl
  have hπ01 : ∀ j, DiscPermutation X s he he' (DiscPermutation X s.inv he' he'' j) = j := fun j => by
    show ImageDisc X he' (ImageDisc X he'' j) = j
    rw [hsg]; exact imageDisc_inv_imageDisc X s he he' j
  have hπ10 : ∀ j, DiscPermutation X s.inv he' he'' (DiscPermutation X s he he' j) = j := fun j => by
    show ImageDisc X he'' (ImageDisc X he' j) = j
    rw [hsg]; exact imageDisc_imageDisc_inv X s he he' j
  have id1 := discSubstitutionRingHom_comp_eq_self₂ X s s.inv (fun x => s.σ.symm_apply_apply x) _ _ hπ01 _ _ hσn hσn'
    (fun z => σ.symm_apply_apply z) U0 U1 hy0 hy1 hU0 hex1
  have id2 := discSubstitutionRingHom_comp_eq_self₂ X s.inv s (fun x => s.σ.apply_symm_apply x) _ _ hπ10 _ _ hσn' hσn
    (fun z => σ.apply_symm_apply z) U1 U0 hy1 hy0 hU1 eq_zero_of_refineMap_eq_zero_of_cocycle
  refine ⟨RingEquiv.ofRingHom (DiscSubstitutionRingHom S.C.toLr (DiscPermutation X s he he') σ.toRingHom U0 hy0 hσn)
    (DiscSubstitutionRingHom S.C.toLr (DiscPermutation X s.inv he' he'') σ.symm.toRingHom U1 hy1 hσn')
    (RingHom.ext id2) (RingHom.ext id1), fun x => (eq_zero_of_refineMap_eq_zero_of_cocycle x).symm,
    fun x => ⟨discSubstitutionRingHom_le hy0 hσn x, discSubstitutionRingHom_le hy1 hσn' x⟩, fun c => discSubstitutionRingHom_const₂ hy0 hσn c,
    isCoeffwiseContinuous_discSubstitutionRingHom hy0 hσn, isCoeffwiseContinuous_discSubstitutionRingHom hy1 hσn',
    ⟨_, U0, n0, a0, b0, fun x j m => by
      have := hasSum_substitutedCoeffFamily (π := DiscPermutation X s he he') hy0 hσn x j m; rw [← discSubstitutionRingHom_co hy0 hσn] at this; exact this⟩,
    ⟨_, U1, n1, a1, b1, fun x j m => by
      have := hasSum_substitutedCoeffFamily (π := DiscPermutation X s.inv he' he'') hy1 hσn' x j m; rw [← discSubstitutionRingHom_co hy1 hσn'] at this; exact this⟩⟩

end PadicSections.G.LocalCurveModels
