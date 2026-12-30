import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.InducedSubstitution
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.Statement
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6H
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] {L : Lr r ℂ_[l] K}
  {π : Equiv.Perm (Fin (r + 1))} {U : Kˣ} {c : ℝ}

theorem discSubstitutionRingHom_const (hy : UnitZpowCoeffBounds L c U) (s : ℂ_[l]) :
    DiscSubstitutionRingHom L π (RingHom.id _) U hy (fun z => rfl) (L.c s) = L.c s := by
  apply laurentCoeff_injective₂ L
  funext j m
  rw [discSubstitutionRingHom_co]
  have h := hasSum_substitutedCoeffFamily (π := π) (φ := RingHom.id ℂ_[l]) hy (fun z => rfl) (L.c s) j m
  have h2 : HasSum (fun n : ℤ => if n = 0 then s * L.co ((U ^ (0 : ℤ) : Kˣ) : K) j m else 0)
      (s * L.co ((U ^ (0 : ℤ) : Kˣ) : K) j m) := hasSum_ite_eq 0 _
  have e := h.unique (h2.congr_fun (fun n => ?_))
  · rw [e, zpow_zero, Units.val_one, laurentCoeff_one₂, laurentCoeff_const]
    split_ifs <;> simp
  · rw [RingHom.id_apply, laurentCoeff_const]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]

theorem isCoeffwiseContinuous_comp {f g : K → K} (hf : IsCoeffwiseContinuous L f) (hg : IsCoeffwiseContinuous L g) (hfle : ∀ x, ‖f x‖ ≤ ‖x‖) :
    IsCoeffwiseContinuous L (g ∘ f) := by
  intro x y M hM ht hcv
  obtain ⟨ht', hcv'⟩ := hf x y M hM ht hcv
  exact hg (fun k => f (x k)) (f y) M (fun k => (hfle _).trans (hM k)) ht' hcv'

theorem coeff_pow_eq_single_neg (j : Fin (r + 1)) {x : K} (hx : L.co x j = Pi.single (-1) 1) (n : ℕ) :
    L.co (x ^ n) j = Pi.single (-(n : ℤ)) 1 := by
  induction n with
  | zero =>
    funext m; rw [pow_zero, laurentCoeff_one₂]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]; push_cast; rw [neg_zero, Pi.single_eq_of_ne hm]
  | succ n ih =>
    funext m
    rw [pow_succ, mul_comm, coeff_parameterInv_mul_shift L j hx, ih]
    by_cases hm : m = -(n + 1)
    · subst hm; push_cast; simp
    · push_cast
      rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne hm]

theorem coeff_zpow_eq_single (j : Fin (r + 1)) (V : Kˣ) (hV : L.co (V : K) j = Pi.single 1 1) (n : ℤ) :
    L.co ((V ^ n : Kˣ) : K) j = Pi.single n 1 := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, coeff_pow_eq_single L j hV]
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val,
      coeff_pow_eq_single_neg j (coeff_inv_eq_single_neg_one L j hV (Units.mul_inv V)) (k + 1), Int.negSucc_eq]
    push_cast; ring_nf

end O6H

section O6H2
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] {L : Lr r ℂ_[l] K}
  {π : Equiv.Perm (Fin (r + 1))} {U : Kˣ} {c : ℝ}

theorem hasSum_coeff_discSubstitutionRingHom (hy : UnitZpowCoeffBounds L c U) (x : K) (j : Fin (r + 1)) (m : ℤ) :
    HasSum (fun n : ℤ => L.co x (π j) n * L.co ((U ^ n : Kˣ) : K) j m)
      (L.co (DiscSubstitutionRingHom L π (RingHom.id _) U hy (fun z => rfl) x) j m) := by
  rw [discSubstitutionRingHom_co]
  have h5 := hasSum_substitutedCoeffFamily (π := π) (φ := RingHom.id ℂ_[l]) hy (fun z => rfl) x j m
  simp only [RingHom.id_apply] at h5
  exact h5

theorem coeff_discSubstitutionRingHom_discMonomial (hy : UnitZpowCoeffBounds L c U) (i : Fin (r + 1)) (n : ℤ) (j : Fin (r + 1)) (m : ℤ) :
    L.co (DiscSubstitutionRingHom L π (RingHom.id _) U hy (fun z => rfl) (DiscMonomial L i n)) j m =
      if π j = i then L.co ((U ^ n : Kˣ) : K) j m else 0 := by
  have h := hasSum_coeff_discSubstitutionRingHom (π := π) hy (DiscMonomial L i n) j m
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

end O6H2

section O6H3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem discSubstitutionRingHom_comp_eq_self (s0 s1 : ConstantPreservingAut₃ Ω F) (hs10 : ∀ x, s1.σ (s0.σ x) = x) (π0 π1 : Equiv.Perm (Fin (r + 1)))
    (hπ : ∀ j, π0 (π1 j) = j) (U0 U1 : Kˣ) {c0 c1 : ℝ} (hy0 : UnitZpowCoeffBounds C.toLr c0 U0) (hy1 : UnitZpowCoeffBounds C.toLr c1 U1)
    (hU0 : ∀ j, C.co (U0 : K) j = C.co (X.ex (s0.σ (X.ta (π0 j)))) j)
    (hex1 : ∀ a, DiscSubstitutionRingHom C.toLr π1 (RingHom.id _) U1 hy1 (fun z => rfl) (X.ex a) = X.ex (s1.σ a)) (x : K) :
    DiscSubstitutionRingHom C.toLr π1 (RingHom.id _) U1 hy1 (fun z => rfl) (DiscSubstitutionRingHom C.toLr π0 (RingHom.id _) U0 hy0 (fun z => rfl) x) = x := by
  obtain ⟨ζ0, hζ0⟩ : ∃ f : K →+* K, f = DiscSubstitutionRingHom C.toLr π0 (RingHom.id _) U0 hy0 (fun z => rfl) := ⟨_, rfl⟩
  obtain ⟨ζ1, hζ1⟩ : ∃ f : K →+* K, f = DiscSubstitutionRingHom C.toLr π1 (RingHom.id _) U1 hy1 (fun z => rfl) := ⟨_, rfl⟩
  rw [← hζ0, ← hζ1]
  rw [← hζ1] at hex1
  have hs1 : ∀ x j m, HasSum (fun n : ℤ => C.co x (π1 j) n * C.co ((U1 ^ n : Kˣ) : K) j m) (C.co (ζ1 x) j m) := by
    intro x j m; rw [hζ1]; exact hasSum_coeff_discSubstitutionRingHom hy1 x j m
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
    · have := isCoeffwiseContinuous_comp (isCoeffwiseContinuous_discSubstitutionRingHom (π := π0) (φ := RingHom.id ℂ_[l]) hy0 (fun z => rfl))
        (isCoeffwiseContinuous_discSubstitutionRingHom (π := π1) (φ := RingHom.id ℂ_[l]) hy1 (fun z => rfl)) (discSubstitutionRingHom_le (π := π0) (φ := RingHom.id ℂ_[l]) hy0 (fun z => rfl))
      rw [hζ0, hζ1]; exact this
    · intro s; simp only [RingHom.coe_comp, Function.comp]
      rw [hζ0, hζ1, discSubstitutionRingHom_const, discSubstitutionRingHom_const]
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
        rw [hζ0, coeff_discSubstitutionRingHom_discMonomial, if_pos (hπ j')]
      · rw [Pi.single_eq_of_ne hj]
        refine h1.unique (hasSum_zero.congr_fun (fun k' => ?_))
        rw [hζ0, coeff_discSubstitutionRingHom_discMonomial, if_neg (by rw [hπ j']; exact hj), zero_mul]
  exact hψ x

end O6H3

theorem existsSubstitutionExtension_isAwayFromConstantTerms (hL1 : L1) : ExistsSubstitutionExtension := by
  intro l r f _ k ρ R Ω κ F _ _ _ _ _ P b M τ S X s hs ht _
  have hK : IsCompleteUltrametricRing S.K := (hL1 r ℂ_[l] S.K S.C.toLr).1
  have he := preservesIntegralConstants_of_OnK_one hs ht
  obtain ⟨hs', ht'⟩ := OnK_inv_one_and_fixes_t hs ht
  have he' : PreservesIntegralConstants b M.t s.inv.σ := preservesIntegralConstants_of_OnK_one hs' ht'
  obtain ⟨hs'', ht''⟩ := OnK_inv_one_and_fixes_t hs' ht'
  have he'' : PreservesIntegralConstants b M.t s.inv.inv.σ := preservesIntegralConstants_of_OnK_one hs'' ht''
  obtain ⟨U0, c0, hy0, n0, a0, b0, hU0, eq_zero_of_refineMap_eq_zero_of_cocycle⟩ := exists_discSubstitution_expansion_eq X hK s hs he he'
  obtain ⟨U1, c1, hy1, n1, a1, b1, hU1, hex1⟩ := exists_discSubstitution_expansion_eq X hK s.inv hs' he' he''
  have hsg : ImageDisc X he'' = ImageDisc X he := rfl
  have hπ01 : ∀ j, DiscPermutation X s he he' (DiscPermutation X s.inv he' he'' j) = j := fun j => by
    show ImageDisc X he' (ImageDisc X he'' j) = j
    rw [hsg]; exact imageDisc_inv_imageDisc X s he he' j
  have hπ10 : ∀ j, DiscPermutation X s.inv he' he'' (DiscPermutation X s he he' j) = j := fun j => by
    show ImageDisc X he'' (ImageDisc X he' j) = j
    rw [hsg]; exact imageDisc_imageDisc_inv X s he he' j
  have id1 := discSubstitutionRingHom_comp_eq_self X s s.inv (fun x => s.σ.symm_apply_apply x) _ _ hπ01 U0 U1 hy0 hy1 hU0 hex1
  have id2 := discSubstitutionRingHom_comp_eq_self X s.inv s (fun x => s.σ.apply_symm_apply x) _ _ hπ10 U1 U0 hy1 hy0 hU1 eq_zero_of_refineMap_eq_zero_of_cocycle
  refine ⟨RingEquiv.ofRingHom (DiscSubstitutionRingHom S.C.toLr (DiscPermutation X s he he') (RingHom.id _) U0 hy0 (fun z => rfl))
    (DiscSubstitutionRingHom S.C.toLr (DiscPermutation X s.inv he' he'') (RingHom.id _) U1 hy1 (fun z => rfl))
    (RingHom.ext id2) (RingHom.ext id1), fun x => (eq_zero_of_refineMap_eq_zero_of_cocycle x).symm,
    fun x => ⟨discSubstitutionRingHom_le hy0 (fun z => rfl) x, discSubstitutionRingHom_le hy1 (fun z => rfl) x⟩, fun c => discSubstitutionRingHom_const hy0 c,
    isCoeffwiseContinuous_discSubstitutionRingHom hy0 (fun z => rfl), isCoeffwiseContinuous_discSubstitutionRingHom hy1 (fun z => rfl),
    ⟨_, U0, n0, a0, b0, fun x j m => hasSum_coeff_discSubstitutionRingHom hy0 x j m⟩, ⟨_, U1, n1, a1, b1, fun x j m => hasSum_coeff_discSubstitutionRingHom hy1 x j m⟩⟩

end PadicSections.G.LocalCurveModels
