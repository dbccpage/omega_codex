import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.ConjugatesAndProducts
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.ToricQuotient
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Parts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix Family Family.Varieties Motives Polynomial Filter Topology
open Reduction (IsIsometry exists_isometry mem_fieldRange_of_isAlgebraic eq_zero_of_span_eq_top
  eq_zero_of_orthogonal)
open Reduction.Fock (toReal toReal_apply)

namespace Tropical
variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {σ : ℂ ≃+* ℂ} {γ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[2]}

theorem exists_carries_of_isTateMatrix (hγ : IsTateMatrix σ Ω Ω γ) (a : ℕ) (m : Fin (g + g) → ℤ) :
    ∃ m' : Fin (g + g) → ℤ,
      (fun i => (m' i : ZMod (2 ^ a))) = γ.map (PadicInt.toZModPow a) *ᵥ (fun i => (m i : ZMod (2 ^ a))) ∧
      Carries σ Ω Ω (toReal fun i => m i / 2 ^ a) (toReal fun i => m' i / 2 ^ a) := by
  obtain ⟨m', hm⟩ := exists_intCast_eq (γ.map (PadicInt.toZModPow (a + 3)) *ᵥ fun i => (m i : ZMod (2 ^ (a + 3))))
  have point (m : Fin (g + g) → ℤ) : torsionPoint Ω (2 ^ (a + 3)) m = coord Ω (toReal fun i => m i / 2 ^ a) :=
    congrArg (coord Ω) (funext fun i => by rw [toReal_apply]; push_cast; field_simp; ring)
  refine ⟨m', funext fun i => ?_, by simpa only [point, Carries] using hγ _ m m' hm⟩
  have := congrArg (ZMod.castHom (pow_dvd_pow 2 (a.le_add_right 3)) (ZMod (2 ^ a))) (congrFun hm i)
  rw [← PadicInt.zmod_cast_comp_toZModPow _ _ (a.le_add_right 3)]
  simpa only [mulVec, dotProduct, map_sum, _root_.map_mul, _root_.map_intCast, Matrix.map_apply,
    RingHom.comp_apply] using this

theorem isIsometry_of_isTateMatrix (ι : ℂ →+* ℂ_[2]) (hΩ : IsPeriodMatrix Ω) (hσ : ∀ z, ‖ι (σ z)‖ = ‖ι z‖)
    (k : IsConjugate σ Ω Ω) (hγ : IsTateMatrix σ Ω Ω γ) : IsIsometry (distSq ι Ω) γ := by
  intro a m m' hm
  obtain ⟨n, hn, carries⟩ := exists_carries_of_isTateMatrix hγ a m
  choose l hl using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (hn.trans hm.symm) i)
  refine ((isTriadic_distSq ι norm_three_eq_one hΩ).periodic.eq l fun i => ?_).trans
    (distSq_eq_of_carries ι hΩ hΩ hσ k norm_three_eq_one carries)
  rw [eq_add_of_sub_eq' (hl i)]
  push_cast
  field_simp

theorem exists_finset_tate_two (hΩ : IsPeriodMatrix Ω) (a : ℕ) :
    ∃ T : Finset ℂ, (∀ z ∈ T, IsAlgebraic (moduliField Ω) z) ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ T, σ z = z) →
      IsConjugate σ Ω Ω ∧ ∀ γ, IsTateMatrix (l := 2) σ Ω Ω γ → γ.map (PadicInt.toZModPow a) = 1 := by
  obtain ⟨T, algebraic, H⟩ := exists_finset_tate (l := 3) (by decide) hΩ 0
  let x (j : Fin (g + g)) := toReal fun i => (Pi.single j 1 : Fin (g + g) → ℤ) i / 2 ^ a
  refine ⟨T ∪ Finset.univ.image fun s : _ × _ × _ => coord Ω (x s.1) s.2.1 / coord Ω (x s.1) s.2.2, ?_⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ, true_implies, Prod.forall]
  refine ⟨⟨algebraic, fun j => isAlgebraic_coord hΩ _ _⟩, fun σ hσ => ⟨(H σ hσ.1).1, fun γ hγ => ?_⟩⟩
  ext i j
  obtain ⟨m, hm, carries⟩ := exists_carries_of_isTateMatrix hγ a (Pi.single j 1)
  obtain ⟨n, hn⟩ := (coord_eq_smul_iff hΩ _ (x j)).1 (Profinite.proportional_of_carries hΩ carries
    (proportional_of_map_ratio (coord_ne_zero hΩ _) (hσ.2 j)))
  have : ((Pi.single j 1 : Fin (g + g) → ℤ) i : ZMod (2 ^ a)) = m i := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨4 * n i, Int.cast_injective (α := ℝ) ?_⟩
    push_cast
    simp only [← hn i, x, toReal_apply]
    push_cast
    field_simp
  simpa [mulVec, dotProduct, Pi.single_apply, one_apply] using (this.trans (congrFun hm i)).symm

end Tropical

private theorem localGalois_le_global : localGalois 2 ≤ globalGalois (PadicAlgCl 2) :=
  le_iInf fun c => le_principal_iff.2 <|
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[2]) c).mem_nhds (one_mem _)

open Tropical in
theorem partsHaveGoodReduction : PartsHaveGoodReduction := by
  intro ι j S V _ _ R A hj rank spans
  have hΩ := A.isPeriodMatrix
  have h₃ := norm_three_eq_one
  set P := minpoly ℚ (A.φ.map (Int.cast : ℤ → ℚ)) with hP
  have kills : aeval (A.φ.map (Int.cast : ℤ → PadicAlgCl 2))
      (P.map (algebraMap ℚ (PadicAlgCl 2))) = 0 := by
    rw [aeval_map_algebraMap, show A.φ.map (Int.cast : ℤ → PadicAlgCl 2) =
      (Algebra.ofId ℚ (PadicAlgCl 2)).mapMatrix (A.φ.map Int.cast) by ext; simp,
      aeval_algHom_apply, hP, minpoly.aeval, map_zero]
  have root : (P.map (algebraMap ℚ (PadicAlgCl 2))).IsRoot A.eigenvalue := by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := PadicAlgCl 2) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have ne : A.incl v ≠ 0 := (map_ne_zero_iff _ A.injective).2 hv
    have := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℚ (PadicAlgCl 2)))
      (f := toLinAlgEquiv' (A.φ.map Int.cast))
      ⟨Module.End.mem_eigenspace_iff.2 ((A.mem_range _).1 ⟨v, rfl⟩), ne⟩
    rw [aeval_algHom_apply, kills, map_zero] at this
    exact (smul_eq_zero_iff_left ne).1 this.symm
  suffices distSq ι.toRingHom A.Ω = 0 from (goodReduction_iff_distSq _ h₃ hΩ).2 (congrFun this)
  by_contra bad
  obtain ⟨a, w, ne, hw, fixed⟩ := exists_fixed_eigenvector (isFlat_distSq _ h₃ hΩ) bad
    (isDivisible_distSq _ h₃ hΩ 2 two_ne_zero) (isLipschitz_distSq _ h₃ hΩ hΩ A.isHom) A.irreducible
    (minpoly.aeval _ _) (θ := A.eigenvalue) (by rwa [← eval_map_algebraMap])
  obtain ⟨T, algebraic, trivial⟩ := exists_finset_tate_two hΩ a
  have mem (z : ℂ) (hz : z ∈ T) : z ∈ j.fieldRange := by
    refine mem_fieldRange_of_isAlgebraic j ?_ (algebraic z hz)
    rintro x (hx | ⟨β, β', rfl⟩) <;>
      refine mem_fieldRange_of_isAlgebraic j (Set.image_subset_range j S) ?_
    · exact .of_pow (n := 32) (by norm_num) (by rw [Set.mem_ofPred.1 hx]; exact isAlgebraic_one)
    · exact A.isDefinedOver β β'
  have near : ∀ᶠ σ in globalGalois (PadicAlgCl 2), ∀ z ∈ T, ∃ c, j c = z ∧ σ c = c :=
    (eventually_all_finset T).2 fun z hz => (mem z hz).elim fun c hc =>
      mem_iInf_of_mem c (mem_principal.2 fun σ hσ => ⟨c, hc, hσ⟩)
  have fixes : ∀ᶠ σ in localGalois 2, ∀ v, w ⬝ᵥ A.incl (R σ v) = w ⬝ᵥ A.incl v := by
    refine eventually_map.2 <| (eventually_map.1 <|
      (near.and A.equivariant).filter_mono localGalois_le_global).mono ?_
    rintro σ ⟨hT, hσ⟩ v
    obtain ⟨τ, norm, extension⟩ := exists_isometry σ
    have above (c) : ((ι.trans τ).trans ι.symm) (j c) = j (σ.toRingEquiv c) :=
      ι.injective (by simp [hj, extension])
    obtain ⟨γ, hγ, acts⟩ := hσ _ above
    rw [acts, dotProduct_mulVec]
    obtain ⟨conjugate, one⟩ := trivial ((ι.trans τ).trans ι.symm) fun z hz => by
      obtain ⟨c, rfl, hc⟩ := hT z hz
      rw [above, hc]
    exact congrArg (· ⬝ᵥ _) (fixed γ (isIsometry_of_isTateMatrix _ hΩ (by simp [norm]) conjugate hγ) (one γ hγ))
  have zero := eq_zero_of_span_eq_top rank (spans _ fixes)
    (f := dotProductBilin (PadicAlgCl 2) (PadicAlgCl 2) w ∘ₗ A.incl) (by rintro _ ⟨σ, hσ, rfl⟩; exact hσ)
  refine ne <| eq_zero_of_orthogonal A.irreducible.separable.map kills root hw fun x hx => ?_
  obtain ⟨v, rfl⟩ := (A.mem_range x).2 hx
  exact LinearMap.congr_fun zero v

end MainClauses.AnabelianReciprocity.ProP.Two
