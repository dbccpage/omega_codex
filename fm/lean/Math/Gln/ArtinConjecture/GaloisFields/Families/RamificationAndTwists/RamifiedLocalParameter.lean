import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.CharacterSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Line
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Polynomial
noncomputable section
namespace ArtinGaloisProofs.RamifiedTwistDegree
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (WD lf)

abbrev ChK (K K' : Fld) : Type := {η : Gal K →* ℂˣ // ∀ g : Gal K, g.1 ∈ Gal K' → η g = 1}

variable {B : Base} {K K' : Fld} {w : RamanujanSelberg.Pl K}

theorem mem_gal_of_characterValue_ne_zero {η : Gal K →* ℂˣ} {g : AbsGaloisRat} (h : galoisCharacterValue η g ≠ 0) : g ∈ Gal K := by
  by_contra hg
  exact h (by simp [galoisCharacterValue, hg])

theorem characterValue_ne_zero₃ [NumberField K] (η : Gal K →* ℂˣ) {i : Qb →+* (lf w).Kb} {u : (lf w).W} {g : AbsGaloisRat} (hi : RegularReciprocity.St.Over w i)
    (hg : RegularReciprocity.St.IsWeilGroupImage i u g) : galoisCharacterValue η g ≠ 0 := by
  obtain ⟨E, hE⟩ := ArtinGaloisProofs.InertiaCharacterMatching.tw_char (w := w) η
  rw [hE i u g hi hg]
  exact (E u).ne_zero

theorem natDegree_factor {F : Type} [Field F] {a : F} (ha : a ≠ 0) : (1 - Polynomial.C a * Polynomial.X : F[X]).natDegree = 1 := by
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;> rw [Polynomial.natDegree_C_mul_X a ha]
  simp

theorem prod_pos {F : Type} [Field F] {ι : Type} (s : Finset ι) (a : ι → F) (ha : ∀ j ∈ s, a j ≠ 0) (hs : s.Nonempty) :
    0 < (∏ j ∈ s, (1 - Polynomial.C (a j) * Polynomial.X)).natDegree := by
  rw [Polynomial.natDegree_prod _ _ fun j hj h0 => by simpa using congrArg (fun p => p.coeff 0) h0]
  obtain ⟨j, hj⟩ := hs
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (1 - Polynomial.C (a j) * Polynomial.X).natDegree) (fun _ _ => Nat.zero_le _) hj)
  rw [natDegree_factor (ha j hj)]
  exact Nat.one_pos


theorem loc [NumberField K] {n : ℕ} (hn : 0 < n) (hllc : LocalCorrespondence.LLC) {φ : RamanujanSelberg.G K n → ℂ} (hcu : IsAlmostSphericalCuspForm φ)
    (hD : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin n → WD (lf w) 1, WD.IsSum U 0 V ∧
      ∀ j, ∃ η : ChK K K', ∀ (i : Qb →+* (lf w).Kb) u s, RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s →
        (U j).ρ u 0 0 = galoisCharacterValue η.1 s)
    (hnu : ¬ UnrAt w φ) {R : Type*} [Semiring R] (H : ChK K K' → R[X])
    (hH : ∀ η P, EulTw B w φ η.1 P → (H η).natDegree = P.natDegree) :
    ∃ η : ChK K K', (∃ g, η.1 g ≠ 1) ∧ 0 < (H η).natDegree := by
  by_cases hex : ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r
  swap
  · exfalso
    have hv : ∀ P, EulTw B w φ (1 : Gal K →* ℂˣ) P := fun P ar ε r hL => absurd ⟨ar, ε, r, hL⟩ hex
    let η1 : ChK K K' := ⟨1, fun _ _ => rfl⟩
    have h1 := hH η1 1 (hv 1)
    have h2 := hH η1 Polynomial.X (hv _)
    rw [Polynomial.natDegree_one] at h1
    rw [Polynomial.natDegree_X] at h2
    omega
  obtain ⟨ar, ε, r, hL⟩ := hex
  obtain ⟨V0, hV0⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn φ hcu.1 hcu.2 r w
  obtain ⟨U, hU, hη⟩ := hD ar ε r hL V0 hV0
  have hProdUOperators : ∀ ar' ε' r', LocalCorrespondence.IsLocalLanglandsData ar' ε' r' → ∀ W, ArtinGalois.Aut.HasFiniteLocalParameter r' w φ W → WD.IsSum U 0 W := by
    intro ar' ε' r' hL' W hW
    obtain ⟨σ, hσ, hiso⟩ := hW
    have hW' : ArtinGalois.Aut.HasFiniteLocalParameter r w φ W :=
      ⟨σ, hσ, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_trans (hllc.2.2.2.2.2.1 ar ε r ar' ε' r' hL hL' _ _ σ) hiso⟩
    exact ArtinGaloisProofs.F8f_ord.sum_iso hU (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique hn φ hcu.1 hL w W V0 hW' hV0)
  obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.e_loc3.over_ex w
  obtain ⟨Φ0, hΦ0⟩ := (hllc.2.1.1 (lf w)).2.2
  obtain ⟨g0, hg0, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi0 Φ0
  obtain ⟨j, hj⟩ : ∃ j, ¬ (U j).Unr := by
    by_contra hc
    push Not at hc
    have hV : V0.Unr := ArtinGaloisProofs.LocalParameterResInd.unr_sum hU hc
    refine hnu ⟨(V0.ρ Φ0).charpoly.roots,
      ((ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds).2 K n φ hn hcu ar ε r hL w V0 _ hV0).2 ⟨hV, fun Φ hΦ => ?_⟩⟩
    have hu : LocalCorrespondence.LF.deg (Φ * Φ0⁻¹) = 0 := by
      have := ArtinGaloisProofs.F8_blocks.deg_mul (Φ * Φ0⁻¹) Φ0
      rw [inv_mul_cancel_right] at this
      omega
    have e : V0.ρ Φ = V0.ρ Φ0 := by
      calc V0.ρ Φ = V0.ρ ((Φ * Φ0⁻¹) * Φ0) := by rw [inv_mul_cancel_right]
        _ = V0.ρ Φ0 := by rw [map_mul, ((ArtinGaloisProofs.LocalParameterResInd.unr_iff V0).1 hV).2 _ hu, one_mul]
    rw [e]
  rw [ArtinGaloisProofs.f43.unr_iff] at hj
  push Not at hj
  obtain ⟨u, hu, hne⟩ := hj
  obtain ⟨η, hηj⟩ := hη j
  obtain ⟨s, hs, hsK⟩ := ArtinGaloisProofs.e_loc3.img_ex hi0 u
  have hne' : η.1 ⟨s, hsK⟩ ≠ 1 := by
    intro h1
    apply hne
    rw [hηj i0 u s hi0 hu hs]
    simp [galoisCharacterValue, hsK, h1]
  let η' : ChK K K' := ⟨η.1⁻¹, fun g hg => by simp [η.2 g hg]⟩
  refine ⟨η', ⟨⟨s, hsK⟩, by simpa [η'] using hne'⟩, ?_⟩
  have hE := ArtinGaloisProofs.InertiaCharacterMatching.eul (B := B) η'.1 (θ := fun j u => (U j).ρ u 0 0) (fun _ _ _ => rfl) hProdUOperators i0 Φ0 g0
    hi0 hΦ0 hg0
  rw [hH η' _ hE]
  apply prod_pos
  · intro j' _
    refine (map_ne_zero B.iC.symm).2 (mul_ne_zero ?_ (characterValue_ne_zero₃ η'.1 hi0 hg0))
    intro h0
    have := ArtinGaloisProofs.InertiaCharacterMatching.val_mul (U j') Φ0 Φ0⁻¹
    rw [mul_inv_cancel, map_one, h0, zero_mul] at this
    simp at this
  · refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u' g' hu' hg' => ?_⟩⟩
    show (U j).ρ u' 0 0 * galoisCharacterValue η'.1 g' = 1
    rw [hηj i0 u' g' hi0 hu' hg']
    have hg'K := mem_gal_of_characterValue_ne_zero (characterValue_ne_zero₃ η.1 hi0 hg')
    simp [galoisCharacterValue, hg'K, η']

end ArtinGaloisProofs.RamifiedTwistDegree
