import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.Statement
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Existence
import Gln.ArtinConjecture.GaloisFields.Families.RamifiedDescent.GroupLemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.CharacterSumTransport
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertiaCharacterMatching
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (WD lf)

section perm
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem match_perm {U U0 : Fin n → WD x 1} {V V0 : WD x n} (h : WD.IsSum U 0 V) (h0 : WD.IsSum U0 0 V0)
    {X : GL (Fin n) ℂ} (hX : ∀ u : x.W, LocalCorrespondence.LF.deg u = 0 → V0.ρ u * X.val = X.val * V.ρ u) :
    ∃ U' : Fin n → WD x 1, WD.IsSum U' 0 V ∧ ∀ j u, LocalCorrespondence.LF.deg u = 0 → (U' j).ρ u 0 0 = (U0 j).ρ u 0 0 := by
  obtain ⟨J, hJ, h1, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  obtain ⟨J0, hJ0, h10, -⟩ := ArtinGaloisProofs.f42.sum_mat h0
  obtain ⟨a, rfl⟩ := hJ
  obtain ⟨b, rfl⟩ := hJ0
  let M : Matrix (Fin n) (Fin n) ℂ := b⁻¹.val * X.val * a.val
  have e : ∀ u, LocalCorrespondence.LF.deg u = 0 → Matrix.diagonal (fun k => (U0 k).ρ u 0 0) * M =
      M * Matrix.diagonal (fun k => (U k).ρ u 0 0) := fun u hu => by
    have e0 : Matrix.diagonal (fun k => (U0 k).ρ u 0 0) * b⁻¹.val = b⁻¹.val * V0.ρ u := by
      have := congrArg (fun A => b⁻¹.val * A * b⁻¹.val) (h10 u)
      simp only [← mul_assoc, Units.inv_mul, one_mul] at this
      rw [← this, mul_assoc _ b.val, Units.mul_inv, mul_one]
    calc _ = (Matrix.diagonal (fun k => (U0 k).ρ u 0 0) * b⁻¹.val) * X.val * a.val := by simp only [M, mul_assoc]
      _ = b⁻¹.val * (V0.ρ u * X.val) * a.val := by rw [e0]; simp only [mul_assoc]
      _ = b⁻¹.val * X.val * (V.ρ u * a.val) := by rw [hX u hu]; simp only [mul_assoc]
      _ = _ := by rw [h1 u]; simp only [M, mul_assoc]
  have hM : IsUnit M := (b⁻¹ * X * a).isUnit
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ k, M (σ k) k ≠ 0 := by
    by_contra hc
    push Not at hc
    have hd : M.det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      obtain ⟨k, hk⟩ := hc σ
      exact (congrArg (fun z => Equiv.Perm.sign σ • z) (Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ k) hk)).trans (smul_zero _)
    exact ((Matrix.isUnit_iff_isUnit_det M).1 hM).ne_zero hd
  refine ⟨fun j => U (σ.symm j), ArtinGaloisProofs.f42.sum_perm h σ.symm, fun j u hu => ?_⟩
  have := congrFun (congrFun (e u hu) j) (σ.symm j)
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (M j _)] at this
  have hne : M j (σ.symm j) ≠ 0 := by simpa using hσ (σ.symm j)
  exact (mul_right_cancel₀ hne this).symm

theorem val_mul (U : WD x 1) (g h : x.W) : U.ρ (g * h) 0 0 = U.ρ g 0 0 * U.ρ h 0 0 :=
  ArtinGaloisProofs.F8_blocks.weilCharacterValue_mul U g h

end perm

variable {B : Base} {K : Fld} [NumberField K] {w : RamanujanSelberg.Pl K}

theorem tw_char (η : Gal K →* ℂˣ) : ∃ E : (lf w).W →* ℂˣ, ∀ (i : Qb →+* (lf w).Kb) (u : (lf w).W) (g : AbsGaloisRat),
    RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilGroupImage i u g → galoisCharacterValue η g = E u := by
  obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.e_loc3.over_ex w
  refine ⟨η.comp (ArtinGaloisProofs.TotallyRamifiedTowerDescent.weilToGaloisHom hi0), fun i u g hi hg => ?_⟩
  obtain ⟨τ, hτ, hτe⟩ := ArtinGaloisProofs.TotallyRamifiedTowerDescent.over_conj hi0 hi
  have hc := ArtinGaloisProofs.e_loc3.img_uniq (ArtinGaloisProofs.TotallyRamifiedTowerDescent.img_conj hτe hg) (ArtinGaloisProofs.TotallyRamifiedTowerDescent.img_spec hi0 u)
  have hgK : g ∈ Gal K := by
    have hm : τ * g * τ⁻¹ ∈ Gal K := by rw [hc]; exact (ArtinGaloisProofs.TotallyRamifiedTowerDescent.img hi0 u).2
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hτ) hm) hτ
  have h1 : ArtinGaloisProofs.TotallyRamifiedTowerDescent.weilToGaloisHom hi0 u = (⟨τ, hτ⟩ : Gal K) * ⟨g, hgK⟩ * (⟨τ, hτ⟩ : Gal K)⁻¹ := Subtype.ext hc.symm
  rw [galoisCharacterValue, dif_pos hgK, MonoidHom.comp_apply, h1, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

theorem eul {n : ℕ} (η : Gal K →* ℂˣ) {φ : RamanujanSelberg.G K n → ℂ} {U : Fin n → WD (lf w) 1} {θ : Fin n → (lf w).W → ℂ}
    (hθ : ∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ j u)
    (hU : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → LocalCorrespondence.WD.IsSum U 0 V)
    (i : Qb →+* (lf w).Kb) (Φ : (lf w).W) (g : AbsGaloisRat) (hi : RegularReciprocity.St.Over w i) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (hg : RegularReciprocity.St.IsWeilGroupImage i Φ g) :
    EulTw B w φ η (∏ j with (∀ u g', LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u g' → θ j u * galoisCharacterValue η g' = 1),
      (1 - Polynomial.C (B.iC.symm ((U j).ρ Φ 0 0 * galoisCharacterValue η g)) * Polynomial.X)) := by
  obtain ⟨E, hE⟩ := tw_char (w := w) η
  intro ar ε r hL V hV
  refine ⟨U, hU ar ε r hL V hV, fun i' Φ' g' hi' hΦ' hg' => ?_⟩
  refine Finset.prod_congr (Finset.filter_congr fun j _ => ?_) fun j hj => ?_
  · constructor
    · intro h u s hu hs
      obtain ⟨s0, hs0, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi u
      rw [hθ j u hu, hE i' u s hi' hs, ← hE i u s0 hi hs0]
      exact h u s0 hu hs0
    · intro h u s hu hs
      obtain ⟨s0, hs0, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi' u
      rw [hE i u s hi hs, ← hE i' u s0 hi' hs0, ← hθ j u hu]
      exact h u s0 hu hs0
  · have hj' := (Finset.mem_filter.1 hj).2
    rw [hE i Φ g hi hg, hE i' Φ' g' hi' hg']
    obtain ⟨u, rfl⟩ : ∃ u, Φ = u * Φ' := ⟨Φ * Φ'⁻¹, (inv_mul_cancel_right Φ Φ').symm⟩
    rw [ArtinGaloisProofs.F8_blocks.deg_mul] at hΦ
    have hu : LocalCorrespondence.LF.deg u = 0 := by omega
    obtain ⟨s, hs, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi' u
    have h1 := hj' u s hu hs
    rw [hE i' u s hi' hs] at h1
    have e : (U j).ρ (u * Φ') 0 0 * (E (u * Φ') : ℂ) = (U j).ρ Φ' 0 0 * (E Φ' : ℂ) := by
      rw [val_mul, MonoidHom.map_mul E, Units.val_mul, mul_mul_mul_comm, h1, one_mul]
    rw [e]

end ArtinGaloisProofs.InertiaCharacterMatching
