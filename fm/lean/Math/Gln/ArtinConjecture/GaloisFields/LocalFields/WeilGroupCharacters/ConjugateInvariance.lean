import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5e_conj
open LocalCorrespondence

theorem cont_aut {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (hn : 0 < j.deg) (t : y.K ≃+* y.K)
    (ht : ∀ b, t (j.f b) = j.f b) : Continuous t := by
  letI := j.f.toAlgebra
  haveI : ContinuousSMul x.K y.K := ⟨(j.cont.comp continuous_fst).mul continuous_snd⟩
  haveI : FiniteDimensional x.K y.K := FiniteDimensional.of_finrank_pos hn
  let L : y.K →ₗ[x.K] y.K :=
    { toFun := t
      map_add' := fun a b => map_add t a b
      map_smul' := fun c b => by
        show t (j.f c * b) = j.f c * t b
        rw [map_mul, ht] }
  exact L.continuous_of_finiteDimensional

theorem iso_aut {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (hn : 0 < j.deg) (t : y.K ≃+* y.K)
    (ht : ∀ b, t (j.f b) = j.f b) (b : y.K) : ‖t b‖ = ‖b‖ :=
  (LocalCorrespondence.model_aux_statement_holds y y t (cont_aut j hn t ht)).1 b

theorem congr_aut {y : LocalCorrespondence.LF} (ϖ : y.Kˣ) (m : ℕ) (t : y.K ≃+* y.K) (hi : ∀ b, ‖t b‖ = ‖b‖) {z : y.K}
    (h : ArtinGalois.EllipticPrimeRank.Congr y ϖ m z) : ArtinGalois.EllipticPrimeRank.Congr y ϖ m (t z) := by
  unfold ArtinGalois.EllipticPrimeRank.Congr at h ⊢
  rwa [← map_one t, ← map_sub, hi]

theorem deg_eq {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {y : LocalCorrespondence.LF} {w w' : y.W}
    (h : ‖(a y w' : y.K)‖ = ‖(a y w : y.K)‖) : LocalCorrespondence.LF.deg w' = LocalCorrespondence.LF.deg w := by
  rw [(ha y).2.1, (ha y).2.1] at h
  have hq : (1 : ℝ) < (y.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ y.v
  exact zpow_right_injective₀ (by linarith) hq.ne' h

theorem inv_iter {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {y : LocalCorrespondence.LF} (χ : LocalCorrespondence.WD y 1) (ϖ : y.Kˣ) (m : ℕ) (t : y.K ≃+* y.K)
    (hi : ∀ b, ‖t b‖ = ‖b‖)
    (h : ∀ w w' : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ m (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → (a y w' : y.K) = t (a y w) →
      χ.ρ w = χ.ρ w')
    (k : ℕ) : ∀ w w' : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ m (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 →
      (a y w' : y.K) = (⇑t)^[k + 1] (a y w) → χ.ρ w = χ.ρ w' := by
  induction k with
  | zero => intro w w' hc hd e; exact h w w' hc hd (by simpa using e)
  | succ k ih =>
    intro w w' hc hd e
    obtain ⟨u, hu⟩ := (ha y).1 (Units.map (t : y.K →* y.K) (a y w))
    have hu' : (a y u : y.K) = t (a y w) := by rw [hu]; rfl
    have hcu : ArtinGalois.EllipticPrimeRank.Congr y ϖ m (a y u : y.K) := by rw [hu']; exact congr_aut ϖ m t hi hc
    have hdu : LocalCorrespondence.LF.deg u = 0 := by rw [deg_eq ha (w := w) (w' := u) (by rw [hu', hi]), hd]
    refine (h w u hc hd hu').trans (ih u w' hcu hdu ?_)
    rw [hu', e]
    exact Function.iterate_succ_apply _ _ _

end ArtinGaloisProofs.a5e_conj

theorem ArtinGalois.EllipticWhittakerLocal.e3Conj_holds : ArtinGalois.EllipticWhittakerLocal.E3Conj := by
  unfold ArtinGalois.EllipticWhittakerLocal.E3Conj ArtinGalois.EllipticWhittakerLocal.InducingCharacterConjugatesDiffer
  intro hCond hTw hNC hInd hGen a εf rr hL hAll hSan hNat x y n e σ j χ ϖ hp hodd hell hdeg hq hϖ hex hχ ϖ' hϖ' t ht hne
  by_contra hcon
  push_neg at hcon
  have ha : LocalCorrespondence.IsArt a := hL.1
  have hn : 1 ≤ n := hp.one_le
  have hU : ArtinGalois.EllipticWhittakerLocal.UnrExt j n := ⟨hdeg, hn, hq⟩
  have hpos : 0 < j.deg := by omega
  have hi : ∀ b, ‖t b‖ = ‖b‖ := ArtinGaloisProofs.a5e_conj.iso_aut j hpos t ht
  obtain ⟨h1, -⟩ := hCond a εf rr hL hAll hSan hNat x y n e σ j χ ϖ hp hodd hell hdeg hq hϖ hex hχ ϖ' hϖ'
  obtain ⟨μ, hμc, hμt, hμ⟩ := hNC a εf rr hL hAll hSan hNat x y j n e χ ϖ ϖ' hU hell.1 hϖ hϖ' h1 (by
    intro t' ht' w w' hc hd e'
    obtain ⟨k, hk⟩ := hGen x y j n hU hp t t' ht ht' hne
    rw [hk] at e'
    cases k with
    | zero =>
      have e2 : a y w' = a y w := Units.ext e'
      have hdw : LocalCorrespondence.LF.deg w' = 0 := by rw [ArtinGaloisProofs.a5e_conj.deg_eq ha (w := w) (w' := w') (by rw [e2]), hd]
      obtain ⟨u, hu⟩ := (ha y).1 (Units.map (t : y.K →* y.K) (a y w))
      have hu' : (a y u : y.K) = t (a y w) := by rw [hu]; rfl
      rw [hcon w u hc hd hu', hcon w' u (by rw [e2]; exact hc) hdw (by rw [e2]; exact hu')]
    | succ k => exact ArtinGaloisProofs.a5e_conj.inv_iter ha χ ϖ' (e - 1) t hi hcon k w w' hc hd e')
  have hμi : Continuous (μ⁻¹ : x.Kˣ →* ℂˣ) := by
    show Continuous fun z => (μ z)⁻¹
    exact hμc.inv
  obtain ⟨τ, hτ, hτe⟩ := hTw x n e σ μ⁻¹ ϖ hn hell hϖ (fun z hz => by
    show (μ z)⁻¹ = 1
    rw [hμt z hz, inv_one])
  obtain ⟨χ', hχ', hv⟩ := hInd a εf rr hL hAll hSan hNat x y j n σ τ χ μ⁻¹ hμi hτ hχ
  obtain ⟨-, w, hc, hd, hw⟩ := hCond a εf rr hL hAll hSan hNat x y n e τ j χ' ϖ hp hodd hτe hdeg hq hϖ hex hχ' ϖ' hϖ'
  letI := j.f.toAlgebra
  let z : x.Kˣ := Units.map (Algebra.norm x.K : y.K →* x.K) (a y w)
  have hz : (z : x.K) = j.nm (a y w : y.K) := rfl
  have hb := hv w z hz
  rw [hμ w z hc hd hz] at hb
  apply hw
  ext i k
  rw [Subsingleton.elim i 0, Subsingleton.elim k 0, hb, Matrix.one_apply_eq]
  show (μ z : ℂ) * (((μ z)⁻¹ : ℂˣ) : ℂ) = 1
  exact Units.mul_inv _
