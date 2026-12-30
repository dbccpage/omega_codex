import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.Equivariance
set_option autoImplicit false
open MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitMirabolicAverage
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF}

def inverseCharacterDatum₂ (D : LocalCorrespondence.Ms x) : LocalCorrespondence.Ms x where
  ψ := D.ψ⁻¹
  cont := by
    have e : ⇑(D.ψ⁻¹) = fun a => (D.ψ a)⁻¹ := funext fun a => AddChar.inv_apply' D.ψ a
    rw [e]
    exact continuous_inv.comp D.cont
  ne := inv_ne_one.2 D.ne
  dx := D.dx
  haar := D.haar
  self := by
    have e : {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ⁻¹ (a * b) = 1} = {b | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
      ext b
      simp only [Set.mem_ofPred_eq, AddChar.inv_apply', inv_eq_one]
    rw [e]
    exact D.self
  ϖ := D.ϖ
  unif := D.unif
  dk := D.dk
  haarK := D.haarK

theorem left_eq {D : LocalCorrespondence.Ms x} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ⁻¹) :
    ∀ u ∈ UTs n, ∀ g, W (u * g) = (superdiagonalCharacterValue D.ψ u)⁻¹ * W g := fun u hu g => by
  rw [(good_of_mem hW).1 u hu.1 hu.2 g, superdiagonalCharacterValue, AddChar.inv_apply', Circle.coe_inv]

theorem zero_of_one {D : LocalCorrespondence.Ms x} {r' : ℕ} {σ : LocalCorrespondence.Irr x (r' + 1)} (hg : σ.Generic)
    {V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K)} {P0 : Subgroup (x.G (r' + 1))} {ψ0 : x.G (r' + 1) → ℂ}
    (hP : IsCompactMirabolicDatum D.ψ V₀ P0 ψ0) {W : x.G (r' + 1) → ℂ} (hW : W ∈ σ.Wh D.ψ⁻¹)
    (heq : ∀ g, ∀ p ∈ P0, W (g * p) = (ψ0 p)⁻¹ * W g) (h1 : W 1 = 0) : W = 0 := by
  have hl := left_eq hW
  have hPr : ∀ m ∈ MirabolicSet (r' + 1), W m = 0 := by
    intro m hm
    by_contra hne
    obtain ⟨u, hu, p, hp, rfl⟩ := hP.2.2.2.2.2.2.2.2.2 W hl heq m hm hne
    apply hne
    have e := heq 1 p hp
    rw [one_mul] at e
    rw [hl u hu p, e, h1, mul_zero, mul_zero]
  have hW' : W ∈ σ.Wh (inverseCharacterDatum₂ D).ψ := hW
  refine ArtinGalois.EllipticWhittakerLocal.kirillovInjectivity_holds x (inverseCharacterDatum₂ D) r' σ hg W hW' fun h => ?_
  unfold LocalCorrespondence.ev
  split_ifs with hd
  · refine hPr _ fun i j hi => ?_
    have : ¬ i.val < r' := by omega
    simp [QL.d1, Matrix.GeneralLinearGroup.mkOfDetNeZero, this]
  · rfl

theorem uniq {D : LocalCorrespondence.Ms x} {r' : ℕ} {σ : LocalCorrespondence.Irr x (r' + 1)} (hg : σ.Generic)
    {V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K)} {P0 : Subgroup (x.G (r' + 1))} {ψ0 : x.G (r' + 1) → ℂ}
    (hP : IsCompactMirabolicDatum D.ψ V₀ P0 ψ0) {W W' : x.G (r' + 1) → ℂ} (hW : W ∈ σ.Wh D.ψ⁻¹) (hW' : W' ∈ σ.Wh D.ψ⁻¹)
    (heq : ∀ g, ∀ p ∈ P0, W (g * p) = (ψ0 p)⁻¹ * W g) (heq' : ∀ g, ∀ p ∈ P0, W' (g * p) = (ψ0 p)⁻¹ * W' g) :
    ∀ g, W' 1 * W g = W 1 * W' g := by
  have hY := add_mem_whittaker (inverseCharacterDatum₂ D).cont (inverseCharacterDatum₂ D).ne (const_mul_mem_whittaker hW (W' 1)) (const_mul_mem_whittaker hW' (-(W 1)))
  have h0 := zero_of_one hg hP hY (fun g p hp => by
    rw [heq g p hp, heq' g p hp]
    ring) (by ring)
  intro g
  have := congrFun h0 g
  simp only [Pi.zero_apply] at this
  linear_combination this

end ArtinGaloisProofs.SplitMirabolicAverage
