import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.PointsOverZeros
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.TranscendentalPointEmbeddings
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem dep_pts_atEveryPrime : Pts_Cut_atEveryPrime p := by
  classical
  intro X A C G
  set α : Fin (C.d + 1) → G.CC := fun j => G.io (algebraMap (Qb p) ℂ_[p] (C.a j)) with hαdef
  have hα : Function.Injective α := fun i j h =>
    C.inj ((algebraMap (Qb p) ℂ_[p]).injective (G.io.injective h))
  have hαC : ∀ i, α i ∈ G.C' := fun i => (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  obtain ⟨y, hyi, hy⟩ := dep_roots G hα hαC C.d1
  choose I hI hI2 using fun k => dep_emb_atEveryPrime C.T.toPre0AtEveryPrime C.V_open G (y k) (hy k).2
  let K0 : Subfield G.CC :=
    Subfield.closure (Set.range (fun s : Qb p => G.io (algebraMap (Qb p) ℂ_[p] s)) ∪ Set.range G.θ)
  have hf0 : dep_f α G.θ ≠ 0 := fun h => by
    have h2 := dep_f_coeff α G.θ
    rw [h, coeff_zero] at h2
    exact dep_sum_ne G h2.symm
  have hK0 : ∀ n, (dep_f α G.θ).coeff n ∈ K0 := by
    let α' : Fin (C.d + 1) → K0 := fun j => ⟨α j, Subfield.subset_closure (Or.inl ⟨C.a j, rfl⟩)⟩
    let θ' : Fin (C.d + 1) → K0 := fun j => ⟨G.θ j, Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩
    have e : (dep_f α' θ').map K0.subtype = dep_f α G.θ := dep_f_map _ _ _
    intro n
    rw [← e, coeff_map]
    exact ((dep_f α' θ').coeff n).2
  let io : Fin (C.N * C.d) → (C.T.KK →+* G.CC) := fun i =>
    I (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
  have hxM : C.T.x ∈ C.T.M C.V := (C.T.M C.V).algebraMap_mem RatFunc.X
  refine ⟨io, fun i => ?_, fun i i' h => ?_⟩
  · obtain ⟨hq, hx⟩ := hI (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
    have hx' : io i C.T.x = y (finProdFinEquiv.symm i).2 := hx
    refine ⟨hq, ?_, ⟨dep_f α G.θ, hf0, hK0, ?_⟩, ?_⟩
    · rw [hx']
      exact (hy _).2
    · rw [hx']
      exact (hy _).1
    · rw [hx']
      exact dep_sum_inv α G.θ _ (fun j h => (hy _).2 (h ▸ hαC j)) (hy _).1
  · obtain ⟨⟨m, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨m', k'⟩, rfl⟩ := finProdFinEquiv.surjective i'
    have h' : ∀ z ∈ C.T.M C.V, I k m z = I k' m' z := fun z hz => by
      have h2 := h z hz
      simp only [io, Equiv.symm_apply_apply] at h2
      exact h2
    have hk : k = k' := hyi (by rw [← (hI k m).2, ← (hI k' m').2]; exact h' _ hxM)
    subst hk
    rw [hI2 k m m' h']

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
