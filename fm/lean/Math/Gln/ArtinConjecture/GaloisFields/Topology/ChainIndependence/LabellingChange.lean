import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CohomologicalEigenvalue.HeckeTerms
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.LatticeVectorAnnihilator
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.InvariantDensity
import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.HomologousChains
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelChange
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)

section lists
variable {α : Type}

theorem ofFn_succAbove {d : ℕ} (f : Fin (d + 1) → α) (k : Fin (d + 1)) :
    List.ofFn (fun i => f (k.succAbove i)) = (List.ofFn f).eraseIdx k.val := by
  refine List.ext_getElem (by simp [List.length_eraseIdx]; omega) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_eraseIdx]
  have hi : i < d := by simpa using h1
  by_cases hik : i < k.val
  · rw [dif_pos hik, Fin.succAbove_of_castSucc_lt k ⟨i, hi⟩ (by simp [Fin.lt_def]; exact hik)]
    rfl
  · rw [dif_neg hik, Fin.succAbove_of_le_castSucc k ⟨i, hi⟩ (by simp [Fin.le_def]; omega)]
    rfl

theorem drop_eraseIdx_lo (s : List α) (q k : ℕ) (hk : k ≤ q) (hs : q + 1 ≤ s.length) :
    (s.eraseIdx k).drop q = s.drop (q + 1) := by
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_eraseIdx]; split_ifs <;> omega) fun i h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_eraseIdx]
  rw [dif_neg (by omega)]
  congr 1; omega

theorem take_eraseIdx_lo (s : List α) (q k : ℕ) (hk : k ≤ q) (hs : q + 2 ≤ s.length) :
    (s.eraseIdx k).take (q + 1) = (s.take (q + 2)).eraseIdx k := by
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_eraseIdx]; split_ifs <;> omega) fun i h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_eraseIdx]

theorem eraseIdx_take_last (s : List α) (q : ℕ) (hs : q + 2 ≤ s.length) :
    (s.take (q + 2)).eraseIdx (q + 1) = s.take (q + 1) := by
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_eraseIdx]; split_ifs <;> omega) fun i h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_eraseIdx]
  have : i < q + 1 := by simp at h2; omega
  rw [dif_pos this]

theorem take_eraseIdx_hi (s : List α) (q k : ℕ) (hk : q + 1 ≤ k) :
    (s.eraseIdx k).take (q + 1) = s.take (q + 1) := by
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_eraseIdx]; split_ifs <;> omega) fun i h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_eraseIdx]
  have : i < q + 1 := by simp at h2; omega
  rw [dif_pos (by omega)]

theorem drop_eraseIdx_hi (s : List α) (q j : ℕ) :
    (s.eraseIdx (q + 1 + j)).drop q = (s.drop q).eraseIdx (j + 1) := by
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_eraseIdx]; split_ifs <;> omega) fun i h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_eraseIdx]
  by_cases h : i < j + 1
  · rw [dif_pos (by omega), dif_pos h]
  · rw [dif_neg (by omega), dif_neg h]
    congr 1

theorem eraseIdx_drop_zero (s : List α) (q : ℕ) : (s.drop q).eraseIdx 0 = s.drop (q + 1) := by
  rw [List.eraseIdx_zero, List.tail_drop]

theorem leib_list {V : Type} [AddCommGroup V] [Module ℂ V] (H : List α → V →ₗ[ℂ] ℂ) (G : List α → V)
    (hG : ∀ t : List α, ∑ k ∈ Finset.range t.length, ((-1 : ℂ) ^ k) • G (t.eraseIdx k) = 0)
    (q : ℕ) (s : List α) (hs : q + 2 ≤ s.length) :
    ∑ k ∈ Finset.range s.length, (-1 : ℂ) ^ k * H ((s.eraseIdx k).drop q) (G ((s.eraseIdx k).take (q + 1))) =
      (-1 : ℂ) ^ q * ∑ j ∈ Finset.range (s.drop q).length,
        (-1 : ℂ) ^ j * H ((s.drop q).eraseIdx j) (G (s.take (q + 1))) := by
  obtain ⟨r, hr⟩ : ∃ r, s.length = (q + 1) + r := ⟨s.length - (q + 1), by omega⟩
  have hdl : (s.drop q).length = r + 1 := by rw [List.length_drop]; omega
  rw [hdl, hr, Finset.sum_range_add, Finset.sum_range_succ' _ r]
  have e1 : ∑ k ∈ Finset.range (q + 1), (-1 : ℂ) ^ k * H ((s.eraseIdx k).drop q) (G ((s.eraseIdx k).take (q + 1))) =
      H (s.drop (q + 1)) (∑ k ∈ Finset.range (q + 1), ((-1 : ℂ) ^ k) • G ((s.take (q + 2)).eraseIdx k)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ q := by simp at hk; omega
    rw [drop_eraseIdx_lo s q k hk' (by omega), take_eraseIdx_lo s q k hk' (by omega), map_smul, smul_eq_mul]
  have ht := hG (s.take (q + 2))
  rw [List.length_take, show min (q + 2) s.length = q + 1 + 1 by omega, Finset.sum_range_succ,
    eraseIdx_take_last s q (by omega)] at ht
  have e1' : ∑ k ∈ Finset.range (q + 1), ((-1 : ℂ) ^ k) • G ((s.take (q + 2)).eraseIdx k) =
      -(((-1 : ℂ) ^ (q + 1)) • G (s.take (q + 1))) := eq_neg_of_add_eq_zero_left ht
  have e2 : ∑ j ∈ Finset.range r, (-1 : ℂ) ^ (q + 1 + j) *
      H ((s.eraseIdx (q + 1 + j)).drop q) (G ((s.eraseIdx (q + 1 + j)).take (q + 1))) =
      (-1 : ℂ) ^ q * ∑ j ∈ Finset.range r, (-1 : ℂ) ^ (j + 1) * H ((s.drop q).eraseIdx (j + 1)) (G (s.take (q + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [drop_eraseIdx_hi, take_eraseIdx_hi s q _ (by omega)]
    ring
  rw [e1, e1', e2, eraseIdx_drop_zero, map_neg, map_smul, smul_eq_mul]
  ring
end lists

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def Good {d : ℕ} (σ : Fin d → X.Z) : Prop := (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2

def Phi (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) (L : X.Z → GL (Fin N) K) (ϑ : X.ValuedDifferentialForm X.q) {d : ℕ}
    (σ : Fin d → X.Z) : ℂ :=
  F ((List.ofFn fun i => L (σ i)).drop X.q) (X.tag σ).out
    (dRγ X ϑ ((List.ofFn fun i => L (σ i)).take (X.q + 1)) (X.tag σ).out)

variable (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ)

theorem vectorChainEval_map_add (z z' : VCh X) : evV X F (z + z') = evV X F z + evV X F z' := by
  unfold evV
  exact Finsupp.sum_add_index' (fun x => map_zero _) (fun x v v' => map_add _ v v')

theorem vectorChainEval_map_zero : evV X F 0 = 0 := Finsupp.sum_zero_index

theorem vectorChainEval_map_sum {ι : Type} (s : Finset ι) (z : ι → VCh X) : evV X F (∑ i ∈ s, z i) = ∑ i ∈ s, evV X F (z i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, vectorChainEval_map_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, vectorChainEval_map_add, ih]

theorem vectorChainEval_single_eq (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    evV X F (Finsupp.single x v) = F x.1 x.2 v := Finsupp.sum_single_index (map_zero _)

theorem vectorChainBoundary_single_eq (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    bdV X (Finsupp.single x v) =
      ∑ k ∈ Finset.range x.1.length, Finsupp.single (x.1.eraseIdx k, x.2) (((-1 : ℂ) ^ k) • v) :=
  Finsupp.sum_single_index (by simp)

theorem vectorChainBoundary_map_add (z z' : VCh X) : bdV X (z + z') = bdV X z + bdV X z' := by
  unfold bdV
  refine Finsupp.sum_add_index' (fun x => ?_) (fun x v v' => ?_)
  · simp
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_add, Finsupp.single_add]

theorem vectorChainBoundary_map_sum {ι : Type} (s : Finset ι) (z : ι → VCh X) : bdV X (∑ i ∈ s, z i) = ∑ i ∈ s, bdV X (z i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact Finsupp.sum_zero_index
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, vectorChainBoundary_map_add, ih]

theorem vectorChainEval_boundary_single (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    evV X F (bdV X (Finsupp.single x v)) =
      ∑ k ∈ Finset.range x.1.length, (-1 : ℂ) ^ k * F (x.1.eraseIdx k) x.2 v := by
  rw [vectorChainBoundary_single_eq, vectorChainEval_map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vectorChainEval_single_eq, map_smul, smul_eq_mul]

theorem vectorChainEval_boundary_single_smul (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (c : ℂ) (v : X.δ → ℂ) :
    evV X F (bdV X (Finsupp.single x (c • v))) = c * evV X F (bdV X (Finsupp.single x v)) := by
  rw [vectorChainEval_boundary_single, vectorChainEval_boundary_single, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]; ring

variable (n : ℕ) (G : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → X.δ → ℂ)

theorem vectorChainCap_add (f g : ArtinSoluble.L.Op.Chain K N) : capV X (f + g) n G = capV X f n G + capV X g n G := by
  unfold capV
  refine Finsupp.sum_add_index' (fun x => by simp) (fun x k k' => ?_)
  rw [Int.cast_add, add_smul, Finsupp.single_add]

theorem vectorChainCap_sum {ι : Type} (s : Finset ι) (z : ι → ArtinSoluble.L.Op.Chain K N) :
    capV X (∑ i ∈ s, z i) n G = ∑ i ∈ s, capV X (z i) n G := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact Finsupp.sum_zero_index
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, vectorChainCap_add, ih]

theorem vectorChainCap_single (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (k : ℤ) :
    capV X (Finsupp.single x k) n G = Finsupp.single (x.1.drop n, x.2) ((k : ℂ) • G (x.1.take (n + 1)) x.2) :=
  Finsupp.sum_single_index (by simp)

variable {X F}

theorem evV_capV_labelSimplexChain (L : X.Z → GL (Fin N) K) (ϑ : X.ValuedDifferentialForm X.q) {d : ℕ} (ch : (Fin d → X.Z) →₀ ℤ) :
    evV X F (capV X (labelSimplexChain X L ch) X.q (dRγ X ϑ)) = ∑ σ ∈ ch.support, (ch σ : ℂ) * Phi X F L ϑ σ := by
  unfold labelSimplexChain
  rw [Finsupp.sum, vectorChainCap_sum, vectorChainEval_map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [vectorChainCap_single, vectorChainEval_single_eq, map_smul, smul_eq_mul]
  rfl

theorem rho_tr (g : GL (Fin N) K) (v : X.δ → ℂ) : (X.ρ true g)ᵀ *ᵥ (X.ρ false g *ᵥ v) = v := by
  funext i
  have h := ArtinGaloisProofs.z6quo.rho_dot X g (Pi.single i 1) v
  have h2 : Pi.single i 1 ⬝ᵥ ((X.ρ true g)ᵀ *ᵥ (X.ρ false g *ᵥ v)) = Pi.single i 1 ⬝ᵥ v := by
    rw [dotProduct_mulVec, vecMul_transpose]; exact h
  simpa [single_dotProduct] using h2

theorem phi_tr (hF : Inv X F) {L : X.Z → GL (Fin N) K}
    (hL : IsLabelling₂ X L) {ϑ : X.ValuedDifferentialForm X.q} (hϑ : X.Closed false ϑ) {d : ℕ} (σ : Fin d → X.Z) (hσ : Good X σ)
    (g : GL (Fin N) K) : Phi X F L ϑ (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = Phi X F L ϑ σ := by
  unfold Phi
  have hl : (List.ofFn fun i => L (ArtinGalois.SmallTriangulationOrientation.tr X g σ i)) = (List.ofFn fun i => L (σ i)).map (g * ·) := by
    rw [List.map_ofFn]; congr 1; funext i; exact hL.1 g (σ i) (hσ.1 i)
  rw [hl, ← List.map_drop, ← List.map_take]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : ∀ a, dRγ X ϑ (((List.ofFn fun i : Fin 0 => L (σ i)).take (X.q + 1)).map (g * ·)) a = 0 := by
      intro a; unfold dRγ; rw [dif_neg (by simp)]
    have h0' : ∀ a, dRγ X ϑ ((List.ofFn fun i : Fin 0 => L (σ i)).take (X.q + 1)) a = 0 := by
      intro a; unfold dRγ; rw [dif_neg (by simp)]
    rw [h0, h0', map_zero, map_zero]
  · have ht : X.tag (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = iK K N g • X.tag σ := by
      unfold Setup.tag; rw [dif_pos hd, dif_pos hd]; rfl
    rw [ht]
    obtain ⟨w, hw⟩ := ArtinGaloisProofs.HeckeTermCochains.smul_coset X (iK K N g) (X.tag σ)
    have ho : (iK K N g • X.tag σ).out = iK K N g * (X.tag σ).out * (w.1)⁻¹ := by rw [hw]; group
    have hu : (w.1)⁻¹ ∈ X.U := X.U.inv_mem w.2
    rw [ho, hF.2 _ hu, ArtinGaloisProofs.HeckeTermCochains.dRγ_lev hϑ hu, hF.1, ArtinGaloisProofs.HeckeTermCochains.dRγ_map hϑ, LinearMap.comp_apply,
      Matrix.mulVecLin_apply, rho_tr]

theorem good_tr {d : ℕ} (σ : Fin d → X.Z) (g : GL (Fin N) K) : Good X (ArtinGalois.SmallTriangulationOrientation.tr X g σ) ↔ Good X σ := by
  simp only [Good, ArtinGalois.SmallTriangulationOrientation.tr, Setup.vertexAction₂, ArtinGaloisProofs.z6quo.act_cone_iff, smul_left_cancel_iff]

theorem phi_low {L : X.Z → GL (Fin N) K} {ϑ : X.ValuedDifferentialForm X.q} {d : ℕ} (hd : d < X.q + 1) (σ : Fin d → X.Z) :
    Phi X F L ϑ σ = 0 := by
  unfold Phi
  have : dRγ X ϑ ((List.ofFn fun i => L (σ i)).take (X.q + 1)) (X.tag σ).out = 0 := by
    unfold dRγ; rw [dif_neg (by rw [List.length_take, List.length_ofFn]; omega)]
  rw [this, map_zero]

theorem phi_faces {L : X.Z → GL (Fin N) K}
    {ϑ : X.ValuedDifferentialForm X.q} (hϑ : X.Closed false ϑ) {d : ℕ} (hd : X.q + 1 ≤ d) (τ : Fin (d + 1) → X.Z) (hτ : Good X τ) :
    ∑ k : Fin (d + 1), (-1 : ℂ) ^ k.val * Phi X F L ϑ (fun i => τ (k.succAbove i)) =
      (-1 : ℂ) ^ X.q * evV X F (bdV X (Finsupp.single ((List.ofFn fun i => L (τ i)).drop X.q, (X.tag τ).out)
        (dRγ X ϑ ((List.ofFn fun i => L (τ i)).take (X.q + 1)) (X.tag τ).out))) := by
  set s := List.ofFn fun i => L (τ i) with hs
  set a := (X.tag τ).out with ha
  have hsl : s.length = d + 1 := by rw [hs, List.length_ofFn]
  have hface : ∀ k : Fin (d + 1), Phi X F L ϑ (fun i => τ (k.succAbove i)) =
      F ((s.eraseIdx k.val).drop X.q) a (dRγ X ϑ ((s.eraseIdx k.val).take (X.q + 1)) a) := by
    intro k
    unfold Phi
    have h1 : (List.ofFn fun i => L (τ (k.succAbove i))) = s.eraseIdx k.val :=
      ofFn_succAbove (fun i => L (τ i)) k
    have h2 : X.tag (fun i => τ (k.succAbove i)) = X.tag τ := by
      unfold Setup.tag; rw [dif_pos (by omega), dif_pos (by omega)]; exact hτ.2 _ _
    rw [h1, h2]
  simp only [hface]
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k * F ((s.eraseIdx k).drop X.q) a
    (dRγ X ϑ ((s.eraseIdx k).take (X.q + 1)) a)) (d + 1), ← hsl, vectorChainEval_boundary_single]
  have hϑ0 : X.Closed0 false ϑ := ⟨hϑ.smooth, hϑ.eqv, hϑ.lev, hϑ.scale, hϑ.basic, hϑ.closed⟩
  refine leib_list (fun t => F t a) (fun t => dRγ X ϑ t a) (fun t => ?_) X.q s (by omega)
  have h := congrFun (ArtinGaloisProofs.HeckeTermCochains.dRγ_cob hϑ0 t) a
  rw [ArtinGaloisProofs.HeckeTermCochains.cob_sum, Finset.sum_apply] at h
  rw [← Fin.sum_univ_eq_sum_range (fun k => ((-1 : ℂ) ^ k) • dRγ X ϑ (t.eraseIdx k) a) t.length]
  simpa using h

end

section
variable {K : IntermediateField ℚ Qb} [NumberField K] [IsTotallyComplex K] {N : ℕ} (X : Setup K N)

theorem not_spans_drop_of_short_half {L : X.Z → GL (Fin N) K} (hL : IsLabelling₂ X L) (hS : X.Std) {d : ℕ} (σ : Fin d → X.Z)
    (hσ : Good X σ) (hsm : ArtinGalois.SmallTriangulationOrientation.Small X σ) (hsh : ∀ i, X.Short (1 / 2) (σ i)) (n : ℕ) :
    ¬ ArtinSoluble.L.Op.Spans ((List.ofFn fun i => L (σ i)).drop n) := by
  intro hsp
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 := hsp (Pi.single ⟨0, X.pos⟩ 1) (by simp)
    have := congrFun h0 ⟨0, X.pos⟩
    simp at this
  · set i₀ : Fin d := ⟨0, hd⟩
    let v : Fin d → Fin N → K := fun j => col (L (σ j)) ⟨0, X.pos⟩
    have hv : ∀ j, Setup.InLat (σ i₀).2.out (v j) ∧ X.scaleFreeLength (σ i₀) (v j) < 1 := by
      intro j
      obtain ⟨_, hin, hmin⟩ := hL.2 (σ j) (hσ.1 j)
      obtain ⟨u, hu0, huin, hulen⟩ := hsh j
      have h1 : X.scaleFreeLength (σ j) (v j) < 1 / 2 := lt_of_le_of_lt (hmin u hu0 huin) hulen
      have h2 := hsm i₀ j (v j)
      refine ⟨?_, by linarith⟩
      rw [hσ.2 i₀ j]; exact hin
    obtain ⟨x, hx0, hx⟩ := ArtinGalois.LabelledCapChange.hadamardShortLatticeVectorsSubspace_holds K N X (σ i₀) d v hS (hσ.1 i₀) (fun j => (hv j).1)
      (fun j => (hv j).2)
    refine hx0 (hsp x fun γ hγ i hi => ?_)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hγ)
    obtain rfl : i = ⟨0, X.pos⟩ := Fin.ext hi
    exact hx j

end

theorem labelledCapsHomologous_of (h : ArtinGalois.HomologousFundamentalChains.HomChg) : ArtinGalois.LabelledCapChange.LabelledCapsHomologous := by
  unfold ArtinGalois.LabelledCapChange.LabelledCapsHomologous
  intro K _ _ N X o c ch L ϑ c₁ ch' hS hc hcN hF hsm hL hϑ hc₁ hc₁c hF' hsm'
  obtain ⟨P, R, hP, hR, hid⟩ := h K N X o c ch c₁ ch' hS hc hcN hF hsm hc₁ hc₁c hF' hsm'
  let b : VCh X := ∑ σ ∈ R.support, Finsupp.single ((List.ofFn fun i => L (σ i)).drop X.q, (X.tag σ).out)
      ((R σ : ℂ) • dRγ X ϑ ((List.ofFn fun i => L (σ i)).take (X.q + 1)) (X.tag σ).out)
  let w : VCh X := if X.q + 1 ≤ Fintype.card X.ι then ∑ τ ∈ P.support,
      Finsupp.single ((List.ofFn fun i => L (τ i)).drop X.q, (X.tag τ).out)
        (((P τ : ℂ) * (-1) ^ X.q) • dRγ X ϑ ((List.ofFn fun i => L (τ i)).take (X.q + 1)) (X.tag τ).out) else 0
  refine ⟨w, b, ?_, fun F hFi => ?_⟩
  · intro x hx
    obtain ⟨σ, hσ, hx'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx')]
    obtain ⟨h1, h2, h3, h4⟩ := hR σ hσ
    exact not_spans_drop_of_short_half X hL hS σ ⟨h1, h2⟩ h3 h4 X.q
  · let f : (Fin (Fintype.card X.ι) → X.Z) → ℂ := fun σ => if Good X σ then Phi X F L ϑ σ else 0
    have hfi : ∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ := by
      intro g σ
      by_cases hg : Good X σ
      · simp only [f]; rw [if_pos ((good_tr σ g).2 hg), if_pos hg, phi_tr hFi hL hϑ σ hg g]
      · simp only [f]; rw [if_neg (mt (good_tr σ g).1 hg), if_neg hg]
    have e := hid f hfi
    rw [evV_capV_labelSimplexChain, evV_capV_labelSimplexChain]
    have hch : ∑ σ ∈ ch.support, (ch σ : ℂ) * Phi X F L ϑ σ = ∑ σ ∈ ch.support, (ch σ : ℂ) * f σ :=
      Finset.sum_congr rfl fun σ hσ => by simp only [f]; rw [if_pos (show Good X σ from hF.1 σ hσ)]
    have hch' : ∑ σ ∈ ch'.support, (ch' σ : ℂ) * Phi X F L ϑ σ = ∑ σ ∈ ch'.support, (ch' σ : ℂ) * f σ :=
      Finset.sum_congr rfl fun σ hσ => by simp only [f]; rw [if_pos (show Good X σ from hF'.1 σ hσ)]
    have rR : ∑ σ ∈ R.support, (R σ : ℂ) * f σ = evV X F b := by
      simp only [b]
      rw [vectorChainEval_map_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      obtain ⟨h1, h2, _, _⟩ := hR σ hσ
      simp only [f]
      rw [if_pos (show Good X σ from ⟨h1, h2⟩), vectorChainEval_single_eq, map_smul, smul_eq_mul]
      rfl
    have hface : ∀ τ ∈ P.support, ∀ k : Fin (Fintype.card X.ι + 1),
        f (fun i => τ (k.succAbove i)) = Phi X F L ϑ (fun i => τ (k.succAbove i)) := by
      intro τ hτ k
      simp only [f]
      rw [if_pos (show Good X (fun i => τ (k.succAbove i)) from
        ⟨fun i => (hP τ hτ).1 _, fun i j => (hP τ hτ).2 _ _⟩)]
    have rP : ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
        (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) = evV X F (bdV X w) := by
      simp only [w]
      split_ifs with hq
      · rw [vectorChainBoundary_map_sum, vectorChainEval_map_sum]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [vectorChainEval_boundary_single_smul, Finset.sum_congr rfl fun k _ => by rw [hface τ hτ k],
          phi_faces hϑ hq τ (hP τ hτ)]
        ring
      · rw [show bdV X (0 : VCh X) = 0 from Finsupp.sum_zero_index, vectorChainEval_map_zero]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        rw [Finset.sum_eq_zero fun k _ => by rw [hface τ hτ k, phi_low (by omega), mul_zero], mul_zero]
    rw [hch, hch', e, rP, rR]
end ArtinGaloisProofs.LabelChange
