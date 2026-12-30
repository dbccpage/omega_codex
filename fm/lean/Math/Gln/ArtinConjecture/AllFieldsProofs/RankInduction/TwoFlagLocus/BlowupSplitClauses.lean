import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupSplitting
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}

section Eqn
variable {B : Type} [CommRing B] [Algebra O B] {b₀ : ℕ} {P : Sol D.K (k + k + 1) B}
  (hb : ∀ r, (blk D b₀).Eqn O P.toLoc r → r = 0) (μ : B)
include hb

theorem tri_of_blk (v : WildPrime D.K) (g : Dec v.1) : (P.c v g).y ∈ tri (k + k + 1) B (up v.1) :=
  fun a c h => hb _ (.tri v g a c h)

theorem conj_tri (v : WildPrime D.K) (g : Dec v.1) :
    (1 - μ • frameN k v) * (P.c v g).y * (1 + μ • frameN k v) ∈ tri (k + k + 1) B (up v.1) :=
  tri_mul (tri_mul (sub_mem (one_mem_tri _) (frameN_tri k μ v)) (tri_of_blk hb v g))
    (add_mem (one_mem_tri _) (frameN_tri k μ v))

theorem frame_c (v : WildPrime D.K) (g : Dec v.1) : (frameSol (frameMat k μ) P).c v g =
    ⟨(1 - μ • frameN k v) * (P.c v g).y * (1 + μ • frameN k v), (P.c v g).e⟩ :=
  frame_uconj μ v P.t _ (tri_of_blk hb v g)

theorem conj_diag (v : WildPrime D.K) (g : Dec v.1) (a : Fin (k + k + 1 + 1)) :
    (((1 - μ • frameN k v) * (P.c v g).y * (1 + μ • frameN k v) : Mat (k + k + 1) B)) a a = (P.c v g).y a a := by
  have h1 := sub_mem (one_mem_tri (up v.1)) (frameN_tri (D := D) (R := B) k μ v)
  have h2 := add_mem (one_mem_tri (up v.1)) (frameN_tri (D := D) (R := B) k μ v)
  rw [diag_mul_tri (tri_mul h1 (tri_of_blk hb v g)) h2, diag_mul_tri h1 (tri_of_blk hb v g)]
  have hN : frameN (D := D) (R := B) k v a a = 0 := by simpa using frameN_diag (D := D) (R := B) k 1 v a
  simp [hN]

theorem split_eqn_frame (hcut : ∀ v : WildPrime D.K, v ∈ DistinguishedWildPrimes D → ∀ (g : Dec v.1) (i l : Fin (k + 1)),
      upperRightBlock₆ k v ((1 - μ • frameN k v) * (P.c v g).y * (1 + μ • frameN k v)) i l = 0)
    (r : B) (hr : (split D b₀ k).Eqn O (frameSol (frameMat k μ) P).toLoc r) : r = 0 := by
  cases hr with
  | w => exact hb _ .w
  | tri v g a c h =>
    rw [frame_c hb μ v g]
    exact conj_tri hb μ v g a c h
  | chr v g a =>
    change ((frameSol (frameMat k μ) P).c v g).y a a - P.δ v g a = 0
    rw [frame_c hb μ v g]
    simp only
    rw [conj_diag hb μ v g a]
    exact hb _ (.chr v g a)
  | tors v g j h =>
    rw [frame_c hb μ v g]
    exact hb _ (.tors v g j h)
  | wt v g a h e hg => exact hb _ (.wt v g a h e hg)
  | zero j h => exact absurd h (Set.notMem_empty _)
  | cut v g a c h =>
    obtain ⟨j, ⟨hv, hjk⟩, hj⟩ := h
    rw [hjk] at hj
    rw [frame_c hb μ v g]
    exact across_zero (conj_tri hb μ v g) (hcut v hv g) ⟨_, rfl, hj⟩
  | half v g a c h _ => exact absurd h (Set.notMem_empty _)
  | tie v g a c h => exact absurd h (Set.notMem_empty _)
  | modp a h u => exact h.elim

theorem blk_eqn_frame (r : B) (hr : (blk D b₀).Eqn O (frameSol (frameMat k μ) P).toLoc r) : r = 0 := by
  cases hr with
  | w => exact hb _ .w
  | tri v g a c h =>
    rw [frame_c hb μ v g]
    exact conj_tri hb μ v g a c h
  | chr v g a =>
    change ((frameSol (frameMat k μ) P).c v g).y a a - P.δ v g a = 0
    rw [frame_c hb μ v g]
    simp only
    rw [conj_diag hb μ v g a]
    exact hb _ (.chr v g a)
  | tors v g j h =>
    rw [frame_c hb μ v g]
    exact hb _ (.tors v g j h)
  | wt v g a h e hg => exact hb _ (.wt v g a h e hg)
  | zero j h => exact absurd h (Set.notMem_empty _)
  | cut v g a c h =>
    obtain ⟨j, hj, _⟩ := h
    exact absurd hj (Set.notMem_empty _)
  | half v g a c h _ => exact absurd h (Set.notMem_empty _)
  | tie v g a c h => exact absurd h (Set.notMem_empty _)
  | modp a h u => exact h.elim

end Eqn


section Main
variable {S : D.K.Lev} {b₀ : ℕ}

theorem pt_beta {B : Type} [CommRing B] [Algebra O B] (ψ : Ser O (Option (WCo D k)) →ₐ[O] B)
    (hψJ : J₂ O k S b₀ ≤ RingHom.ker ψ) :
    ψ (Ser.X O (some (.inr .beta))) = ψ (Ser.X O (some (.inr .tau))) * ψ (Ser.X O none) := by
  have h := hψJ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  rw [RingHom.mem_ker] at h
  unfold βW τW at h
  simp only [map_sub, map_mul, incl_X] at h
  exact sub_eq_zero.1 h

variable {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (ψ : Ser O (Option (WCo D k)) →ₐ[O] B) [IsLocalHom ψ]

theorem blkX_conj_frameN_eq_zero (hψJ : J₂ O k S b₀ ≤ RingHom.ker ψ) (v : WildPrime D.K) (hv : v ∈ DistinguishedWildPrimes D) (g : Dec v.1) (i l : Fin (k + 1)) :
    upperRightBlock₆ k v ((1 - ψ (Ser.X O none) • frameN k v) * (((blowupTautSolution O k).map ψ).c v g).y *
      (1 + ψ (Ser.X O none) • frameN k v)) i l = 0 := by
  have hψ : (wAll O k S b₀).map (incl O (WCo D k)) ≤ RingHom.ker ψ := le_sup_left.trans hψJ
  have hb := pt_blk ψ hψ
  simp only [upperRightBlock₆, Matrix.of_apply]
  rw [conj_hat hv, shift_conj_X _ (hat_tri (tri_of_blk hb v g))]
  have hX := pt_X ψ hψ ⟨v, hv⟩ g i l
  have hV := pt_V ψ hψ ⟨v, hv⟩ g i l
  simp only [upperRightBlock₆, upperLeftBlock₃, lowerRightBlock₃, Matrix.of_apply] at hX hV
  rw [hX, hV]
  have hβ := pt_beta ψ hψJ
  have s2 := sgn_mul_self (R := B) v
  linear_combination ψ (Ser.X O (some (.inr (.b ⟨v, hv⟩ g i l)))) * hβ -
    ψ (Ser.X O none) * ψ (Ser.X O (some (.inr .tau))) * ψ (Ser.X O (some (.inr (.b ⟨v, hv⟩ g i l)))) * s2

theorem map_splitHom_universalSolution : Sol.map (⇑(splitHom O k)) (uS O D.K (k + k + 1)) = frameSol (frameMat k (Ser.X O none)) (blowupTautSolution O k) :=
  Sol.map_hom (frameSol_co_mem _ _ blowupTautSolution_const (SerAux.const_X _))

theorem map_splitHom_uS_eq_frameSol :
    Sol.map (⇑(ψ.comp (splitHom O k))) (uS O D.K (k + k + 1)) = frameSol (frameMat k (ψ (Ser.X O none))) ((blowupTautSolution O k).map ψ) := by
  have e2 : Sol.map (⇑(ψ.comp (splitHom O k))) (uS O D.K (k + k + 1)) =
      (Sol.map (⇑(splitHom O k)) (uS O D.K (k + k + 1))).map ψ := rfl
  rw [e2, map_splitHom_universalSolution, frameSol_map]
  congr 1
  funext v
  exact frameMat_map k _ v ψ

theorem split_all_le_ker (hψJ : J₂ O k S b₀ ≤ RingHom.ker ψ) :
    (split D b₀ k).all O _ S ≤ RingHom.ker (ψ.comp (splitHom O k)) := by
  have hψ : (wAll O k S b₀).map (incl O (WCo D k)) ≤ RingHom.ker ψ := le_sup_left.trans hψJ
  have hb := pt_blk ψ hψ
  have := Rep.local_comp ψ (splitHom O k)
  refine sup_le ((sols_le_ker _).2 ?_) ?_
  · rw [map_splitHom_uS_eq_frameSol]
    exact isSol_frame (pt_isSol ψ hψ) (tri_of_blk hb) _
  · rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Cond.map_ideal]
    refine Ideal.span_le.2 fun r hr => ?_
    rw [SetLike.mem_coe, Ideal.mem_bot]
    have hr' : (split D b₀ k).Eqn O (Sol.map (⇑(ψ.comp (splitHom O k))) (uS O D.K (k + k + 1))).toLoc r := hr
    rw [map_splitHom_uS_eq_frameSol] at hr'
    exact split_eqn_frame hb _ (blkX_conj_frameN_eq_zero ψ hψJ) r hr'

theorem split_all_le_comap (hC : Closed (J₂ O k S b₀)) :
    (split D b₀ k).all O _ S ≤ (J₂ O k S b₀).comap (splitHom O k) :=
  fun _ hx => hC _ fun _ _ _ _ ψ _ hψ => split_all_le_ker ψ hψ hx

variable {𝔶 : Ideal (𝒰 O D.K (k + k + 1))}

theorem split_clause (U : IsUnobstructed₃ 𝔶 S) (hb₀ : b₀ + 2 * D.b ≤ k ∨ k < b₀) (hC : Closed (J₂ O k S b₀))
    (hD : (sat (wAll O k S b₀ ⊔ Ideal.span {βW O k}) (centre O k 𝔶 S b₀)).comap (solutionInclusion O k) ≤ (split D b₀ k).locus 𝔶 S) :
    (sat (J₂ O k S b₀) (centre' O k 𝔶 S b₀)).comap (splitHom O k) = (split D b₀ k).locus 𝔶 S := by
  have ht := tied_prime U hb₀
  apply le_antisymm
  · exact (comap_sat_le ht (Ser.X O none) (SerAux.const_X _) (restr_X_none O _) (βW O k) (τW O k)).trans hD
  · intro r hr
    rw [← sat_split_tied U hb₀, mem_sat ht] at hr
    obtain ⟨u, hu, hur⟩ := hr
    rw [Ideal.mem_comap, mem_sat (centre'_prime ht)]
    refine ⟨splitHom O k u, fun h => hu ?_, ?_⟩
    · rw [← comap_centre'_frameHom (Ser.X O none) (SerAux.const_X _) (restr_X_none O _) 𝔶 S b₀]
      exact h
    · rw [← map_mul]
      exact split_all_le_comap hC hur

end Main
end ArtinAllFieldsProofs.TwoFlagLocus.B
