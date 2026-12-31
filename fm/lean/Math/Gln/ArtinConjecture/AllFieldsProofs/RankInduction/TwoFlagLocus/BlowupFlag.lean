import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupSplitClauses
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}

theorem sat_cancel {R : Type} [CommRing R] {J 𝔭 : Ideal R} (h𝔭 : 𝔭.IsPrime) {s x : R} (hs : s ∉ 𝔭)
    (h : s * x ∈ sat J 𝔭) : x ∈ sat J 𝔭 := by
  rw [mem_sat h𝔭] at h ⊢
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u * s, h𝔭.mul_notMem hu hs, by rw [mul_assoc]; exact h⟩

theorem const_neg_X : Ser.const O (-Ser.X O (none : Option (WCo D k))) = 0 := by
  rw [map_neg, SerAux.const_X, neg_zero]
theorem restr_neg_X : restr O (WCo D k) (-Ser.X O none) = 0 := by
  rw [map_neg, restr_X_none, neg_zero]

section Main
variable {S : D.K.Lev} {b₀ : ℕ} {σ : ℤ} {e : ℕ}
variable {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (ψ : Ser O (Option (WCo D k)) →ₐ[O] B) [IsLocalHom ψ]

theorem map_flagHom_universalSolution : Sol.map (⇑(flagHom O k)) (uS O D.K (k + k + 1)) = frameSol (frameMat k (-Ser.X O none)) (blowupTautSolution O k) :=
  Sol.map_hom (frameSol_co_mem _ _ blowupTautSolution_const const_neg_X)

theorem map_flagHom_uS_eq_frameSol :
    Sol.map (⇑(ψ.comp (flagHom O k))) (uS O D.K (k + k + 1)) =
      frameSol (frameMat k (ψ (-Ser.X O none))) ((blowupTautSolution O k).map ψ) := by
  have e2 : Sol.map (⇑(ψ.comp (flagHom O k))) (uS O D.K (k + k + 1)) =
      (Sol.map (⇑(flagHom O k)) (uS O D.K (k + k + 1))).map ψ := rfl
  rw [e2, map_flagHom_universalSolution, frameSol_map]
  congr 1
  funext v
  exact frameMat_map k _ v ψ

theorem blk_all_le_ker_flag (hψJ : J₃ O k S b₀ σ e ≤ RingHom.ker ψ) :
    (blk D b₀).all O _ S ≤ RingHom.ker (ψ.comp (flagHom O k)) := by
  have hψ : (wAll O k S b₀).map (incl O (WCo D k)) ≤ RingHom.ker ψ := le_sup_left.trans hψJ
  have hb := pt_blk ψ hψ
  have := Rep.local_comp ψ (flagHom O k)
  refine sup_le ((sols_le_ker _).2 ?_) ?_
  · rw [map_flagHom_uS_eq_frameSol]
    exact isSol_frame (pt_isSol ψ hψ) (tri_of_blk hb) _
  · rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Cond.map_ideal]
    refine Ideal.span_le.2 fun r hr => ?_
    rw [SetLike.mem_coe, Ideal.mem_bot]
    have hr' : (blk D b₀).Eqn O (Sol.map (⇑(ψ.comp (flagHom O k))) (uS O D.K (k + k + 1))).toLoc r := hr
    rw [map_flagHom_uS_eq_frameSol] at hr'
    exact blk_eqn_frame hb _ r hr'

theorem blk_all_le_comap_flag (hC : Closed (J₃ O k S b₀ σ e)) :
    (blk D b₀).all O _ S ≤ (J₃ O k S b₀ σ e).comap (flagHom O k) :=
  fun _ hx => hC _ fun _ _ _ _ ψ _ hψ => blk_all_le_ker_flag ψ hψ hx

variable {𝔶 : Ideal (𝒰 O D.K (k + k + 1))}

theorem comap_centre'_flag (b₀ : ℕ) : (centre' O k 𝔶 S b₀).comap (flagHom O k) = (tied D b₀).locus 𝔶 S :=
  comap_centre'_frameHom (-Ser.X O none) const_neg_X restr_neg_X 𝔶 S b₀

theorem blk_locus_le_flag (U : IsUnobstructed₃ 𝔶 S) (hb₀ : b₀ + 2 * D.b ≤ k ∨ k < b₀) (hC : Closed (J₃ O k S b₀ σ e)) :
    (blk D b₀).locus 𝔶 S ≤ (sat (J₃ O k S b₀ σ e) (centre' O k 𝔶 S b₀)).comap (flagHom O k) := by
  have ht := tied_prime U hb₀
  intro r hr
  rw [← sat_blk_tied U hb₀, mem_sat ht] at hr
  obtain ⟨u, hu, hur⟩ := hr
  rw [Ideal.mem_comap, mem_sat (centre'_prime ht)]
  refine ⟨flagHom O k u, fun h => hu ?_, ?_⟩
  · rw [← comap_centre'_flag b₀]; exact h
  · rw [← map_mul]; exact blk_all_le_comap_flag hC hur

theorem flag_comap_le (ht : ((tied D b₀).locus 𝔶 S).IsPrime) :
    (sat (J₃ O k S b₀ σ e) (centre' O k 𝔶 S b₀)).comap (flagHom O k) ≤
      (sat (wAll O k S b₀ ⊔ Ideal.span {aE O k σ e}) (centre O k 𝔶 S b₀)).comap (solutionInclusion O k) :=
  comap_sat_le ht (-Ser.X O none) const_neg_X restr_neg_X (aE O k σ e) (mE O k σ e)

end Main
end ArtinAllFieldsProofs.TwoFlagLocus.B
