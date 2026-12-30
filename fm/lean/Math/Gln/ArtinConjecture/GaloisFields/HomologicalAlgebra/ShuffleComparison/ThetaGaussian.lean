import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShuffleComparison.LabelledShuffle
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShuffleComparison.GaussianReindex
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShuffleComparison.ShuffleSum
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShuffleComparison.IndexIdentification
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelCocycleComparison
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass

theorem shuffle_value_labelled_chain_eq_sum {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {E : Type} [Fintype E]
    {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d)) (c : ArtinSoluble.L.Op.Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d))
    (L : X.Z → GL (Fin N) K) {m' m : ℕ} (z' : X.SimplexChains m') (z : X.SimplexChains m) :
    kernelShuffleProductValue X eq c (chainLabels X L z') (chainLabels X L z) = z'.sum fun c' v' => z.sum fun c0 v => ∑ i, ∑ j, v (eq.symm i) *
      ArtinSoluble.L.Op.ez c (List.ofFn fun i => L (c'.2 i, (QuotientGroup.mk c'.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))
        (List.ofFn fun i => L (c0.2 i, (QuotientGroup.mk c0.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) c'.1 c0.1 i j * v' (eq.symm j) := by
  unfold kernelShuffleProductValue chainLabels
  rw [Finsupp.sum_sum_index]
  · refine Finsupp.sum_congr fun c' _ => ?_
    rw [Finsupp.sum_single_index]
    · rw [Finsupp.sum_sum_index]
      · refine Finsupp.sum_congr fun c0 _ => ?_
        rw [Finsupp.sum_single_index]
        simp
      · intro x; simp
      · intro x v₁ v₂; simp [add_mul, mul_add, Finset.sum_add_distrib]
    · simp
  · intro x; simp
  · intro x v₁ v₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun _ _ => ?_
    simp [mul_add, Finset.sum_add_distrib]


theorem eilenbergZilber_apply_eq_sum {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
    (c : ArtinSoluble.L.Op.Ker K N ℂ δ δ) (l' l : List (GL (Fin N) K)) (q q' : ℕ) (h' : l'.length = q + 1) (h : l.length = q' + 1)
    (a a' : FiniteAdelicGeneralLinear₂ K N) (i j : δ) :
    ArtinSoluble.L.Op.ez c l' l a a' i j = ∑ S ∈ powersetCard q (range (q + q')),
      ((sgn (range (q + q')) S : ℤ) : ℂ) * c (path l' l 1 1 (q + q') S) a a' i j := by
  rw [eilenbergZilber_eq_shuffle_sum (1 : GL (Fin N) K) (1 : GL (Fin N) K) (q + q') q q' c l' l rfl h' h]
  simp only [Finset.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun S _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_apply, zsmul_eq_mul]

theorem cnt_bounds (q q' : ℕ) (S : Finset ℕ) (hS : S ∈ powersetCard q (range (q + q'))) (p : ℕ) (hp : p < q + q' + 1) :
    (S.filter (· < p)).card < q + 1 ∧ p - (S.filter (· < p)).card < q' + 1 := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
  constructor
  · have := card_le_card (filter_subset (· < p) S); omega
  · have h1 : range p ⊆ S.filter (· < p) ∪ (range (q + q') \ S) := by
      intro x hx
      rw [mem_range] at hx
      by_cases hxS : x ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨hxS, hx⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hxS⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_range, card_sdiff_of_subset hsub, card_range, hcard] at h2
    omega

theorem getD_path {I I' : Type} (s : List I) (t : List I') (d : I) (d' : I') (k p : ℕ) (S : Finset ℕ) (hp : p < k + 1) :
    (path s t d d' k S).getD p (d, d') = (s.getD (S.filter (· < p)).card d, t.getD (p - (S.filter (· < p)).card) d') := by
  unfold path
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_ofFn]

theorem ptγ_getD {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {n : ℕ} (f : Fin (n + 1) → GL (Fin N) K)
    (i : ℕ) (hi : i < n + 1) : ptγ X ((List.ofFn f).getD i 1) = X.vx (fun j => ptγ X (f j)) i := by
  unfold Setup.vx
  rw [dif_pos hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

theorem theta_gauss {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {E : Type} [Fintype E] [DecidableEq E]
    (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (h : ∀ σ, e σ ∈ X.Φ ↔ σ ∈ Φ) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (pS : List (GL (Fin N) K × GL (Fin N) K)) (α : ArtinSoluble.Z.K.Frac (Φ × Fin N × Fin N)) :
    ArtinSoluble.Z.K.gauss (fun r => ArtinSoluble.L.Op.metric e Φ (pS.getD (Fintype.equivFin _ r) 1)) α =
      ((Equiv.Perm.sign (perm X.Φ e Φ h X.q X.q' o) : ℤ) : ℂ) *
      ArtinSoluble.Z.K.gauss (fun r' => X.form (ptγ X (pS.getD (o r') 1).1) (ptγ X (pS.getD (o r') 1).2))
        (fun l u => α (fun r => l ((jι X.Φ e Φ h).symm r)) (fun r => u ((jι X.Φ e Φ h).symm r))) := by
  set j := jι (N := N) X.Φ e Φ h
  set π := perm X.Φ e Φ h X.q X.q' o
  set Hι : X.ι → Matrix X.ι X.ι ℂ := fun r' => X.form (ptγ X (pS.getD (o r') 1).1) (ptγ X (pS.getD (o r') 1).2)
  have hfun : (fun r => ArtinSoluble.L.Op.metric e Φ (pS.getD (Fintype.equivFin _ r) 1)) =
      fun r => Matrix.reindex j j ((fun r'' => Hι (π r'')) (j.symm r)) := by
    funext r
    obtain ⟨r'', rfl⟩ := j.surjective r
    rw [Equiv.symm_apply_apply]
    have hp : ((Fintype.equivFin _ (j r'')) : ℕ) = (o (π r'') : ℕ) := (perm_spec X.Φ e Φ h X.q X.q' o r'').symm
    rw [hp, ← Prod.mk.eta (p := pS.getD (o (π r'')) 1), metric_eq X e Φ h]
  have key := gauss_reindex j (fun r'' => Hι (π r'')) (fun l u => α (fun r => l (j.symm r)) (fun r => u (j.symm r)))
  simp only [Equiv.apply_symm_apply] at key
  rw [hfun]
  beta_reduce
  rw [key, gauss_perm]

end ArtinGaloisProofs.LabelCocycleComparison
