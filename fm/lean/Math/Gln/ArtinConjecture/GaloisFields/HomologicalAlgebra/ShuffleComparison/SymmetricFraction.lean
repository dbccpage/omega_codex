import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShuffleComparison.ThetaGaussian
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelCocycleComparison
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass

theorem univ_congr {α : Type} (i₁ i₂ : Fintype α) : @Finset.univ α i₁ = @Finset.univ α i₂ := by
  congr
  exact Subsingleton.elim _ _

theorem sum_sum_mul_sum_mul_comm {ι₁ ι₂ σ : Type} [Fintype ι₁] [Fintype ι₂] (s : Finset σ) (f : ι₁ → ℂ) (g : ι₂ → ℂ)
    (T : σ → ι₁ → ι₂ → ℂ) (w : σ → ℂ) :
    ∑ i, ∑ j, f i * (∑ S ∈ s, w S * T S i j) * g j = ∑ S ∈ s, w S * ∑ i, ∑ j, f i * T S i j * g j := by
  calc ∑ i, ∑ j, f i * (∑ S ∈ s, w S * T S i j) * g j = ∑ i, ∑ j, ∑ S ∈ s, w S * (f i * T S i j * g j) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun S _ => by ring
    _ = ∑ i, ∑ S ∈ s, ∑ j, w S * (f i * T S i j * g j) := sum_congr rfl fun i _ => sum_comm
    _ = ∑ S ∈ s, ∑ i, ∑ j, w S * (f i * T S i j * g j) := sum_comm
    _ = _ := sum_congr rfl fun S _ => by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]

theorem form_path {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (f' : Fin (X.q + 1) → GL (Fin N) K) (f : Fin (X.q' + 1) → GL (Fin N) K) (S : Finset ℕ)
    (hS : S ∈ powersetCard X.q (range (X.q + X.q'))) :
    (fun r => X.form (ptγ X ((path (List.ofFn f') (List.ofFn f) 1 1 (X.q + X.q') S).getD (o r) 1).1)
      (ptγ X ((path (List.ofFn f') (List.ofFn f) 1 1 (X.q + X.q') S).getD (o r) 1).2)) =
    fun r => X.form (X.vx (fun j => ptγ X (f' j)) (S.filter (· < (o r).val)).card)
      (X.vx (fun j => ptγ X (f j)) ((o r).val - (S.filter (· < (o r).val)).card)) := by
  funext r
  have hp := (o r).isLt
  obtain ⟨h1, h2⟩ := cnt_bounds X.q X.q' S hS (o r) hp
  have hd : (1 : GL (Fin N) K × GL (Fin N) K) = (1, 1) := rfl
  rw [hd, getD_path _ _ _ _ _ _ _ hp, ptγ_getD X f' _ h1, ptγ_getD X f _ h2]


theorem compLab_of_symFrac (hsf : SymFrac) : ThetaCocycleLabelComparison := by
  unfold ThetaCocycleLabelComparison
  intro K _ _ N X₀ o₀ E _ _ e Φ
  refine ⟨if h₀ : (∀ σ, e σ ∈ X₀.Φ ↔ σ ∈ Φ) then Equiv.Perm.sign (perm X₀.Φ e Φ h₀ X₀.q X₀.q' o₀) else 1, ?_⟩
  intro X o hF ho 𝒱 k eq L P φ hM hS hL hP hT h0 z' z
  have hX : ∀ σ, e σ ∈ X.Φ ↔ σ ∈ Φ := hM.2.1
  have hε : (if h₀ : (∀ σ, e σ ∈ X₀.Φ ↔ σ ∈ Φ) then Equiv.Perm.sign (perm X₀.Φ e Φ h₀ X₀.q X₀.q' o₀) else 1) =
      Equiv.Perm.sign (perm X.Φ e Φ hX X.q X.q' o) := by
    have h₀ : ∀ σ, e σ ∈ X₀.Φ ↔ σ ∈ Φ := by rw [← hF.1]; exact hX
    rw [dif_pos h₀]
    exact perm_congr e Φ X₀.Φ X.Φ h₀ hX _ _ _ _ o₀ o hF.1.symm hF.2.1.symm hF.2.2.1.symm ho.symm
  rw [hε, shuffle_value_labelled_chain_eq_sum]
  unfold labelledShuffle
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun c' _ => ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun c0 _ => ?_
  set f' : Fin (X.q + 1) → GL (Fin N) K := fun i => L (c'.2 i, (QuotientGroup.mk c'.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))
  set f : Fin (X.q' + 1) → GL (Fin N) K := fun i => L (c0.2 i, (QuotientGroup.mk c0.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))
  simp_rw [eilenbergZilber_apply_eq_sum _ (List.ofFn f') (List.ofFn f) X.q X.q' (List.length_ofFn) (List.length_ofFn)]
  have hsw := sum_sum_mul_sum_mul_comm (powersetCard X.q (range (X.q + X.q'))) (fun i => z c0 (eq.symm i)) (fun j => z' c' (eq.symm j))
    (fun S i j => ArtinSoluble.L.Op.theta e Φ 𝒱 k φ (path (List.ofFn f') (List.ofFn f) 1 1 (X.q + X.q') S) c'.1 c0.1 i j)
    (fun S => ((sgn (range (X.q + X.q')) S : ℤ) : ℂ))
  refine Eq.trans ?_ (hsw.trans ?_)
  · exact Finset.sum_congr (univ_congr _ _) (fun _ _ => Finset.sum_congr (univ_congr _ _) (fun _ _ => rfl))
  rw [mul_sum]
  refine sum_congr rfl fun S hS' => ?_
  have hsg : ((sgn (range (X.q + X.q')) S : ℤ) : ℂ) =
      (-1) ^ ((Finset.range (X.q + X.q') \ S) ×ˢ S |>.filter fun s => s.1 < s.2).card := by
    simp [sgn]
  rw [hsg, mul_left_comm]
  congr 1
  set pS := path (List.ofFn f') (List.ofFn f) 1 1 (X.q + X.q') S
  have hθ : ∀ i j, ArtinSoluble.L.Op.theta e Φ 𝒱 k φ pS c'.1 c0.1 i j = ((Equiv.Perm.sign (perm X.Φ e Φ hX X.q X.q' o) : ℤ) : ℂ) *
      ArtinSoluble.Z.K.gauss (fun r' => X.form (ptγ X (pS.getD (o r') 1).1) (ptγ X (pS.getD (o r') 1).2))
        (fun l u => ArtinSoluble.L.Op.symbol e Φ 𝒱 k (fun g => φ (c'.1⁻¹ * iK K N g * c0.1).val) i j
          (fun r => l ((jι X.Φ e Φ hX).symm r)) (fun r => u ((jι X.Φ e Φ hX).symm r))) := by
    intro i j
    unfold ArtinSoluble.L.Op.theta
    rw [Matrix.of_apply]
    exact theta_gauss X e Φ hX o pS _
  simp_rw [hθ]
  have hfp := form_path X o f' f S hS'
  simp only [f', f] at hfp
  rw [← hfp, ← hsf K N X E e Φ 𝒱 k eq P φ hM hS hP hT h0 (fun r => (pS.getD (o r) 1).1) (fun r => (pS.getD (o r) 1).2)
    c'.1 c0.1 (z' c') (z c0)]
  rw [mul_sum]
  refine sum_congr (univ_congr _ _) fun i _ => ?_
  rw [mul_sum]
  refine sum_congr (univ_congr _ _) fun j _ => ?_
  ring

theorem comp_of (h1 : SymFrac) (h2 : CompHom) : ArtinGalois.FundamentalChainEigenclass.Comp := comp_of_split (compLab_of_symFrac h1) h2

end ArtinGaloisProofs.LabelCocycleComparison
