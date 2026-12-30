import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.WeightOneVectors
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.GaloisCosets
set_option autoImplicit false
open PadicHodge ArtinSoluble.P Filter Topology ArtinGalois.DualNumberPointsTangent
open scoped Classical
namespace ArtinGaloisProofs.CharacterWeightGaloisCosets
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lamHom_gal {σ : Type} [Fintype σ] (π : Γ p → σ → ℤ_[p]) (lam : σ → Qp p) (δ : Γ p) (g : Γ p) :
    lamHom π (fun i => δ (lam i)) g = δ (lamHom π lam g) := by
  simp only [lamHom_eq, map_sum, map_mul, AlgEquiv.commutes]

theorem lamHom_comb {σ ι : Type} [Fintype σ] [Fintype ι] (π : Γ p → σ → ℤ_[p]) (lam : σ → Qp p) (a : ι → Qp p)
    (v : ι → σ → Qp p) (g : Γ p) :
    lamHom π (fun i => lam i - ∑ k, a k * v k i) g = lamHom π lam g - ∑ k, a k * lamHom π (v k) g := by
  simp only [lamHom_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem isHom_lam {f : ℕ} {σ : Type} [Fintype σ] (L : Layer p f σ) (w : L.W) (lam : σ → Qp p) :
    IsHom (L.G w) (lamHom (L.π w) lam) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [lamHom_eq, (L.isHom w).1 a ha b hb, Pi.add_apply]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      ((continuous_algebraMap ℚ_[p] (Qp p)).comp_continuousOn
        (continuous_subtype_val.comp_continuousOn (continuousOn_pi.1 (L.isHom w).2 i)))

theorem termWt {f : ℕ} {σ : Type} [Fintype σ] (L : Layer p f σ) (D : L.W → σ → Qp p)
    (hD : ∀ w s, HasWt (lamHom (L.π w) (D w)) s (if s ∈ L.G w then 1 else 0))
    (hD0 : ∀ w w', w' ≠ w → ∀ g ∈ L.G w', lamHom (L.π w') (D w) g = 0) (w w' : L.W) (δ s : Γ p) :
    HasWt (lamHom (L.π w') (fun i => δ (D w i))) s
      (if w = w' then (if δ⁻¹ * s ∈ L.G w then 1 else 0) else 0) := by
  by_cases h : w = w'
  · subst h
    rw [if_pos rfl]
    have := (hD w (δ⁻¹ * s)).gal δ
    rw [mul_inv_cancel_left] at this
    have e := this.congr (.of_forall fun g => (lamHom_gal (L.π w) (D w) δ g).symm)
    split_ifs at e ⊢ <;> simpa using e
  · rw [if_neg h]
    exact HasWt.zero.congr ((ClassFieldsTheory.LA.ev_open (L.isExt w').1).mono fun g hg => by
      rw [lamHom_gal, hD0 w w' (Ne.symm h) g hg, map_zero])

theorem sep {f : ℕ} {σ : Type} [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)) (f0 : 0 < f) (hJ : J ≠ .univ)
    (x : σ → ℚ_[p])
    (hx : ∀ lam : σ → Qp p, (∀ w s τ, τ ∈ J → Over f s τ → HasWt (lamHom (L.π w) lam) s 0) →
      ∑ i, lam i * algebraMap ℚ_[p] (Qp p) (x i) = 0) : x = 0 := by
  choose D hD hD0 using exD L
  set ξ : (σ → Qp p) → Qp p := fun lam => ∑ i, lam i * algebraMap ℚ_[p] (Qp p) (x i) with hξ
  have ξgal : ∀ δ : Γ p, ∀ lam : σ → Qp p, ξ (fun i => δ (lam i)) = δ (ξ lam) := by
    intro δ lam; simp only [hξ, map_sum, map_mul, AlgEquiv.commutes]
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, τ₀ ∉ J := by
    by_contra h; push Not at h; exact hJ (Set.eq_univ_of_forall h)
  obtain ⟨δ₀, hδ₀⟩ := over_ex (p := p) f0 τ₀
  have ξD : ∀ w, ξ (D w) = 0 := fun w => by
    have hS := hx (fun i => δ₀ (D w i)) (fun w' s τ hτ hs => by
      have := termWt L D hD hD0 w w' δ₀ s
      by_cases h1 : w = w'
      · by_cases h2 : δ₀⁻¹ * s ∈ L.G w
        · exfalso
          have o := over_mul_zero hδ₀ ((L.isExt w).2 _ h2)
          rw [mul_inv_cancel_left] at o
          exact hτ₀ (over_uniq f0 hs o ▸ hτ)
        · rwa [if_pos h1, if_neg h2] at this
      · rwa [if_neg h1] at this)
    have : δ₀ (ξ (D w)) = 0 := by rw [← ξgal]; exact hS
    exact (map_eq_zero δ₀).1 this
  have fin : ∀ w, Finite (Γ p ⧸ L.G w) := fun w => (L.G w).quotient_finite_of_isOpen (L.isExt w).1
  have : Fintype (Σ w : L.W, Γ p ⧸ L.G w) := Fintype.ofFinite _
  have ξall : ∀ lam : σ → Qp p, ξ lam = 0 := fun lam => by
    let a : (Σ w : L.W, Γ p ⧸ L.G w) → Qp p := fun k => wtHom (lamHom (L.π k.1) lam) k.2.out
    let v : (Σ w : L.W, Γ p ⧸ L.G w) → σ → Qp p := fun k i => k.2.out (D k.1 i)
    have hn : ∀ w s, HasWt (lamHom (L.π w) (fun i => lam i - ∑ k, a k * v k i)) s 0 := fun w' s => by
      have h1 := (isHom_lam L w' lam).hasWt (L.isExt w').1 s
      have h2 := HasWt.sum Finset.univ (fun k : (Σ w : L.W, Γ p ⧸ L.G w) =>
        (termWt L D hD hD0 k.1 w' k.2.out s).const_mul (a k))
      have h3 := (h1.sub h2).congr (.of_forall fun g => (lamHom_comb (L.π w') lam a v g).symm)
      have hv : wtHom (lamHom (L.π w') lam) s - ∑ k : (Σ w : L.W, Γ p ⧸ L.G w), a k *
          (if k.1 = w' then (if (k.2.out)⁻¹ * s ∈ L.G k.1 then 1 else 0) else 0) = 0 := by
        rw [Finset.sum_eq_single ⟨w', (s : Γ p ⧸ L.G w')⟩]
        · have hm : ((s : Γ p ⧸ L.G w').out)⁻¹ * s ∈ L.G w' :=
            QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
          simp only [if_pos hm, a]
          obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (L.G w') s
          rw [hh, (isHom_lam L w' lam).wtHom_mul_right (L.isExt w').1 h.2]
          simp
        · rintro ⟨w, q⟩ - hk
          by_cases hw : w = w'
          · subst hw
            rw [if_pos rfl, if_neg, mul_zero]
            intro hm
            apply hk
            have : q = (s : Γ p ⧸ L.G w) := by
              rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.2 hm
            rw [this]
          · simp only [if_neg hw, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hv] at h3
      exact h3
    have z := hx _ (fun w s _ _ _ => hn w s)
    have e : ξ (fun i => lam i - ∑ k, a k * v k i) = ξ lam - ∑ k, a k * ξ (v k) := by
      simp only [hξ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have e2 : ∀ k, ξ (v k) = 0 := fun k => by
      show ξ (fun i => k.2.out (D k.1 i)) = 0
      rw [ξgal, ξD, map_zero]
    have z' : ξ (fun i => lam i - ∑ k, a k * v k i) = 0 := z
    rw [e] at z'
    simpa [e2] using z'
  funext i
  have h := ξall (Pi.single i 1)
  have : algebraMap ℚ_[p] (Qp p) (x i) = 0 := by simpa [hξ, Pi.single_apply] using h
  simpa using this

end
end ArtinGaloisProofs.CharacterWeightGaloisCosets
