import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.HurwitzStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.Eigenvector
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PrimeIndexInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G
namespace GenusMonotoneInTower

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem step {S : Set (HPlace k L)} (hS : twTowHyp k L A l S)
    (R H : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S)))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (hle : H ≤ R) (y : twT k L A l S)
    (hy : ∀ σ ∈ H, σ y = y) (hfix : ∀ σ ∈ R, σ y = y → σ ∈ H)
    (hyl : ∀ σ ∈ R, σ (y ^ l) = y ^ l) (hne : ∃ σ ∈ R, σ ∉ H) (a b : ℤ)
    (ha : letI := layerConstantAlgebra R; IsGenus k (towerLayerField R) a)
    (hb : letI := layerConstantAlgebra H; IsGenus k (towerLayerField H) b) : a ≤ b := by
  letI kR := layerConstantAlgebra R
  letI kH := layerConstantAlgebra H
  have hk : IsAlgClosed k := hS.1
  have hl : l.Prime := hS.2.2.2.2.2.1
  have hlk : (l : k) ≠ 0 := hS.2.2.2.2.2.2.1
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have hFE := ptTwGenusUpB_le hle
  letI algFE : Algebra (towerLayerField R) (towerLayerField H) := ptTwGenusUpB_alg hFE
  have htow : @IsScalarTower k (towerLayerField R) (towerLayerField H) kR.toSMul algFE.toSMul kH.toSMul :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rw [ptTwGenusUpB_map hFE]; rfl)
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨hFF, g, hg, hgu⟩ := ptFun_holds k L A l S hS R hR
  obtain ⟨-, gE, hgE, hgEu⟩ := ptFun_holds k L A l S hS H hH
  have hylR : y ^ l ∈ IntermediateField.fixedField R := (IntermediateField.mem_fixedField_iff _ _).2 hyl
  have hyH : y ∈ IntermediateField.fixedField H := (IntermediateField.mem_fixedField_iff _ _).2 hy
  have hnotfix : ¬ ∀ σ ∈ R, σ y = y := by
    intro h
    obtain ⟨σ, hσ, hσH⟩ := hne
    exact hσH (hfix σ hσ (h σ hσ))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hnotfix fun σ _ => map_zero σ
  set a' : towerLayerField R := ⟨y ^ l, hylR⟩
  have ha0 : a' ≠ 0 := by
    intro h
    apply hy0
    have : y ^ l = 0 := congrArg Subtype.val h
    exact pow_eq_zero_iff hl.ne_zero |>.1 this
  set f : (towerLayerField R)ˣ := Units.mk0 a' ha0
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k (towerLayerField R) hFF).2.2.1 (f : towerLayerField R) f.ne_zero
  have hfU : f ∈ twU k (towerLayerField R) D.support l := by
    refine ⟨D, hD, fun V hV => ?_⟩
    have : D V = 0 := by
      by_contra h0
      exact hV (Finsupp.mem_support_iff.2 h0)
    rw [this]
    exact dvd_zero _
  have hfP : f ∉ twPow (towerLayerField R) l := by
    rintro ⟨u, hu⟩
    apply hnotfix
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed hk hlk
    set ι := (algebraMap L (twT k L A l S)).comp (algebraMap k L)
    have hζT := hζ.map_of_injective ι.injective
    have hu0 : ((u : towerLayerField R) : twT k L A l S) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
    have hul : ((u : towerLayerField R) : twT k L A l S) ^ l = y ^ l := by
      have h1 : ((u ^ l : (towerLayerField R)ˣ) : towerLayerField R) = a' := by
        have := congrArg (fun w : (towerLayerField R)ˣ => (w : towerLayerField R)) hu
        simpa [f] using this
      have h2 := congrArg Subtype.val h1
      simpa using h2
    have hw : (y / ((u : towerLayerField R) : twT k L A l S)) ^ l = 1 := by
      rw [div_pow, ← hul, div_self (pow_ne_zero _ hu0)]
    obtain ⟨i, -, hi⟩ := hζT.eq_pow_of_pow_eq_one hw
    have hyeq : y = ι ζ ^ i * ((u : towerLayerField R) : twT k L A l S) := by
      rw [hi, div_mul_cancel₀ _ hu0]
    intro σ hσ
    have hσu : σ ((u : towerLayerField R) : twT k L A l S) = ((u : towerLayerField R) : twT k L A l S) :=
      (IntermediateField.mem_fixedField_iff _ _).1 (u : towerLayerField R).2 σ hσ
    have hσζ : σ (ι ζ) = ι ζ := by
      change σ (algebraMap L _ (algebraMap k L ζ)) = _
      exact σ.commutes _
    rw [hyeq, map_mul, map_pow, hσζ, hσu]
  set y' : towerLayerField H := ⟨y, hyH⟩
  have hy' : y' ^ l = algebraMap (towerLayerField R) (towerLayerField H) (f : towerLayerField R) := by
    apply Subtype.ext
    rw [ptTwGenusUpB_map hFE]
    rfl
  have hRc : IsClosed (R : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen R hR
  have hadj : IntermediateField.adjoin (towerLayerField R) {y'} = ⊤ :=
    ptTwGenusUpB_adj hFE y hyH (ptTwGenusUpB_gal hRc y hfix)
  have hyp : twHyp k (towerLayerField R) g l := ⟨hk, hFF, hg, hl.one_lt.le, hlk⟩
  have H3 := kummerCoverHurwitzFormula_holds
  unfold KummerCoverHurwitzFormula at H3
  obtain ⟨-, hgen, -⟩ := @H3 k (towerLayerField R) _ _ kR D.support g l hyp hl f hfU hfP D hD (towerLayerField H) _ algFE kH
    htow y' hy' hadj
  have he := hgen gE hgE
  rw [hgu a ha, hgEu b hb]
  have hl2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
  have hc : (0 : ℤ) ≤ ((l : ℤ) - 1) *
      (((D.support.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℕ) : ℤ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
  have hgE0 : (0 : ℤ) ≤ gE := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hg0 with h0 | h1
  · rw [← h0]; exact hgE0
  · nlinarith

theorem genus_le {S : Set (HPlace k L)} (hS : twTowHyp k L A l S)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (H' : Subgroup (towerGaloisGroup₂ k L A l S)) (hH' : IsOpen (H' : Set (towerGaloisGroup₂ k L A l S))) (hle : H' ≤ H)
    (a b : ℤ) (ha : letI := layerConstantAlgebra H; IsGenus k (towerLayerField H) a)
    (hb : letI := layerConstantAlgebra H'; IsGenus k (towerLayerField H') b) : a ≤ b := by
  have hB : twBase k L A l := ⟨hS.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.1⟩
  obtain ⟨-, hC, -, hP⟩ := galois_towerGroup_isProL k L A l S hB
  have hl : l.Prime := hS.2.2.2.2.2.1
  refine ptTwGenusUpA_ind hl hP H
    (fun K => ∀ c : ℤ, (letI := layerConstantAlgebra K; IsGenus k (towerLayerField K) c) → a ≤ c)
    (fun c hc => by letI := layerConstantAlgebra H; exact le_of_eq (PadicSections.Z.isGenus_unique₁₆ ha hc))
    (fun R K hR hK hKR _ hnor hidx hPR c hc => ?_) H' hH' hle b hb
  obtain ⟨y, hy, hfix, hyl, hne⟩ := ptTwGenusUpD_y hS R K hK hR hKR hnor hidx
  obtain ⟨-, gR, hgR, -⟩ := ptFun_holds k L A l S hS R hR
  exact (hPR gR hgR).trans (step hS R K hR hK hKR y hy hfix hyl hne gR c hgR hc)

end GenusMonotoneInTower
end G
end PadicSections
