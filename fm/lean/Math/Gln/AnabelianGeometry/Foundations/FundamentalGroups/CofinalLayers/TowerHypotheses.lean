import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.PrescribedRamification
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PlacesOver
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PrimeIndexInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.GaloisGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.KummerStep
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Resolvent
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.Residues.RiemannRochForForms
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

def genRigCofHyp (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) : Prop :=
  IsAlgClosed k ∧ genRigCofPic k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
    l.Prime ∧ (l : k) ≠ 0 ∧ twHypS S

theorem genRigCof_fun (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (hS : genRigCofHyp k L A l S) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    IsFunField k (towerLayerField H) ∧ ∃ g : ℕ, IsGenus k (towerLayerField H) g ∧ ∀ g' : ℤ, IsGenus k (towerLayerField H) g' → g' = g := by
  letI := layerConstantAlgebra H
  have : IsScalarTower k L (towerLayerField H) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsAlgClosed k := hS.1
  have := towerLayerField_finiteDimensional H hH
  have hF : IsFunField k (towerLayerField H) := isFunField_of_finiteDimensional₅ (F := L) hS.2.2.1
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k (towerLayerField H) hF
  exact ⟨hF, g, hg, fun g' hg' => PadicSections.Z.isGenus_unique₁₆ hg' hg⟩

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem genRigCofA_base {S : Set (HPlace k L)} (hT : genRigCofHyp k L A l S) : twBase k L A l :=
  ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩

theorem genRigCofA_core {S : Set (HPlace k L)} (hT : genRigCofHyp k L A l S)
    (H H₀ : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hH₀ : IsOpen (H₀ : Set (towerGaloisGroup₂ k L A l S))) :
    ∃ N : Subgroup (towerGaloisGroup₂ k L A l S), N ≤ H ∧ N ≤ H₀ ∧ N.Normal ∧ IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) := by
  obtain ⟨-, hc, htd, -⟩ := galois_towerGroup_isProL k L A l S (genRigCofA_base hT)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hH.inter hH₀) ⟨H.one_mem, H₀.one_mem⟩
  exact ⟨N.toSubgroup, fun x hx => (hN hx).1, fun x hx => (hN hx).2, N.isNormal', N.isOpen'⟩




theorem genRigCofD_y {S : Set (HPlace k L)} (hS : genRigCofHyp k L A l S)
    (R H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (hle : H ≤ R)
    (hnor : (H.subgroupOf R).Normal) (hidx : H.relIndex R = l) :
    ∃ y : twT k L A l S, (∀ σ ∈ H, σ y = y) ∧ (∀ σ ∈ R, σ y = y → σ ∈ H) ∧
      (∀ σ ∈ R, σ (y ^ l) = y ^ l) ∧ ∃ σ ∈ R, σ ∉ H := by
  have hk : IsAlgClosed k := hS.1
  have hl : l.Prime := hS.2.2.2.2.2.1
  have hlk : (l : k) ≠ 0 := hS.2.2.2.2.2.2.1
  have hl0 : l ≠ 0 := hl.ne_zero
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hl hlk
  obtain ⟨ch, hcho, hchk⟩ := exists_character_ker_eq_subgroupOf hl R H hH hnor hidx
  obtain ⟨y, hy0, hy⟩ := exists_resolvent_eigenvector_tower_of_isOpen_ker (A := A) (S := S) hl hz 1 R hR ch hcho
  have hprim := isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz 1
  set ζ := algebraMap L (twT k L A l S) (algebraMap k L (z 1))
  have hker : ∀ g : R, ch g = 1 ↔ (g : towerGaloisGroup₂ k L A l S) ∈ H := by
    intro g
    rw [← MonoidHom.mem_ker, hchk, Subgroup.mem_subgroupOf]
  have hn : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl0⟩
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have e1 := hy ⟨σ, hle hσ⟩
    have e5 : ch ⟨σ, hle hσ⟩ = 1 := (hker ⟨σ, hle hσ⟩).2 hσ
    change σ y = _ at e1
    rw [e1, e5]
    simp
  · intro σ hσ hfix
    have e1 := hy ⟨σ, hσ⟩
    change σ y = _ at e1
    rw [hfix] at e1
    have e2 : ζ ^ (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val = 1 := by
      have h3 : ζ ^ (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val * y = 1 * y := by rw [one_mul]; exact e1.symm
      exact mul_right_cancel₀ hy0 h3
    have e3 := (hprim.pow_eq_one_iff_dvd _).1 e2
    have e4 : (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt e3 (ZMod.val_lt _)
    have e5 : ch ⟨σ, hσ⟩ = 1 := by
      have : Multiplicative.toAdd (ch ⟨σ, hσ⟩) = 0 := (ZMod.val_eq_zero _).1 e4
      exact this
    exact (hker ⟨σ, hσ⟩).1 e5
  · intro σ hσ
    have e1 := hy ⟨σ, hσ⟩
    change σ y = _ at e1
    rw [map_pow, e1, mul_pow, ← pow_mul, mul_comm _ l, pow_mul]
    have : ζ ^ l = 1 := by simpa using hprim.pow_eq_one
    rw [this, one_pow, one_mul]
  · by_contra hno
    push_neg at hno
    have htop : H.subgroupOf R = ⊤ := by
      rw [eq_top_iff]
      intro g _
      exact hno g g.2
    have : H.relIndex R = 1 := by
      unfold Subgroup.relIndex; rw [htop, Subgroup.index_top]
    rw [hidx] at this
    exact hl.one_lt.ne' this




theorem genRigCofC_step {S : Set (HPlace k L)} (hS : genRigCofHyp k L A l S)
    (R H : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S)))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (hle : H ≤ R) (y : twT k L A l S)
    (hy : ∀ σ ∈ H, σ y = y) (hfix : ∀ σ ∈ R, σ y = y → σ ∈ H)
    (hyl : ∀ σ ∈ R, σ (y ^ l) = y ^ l) (hne : ∃ σ ∈ R, σ ∉ H) :
    letI := layerConstantAlgebra R
    letI := layerConstantAlgebra H
    GenusGeTwo k (towerLayerField R) → GenusGeTwo k (towerLayerField H) := by
  letI kR := layerConstantAlgebra R
  letI kH := layerConstantAlgebra H
  intro hG2
  have hk : IsAlgClosed k := hS.1
  have hl : l.Prime := hS.2.2.2.2.2.1
  have hlk : (l : k) ≠ 0 := hS.2.2.2.2.2.2.1
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have hFE := ptTwGenusUpB_le hle
  letI algFE : Algebra (towerLayerField R) (towerLayerField H) := ptTwGenusUpB_alg hFE
  have htow : @IsScalarTower k (towerLayerField R) (towerLayerField H) kR.toSMul algFE.toSMul kH.toSMul :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rw [ptTwGenusUpB_map hFE]; rfl)
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨hFF, g, hg, -⟩ := genRigCof_fun k L A l S hS R hR
  obtain ⟨-, gE, hgE, -⟩ := genRigCof_fun k L A l S hS H hH
  have hyH : y ∈ IntermediateField.fixedField H := (IntermediateField.mem_fixedField_iff _ _).2 hy
  have hylR : y ^ l ∈ IntermediateField.fixedField R := (IntermediateField.mem_fixedField_iff _ _).2 hyl
  have hnotfix : ¬ ∀ σ ∈ R, σ y = y := by
    intro h
    obtain ⟨σ, hσ, hσH⟩ := hne
    exact hσH (hfix σ hσ (h σ hσ))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hnotfix fun σ _ => map_zero σ
  set a : towerLayerField R := ⟨y ^ l, hylR⟩
  have ha0 : a ≠ 0 := by
    intro h
    apply hy0
    have : y ^ l = 0 := congrArg Subtype.val h
    exact pow_eq_zero_iff hl.ne_zero |>.1 this
  set f : (towerLayerField R)ˣ := Units.mk0 a ha0
  have hk' : IsAlgClosed k := hk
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
      have h1 : ((u ^ l : (towerLayerField R)ˣ) : towerLayerField R) = a := by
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
  have h2 : (2 : ℤ) ≤ g := (genusGeTwo_iff k (towerLayerField R) hg).1 hG2
  have hl2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
  have hc : (0 : ℤ) ≤ ((l : ℤ) - 1) *
      (((D.support.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℕ) : ℤ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  refine (genusGeTwo_iff k (towerLayerField H) hgE).2 ?_
  nlinarith


end G
end PadicSections

end
