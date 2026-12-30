import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedEigencharacters.FrobeniusImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionIsMinusOne
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open B

theorem units_map_mem_divisibleDivisorUnits {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) {n : ℕ}
    (f : Fˣ) (hf : f ∈ divisibleDivisorUnits k F n) : Units.map s.σ.toMonoidHom f ∈ divisibleDivisorUnits k F n := by
  obtain ⟨E, hE⟩ := hf
  exact ⟨HDiv.push s E, by
    rw [← map_nsmul]; exact PadicSections.K.InvolutionNegOnCharacters.isDivOf_push s hE⟩

theorem rootDivisorClass_units_map {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
    (hex : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (hd : PlaceDegreeAutInvariant.{0})
    (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) {n : ℕ} (hl : 0 < n) (s : ConstantPreservingAut₃ k F)
    (f : divisibleDivisorUnits k F n) :
    rootDivisorClass hdeg hl ⟨Units.map s.σ.toMonoidHom (f : Fˣ), units_map_mem_divisibleDivisorUnits s f f.2⟩ =
      PicardZero.push hd s (rootDivisorClass hdeg hl f) := by
  have hE := PadicSections.K.InvolutionNegOnCharacters.isDivOf_push s (rootDivisor_spec f)
  rw [map_nsmul] at hE
  have h0 : HDiv.push s (rootDivisor f) ∈ DegreeZeroDivisors k F :=
    (DegreeZeroDivisors.push hd s ⟨rootDivisor f, mem_degreeZero_of_isDivOf_nsmul hdeg hl (f : Fˣ).ne_zero (rootDivisor_spec f)⟩).2
  rw [rootDivisorClass_eq hex hdeg hl _ hE h0]
  rfl

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_injective_to_fixed_pic0 [IsAlgClosed k] (hK : TowerKummerTheory) (hC : CanonicalGeneratorExistsUnique) (hb : twBase k L A l)
    (z : ℕ → k) (hz : twRoots k l z) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (hF : twFrob Q ph) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hst : ptStab H ph) (hQ : 0 < Q) (c : ℕ) :
    ∃ Φ : {ch : H →* Multiplicative (ZMod (l ^ c)) // IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch ∧
          ∀ g g' : H, twIsConj ph (g : towerGaloisGroup₂ k L A l S) (g' : towerGaloisGroup₂ k L A l S) → ch g' = ch g ^ Q} →
        {y : PicardZero k (towerLayerField H) //
          PicardZero.push placeDegreeAutInvariant_holds (layerRestrictAut H ph hst Q hQ hF.2.2.2.1) y = y},
      Function.Injective Φ := by
  obtain ⟨hk, hLf, hA, hAlg, hl, hl0⟩ := id hb
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hk hLf H hH
  have hex := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).2.1
  have hdeg := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed k (towerLayerField H) hFH
  have hn : 0 < l ^ c := pow_pos hl.pos c
  set s := layerRestrictAut H ph hst Q hQ hF.2.2.2.1 with hs
  have hKc := hK k L A l S hb z hz H hH c
  have huq : ∀ f : (towerLayerField H)ˣ, f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c) →
      ∀ ch ch', IsLayerKummerCharacter z c H (f : towerLayerField H) ch → IsLayerKummerCharacter z c H (f : towerLayerField H) ch' → ch = ch' := by
    intro f hf ch ch' h h'
    obtain ⟨y, hy⟩ := hKc.1 f hf
    exact isKummerCharacter_unique₄ z hz hl.pos c H (f : towerLayerField H) f.ne_zero y hy ch ch' h h'
  have hex2 : ∀ ch : {ch : H →* Multiplicative (ZMod (l ^ c)) // IsOpen (ch.ker : Set H) ∧
      IsUnramifiedTowerCharacter H ch ∧ ∀ g g' : H, twIsConj ph (g : towerGaloisGroup₂ k L A l S) (g' : towerGaloisGroup₂ k L A l S) →
        ch g' = ch g ^ Q}, ∃ f : divisibleDivisorUnits k (towerLayerField H) (l ^ c),
        IsLayerKummerCharacter z c H ((f : (towerLayerField H)ˣ) : towerLayerField H) ch.1 := by
    intro ch
    obtain ⟨f, hfU, hrel⟩ := hKc.2.1 ch.1 ch.2.1
    exact ⟨⟨f, mem_divisibleDivisorUnits_of_isKummerCharacter hK hC hb z hz H hH c ch.1 ch.2.2.1 f hfU hrel⟩, hrel⟩
  choose fc hfc using hex2
  have hfix : ∀ ch, PicardZero.push placeDegreeAutInvariant_holds s (rootDivisorClass hdeg hn (fc ch)) =
      rootDivisorClass hdeg hn (fc ch) := by
    intro ch
    set f := fc ch with hfdef
    set sf : divisibleDivisorUnits k (towerLayerField H) (l ^ c) :=
      ⟨Units.map s.σ.toMonoidHom (f : (towerLayerField H)ˣ), units_map_mem_divisibleDivisorUnits s f f.2⟩ with hsf
    have hrs : IsLayerKummerCharacter z c H ((sf : (towerLayerField H)ˣ) : towerLayerField H) ch.1 :=
      isKummerCharacter_frobenius_image hb z hz Q ph hF H hH hst c ch.1 ch.2.2.2 _ (hfc ch)
    set v : divisibleDivisorUnits k (towerLayerField H) (l ^ c) := sf * f⁻¹ with hv
    obtain ⟨chv, -, hrv⟩ := hKc.2.2.2.1 v (mem_twUSet_of_mem_divisibleDivisorUnits _ v.2)
    have hvf : IsLayerKummerCharacter z c H (((v * f : divisibleDivisorUnits k (towerLayerField H) (l ^ c)) : (towerLayerField H)ˣ) : towerLayerField H)
        (chv * ch.1) :=
      hKc.2.2.2.2.1 v (mem_twUSet_of_mem_divisibleDivisorUnits _ v.2) f (mem_twUSet_of_mem_divisibleDivisorUnits _ f.2) chv ch.1 hrv (hfc ch)
    have hvf' : v * f = sf := by rw [hv, inv_mul_cancel_right]
    rw [hvf'] at hvf
    have h1 : chv * ch.1 = 1 * ch.1 := by
      rw [one_mul]; exact huq _ (mem_twUSet_of_mem_divisibleDivisorUnits _ sf.2) _ _ hvf hrs
    have h2 : chv = 1 := mul_right_cancel h1
    rw [h2] at hrv
    have hvP : (v : (towerLayerField H)ˣ) ∈ twPow (towerLayerField H) (l ^ c) :=
      (hKc.2.2.1 v (mem_twUSet_of_mem_divisibleDivisorUnits _ v.2)).1 hrv
    have hker : v ∈ (rootDivisorClassHom hex hdeg hn).ker := by
      rw [rootDivisorClassHom_ker PadicSections.V.CBaseT_base hFH hdeg hn, Subgroup.mem_subgroupOf]; exact hvP
    have e : rootDivisorClassHom hex hdeg hn sf = rootDivisorClassHom hex hdeg hn f := by
      rw [← hvf', map_mul, MonoidHom.mem_ker.1 hker, one_mul]
    have e2 := congrArg (fun x => ((Multiplicative.toAdd x : Pic0Tors k (towerLayerField H) (l ^ c)) :
      PicardZero k (towerLayerField H))) e
    rw [← rootDivisorClass_units_map hex placeDegreeAutInvariant_holds hdeg hn s f]
    exact e2
  refine ⟨fun ch => ⟨rootDivisorClass hdeg hn (fc ch), hfix ch⟩, ?_⟩
  intro ch1 ch2 h12
  have h := congrArg Subtype.val h12
  have e : rootDivisorClassHom hex hdeg hn (fc ch1) = rootDivisorClassHom hex hdeg hn (fc ch2) := by
    apply Multiplicative.toAdd.injective
    exact Subtype.ext h
  have hker : fc ch1 * (fc ch2)⁻¹ ∈ (rootDivisorClassHom hex hdeg hn).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
  rw [rootDivisorClassHom_ker PadicSections.V.CBaseT_base hFH hdeg hn, Subgroup.mem_subgroupOf] at hker
  set w : divisibleDivisorUnits k (towerLayerField H) (l ^ c) := fc ch1 * (fc ch2)⁻¹ with hw
  have hw1 : IsLayerKummerCharacter z c H ((w : (towerLayerField H)ˣ) : towerLayerField H) 1 :=
    (hKc.2.2.1 _ (mem_twUSet_of_mem_divisibleDivisorUnits _ w.2)).2 hker
  have hw2 : IsLayerKummerCharacter z c H (((w * fc ch2 : divisibleDivisorUnits k (towerLayerField H) (l ^ c)) : (towerLayerField H)ˣ) : towerLayerField H)
      (1 * ch2.1) :=
    hKc.2.2.2.2.1 _ (mem_twUSet_of_mem_divisibleDivisorUnits _ w.2) _ (mem_twUSet_of_mem_divisibleDivisorUnits _ (fc ch2).2) 1 ch2.1 hw1 (hfc ch2)
  have hw3 : w * fc ch2 = fc ch1 := by rw [hw, inv_mul_cancel_right]
  rw [hw3, one_mul] at hw2
  exact Subtype.ext (huq _ (mem_twUSet_of_mem_divisibleDivisorUnits _ (fc ch1).2) _ _ (hfc ch1) hw2)

end G
end PadicSections

end
