import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.KummerImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.KummerCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem isKummerCharacter_unique₄ (z : ℕ → k) (hz : twRoots k l z) (hl : 0 < l) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H) (hf : f ≠ 0) (y : twT k L A l S)
    (hy : y ^ (l ^ c) = (f : twT k L A l S)) (ch ch' : H →* Multiplicative (ZMod (l ^ c)))
    (h : IsLayerKummerCharacter z c H f ch) (h' : IsLayerKummerCharacter z c H f ch') : ch = ch' := by
  haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne'⟩
  have hζ : IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z c))) (l ^ c) :=
    (hz c).1.map_of_injective (f := (algebraMap L (twT k L A l S)).comp (algebraMap k L))
      (RingHom.injective _)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne')] at hy
    exact hf (Subtype.ext hy.symm)
  ext g
  have e1 := h g y hy
  have e2 := h' g y hy
  rw [e1] at e2
  have e3 := mul_right_cancel₀ hy0 e2
  have e4 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e3
  exact congrArg Multiplicative.ofAdd (ZMod.val_injective _ e4)

theorem mem_divisibleDivisorUnits_of_isKummerCharacter (hK : TowerKummerTheory) (hC : CanonicalGeneratorExistsUnique) (hb : twBase k L A l) (z : ℕ → k)
    (hz : twRoots k l z) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (c : ℕ) (ch : H →* Multiplicative (ZMod (l ^ c))) (hur : IsUnramifiedTowerCharacter H ch) (f : (towerLayerField H)ˣ)
    (hfU : f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c)) (hrel : IsLayerKummerCharacter z c H (f : towerLayerField H) ch) :
    f ∈ divisibleDivisorUnits k (towerLayerField H) (l ^ c) := by
  obtain ⟨hk, hLf, hA, hAlg, hl, hl0⟩ := id hb
  haveI := hk
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hk hLf H hH
  have hex := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).2.1
  obtain ⟨D, hD, -⟩ := id hfU
  have hdiv : ∀ V, ((l ^ c : ℕ) : ℤ) ∣ D V := by
    intro V
    obtain ⟨W, hWV⟩ := layerPlace_extends_to_tower H V
    obtain ⟨si, hsi, -⟩ := (hC k L A l S hb z hz W).1
    have hv := (hK k L A l S hb z hz H hH c).2.2.2.2.2 f hfU ch hrel W si hsi V hWV
    have h0 : sdEval H ch (placeElement₂ H si 1) = 0 := by
      unfold sdEval
      split_ifs with hp
      · have hpI : placeElement₂ H si 1 ∈ twStab W := by
          simp only [placeElement₂, one_mul, inv_one, mul_one]
          exact (twStab W).pow_mem hsi.1 _
        rw [hur W ⟨_, hp⟩ hpI]; rfl
      · rfl
    rw [h0, ordAt_eq_of_isDivOf₂ hex hD V] at hv
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hv.symm
  have hE : (l ^ c) • D.mapRange (fun a => a / ((l ^ c : ℕ) : ℤ)) (by simp) = D := by
    ext V
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hdiv V)
  exact ⟨D.mapRange (fun a => a / ((l ^ c : ℕ) : ℤ)) (by simp), by rw [hE]; exact hD⟩

theorem mem_twUSet_of_mem_divisibleDivisorUnits {H : Subgroup (towerGaloisGroup₂ k L A l S)} {n : ℕ} (f : (towerLayerField H)ˣ)
    (hf : f ∈ divisibleDivisorUnits k (towerLayerField H) n) : f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) n := by
  obtain ⟨E, hE⟩ := hf
  exact ⟨n • E, hE, fun V _ => by
    rw [Finsupp.smul_apply, nsmul_eq_mul]; exact_mod_cast dvd_mul_right _ _⟩

end G
end PadicSections

end
