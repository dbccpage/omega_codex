import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedEigencharacters.KummerUniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.BottomLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PrescribedOrders

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem placeElement_top_one {G : Type} [Group G] (si : G) : placeElement₂ (⊤ : Subgroup G) si 1 = si := by
  have h : {e : ℕ | 1 ≤ e ∧ si ^ e ∈ (⊤ : Subgroup G)} = Set.Ici 1 := by
    ext e; simp
  simp only [placeElement₂, one_mul, inv_one, mul_one]
  rw [h, csInf_Ici, pow_one]

theorem comap_towerLayerField_top_eq (S : Set (HPlace k L)) (W : towerPlace k L A l S) (V : HPlace k L)
    (hW : W.1.comap (algebraMap L _) = V.1) :
    W.1.comap (algebraMap (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) (twT k L A l S)) =
      (bottomLayerPlace (A := A) (l := l) S V).1 := by
  ext x
  show (x : twT k L A l S) ∈ W.1 ↔ (ptTwBigK_e (A := A) (l := l) S).symm x ∈ V.1
  rw [← hW, ValuationSubring.mem_comap]
  have : algebraMap L (twT k L A l S) ((ptTwBigK_e (A := A) (l := l) S).symm x) = (x : twT k L A l S) := by
    have h2 := congrArg Subtype.val ((ptTwBigK_e (A := A) (l := l) S).apply_symm_apply x)
    rw [← h2]; rfl
  rw [this]

theorem exists_character_prescribed_values₂ (hb : twBase k L A l) (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (z : ℕ → k) (hz : twRoots k l z)
    (c : ℕ) (S' : Finset (HPlace k L)) (w : HPlace k L → ZMod (l ^ c)) (hw : ∑ V ∈ S', w V = 0) :
    ∃ ch : towerGaloisGroup₂ k L A l (S' : Set (HPlace k L)) →* Multiplicative (ZMod (l ^ c)),
      IsOpen (ch.ker : Set (towerGaloisGroup₂ k L A l (S' : Set (HPlace k L)))) ∧
      ∀ (W : towerPlace k L A l (S' : Set (HPlace k L))) (V : HPlace k L), V ∈ S' →
        W.1.comap (algebraMap L _) = V.1 → ∀ si, twCan z W si → Multiplicative.toAdd (ch si) = w V := by
  classical
  obtain ⟨hk, hLf, hA, hAlg, hl, hl0⟩ := id hb
  have := hk
  set S : Set (HPlace k L) := (S' : Set (HPlace k L)) with hSd
  set H := (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) with hHd
  have hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) := by rw [hHd, Subgroup.coe_top]; exact isOpen_univ
  have hKc := towerKummerTheory_holds k L A l S hb z hz H hH c
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hk hLf H hH
  have hex := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).2.1
  set pl := bottomLayerPlace (A := A) (l := l) S with hpl
  have hinj : Function.Injective pl := ptTwBigK_inj S
  set S'' : Finset (HPlace k (towerLayerField H)) := S'.image pl with hS''
  let w' : HPlace k (towerLayerField H) → ZMod (l ^ c) := fun V' =>
    if h : ∃ V, pl V = V' then w h.choose else 0
  have hw'v : ∀ V, w' (pl V) = w V := by
    intro V
    have he : ∃ V₁, pl V₁ = pl V := ⟨V, rfl⟩
    simp only [w', dif_pos he]
    rw [hinj he.choose_spec]
  have hw' : ∑ V' ∈ S'', w' V' = 0 := by
    rw [hS'', Finset.sum_image (fun x _ y _ h => hinj h)]
    simp only [hw'v]; exact hw
  have hlc : 1 ≤ l ^ c := Nat.one_le_pow _ _ hl.pos
  have hlk : ((l ^ c : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hl0
  obtain ⟨f, hf, D, hD, hval, -⟩ := exists_mem_twU_with_prescribed_orders hFb hFH hlc hlk S'' w' hw'
  have hset : (S'' : Set (HPlace k (towerLayerField H))) = layerPlaces₂ H := by
    rw [hS'', Finset.coe_image, ptTwBigK_set S]
  have hfU : f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c) := by
    obtain ⟨D₁, hD₁, hD₁S⟩ := hf
    refine ⟨D₁, hD₁, fun V hV => hD₁S V ?_⟩
    intro hm; apply hV; rw [← hset]; exact hm
  obtain ⟨ch', hch'o, hrel⟩ := hKc.2.2.2.1 f hfU
  let j : towerGaloisGroup₂ k L A l S →* H := (MulEquiv.toMonoidHom (Subgroup.topEquiv).symm)
  refine ⟨ch'.comp j, ?_, ?_⟩
  · have hjc : Continuous (fun g : towerGaloisGroup₂ k L A l S => (⟨g, trivial⟩ : H)) :=
      Continuous.subtype_mk continuous_id _
    have e : ((ch'.comp j).ker : Set (towerGaloisGroup₂ k L A l S)) =
        (fun g : towerGaloisGroup₂ k L A l S => (⟨g, trivial⟩ : H)) ⁻¹' (ch'.ker : Set H) := by
      ext g; exact Iff.rfl
    rw [e]; exact hch'o.preimage hjc
  · intro W V hV hW si hsi
    have hv := hKc.2.2.2.2.2 f hfU ch' hrel W si hsi (pl V) (comap_towerLayerField_top_eq S W V hW)
    rw [placeElement_top_one, ordAt_eq_of_isDivOf₂ hex hD (pl V)] at hv
    have hm : pl V ∈ S'' := Finset.mem_image_of_mem pl hV
    rw [hval (pl V) hm, hw'v] at hv
    rw [← hv]
    unfold sdEval
    rw [dif_pos (show si ∈ H from trivial)]
    rfl

end G
end PadicSections

end
