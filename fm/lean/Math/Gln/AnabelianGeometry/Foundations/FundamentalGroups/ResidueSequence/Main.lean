import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ResidueSequence.PlacesOfOpenSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerHypotheses_insert {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} {x : HPlace k L} (hT : twTowHyp k L A l S)
    (hx : x ∉ S) : twTowHyp k L A l (insert x S) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hS, hg⟩ := hT
  refine ⟨h1, h2, h3, h4, h5, h6, h7, hS.insert x, fun g hg' => ?_⟩
  have := hg g hg'
  rw [Set.ncard_insert_of_notMem hx hS]
  push_cast
  linarith

theorem datum_residueProperty_of_generators (hK : TowerKummerTheory) (hC : CanonicalGeneratorExistsUnique) (hCC : CanonicalGeneratorConj)
    {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} {x : HPlace k L} {z : ℕ → k} {W : towerPlace k L A l (insert x S)} {r : ℕ}
    {Wc : Fin r → towerPlace k L A l (insert x S)} {de : towerGaloisGroup₂ k L A l (insert x S)}
    {cf : Fin r → towerGaloisGroup₂ k L A l (insert x S)}
    (hT : twTowHyp k L A l S) (hx : x ∉ S) (hz : twRoots k l z)
    (hW : W.1.comap (algebraMap L _) = x.1)
    (hWc : ∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1)
    (hWu : ∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1)
    (hde : twCan z W de) (hci : ∀ i, twCan z (Wc i) (cf i))
    (gen : Option (Fin r) → towerGaloisGroup₂ k L A l (insert x S)) (hg0 : gen none = de)
    (hg1 : ∀ i, gen (some i) = cf i) (cc : ℕ) (H : Subgroup (towerGaloisGroup₂ k L A l (insert x S)))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l (insert x S))))
    (R : Finset (Option (Fin r) × towerGaloisGroup₂ k L A l (insert x S))) (hR : sdReps gen H R) :
    (∀ ch : H →* Multiplicative (ZMod (l ^ cc)), IsOpen (ch.ker : Set H) →
        ∑ y ∈ R, sdEval H ch (placeElement₂ H (gen y.1) y.2) = 0) ∧
      (∀ f : Option (Fin r) × towerGaloisGroup₂ k L A l (insert x S) → ZMod (l ^ cc), ∑ y ∈ R, f y = 0 →
        ∃ ch : H →* Multiplicative (ZMod (l ^ cc)), IsOpen (ch.ker : Set H) ∧
          ∀ y ∈ R, sdEval H ch (placeElement₂ H (gen y.1) y.2) = f y) := by
  have hT' := towerHypotheses_insert hT hx
  obtain ⟨hk, hFb, hLf, hAc, hA, hl, hl0, -⟩ := hT'
  haveI := hk
  have hb : twBase k L A l := ⟨hk, hLf, hAc, hA, hl, hl0⟩
  have hG := (galois_towerGroup_isProL k L A l (insert x S) hb).1
  letI := layerConstantAlgebra H
  let Wg : Option (Fin r) → towerPlace k L A l (insert x S) := fun o => o.elim W Wc
  have hcan : ∀ o, twCan z (Wg o) (gen o) := by
    intro o; cases o with
    | none => rw [hg0]; exact hde
    | some i => rw [hg1]; exact hci i
  have hst : ∀ o, twStab (Wg o) = (Subgroup.zpowers (gen o)).topologicalClosure :=
    fun o => (hC k L A l _ hb z hz (Wg o)).2 _ (hcan o)
  have hsep : ∀ o o', (Wg o).1.comap (algebraMap L _) = (Wg o').1.comap (algebraMap L _) →
      o = o' := by
    intro o o' he
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some j =>
        obtain ⟨V, hV, hVj⟩ := hWc j
        exact absurd ((Subtype.ext (hW.symm.trans (he.trans hVj)) : x = V) ▸ hV) hx
    | some i =>
      cases o' with
      | none =>
        obtain ⟨V, hV, hVi⟩ := hWc i
        exact absurd ((Subtype.ext (hW.symm.trans (he.symm.trans hVi)) : x = V) ▸ hV) hx
      | some j =>
        obtain ⟨V, hV, hVi⟩ := hWc i
        exact congrArg some ((hWu V hV).unique hVi (he.symm.trans hVi))
  have hcov : ∀ V₀ ∈ insert x S, ∃ o, (Wg o).1.comap (algebraMap L _) = V₀.1 := by
    intro V₀ hV₀
    rcases Set.mem_insert_iff.1 hV₀ with h | h
    · exact ⟨none, h ▸ hW⟩
    · obtain ⟨i, hi, -⟩ := hWu V₀ h
      exact ⟨some i, hi⟩
  have hover : ∀ o, ∃ V₀ ∈ insert x S, (Wg o).1.comap (algebraMap L _) = V₀.1 := by
    intro o; cases o with
    | none => exact ⟨x, Set.mem_insert _ _, hW⟩
    | some i =>
      obtain ⟨V, hV, h⟩ := hWc i
      exact ⟨V, Set.mem_insert_of_mem _ hV, h⟩
  let pl : Option (Fin r) × towerGaloisGroup₂ k L A l (insert x S) → HPlace k (towerLayerField H) :=
    fun y => towerPlaceRestrictLayer hA H (ptCuspA_act y.2 (Wg y.1))
  have hinj : Set.InjOn pl R := fun y hy y' hy' he =>
    place_restrict_act_injective hG gen Wg hst hsep H hH R hR y hy y' hy' (congrArg Subtype.val he)
  classical
  let Tf := R.image pl
  have hTf : ∀ V, V ∈ Tf ↔ V ∈ layerPlaces₂ H := by
    intro V
    constructor
    · intro hV
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hV
      exact liesOver_of_place_restrict_act_eq Wg hover H y.2 y.1 _ rfl
    · intro hV
      obtain ⟨y, hy, he⟩ := place_restrict_act_surjective hb gen Wg hst hcov H R hR V hV
      exact Finset.mem_image.2 ⟨y, hy, Subtype.ext he⟩
  have hFH : IsFunField k (towerLayerField H) := (ptFun_holds k L A l (insert x S) (towerHypotheses_insert hT hx) H hH).1
  have hu := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).2.1
  have hd1 := PadicSections.V.CPDeg1_main k (towerLayerField H) hFH
  have hdp := PadicSections.K.deg_principal_eq_zero k (towerLayerField H) hFH
  haveI : NeZero (l ^ cc) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hdiv : ∀ x : PicardZero k (towerLayerField H), ∃ y : PicardZero k (towerLayerField H), (l ^ cc) • y = x :=
    PadicSections.K.picZero_divisible_finiteField_closure k (towerLayerField H) hFb hFH (l ^ cc) (Nat.one_le_pow _ _ hl.pos)
      (by push_cast; exact pow_ne_zero _ hl0)
  have hKH := hK k L A l (insert x S) hb z hz H hH cc
  have hval : ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ cc), ∀ ch, IsLayerKummerCharacter z cc H f ch →
      ∀ y : Option (Fin r) × towerGaloisGroup₂ k L A l (insert x S),
        sdEval H ch (placeElement₂ H (gen y.1) y.2) =
          ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt ((f : towerLayerField H)) (pl y) : ℤ) : ZMod (l ^ cc)) := by
    intro f hf ch hch y
    rw [placeElement_eq_conj_one]
    exact hKH.2.2.2.2.2 f hf ch hch (ptCuspA_act y.2 (Wg y.1)) _
      (hCC k L A l _ hb z hz (Wg y.1) _ y.2 (gen y.1) (fun a => Iff.rfl) (hcan y.1)) (pl y) rfl
  refine ⟨fun ch hch => ?_, fun fam hfam => ?_⟩
  · obtain ⟨f, hf, hrel⟩ := hKH.2.1 ch hch
    rw [Finset.sum_congr rfl (fun y _ => hval f hf ch hrel y)]
    exact (Finset.sum_image (f := fun V => ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt ((f : towerLayerField H)) V : ℤ) : ZMod (l ^ cc)))
      hinj).symm.trans (sum_ordAt_eq_zero hu hd1 hdp Tf hTf hf)
  · let a : HPlace k (towerLayerField H) → ZMod (l ^ cc) := fun V =>
      if h : ∃ y ∈ R, pl y = V then fam h.choose else 0
    have ha : ∀ y ∈ R, a (pl y) = fam y := by
      intro y hy
      have h : ∃ y' ∈ R, pl y' = pl y := ⟨y, hy, rfl⟩
      simp only [a, dif_pos h]
      rw [hinj h.choose_spec.1 hy h.choose_spec.2]
    have hsa : ∑ V ∈ Tf, a V = 0 := by
      rw [Finset.sum_image hinj, Finset.sum_congr rfl ha]; exact hfam
    obtain ⟨f, hf, hford⟩ := exists_unit_ordAt_eq_of_sum_eq_zero hu hd1 hdiv Tf hTf a hsa
    obtain ⟨ch, hch, hrel⟩ := hKH.2.2.2.1 f hf
    refine ⟨ch, hch, fun y hy => ?_⟩
    rw [hval f hf ch hrel y, hford (pl y) (Finset.mem_image_of_mem pl hy), ha y hy]

theorem datum_residueProperty_of_kummer_of_canonicalGenerator (hK : TowerKummerTheory) (hC : CanonicalGeneratorExistsUnique) (hCC : CanonicalGeneratorConj) : TwResC := by
  intro k L A _ _ _ _ _ l S x z W r Wc de cf hc ht hp hf hyp
  obtain ⟨hT, hx, hz, hW, hWc, hWu, hde, hci⟩ := hyp
  intro cc H hH R hR
  exact datum_residueProperty_of_generators hK hC hCC hT hx hz hW hWc hWu hde hci
    (sdGen (twSdDat l (insert x S) hc ht hp hf r de cf)) rfl (fun _ => rfl) cc H hH R hR

end G
end PadicSections

end
