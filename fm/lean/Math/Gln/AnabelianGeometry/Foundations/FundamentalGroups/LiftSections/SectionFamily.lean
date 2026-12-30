import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.FrobeniusGraphLift
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.SectionConstruction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.LiftGroupLemmas
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem restrict_twT_trivial_of_keeps_valuationRing (hbase : twBase k L A l) {V : HPlace k L} {O : ValuationSubring A}
    (hO : O.comap (algebraMap L A) = V.1) {ta : A ≃ₐ[L] A} (hta : ∀ y : A, ta y ∈ O ↔ y ∈ O) :
    haveI : IsGalois L (twT k L A l (∅ : Set (HPlace k L))) := isGalois_proLTower k L A l _
    AlgEquiv.restrictNormalHom (twT k L A l (∅ : Set (HPlace k L))) ta = 1 := by
  haveI : IsGalois L (twT k L A l (∅ : Set (HPlace k L))) := isGalois_proLTower k L A l _
  have hL : ∀ a : L, ((algebraMap L (twT k L A l (∅ : Set (HPlace k L))) a :
      twT k L A l (∅ : Set (HPlace k L))) : A) = algebraMap L A a := fun a => rfl
  let Wt : towerPlace k L A l (∅ : Set (HPlace k L)) :=
    ⟨O.comap (algebraMap (twT k L A l (∅ : Set (HPlace k L))) A), fun ht => V.2.2 (by
      rw [← hO]
      ext a
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have : algebraMap L (twT k L A l (∅ : Set (HPlace k L))) a ∈
          O.comap (algebraMap (twT k L A l (∅ : Set (HPlace k L))) A) := by
        rw [ht]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this ⊢
      exact this), fun c => by
      rw [ValuationSubring.mem_comap]
      have : algebraMap k L c ∈ O.comap (algebraMap L A) := by rw [hO]; exact V.2.1 c
      exact this⟩
  have hnot : ¬ twOverSet k L (∅ : Set (HPlace k L)) _ Wt.1 := by
    rintro ⟨V', hV', -⟩; simp at hV'
  have hstab := (towerUnramifiedOutside_holds k L A l ∅ hbase).2.1 Wt hnot
  have hg : AlgEquiv.restrictNormalHom (twT k L A l (∅ : Set (HPlace k L))) ta ∈ twStab Wt := by
    intro a
    change algebraMap _ A _ ∈ O ↔ algebraMap _ A a ∈ O
    have := AlgEquiv.restrictNormal_commutes ta (twT k L A l (∅ : Set (HPlace k L))) a
    have e : algebraMap _ A ((AlgEquiv.restrictNormalHom (twT k L A l (∅ : Set (HPlace k L))) ta) a)
        = ta (algebraMap _ A a) := this
    rw [e]
    exact hta _
  rw [hstab] at hg
  exact Subgroup.mem_bot.mp hg

end

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

theorem section_family_of_twStab_eq_bot (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (hAlg : Algebra.IsAlgebraic F AA)
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {D : SdDatum l} {Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    (hRestrictedSeriesSubalgebra : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))),
      Φ x' (io y) = io (eb (sdPi D x') y))
    {Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} (hWs : twStab Wx = ⊥)
    (hCont : ∀ U : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))), U.Normal →
      IsOpen (U : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))) →
      ∃ Vg : Subgroup (A ≃ₐ[L] A), IsOpen (Vg : Set (A ≃ₐ[L] A)) ∧ ∀ si ∈ Vg,
        ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+*
          twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
          (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))) →
          (∀ a : L, τ (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a)) →
          (∀ m, τ m ∈ Wx.1 ↔ m ∈ Wx.1) →
          ∀ g g', twIsConj τ g g' → g' * g⁻¹ ∈ U)
    (h : (A ≃ₐ[L] A) → towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)))
    (hh : ∀ si si', h (si * si') = h si * h si')
    (hh1 : ∀ (V : HPlace k L) (O : ValuationSubring A), O.comap (algebraMap L A) = V.1 →
      ∀ ta : A ≃ₐ[L] A, (∀ y : A, ta y ∈ O ↔ y ∈ O) → h ta = 1)
    (hex : ∀ si, ∃ τ, IsPairLift io si (h si) τ ∧ ∀ m, τ m ∈ Wx.1 ↔ m ∈ Wx.1)
    {z : ℕ → k} {c : ℕ} {ep : D.E → ZMod (l ^ c)} {ka : ZMod (l ^ c)}
    {iz : HPlace k L → ZMod (l ^ c)} (hTA : IsTameLiftActionAt io D Φ z c ep ka iz Wx) :
    ∃ a : (A ≃ₐ[L] A) → (D.E ≃ₜ* D.E), (∀ si, a si ∈ InducedLiftAutomorphisms io D Φ si (h si)) ∧
      IsTameSection D z c ep ka iz a := by
  obtain ⟨a, blockMatrix_mul, ha⟩ := exists_multiplicative_section_of_lifts hF hAlg hio hWs D Φ h hh hex
  refine ⟨a, fun si => ?_, blockMatrix_mul, fun U hUn hUo => ?_, fun V O hO ta hta => ?_⟩
  · obtain ⟨τ, hτ, -, hc⟩ := ha si
    exact mem_inducedLiftAutomorphisms_of_isPairLift hτ hc
  · let U' := U.map Φ.toMulEquiv.toMonoidHom
    have hU'n : U'.Normal := Subgroup.Normal.map hUn _ Φ.surjective
    have hU'o : IsOpen (U' : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))) := by
      rw [Subgroup.coe_map]
      exact Φ.toHomeomorph.isOpenMap _ hUo
    obtain ⟨Vg, hVo, hV⟩ := hCont U' hU'n hU'o
    refine ⟨Vg, hVo, fun si hsi x => ?_⟩
    obtain ⟨τ, hτ, hτW, hc⟩ := ha si
    have hm := hV si hsi τ hτ.2 (isPairLift_L hio hτ) hτW (Φ x) (Φ (a si x)) (hc x)
    obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.1 hm
    have : u = a si x * x⁻¹ := by
      apply Φ.injective
      rw [map_mul, map_inv]
      exact hue
    rw [← this]; exact hu
  · obtain ⟨τ, hτ, hτW, hc⟩ := ha ta
    have h1 := hh1 V O hO ta hta
    obtain ⟨j, hjio, hjconj, hjep⟩ := hTA V O hO ta hta τ
      (fun y => by rw [hτ.1, h1]; rfl) hτ.2 hτW
    refine ⟨j, inducedLiftAutomorphisms_J hRestrictedSeriesSubalgebra j hjio, fun x => ?_, hjep⟩
    apply Φ.injective
    rw [map_mul, map_mul, map_inv]
    exact hjconj _ _ (hc x)

end

end G
end PadicSections

end
