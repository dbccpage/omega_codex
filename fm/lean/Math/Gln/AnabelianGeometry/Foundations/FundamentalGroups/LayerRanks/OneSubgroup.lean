import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.GenusMonotone
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.FixedFieldGerms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.PicardTorsionCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.Lemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.PTorsionBound
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace LimitSubgroupRank

open B LabelledGroupData UltralimitFunctionField

theorem dat_rk {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (l m b j : ℕ) {n s : ℕ} {Q : Type} [Group Q] (S : Fin n → HPlace K F)
    (nuS : towerGaloisGroup₂ K F E l (Set.range S) →* Q) (ze : K) (P : Fin s → HPlace K F)
    (H : Subgroup (towerGaloisGroup₂ K F E l (FrattiniFrame.labelledPlaces S P) ⧸ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l (FrattiniFrame.labelledPlaces S P)) l (max j m))) :
    (FrattiniFrame.dat K F E l m b j S nuS ze P).rk H =
      (letI := layerConstantAlgebra (H.comap (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l (FrattiniFrame.labelledPlaces S P)) l (max j m))))
      Nat.card (Pic0Tors K (towerLayerField (H.comap (QuotientGroup.mk'
        (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l (FrattiniFrame.labelledPlaces S P)) l (max j m))))) (ringChar K))) := rfl


variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem rk_one (hL0 : LimitLayerEqGermsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hPA : ∀ (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)] (g' : ℤ),
      UltralimitFunFieldAE (k := k) (L := F) U g')
    (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (J : As →+* UP U A) (hJ : IsEmb Sf iota As J) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q)
    {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i))
    (hP : ∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) (j : ℕ)
    (e : ∀ i, (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp →*
      (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp)
    (he : IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e)
    [Finite (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp]
    (H' : Subgroup (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp) :
    ∀ᶠ i in (U : Filter ℕ), (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).rk H' =
      (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).rk (H'.comap (e i)) := by
  classical
  have hp : p.Prime := hyp.2.1
  haveI : ∀ i, CharP (k i) p := hyp.2.2.1
  haveI : ∀ i, IsAlgClosed (k i) := fun i => (hyp.1 i).1
  set Ni := fun i => FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)
    with hNi
  set Ns := FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)
    with hNs
  have hNo : ∀ᶠ i in (U : Filter ℕ), IsOpen ((Ni i : Subgroup _) : Set (towerGaloisGroup₂ (k i) (L i) (A i) l
      (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))) := by
    filter_upwards [he.1] with i hb
    exact LayerRankPreliminaries.isOpen_frattini_of_finite_quotient l (max j m) (Finite.of_injective (e i) hb.1)
  set Ki := fun i => (H'.comap (e i)).comap (QuotientGroup.mk' (Ni i)) with hKi
  set Ks := fun i => if IsOpen ((Ki i : Subgroup _) : Set (towerGaloisGroup₂ (k i) (L i) (A i) l
      (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))) then Ki i else ⊤ with hKsd
  have hKs : ∀ᶠ i in (U : Filter ℕ), Ks i = Ki i := by
    filter_upwards [hNo] with i hN
    have : IsOpen ((Ki i : Subgroup _) : Set (towerGaloisGroup₂ (k i) (L i) (A i) l
        (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))) :=
      Subgroup.isOpen_mono (FixedFieldBoundedGerms.le_comap_quotientGroup_mk_via_frattini (Ni i) (H'.comap (e i))) hN
    simp only [hKsd, if_pos this]
  have hKo : ∀ i, IsOpen ((Ks i : Subgroup _) : Set (towerGaloisGroup₂ (k i) (L i) (A i) l
      (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))) := by
    intro i
    simp only [hKsd]
    split_ifs with h
    · exact h
    · rw [Subgroup.coe_top]; exact isOpen_univ
  have hT := fun i => LayerRankPreliminaries.towHyp S nu ze Sf iota pl As hyp P i
  have hfun := fun i => ptFun_holds (k i) (L i) (A i) l _ (hT i) (Ks i) (hKo i)
  have hff := fun i => (hfun i).1
  choose gi hgi hgu using fun i => (hfun i).2
  obtain ⟨-, d, hd, -, gM, hgM, -⟩ := hL0 hyp J hJ s P hP (max j m)
  have hgb : ∀ᶠ i in (U : Filter ℕ), gi i ≤ gM.toNat := by
    filter_upwards [hgM, hNo, hKs] with i h1 h2 h3
    have hle : Ni i ≤ Ks i := by rw [h3]; exact FixedFieldBoundedGerms.le_comap_quotientGroup_mk_via_frattini _ _
    have := GenusMonotoneInTower.genus_le (hT i) (Ks i) (hKo i) (Ni i) h2 hle (gi i) gM (hgi i) h1
    omega
  obtain ⟨c, hc⟩ := LayerRankPreliminaries.ae_const gi _ hgb
  letI instF : ∀ i, Algebra (k i) (towerLayerField (Ks i)) := fun i => layerConstantAlgebra (Ks i)
  have hStd : EventualGenusHypotheses (k := k) (L := fun i => towerLayerField (Ks i)) U (c : ℤ) :=
    ⟨fun i => ⟨(hyp.1 i).1, hff i⟩, by filter_upwards [hc] with i hi; rw [← hi]; exact hgi i⟩
  obtain ⟨Sfam, -, hSf, -, -, -, hcnt, -⟩ := hPA (fun i => towerLayerField (Ks i)) (c : ℤ) hStd
  have hbd : ∀ᶠ i in (U : Filter ℕ), Nat.card (Pic0Tors (k i) (towerLayerField (Ks i)) p) ≤ p ^ c := by
    filter_upwards [hc] with i hi
    have := card_picZero_pTorsion_le_pow_genus (k i) (towerLayerField (Ks i)) p hp (hyp.2.2.2.1 i) (hff i) c (hi ▸ hgi i)
    exact this.2
  obtain ⟨c2, hc2⟩ := LayerRankPreliminaries.ae_const _ _ hbd
  have hcS := (hcnt p hp.one_lt.le).2 c2 hc2
  set Ts := twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) with hTs
  set X := IntermediateField.fixedField (H'.comap (QuotientGroup.mk' Ns)) with hX
  letI instX : Algebra (UP U k) X := ((algebraMap Sf X).comp (algebraMap (UP U k) Sf)).toAlgebra
  let Jx : X →+* UP U A := J.comp ((Ts.val.toRingHom).comp (X.val.toRingHom))
  let io : ∀ i, towerLayerField (Ks i) →+* A i := fun i =>
    ((twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val.toRingHom).comp
      ((IntermediateField.fixedField (Ks i)).val.toRingHom)
  have hR : Set.range Jx = {x | ∃ w : ∀ i, towerLayerField (Ks i), (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
      functionDegree₂ (k i) (towerLayerField (Ks i)) (w i) ≤ N) ∧ x = mk U (fun i => io i (w i))} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨yi, hmem, ⟨N, hN⟩, hJy⟩ := FixedFieldBoundedGerms.fwd S nu ze Sf iota pl As hL0 hyp J hJ nuL P hP j e he
        H' Ks hKs (y : Ts) y.2
      refine ⟨fun i => if h : yi i ∈ IntermediateField.fixedField (Ks i) then ⟨yi i, h⟩ else 0, ⟨N, ?_⟩, ?_⟩
      · filter_upwards [hmem, hN] with i h1 h2
        simp only [dif_pos h1]
        unfold SubfieldElementDegree at h2
        rw [dif_pos h1] at h2
        exact h2
      · show J ((y : Ts) : As) = _
        rw [hJy, ultraproduct_field_mk_eq_iff_eventually_eq]
        filter_upwards [hmem] with i h1
        simp only [dif_pos h1]
        rfl
    · rintro ⟨w, ⟨N, hN⟩, rfl⟩
      obtain ⟨y, hy, hJy⟩ := FixedFieldBoundedGerms.bwd S nu ze Sf iota pl As hL0 hyp J hJ nuL P hP j e he H' Ks hKs
        (fun i => (w i : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))))
        (Filter.Eventually.of_forall fun i => (w i).2)
        ⟨N, by
          filter_upwards [hN] with i h
          unfold SubfieldElementDegree
          rw [dif_pos (w i).2]
          exact h⟩
      exact ⟨⟨y, hy⟩, hJy⟩
  have hcc : ∀ c : UP U k, Jx (algebraMap (UP U k) X c) =
      BoundedGermPicardTorsionCount.upMap io (algebraMap (UP U k) (UP U fun i => towerLayerField (Ks i)) c) := by
    intro c
    obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
    show J (algebraMap Sf As (algebraMap (UP U k) Sf (mk U c0))) = _
    rw [hJ, iota.commutes]
    rfl
  have hXc := BoundedGermPicardTorsionCount.card_eq io X Jx Sfam hSf hR hcc p
  filter_upwards [hc2, hKs] with i h1 h2
  have eS : (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).rk H' = c2 := by
    show Nat.card (Pic0Tors (UP U k) X (ringChar (UP U k))) = c2
    rw [LayerRankPreliminaries.up_char (U := U) hp hyp.2.2.1, hXc, hcS]
  have eI : (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).rk (H'.comap (e i)) = c2 := by
    show (letI := layerConstantAlgebra (Ki i); Nat.card (Pic0Tors (k i) (towerLayerField (Ki i)) (ringChar (k i)))) = c2
    rw [ringChar.eq (k i) p, ← h2]
    exact h1
  rw [eS, eI]

end LimitSubgroupRank
end G
end PadicSections
