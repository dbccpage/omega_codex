import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.LayerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.RelativeDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.DegreeComparison
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.GaloisGenerator

noncomputable section

namespace PadicSections
namespace G
namespace FixedFieldBoundedGerms

open B LabelledGroupData UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem lift_ae (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q) {s : ℕ}
    (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ)
    (e : ∀ i, (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp →*
      (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp)
    (he : ∀ᶠ i in (U : Filter ℕ), Function.Bijective (e i))
    (x : (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp) :
    ∃ gi : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
      ∀ᶠ i in (U : Filter ℕ), e i (QuotientGroup.mk' _ (gi i)) = x := by
  classical
  refine ⟨fun i => if h : ∃ g : towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
      e i (QuotientGroup.mk' _ g) = x then h.choose else 1, ?_⟩
  filter_upwards [he] with i hb
  have h : ∃ g : towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
      e i (QuotientGroup.mk' _ g) = x := by
    obtain ⟨z, hz⟩ := hb.2 x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) z
    exact ⟨g, hz⟩
  simp only [dif_pos h]
  exact h.choose_spec


theorem le_comap_quotientGroup_mk_via_frattini {G : Type} [Group G] (N : Subgroup G) [N.Normal] (H' : Subgroup (G ⧸ N)) :
    N ≤ H'.comap (QuotientGroup.mk' N) := by
  intro x hx
  rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
  exact H'.one_mem

theorem fwd (hL0 : LimitLayerEqGermsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (J : As →+* UP U A) (hJ : IsEmb Sf iota As J) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q)
    {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i))
    (hP : ∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) (j : ℕ)
    (e : ∀ i, (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp →*
      (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp)
    (he : IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e)
    (H' : Subgroup (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp) [Finite H']
    (Ks : ∀ i, Subgroup (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))))
    (hKs : ∀ᶠ i in (U : Filter ℕ), Ks i = (H'.comap (e i)).comap (QuotientGroup.mk'
      (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m))))
    (y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))
    (hy : y ∈ IntermediateField.fixedField (H'.comap (QuotientGroup.mk'
      (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m))))) :
    ∃ yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
      (∀ᶠ i in (U : Filter ℕ), yi i ∈ IntermediateField.fixedField (Ks i)) ∧
      (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), SubfieldElementDegree (k i) (L i)
        (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
        (IntermediateField.fixedField (Ks i)) (yi i) ≤ N) ∧
      J (y : As) = mk U (fun i => (yi i : A i)) := by
  classical
  set Ns := FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)
  have hyM : y ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) :=
    ptTwGenusUpB_le (le_comap_quotientGroup_mk_via_frattini Ns H') hy
  obtain ⟨himg, d, hd, -⟩ := hL0 hyp J hJ s P hP (max j m)
  have hx : J (y : As) ∈ J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l
      (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
      (⟨y, h⟩ : twT (UP U k) Sf As l _) ∈
        FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))} :=
    ⟨(y : As), ⟨y.2, hyM⟩, rfl⟩
  rw [himg] at hx
  obtain ⟨yi, hmem, ⟨N, hN⟩, hJy⟩ := hx
  choose gi hgi using fun x : H' => lift_ae S nu ze Sf pl As nuL P j e he.1 x.1
  have hfix : ∀ x : H', ∀ᶠ i in (U : Filter ℕ),
      ((gi x i (yi i) : twT (k i) (L i) (A i) l _) : A i) = (yi i : A i) := by
    intro x
    obtain ⟨gL, hgL⟩ := QuotientGroup.mk'_surjective Ns x.1
    have h1 := he.2 gL (gi x) (by filter_upwards [hgi x] with i hi; rw [hi, hgL]) y yi hyM hmem hJy
    have h2 : gL y = y := (IntermediateField.mem_fixedField_iff _ _).1 hy gL
      (by show QuotientGroup.mk' Ns gL ∈ H'; rw [hgL]; exact x.2)
    rw [h2, hJy] at h1
    exact (ultraproduct_field_mk_eq_iff_eventually_eq _ _).1 h1.symm
  have hall := Filter.eventually_all.2 hfix
  have hall2 := Filter.eventually_all.2 hgi
  have hmemK : ∀ᶠ i in (U : Filter ℕ), yi i ∈ IntermediateField.fixedField (Ks i) := by
    filter_upwards [hall, hall2, hmem, he.1, hKs] with i hA hG hM hb hK
    rw [hK, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    set x : H' := ⟨e i (QuotientGroup.mk' _ σ), hσ⟩
    have hq : QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l
        (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) (gi x i) =
        QuotientGroup.mk' _ σ := hb.1 (hG x)
    have hn := (QuotientGroup.eq).1 hq
    have hny := (IntermediateField.mem_fixedField_iff _ _).1 hM _ hn
    have hgy : gi x i (yi i) = yi i := Subtype.ext (hA x)
    calc σ (yi i) = (gi x i * ((gi x i)⁻¹ * σ)) (yi i) := by rw [mul_inv_cancel_left]
      _ = gi x i (((gi x i)⁻¹ * σ) (yi i)) := rfl
      _ = yi i := by rw [hny, hgy]
  refine ⟨yi, hmemK, ⟨N, ?_⟩, hJy⟩
  filter_upwards [hmemK, hN, hd, hKs] with i hKi hNi hdi hK
  haveI := hdi.1
  have hle : IntermediateField.fixedField (Ks i) ≤
      FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
    rw [hK]
    exact ptTwGenusUpB_le (le_comap_quotientGroup_mk_via_frattini _ _)
  exact (IntermediateDegreeMultiplicativity.degree_mul_of_intermediateField_le hle _ hKi).1.trans hNi


theorem bwd (hL0 : LimitLayerEqGermsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (J : As →+* UP U A) (hJ : IsEmb Sf iota As J) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q)
    {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i))
    (hP : ∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) (j : ℕ)
    (e : ∀ i, (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp →*
      (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp)
    (he : IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e)
    (H' : Subgroup (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp)
    (Ks : ∀ i, Subgroup (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))))
    (hKs : ∀ᶠ i in (U : Filter ℕ), Ks i = (H'.comap (e i)).comap (QuotientGroup.mk'
      (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m))))
    (yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
    (hmemK : ∀ᶠ i in (U : Filter ℕ), yi i ∈ IntermediateField.fixedField (Ks i))
    (hN : ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), SubfieldElementDegree (k i) (L i)
        (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
        (IntermediateField.fixedField (Ks i)) (yi i) ≤ N) :
    ∃ y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
      y ∈ IntermediateField.fixedField (H'.comap (QuotientGroup.mk'
        (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)))) ∧
      J (y : As) = mk U (fun i => (yi i : A i)) := by
  classical
  obtain ⟨N, hN⟩ := hN
  obtain ⟨himg, d, hd, -⟩ := hL0 hyp J hJ s P hP (max j m)
  have hle : ∀ᶠ i in (U : Filter ℕ), IntermediateField.fixedField (Ks i) ≤
      FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
    filter_upwards [hKs] with i hK
    rw [hK]
    exact ptTwGenusUpB_le (le_comap_quotientGroup_mk_via_frattini _ _)
  have hMem : ∀ᶠ i in (U : Filter ℕ), yi i ∈
      FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
    filter_upwards [hle, hmemK] with i h1 h2
    exact h1 h2
  have hdeg : ∀ᶠ i in (U : Filter ℕ),
      layerDegree₂ (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (yi i) ≤ d * N := by
    filter_upwards [hle, hmemK, hd, hN] with i h1 h2 h3 h4
    haveI := h3.1
    have := (IntermediateDegreeMultiplicativity.degree_mul_of_intermediateField_le (K := k i) h1 _ h2).2
    rw [h3.2] at this
    exact this.trans (Nat.mul_le_mul_left _ h4)
  have hx : mk U (fun i => (yi i : A i)) ∈ J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l
      (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
      (⟨y, h⟩ : twT (UP U k) Sf As l _) ∈
        FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))} := by
    rw [himg]
    exact ⟨yi, hMem, ⟨d * N, hdeg⟩, rfl⟩
  obtain ⟨y0, ⟨h0, hM0⟩, hJ0⟩ := hx
  refine ⟨⟨y0, h0⟩, ?_, hJ0⟩
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨gi, hgi⟩ := lift_ae S nu ze Sf pl As nuL P j e he.1 (QuotientGroup.mk' _ σ)
  have h1 := he.2 σ gi hgi ⟨y0, h0⟩ yi hM0 hMem hJ0
  have h2 : mk U (fun i => ((gi i (yi i) : twT (k i) (L i) (A i) l _) : A i)) =
      mk U (fun i => (yi i : A i)) := by
    rw [ultraproduct_field_mk_eq_iff_eventually_eq]
    filter_upwards [hgi, hmemK, hKs] with i hi hm hK
    rw [hK] at hm
    have hgK : gi i ∈ (H'.comap (e i)).comap (QuotientGroup.mk' _) := by
      show e i (QuotientGroup.mk' _ (gi i)) ∈ H'
      rw [hi]; exact hσ
    rw [(IntermediateField.mem_fixedField_iff _ _).1 hm _ hgK]
  apply Subtype.ext
  apply J.injective
  rw [h1, h2, ← hJ0]

end FixedFieldBoundedGerms
end G
end PadicSections
