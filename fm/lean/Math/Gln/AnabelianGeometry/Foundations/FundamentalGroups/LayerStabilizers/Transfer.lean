import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.FrattiniImage

noncomputable section

namespace PadicSections
namespace G
namespace LimitLayerStabilizers

open B LabelledGroupData UltralimitFunctionField

theorem exists_towerPlace_over₃ {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
    {S : Set (HPlace K F)} (V : HPlace K F) :
    ∃ W : towerPlace K F E l S, W.1.comap (algebraMap F _) = V.1 := by
  obtain ⟨U0, hU0⟩ := PadicSections.K.S3SpecCut.pointExtensionExists_holds F (twT K F E l S) V.1
  exact ⟨⟨U0, fun h => V.2.2 (by rw [← hU0, h]; ext x; simp), fun c => by
    have h1 : algebraMap K F c ∈ V.1 := V.2.1 c
    rw [← hU0] at h1
    exact h1⟩, hU0⟩

theorem apply_mem_frattiniLayer_of_mem {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
    {S : Set (HPlace K F)} (N : ℕ) (σ : towerGaloisGroup₂ K F E l S) (y : twT K F E l S)
    (hy : y ∈ FrattiniLayerField K F E l N S) : σ y ∈ FrattiniLayerField K F E l N S := by
  rw [IntermediateField.mem_fixedField_iff] at hy ⊢
  intro φ hφ
  have hc : σ⁻¹ * φ * σ⁻¹⁻¹ ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N :=
    (FrattiniFrame.frattiniSeries_normal _ l N).conj_mem φ hφ σ⁻¹
  have h1 := hy _ hc
  have h2 : (σ⁻¹ * φ * σ⁻¹⁻¹) y = σ.symm (φ (σ y)) := rfl
  rw [h2] at h1
  have h3 := congrArg σ h1
  rw [AlgEquiv.apply_symm_apply] at h3
  exact h3

theorem mk_eq_ae {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ i, Field (R i)] (a b : ∀ i, R i)
    (h : mk U a = mk U b) : ∀ᶠ i in (U : Filter ℕ), a i = b i := by
  have h2 : a - b ∈ eventuallyZeroIdeal U R := Ideal.Quotient.eq.1 h
  filter_upwards [h2] with i hi
  exact sub_eq_zero.1 hi

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def IsRepL (J : As →+* UP U A) {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (N : ℕ) (y : As)
    (yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) : Prop :=
  (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ∧
  (∃ B : ℕ, ∀ᶠ i in (U : Filter ℕ),
    layerDegree₂ (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (yi i) ≤ B) ∧
  J y = mk U (fun i => (yi i : A i))

def LimitLayerPlaceCorrespondence : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J →
      ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
        (∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) → ∀ N : ℕ,
      (∀ Ws : towerPlace (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
        ∃ Wi : ∀ i, towerPlace (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
          (∀ Vf : ∀ i, HPlace (k i) (L i), Ws.1.comap (algebraMap Sf _) = (pl Vf).1 →
            ∀ᶠ i in (U : Filter ℕ), (Wi i).1.comap (algebraMap (L i) _) = (Vf i).1) ∧
          ∀ y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
            y ∈ FrattiniLayerField (UP U k) Sf As l N (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) →
            ∀ yi, IsRepL S As J P N (y : As) yi → (y ∈ Ws.1 ↔ ∀ᶠ i in (U : Filter ℕ), yi i ∈ (Wi i).1)) ∧
      ∀ W' W'' : ∀ i, towerPlace (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
        (∀ y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
            y ∈ FrattiniLayerField (UP U k) Sf As l N (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) →
            ∀ yi, IsRepL S As J P N (y : As) yi →
              ((∀ᶠ i in (U : Filter ℕ), yi i ∈ (W' i).1) ↔ ∀ᶠ i in (U : Filter ℕ), yi i ∈ (W'' i).1)) →
        ∀ᶠ i in (U : Filter ℕ), ∀ y : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
          y ∈ FrattiniLayerField (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) →
            (y ∈ (W' i).1 ↔ y ∈ (W'' i).1)

theorem stTr_of
    (hL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hC : LimitLayerPlaceCorrespondence (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    StTr (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j e he Vf _
  have hemb : IsEmb Sf iota As J := hnu.1
  obtain ⟨hL0a, d, hd, hdS, -⟩ := hL0 hyp J hemb s P hP (max j m)
  obtain ⟨C1, C2⟩ := hC hyp J hemb s P hP (max j m)
  have hrep : ∀ y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
      y ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) →
      ∃ yi, IsRepL (l := l) S As J P (max j m) (y : As) yi := by
    intro y hy
    have hx : J (y : As) ∈ J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l
        (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
        (⟨y, h⟩ : twT (UP U k) Sf As l _) ∈
          FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))} :=
      ⟨y, ⟨y.2, hy⟩, rfl⟩
    rw [hL0a] at hx
    obtain ⟨yi, h1, h2, h3⟩ := hx
    exact ⟨yi, h1, h2, h3⟩
  have hfd : FiniteDimensional Sf
      (FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) := by
    obtain ⟨i, hfi, hri⟩ := hd.exists
    have hpos : 0 < d := by rw [← hri]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos (hdS ▸ hpos)
  have hfin := finite_quot (max j m) hfd

  obtain ⟨Ws, hWs⟩ := exists_towerPlace_over₃ (E := As) (l := l)
    (S := FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) (pl Vf)
  obtain ⟨Wi, hover, hmem⟩ := C1 Ws
  have KF : ∀ (σ : towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (gi : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
      (∀ᶠ i in (U : Filter ℕ), e i (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) (gi i)) = QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) σ) →
      ∀ y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), y ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) → ∀ yi, IsRepL (l := l) S As J P (max j m) (y : As) yi →
        (σ y ∈ Ws.1 ↔ ∀ᶠ i in (U : Filter ℕ), gi i (yi i) ∈ (Wi i).1) := by
    intro σ gi hg y hy yi hyi
    have hJ := he.2 σ gi hg y yi hy hyi.1 hyi.2.2
    obtain ⟨zi, hzi⟩ := hrep (σ y) (apply_mem_frattiniLayer_of_mem _ σ y hy)
    rw [hmem (σ y) (apply_mem_frattiniLayer_of_mem _ σ y hy) zi hzi]
    have heq : ∀ᶠ i in (U : Filter ℕ), zi i = gi i (yi i) := by
      have := mk_eq_ae _ _ (hzi.2.2.symm.trans hJ)
      filter_upwards [this] with i hi
      exact Subtype.ext hi
    constructor
    · intro h
      filter_upwards [h, heq] with i h1 h2
      rwa [← h2]
    · intro h
      filter_upwards [h, heq] with i h1 h2
      rwa [h2]
  have claim : ∀ x : (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp, ∀ᶠ i in (U : Filter ℕ),
      ∀ ρ : towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)), e i (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) ρ) = x →
        (x ∈ (twStab Ws).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m))) ↔ QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) ρ ∈ (twStab (Wi i)).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)))) := by
    intro x
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective _ x
    classical
    let gi : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := fun i =>
      if h : ∃ ρ : towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)), e i (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) ρ) = QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) σ then h.choose else 1
    have hg : ∀ᶠ i in (U : Filter ℕ), e i (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) (gi i)) = QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) σ := by
      filter_upwards [he.1] with i hb
      have hex : ∃ ρ : towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)), e i (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) ρ) = QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) σ := by
        obtain ⟨z, hz⟩ := hb.2 (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) σ)
        obtain ⟨ρ, rfl⟩ := QuotientGroup.mk'_surjective _ z
        exact ⟨ρ, hz⟩
      have h2 : gi i = hex.choose := dif_pos hex
      rw [h2]
      exact hex.choose_spec
    have hiff : ∀ᶠ i in (U : Filter ℕ),
        (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) σ ∈ (twStab Ws).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m))) ↔ QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) (gi i) ∈ (twStab (Wi i)).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)))) := by
      by_cases hx : QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) σ ∈ (twStab Ws).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)))
      · have hP := (imStab_iff _ Ws σ).1 hx
        have hC2 := C2 (fun i => galoisActPlace (gi i).symm (Wi i)) Wi (by
          intro y hy yi hyi
          have e1 : (∀ᶠ i in (U : Filter ℕ), yi i ∈ (galoisActPlace (gi i).symm (Wi i)).1) ↔
              ∀ᶠ i in (U : Filter ℕ), gi i (yi i) ∈ (Wi i).1 := by
            simp only [galoisActPlace_mem, AlgEquiv.symm_symm]
          rw [e1, ← KF σ gi hg y hy yi hyi, hP y hy, hmem y hy yi hyi])
        filter_upwards [hC2] with i hi
        refine iff_of_true hx ((imStab_iff _ (Wi i) (gi i)).2 fun y hy => ?_)
        have := hi y hy
        simpa only [galoisActPlace_mem, AlgEquiv.symm_symm] using this
      · have hno : ∀ᶠ i in (U : Filter ℕ), QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) (gi i) ∉ (twStab (Wi i)).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m))) := by
          refine Ultrafilter.eventually_not.2 fun hall => hx ?_
          refine (imStab_iff _ Ws σ).2 fun y hy => ?_
          obtain ⟨yi, hyi⟩ := hrep y hy
          rw [KF σ gi hg y hy yi hyi, hmem y hy yi hyi]
          constructor
          · intro h
            filter_upwards [h, hall, hyi.1] with i h1 h2 h3
            exact ((imStab_iff _ (Wi i) (gi i)).1 h2 _ h3).1 h1
          · intro h
            filter_upwards [h, hall, hyi.1] with i h1 h2 h3
            exact ((imStab_iff _ (Wi i) (gi i)).1 h2 _ h3).2 h1
        filter_upwards [hno] with i hi
        exact iff_of_false hx hi
    filter_upwards [hiff, hg, he.1] with i h1 h2 hb ρ hρ
    have h3 : QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) ρ = QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) (gi i) := hb.1 (hρ.trans h2.symm)
    rw [h3]
    exact h1
  have : Finite (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp := hfin
  have hall := Filter.eventually_all.2 claim
  filter_upwards [hall, he.1, hover Vf hWs] with i hi hb hov
  refine ⟨Wi i, Ws, hov, hWs, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨ρ, rfl⟩ := QuotientGroup.mk'_surjective _ z
    exact (hi _ ρ rfl).2 hz
  · intro hx
    obtain ⟨z, hz⟩ := hb.2 x
    obtain ⟨ρ, rfl⟩ := QuotientGroup.mk'_surjective _ z
    exact ⟨_, (hi x ρ hz).1 hx, hz⟩

theorem layerStabilizers_of_place_correspondence
    (hL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hC : LimitLayerPlaceCorrespondence (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedPreservesStabilizersGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  inducedPreservesStabilizersGeneral_of_tr S nu ze Sf iota pl As (stTr_of S nu ze Sf iota pl As hL0 hC)

end LimitLayerStabilizers
end G
end PadicSections
