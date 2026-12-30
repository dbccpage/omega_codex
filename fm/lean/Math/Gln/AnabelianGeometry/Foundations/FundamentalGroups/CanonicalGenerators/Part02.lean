import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.Transfer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.UniformizerTransfer
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.BoundedUniformizer

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalTransport

open B LabelledGroupData UltralimitFunctionField CanonicalInertiaGenerator LimitLayerStabilizers

theorem mk_zpow {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ i, Field (R i)] (f : ∀ i, R i) (m : ℤ) :
    mk U (fun i => f i ^ m) = mk U f ^ m := by
  rcases m with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact UltraproductMembership.mk_pow f n
  · simp only [zpow_negSucc]
    rw [← UltraproductMembership.mk_pow f (n + 1), ← UltraproductMembership.mk_inv]
    rfl

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem canTr_of
    (hL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hC : LimitLayerPlaceCorrespondence (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    CanonicalGeneratorTransfer.CanTr (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j e he z hz Vf _
  have hemb : IsEmb Sf iota As J := hnu.1
  obtain ⟨hL0a, d, hd, hdS, -⟩ := hL0 hyp J hemb s P hP (max j m)
  obtain ⟨C1, -⟩ := hC hyp J hemb s P hP (max j m)
  have hrep : ∀ y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), y ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) → ∃ yi, IsRepL (l := l) S As J P (max j m) (y : As) yi := by
    intro y hy
    have hx : J (y : As) ∈ J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
        (⟨y, h⟩ : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))} := ⟨y, ⟨y.2, hy⟩, rfl⟩
    rw [hL0a] at hx
    obtain ⟨yi, h1, h2, h3⟩ := hx
    exact ⟨yi, h1, h2, h3⟩
  have hfd : FiniteDimensional Sf (FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) := by
    obtain ⟨i, hfi, hri⟩ := hd.exists
    have hpos : 0 < d := by rw [← hri]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos (hdS ▸ hpos)
  have hfin := finite_quot (max j m) hfd
  obtain ⟨hstd, -, -, -, hl, hl0, hA, -, hiota, hplr, -, -, -, -⟩ := id hyp
  have hbi : ∀ i, twBase (k i) (L i) (A i) l := fun i =>
    ⟨(hstd i).1, (hstd i).2.1, (hA i).1, (hA i).2, hl, hl0 i⟩
  have hbL := CanonicalGeneratorTransfer.limBase S nu ze Sf iota pl As hyp
  have hzs := CanonicalGeneratorTransfer.rootsL (U := U) z hz
  have hU : ∀ i, ∃ t, IsUnif (Vf i) t ∧ (functionDegree₂ (k i) (L i) t : ℤ) ≤ 2 * g + 1 := fun i =>
    (hasBoundedDegreeUniformizers_of_isGenus (hstd i).1 (hstd i).2.1 (hstd i).2.2).2 (Vf i)
  choose ti hti htd using hU
  obtain ⟨ts, hts⟩ : ∃ ts : Sf, iota ts = mk U ti := by
    have : mk U ti ∈ BoundedDegreeClasses (k := k) U := ⟨ti, rfl, (2 * g + 1).toNat,
      Filter.Eventually.of_forall fun i => by have := htd i; omega⟩
    rw [← hiota] at this
    exact this
  have htsU : IsUnif (pl Vf) ts := UniformizerValuationTransfer.unif_tr hiota hplr Vf ts ti hti hts.symm
  obtain ⟨Ws, hWs⟩ := exists_towerPlace_over₃ (E := As) (l := l) (S := FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) (pl Vf)
  obtain ⟨Wi, hover, hmem⟩ := C1 Ws
  have : Finite (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) ⧸ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) := hfin
  obtain ⟨x0, hx0⟩ : ∃ x0 : towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) ⧸ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m), ∀ᶠ i in (U : Filter ℕ),
      e i (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) (cw (z i) (Wi i))) = x0 := by
    by_contra hcon
    simp only [not_exists] at hcon
    have h1 : ∀ x0 : towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) ⧸ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m), ∀ᶠ i in (U : Filter ℕ),
        e i (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) (cw (z i) (Wi i))) ≠ x0 :=
      fun x0 => Ultrafilter.eventually_not.2 (hcon x0)
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 h1).exists
    exact hi _ rfl
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective _ x0
  have hmain : QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) σ =
      QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) (cw (fun a => mk U (fun i => z i a)) Ws) := by

    have hc := twCan_cw hbL hzs Ws
    have hcoe_z : ∀ (a : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (r : ℤ), ((a ^ r : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) : As) = (a : As) ^ r := fun a r =>
      map_zpow₀ (IntermediateField.val (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))) a r
    have hJt : J (algebraMap Sf As ts) = mk U (fun i => algebraMap (L i) (A i) (ti i)) := by
      rw [hemb ts, hts]; rfl
    have T1 : ∀ w : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), w ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) → ∀ f : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
        (∀ᶠ i in (U : Filter ℕ), f i ∈ FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) → J (w : As) = mk U (fun i => (f i : A i)) →
        (w ∈ Ws.1 ↔ ∀ᶠ i in (U : Filter ℕ), f i ∈ (Wi i).1) := by
      intro w hw f _ hJf
      obtain ⟨yi, hyi⟩ := hrep w hw
      rw [hmem w hw yi hyi]
      have heq : ∀ᶠ i in (U : Filter ℕ), yi i = f i := by
        filter_upwards [mk_eq_ae _ _ (hyi.2.2.symm.trans hJf)] with i hi
        exact Subtype.ext hi
      constructor
      · intro h; filter_upwards [h, heq] with i h1 h2; rwa [← h2]
      · intro h; filter_upwards [h, heq] with i h1 h2; rwa [h2]
    have hne : ∀ w : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), w ≠ 0 → ∀ f : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)), J (w : As) = mk U (fun i => (f i : A i)) →
        ∀ᶠ i in (U : Filter ℕ), f i ≠ 0 := by
      intro w hw0 f hJf
      refine Ultrafilter.eventually_not.2 fun h0 => hw0 ?_
      have h1 : J (w : As) = 0 := by
        rw [hJf, ← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U A))]
        exact Ideal.Quotient.eq.2 (by
          show ∀ᶠ i in (U : Filter ℕ), ((fun i => (f i : A i)) - 0) i = 0
          filter_upwards [h0] with i hi; simp [hi])
      have h2 : (w : As) = 0 := (map_eq_zero J).1 h1
      exact Subtype.ext h2
    have Tinv : ∀ w : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), w ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) → ∀ f : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
        (∀ᶠ i in (U : Filter ℕ), f i ∈ FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) → J (w : As) = mk U (fun i => (f i : A i)) →
        (w⁻¹ ∈ Ws.1 ↔ ∀ᶠ i in (U : Filter ℕ), (f i)⁻¹ ∈ (Wi i).1) := by
      intro w hw f hf hJf
      refine T1 w⁻¹ (inv_mem hw) (fun i => (f i)⁻¹) ?_ ?_
      · filter_upwards [hf] with i hi; exact inv_mem hi
      · have e1 : ((w⁻¹ : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) : As) = (w : As)⁻¹ := map_inv₀ (IntermediateField.val (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))) w
        rw [e1, map_inv₀, hJf, ← UltraproductMembership.mk_inv]
        congr 1
    have T2 : ∀ w : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), w ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) → w ≠ 0 → ∀ f : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
        (∀ᶠ i in (U : Filter ℕ), f i ∈ FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) → J (w : As) = mk U (fun i => (f i : A i)) →
        (Ws.1.valuation w < 1 ↔ ∀ᶠ i in (U : Filter ℕ), (Wi i).1.valuation (f i) < 1) := by
      intro w hw hw0 f hf hJf
      rw [UniformizerValuationTransfer.val_lt_iff _ hw0, T1 w hw f hf hJf, Tinv w hw f hf hJf,
        ← Ultrafilter.eventually_not, ← Filter.eventually_and]
      apply Filter.eventually_congr
      filter_upwards [hne w hw0 f hJf] with i hi
      exact (UniformizerValuationTransfer.val_lt_iff _ hi).symm
    have T3 : ∀ w : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), w ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) → w ≠ 0 → ∀ f : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
        (∀ᶠ i in (U : Filter ℕ), f i ∈ FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) → J (w : As) = mk U (fun i => (f i : A i)) →
        (Ws.1.valuation w = 1 ↔ ∀ᶠ i in (U : Filter ℕ), (Wi i).1.valuation (f i) = 1) := by
      intro w hw hw0 f hf hJf
      rw [UniformizerValuationTransfer.val_eq_iff _ hw0, T1 w hw f hf hJf, Tinv w hw f hf hJf, ← Filter.eventually_and]
      apply Filter.eventually_congr
      filter_upwards [hne w hw0 f hJf] with i hi
      exact (UniformizerValuationTransfer.val_eq_iff _ hi).symm

    have key : ∀ y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), y ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) → y ≠ 0 → ∃ ζ : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), Ws.1.valuation ζ = 1 ∧
        Ws.1.valuation (σ y / y - ζ) < 1 ∧
        Ws.1.valuation (cw (fun a => mk U (fun i => z i a)) Ws y / y - ζ) < 1 := by
      intro y hy hy0
      obtain ⟨π, e', hπ0, hj, hte, -⟩ := UniformizerRootLayer.layer hbL Ws (pl Vf) hWs htsU y
      obtain ⟨j', hyj⟩ := hj hy0
      have hvπ : Ws.1.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
      have hv : Ws.1.valuation (y ^ (l ^ e') * algebraMap Sf (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) ts ^ (-j')) = 1 := by
        rw [map_mul, map_pow, map_zpow₀, hyj, hte, CanonicalGeneratorUniqueness.zpow_pow_mul_pow_zpow_neg hvπ,
          show j' * ((l ^ e' : ℕ) : ℤ) - ((l ^ e' : ℕ) : ℤ) * j' = 0 by ring, zpow_zero]
      have hz0 : (fun a => mk U (fun i => z i a)) e' ≠ 0 :=
        (hzs e').1.ne_zero (pow_ne_zero _ hl.ne_zero)
      refine ⟨_, StabilizerPowerConstants.const_unit Ws hz0 j', ?_, hc.2 (pl Vf) hWs ts htsU e' j' y hy0 hv⟩
      obtain ⟨yi, hyi⟩ := hrep y hy
      have hJ := he.2 σ (fun i => cw (z i) (Wi i)) hx0 y yi hy hyi.1 hyi.2.2
      have hyi0 := hne y hy0 yi hyi.2.2
      have hw1 : ∀ᶠ i in (U : Filter ℕ),
          (Wi i).1.valuation (yi i ^ (l ^ e') * algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (ti i) ^ (-j')) = 1 := by
        refine (T3 _ ?_ ?_ (fun i => yi i ^ (l ^ e') * algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (ti i) ^ (-j'))
          ?_ ?_).1 hv
        · exact mul_mem (pow_mem hy _) (zpow_mem (IntermediateField.algebraMap_mem _ ts) _)
        · intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
        · filter_upwards [hyi.1] with i hi
          exact mul_mem (pow_mem hi _) (zpow_mem (IntermediateField.algebraMap_mem _ (ti i)) _)
        · rw [show ((y ^ (l ^ e') * algebraMap Sf (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) ts ^ (-j') : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) : As) =
              (y : As) ^ (l ^ e') * (algebraMap Sf As ts) ^ (-j') by
              rw [IntermediateField.coe_mul, IntermediateField.coe_pow, hcoe_z]; rfl]
          rw [map_mul, map_pow, map_zpow₀, hyi.2.2, hJt, ← UltraproductMembership.mk_pow, ← mk_zpow, ← UltraproductMembership.mk_mul]
          congr 1
      by_cases hq0 : σ y / y - algebraMap Sf (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (algebraMap (UP U k) Sf
          ((fun a => mk U (fun i => z i a)) e')) ^ j' = 0
      · rw [hq0, map_zero]; exact zero_lt_one
      have hJz : J (algebraMap Sf As (algebraMap (UP U k) Sf ((fun a => mk U (fun i => z i a)) e'))) =
          mk U (fun i => algebraMap (L i) (A i) (algebraMap (k i) (L i) (z i e'))) := by
        rw [hemb, iota.commutes]; rfl
      refine (T2 _ ?_ hq0 (fun i => cw (z i) (Wi i) (yi i) / yi i -
          algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (algebraMap (k i) (L i) (z i e')) ^ j') ?_ ?_).2 ?_
      · exact sub_mem (div_mem (apply_mem_frattiniLayer_of_mem _ σ y hy) hy)
          (zpow_mem (IntermediateField.algebraMap_mem _ _) _)
      · filter_upwards [hyi.1] with i hi
        exact sub_mem (div_mem (apply_mem_frattiniLayer_of_mem _ _ _ hi) hi)
          (zpow_mem (IntermediateField.algebraMap_mem _ _) _)
      · have hsd : ∀ a b c : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), ((a / b - c : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) : As) = (a : As) / (b : As) - (c : As) :=
          fun _ _ _ => rfl
        rw [hsd, hcoe_z, map_sub, map_div₀, map_zpow₀]
        erw [hJz]
        rw [hJ, hyi.2.2, ← mk_zpow, div_eq_mul_inv, ← UltraproductMembership.mk_inv, ← UltraproductMembership.mk_mul,
          ← map_sub (Ideal.Quotient.mk (eventuallyZeroIdeal U A))]
        congr 1; funext i
        show _ = ((cw (z i) (Wi i) (yi i) / yi i -
          algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (algebraMap (k i) (L i) (z i e')) ^ j' : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) : A i)
        have hsdi : ∀ a b c : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)), ((a / b - c : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) : A i) = (a : A i) / (b : A i) - (c : A i) :=
          fun _ _ _ => rfl
        have hczi : ∀ (c : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (r : ℤ), ((c ^ r : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) : A i) = (c : A i) ^ r := fun c r =>
          map_zpow₀ (IntermediateField.val (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))) c r
        rw [hsdi, hczi, div_eq_mul_inv]
        rfl
      · filter_upwards [hw1, hyi0, hover Vf hWs] with i h1 h2 h3
        exact (twCan_cw (hbi i) (hz i) (Wi i)).2 (Vf i) h3 (ti i) (hti i) e' j' (yi i) h2 h1
    have hl0L : ((l ^ (max j m) : ℕ) : UP U k) ≠ 0 := by
      push_cast; exact pow_ne_zero _ hbL.2.2.2.2.2
    have hδ := WildInertiaLayer.wild Ws.1 (endo (σ * (cw (fun a => mk U (fun i => z i a)) Ws)⁻¹))
      (FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).toSubalgebra.toSubring.toAddSubgroup (fun y hy => maps_fixed _ hy) ?_
      (l ^ (max j m)) ?_ ?_
    · have := tower_isGalois (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))
      have hmem2 : σ * (cw (fun a => mk U (fun i => z i a)) Ws)⁻¹ ∈
          (IntermediateField.fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m))).fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have := hδ x hx
        rwa [endo_apply] at this
      rw [InfiniteGalois.fixingSubgroup_fixedField ⟨FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m), FrattiniPowerClosed.isClosed_frattini_term _ l _⟩] at hmem2
      have hmem3 : σ * (cw (fun a => mk U (fun i => z i a)) Ws)⁻¹ ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m) := hmem2
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
      exact hmem3
    · intro w hw hw0
      rw [endo_apply, AlgEquiv.mul_apply]
      obtain ⟨y, rfl⟩ : ∃ y, w = cw (fun a => mk U (fun i => z i a)) Ws y :=
        ⟨(cw (fun a => mk U (fun i => z i a)) Ws)⁻¹ w, by rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]⟩
      rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
      have hy : y ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) := by
        have := maps_fixed (cw (fun a => mk U (fun i => z i a)) Ws)⁻¹ hw
        rwa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at this
      have hy0 : y ≠ 0 := by rintro rfl; exact hw0 (map_zero _)
      obtain ⟨ζ, hζ1, h1, h2⟩ := key y hy hy0
      have hcu := valuation_eq_one_of_sub_lt_one₂ Ws.1 hζ1 h2
      have h3 := valuation_sub_lt_one_trans₃ Ws.1 h1 (valuation_sub_lt_one_symm₃ Ws.1 h2)
      have hvy : Ws.1.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
      have e1 : σ y - cw (fun a => mk U (fun i => z i a)) Ws y =
          y * (σ y / y - cw (fun a => mk U (fun i => z i a)) Ws y / y) := by field_simp
      have e2 : Ws.1.valuation (cw (fun a => mk U (fun i => z i a)) Ws y) = Ws.1.valuation y := by
        rw [show cw (fun a => mk U (fun i => z i a)) Ws y =
          y * (cw (fun a => mk U (fun i => z i a)) Ws y / y) by field_simp, map_mul, hcu, mul_one]
      rw [e1, map_mul, e2]
      calc _ < Ws.1.valuation y * 1 := mul_lt_mul_of_pos_left h3 (zero_lt_iff.2 hvy)
        _ = _ := mul_one _
    · have e : ((l ^ (max j m) : ℕ) : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) =
          ((algebraMap Sf (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))).comp (algebraMap (UP U k) Sf)) ((l ^ (max j m) : ℕ) : UP U k) := by
        simp
      rw [e]
      exact valuation_const_eq_one₅ _ Ws.1 (fun c => Ws.2.2 c) hl0L
    · intro y hy
      rw [endo_pow]
      exact (IntermediateField.mem_fixedField_iff _ y).1 hy _ (FrattiniPowerClosed.pow_pow_mem_frattini _ l _ _)
  filter_upwards [hover Vf hWs, hx0] with i h1 h2
  exact ⟨Wi i, Ws, h1, hWs, h2.trans hmain⟩

end CanonicalTransport
end G
end PadicSections
