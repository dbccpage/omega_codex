import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.DecompositionOrbits
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.Main
noncomputable section
open Classical Filter PadicSections.B IsLocalRing Matrix
namespace PadicSections.G.FunctionFieldLanglands.SpecializationGaussAction
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing LocalSystemEquidistribution HE
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B] [IsScalarTower ka A B]
omit [Algebra A B] in
theorem Gs_act_of_mem_Nf {b : B} {e : FractionFieldClosure A →+* FractionFieldClosure B} {O : ValuationSubring (FractionFieldClosure A)} {w : ValuationSubring (FractionFieldClosure B)} (h : IsGaussRingOnChart b e O w) {g : FractionFieldGaloisGroup B} (hg : g ∈ ImageFixingElements e) :
    IsGaussRingOnChart b e O (act g w) := by
  have h1 := (act_iff g _ w).1 rfl
  obtain ⟨⟨a1, a2⟩, rfl, y, hy⟩ := h
  refine ⟨⟨fun y => by rw [← galois_apply_algebraMap g, h1]; exact a1 y, by rw [← galois_apply_algebraMap g]; exact (SpecializationValuationComparison.eq_of (g : FractionFieldClosure B →+* FractionFieldClosure B) h1 _).2 a2⟩,
    ValuationSubring.ext _ _ fun c => ?_, y, fun c hc => ?_⟩
  · change e c ∈ act g w ↔ e c ∈ w
    rw [← h1, hg]
  · rw [← galois_apply_algebraMap g, ← hg, ← map_sub]; exact (SpecializationValuationComparison.eq_of (g : FractionFieldClosure B →+* FractionFieldClosure B) h1 _).2 (hy c hc)
theorem first (hS : GoodReductionAtUnitConstants) {b : B} {R : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (h : PushforwardHypotheses ka kb b R e) : ∀ᶠ O in gen (FractionFieldClosure A), (∀ a : A, algebraMap A (FractionFieldClosure A) a ∈ O) →
    IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O → ∃ w, IsGaussRingOnChart b e O w ∧ (∀ w', IsGaussRingOnChart b e O w' → ∃ g ∈ ImageFixingElements e, act g w = w') ∧
    (∀ g ∈ ImageFixingElements e, ∃ h ∈ ImageFixingElements e, act h w = w ∧ R.ρ h = R.ρ g ∧ ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), c h = c g) ∧
    Set.BijOn (fun c => Set.indicator {g | act g w = w} c) (ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤)) (ContinuousRowCocycles R {g ∈ ImageFixingElements e | act g w = w} (ChartInertia b e O w)) := by
  letI := e.toAlgebra
  have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
  obtain ⟨x, hx, hct, hL⟩ := chart h
  obtain ⟨U, hUn, hUo, hUk, hUs⟩ := small R.ρ R.cont
  obtain ⟨L, hF, hcl, hxL, hBL, hLU, hfin⟩ := hL U hUo
  have := isAlgClosure_of_isAlgebraic hcl
  obtain ⟨L0, -, -, hxL0, -, -, hfin0⟩ := hL ⊤ isOpen_univ
  have hxN : ∀ g ∈ ImageFixingElements e, g x = x := fun g hg => by obtain ⟨s, hs⟩ := hfin0 x hxL0; exact hs g trivial fun c _ => hg c
  obtain ⟨⟨-, hkb, hl⟩, -, ⟨hb, hB, -⟩, he, -, -, hR⟩ := h
  have := hkb.isAlgClosed
  have eL : ∀ c, algebraMap L (FractionFieldClosure B) (algebraMap (FractionFieldClosure A) L c) = e c := fun _ => rfl
  have eX : algebraMap L (FractionFieldClosure B) ⟨x, hxL⟩ = x := rfl
  obtain ⟨m, u, J, -, -, hM⟩ := SpecializationFiniteTypeModel.model hS hF (x := ⟨x, hxL⟩) ((transcendental_algebraMap_iff (algebraMap L (FractionFieldClosure B)).injective).1 hx)
  have htop : ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c, e c ∈ V) → (x ∈ V ↔ IsValuationCenteredAtZeroLocus b V) := fun V hV => ev_top hct (fun _ => trivial) V fun c _ => hV c
  have hup := up (L := L) fun y => ⟨⟨_, hBL y⟩, rfl⟩
  let H : Subgroup (FractionFieldGaloisGroup B) := fx (algebraMap L (FractionFieldClosure B))
  have hH : ∀ g, g ∈ H ↔ g ∈ ImageFixingElements e ∧ g ∈ U := fun g => ⟨fun h => ⟨fun c => h (algebraMap _ L c), hLU g fun t ht => h ⟨t, ht⟩⟩, fun h t => by
    obtain ⟨s, hs⟩ := hfin t t.2; exact hs g h.2 fun c _ => h.1 c⟩
  have hHH : H ≤ H := le_rfl
  have : CompactSpace H := isCompact_iff_compactSpace.1 (isClosed_fixing_set _).isCompact
  let T := twT (FractionFieldClosure A) L (FractionFieldClosure B) l {V | (⟨x, hxL⟩ : L) ∉ V.1}
  let Z : Subgroup (FractionFieldGaloisGroup B) := fx (algebraMap T (FractionFieldClosure B))
  have hZH : Z ≤ H := fun g hg t => hg (algebraMap L T t)
  have hop : ∀ (K : Subgroup (FractionFieldGaloisGroup B)) (hK : K ≤ H) y, IsOpen {g : K | dn (L := L) K hK g y = y} := fun K hK y => (stab_open y).preimage continuous_subtype_val
  have hT1 := SpecializationFixedPointsVariant.t1 (k := FractionFieldClosure A) l {V | (⟨x, hxL⟩ : L) ∉ V.1} (dn (L := L) H hHH) (hop H hHH) fun τ => by
    obtain ⟨g, hg⟩ := hup τ
    exact ⟨⟨g, fun t => (hg _).trans (τ.commutes t)⟩, AlgEquiv.ext hg⟩
  have hfixT : ∀ g ∈ H, ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c, e c ∈ V) → x ∈ V → InertAt g V → g ∈ Z := fun g hg V a b c t =>
    SpecializationFixedPointsVariant.inertia_fixes_tower_general l _ (dn (L := L) H hHH ⟨g, hg⟩) V a ((not_over_iff_algebraMap_mem (k := FractionFieldClosure A) (⟨x, hxL⟩ : L) V a).2 b) c.1 c.2 t t.2
  have hn : ∀ h ∈ fx (F := FractionRing B) e, ∀ n ∈ Z, h * n * h⁻¹ ∈ Z := fun h hh n hn => by
    let κ : H →* H := MonoidHom.codRestrict ((MulAut.conj h).toMonoidHom.comp H.subtype) H fun g => (hH _).2
      ⟨(fx e).mul_mem ((fx e).mul_mem hh ((hH _).1 g.2).1) ((fx e).inv_mem hh), hUn.conj_mem _ ((hH _).1 g.2).2 h⟩
    have hκ : Continuous κ := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    intro t
    refine t2 l _ (dn (L := L) H hHH (κ ⟨n, hZH hn⟩)) (fun V a1 a2 a3 a4 => ?_) t t.2
    have := a1.comap ((dn (L := L) H hHH).comp κ)
    refine hT1 (V.comap ((dn (L := L) H hHH).comp κ)) (a2.preimage ((SpecializationFixedPointsVariant.cont _ (hop H hHH)).comp hκ))
      (fun g => (a3 _).imp fun a ha => by rwa [Subgroup.mem_comap, map_pow]) (fun g W b1 b2 b3 b4 => a4 _ fun t ht => ?_) _ fun t ht => hn ⟨t, ht⟩
    have h1 := (act_iff h _ W).1 rfl
    have h2 : ∀ a, (κ g).1 (h a) = h (g.1 a) := fun a => by
      change h (g.1 (h.symm (h a))) = _; rw [AlgEquiv.symm_apply_apply]
    refine hfixT _ (κ g).2 (act h W) (fun c => by rw [← hh c, h1]; exact b1 c) (by rw [← hxN h hh, h1]; exact (not_over_iff_algebraMap_mem _ W b1).1 b2) ⟨fun a => ?_, fun a ha => ?_⟩ ⟨t, ht⟩
    all_goals obtain ⟨a, rfl⟩ := h.surjective a
    · rw [h2, h1, h1]; exact b3 a
    · rw [h2, ← map_sub]; exact (SpecializationValuationComparison.lt_of (h : FractionFieldClosure B →+* FractionFieldClosure B) h1 _).2 (b4 a ((h1 a).1 ha))
  have hcoc : ∀ (K : Subgroup (FractionFieldGaloisGroup B)) (hK : K ≤ H), IsClosed (K : Set (FractionFieldGaloisGroup B)) → ∀ (X Y : Set (FractionFieldGaloisGroup B)), (K : Set (FractionFieldGaloisGroup B)) ⊆ X → ∀ c ∈ ContinuousRowCocycles R X Y, ∀ n : K,
      (∀ V : Subgroup K, V.Normal → IsOpen (V : Set K) → (∀ g : K, ∃ a, g ^ l ^ a ∈ V) → (∀ g : K, R.ρ g = 1 → c g = 0 → g ∈ V) → n ∈ V) →
      R.ρ n = 1 ∧ c n = 0 := fun K hK hc X Y hX c hc' n hn => by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hc.isCompact
    exact SpecializationMatrixCocycle.rep_eq_one_and_cocycle_eq_zero (R.ρ.comp K.subtype) (fun i j => (R.cont i j).comp continuous_subtype_val) (fun g => hUs _ ((hH _).1 (hK g.2)).2) (fun g => c g)
      (hc'.1.mono hX).restrict (fun g h => hc'.2.1 _ (hX g.2) _ (hX h.2)) n hn
  have h1 : ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), ∀ n ∈ Z, R.ρ n = 1 ∧ c n = 0 := fun c hc n hn =>
    hcoc H le_rfl (isClosed_fixing_set _) _ _ (fun g hg => ((hH g).1 hg).1) c hc ⟨n, hZH hn⟩ fun V a1 a2 a3 a4 =>
      hT1 V a2 a3 (fun g W b1 b2 b3 b4 => by
        have hW := (htop W b1).1 ((not_over_iff_algebraMap_mem _ W b1).1 b2)
        exact a4 g (unr hR hW ⟨b3, b4⟩) (hc.2.2 _ (Or.inl ⟨W, le_top, hW, eq_top_iff.2 fun c _ => b1 c, b3, b4⟩))) _ fun t ht => hn ⟨t, ht⟩
  have hl' : (l : FractionFieldClosure A) ≠ 0 := by
    rw [← map_natCast ((algebraMap A (FractionFieldClosure A)).comp (algebraMap ka A)), _root_.map_ne_zero]; exact hl
  filter_upwards [hct, hM, ev_unit hl'] with O hct hM hlO hA hO
  obtain ⟨Fb, _, _, Rd, hG, hred, -⟩ := hM hO
  have hgs : ∀ w, IsGaussRingOnChart b e O w ↔ ∀ a, algebraMap L (FractionFieldClosure B) a ∈ w ↔ a ∈ Rd.Gr.A := fun w => by
    rw [gauss_valuation_iff e (hct hA)]
    refine ⟨fun hw' a => ?_, fun h => ⟨fun c => (h _).trans (((hG _).1 rfl).1 c), fun c hc => (SpecializationValuationComparison.eq_of _ h _).2 (((hG _).1 rfl).2 c hc)⟩⟩
    rw [← (hG (w.comap (algebraMap L (FractionFieldClosure B)))).2 ⟨hw'.1, fun c hc => (SpecializationValuationComparison.eq_of _ (fun _ => Iff.rfl) _).1 (hw'.2 c hc)⟩]; rfl
  obtain ⟨w, hw⟩ := SpecializationValuationComparison.ext_ex (algebraMap L (FractionFieldClosure B)) Rd.Gr.A
  have hw' := (hgs w).2 hw
  have hwO : ∀ c, e c ∈ w ↔ c ∈ O := fun c => hw'.2.1 ▸ Iff.rfl
  obtain ⟨r1, r2, r3⟩ := SpecializationReduction.red towerSpecialisationEqualChar_holds l Rd hO (fun h => by
    rw [← map_natCast (residue O), residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h
    exact hlO.not_lt (by simpa using h)) w hw ⟨x, hxL⟩ ((hw _).1 ((hct hA w fun c => (hwO c).2).2 hw'.1)) hred
  have r1' : ∀ w', IsGaussRingOnChart b e O w' → ∃ n ∈ Z, ∀ a, n a ∈ w ↔ a ∈ w' := fun w' h => by
    obtain ⟨τ, t1, t2⟩ := r1 w' ((hgs w').1 h)
    obtain ⟨g, hg⟩ := hup τ
    exact ⟨g, fun t => (hg _).trans (t1 t t.2), fun a => by rw [hg, t2]⟩
  have hZN : Z ≤ fx e := fun g hg => ((hH g).1 (hZH hg)).1
  have hWc : IsClosed (st (F := FractionRing B) w : Set (FractionFieldGaloisGroup B)) := ev_closed fun x y => y ∈ w ↔ x ∈ w
  refine ⟨w, hw', fun w' h => ?_, ?_⟩
  · obtain ⟨n, hn, h⟩ := r1' w' h
    exact ⟨n⁻¹, hZN (Z.inv_mem hn), ValuationSubring.ext _ _ h⟩
  simp only [act_iff]
  refine glue R (fx e) Z (st w) _ _ (isClosed_fixing_set _) (isClosed_fixing_set _) hWc hZN hn (fun g hg => ?_)
    (fun n hn => (h1 0 ⟨continuousOn_const, by simp, by simp⟩ n hn).1) (fun c hc n hn => (h1 c hc n hn).2) (fun c hc n hn => ?_) ?_ ?_
  · obtain ⟨n, hn, h⟩ := r1' _ (Gs_act_of_mem_Nf hw' hg)
    exact ⟨n, hn, fun a => (h _).trans ((act_iff g _ w).1 rfl a)⟩
  · by_cases hnw : n ∈ st w
    swap; exact hc.2.2 n (Or.inr fun h => hnw h.2)
    have hK : IsClosed ((H ⊓ st w : Subgroup (FractionFieldGaloisGroup B)) : Set (FractionFieldGaloisGroup B)) := (isClosed_fixing_set _).inter hWc
    have : CompactSpace (H ⊓ st w : Subgroup (FractionFieldGaloisGroup B)) := isCompact_iff_compactSpace.1 hK.isCompact
    refine (hcoc (H ⊓ st w) inf_le_left hK {g | g ∈ fx e ∧ g ∈ st w} _ (fun g hg => ⟨((hH g).1 hg.1).1, hg.2⟩) c hc ⟨n, hZH hn, hnw⟩ fun V a1 a2 a3 a4 =>
      r3 _ (dn (L := L) (H ⊓ st w) (inf_le_left : H ⊓ st w ≤ H)) (hop _ inf_le_left) (fun τ => ⟨?_, fun h => ?_⟩) V a1 a2 a3 (fun g W b0 b1 b2 b3 b4 => ?_) _ fun t ht => hn ⟨t, ht⟩).2
    · rintro ⟨g, rfl⟩; exact g.2.2
    · obtain ⟨g, hg⟩ := hup τ
      exact ⟨⟨g, fun t => (hg _).trans (τ.commutes t), fun a => by rw [hg, h]⟩, AlgEquiv.ext hg⟩
    · have hW := (hct hA W b1).1 b2
      exact a4 g (unr hR hW ⟨b3, b4⟩) (hc.2.2 _ (Or.inl ⟨W, b0, hW, ValuationSubring.ext _ _ (pull e hwO b0 b1), b3, b4⟩))
  · rintro g ⟨W, -, b1, b2, b3⟩ hg
    have b4 : ∀ c, e c ∈ W := fun c => show c ∈ W.comap e from b2 ▸ trivial
    exact hfixT g ((hH g).2 ⟨hg, hUk (unr hR b1 b3)⟩) W b4 ((htop W b4).2 b1) b3
  · rintro g ⟨W, b0, b1, b2, b3⟩ hg hgw t
    have b4 : ∀ c ∈ O, e c ∈ W := fun c hc => show c ∈ W.comap e from b2 ▸ hc
    exact r2 (dn (L := L) H hHH ⟨g, (hH g).2 ⟨hg, hUk (unr hR b1 b3)⟩⟩) W b0 b4 ((hct hA W b4).2 b1) hgw b3.1 b3.2 t t.2
end PadicSections.G.FunctionFieldLanglands.SpecializationGaussAction
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
theorem specialization_of_goodReductionAtUnitConstants (hS : GoodReductionAtUnitConstants) : SpZ := by
  intro ka kb _ _ _ l _ A B _ _ _ _ _ _ _ _ b R e h
  obtain ⟨a, ha, h'⟩ := SpecializationOpenStabilizer.exists_ne_zero_centred_of_eventually ((SpecializationGaussAction.first hS h).and (DecompositionOrbits.last hS h))
  refine ⟨a, ha, fun O hO hc => ?_⟩
  obtain ⟨w, h1, h2, h3, h4⟩ := (h' O hc).1 hc.1 hO
  exact ⟨w, h1, h2, h3, h4, (h' O hc).2 hc.1 hO w h1⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
