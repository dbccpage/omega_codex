import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.FibreGaloisGroup
noncomputable section
open Classical IsLocalRing Matrix
namespace PadicSections.G.FunctionFieldLanglands.PushforwardInertiaCocycle
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing PushforwardCocycleRestriction PushforwardModel PushforwardNormalization PushforwardGeometricGaloisGroup LocalSystemEquidistribution HE
theorem nf_normal {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (e : FractionFieldClosure A →+* FractionFieldClosure B)
    (he : ∀ (g : FractionFieldGaloisGroup B) (x : A), g (e (algebraMap A _ x)) = e (algebraMap A _ x)) : (fx (F := FractionRing B) e).Normal := ⟨fun n hn g c => by
  obtain ⟨c', h⟩ := stable e he g⁻¹ c
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, hn c', ← h]; exact g.apply_symm_apply _⟩
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra ka B]
  {e : FractionFieldClosure A →+* FractionFieldClosure B} {O : ValuationSubring (FractionFieldClosure A)} {w : ValuationSubring (FractionFieldClosure B)} {r : O →+* kb} {Q : ℕ} {A₀ B₀ : Type} [CommRing A₀] [IsDomain A₀] [Algebra ka A₀]
  [CommRing B₀] [IsDomain B₀] [Algebra ka B₀] [Algebra A₀ B₀] {u₀ : A₀ →ₐ[ka] kb} {β : B →ₐ[ka] B₀} {e₀ : FractionFieldClosure A₀ →+* FractionFieldClosure B₀} {θ : kb ≃+* FractionFieldClosure A₀} {s : w →+* FractionFieldClosure B₀}
  (F : NormalisedFibreData e w r Q u₀ β e₀ θ s) (hs : Function.Surjective r) {b : B} (hw : IsGaussRingOnChart b e O w)
  {H : Subgroup (FractionFieldGaloisGroup B)} {π : H →* FractionFieldGaloisGroup B₀} (hH : H ≤ st w) (hπ : ∀ (g : H) (a : w) h, π g (s a) = s ⟨g.1 a, h⟩)
include F hH hπ
theorem inert {V : ValuationSubring (FractionFieldClosure B)} {W : ValuationSubring (FractionFieldClosure B₀)} (hV : V ≤ w) (h : ∀ a : w, a.1 ∈ V ↔ s a ∈ W) (g : H) :
    InertAt g.1 V ↔ InertAt (π g) W := by
  have h1 : ∀ a : w, (g.1 a ∈ V ↔ a.1 ∈ V) ↔ (π g (s a) ∈ W ↔ s a ∈ W) := fun a => by rw [hπ g a ((hH g.2 _).2 a.2), ← h, ← h]
  have h2 : ∀ a : w, V.valuation (g.1 a - a) < 1 ↔ W.valuation (π g (s a) - s a) < 1 := fun a => by
    rw [hπ g a ((hH g.2 _).2 a.2), ← map_sub, ← SpecializationValuationComparison.rel_lt s F.ker hV h]; rfl
  refine ⟨fun c => ⟨fun a => ?_, fun a ha => ?_⟩, fun c => ⟨fun a => ?_, fun a ha => (h2 ⟨a, hV ha⟩).2 (c.2 _ ((h _).1 ha))⟩⟩
  · obtain ⟨a, rfl⟩ := F.sur a; exact (h1 a).1 (c.1 a)
  · obtain ⟨a, rfl⟩ := F.sur a; exact (h2 a).1 (c.2 a ((h a).2 ha))
  · by_cases ha : a ∈ w
    · exact (h1 ⟨a, ha⟩).2 (c.1 _)
    · exact ⟨fun h' => absurd ((hH g.2 a).1 (hV h')) ha, fun h' => absurd (hV h') ha⟩
theorem ker_in (g : H) (h : π g = 1) : InertAt g.1 w :=
  (inert F hH hπ (W := ⊤) le_rfl (fun a => ⟨fun _ => trivial, fun _ => a.2⟩) g).2 ⟨fun _ => Iff.rfl, fun a _ => by simp [h]⟩
include hs hw
theorem coe_mem_Jn_iff (g : H) : g.1 ∈ ChartInertia b e O w ↔ π g ∈ ChartInertia (β b) e₀ ⊤ ⊤ := by
  constructor
  · rintro ⟨V, a1, a2, a3, a4⟩
    obtain ⟨W, h⟩ := SpecializationValuationComparison.img s F.sur F.ker V a1
    have := (centred_and_comap_eq_iff F hs hw a1 h).1 ⟨a2, a3⟩
    exact ⟨W, le_top, this.1, this.2, (inert F hH hπ a1 h g).1 a4⟩
  · rintro ⟨W, -, a2, a3, a4⟩
    obtain ⟨V, a1, h⟩ := SpecializationValuationComparison.pre s F.ker W
    have := (centred_and_comap_eq_iff F hs hw a1 h).2 ⟨a2, a3⟩
    exact ⟨V, a1, this.1, this.2, (inert F hH hπ a1 h g).2 a4⟩
theorem nf_map (g : H) (hg : g.1 ∈ ImageFixingElements e) : π g ∈ ImageFixingElements e₀ := fun x => by
  obtain ⟨c, hc, -⟩ := con F hs hw x
  rw [← hc]; exact (hπ g _ ((hH g.2 _).2 ((wO hw _).2 c.2))).trans (congrArg s (Subtype.ext (hg c)))
theorem fibre_cocycle_aux {l : ℕ} [Fact l.Prime] (R : LadicGaloisSystem l B) (ρ₀ : FractionFieldGaloisGroup B₀ →* GL (Fin R.d) (PadicAlgCl l)) (c1 c2) (hρ : ∀ g, ρ₀ (π g) = R.ρ g.1)
    (hcl : IsClosed (H : Set (FractionFieldGaloisGroup B))) (hc : Continuous π) (hN : ∀ g ∈ ImageFixingElements e, g ∈ st w → g ∈ H) (hN0 : ∀ τ ∈ ImageFixingElements e₀, ∃ g : H, g.1 ∈ ImageFixingElements e ∧ π g = τ)
    (hn : (fx (F := FractionRing B) e).Normal)
    (z1 : ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), ∀ g ∈ ChartInertia b e O w, g ∈ st w → c g = 0) (z2 : ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), (∀ g ∈ ImageFixingElements e, g ∈ st w → c g = 0) → c = 0)
    (z3 : ∀ c' ∈ ContinuousRowCocycles R {g | g ∈ ImageFixingElements e ∧ g ∈ st w} (ChartInertia b e O w), ∃ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), ∀ g ∈ st w, c g = c' g)
    {m : ℕ} (c : Fin m → FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l) (hi : LinearIndependent (PadicAlgCl l) c)
    (hsp : (Submodule.span (PadicAlgCl l) (Set.range c) : Set (FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l)) = ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤)) :
    ∃ c₀ : Fin m → FractionFieldGaloisGroup B₀ → Fin R.d → PadicAlgCl l, LinearIndependent (PadicAlgCl l) c₀ ∧
      (Submodule.span (PadicAlgCl l) (Set.range c₀) : Set (FractionFieldGaloisGroup B₀ → Fin R.d → PadicAlgCl l)) = ContinuousRowCocycles (⟨R.d, ρ₀, c1, c2⟩ : LadicGaloisSystem l B₀) (ImageFixingElements e₀) (ChartInertia (β b) e₀ ⊤ ⊤) ∧
      ∀ (g : H) (M : Matrix (Fin m) (Fin m) (PadicAlgCl l)), (∀ i, cj R g (c i) = ∑ j, M i j • c j) → ∀ i, cj (⟨R.d, ρ₀, c1, c2⟩ : LadicGaloisSystem l B₀) (π g) (c₀ i) = ∑ j, M i j • c₀ j := by
  have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
  have : CompactSpace H := isCompact_iff_compactSpace.1 hcl.isCompact
  have : T2Space (FractionFieldGaloisGroup B₀) := krullTopology_t2
  have hnm := nf_map F hs hw hH hπ
  have hjn := coe_mem_Jn_iff F hs hw hH hπ
  have down : ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), ∃ c₀ ∈ ContinuousRowCocycles (⟨R.d, ρ₀, c1, c2⟩ : LadicGaloisSystem l B₀) (ImageFixingElements e₀) (ChartInertia (β b) e₀ ⊤ ⊤), ∀ g : H, g.1 ∈ ImageFixingElements e → c₀ (π g) = c g := fun c hc' => by
    obtain ⟨c₀, k0, k⟩ : ∃ c₀ : FractionFieldGaloisGroup B₀ → Fin R.d → PadicAlgCl l, (∀ τ ∉ ImageFixingElements e₀, c₀ τ = 0) ∧ ∀ g : H, g.1 ∈ ImageFixingElements e → c₀ (π g) = c g := by
      choose! ν h1 h2 using hN0
      refine ⟨fun τ => if τ ∈ ImageFixingElements e₀ then c (ν τ) else 0, fun τ h => if_neg h, fun g hg => (if_pos (hnm g hg)).trans ?_⟩
      have a1 : π (ν (π g) * g⁻¹) = 1 := by rw [map_mul, map_inv, h2 _ (hnm g hg), mul_inv_cancel]
      have a2 := hc'.2.1 _ ((fx e).mul_mem (h1 _ (hnm g hg)) ((fx e).inv_mem hg)) g hg
      have a3 := hρ (ν (π g) * g⁻¹)⁻¹
      rw [map_inv, a1, inv_one, map_one] at a3
      rw [inv_mul_cancel_right, show R.ρ ((ν (π g)).1 * g.1⁻¹)⁻¹ = 1 from a3.symm,
        show c ((ν (π g)).1 * g.1⁻¹) = 0 from z1 c hc' _ ⟨w, le_rfl, hw.1, hw.2.1, ker_in F hH hπ _ a1⟩ (hH (ν (π g) * g⁻¹).2)] at a2
      simpa using a2
    refine ⟨c₀, ⟨?_, fun τ hτ τ' hτ' => ?_, fun τ hτ => ?_⟩, k⟩
    · rw [continuousOn_iff_isClosed]
      intro t ht
      obtain ⟨t', ht', e'⟩ := continuousOn_iff_isClosed.1 hc'.1 t ht
      refine ⟨π '' (Subtype.val ⁻¹' (t' ∩ ImageFixingElements e)), (((ht'.inter (isClosed_fixing_set e)).preimage continuous_subtype_val).isCompact.image hc).isClosed,
        Set.ext fun τ => ⟨fun hτ => ⟨?_, hτ.2⟩, ?_⟩⟩
      · obtain ⟨g, hg, rfl⟩ := hN0 τ hτ.2
        exact ⟨g, e'.subset ⟨show c g ∈ t from k g hg ▸ hτ.1, hg⟩, rfl⟩
      · rintro ⟨⟨g, hg, rfl⟩, h⟩
        exact ⟨show c₀ (π g) ∈ t from (k g hg.2).symm ▸ (e'.symm.subset hg).1, h⟩
    · obtain ⟨g, hg, rfl⟩ := hN0 τ hτ
      obtain ⟨g', hg', rfl⟩ := hN0 τ' hτ'
      rw [← map_mul, k (g * g') ((fx e).mul_mem hg hg'), k g hg, k g' hg', ← map_inv π]
      exact (hc'.2.1 _ hg _ hg').trans (congrArg (fun x : GL _ _ => c g + c g' ᵥ* x.val) (hρ g⁻¹).symm)
    · by_cases h : τ ∈ ImageFixingElements e₀
      · obtain ⟨g, hg, rfl⟩ := hN0 τ h
        rw [k g hg]; exact z1 c hc' _ ((hjn g).2 (hτ.resolve_right fun a => a h)) (hH g.2)
      · exact k0 τ h
  have up' : ∀ c₀ ∈ ContinuousRowCocycles (⟨R.d, ρ₀, c1, c2⟩ : LadicGaloisSystem l B₀) (ImageFixingElements e₀) (ChartInertia (β b) e₀ ⊤ ⊤), ∃ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), ∀ g : H, g.1 ∈ ImageFixingElements e → c₀ (π g) = c g := fun c₀ h0 => by
    obtain ⟨c', k0, k⟩ : ∃ c' : FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l, (∀ g, ¬ (g ∈ ImageFixingElements e ∧ g ∈ st w) → c' g = 0) ∧ ∀ g : H, g.1 ∈ ImageFixingElements e → c' g = c₀ (π g) :=
      ⟨fun g => if h : g ∈ ImageFixingElements e ∧ g ∈ st w then c₀ (π ⟨g, hN g h.1 h.2⟩) else 0, fun g h => dif_neg h, fun g hg => dif_pos ⟨hg, hH g.2⟩⟩
    obtain ⟨c, h1, h2⟩ := z3 c' ⟨continuousOn_iff_continuous_restrict.2 ((h0.1.comp_continuous
        (hc.comp (continuous_subtype_val.subtype_mk fun g : {g | g ∈ ImageFixingElements e ∧ g ∈ st w} => hN g g.2.1 g.2.2)) fun g => hnm _ g.2.1).congr fun g => (k ⟨_, _⟩ g.2.1).symm),
      fun g hg g' hg' => by
        lift g to H using hN g hg.1 hg.2
        lift g' to H using hN g' hg'.1 hg'.2
        rw [← Subgroup.coe_mul, k (g * g') ((fx e).mul_mem hg.1 hg'.1), k g hg.1, k g' hg'.1, map_mul, ← Subgroup.coe_inv, ← hρ, map_inv π]
        exact h0.2.1 _ (hnm _ hg.1) _ (hnm _ hg'.1), fun g hg => by
        by_cases h : g ∈ ImageFixingElements e ∧ g ∈ st w
        · lift g to H using hN g h.1 h.2
          rw [k g h.1]; exact h0.2.2 _ (Or.inl ((hjn g).1 (hg.resolve_right fun a => a h)))
        · exact k0 g h⟩
    exact ⟨c, h1, fun g hg => ((h2 _ (hH g.2)).trans (k g hg)).symm⟩
  have hcm : ∀ i, c i ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤) := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  choose c₀ m0 k0 using fun i => down _ (hcm i)
  have ext0 : ∀ (x : FractionFieldGaloisGroup B₀ → Fin R.d → PadicAlgCl l) (a : Fin m → PadicAlgCl l), (∀ τ ∉ ImageFixingElements e₀, x τ = 0) → (∀ g : H, g.1 ∈ ImageFixingElements e → x (π g) = (∑ j, a j • c j) g) →
      x = ∑ j, a j • c₀ j := fun x a h1 h2 => funext fun τ => by
    rw [Finset.sum_apply]
    by_cases h : τ ∈ ImageFixingElements e₀
    · obtain ⟨g, hg, rfl⟩ := hN0 τ h
      rw [h2 g hg, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (a j • ·) (k0 j g hg).symm
    · exact (h1 τ h).trans (Finset.sum_eq_zero fun j _ => (congrArg (a j • ·) ((m0 j).2.2 τ (Or.inr h))).trans (smul_zero _)).symm
  refine ⟨c₀, Fintype.linearIndependent_iff.2 fun a ha => Fintype.linearIndependent_iff.1 hi a
    (z2 _ ((CocycleSubmodule₃ R _ _).sum_mem fun j _ => (CocycleSubmodule₃ R _ _).smul_mem _ (hcm j)) fun g hg hg' => ?_), Set.Subset.antisymm
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact m0 i) : _ ≤ CocycleSubmodule₃ (⟨R.d, ρ₀, c1, c2⟩ : LadicGaloisSystem l B₀) _ _) fun x hx => ?_, fun g M hM i => ext0 _ _ (fun τ hτ => ?_) fun h hh => ?_⟩
  · have := congrFun ha (π ⟨g, hN g hg hg'⟩)
    rw [Finset.sum_apply] at this ⊢
    exact (Finset.sum_congr rfl fun j _ => congrArg (a j • ·) (k0 j ⟨g, _⟩ hg).symm).trans this
  · obtain ⟨y, hy, h⟩ := up' x hx
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsp.symm.subset hy)
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, (ext0 x a (fun τ hτ => hx.2.2 τ (Or.inr hτ)) h).symm⟩
  · unfold cj
    rw [(m0 i).2.2 _ (Or.inr fun a => hτ (by
      have := (nf_normal e₀ fun g x => by rw [F.he, galois_apply_algebraMap]).conj_mem _ a (π g)
      rwa [show π g * ((π g)⁻¹ * τ * π g) * (π g)⁻¹ = τ by group] at this)), zero_vecMul]
  · rw [← hM]
    unfold cj
    rw [← map_inv π, ← map_mul, ← map_mul, k0 i (g⁻¹ * h * g) (hn.conj_mem' _ hh g)]
    exact congrArg (fun x : GL _ _ => c i _ ᵥ* x.val) (hρ g⁻¹)
end PadicSections.G.FunctionFieldLanglands.PushforwardInertiaCocycle
