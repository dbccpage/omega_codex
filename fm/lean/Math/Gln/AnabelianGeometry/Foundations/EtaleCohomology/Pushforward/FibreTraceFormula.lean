import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.FibreRationalPoints
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.Specialization
noncomputable section
open Classical IsLocalRing Matrix Filter
namespace PadicSections.G.FunctionFieldLanglands.PushforwardTraceFormula
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing PushforwardCyclotomicCharacter PushforwardCocycleRestriction PushforwardModel PushforwardNormalization PushforwardGeometricGaloisGroup PushforwardInertiaCocycle PushforwardPointValuation PushforwardSpecialization LocalSystemEquidistribution HE
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B]
variable (ka kb) in
structure GaussRingFibreData (b : B) (R : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B) (O : ValuationSubring (FractionFieldClosure A)) (w : ValuationSubring (FractionFieldClosure B)) : Prop where
  gs : IsGaussRingOnChart b e O w
  un : ∀ w', IsGaussRingOnChart b e O w' → ∃ g ∈ ImageFixingElements e, act g w = w'
  im : ∀ g ∈ ImageFixingElements e, ∃ h ∈ ImageFixingElements e, (∀ a, h a ∈ w ↔ a ∈ w) ∧ R.ρ h = R.ρ g
  z1 : ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), ∀ g ∈ ChartInertia b e O w, g ∈ st w → c g = 0
  z2 : ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), (∀ g ∈ ImageFixingElements e, g ∈ st w → c g = 0) → c = 0
  z3 : ∀ c' ∈ ContinuousRowCocycles R {g | g ∈ ImageFixingElements e ∧ g ∈ st w} (ChartInertia b e O w), ∃ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), ∀ g ∈ st w, c g = c' g
  la : ∀ ph : Ab A →+* kb, (∀ x : Ab A, ph x = 0 ↔ O.valuation (x : FractionFieldClosure A) < 1) → ∀ z : B →ₐ[ka] kb, z b ≠ 0 → (∀ x, z (algebraMap A B x) = ph (algebraMap A _ x)) →
      ∃ O₁, ∀ O', (O' ≤ w ∧ O'.comap e = O ∧ IsValuationCenteredAtZeroLocus b O' ∧ ∀ (y : B) (x : Ab A), O'.valuation (algebraMap B (FractionFieldClosure B) y - e x) < 1 ↔ z y = ph x) ↔
        ∃ g ∈ ImageFixingElements e, act g w = w ∧ act g O₁ = O'
  kl : PlacesDifferByGeometricGroup e w
  al : HasAlgebraicResidueField e w
  cx : ∃ x, ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c ∈ O, e c ∈ V) → (x ∈ V ↔ IsValuationCenteredAtZeroLocus b V)
variable {b : B} {R : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B}
theorem keep {O w} (G : GaussRingFibreData ka kb b R e O w) (hpr : ∀ g : FractionFieldGaloisGroup A, ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x)) (g : FractionFieldGaloisGroup A) (hg : ∀ y, g y ∈ O ↔ y ∈ O) :
    ∃ g' : FractionFieldGaloisGroup B, (∀ a, g' a ∈ w ↔ a ∈ w) ∧ ∀ x, g' (e x) = e (g x) := by
  obtain ⟨k, hk⟩ := hpr g
  have h1 := (act_iff k _ w).1 rfl
  obtain ⟨⟨a1, a2⟩, -, y, hy⟩ := G.gs
  obtain ⟨n, hn, h⟩ := G.un (act k w) ⟨⟨fun y => by rw [← galois_apply_algebraMap k, h1]; exact a1 y, by rw [← galois_apply_algebraMap k]; exact (SpecializationValuationComparison.eq_of (k : FractionFieldClosure B →+* FractionFieldClosure B) h1 _).2 a2⟩,
    ValuationSubring.ext _ _ fun c => by
      obtain ⟨c, rfl⟩ := g.surjective c
      change e _ ∈ act k w ↔ _
      rw [← hk, h1, wO G.gs, hg], y, fun c hc => by
      obtain ⟨c, rfl⟩ := g.surjective c
      rw [← galois_apply_algebraMap k, ← hk, ← map_sub]; exact (SpecializationValuationComparison.eq_of (k : FractionFieldClosure B →+* FractionFieldClosure B) h1 _).2 (hy c ((hg c).1 hc))⟩
  refine ⟨n⁻¹ * k, fun a => ?_, fun x => by rw [AlgEquiv.mul_apply, hk]; exact (fx e).inv_mem hn _⟩
  rw [← h1 a, ← h]; rfl
theorem lift_in {O w} (G : GaussRingFibreData ka kb b R e O w) (hpr : ∀ g : FractionFieldGaloisGroup A, ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x)) (g : FractionFieldGaloisGroup A) (hg : InertAt g O) :
    ∃ g' : FractionFieldGaloisGroup B, InertAt g' w ∧ ∀ x, g' (e x) = e (g x) := by
  obtain ⟨k, h1, h2⟩ := keep G hpr g hg.1
  have hres : ∀ a : w, residue w a = 0 ↔ w.valuation a.1 < 1 := fun a => by
    rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  obtain ⟨n, a0, a1, a2⟩ := G.kl _ (residue w) ((residue w).comp ((k : FractionFieldClosure B →+* FractionFieldClosure B).restrict w w fun x hx => (h1 x).2 hx)) hres
    (fun a => (hres _).trans (SpecializationValuationComparison.lt_of (k : FractionFieldClosure B →+* FractionFieldClosure B) h1 _)) (fun c hc => by
      rw [eq_comm, ← sub_eq_zero, RingHom.comp_apply, ← map_sub, hres]
      have := (SpecializationValuationComparison.lt_of e (wO G.gs) _).2 (hg.2 c ((wO G.gs c).1 hc))
      rw [map_sub, ← h2] at this; exact this) fun y h => congrArg (residue w) (Subtype.ext (galois_apply_algebraMap k y).symm)
  refine ⟨k * n, ⟨fun a => (h1 _).trans (a1 a), fun a ha => ?_⟩, fun x => by rw [AlgEquiv.mul_apply, a0, h2]⟩
  have := a2 ⟨a, ha⟩ ((a1 a).2 ha)
  rw [← sub_eq_zero, RingHom.comp_apply, ← map_sub, hres] at this; exact this
omit [Algebra A B] in
theorem conj_mem_Jn (he : ∀ (g : FractionFieldGaloisGroup B) (x : A), g (e (algebraMap A _ x)) = e (algebraMap A _ x)) (g h : FractionFieldGaloisGroup B) (hh : h ∈ ChartInertia b e ⊤ ⊤) : g⁻¹ * h * g ∈ ChartInertia b e ⊤ ⊤ := by
  obtain ⟨V, -, a1, a2, a3⟩ := hh
  have h1 : ∀ a, g a ∈ V ↔ a ∈ V.comap (g : FractionFieldClosure B →+* FractionFieldClosure B) := fun _ => Iff.rfl
  have h2 : ∀ a, g ((g⁻¹ * h * g) a) = h (g a) := fun a => g.apply_symm_apply _
  refine ⟨V.comap (g : FractionFieldClosure B →+* FractionFieldClosure B), le_top, ⟨fun y => by rw [← h1, galois_apply_algebraMap]; exact a1.1 y, (SpecializationValuationComparison.eq_of (g : FractionFieldClosure B →+* FractionFieldClosure B) h1 _).1 ((congrArg _ (galois_apply_algebraMap g b)).trans a1.2)⟩,
    eq_top_iff.2 fun c _ => ?_, fun a => by rw [← h1, ← h1, h2]; exact a3.1 _, fun a ha => (SpecializationValuationComparison.lt_of (g : FractionFieldClosure B →+* FractionFieldClosure B) h1 _).1 ?_⟩
  · obtain ⟨c', hc⟩ := stable e he g c
    change g (e c) ∈ V
    rw [hc]; exact (show c' ∈ V.comap e from a2 ▸ trivial)
  · rw [RingHom.coe_coe, map_sub, h2]; exact a3.2 _ ha
variable [IsScalarTower ka A B] (h : PushforwardHypotheses ka kb b R e)
include h
theorem heG (g : FractionFieldGaloisGroup B) (x : A) : g (e (algebraMap A _ x)) = e (algebraMap A _ x) := by rw [h.2.2.2.1, galois_apply_algebraMap]
theorem go (hS : GoodReductionAtUnitConstants) (hZ : SpZ) : ∃ a : A, a ≠ 0 ∧ ∀ O, IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O → IsValuationCenteredAtZeroLocus a O → ∃ w, GaussRingFibreData ka kb b R e O w := by
  obtain ⟨a, ha, h1⟩ := hZ ka kb l A B b R e h
  obtain ⟨x, hx⟩ : ∃ x, ∀ᶠ O in gen (FractionFieldClosure A), (∀ a : A, algebraMap A (FractionFieldClosure A) a ∈ O) → ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c ∈ O, e c ∈ V) → (x ∈ V ↔ IsValuationCenteredAtZeroLocus b V) := by
    letI := e.toAlgebra
    obtain ⟨x, -, hx, -⟩ := chart h
    exact ⟨x, hx⟩
  obtain ⟨a', ha', h2⟩ := exists_ne_zero_centred_of_eventually ((both hS h).and hx)
  refine ⟨a * a', mul_ne_zero ha ha', fun O hO hc => ?_⟩
  obtain ⟨w, a1, a2, a3, a4, a5⟩ := h1 O hO (centred_of_centred_mul hc).1
  obtain ⟨b1, b2⟩ := h2 O (centred_of_centred_mul hc).2
  simp only [act_iff] at a3 a4
  refine ⟨w, a1, a2, fun g hg => (a3 g hg).imp fun k hk => ⟨hk.1, hk.2.1, hk.2.2.1⟩, fun c hc g hg hw => ?_, fun c hc h0 => funext fun g => ?_, fun c' hc' => ?_, a5,
    (b1 hc.1 hO w a1).1, (b1 hc.1 hO w a1).2, x, b2 hc.1⟩
  · exact (Set.indicator_of_mem (s := {g : FractionFieldGaloisGroup B | ∀ x, g x ∈ w ↔ x ∈ w}) hw c).symm.trans ((a4.1 hc).2.2 g (Or.inl hg))
  · by_cases hg : g ∈ ImageFixingElements e
    · obtain ⟨k, k1, k2, -, k3⟩ := a3 g hg
      exact (k3 c hc).symm.trans (h0 k k1 k2)
    · exact hc.2.2 g (Or.inr hg)
  · obtain ⟨c, hc, rfl⟩ := a4.2.2 hc'
    exact ⟨c, hc, fun g hg => (Set.indicator_of_mem (s := {g : FractionFieldGaloisGroup B | ∀ x, g x ∈ w ↔ x ∈ w}) hg c).symm⟩
theorem conj_cocycle_eq_of_inertAt {O w} (G : GaussRingFibreData ka kb b R e O w) (i : FractionFieldGaloisGroup B) (hi : InertAt i w) (c) (hc : c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤)) : cj R i c = c := by
  have := h.1.2.1.isAlgClosed
  have := h.2.2.1.2.1
  have hN := nf_normal e (heG h)
  refine sub_eq_zero.1 (G.z2 _ ((CocycleSubmodule₃ R _ _).sub_mem (conj_mem_cocycles R (fx e) _ (conj_mem_Jn (heG h)) i c hc) hc) fun g hg hw => sub_eq_zero.2 ?_)
  have hw' : i⁻¹ * g * i * g⁻¹ ∈ st w := mul_mem (mul_mem (mul_mem ((st w).inv_mem hi.1) hw) hi.1) (inv_mem hw)
  have h1 : InertAt (i⁻¹ * g * i * g⁻¹) w := ⟨hw', fun a ha => by
    obtain ⟨a, rfl⟩ := g.surjective a
    refine (SpecializationValuationComparison.lt_of (i : FractionFieldClosure B →+* FractionFieldClosure B) hi.1 _).1 ?_
    have := (SpecializationValuationComparison.lt_of (g : FractionFieldClosure B →+* FractionFieldClosure B) hw _).2 (hi.2 a ((hw a).1 ha))
    rw [RingHom.coe_coe, map_sub] at this ⊢
    rw [← AlgEquiv.mul_apply _ g, inv_mul_cancel_right, ← AlgEquiv.mul_apply i, mul_assoc, mul_inv_cancel_left]
    exact lt_trans' this (lt_symm (hi.2 _ ha))⟩
  have h2 := hc.2.1 _ ((fx e).mul_mem (hN.conj_mem' g hg i) ((fx e).inv_mem hg)) g hg
  rw [inv_mul_cancel_right, G.z1 c hc _ ⟨w, le_rfl, G.gs.1, G.gs.2.1, h1⟩ hw', map_inv, unr h.2.2.2.2.2.2 G.gs.1 h1] at h2
  unfold cj
  rw [h2, map_inv, unr h.2.2.2.2.2.2 G.gs.1 hi]; simp
theorem trace (hP : Pts) (hT : TM) {O w} (G : GaussRingFibreData ka kb b R e O w) (r : O →+* kb) (hs : Function.Surjective r) (hr : ∀ c, r c = 0 ↔ O.valuation c.1 < 1)
    (u : A →ₐ[ka] kb) (ph : Ab A →+* kb) (hA : ∀ x : Ab A, x.1 ∈ O) (hph : ∀ x, ph x = r ⟨x.1, hA x⟩) (hu : ∀ x, ph (algebraMap A _ x) = u x) (n : ℕ) (hn : 1 ≤ n)
    (g₁ : FractionFieldGaloisGroup B) (h1 : ∀ a, g₁ a ∈ w ↔ a ∈ w) (h2 : ∀ c ∈ O, w.valuation (g₁ (e c) - e c ^ Nat.card ka ^ n) < 1)
    {m : ℕ} (c : Fin m → FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l) (hi : LinearIndependent (PadicAlgCl l) c)
    (hsp : (Submodule.span (PadicAlgCl l) (Set.range c) : Set (FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l)) = ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤))
    (M : Matrix (Fin m) (Fin m) (PadicAlgCl l)) (hM : ∀ i, cj R g₁ (c i) = ∑ j, M i j • c j) :
    ∑ᶠ (z : B →ₐ[ka] kb) (_ : z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x), (R.ev n z).sum = (Nat.card ka : PadicAlgCl l) ^ n * ((R.ρ g₁⁻¹).val.trace - M.trace) := by
  have hN' := nf_normal e (heG h)
  obtain ⟨hb, -, hB, he, -, -, hR⟩ := h
  have := hb.1
  have := hb.2.1.isAlgClosed
  have := hb.2.1.isAlgebraic
  have := hB.2.1
  have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
  have hon : Function.Surjective ph := onto (ka := ka) ph fun t => (hu _).trans (u.commutes t)
  obtain ⟨A₀, B₀, _, _, _, _, _, _, _, _, u₀, β, e₀, θ, s, F⟩ := fibre (ka := ka) e w r hs hr (wO G.gs) G.gs.1.1 (fun t =>
    ⟨⟨_, hA (algebraMap A _ (algebraMap ka A t))⟩, (he _).trans (by rw [← IsScalarTower.algebraMap_apply ka A B]), (hph _).symm.trans ((hu _).trans (u.commutes t))⟩) G.al n hn
  obtain ⟨H, π, h₁, hcl, hc, hπs, hH, hπ, hN, hN0, hF, hpr⟩ := grp F hs G.gs G.kl g₁ h1 h2
  have : CompactSpace H := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨ρ₀, c1, c2, hρ⟩ := PushforwardCyclotomicCharacter.desc π hπs hc (R.ρ.comp H.subtype) (fun g hg => unr hR G.gs.1 (ker_in F hH hπ g hg)) fun i j =>
    finiteExtensionValued_comp (f := fun g => (R.ρ g).val i j) ⟨R.cont i j, R.fin.imp fun _ h => ⟨h.1, fun g => h.2 g i j⟩⟩ continuous_subtype_val
  obtain ⟨c₀, a1, a2, a3⟩ := fibre_cocycle_aux F hs G.gs hH hπ R ρ₀ c1 c2 hρ hcl hc hN hN0 hN' G.z1 G.z2 G.z3 c hi hsp
  have hb0 : β b ≠ 0 := fun h0 => G.gs.1.2.not_lt ((F.ker ⟨_, G.gs.1.1 b⟩).1 (by rw [F.sB, h0, map_zero]))
  have := F.nm
  have := F.fin
  have hB0 : Nice ka B₀ (β b) := ⟨hb0, F.ft, isIntegrallyClosed_of_isLocalization _ _ (powers_le_nonZeroDivisors_of_noZeroDivisors hb0)⟩
  have hR0 : (⟨R.d, ρ₀, c1, c2⟩ : LadicGaloisSystem l B₀).Unr kb ka (β b) := fun z hz g hg => by
    obtain ⟨g, rfl⟩ := hπs g
    exact (hρ g).trans (hR (z.comp β) hz g (frb F G.gs hπ z 0 g hg))
  obtain ⟨x, hx⟩ := G.cx
  have P0 := (hP ka kb l B₀ hb F.ft).2.2 (β b)
  have t := hT ka kb l A₀ B₀ (β b) ⟨R.d, ρ₀, c1, c2⟩ e₀ ⟨hb, inferInstance, hB0, F.he, dim F hs G.gs G.al hx, hpr, hR0⟩ F.fld m c₀ a1 a2 n u₀ _ M hn hF (a3 _ M hM)
  rw [← map_inv π] at t
  refine (finsum_mem_eq_of_bijOn _ (pts F hs G.gs hH hπ ph hA hph hon n rfl hpr hN he u hu (fun z hz => ?_) (G.la ph fun x => by rw [hph, hr])) fun z hz => ?_).symm.trans
    (t.trans (congrArg (fun x : GL _ _ => _ * (x.val.trace - _)) (hρ _)))
  · obtain ⟨g, p, hp, -⟩ := (P0 0 hB0 z ⟨hz, fun a => by simp⟩).1
    exact ⟨p, hp⟩
  · obtain ⟨⟨g, hg⟩, h3⟩ := P0 n hB0 z ⟨hz.1, hz.2.1⟩
    obtain ⟨g, rfl⟩ := hπs g
    rw [(h3 _ _ hg hR0).2, (((hP ka kb l B hb hB.2.1).2.2 b n hB (z.comp β) ⟨hz.1, fun a => hz.2.1 _⟩).2 g R (frb F G.gs hπ z n g hg) hR).2, ← map_inv π]
    exact congrArg (fun x : GL _ _ => x.val.charpoly.roots.sum) (hρ _)
end PadicSections.G.FunctionFieldLanglands.PushforwardTraceFormula
