import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Reduction
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Evaluation
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreSpecialization
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine

theorem legendreParameter_map₂ {F F' : Type} [Field F] [Field F'] (f : F →+* F') {b : F} (hb : IsLegendreParameter b) : IsLegendreParameter (f b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_ofNat f 2]; exact (map_ne_zero f).mpr hb.1
  · exact (map_ne_zero f).mpr hb.2.1
  · intro h; apply hb.2.2; apply f.injective; rw [h, map_one]

instance top_local {F F' : Type} [Field F] [Field F'] (f : F →+* F') :
    IsLocalHom (f.comp (⊤ : ValuationSubring F).subtype) := by
  constructor
  intro x hx
  have hx0 : (x : F) ≠ 0 := by
    intro h; apply not_isUnit_zero (M₀ := F')
    have : (f.comp (⊤ : ValuationSubring F).subtype) x = 0 := by
      rw [RingHom.comp_apply]; simp [h]
    rw [← this]; exact hx
  refine isUnit_iff_exists_inv.mpr ⟨⟨(x : F)⁻¹, trivial⟩, Subtype.ext ?_⟩
  show (x : F) * (x : F)⁻¹ = 1
  exact mul_inv_cancel₀ hx0

theorem map_add_gen {F F' : Type} [Field F] [Field F'] (f : F →+* F') (b : F) (b' : F') (hb : f b = b')
    (ok : IsLegendreParameter b') : ∃ φ : Pt b →+ Pt b', ∀ P, φ P = im b' (fun x x' => f x = x') P := by
  subst hb
  obtain ⟨φ, hφ⟩ := PadicSections.G.LocalCurveModels.E1_holds F F' ⊤ (f.comp (⊤ : ValuationSubring F).subtype) ⟨b, trivial⟩
    (top_local f) ok
  refine ⟨φ, fun P => (hφ P).trans ?_⟩
  show im (f b) _ P = im (f b) _ P
  congr 1
  funext x x'
  apply propext
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨trivial, h⟩

section G
variable {F F1 F' : Type} [Field F] [Field F1] [Field F']

theorem im_some {b : F} {b' : F'} (s : F → F' → Prop) {x y : F} (h : (LegendreAffineCurve b).Nonsingular x y) {x' y' : F'}
    (h' : (LegendreAffineCurve b').Nonsingular x' y') (hx : s x x') (hy : s y y') (ux : ∀ c, s x c → c = x')
    (uy : ∀ c, s y c → c = y') : im b' s (Point.some x y h) = Point.some x' y' h' := by
  unfold im
  have E : ∃ P' : Pt b', ∃ x1 y1 x2 y2, HasAffineCoordinates₂ (Point.some x y h) x1 y1 ∧ s x1 x2 ∧ s y1 y2 ∧ HasAffineCoordinates₂ P' x2 y2 :=
    ⟨_, x, y, x', y', ⟨h, rfl⟩, hx, hy, ⟨h', rfl⟩⟩
  rw [dif_pos E]
  obtain ⟨x1, y1, x2, y2, ⟨h1, e1⟩, s1, s2, ⟨h2, e2⟩⟩ := E.choose_spec
  rw [e2]
  obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp e1
  obtain rfl := ux _ s1
  obtain rfl := uy _ s2
  rfl

theorem im_zero {b : F} {b' : F'} (s : F → F' → Prop) (P : Pt b)
    (hn : ∀ x y x' y', HasAffineCoordinates₂ P x y → s x x' → s y y' → ¬ (LegendreAffineCurve b').Nonsingular x' y') : im b' s P = 0 := by
  unfold im
  rw [dif_neg]
  rintro ⟨P', x, y, x', y', hc, hx, hy, ⟨h', _⟩⟩
  exact hn _ _ _ _ hc hx hy h'

theorem im_of_zero {b : F} {b' : F'} (s : F → F' → Prop) : im b' s (0 : Pt b) = 0 :=
  im_zero s 0 (fun _ _ _ _ hc _ _ _ => by obtain ⟨h, e⟩ := hc; exact Point.some_ne_zero h e.symm)

theorem im_congr {b : F} {b1 : F1} {b' : F'} (s : F → F' → Prop) (s1 : F1 → F' → Prop) {x y : F}
    (h : (LegendreAffineCurve b).Nonsingular x y) {x1 y1 : F1} (h1 : (LegendreAffineCurve b1).Nonsingular x1 y1)
    (hx : ∀ c, s x c ↔ s1 x1 c) (hy : ∀ c, s y c ↔ s1 y1 c) (ux : ∀ c c', s x c → s x c' → c = c')
    (uy : ∀ c c', s y c → s y c' → c = c') :
    im b' s (Point.some x y h) = im b' s1 (Point.some x1 y1 h1) := by
  by_cases E : ∃ x' y', s x x' ∧ s y y' ∧ (LegendreAffineCurve b').Nonsingular x' y'
  · obtain ⟨x', y', sx, sy, hn⟩ := E
    rw [im_some s h hn sx sy (fun c hc => ux _ _ hc sx) (fun c hc => uy _ _ hc sy),
      im_some s1 h1 hn ((hx _).mp sx) ((hy _).mp sy) (fun c hc => ux _ _ ((hx _).mpr hc) sx)
        (fun c hc => uy _ _ ((hy c).mpr hc) sy)]
  · rw [im_zero s, im_zero s1]
    · intro x2 y2 x' y' hc s2 s3 hn
      obtain ⟨_, e⟩ := hc
      obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp e
      exact E ⟨x', y', (hx _).mpr s2, (hy _).mpr s3, hn⟩
    · intro x2 y2 x' y' hc s2 s3 hn
      obtain ⟨_, e⟩ := hc
      obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp e
      exact E ⟨x', y', s2, s3, hn⟩

theorem lt_one_iff (V : ValuationSubring F) (w : F) : V.valuation w < 1 ↔ w = 0 ∨ w⁻¹ ∉ V := by
  by_cases hw : w = 0
  · simp [hw]
  have hv : 0 < V.valuation w := by
    rw [zero_lt_iff]; simpa using hw
  rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ hv, not_le]
  simp [hw]

end G

section M
variable {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
open PadicSections.B

theorem mp_some (e : L →ₐ[K] L') {a : K} (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) :
    ∃ h', PadicSections.G.LocalCurveModels.H.mp a e (Point.some x y h) = Point.some (e x) (e y) h' := by
  have q := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1
  have q' : e y ^ 2 = e x * (e x - 1) * (e x - algebraMap K L' a) := by
    have := congrArg e q
    simpa only [map_pow, map_mul, map_sub, map_one, AlgHom.commutes] using this
  have h' := PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ (legendreParameter_map₂ (algebraMap K L') ha) q'
  exact ⟨h', im_some _ h h' rfl rfl (fun c hc => hc.symm) (fun c hc => hc.symm)⟩

theorem mp_add (e : L →ₐ[K] L') {a : K} (ha : IsLegendreParameter a) (u v : PtL a L) :
    PadicSections.G.LocalCurveModels.H.mp a e (u + v) = PadicSections.G.LocalCurveModels.H.mp a e u + PadicSections.G.LocalCurveModels.H.mp a e v := by
  obtain ⟨φ, hφ⟩ := map_add_gen e.toRingHom (algebraMap K L a) (algebraMap K L' a) (e.commutes a)
    (legendreParameter_map₂ (algebraMap K L') ha)
  have hm : ∀ w, PadicSections.G.LocalCurveModels.H.mp a e w = φ w := fun w => (hφ w).symm
  rw [hm, hm, hm, map_add]

theorem val_map (e : L →ₐ[K] L') {Q : HPlace K L} {Q' : HPlace K L'} (hQ : Q'.1.comap e.toRingHom = Q.1)
    (z : L) (c : K) : ArtinSchreierPicard.Val Q' (e z) c ↔ ArtinSchreierPicard.Val Q z c := by
  have hmem : ∀ w, e w ∈ Q'.1 ↔ w ∈ Q.1 := fun w => by rw [← hQ]; rfl
  show Q'.1.valuation _ < 1 ↔ Q.1.valuation _ < 1
  have : e z - algebraMap K L' c = e (z - algebraMap K L c) := by rw [map_sub, e.commutes]
  rw [this, lt_one_iff, lt_one_iff, ← map_inv₀, hmem, map_eq_zero_iff e e.toRingHom.injective]

theorem vp_mp_eq_of_comap_eq (e : L →ₐ[K] L') {a : K} (ha : IsLegendreParameter a) (u : PtL a L) (Q : HPlace K L) (Q' : HPlace K L')
    (hQ : Q'.1.comap e.toRingHom = Q.1) : PadicSections.G.LocalCurveModels.vp a (PadicSections.G.LocalCurveModels.H.mp a e u) Q' = PadicSections.G.LocalCurveModels.vp a u Q := by
  by_cases hu : u = 0
  · subst hu
    unfold PadicSections.G.LocalCurveModels.H.mp PadicSections.G.LocalCurveModels.vp
    rw [im_of_zero, im_of_zero, im_of_zero]
  obtain ⟨x, y, h, rfl⟩ := PadicSections.G.LegendreReduction.ex_some u hu
  obtain ⟨h', e'⟩ := mp_some e ha h
  rw [e']
  unfold PadicSections.G.LocalCurveModels.vp
  exact im_congr _ _ h' h (fun c => val_map e hQ x c) (fun c => val_map e hQ y c)
    (fun c c' hc hc' => PadicSections.G.LocalCurveModels.APEv.val_unique hc hc') (fun c c' hc hc' => PadicSections.G.LocalCurveModels.APEv.val_unique hc hc')

end M

end PadicSections.G.LegendreSpecialization
