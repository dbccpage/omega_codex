import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.BlockSumThetaConstants

set_option autoImplicit false

namespace AndrePinkZannierTheory.P.Gal
open SiegelZilberPink SiegelZilberPink.F
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {Spc : Set A → Prop} {sp : A → Set A}
  (tr : SiegelZilberPink.F.ZeroSetTransport) (mono : ∀ W W', W ⊆ W' → F.dim X 𝓕 W ≤ F.dim X 𝓕 W')
  (least : ∀ p ∈ X, IsLeast {S | Spc S ∧ p ∈ S} (sp p))
  (gen : ∀ W, F.Subvariety X 𝓕 W → ∃ p ∈ W, Spc (sp p) ∧ W ⊆ sp p ∧
    F.defect X 𝓕 Spc W = F.dim X 𝓕 (sp p) - F.dim X 𝓕 W)
include tr mono least gen

theorem le {R : A → A → Prop} (c : ZeroSetCorrespondence X 𝓕 R) (k : ∀ p p', R p p' → F.dim X 𝓕 (sp p') = F.dim X 𝓕 (sp p)) {W : Set A}
    (w : F.Subvariety X 𝓕 W) : F.defect X 𝓕 Spc W ≤ F.defect X 𝓕 Spc (img R W) := by
  obtain ⟨-, -, -, t1, t2⟩ := (tr A X 𝓕 R c).2 W w.1
  obtain ⟨p, hp, -, -, e⟩ := gen W w
  obtain ⟨q, -, a, b, e'⟩ := gen _ (t1 w)
  have px : p ∈ X := by
    obtain ⟨T, -, rfl⟩ := w.1
    exact hp.1
  obtain ⟨p', r⟩ := c.left p px
  have d1 := mono _ _ ((least p' (c.mem _ _ r).2).2 ⟨a, b ⟨p, hp, r⟩⟩)
  have d2 := k p p' r
  have d3 : F.dim X 𝓕 (img R W) = F.dim X 𝓕 W := congrArg sSup t2
  omega

theorem opt {R : A → A → Prop} (c : ZeroSetCorrespondence X 𝓕 R) (k : ∀ p p', R p p' → F.dim X 𝓕 (sp p') = F.dim X 𝓕 (sp p)) {V W : Set A}
    (v : ∀ p p', R p p' → (p ∈ V ↔ p' ∈ V)) (o : F.Optimal X 𝓕 Spc V W) :
    F.Optimal X 𝓕 Spc V (img R W) ∧ F.dim X 𝓕 (img R W) = F.dim X 𝓕 W := by
  obtain ⟨c', t⟩ := tr A X 𝓕 R c
  obtain ⟨-, -, t0, t1, t2⟩ := t W o.1.1
  refine ⟨⟨t1 o.1, ?_, fun W' w' lt sub => ?_⟩, congrArg sSup t2⟩
  · rintro _ ⟨p, hp, r⟩
    exact (v _ _ r).1 (o.2.1 hp)
  obtain ⟨-, -, u0, u1, -⟩ := (tr A X 𝓕 _ c').2 W' w'.1
  have u2 : img R (img (flip R) W') = W' := u0
  have d1 := le tr mono least gen c' (fun p p' r => (k p' p r).symm) (t1 o.1)
  have d2 := le tr mono least gen c k (u1 w')
  have d3 := o.2.2 _ (u1 w') ⟨fun x hx => by
      obtain ⟨y, hy, r⟩ : x ∈ img (flip R) (img R W) := t0.symm ▸ hx
      exact ⟨y, lt.1 hy, r⟩, fun a => lt.2 fun x hx => by
      obtain ⟨y, hy, r⟩ : x ∈ img R (img (flip R) W') := u2.symm ▸ hx
      exact ⟨y, a hy, r⟩⟩ (by
    rintro _ ⟨p, hp, r⟩
    exact (v _ _ r).2 (sub hp))
  rw [t0] at d1
  rw [u2] at d2
  omega

omit tr mono least gen in
theorem fix {κ : Type} (σ : ℂ ≃+* ℂ) (x : κ → ℂ) (hx : ∀ c₀ c, σ (x c / x c₀) = x c / x c₀) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ c, x c = t * σ (x c) := by
  by_cases h : ∀ c, x c = 0
  · exact ⟨1, one_ne_zero, fun c => by rw [h c, map_zero, mul_zero]⟩
  obtain ⟨c₀, h0⟩ := not_forall.1 h
  have h1 : σ (x c₀) ≠ 0 := (map_ne_zero σ).2 h0
  refine ⟨x c₀ / σ (x c₀), div_ne_zero h0 h1, fun c => ?_⟩
  have := hx c₀ c
  rw [map_div₀, div_eq_div_iff h1 h0] at this
  rw [div_mul_eq_mul_div, eq_div_iff h1, ← this, mul_comm]

end AndrePinkZannierTheory.P.Gal

open SiegelZilberPink SiegelEffective SiegelEffective.U AndrePinkZannierTheory AndrePinkZannierTheory.P.Gal in
theorem AndrePinkZannierTheory.P.gal (lst : AndrePinkZannierTheory.LeastSpecialSubvariety) (gnr : AndrePinkZannierTheory.GenericPointSpecialClosure) (exo : AndrePinkZannierTheory.ExistsOptimalSubvariety) (f : SiegelEffective.SiegelBackgroundResults) (tr : SiegelZilberPink.F.ZeroSetTransport) : AndrePinkZannierTheory.OptimalGaloisInvariance := by
  intro g h N l1 l2 s hs σ K V τ τ' hz hK hr hV hc ho
  obtain ⟨W, hW, hτ, h0⟩ := ho
  obtain ⟨s1, s2⟩ := lst g h N l1 l2 s hs
  have gn := gnr g h N l1 l2 s hs
  have no := (f.fKR _ _ _ _ _ (f.firstAuxiliaryFact _ _ _ l1.1)).1
  have x1 := exo _ (siegel g) (thForms N) (SpecialAt (stab g N) s) no ⟨s1, fun W a => (gn W a).elim fun _ b => ⟨_, b.2.1⟩⟩
  obtain ⟨c1, p1⟩ := (f.fP3 _ _ _ _ _ _ _ _ _ (f.firstAuxiliaryFact _ _ _ l1.1) (f.fTS _ _ _ l1.1 l1.2)).2.2 σ hz
  obtain ⟨-, p2⟩ := (f.fP3 _ _ _ _ _ _ _ _ _ (f.firstAuxiliaryFact _ _ _ l2.1) (f.fTS _ _ _ l2.1 l2.2)).2.2 σ hz
  obtain ⟨t, t0, ht⟩ := fix σ (thetaNull₂ N s) fun c₀ c => hK _ (hr c₀ c)
  have k : ∀ p p' : Pt g, F.Conj (siegel g) (thetaNull₂ N) σ p p' → dm N (specialSubvarietyAt N s p') = dm N (specialSubvarietyAt N s p) := by
    rintro p p' ⟨a, a', u, u0, e⟩
    have b : blk p s ∈ siegel (g + h) := AbelianUniformBounds.P.MarkedBlockSum.sg _ a hs
    have b' : blk p' s ∈ siegel (g + h) := AbelianUniformBounds.P.MarkedBlockSum.sg _ a' hs
    have d0 : dm N (spA N (blk p' s)) = dm N (spA N (blk p s)) := (p2 (blk p s) (blk p' s) ⟨b, b', u * t, mul_ne_zero u0 t0, funext fun c => by
      have e1 : thetaNull₂ N (blk p s) c = _ := BlockSumThetaConstants.thetaNull_blockSum finSumFinEquiv N hs a c
      have e2 : thetaNull₂ N (blk p' s) c = _ := BlockSumThetaConstants.thetaNull_blockSum finSumFinEquiv N hs a' c
      have e3 : ∀ i, thetaNull₂ N p' i = u * σ (thetaNull₂ N p i) := fun i => congrFun e i
      change thetaNull₂ N (blk p' s) c = u * t * σ (thetaNull₂ N (blk p s) c)
      rw [e1, e2, e3, map_mul, mul_mul_mul_comm, ← ht]⟩).1
    have d1 : dm N (spA N (blk p s)) = sd (blk p s) := ((f.secondAuxiliaryFact _ _ _ l2.1).2.2 _ b).2.1
    have d2 : dm N (spA N (blk p' s)) = sd (blk p' s) := ((f.secondAuxiliaryFact _ _ _ l2.1).2.2 _ b').2.1
    have d3 := (s2 p a).2
    have d4 := (s2 p' a').2
    omega
  obtain ⟨o1, o2⟩ := opt (X := siegel g) (𝓕 := thForms N) (Spc := SpecialAt (stab g N) s) (sp := specialSubvarietyAt N s) tr
    (f.fN1 _ _ _ no).2.2.2.1 (fun p a => (s2 p a).1)
    (fun U a => (gn U a).imp fun p b => ⟨b.1, b.2.1.1.1, b.2.1.1.2, (x1 U a).1 _ b.2.1⟩) c1 k
    (fun p p' r => (((p1 p p' r).2 K hK).2 V hV).1) hW
  exact ⟨_, o1, ⟨τ, hτ, hc⟩, o2.trans h0⟩
