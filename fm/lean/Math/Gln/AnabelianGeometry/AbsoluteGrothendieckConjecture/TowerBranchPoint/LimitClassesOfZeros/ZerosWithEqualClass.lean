import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.PointsAgreeOnCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.SameClass

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.W82.En AbsoluteGrothendieck.TowerFormsPoints.S8
variable {X : Ctx p} {A : Arith X}

theorem forms_conjugate_tower_iff {T T' : Pre A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₂ T T' f φ) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hn : ∀ v, f * v * f⁻¹ ∈ W ↔ v ∈ W) (w : X.F → ℂ_[p]) :
    (e3_tr (SemidirectProduct.inl f : ArithSemidirectProduct₂ A) w ∈ WeightOneHomomorphisms A W ↔ w ∈ WeightOneHomomorphisms A W) ∧
      ∀ γ, T'.IsFormOfHomomorphism W (e3_tr (SemidirectProduct.inl f : ArithSemidirectProduct₂ A) w) (φ γ) ↔ T.IsFormOfHomomorphism W w γ := by
  have h := hc.2.2.2.2 W W w (e3_tr (SemidirectProduct.inl f : ArithSemidirectProduct₂ A) w) hW fun v => ⟨hn v, by
    rw [transport_inl_apply₂]; congr 1; group⟩
  exact ⟨h.2.1, h.2.2⟩

theorem zeros_differ_by_action_of_class_eq (h : In p) (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) {V W0 N0 : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hW0 : IsOpen (W0 : Set X.F)) (hW0V : W0 ≤ V) (hMW0 : ∀ z ∈ T.M V, z ∈ T.CoverFunctionField W0)
    (hN0 : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → W ≤ N0 → ∀ s, preservesFormRelations₂ T.toPre0 W s →
      ∃ d ∈ T.D, ∃ w ∈ W0, s = d * w)
    (M : Mod X) (hf : M.IsFull) (hWN : M.V ≤ N0) (hWW0 : M.V ≤ W0) (hnorm : ∀ v ∈ V, ∀ w ∈ M.V, v * w * v⁻¹ ∈ M.V)
    {T1 T2 : Pre A} {f1 f2 : X.F} {φ1 : T.KK ≃+* T1.KK} {φ2 : T.KK ≃+* T2.KK} (hf1 : f1 ∈ V) (hf2 : f2 ∈ V)
    (hc1 : IsConjugateTower₂ T T1 f1 φ1) (hc2 : IsConjugateTower₂ T T2 f2 φ2) {n : ℕ} (G : GaussField₂ p n) (io1 : T1.KK →+* G.CC) (io2 : T2.KK →+* G.CC)
    (q1 q2 : G.De → X.F) (hP1 : IsPt T1.toPre0 M.V G io1 q1) (hP2 : IsPt T2.toPre0 M.V G io2 q2)
    (hE : G.hy (fun δ => M.ab (q1 δ)) = G.hy (fun δ => M.ab (q2 δ)))
    (hne : ∃ w ∈ WeightOneHomomorphisms A M.V, ∃ g, T1.IsFormOfHomomorphism M.V w g ∧ g ≠ 0) :
    ∃ d ∈ T.D ⊓ V, ∀ a, io2 (φ2 a) = io1 (φ1 (T.a d a)) := by
  have hW := M.ex.1
  obtain ⟨α, β, hα, hab⟩ := exists_factors_of_same_class h.h h.span h.finL M hf G T1 T2 io1 io2 q1 q2 hP1 hP2 hE
  have hn : ∀ {f}, f ∈ V → ∀ v, f * v * f⁻¹ ∈ M.V ↔ v ∈ M.V := fun {f} hf v => ⟨fun hv => by
    simpa [mul_assoc] using hnorm _ (V.inv_mem hf) _ hv, fun hv => hnorm f hf v hv⟩
  set t := f2⁻¹ * f1 with htdef
  have htV : t ∈ V := V.mul_mem (V.inv_mem hf2) hf1
  let io : T.KK →+* G.CC := io1.comp (φ1 : T.KK →+* T1.KK)
  let io' : T.KK →+* G.CC := io2.comp (φ2 : T.KK →+* T2.KK)
  have hio : IsEmbeddingOverAlgClosure₃ T.toPre0 G io := fun s => by
    change io1 (φ1 _) = _; rw [hc1.1]; exact hP1.1 s
  have hio' : IsEmbeddingOverAlgClosure₃ T.toPre0 G io' := fun s => by
    change io2 (φ2 _) = _; rw [hc2.1]; exact hP2.1 s
  have htr : ∀ u : X.F → ℂ_[p], e3_tr (SemidirectProduct.inl f2 : ArithSemidirectProduct₂ A) (e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) u) =
      e3_tr (SemidirectProduct.inl f1 : ArithSemidirectProduct₂ A) u := fun u => by
    rw [← e3_tr_mul, ← map_mul, htdef, mul_inv_cancel_left]
  have hrel : ∀ u ∈ WeightOneHomomorphisms A M.V, e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) u ∈ WeightOneHomomorphisms A M.V ∧
      io (formOfWeightFunction₂ T.toPre0 M.V u) * α = io' (formOfWeightFunction₂ T.toPre0 M.V (e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) u)) * β := by
    intro u hu
    have k1 := forms_conjugate_tower_iff hc1 hW (hn hf1) u
    have k2 := forms_conjugate_tower_iff hc2 hW (hn hf2) (e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) u)
    rw [htr] at k2
    have hu' := k2.1.mp (k1.1.mpr hu)
    refine ⟨hu', hab _ _ _ (k1.1.mpr hu) ((k1.2 _).mpr (om_formOfWeightFunction H.gal H.om T hW hu)) ((k2.2 _).mpr
      (om_formOfWeightFunction H.gal H.om T hW hu'))⟩
  have hβ : β ≠ 0 := by
    obtain ⟨w, hw, g, hg, hg0⟩ := hne
    intro hb
    have k := hab w g _ hw hg (om_formOfWeightFunction H.gal H.om T2 hW hw)
    rw [hb, mul_zero] at k
    exact hg0 ((map_eq_zero io1).mp ((mul_eq_zero.mp k).resolve_right hα))
  have hcV : conjugateSubgroup₄ (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) M.V = M.V := by
    ext v; rw [mem_conj_subgroup_inl_iff₂]; simpa using hn (V.inv_mem htV) v
  have hR : preservesFormRelations₂ T.toPre0 M.V t := by
    intro m w hw k P hP
    rw [hcV]
    have key : α ^ k * io (MvPolynomial.aeval (fun j => formOfWeightFunction₂ T.toPre0 M.V (w j)) P) =
        β ^ k * io' (MvPolynomial.aeval (fun j => formOfWeightFunction₂ T.toPre0 M.V (e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) (w j))) P) := by
      rw [embedding_aeval_eq_eval2 T.toPre0 G io hio, embedding_aeval_eq_eval2 T.toPre0 G io' hio', ← eval2_const_mul_of_isHomogeneous _ hP, ← eval2_const_mul_of_isHomogeneous _ hP]
      congr 1
      funext j
      rw [mul_comm α, mul_comm β]
      exact (hrel _ (hw j)).2
    constructor
    · intro h0
      rw [h0, map_zero, mul_zero] at key
      exact (map_eq_zero io').mp ((mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hβ))
    · intro h0
      rw [h0, map_zero, mul_zero] at key
      exact (map_eq_zero io).mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hα))
  obtain ⟨d, hd, y, hy, hty⟩ := hN0 M.V hW hWN t hR
  have hdV : d ∈ V := by
    have : d = t * y⁻¹ := by rw [hty, mul_inv_cancel_right]
    rw [this]; exact V.mul_mem htV (V.inv_mem (hW0V hy))
  have hr : ∀ u ∈ WeightOneHomomorphisms A M.V, ∀ u' ∈ WeightOneHomomorphisms A M.V, io (formRatio₂ T.toPre0 M.V u u') =
      io' (formRatio₂ T.toPre0 M.V (e3_tr (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) u)
        (e3_tr (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) u')) := by
    intro u hu u' hu'
    rw [← hty, formRatio₂, formRatio₂, map_div₀, map_div₀]
    have a1 := (hrel u hu).2
    have a2 := (hrel u' hu').2
    by_cases hb : io (formOfWeightFunction₂ T.toPre0 M.V u') = 0
    · rw [hb, zero_mul] at a2
      have : io' (formOfWeightFunction₂ T.toPre0 M.V (e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) u')) = 0 :=
        (mul_eq_zero.mp a2.symm).resolve_right hβ
      rw [hb, this, div_zero, div_zero]
    · have hb' : io' (formOfWeightFunction₂ T.toPre0 M.V (e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) u')) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at a2; exact hb ((mul_eq_zero.mp a2).resolve_right hα)
      rw [div_eq_div_iff hb hb']
      apply mul_left_cancel₀ (mul_ne_zero hα hβ)
      linear_combination (β * io' (formOfWeightFunction₂ T.toPre0 M.V (e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) u'))) * a1 -
        (io' (formOfWeightFunction₂ T.toPre0 M.V (e3_tr (SemidirectProduct.inl t : ArithSemidirectProduct₂ A) u)) * β) * a2
  have hag := embedding_eq_comp_action_on_curve H T hT hW0 hW hWW0 hd hy (by rw [← hty]; exact hcV) io io'
    (fun s => (hio s).trans (hio' s).symm) hr
  have : IsGalois (T.M V) T.KK := (h.h.gal X A T.toPre0 V hV).2.1
  obtain ⟨σ, hσ⟩ := galois_exists_algEquiv_of_embeddings_agree₂ (F := T.M V) io io' fun a => by
    change io (a : T.KK) = io' (a : T.KK)
    rw [hag _ (hMW0 _ a.2)]
    congr 1
    exact (a.2 : ∀ d ∈ T.D ⊓ V, T.a d (a : T.KK) = a) d ⟨hd, hdV⟩
  obtain ⟨d2, ⟨hd2, hσd⟩, -⟩ := (h.h.gal X A T.toPre0 V hV).2.2.1 σ
  refine ⟨d2, hd2, fun a => ?_⟩
  change io' a = io (T.a d2 a)
  rw [← hσ, hσd]

end
end AbsoluteGrothendieck.W82.Ls
