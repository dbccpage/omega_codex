import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section one
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem uni_of (hb : St_bas) {y : G k n} (h1 : Uni (glInfiniteComponent y)) (h2 : ∀ v, Uni (gv v y)) : Uni y := by
  intro a b hab
  apply (hb k).ext
  · have := h1 a b hab
    have e : (glInfiniteComponent y).val a b = pinf (y.val a b) := rfl
    rw [e] at this; rw [this]; split_ifs <;> simp
  · intro v
    have := h2 v a b hab
    have e : (gv v y).val a b = pv v (y.val a b) := rfl
    rw [e] at this; rw [this]; split_ifs <;> simp

theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) := by
  intro a b _; simp [Matrix.one_apply]

theorem uni_mul (hm : St_mat) {R : Type} [CommRing R] {y y' : GL (Fin n) R} (h : Uni y) (h' : Uni y') : Uni (y * y') :=
  ((hm R n).z0 _).1.2 (((hm R n).qs 0).2.1 y y' (((hm R n).z0 _).1.1 h) (((hm R n).z0 _).1.1 h'))

theorem unipotent_infiniteEmbeddingGL (hb : St_bas) (hc : St_cmp) {u : GL (Fin n) (EE k)} (h : Uni u) : Uni (jE u : G k n) := by
  apply uni_of hb
  · rw [((hc k n).jE u).1]; exact h
  · intro v; rw [((hc k n).jE u).2 v]; exact uni_one

theorem comm (hc : St_cmp) (a : GL (Fin n) (EE k)) {b : G k n} (hb : glInfiniteComponent b = 1) : jE a * b = b * jE a := by
  apply (hc k n).ext
  · rw [map_mul, map_mul, hb, mul_one, one_mul]
  · intro v; rw [map_mul, map_mul, ((hc k n).jE a).2 v, mul_one, one_mul]

theorem lastRow_unipotent_mul₁₀ (hm : St_mat) {R : Type} [CommRing R] {u s : GL (Fin n) R} (h : Uni u) : lastRow₄ (u * s) = lastRow₄ s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have h1 : lastRow₄ u = lastRow₄ (1 : GL (Fin n) R) := by
      apply (((hm R n).z0 u).2.2.2.2.2.1 hn).1
      intro a b _ hab; exact h a b hab
    rw [(hm R n).lrow, h1, ← (hm R n).lrow, one_mul]

theorem near_inf {S : Set (Pl k)} {M : (Ad k)ˣ} {s : G k n} (h : Near S 0 M s) : glInfiniteComponent s = 1 := by
  have := h.1
  have h0 : (glInfiniteComponent s).val - 1 = 0 := norm_le_zero_iff.1 this
  exact Units.ext (sub_eq_zero.1 h0)
end one

section two
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}

theorem InvQ_apply_of_Mean (hr : AllRightTranslationProperties) {X : Ext k k'} {S : Set (Pl k)} {M : (Ad k)ˣ} {T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n} (hT : Mean X S M T)
    {w : AdelicBoundedContinuous k' n} (hw : IsInvariantRationalUnipotentFromRow n w) : IsInvariantRationalUnipotentFromRow n (T w) := by
  obtain ⟨J, _, y, c, rfl, -, -⟩ := hT
  intro γ g hγ
  simp only [_root_.sum_apply, _root_.smul_apply, BoundedContinuousFunction.coe_sum, Finset.sum_apply,
    BoundedContinuousFunction.coe_smul, (hr k' n).app]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, hw γ _ hγ]

theorem off_j (hc : St_cmp) (he : ExtensionEmbeddingPropertiesHold) (X : Ext k k') (h : m ≤ n) (S : Set (Pl k)) (a : GL (Fin m) (EE k)) {x : G k' n}
    (hx : Off S x) : Off S (X.j h (jE a) * x) := by
  intro w hw
  rw [map_mul, hx w hw, mul_one, (he k k' X m n h).fin w _ rfl, ((hc k m).jE a).2, map_one, map_one]
end two

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SmoothVectors₃.AllRightTranslationProperties → ExtensionEmbeddingPropertiesHold → TranslateMeanProperties → WhittakerSupportOfMean := by
  intro hb hc hm _ h2 hr he _ k k' _ _ _ _ _ _ _ m n X h V φ ε v S M e l T hε hki hkf hV g hg hq
  set a := glInfiniteComponent g with ha
  set gS := (jE a)⁻¹ * g with hgS
  have hgg : g = jE a * gS := by rw [hgS, mul_inv_cancel_left]
  have i1 : glInfiniteComponent gS = 1 := by rw [hgS, map_mul, map_inv, ((hc k m).jE a).1, ← ha, inv_mul_cancel]
  have i2 : IsTrivialOff S gS := by
    intro u hu; rw [hgS, map_mul, map_inv, ((hc k m).jE a).2 u, hg u hu, inv_one, one_mul]
  obtain ⟨hwQ, hwL⟩ := hV (v (lastRow₄ a)) (hki.mem _).1
  obtain ⟨-, -, hk3⟩ := hkf.2 (v (lastRow₄ a)) hwQ hwL
  have key : ∀ x, X.j h g * x = X.j h gS * (X.j h (jE a) * x) := by
    intro x; rw [← mul_assoc, ← map_mul, ← comm hc a i1, ← hgg]
  rcases hk3 gS i1 i2 hq with hA | ⟨uS, sS, huS, hsS, hus, hB⟩
  · left; intro x hx _; rw [key]; exact hA _ (off_j hc he X.toExt h S a hx)
  · have j1 : glInfiniteComponent sS = 1 := near_inf hsS
    have j2 : glInfiniteComponent uS = 1 := by
      have := i1; rw [hus, map_mul, j1, mul_one] at this; exact this
    rcases hki.supp a with hC | ⟨u, s, r, hu, hs, hus', hr0, hD⟩
    · left; intro x hx hx1
      have hZ : IsUnipotentTrivialColumns₂ 1 (X.j h uS) := ((hm (Ad k') n).up m h _).2.2.1 1
        ((((hm (Ad k) m).map (Ad k') X.ι).2.2.2 uS).2.2.2 1 (((hm _ m).z0 uS).2.2.1.1 huS))
      rw [key, hus, map_mul, mul_assoc, (h2 k' n X.c (T (v (lastRow₄ a))) (InvQ_apply_of_Mean hr hkf.1 hwQ) 0).2.1 _ _ hZ,
        hB _ (off_j hc he X.toExt h S a hx), hC x hx1, mul_zero]
    · right
      have e1 : glInfiniteComponent (jE s * sS) = s := by rw [map_mul, ((hc k m).jE s).1, j1, mul_one]
      have e2 : lastRow₄ s = lastRow₄ a := by rw [hus', lastRow_unipotent_mul₁₀ hm hu]
      have e3 : ∀ u, gv u (jE s * sS) = gv u sS := fun u => by rw [map_mul, ((hc k m).jE s).2 u, one_mul]
      refine ⟨jE u * uS, jE s * sS, r, uni_mul hm (unipotent_infiniteEmbeddingGL hb hc hu) huS, ?_, ?_, hr0, ?_⟩
      · exact ⟨by rw [e1]; exact hs, fun u hu => by rw [e3]; exact hsS.2.1 u hu, fun u => by rw [e3]; exact hsS.2.2 u⟩
      · rw [hgg, hus', map_mul, hus, mul_assoc, mul_assoc, ← mul_assoc (jE s), comm hc s j2, mul_assoc]
      · intro x hx hx1
        rw [e1, e2, comm hc s j1, map_mul, mul_assoc, hB _ (off_j hc he X.toExt h S s hx), ← e2, hD x hx1]

end GeneralLinearForms.Proofs₂.TestVectorSupport
