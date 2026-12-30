import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Set Filter
open scoped Topology

namespace MeromorphicFieldAutomorphisms
variable {S : Surf} (Φ : S.MeromorphicFunctionField₃)

private lemma r_zero : Φ.r 0 = fun _ => 0 := by simpa using Φ.const 0

private lemma r_one : Φ.r 1 = fun _ => 1 := by simpa using Φ.const 1

private lemma meromorphic_divisor_zero : Φ.V.dv 0 = 0 := by simpa using Φ.V.const 0

private lemma r_mul (f g : Φ.F) : Φ.r (f * g) =ᶠ[cofinite] fun P => Φ.r f P * Φ.r g P :=
  Φ.mul f g

private lemma r_add (f g : Φ.F) : Φ.r (f + g) =ᶠ[cofinite] fun P => Φ.r f P + Φ.r g P :=
  Φ.add f g

private lemma r_smul (t : ℂ) (f : Φ.F) : Φ.r (t • f) =ᶠ[cofinite] fun P => t * Φ.r f P := by
  rw [Algebra.smul_def]
  filter_upwards [r_mul Φ (algebraMap ℂ Φ.F t) f] with P hP
  rw [hP, Φ.const]

private lemma r_neg (f : Φ.F) : Φ.r (-f) =ᶠ[cofinite] fun P => -Φ.r f P := by
  filter_upwards [r_smul Φ (-1) f] with P hP
  simpa using hP

private lemma r_sub (f g : Φ.F) : Φ.r (f - g) =ᶠ[cofinite] fun P => Φ.r f P - Φ.r g P := by
  rw [sub_eq_add_neg]
  filter_upwards [r_add Φ f (-g), r_neg Φ g] with P h1 h2
  rw [h1, h2, sub_eq_add_neg]

private lemma ord_eq_top_of_cofinite {p : ℤ} {a : S.C → ℂ} (h : a =ᶠ[cofinite] 0) (P : S.C) : S.ord p a P = ⊤ :=
  Surf.ord_eq_top_iff.2 (Surf.nhdsNE_le_cofinite P h)

private lemma eq_of_r {f g : Φ.F} (h : Φ.r f =ᶠ[cofinite] Φ.r g) : f = g := by
  by_contra hne
  have hd := Φ.div (f - g) (sub_ne_zero.2 hne)
  have h0 : Φ.r (f - g) =ᶠ[cofinite] 0 := by
    filter_upwards [r_sub Φ f g, h] with P h1 h2
    rw [h1, h2, sub_self]; rfl
  obtain ⟨P⟩ := (inferInstance : Nonempty S.C)
  have := hd.2 P
  rw [ord_eq_top_of_cofinite h0 P] at this
  exact WithTop.top_ne_coe this

private lemma r_inv (f : Φ.F) : Φ.r f⁻¹ =ᶠ[cofinite] fun P => (Φ.r f P)⁻¹ := by
  by_cases hf : f = 0
  · subst hf; simp [r_zero]
  filter_upwards [r_mul Φ f f⁻¹] with P hP
  rw [mul_inv_cancel₀ hf, r_one] at hP
  exact (eq_inv_of_mul_eq_one_right hP.symm)

private lemma r_sum {ι : Type} (s : Finset ι) (F : ι → Φ.F) :
    Φ.r (∑ i ∈ s, F i) =ᶠ[cofinite] fun P => ∑ i ∈ s, Φ.r (F i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [r_add Φ (F j) (∑ i ∈ s, F i), ih] with P h1 h2
    rw [h1, h2, Finset.sum_insert hj]

private lemma r_pow (f : Φ.F) (n : ℕ) : Φ.r (f ^ n) =ᶠ[cofinite] fun P => Φ.r f P ^ n := by
  induction n with
  | zero => simp [r_one]
  | succ n ih =>
    rw [pow_succ]
    filter_upwards [r_mul Φ (f ^ n) f, ih] with P h1 h2
    rw [h1, h2, pow_succ]

private lemma r_aeval (q : Polynomial ℂ) (f : Φ.F) :
    Φ.r (Polynomial.aeval f q) =ᶠ[cofinite] fun P => q.eval (Φ.r f P) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    filter_upwards [r_add Φ _ _, hp, hq] with P h1 h2 h3
    rw [h1, h2, h3, Polynomial.eval_add]
  | monomial n t =>
    rw [Polynomial.aeval_monomial]
    filter_upwards [r_mul Φ (algebraMap ℂ Φ.F t) (f ^ n), r_pow Φ f n] with P h1 h2
    rw [h1, h2, Φ.const, Polynomial.eval_monomial]

private lemma holAt_iff (f : Φ.F) (P : S.C) : S.HolAt 0 (Φ.r f) P ↔ 0 ≤ Φ.V.dv f P := by
  by_cases hf : f = 0
  · subst hf; rw [r_zero, meromorphic_divisor_zero]; exact ⟨fun _ => le_rfl, fun _ => Surf.HolAt.const 0⟩
  have hd := Φ.div f hf
  constructor
  · intro h; have := h.ord_nonneg; rw [hd.2 P] at this; exact_mod_cast this
  · intro h; exact (Φ.nice f).2 P (by rw [hd.2 P]; exact_mod_cast h)

private lemma divisor_pos_iff_eq_zero {f : Φ.F} (hf : f ≠ 0) {P : S.C} (h : 0 ≤ Φ.V.dv f P) :
    0 < Φ.V.dv f P ↔ Φ.r f P = 0 := by
  have hh := (holAt_iff Φ f P).2 h
  rw [← hh.ord_pos_iff, (Φ.div f hf).2 P]
  exact_mod_cast Iff.rfl

private lemma isDiv_iff {D : S.C →₀ ℤ} : (∃ a, S.IsDiv 0 a D) ↔ ∃ f ≠ 0, Φ.V.dv f = D := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨f, hf⟩ := Φ.onto a ha.1
    have hf0 : f ≠ 0 := by
      rintro rfl
      obtain ⟨P⟩ := (inferInstance : Nonempty S.C)
      have e : a =ᶠ[cofinite] 0 := by
        filter_upwards [hf] with Q hQ; rw [← hQ, r_zero]; rfl
      have := ha.2 P; rw [ord_eq_top_of_cofinite e P] at this; exact WithTop.top_ne_coe this
    refine ⟨f, hf0, Finsupp.ext fun P => ?_⟩
    have h1 := (Φ.div f hf0).2 P
    rw [Surf.ord_congr (Surf.nhdsNE_le_cofinite P hf), ha.2 P] at h1
    exact_mod_cast h1.symm
  · rintro ⟨f, hf, rfl⟩; exact ⟨_, Φ.div f hf⟩

private lemma exists_ratio {a b : S.C → ℂ} {p : ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) (hb : S.IsMeromorphicTensor p b) :
    ∃ f, b =ᶠ[cofinite] fun P => Φ.r f P * a P := by
  have hm : S.IsMeromorphicTensor 0 (fun P => b P * (a P)⁻¹) := fun P => by
    have := (hb P).mul (ha.1 P).inv
    rwa [add_neg_cancel] at this
  obtain ⟨f, hf⟩ := Φ.onto _ hm
  refine ⟨f, ?_⟩
  filter_upwards [hf, ha.eventually_ne] with P h1 h2
  rw [h1, inv_mul_cancel_right₀ h2]

private lemma isDiv_r_mul {f : Φ.F} (hf : f ≠ 0) {a : S.C → ℂ} {p : ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) :
    S.IsDiv p (fun P => Φ.r f P * a P) (Φ.V.dv f + K) := by
  have := (Φ.div f hf).mul ha
  rwa [zero_add] at this

private lemma mem_L_iff {f : Φ.F} {a b : S.C → ℂ} {p : ℤ} {D K : S.C →₀ ℤ} (ha : S.IsDiv p a K)
    (hb : b =ᶠ[cofinite] fun P => Φ.r f P * a P) :
    f ∈ Φ.V.L (K + D) ↔ ∀ P, ((-D P : ℤ) : WithTop ℤ) ≤ S.ord p b P := by
  by_cases hf : f = 0
  · subst hf
    have e : b =ᶠ[cofinite] 0 := by
      filter_upwards [hb] with Q hQ; rw [hQ, r_zero]; simp
    simp only [ord_eq_top_of_cofinite e, le_top, implies_true, iff_true]
    exact Submodule.zero_mem _
  have hd := (isDiv_r_mul Φ hf ha).congr hb.symm
  show f = 0 ∨ 0 ≤ Φ.V.dv f + (K + D) ↔ _
  simp only [hf, false_or, Finsupp.le_def, hd.2, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
    Pi.zero_apply, WithTop.coe_le_coe]
  refine forall_congr' fun P => ?_
  omega

private lemma exists_tensor {f : Φ.F} {a : S.C → ℂ} {p : ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) (hf : f ≠ 0) :
    ∃ b, S.Nice p b ∧ S.IsDiv p b (Φ.V.dv f + K) ∧ b =ᶠ[cofinite] fun P => Φ.r f P * a P := by
  have hd := isDiv_r_mul Φ hf ha
  obtain ⟨b, hb, hcof, -⟩ := hd.1.exists_nice
  exact ⟨b, hb, hd.congr hcof.symm, hcof⟩

private lemma no_simple_pole [UptoLogDerivFunction] {a : S.C → ℂ} {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K) (P : S.C) :
    Φ.V.L (K + Finsupp.single P 1) ≤ Φ.V.L K := by
  intro f hf
  by_cases h0 : f = 0
  · subst h0; exact Submodule.zero_mem _
  have hf' : 0 ≤ Φ.V.dv f + (K + Finsupp.single P 1) := (show f = 0 ∨ _ from hf).resolve_left h0
  have hd := isDiv_r_mul Φ h0 ha
  have hQ : ∀ Q, Q ≠ P → 0 ≤ (Φ.V.dv f + K) Q := fun Q hQ => by
    have := Finsupp.le_def.1 hf' Q
    simpa [Finsupp.single_apply, Ne.symm hQ, add_assoc] using this
  have hP : 0 ≤ (Φ.V.dv f + K) P := by
    by_contra hlt
    have h1 := Finsupp.le_def.1 hf' P
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
      Pi.zero_apply] at h1 hlt
    have hm : S.ord 1 (fun Q => Φ.r f Q * a Q) P = ((-1 : ℤ) : WithTop ℤ) := by
      rw [hd.2 P]; congr 1; simp only [Finsupp.coe_add, Pi.add_apply]; omega
    have hs := Surf.sum_res hd.1 {P} fun Q hq => by
      rw [hd.2 Q]; exact_mod_cast hQ Q (by simpa using hq)
    rw [Finset.sum_singleton] at hs
    exact planeResidue_ne_zero_of_simple_pole (hd.1 P) hm hs
  refine Or.inr (Finsupp.le_def.2 fun Q => ?_)
  by_cases e : Q = P
  · subst e; exact hP
  · exact hQ Q e

private lemma comp_eventuallyEq (σ : S.C ≃ₜ S.C) {u v : S.C → ℂ} (h : u =ᶠ[cofinite] v) :
    (fun P => u (σ P)) =ᶠ[cofinite] fun P => v (σ P) :=
  σ.injective.tendsto_cofinite.eventually h

private lemma comp_aut [UptoLogDerivFunction] {σ : S.C ≃ₜ S.C} (i : S.IsIso S σ) (f : Φ.F) :
    S.IsMeromorphicTensor 0 (fun P => Φ.r f (σ P)) := by
  intro P
  rw [← i.back_zero (a' := Φ.r f)]
  exact i.merAt_iff.2 ((Φ.nice f).1 (σ P))

private def compAut [UptoLogDerivFunction] {σ : S.C ≃ₜ S.C} (i : S.IsIso S σ) (f : Φ.F) : Φ.F :=
  (Φ.onto _ (comp_aut Φ i f)).choose

private lemma r_compAut [UptoLogDerivFunction] {σ : S.C ≃ₜ S.C} (i : S.IsIso S σ) (f : Φ.F) :
    Φ.r (compAut Φ i f) =ᶠ[cofinite] fun P => Φ.r f (σ P) :=
  (Φ.onto _ (comp_aut Φ i f)).choose_spec

private lemma compAut_eq [UptoLogDerivFunction] {σ : S.C ≃ₜ S.C} (i : S.IsIso S σ) {f g : Φ.F}
    (h : Φ.r g =ᶠ[cofinite] fun P => Φ.r f (σ P)) : compAut Φ i f = g :=
  eq_of_r Φ ((r_compAut Φ i f).trans h.symm)

private def compAutHom [UptoLogDerivFunction] {σ : S.C ≃ₜ S.C} (i : S.IsIso S σ) : Φ.F →ₐ[ℂ] Φ.F where
  toFun := compAut Φ i
  map_one' := compAut_eq Φ i (by rw [r_one])
  map_zero' := compAut_eq Φ i (by rw [r_zero])
  map_mul' f g := compAut_eq Φ i (by
    filter_upwards [r_mul Φ (compAut Φ i f) (compAut Φ i g), r_compAut Φ i f, r_compAut Φ i g,
      comp_eventuallyEq σ (r_mul Φ f g)] with P h1 h2 h3 h4
    rw [h1, h2, h3, h4])
  map_add' f g := compAut_eq Φ i (by
    filter_upwards [r_add Φ (compAut Φ i f) (compAut Φ i g), r_compAut Φ i f, r_compAut Φ i g,
      comp_eventuallyEq σ (r_add Φ f g)] with P h1 h2 h3 h4
    rw [h1, h2, h3, h4])
  commutes' c := compAut_eq Φ i (by rw [Φ.const])

private lemma exists_aut [UptoLogDerivFunction] {σ : S.C ≃ₜ S.C} (i : S.IsIso S σ) :
    ∃ τ : Φ.F ≃ₐ[ℂ] Φ.F, ∀ f,
    (Φ.r (τ f) =ᶠ[cofinite] fun P => Φ.r f (σ P)) ∧ ∀ P, Φ.V.dv (τ f) P = Φ.V.dv f (σ P) := by
  have h1 : (compAutHom Φ i).comp (compAutHom Φ i.symm) = AlgHom.id ℂ Φ.F := by
    ext f
    show compAut Φ i (compAut Φ i.symm f) = f
    refine compAut_eq Φ i ?_
    filter_upwards [comp_eventuallyEq σ (r_compAut Φ i.symm f)] with P hP
    rw [hP, Homeomorph.symm_apply_apply]
  have h2 : (compAutHom Φ i.symm).comp (compAutHom Φ i) = AlgHom.id ℂ Φ.F := by
    ext f
    show compAut Φ i.symm (compAut Φ i f) = f
    refine compAut_eq Φ i.symm ?_
    filter_upwards [comp_eventuallyEq σ.symm (r_compAut Φ i f)] with P hP
    rw [hP, Homeomorph.apply_symm_apply]
  refine ⟨AlgEquiv.ofAlgHom _ _ h1 h2, fun f => ⟨r_compAut Φ i f, fun P => ?_⟩⟩
  show Φ.V.dv (compAut Φ i f) P = _
  by_cases hf : f = 0
  · have : compAut Φ i f = 0 := by rw [hf]; exact map_zero (compAutHom Φ i)
    rw [this, hf, meromorphic_divisor_zero]; rfl
  have ha : compAut Φ i f ≠ 0 := fun e => hf (by
    have := congrArg (compAutHom Φ i.symm) e
    rw [map_zero] at this
    rw [← this]; exact (DFunLike.congr_fun h2 f).symm)
  have e1 := (Φ.div _ ha).2 P
  rw [Surf.ord_congr (Surf.nhdsNE_le_cofinite P (r_compAut Φ i f)), ← i.back_zero (a' := Φ.r f),
    i.ord_eq, (Φ.div f hf).2 (σ P)] at e1
  exact_mod_cast e1.symm

end MeromorphicFieldAutomorphisms

theorem functionFieldValueLemmas_holds : FunctionFieldValueLemmasOf₂ := by
  intro _
  exact
    { Surf_Fns_eq_of_r := fun Φ _ _ h => MeromorphicFieldAutomorphisms.eq_of_r Φ h
      Surf_Fns_r_zero := fun Φ => MeromorphicFieldAutomorphisms.r_zero Φ
      Surf_Fns_r_one := fun Φ => MeromorphicFieldAutomorphisms.r_one Φ
      Surf_Fns_r_smul := fun Φ t f => MeromorphicFieldAutomorphisms.r_smul Φ t f
      Surf_Fns_r_sub := fun Φ f g => MeromorphicFieldAutomorphisms.r_sub Φ f g
      Surf_Fns_r_inv := fun Φ f => MeromorphicFieldAutomorphisms.r_inv Φ f
      Surf_Fns_r_sum := fun Φ _ s F => MeromorphicFieldAutomorphisms.r_sum Φ s F
      Surf_Fns_r_aeval := fun Φ q f => MeromorphicFieldAutomorphisms.r_aeval Φ q f
      Surf_Fns_holAt_iff := fun Φ f P => MeromorphicFieldAutomorphisms.holAt_iff Φ f P
      Surface_functions_divisor_pos_iff := fun Φ _ hf _ h => MeromorphicFieldAutomorphisms.divisor_pos_iff_eq_zero Φ hf h
      Surf_Fns_isDiv_iff := fun Φ _ => MeromorphicFieldAutomorphisms.isDiv_iff Φ
      Surf_Fns_exists_ratio := fun Φ _ _ _ _ ha hb => MeromorphicFieldAutomorphisms.exists_ratio Φ ha hb
      Surf_Fns_mem_L_iff := fun Φ _ _ _ _ _ _ ha hb => MeromorphicFieldAutomorphisms.mem_L_iff Φ ha hb
      Surf_Fns_exists_tensor := fun Φ _ _ _ _ ha hf => MeromorphicFieldAutomorphisms.exists_tensor Φ ha hf
      Surf_Fns_no_simple_pole := fun Φ _ _ ha P => MeromorphicFieldAutomorphisms.no_simple_pole Φ ha P
      Surf_Fns_exists_aut := fun Φ _ i => MeromorphicFieldAutomorphisms.exists_aut Φ i }

end AbcNumberFields.Torelli
