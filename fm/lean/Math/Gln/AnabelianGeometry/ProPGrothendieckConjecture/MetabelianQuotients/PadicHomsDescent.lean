import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.SemilinearAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Linearity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  {h : ℕ} {P : GaM M → Fin h → ℤ_[p]} {S : Finset (Place (Qb p) M)}
theorem form_add_mul (c c' : Fin h → ℂ_[p]) (s : ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (fun i => c i + s * c' i) a = form c a + s * form c' a := by
  simp only [form, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
omit [Algebra (RatFunc (Qb p)) M] in
theorem Ch_add_mul {c c' : Fin h → ℂ_[p]} {S'} (s : Qb p) (H : IsWeightOneUnramifiedHom p S c P) (H' : IsWeightOneUnramifiedHom p S' c' P) :
    IsWeightOneUnramifiedHom p S (fun i => c i + algebraMap (Qb p) ℂ_[p] s * c' i) P := by
  classical
  obtain ⟨h1, h2, B, hB⟩ := H
  obtain ⟨-, -, B', hB'⟩ := H'
  refine ⟨h1, h2, insert (algebraMap (Qb p) _ s) (B ∪ B'), fun σ τ o γ γ' e => ?_⟩
  have hs : σ s = s := (algebraMap (Qb p) (AlgebraicClosure M)).injective ((o.1 s).symm.trans (o.2 _ (by simp)))
  rw [form_add_mul, form_add_mul, hB σ τ ⟨o.1, fun z hz => o.2 z (by simp [hz])⟩ γ γ' e, hB' σ τ ⟨o.1, fun z hz => o.2 z (by simp [hz])⟩ γ γ' e]
  have h3 := CrossedProductTowers.OM.algebraMap_galois_apply_eq_smul σ s
  change _ = galoisExtendCompletion σ _ at h3
  change _ * galoisExtendCompletion σ _ + _ * (_ * galoisExtendCompletion σ _) = _ * galoisExtendCompletion σ _
  rw [map_add, map_mul, ← h3, hs]
  ring
theorem Fm_add_smul {c c' : Fin h → ℂ_[p]} {g g' : M} (s : Qb p) (H : HasAssociatedForm p c P g) (H' : HasAssociatedForm p c' P g') :
    HasAssociatedForm p (fun i => c i + algebraMap (Qb p) ℂ_[p] s * c' i) P (g + s • g') := by
  have := CrossedProductTowers.OM.logFormPullbackAt_add_mul s H H'
  rwa [IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M), ← map_mul, ← map_add, ← Algebra.smul_def] at this
theorem exists_hasAssociatedForm_add_sum {m : ℕ} {c : Fin m → Fin h → ℂ_[p]} {g : Fin m → M} (H : ∀ j, (∃ S, IsWeightOneUnramifiedHom p S (c j) P) ∧ HasAssociatedForm p (c j) P (g j))
    (a : Fin m → Qb p) {c0 g0} (h1 : IsWeightOneUnramifiedHom p S c0 P) (h2 : HasAssociatedForm p c0 P g0) (t : Finset (Fin m)) :
    ∃ c1, IsWeightOneUnramifiedHom p S c1 P ∧ HasAssociatedForm p c1 P (g0 + ∑ j ∈ t, a j • g j) ∧
      ∀ y, form c1 y = form c0 y + ∑ j ∈ t, algebraMap (Qb p) ℂ_[p] (a j) * form (c j) y := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨c0, h1, by simpa using h2, by simp⟩
  | insert j t hj ih =>
    obtain ⟨c1, e1, e2, e3⟩ := ih
    obtain ⟨⟨S', f1⟩, f2⟩ := H j
    refine ⟨_, Ch_add_mul (a j) e1 f1, ?_, fun y => ?_⟩
    · rw [Finset.sum_insert hj, add_comm (a j • g j), ← add_assoc]; exact Fm_add_smul (a j) e2 f2
    · rw [form_add_mul, e3, Finset.sum_insert hj]; ring
end
theorem compactGroupThirdProperty_of_weight_one_forms (fe : aFE) : compactGroupThirdProperty := by
  intro p _ G _ _ _ _ _ _ X A q h m ab c M _ _ _ _ _ π g p2 sp πs H
  have key : ∀ a : Fin m → Qb p, ∑ j, a j • g j = 0 → ∀ v, ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (c j) (ab v) = 0 := by
    intro a ha v
    obtain ⟨γ, rfl⟩ := πs v
    rcases isEmpty_or_nonempty (Fin m) with _ | ⟨⟨j⟩⟩
    · simp
    obtain ⟨⟨S, h1⟩, h2⟩ := H j
    obtain ⟨c1, e1, e2, e3⟩ := exists_hasAssociatedForm_add_sum H a h1 h2 Finset.univ
    have := ((fe p M p2 S h _ _ h1).2 S h c1 _ _ _ e1 h2 e2).1 (by rw [ha, add_zero]) γ
    rw [e3] at this
    exact left_eq_add.1 this
  obtain ⟨w, hw, hi⟩ := ClosedSurfaceTowers.closedSurfaceTowers_Dim p X A ⊤ isOpen_univ
  choose C hC using fun i => sp.2 (w i) (hw.1 i)
  let u : Fin (ClosedSurfaceTowers.gV X ⊤) → Submodule.span (Qb p) (Set.range g) := fun i =>
    ⟨∑ j, C i j • g j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  have li : LinearIndependent (Qb p) u := by
    refine Fintype.linearIndependent_iff.2 fun b hb => congrFun (hi b fun v hv => ?_)
    have h1 : ∑ i, b i • ∑ j, C i j • g j = 0 := by simpa [u] using congrArg Subtype.val hb
    have := key (fun j => ∑ i, b i * C i j) (by
      rw [← h1]; simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm) (q v)
    rw [← this]
    simp only [hC _ v hv, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have := Module.Finite.span_of_finite (Qb p) (Set.finite_range g)
  have h1 := li.fintype_card_le_finrank
  have h2 := X.hyp.2.1.1
  simp only [Fintype.card_fin, ClosedSurfaceTowers.gV, Subgroup.index_top] at h1
  omega

theorem padic_hom_descends_along_quotient {p : ℕ} [Fact p.Prime] {F G : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [Group G]
    [TopologicalSpace G] [T2Space G] (q : F →* G) (qc : Continuous q) (qs : Function.Surjective q) (qk : q.ker ≤ D2 ⊤) {h : ℕ}
    (ab : F → Fin h → ℤ_[p]) (H : ∀ i, IsHom p ⊤ fun v => ab v i) :
    ∃ ab' : G → Fin h → ℤ_[p], (∀ i, IsHom p ⊤ fun v => ab' v i) ∧ ∀ v, ab' (q v) = ab v := by
  let l : F →* Multiplicative (Fin h → ℤ_[p]) := MonoidHom.mk' (fun v => Multiplicative.ofAdd (ab v)) fun x y =>
    congrArg Multiplicative.ofAdd (funext fun i => (H i).2 x trivial y trivial)
  have lc : Continuous ab := continuous_pi fun i => continuousOn_univ.1 (H i).1
  have k : q.ker ≤ l.ker := qk.trans (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a _ b _ => by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm])
      (isClosed_singleton.preimage (f := ab) (t := {0}) lc))
  let l' := q.liftOfSurjective qs ⟨l, k⟩
  have e : ∀ v, l' (q v) = l v := fun v => q.liftOfRightInverse_comp_apply _ _ _ v
  refine ⟨fun v => (l' v).toAdd, fun i => ⟨continuousOn_univ.2 ?_, fun x _ y _ => by simp⟩, fun v => congrArg Multiplicative.toAdd (e v)⟩
  refine (qc.isClosedMap.isQuotientMap qc qs).continuous_iff.2 ?_
  convert (continuous_apply i).comp lc using 1
  funext v; simp only [Function.comp, e]; rfl

theorem regular_forms_of_weight_one_of_hypotheses (ra : compactGroupFirstProperty) (rw' : compactGroupSecondProperty) (rs : compactGroupThirdProperty) (mat : allMetabelianClasses) (fe : aFE) : aRG := by
  intro p _ G _ _ _ _ _ _ T R hM
  obtain ⟨X, A, q, me⟩ := ra p G T hM
  obtain ⟨h, m, ab0, c, -, -, -, -, -, -, -, h1, h2, -⟩ := mat p X A me.2.1
  obtain ⟨ab, h3, h4⟩ := padic_hom_descends_along_quotient q me.2.2.1 me.2.2.2.1 me.2.2.2.2.1 ab0 h1
  obtain ⟨w1, w2⟩ := rw' p G T X A q me
  obtain ⟨w2, w3⟩ := w2 R
  simp only [← h4] at h2
  have ch := fun j => w3 h ab (c j) h3 (h2.1 j)
  choose g g1 g2 using fun j => (fe p R.M me.1.1 ∅ h (c j) _ (ch j)).1
  refine ⟨w2 ▸ X.hyp.2.1.1, h, m, ab, c, g, fun j => ⟨(w1 _).1 (h2.1 j), ch j, g1 j⟩, ?_⟩
  have r := rs p G X A q h m ab c R.M R.π g me.1.1 h2 R.surj fun j => ⟨⟨_, ch j⟩, g1 j⟩
  have := (FunctionFieldAdelesRiemannRoch.riemannRochTheorem_holds (Qb p) R.M 0).2.1
  rw [← ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) R.M).2.2 0).2, Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact g2 j rfl))
    (w2.le.trans r)]
end ProPGrothendieck.MetabelianQuotients
