import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
variable {p : ℕ} [Fact p.Prime]

theorem coe_form_eq_neg_dotProduct_J_mulVec {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (w : Fin g ⊕ Fin g → Q) (l m : Q →* Multiplicative ℤ_[p]) :
    ((om p (w ∘ .inl) (w ∘ .inr) l m : ℤ_[p]) : ℚ_[p]) = -((fun i => ((l (w i)).toAdd : ℚ_[p])) ⬝ᵥ J (Fin g) ℚ_[p] *ᵥ fun i => ((m (w i)).toAdd : ℚ_[p])) := by
  rw [om]
  refine (map_sum PadicInt.Coe.ringHom _ _).trans ?_
  simp [J, fromBlocks_mulVec, dotProduct, neg_mulVec, sub_eq_neg_add, Finset.sum_add_distrib]
  rfl

theorem actionBySymplecticSimilitudes_of_characterCoordinates (hl : PadicCharacterCoordinates) : ActionBySymplecticSimilitudes := by
  intro p _ X
  obtain ⟨l, l1, l2, l3, l4, -⟩ := hl p X.Q X.g X.a X.b X.pro X.sf
  change ∀ i, _ ∧ ∀ k, (l i (X.z k)).toAdd = _ at l1
  have ak : ∀ e (S : Matrix X.I X.I ℚ_[p]), (∀ i k, ((l k (X.κ e (X.z i))).toAdd : ℚ_[p]) = S i k) → ActsOnHomomorphismsBy e S := fun e S h f a b i => by
    rw [(l4 f).1 ⟨⟨a.1, fun u v => a.2 u v fun _ _ => trivial⟩, b⟩]
    simp only [h]; rfl
  have zz : ∀ i, (fun k => ((l i (X.z k)).toAdd : ℚ_[p])) = Pi.single i 1 := fun i => funext fun k => by
    rw [(l1 i).2, Pi.single_apply]
    simp only [eq_comm (a := k)]
    split_ifs <;> simp
  refine ⟨fun e => ⟨of fun i k => ((l k (X.κ e (X.z i))).toAdd : ℚ_[p]), ak e _ fun _ _ => rfl, Matrix.ext fun i k => ?_, fun i k => ?_⟩, ?_⟩
  · have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) (X.h2 e (l i) (l k) (l1 i).1 (l1 k).1)
    rw [PadicInt.coe_mul] at this
    erw [coe_form_eq_neg_dotProduct_J_mulVec (X.κ e ∘ X.z), coe_form_eq_neg_dotProduct_J_mulVec X.z, zz, zz] at this
    rw [mul_neg, neg_inj, single_one_dotProduct, mulVec_single_one] at this
    rw [Matrix.mul_assoc]
    exact this
  · have := (PadicInt.norm_lt_one_iff_dvd _).2 (X.sm e (l k) (l1 k).1 (X.z i))
    rw [map_div, toAdd_div, PadicInt.norm_def, PadicInt.coe_sub, congrFun (zz k) i, Pi.single_apply] at this
    exact this
  obtain ⟨N, hN⟩ := X.op
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨(p : ℝ) ^ (-N : ℤ), by positivity, fun S hS h => ?_⟩
  let D : X.I → X.I → ℤ_[p] := fun i k => ⟨(S - 1) i k, (h i k).trans (zpow_le_one_of_nonpos₀ p1.le (by omega))⟩
  choose w hw using fun i => l2 fun k => D i k + if i = k then 1 else 0
  have hw' : ∀ i k, ((l k (w i)).toAdd : ℚ_[p]) = S i k := fun i k => by
    rw [hw, PadicInt.coe_add]
    change (S - 1) i k + _ = _
    rw [Matrix.sub_apply, one_apply]
    split_ifs <;> simp
  have v : ∀ f : X.Q →* Multiplicative ℤ_[p], Continuous f → (fun i => ((f (w i)).toAdd : ℚ_[p])) = S *ᵥ fun i => ((f (X.z i)).toAdd : ℚ_[p]) := fun f c => funext fun i => by
    rw [l3 f c]
    exact (map_sum PadicInt.Coe.ringHom _ _).trans (Finset.sum_congr rfl fun k _ => congrArg (· * _) (hw' i k))
  have d : ∀ f : X.Q →* Multiplicative ℤ_[p], Continuous f → ∀ i, (p : ℤ_[p]) ^ N ∣ (f (w i / X.z i)).toAdd := fun f c i => by
    rw [map_div, toAdd_div, l3 f c (w i)]
    simp only [hw, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    erw [add_sub_cancel_right]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow (D i k) N).1 (h i k))).mul_right _
  obtain ⟨e, a, b⟩ := hN (w ∘ .inl) (w ∘ .inr) (fun f m c c' => Subtype.ext (by
    refine (coe_form_eq_neg_dotProduct_J_mulVec w f m).trans (.trans ?_ (coe_form_eq_neg_dotProduct_J_mulVec X.z f m).symm)
    rw [v f c, v m c', mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, SymplecticGroup.mem_iff'.1 hS]))
    fun f c i => ⟨d f c (.inl i), d f c (.inr i)⟩
  refine ⟨e, a, ak e S ?_⟩
  rintro (i | i) k
  · rw [← hw']; exact congrArg (fun x => ((Multiplicative.toAdd x : ℤ_[p]) : ℚ_[p])) (b _ (l1 k).1 i).1
  · rw [← hw']; exact congrArg (fun x => ((Multiplicative.toAdd x : ℤ_[p]) : ℚ_[p])) (b _ (l1 k).1 i).2
end ProPGrothendieck.SurfaceGroupOuterActions.A
