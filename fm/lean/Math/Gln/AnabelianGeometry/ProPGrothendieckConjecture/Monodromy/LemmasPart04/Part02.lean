import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.H
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {Q T B : Type} [Group Q] {N : Subgroup Q} (ι : N → T)
def eF [Zero B] (f : T → B) (y : Q) : B := if h : y ∈ N then f (ι ⟨y, h⟩) else 0
def eL [CommRing B] : (T → B) →ₗ[B] Q → B := ⟨⟨eF ι, fun f g => funext fun y => by simp only [eF, Pi.add_apply]; split_ifs <;> simp⟩, fun a f => funext fun y => by simp only [eF, Pi.smul_apply]; split_ifs <;> simp⟩
variable {ι}
theorem additiveOn_extension [TopologicalSpace Q] [IsTopologicalGroup Q] [AddGroup B] [TopologicalSpace B] {f : T → B} (o : IsOpen (N : Set Q)) (c : Continuous (f ∘ ι)) (a : ∀ u v, f (ι (u * v)) = f (ι u) + f (ι v)) : IsZeroExtendedHom N (eF ι f) := by
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun y h => dif_neg h, fun u i v j => by rw [eF, eF, eF, dif_pos i, dif_pos j, dif_pos (mul_mem i j), ← a]; rfl⟩
  by_cases h : y ∈ N
  · exact ((continuousOn_iff_continuous_domRestrict (f := eF ι f)).2 (c.congr fun u => show _ = eF ι f u from (dif_pos (t := fun h => f (ι ⟨u, h⟩)) u.2).symm)).continuousAt (o.mem_nhds h)
  · exact EventuallyEq.continuousAt (y := 0) (mem_of_superset ((N.isClosed_of_isOpen o).isOpen_compl.mem_nhds h) fun u m => dif_neg m)
theorem additiveOn_map_pow [TopologicalSpace Q] [AddGroup B] [TopologicalSpace B] {f : Q → B} (h : IsZeroExtendedHom N f) {z} (m : z ∈ N) (n : ℕ) : f (z ^ n) = n • f z :=
  n.rec (by simpa using h.2.2 1 (one_mem _) 1 (one_mem _)) fun n e => by rw [pow_succ, h.2.2 _ (pow_mem m n) _ m, e, succ_nsmul]
end
variable {p : ℕ} [hp : Fact p.Prime] {V A : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] [CommGroup A] [Fintype A] {g : ℕ} {x : Fin g ⊕ Fin g → V}
  (π : V →* A)
abbrev ch (χ : A →* ℂ_[p]ˣ) : V →* ℂ_[p] := ((Units.coeHom _).comp χ).comp π
variable {π} (hV : ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (lc : IsLocallyConstant π)
include hV sf
theorem h_dn (D : Subgroup V) (c : IsClosed (D : Set V)) (m : ∀ i, x i ∈ D) (y) : y ∈ D := SurfaceGroupOuterActions.M.mk_dense hV sf D c (by rintro (i | i) <;> exact m _) y
theorem trivial_cocycle_ext_generators {c c' : V → ℂ_[p]} (h : c ∈ ContinuousTwistedCocycles (1 : V →* ℂ_[p])) (h' : c' ∈ ContinuousTwistedCocycles (1 : V →* ℂ_[p])) (e : c ∘ x = c' ∘ x) : c = c' := funext (h_dn hV sf
  ⟨⟨⟨{y | c y = c' y}, fun a b => by simp only [Set.mem_ofPred_eq] at *; rw [(continuous_and_cocycle_of_mem_Zc₂ h).2, (continuous_and_cocycle_of_mem_Zc₂ h').2, a, b]⟩, (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ h).2).trans (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ h').2).symm⟩,
    fun a => by simp only [Set.mem_ofPred_eq] at *; rw [twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ h).2, twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ h').2, a]⟩ (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ h).1 (continuous_and_cocycle_of_mem_Zc₂ h').1) (congrFun e))
include lc
theorem h_ex {i} (k : π (x i.swap) = 1) (χ : A →* ℂ_[p]ˣ) : ∃ c ∈ ContinuousTwistedCocycles (ch π χ), c ∘ x = Pi.single i 1 := by
  let L : (A → ℤ_[p]) →+ ℂ_[p] := .mk' (fun α => ∑ a, zC p (α a) * χ a) fun α β => by simp [add_mul, Finset.sum_add_distrib]
  have cz : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous
  have cL : Continuous L := by show Continuous fun α : _ → ℤ_[p] => ∑ a, zC p (α a) * χ a; fun_prop
  have cR : Continuous L.rangeRestrict := cL.subtype_mk _
  have : CompactSpace L.range := isCompact_iff_compactSpace.1 (isCompact_range cL)
  obtain ⟨c, m, e⟩ := exists_cocycle_with_values₂ (ψ := ch π χ) (A := L.range) (by
    rintro v _ ⟨α, rfl⟩
    exact ⟨fun a => α ((π v)⁻¹ * a), (Fintype.sum_equiv (Equiv.mulLeft (π v)) _ _ fun a => by simp [mul_left_comm]).symm.trans (Finset.mul_sum _ _ _).symm⟩) (lc.comp fun a => (χ a : ℂ_[p])).continuous
    (by simpa [Function.comp_def] using (cz.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)))) hV sf
    (Pi.single i ⟨1, Pi.single 1 1, by simp [L, Pi.single_apply, apply_ite (zC p)]⟩) (by
      rcases i with i | i <;> simp_all [SurfaceGroupOuterActions.mu, Pi.single_apply, apply_ite Subtype.val])
  exact ⟨c, m, e.trans (funext fun j => by simp [Pi.single_apply, apply_ite Subtype.val])⟩
omit lc [Fintype A] in
theorem norm_sum_characters_le_norm_card [Fintype (A →* ℂ_[p]ˣ)] {i} {c : (A →* ℂ_[p]ˣ) → V → ℂ_[p]} (h : ∀ χ, c χ ∈ ContinuousTwistedCocycles (ch π χ) ∧ c χ ∘ x = Pi.single i 1) (S : Finset V) (q : ℕ) (y a : V) :
    ‖∑ χ, ch π χ a * ((∏ s ∈ S, ∑ j ∈ Finset.range q, ch π χ s ^ j) * c χ y)‖ ≤ ‖(Fintype.card (A →* ℂ_[p]ˣ) : ℂ_[p])‖ := by
  induction S using Finset.induction_on generalizing a with
  | insert s S m ih =>
    simp only [Finset.prod_insert m, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => by simpa only [map_mul, map_pow, mul_assoc] using ih (a * s ^ j)
  | empty =>
    simp only [Finset.prod_empty, one_mul]
    have z := fun χ => continuous_and_cocycle_of_mem_Zc₂ (h χ).1
    refine h_dn hV sf ⟨⟨⟨{y | ∀ a, ‖∑ χ, ch π χ a * c χ y‖ ≤ ‖(Fintype.card (A →* ℂ_[p]ˣ) : ℂ_[p])‖}, fun {u v} s t a => ?_⟩, fun a => by simp [twistedCocycle_one (z _).2]⟩, fun {u} s a => ?_⟩ ?_ (fun j a => ?_) y a
    · simp only [(z _).2, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← map_mul]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (s a) (t _))
    · simp only [twistedCocycle_inv (z _).2 u, mul_neg, Finset.sum_neg_distrib, norm_neg, ← mul_assoc, ← map_mul]
      exact s _
    · show IsClosed {y | ∀ a, _}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_le (continuous_finsetSum _ fun χ _ => (z χ).1.const_mul _).norm continuous_const
    simp only [show ∀ χ, c χ (x j) = _ from fun χ => congrFun (h χ).2 j]
    rw [← Finset.sum_mul, show ∑ χ, ch π χ a = _ from sum_hom_units ((Units.coeHom ℂ_[p]).comp (MonoidHom.eval (π a))), Pi.single_apply]
    split_ifs <;> simp
end ProPGrothendieck.MonodromyTensorLemmas.H
