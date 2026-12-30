import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ConjugatorNearOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
section
variable {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {c : V → R} (h : ∀ u v, c (u * v) = c u + ψ u * c v)
include h
theorem twistedCocycle_one : c 1 = 0 := by simpa using h 1 1
theorem twistedCocycle_inv (u : V) : c u⁻¹ = -(ψ u⁻¹ * c u) := eq_neg_of_add_eq_zero_left (by rw [← h, inv_mul_cancel, twistedCocycle_one h])
theorem twistedCocycle_rel {g : ℕ} (a b : Fin g → V) : c (rel a b) = ∑ i, ((ψ (a i) - 1) * c (b i) - (ψ (b i) - 1) * c (a i)) := by
  have k : ∀ u, ψ u * ψ u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
  have l : ∀ l : List V, (∀ u ∈ l, ψ u = 1) → c l.prod = (l.map c).sum := fun l m => by
    induction l with
    | nil => exact twistedCocycle_one h
    | cons u l ih => rw [List.prod_cons, h, m u (by simp), one_mul, ih fun v n => m v (by simp [n]), List.map_cons, List.sum_cons]
  rw [rel, l _ (List.forall_mem_ofFn_iff.2 fun i => ?_), List.map_ofFn, List.sum_ofFn]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp, h, twistedCocycle_inv h, map_mul]
    linear_combination (-(ψ (b i) * c (a i)) - ψ (b i) * ψ (b i)⁻¹ * c (b i)) * k (a i) - c (b i) * k (b i)
  · simp only [map_mul]
    linear_combination ψ (b i) * ψ (b i)⁻¹ * k (a i) + k (b i)
end
section
variable {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {A : AddSubgroup R} (hA : ∀ v, ∀ a ∈ A, ψ v * a ∈ A)
def fxA (_ : ∀ v, ∀ a ∈ A, ψ v * a ∈ A) : Type := A × V
instance fxG : Group (fxA hA) where
  mul a b := (a.1 + ⟨_, hA a.2 _ b.1.2⟩, a.2 * b.2)
  one := (0, 1)
  inv a := (-⟨_, hA a.2⁻¹ _ a.1.2⟩, a.2⁻¹)
  mul_assoc a b c := Prod.ext (Subtype.ext (show a.1.1 + ψ a.2 * b.1.1 + ψ (a.2 * b.2) * c.1.1 = a.1.1 + ψ a.2 * (b.1.1 + ψ b.2 * c.1.1) by rw [map_mul]; ring)) (mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (Subtype.ext (show 0 + ψ 1 * a.1.1 = a.1.1 by simp)) (one_mul a.2)
  mul_one a := Prod.ext (Subtype.ext (show a.1.1 + ψ a.2 * 0 = a.1.1 by simp)) (mul_one a.2)
  inv_mul_cancel a := Prod.ext (neg_add_cancel _) (inv_mul_cancel a.2)
variable [TopologicalSpace V] [TopologicalSpace R]
instance fxT : TopologicalSpace (fxA hA) := inferInstanceAs (TopologicalSpace (A × V))
variable [IsTopologicalRing R]
omit hA in
theorem continuous_and_cocycle_of_mem_Zc₂ {c : V → R} (h : c ∈ ContinuousTwistedCocycles ψ) : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul r _ _ a => exact ⟨continuous_const.mul a.1, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, a.2]; ring⟩
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] [CompactSpace A] [TotallyDisconnectedSpace A]
include hA in
theorem exists_cocycle_with_values₂ {p g : ℕ} [Fact p.Prime] (cψ : Continuous ψ) (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (hV : ProP p V) {x : Fin g ⊕ Fin g → V} (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
    (w : Fin g ⊕ Fin g → A) (hw : SurfaceGroupOuterActions.mu (fun i => ψ (x i) - 1) (fun i => (w i).1) = 0) : ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = fun i => (w i).1 := by
  have c1 : Continuous fun a : fxA hA => a.1 := continuous_fst
  have c2 : Continuous fun a : fxA hA => a.2 := continuous_snd
  have : IsTopologicalGroup (fxA hA) :=
    { continuous_mul := ((c1.comp continuous_fst).add (((cψ.comp (c2.comp continuous_fst)).mul (continuous_subtype_val.comp (c1.comp continuous_snd))).subtype_mk _)).prodMk
        ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := (((cψ.comp c2.inv).mul (continuous_subtype_val.comp c1)).subtype_mk _).neg.prodMk c2.inv }
  have : CompactSpace (fxA hA) := inferInstanceAs (CompactSpace (A × V))
  have : TotallyDisconnectedSpace (fxA hA) := inferInstanceAs (TotallyDisconnectedSpace (A × V))
  let π : fxA hA →* V := .mk' (·.2) fun _ _ => rfl
  let ι : V →* fxA hA := .mk' (fun v => (0, v)) fun u v => Prod.ext (Subtype.ext (show 0 = 0 + ψ u * 0 by simp)) rfl
  let κ : Multiplicative A →* fxA hA := .mk' (fun a => (a.toAdd, 1)) fun u v => Prod.ext (Subtype.ext (show u.toAdd.1 + v.toAdd.1 = u.toAdd.1 + ψ 1 * v.toAdd.1 by simp)) (mul_one _).symm
  have hG : ProP p (fxA hA) := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun q => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨e, he⟩ := hV (N.comap ι) (o.preimage (continuous_const.prodMk continuous_id)) inferInstance
    have a : ι (π (q ^ p ^ e)) ∈ N := map_pow π q _ ▸ he ▸ (N.comap ι).pow_index_mem (π q)
    obtain ⟨b, hb⟩ : ∃ b, q ^ p ^ e = κ b * ι (π (q ^ p ^ e)) :=
      ⟨.ofAdd (q ^ p ^ e).1, Prod.ext (Subtype.ext (show _ = (q ^ p ^ e).1.1 + ψ 1 * 0 by simp)) (one_mul _).symm⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (by simpa using hp.mul_const b.toAdd.1)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually (o.mem_nhds N.one_mem)).exists
    refine ⟨e + m, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, hb, map_mul, show QuotientGroup.mk' N (ι _) = 1 from (QuotientGroup.eq_one_iff _).2 a, mul_one, ← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hm
  have co : ∀ u v : fxA hA, (u * v).1.1 = u.1.1 + ψ.comp π u * v.1.1 := fun _ _ => rfl
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hG) hs (fun i => (w (.inl i), x (.inl i))) (fun i => (w (.inr i), x (.inr i)))
    (Prod.ext (Subtype.ext ((twistedCocycle_rel (c := fun u : fxA hA => u.1.1) (ψ := ψ.comp π) co _ _).trans (by exact hw))) ((ProSigmaSurfaceGroups.rel_comp_map π _ _).symm.trans hs.2.1))
  have s3 : ∀ i, s (x i) = (w i, x i) := by
    rintro (i | i)
    exacts [congrFun s2 (.inl i), congrFun s2 (.inr i)]
  have s4 : π.comp s = .id V := (HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hV) hs _ _ hs.2.1).unique ⟨c2.comp s1, funext (by rintro (i | i) <;> exact congrArg π (s3 _))⟩ ⟨continuous_id, rfl⟩
  exact ⟨fun v => (s v).1.1, Submodule.subset_span ⟨continuous_subtype_val.comp (c1.comp s1), fun u v => by
    have := co (s u) (s v)
    rwa [← map_mul, MonoidHom.comp_apply, show π (s u) = u from DFunLike.congr_fun s4 u] at this⟩, funext fun i => congrArg (·.1.1) (s3 i)⟩
end
end ProPGrothendieck.IR
