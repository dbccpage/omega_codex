import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.WeightZeroPreserved
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.SurfaceGroupOuterActions
section
variable {k Q : Type} [NormedField k] [Group Q] [TopologicalSpace Q]
def muE (x : Q) : MetabelianPolynomialFunctions k Q →ₐ[k] k := (Pi.evalAlgHom k (fun _ => k) x).comp (MetabelianPolynomialFunctions k Q).val
theorem mu_mu {x y z : Q} (e : x * y = z) : IsUnipotentPointProduct (k := k) (muE x) (muE y) (muE z) := fun _ _ _ _ h => e ▸ h x y
theorem continuous_metabelianPolynomialFunctions (f : MetabelianPolynomialFunctions k Q) : Continuous f.1 := (Algebra.adjoin_le fun _ h => h.1 : MetabelianPolynomialFunctions k Q ≤ continuousSubalgebra) f.2
theorem mu_ad {m : Q → k} (c : Continuous m) (a : ∀ x y, m (x * y) = m x + m y) : m ∈ MetabelianPolynomialFunctions k Q := Algebra.subset_adjoin ⟨c, ⟨2, fun l e => by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 e
  funext z; simp [a]⟩, fun u o x => by
  have : m u = 0 := Abelianization.commutator_subset_ker (MonoidHom.mk' (fun x => Multiplicative.ofAdd (m x)) a) (Subgroup.commutator_mono le_top le_top o)
  rw [a, this, add_zero]⟩
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem mu_co (Y : ClosedProPSurfaceGroup p) : ∃ L : Ix Y.g → MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q, LinearIndependent (PadicAlgCl p) L ∧ (∀ j, Ad' (L j)) ∧ ∀ j k, (L j).1 (Sum.elim Y.a Y.b k) = if j = k then 1 else 0 := by
  choose c c1 c2 c3 using A.exists_coordinate_hom_dual_to_generators (proP_su_group Y) Y.sf
  have a : ∀ j x y, algebraMap ℚ_[p] (PadicAlgCl p) (c j (x * y)) = algebraMap ℚ_[p] _ (c j x) + algebraMap ℚ_[p] _ (c j y) := fun j x y => by rw [c2, PadicInt.coe_add, map_add]
  obtain ⟨L, l1, l2⟩ : ∃ L : Ix Y.g → MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q, (∀ j, Ad' (L j)) ∧ ∀ j k, (L j).1 (Sum.elim Y.a Y.b k) = if j = k then 1 else 0 :=
    ⟨fun j => ⟨_, mu_ad ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp (c1 j))) (a j)⟩, a, fun j k => by
      show algebraMap ℚ_[p] (PadicAlgCl p) (c j _) = _
      rw [c3]; split_ifs <;> simp⟩
  refine ⟨L, Fintype.linearIndependent_iff.2 fun g e k => ?_, l1, l2⟩
  have := congrArg (muE (Sum.elim Y.a Y.b k)) e
  rw [map_sum, map_zero, Finset.sum_eq_single k (fun j _ n => by rw [map_smul, show muE _ (L j) = _ from l2 j k, if_neg n, smul_zero]) (by simp), map_smul, show muE _ (L k) = _ from l2 k k] at this
  simpa using this
theorem mu_inv {M M' : IntermediateField (Qb p) X.Ω} {P Q : Type} [Group P] [Group Q] [TopologicalSpace Q] {h : Ge M →* P} {h' : Ge M' →* Q} (su : Function.Surjective h)
    (ψ : P →* Q) (Γ : Ge M → Ge M') (e : ∀ u x, u.1 x = (Γ u).1 x) (f : ∀ u, ψ (h u) = h' (Γ u)) : ∃ S : Finset X.Ω, ∀ (s : X.Ω ≃ₐ[ℚ_[p]] X.Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x ∈ S, s x = x) →
      (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) → (∀ u : Ge M', ∃ v : Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ' (h' u)) →
        ∃ γ, ∀ x, ∃ w d, (∀ f f' : MetabelianPolynomialFunctions (PadicAlgCl p) Q, f'.1 = f.1 ∘ κ' → w f = muE (ψ x) f') ∧ IsUnipotentPointProduct (muE (ψ (κ x))) γ d ∧ IsUnipotentPointProduct γ w d := by
  refine ⟨∅, fun s κ κ' _ a b => ⟨muE 1, su.forall.2 fun u => ⟨_, _, fun l l' o => ?_, mu_mu (mul_one _), mu_mu (one_mul _)⟩⟩⟩
  obtain ⟨v, a1, a2⟩ := a u
  obtain ⟨w, b1, b2⟩ := b (Γ u)
  obtain rfl : Γ v = w := Subtype.ext (AlgEquiv.ext (s.surjective.forall.2 fun z => by rw [← e, a1, b1, e]))
  show l.1 _ = l'.1 _
  rw [o, Function.comp_apply, ← a2, f, f, b2]
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mu_holds : UnipotentCompletionExamples := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, w, hw⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨Ω, _, _, _, -, M, -, -, -, cv, -⟩ := curveWithInvolutionExists_holds (Qb p) 0
    obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
    let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
    have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
    have := cv.2.2.2.1
    have d : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), cv.2.1, trdeg_eq_zero (R := M), add_zero]
    exact ⟨{ Ω := Ω, dim := d, ζ := ζ, ep := hζ }, (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero)).transcendental⟩
  obtain ⟨M, _, g6, gn, nh⟩ := exists_genus_ge_six_not_hyperelliptic hw
  obtain ⟨Y, h, rfl, G⟩ := f2_grp hp (by omega) gn
  obtain ⟨L, li, la, lx⟩ := mu_co Y
  have tw : ∃ l : Fin 12 → MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q, LinearIndependent (PadicAlgCl p) l ∧ ∀ i, Ad' (l i) := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 12) (β := Ix Y.g) (by simp; omega)
    exact ⟨L ∘ e, li.comp e e.injective, fun _ => la _⟩
  have := G.1.2.2.2.1
  have := charZero_ambientField (X := X)
  refine ⟨fun H => H p X.Ω Y.Q Y.Q M M h h muE _ hp G G nh tw (fun _ _ => mu_mu rfl) continuous_metabelianPolynomialFunctions (fun l _ o => Subtype.ext (funext o)) (fun _ => Iff.rfl) rfl
    (mu_inv G.2.2.1 (.id _) id (fun _ _ => rfl) fun _ => rfl) fun m c a => ⟨⟨m, mu_ad c a⟩, a, fun _ => rfl⟩, fun H => ?_, fun H => ?_⟩
  · obtain ⟨u, r, n⟩ : ∃ (u : Ge M) (r : X.Ω), u.1 r ≠ r := by
      by_contra! n
      obtain ⟨u, e⟩ := G.2.2.1 (Y.a ⟨0, by omega⟩)
      rw [show u = 1 from Subtype.ext (AlgEquiv.ext (n u)), map_one] at e
      have a := la (.inl ⟨0, by omega⟩) 1 1
      rw [mul_one, e, show (L _).1 (Y.a _) = _ from lx _ (.inl _)] at a
      simp at a
    let U := (MulAction.stabilizer (X.Ω ≃ₐ[M] X.Ω) r).comap (Ge M).subtype
    have o : IsOpen (U : Set (Ge M)) := (isOpen_stabilizer_algEquiv _ r).preimage continuous_subtype_val
    obtain ⟨N, le, cv, hN⟩ := exists_curve_field_of_open_subgroup G.1 U o
    obtain ⟨_, gn'⟩ := exists_genus_of_curve cv
    obtain ⟨m, m1, m2, m3⟩ := (genusBasicProperties_holds _ N M _ gn').2 (inclusion le) fun e => by
      obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (G.1.2.1 ▸ one_ne_zero : Algebra.trdeg (Qb p) M ≠ 0)).transcendental
      exact notMem_bot_of_transcendental (fun a => ht ((isAlgebraic_algHom_iff _ (inclusion le).injective).1 a)) (e ▸ ⟨t, rfl⟩)
    obtain rfl := genus_unique₂ gn m2
    obtain ⟨Z, k, rfl, G'⟩ := f2_grp hp (by omega) gn'
    have := cv.2.2.2.1
    obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := N) (M' := M) 1 le
    obtain ⟨ψ, cψ, f⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G' (h.comp Γ) (G.2.1.comp c) fun t ht => G.2.2.2.ge (Subgroup.mem_sInf.2 fun V ⟨u1, u2, ⟨_, u3⟩, u4⟩ => Subgroup.mem_sInf.1 ht (V.comap Γ)
      ⟨u1.comap Γ, u2.preimage c, by rw [V.index_comap]; exact exists_eq_pow_of_dvd_prime_pow hq (u3 ▸ V.relIndex_dvd_index_of_normal _), fun W a b s d => u4 W a id _ fun x y => (show s.1 x = (Γ s).1 x from e s x) ▸ d x y⟩)
    have R := H p X.Ω Z.Q Y.Q N M k h (fun x => muE (ψ x)) _ hp G' G nh tw (fun _ _ => mu_mu (map_mul ψ _ _).symm) (fun l => (continuous_metabelianPolynomialFunctions l).comp cψ) (fun l a z => Subtype.ext (funext (G.2.2.1.forall.2 fun v => by
      have := compactSpace_Ge M
      have := U.quotient_finite_of_isOpen o
      obtain ⟨j, j0, -, b⟩ := U.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite v
      obtain ⟨t, ht⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := N) (v ^ j).1.toRingEquiv ((hN _).1 b)
      have d : l.1 (ψ (k t)) = 0 := z _
      rw [f, MonoidHom.comp_apply, show Γ t = v ^ j from Subtype.ext (AlgEquiv.ext fun x => (e t x).symm.trans (ht x)), map_pow] at d
      have := (congrArg Multiplicative.toAdd (map_pow (MonoidHom.mk' (fun x => Multiplicative.ofAdd (l.1 x)) a) (h v) j)).symm.trans d
      exact (smul_eq_zero.1 this).resolve_left j0.ne'))) (fun _ => Iff.rfl) rfl (mu_inv G'.2.2.1 ψ Γ e f)
    obtain ⟨K, ki, ka, -⟩ := mu_co Z
    choose l l1 l2 using fun j => R _ (continuous_metabelianPolynomialFunctions (K j)) (ka j)
    have : LinearIndependent (PadicAlgCl p) fun j i => (l j).1 (Sum.elim Y.a Y.b i) := Fintype.linearIndependent_iff.2 fun a b => Fintype.linearIndependent_iff.1 ki a (Subtype.ext (funext fun q => by
      have := A.additive_ext_generators (proP_su_group Y) Y.sf (f := fun y => ∑ j, a j * (l j).1 y) (f' := 0) (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_metabelianPolynomialFunctions _)) continuous_zero
        (fun x y => by simp only [l1 _ x y, mul_add, Finset.sum_add_distrib]) (by simp) (fun i => (Finset.sum_apply i _ _).symm.trans (congrFun b i)) (ψ q)
      refine (map_sum (muE q) _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this)
      exact congrArg (a j * ·) (l2 j q).symm))
    have := this.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
    refine n ((hN u).2 fun z hz => ?_)
    obtain ⟨y, b⟩ := m3 (by omega) (by omega) ⟨z, hz⟩
    obtain rfl : y.1 = z := congrArg Subtype.val b
    exact u.1.commutes y
  obtain ⟨Z, B, π, fB, ex, cf, -, h1, h2, h3⟩ := placeModelReduction_holds₂ p Y X M h G
  have W := wk_zero_eq_comap_fz fB h1 h2 h3 G.2.2.1 ⊤
  obtain ⟨v, vi, hv⟩ := f2_wt ex cf
  obtain ⟨z, U, hU⟩ := hv ⟨0, by omega⟩
  have n := vi.ne_zero ⟨0, by omega⟩
  generalize v _ = v at z hU n
  have m : v ∈ Z.WeightHomSpan₂ ⊤ ⊤ 0 := Submodule.subset_span ⟨z, U, fun e _ a u _ => ⟨trivial, by rw [pow_zero, one_mul, hU e a]⟩⟩
  have va : ∀ x y, v (x * y) = v x + v y := fun x y => by simpa using (z.2.2.2 x trivial y trivial).2
  have ve : ∀ q, v q = ∑ j, v (Sum.elim Y.a Y.b j) * algebraMap (PadicAlgCl p) ℂ_[p] ((L j).1 q) := A.additive_ext_generators (proP_su_group Y) Y.sf (continuousOn_univ.1 z.2.1)
    (continuous_finsetSum _ fun j _ => continuous_const.mul ((UniformSpace.Completion.continuous_coe _).comp (continuous_metabelianPolynomialFunctions _))) va
    (fun x y => by simp only [la _ x y, map_add, mul_add, Finset.sum_add_distrib]) fun i => by simp [lx, apply_ite, -Fintype.sum_sum_type]
  refine n (funext fun q => (ve q).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _))
  obtain ⟨α, c, bi, e⟩ := mu_tw Y i.swap
  let β := MulEquiv.ofBijective α bi
  obtain ⟨f, ⟨θ, ψ, a, b, d⟩, -⟩ := H p X.Ω Y.Q Y.Q M M h h (fun x => muE (α x)) _ hp G G nh tw (fun _ _ => mu_mu (map_mul α _ _).symm) (fun l => (continuous_metabelianPolynomialFunctions l).comp c)
    (fun l _ o => Subtype.ext (funext (bi.2.forall.2 o))) (fun _ => Iff.rfl) rfl fun m c' a =>
      have a' : ∀ x y, m (β.symm (x * y)) = m (β.symm x) + m (β.symm y) := fun x y => by rw [map_mul, a]
      ⟨⟨_, mu_ad (c'.comp (c.continuous_symm_of_equiv_compact_to_t2 (f := β.toEquiv))) a'⟩, a', fun x => congrArg m (β.symm_apply_apply x)⟩
  have s : v ∘ α ∈ Z.WeightHomSpan₂ ⊤ ⊤ 0 := W.ge (by
    have := add_mem (sum_mem (t := Finset.univ) fun j _ => Submodule.smul_mem _ (v (Sum.elim Y.a Y.b j)) (d _ (la j))) (mu_fz G G θ ψ (fun y o => (a ⟨y, o⟩).symm ▸ (f ⟨y, o⟩).2) b (W.le m))
    refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun y => ?_) this)
    refine (ve (α y)).trans (Eq.trans ?_ (congrArg₂ (fun a b : ℂ_[p] => a + b) (Finset.sum_apply (M := fun _ : (⊤ : Subgroup Y.Q) => ℂ_[p]) y _ _).symm (ve (ψ y)).symm))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = _ * algebraMap (PadicAlgCl p) ℂ_[p] ((L j).1 (α y) - (L j).1 (ψ y)) + _
    rw [map_sub]; ring)
  have w := weightCriterion_cw_holds p Y Z ⊤ (lo_top_of_ex ex) cf
  have := MarkedSurfaceGroups.h1_iso (lo_top_of_ex ex) ⟨⊤, fun e a _ => w.2.2 e a⟩ (symplectic_generators_sumElim Y) _ (sub_mem s m) _ m
  have v1 : v 1 = 0 := by simpa using va 1 1
  have r : (v ∘ α - v) ∘ Sum.elim Y.a Y.b = Pi.single i.swap (v (Sum.elim Y.a Y.b i)) := funext fun j => by
    rw [Function.comp_apply, Pi.sub_apply, Function.comp_apply, e, va, add_sub_cancel_left, Pi.single_apply, apply_ite v, v1, Sum.swap_swap]
  rw [r] at this
  rcases i with i | i <;> simpa [sy, Pi.single_apply] using this
end ProPGrothendieck.HyperbolicCurves
