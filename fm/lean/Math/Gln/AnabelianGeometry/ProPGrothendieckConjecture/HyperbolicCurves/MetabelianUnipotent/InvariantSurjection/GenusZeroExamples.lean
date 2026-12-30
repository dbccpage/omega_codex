import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.InvariantSurjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.UnipotentGroupLaw
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {y : X.Ω} {V : X.ValuationRings}
def prodSubSixConstants (y : X.Ω) : X.Ω := ∏ i : Fin 6, (y - X.c (i : ℕ))
theorem prodSubSixConstants_mem_adjoin (y : X.Ω) : prodSubSixConstants y ∈ (Qb p)⟮y⟯ := prod_mem fun _ _ => sub_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)
theorem sub_const_ne_zero_of_transcendental₃ (h : Transcendental (Qb p) y) (a : Qb p) : y - X.c a ≠ 0 := (transcendental_sub_const_and_ne_zero (transcendental_sub_const_and_ne_zero h a).1 0).2
theorem valuation_sub_const_eq_one_off_punctures (h : Transcendental (Qb p) y) (v : isPlaceOffPunctures (prodSubSixConstants y) V) (i : Fin 6) : V.valuation (y - X.c (i : ℕ)) = 1 := by
  have o : V.valuation (prodSubSixConstants y) = 1 := (valuation_eq_one_iff_mem_and_inv_mem₁₁ (Finset.prod_ne_zero_iff.2 fun _ _ => sub_const_ne_zero_of_transcendental₃ h _)).2 ⟨v.2 _ (.inl rfl), v.2 _ (.inr (.inl rfl))⟩
  have c : ∀ a, X.c a ∈ V := fun a => v.1.2 _ (isAlgebraic_algebraMap a)
  have m : y ∈ V := by
    by_contra n
    have l : 1 < V.valuation y := not_le.1 fun o => n ((V.valuation_le_one_iff _).1 o)
    rw [prodSubSixConstants, map_prod, Finset.prod_congr rfl fun (j : Fin 6) _ => V.valuation.map_sub_eq_of_lt_left (((V.valuation_le_one_iff _).2 (c (j : ℕ))).trans_lt l), Finset.prod_const,
      pow_eq_one_iff_left (by simp)] at o
    exact l.ne' o
  rw [prodSubSixConstants, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul] at o
  exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (sub_mem m (c _))) ((V.valuation_le_one_iff _).2 (prod_mem fun _ _ => sub_mem m (c _))) o.ge
theorem exists_linearIndependent_kummer_classes {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] {k : Ge (Qb p)⟮y⟯ →* Q} (h : Transcendental (Qb p) y) (G : IsProPCurveGroup p (puncturePlaces _ (prodSubSixConstants y)) k) :
    ∃ L : Fin 6 → MetabelianPolynomialFunctions (PadicAlgCl p) Q, LinearIndependent (PadicAlgCl p) L ∧ (∀ i, Ad' (L i)) ∧
      ∀ (i : Fin 6) a b, (L i).1 (k a) = (L i).1 (k b) → ∀ m r, r ^ p ^ m = y - X.c (i : ℕ) → b.1 r = a.1 r := by
  have := isAlgebraic_adjoin_transcendental h
  have := charZero_ambientField (X := X)
  obtain ⟨T, -⟩ := MarkedLine.kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p _ X.Ω _ _ _ rfl (transcendental_adjoinSimple_gen h) ep_rootsOfUnity
  choose l l1 l2 l3 using fun i : Fin 6 => T (y - X.c (i : ℕ)) (sub_const_ne_zero_of_transcendental₃ h _) fun s => s.1.commutes ⟨_, sub_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)⟩
  choose c c1 c2 using fun i => exists_lift_of_maxProPUnramifiedKernel_le_ker G (l i) (l1 i) (maxProPUnramifiedKernel_le_ker_of_inertia_trivial _ (l1 i) fun V v o => l3 i V v (valuation_sub_const_eq_one_off_punctures h ((comap_notMem_iff_isPlaceOffPunctures (prodSubSixConstants_mem_adjoin y) v).1 o) i))
  choose W s w1 w2 w3 w4 using fun i : Fin 6 => exists_inertia_map_root_eq_zeta_mul h (i : ℕ)
  have a : ∀ j x y, algebraMap ℚ_[p] (PadicAlgCl p) (c j (x * y)).toAdd = algebraMap ℚ_[p] _ (c j x).toAdd + algebraMap ℚ_[p] _ (c j y).toAdd := fun j x y => by
    rw [map_mul, toAdd_mul, PadicInt.coe_add, map_add]
  obtain ⟨L, e, f⟩ : ∃ L : Fin 6 → MetabelianPolynomialFunctions (PadicAlgCl p) Q, (∀ j, Ad' (L j)) ∧ ∀ j u, (L j).1 (k u) = algebraMap ℚ_[p] _ (l j u).toAdd :=
    ⟨fun j => ⟨_, mu_ad ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp (continuous_toAdd.comp (c1 j)))) (a j)⟩, a, fun j u => by rw [← c2]; rfl⟩
  refine ⟨L, Fintype.linearIndependent_iff.2 fun g o i => ?_, e, fun i a b o m r z => ?_⟩
  · have := congrArg (muE (k (s i))) o
    rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ n => ?_) (by simp), map_smul, show muE _ (L i) = _ from f i _,
      ← (l2 i (s i) 1).1 fun m r e => (w4 i m r e).trans (by rw [((rootsOfUnity_holds p X.Ω).2 _ ep_rootsOfUnity).1])] at this
    · simpa using this
    have d : ((i : ℕ) : Qb p) - (j : ℕ) ≠ 0 := sub_ne_zero.2 fun o => n (Fin.ext (Nat.cast_injective o)).symm
    have u := (valuation_eq_one_iff_mem_and_inv_mem₁₁ (V := W i) ((map_ne_zero X.c).2 d)).2 ⟨(w1 i).2 _ (isAlgebraic_algebraMap _), (w1 i).2 _ (isAlgebraic_algebraMap _).inv⟩
    rw [map_smul, show muE _ (L j) = _ from f j _, l3 j _ (w1 i) ?_ _ (w3 i)]
    · simp
    rw [← u, ← (W i).valuation.map_add_eq_of_lt_left ((w2 i).trans_eq u.symm), map_sub X.c]
    congr 1; ring
  rw [f, f] at o
  rw [(l2 i a _).2 rfl m r z, (l2 i b _).2 rfl m r z, Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective o)]
section
variable (h : Transcendental (Qb p) y) (g g' : X.Au) (hg : ∀ c k, c ^ p ^ k = 1 → g (X.c c) = X.c (c ^ 2)) (hg' : ∀ c, g' (X.c c) = X.c c)
  (H : ∀ u : Ge (Qb p)⟮y⟯, ∃ a b : Ge (Qb p)⟮y⟯, (∀ x, u.1 (g x) = g (a.1 x)) ∧ (∀ x, u.1 (g' x) = g' (b.1 x)) ∧ ∀ (i : Fin 6) m r, r ^ p ^ m = y - X.c (i : ℕ) → b.1 r = a.1 r)
include hg hg' H
theorem isAlgebraic_map_sub_const_sq_div (i : Fin 6) : IsAlgebraic (Qb p) (g' (y - X.c (i : ℕ)) ^ 2 / g (y - X.c (i : ℕ))) := isAlgebraic_of_forall_exists_fixed_root (y := y) fun u k => by
  obtain ⟨a, b, a1, b1, n⟩ := H u
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq (y - X.c (i : ℕ)) (NeZero.pos (p ^ k))
  obtain ⟨c, c1, c2⟩ := exists_rootOfUnity_mul_of_map_pow_eq a (a.1.commutes ⟨r ^ p ^ k, e ▸ sub_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)⟩)
  have c0 : X.c c ≠ 0 := (map_ne_zero _).2 fun z => by simp [z, NeZero.ne p] at c1
  refine ⟨g' r ^ 2 / g r, by rw [← e, div_pow, map_pow, map_pow, pow_right_comm], ?_⟩
  rw [map_div₀, map_pow, a1, b1, n i k r e, c2, map_mul, map_mul, hg c k c1, hg', map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ c0)]
include h
open Polynomial in
theorem twist_apply_coordinate_ne : g y ≠ y := fun gt => by
  obtain ⟨c, hc⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (isAlgebraic_map_sub_const_sq_div g g' hg hg' H 0)
  obtain ⟨d, hd⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (isAlgebraic_map_sub_const_sq_div g g' hg hg' H 1)
  have k : Transcendental (Qb p) (g' y) := fun a => by
    obtain ⟨e, o⟩ := isAlgebraic_Qb_iff_mem_Cs.1 a
    exact h (isAlgebraic_Qb_iff_mem_Cs.2 ⟨e, g'.injective ((hg' e).trans o)⟩)
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, map_zero, map_one, sub_zero, map_sub, gt] at hc hd
  rw [eq_div_iff (transcendental_sub_const_and_ne_zero h 0).2] at hc
  rw [eq_div_iff (transcendental_sub_const_and_ne_zero (transcendental_sub_one h) 0).2] at hd
  have d0 : d ≠ 0 := fun z => pow_ne_zero 2 (transcendental_sub_const_and_ne_zero (transcendental_sub_one k) 0).2 (by rw [← hd, z, map_zero, zero_mul])
  have P : C c * (Polynomial.X - 1) ^ 2 - C d * (Polynomial.X ^ 2 - C c) = 0 := by_contra fun n => k ⟨_, n, by
    simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, map_one, ← hc, ← hd]
    show X.c c * _ - X.c d * (_ - X.c c) = 0
    ring⟩
  have E := fun a => congrArg (eval a) P
  simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at E
  obtain rfl : 1 = c := by simpa [d0, sub_eq_zero] using E 1
  have := E (-1)
  norm_num at this
end
theorem puncturedLineExamples_holds : PuncturedLineExamples₃ := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, y, hy⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  have := isAlgebraic_adjoin_transcendental hy
  have := charZero_ambientField (X := X)
  obtain ⟨Q, _, _, _, _, k, G⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces hy (prodSubSixConstants y))
  obtain ⟨L, li, la, lk⟩ := exists_linearIndependent_kummer_classes hy G
  refine ⟨fun H => H p X.Ω Q Q _ _ _ _ k k muE _ hp G G ⟨y, rfl⟩ ⟨L, li, la⟩ (fun _ _ => mu_mu rfl) continuous_metabelianPolynomialFunctions (fun l _ o => Subtype.ext (funext o))
    (fun m c a => ⟨⟨m, mu_ad c a⟩, a, fun _ => rfl⟩) (fun _ => Iff.rfl) rfl (mu_inv G.2.2.1 (.id _) id (fun _ _ => rfl) fun _ => rfl), fun H => ?_⟩
  have u2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.2 (by exact_mod_cast PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hq Nat.prime_two).2 hp))
  obtain ⟨σ, hσ⟩ := padicCyclotomicChar_surjective X u2.unit
  obtain ⟨g, gt, rfl⟩ := exists_apply_eq_self_and_res_eq hy σ
  have A : ∀ g : X.Au, g y = y → ∃ (φ : Q →* Q) (Γ : Ge (Qb p)⟮y⟯ →* Ge (Qb p)⟮y⟯), Continuous φ ∧ (∀ u, φ (k u) = k (Γ u)) ∧ ∀ u x, u.1 (g x) = g ((Γ u).1 x) := fun g gt => by
    obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g (aut_mem_adjoin_of_fixes_generator g gt)
    obtain ⟨φ, c', e'⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G (k.comp Γ) (G.2.1.comp c) fun n o => G.2.2.2.ge (map_mem_maxProPUnramifiedKernel_puncturePlaces (prodSubSixConstants_mem_adjoin y) (prodSubSixConstants_mem_adjoin y) g (by simp [prodSubSixConstants, gt]) Γ c e o)
    exact ⟨φ, Γ, c', e', e⟩
  obtain ⟨α, Γ, c, e, f⟩ := A g gt
  obtain ⟨β, Δ, c', e', f'⟩ := A g⁻¹ (g.symm_apply_eq.2 gt.symm)
  have ab : ∀ x, α (β x) = x := G.2.2.1.forall.2 fun u => by
    rw [e', e]
    exact congrArg k (Subtype.ext (AlgEquiv.ext fun x => g.injective ((f ..).symm.trans (g.symm_apply_eq.1 ((f' ..).symm.trans (congrArg u.1 (g.symm_apply_apply x)))))))
  have ba : ∀ x, β (α x) = x := G.2.2.1.forall.2 fun u => by
    rw [e, e']
    exact congrArg k (Subtype.ext (AlgEquiv.ext fun x => (g.symm_apply_eq.1 (f' ..).symm).trans ((f ..).symm.trans (congrArg u.1 (g.apply_symm_apply x)))))
  obtain ⟨j, ⟨θ, ψ, a, b, d⟩, -⟩ := H p X.Ω Q Q _ _ _ _ k k (fun x => muE (α x)) _ hp G G ⟨y, rfl⟩ ⟨L, li, la⟩ (fun _ _ => mu_mu (map_mul α _ _).symm) (fun l => (continuous_metabelianPolynomialFunctions l).comp c)
    (fun l _ o => Subtype.ext (funext fun x => (congrArg l.1 (ab x).symm).trans (o _))) (fun m c a =>
      have a' : ∀ x y, m (β (x * y)) = m (β x) + m (β y) := fun x y => by rw [map_mul, a]
      ⟨⟨_, mu_ad (c.comp c') a'⟩, a', fun x => congrArg m (ba x)⟩) (fun _ => Iff.rfl) rfl
  obtain ⟨Λ, -, n⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := (Qb p)⟮y⟯) (θ.restrictScalars ℚ_[p]) fun x o => (a ⟨x, o⟩).symm ▸ (j ⟨x, o⟩).2
  refine twist_apply_coordinate_ne hy g (θ.restrictScalars ℚ_[p]) (fun a j o => ?_) θ.commutes (fun u => ⟨_, _, f u, n u, fun i => lk i _ _ ?_⟩) gt
  · rw [← c_res_eq_apply_c, padicCyclotomicChar_bar j a o, hσ, u2.unit_spec, ← Nat.cast_two, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ o]
  rw [← e, ← b u _ (n u)]
  exact d _ (la i) _
end ProPGrothendieck.HyperbolicCurves
