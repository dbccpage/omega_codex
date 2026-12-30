import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.SpecialDivisorBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.BasePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem exists_openSubgroup_five_le_index_sq_notMem {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) : ∃ (N : OpenSubgroup Y.Q) (d : Y.Q), 5 ≤ N.toSubgroup.index ∧ d ∉ N ∧ d * d ∉ N := by
  have p3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; have := Y.odd; omega
  have p9 : 9 ≤ p ^ 2 := by nlinarith
  have : NeZero (p ^ 2) := ⟨by omega⟩
  obtain ⟨t, ⟨h1, h2, -⟩, -⟩ := Y.sf.2.2 (Multiplicative (ZMod (p ^ 2))) (IsPGroup.of_card (n := 2) (by simp)) (fun _ => Multiplicative.ofAdd 1) (fun _ => 1) (by simp [ProPGrothendieck.rel])
  obtain ⟨d, hd⟩ : ∃ d, ∀ n : ℕ, t (d ^ n) = .ofAdd (n : ZMod (p ^ 2)) := ⟨Y.a ⟨0, by have := Y.sf.1; omega⟩, fun n => by
    rw [map_pow, show t (Y.a _) = _ from congrFun h2 _, ← ofAdd_nsmul, nsmul_one]⟩
  have z : ∀ n : ℕ, n ≠ 0 → n ≤ 2 → d ^ n ∉ t.ker := fun n a b e => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 (show (n : ZMod (p ^ 2)) = 0 from (hd n).symm.trans e))
    omega
  refine ⟨⟨t.ker, h1.isOpen_fiber 1⟩, d, ?_, fun e => z 1 (by omega) (by omega) (by rwa [pow_one]), fun e => z 2 (by omega) le_rfl (by rwa [pow_two d])⟩
  show 5 ≤ t.ker.index
  rw [Subgroup.index_ker, t.range_eq_top.2 fun a => ⟨_, (hd a.toAdd.val).trans (by simp)⟩]
  simp
  omega
theorem cocycle_sum_mul {p : ℕ} [Fact p.Prime] {Q ι : Type} [Group Q] [TopologicalSpace Q] [Fintype ι] {O : Subgroup Q} {l : ι → Q → ℂ_[p]} (h : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l i)) (c : ι → ℂ_[p]) :
    NodalCurveWithGroup.IsCharacterCocyclePair O 1 fun u => ∑ i, c i * l i u := ⟨continuousOn_const, continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h i).2.1, rfl, fun a m b m' =>
  ⟨by simp, by simp [fun i => ((h i).2.2.2 a m b m').2, mul_add, Finset.sum_add_distrib]⟩⟩
theorem exists_minimal_support_linear_relation {k E : Type} [Field k] [AddCommGroup E] [Module k E] {m : ℕ} (φ : Fin m → E →ₗ[k] k) (j : Fin m) (i : Fin 3 → Fin m) (n : j ∉ Set.range i)
    (h : ∀ b, (∀ l, φ (i l) b = 0) → φ j b = 0) : ∃ (c : Fin m → k) (T : Finset (Fin m)) (o : Fin m), (∀ b, ∑ l, c l * φ l b = 0) ∧ T.card ≤ 3 ∧ o ∉ T ∧ (∀ l, c l ≠ 0 ↔ l = o ∨ l ∈ T) ∧
      ∀ c' : Fin m → k, (∀ b, ∑ l, c' l * φ l b = 0) → (∀ l, c' l ≠ 0 → l ∈ T) → c' = 0 := by
  classical
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (mem_span_of_iInf_ker_le_ker (L := φ ∘ i) (K := φ j) fun b m => h b (by simpa using m))
  obtain ⟨S, ⟨c, c1, c2, ⟨o, c3⟩, c4⟩, mn⟩ := exists_minimal_of_wellFoundedLT (fun S : Finset (Fin m) => ∃ c : Fin m → k, (∀ b, ∑ l, c l * φ l b = 0) ∧ S.card ≤ 4 ∧ S.Nonempty ∧ ∀ l, c l ≠ 0 ↔ l ∈ S) (by
    obtain ⟨c, hc⟩ : ∃ c : Fin m → k, ∀ l, c l = (if j = l then 1 else 0) - ∑ r, if i r = l then a r else 0 := ⟨_, fun _ => rfl⟩
    refine ⟨Finset.univ.filter (c · ≠ 0), c, fun b => ?_, (Finset.card_le_card (t := insert j (Finset.univ.image i)) fun l m => by_contra fun o => ?_).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))), ⟨j, ?_⟩, by simp⟩
    · simp only [hc, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [← ha]
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at o
      simp [hc, o.2, Ne.symm o.1] at m
    · simp [hc, fun r => show i r ≠ j from fun e => n ⟨r, e⟩])
  refine ⟨c, S.erase o, o, c1, by rw [Finset.card_erase_of_mem c3]; omega, by simp, fun l => by rw [c4]; grind, fun c' a b => by_contra fun z => ?_⟩
  have s : Finset.univ.filter (c' · ≠ 0) ⊆ S.erase o := fun l m => b l (by simpa using m)
  have s' := s.trans (Finset.erase_subset _ _)
  simpa using s (mn ⟨c', a, (Finset.card_le_card s').trans c2, by simpa [Finset.filter_nonempty_iff, funext_iff] using z, by simp⟩ s' c3)
theorem fourZerosIndependent_of_layer_properties (hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) : FourZerosIndependent := by
  classical
  intro p _ X Y S A tg nc
  have hp := Y.odd
  obtain ⟨N, d, i5, n1, n2⟩ := exists_openSubgroup_five_le_index_sq_notMem Y
  refine ⟨N, fun O le h x sy ch => ?_⟩
  have on := (hB.2.2.2.2.2.2.1 p X hp Y.Q A tg).1
  have mp := co_mp A.mp ⟨O, sy.1⟩ (q := id) continuousOn_id fun _ _ _ _ => rfl
  have zc := fun l => affine_matrix_cocycle_comp_openSubgroup A.mp ⟨O, sy.1⟩ (ψ := 1) (c := l)
  have ht := A.mp.rc.1
  obtain ⟨-, L, ⟨F, hF⟩, e, hL, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 A.t _ ht (re_le mp.rc mp.ft) (homomorphismSpace_gm_of_rc mp.rc)
  have hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O := fun s => e ▸ Iff.rfl
  replace hL : (L : Set X.Ω) = A.LayerFunctionSet O := hL
  rw [← e] at mp zc
  have st : ∀ {W : X.ValuationRings} {s}, IsPlaceTrivialOnConstants ℚ_[p] W → s ∈ A.J → s • W = W → A.π s = 1 := fun v a b => by_contra fun c => nc _ ⟨v, _, a, b, c⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  obtain ⟨γ, gn⟩ := have := isAlgebraic_adjoin_transcendental ht; exists_genus_of_adjoin_finset _ ht F L hF (hτ ▸ τ.2)
  have g6 : 6 ≤ γ := by
    obtain ⟨n, V, s, y, rp, cg, -, -, pg⟩ := inertia_presentation_of_base padicSimpson_w0 curveGroupComparison_holds p X hp A.t A.B L γ (hτ ▸ τ.2) A.mp.ne gn mp.rc
    choose l l1 l2 using fun i => ((hB.1 p Y S O h x sy ch).2.2 1 (Pi.single i 1) ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩).2 (by simp [SeriesGrowthTranscendence.sy])
    have li : LinearIndependent ℂ_[p] fun i => l i ∘ A.π ∘ y := Fintype.linearIndependent_iff.2 fun c hc j => by
      have z := cocycle_sum_mul l1 c
      obtain ⟨w, hw, -⟩ := sy.2
      obtain ⟨a, a1, a2⟩ := on (x j)
      have b := (pg _ (zc _ z)).2.1 a ((hJ a).2 ⟨a1, by rw [a2, hw]; exact (w j).2⟩)
      have c1 := (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
      rw [mul_one, Pi.one_apply, one_mul, left_eq_add] at c1
      rw [show (_ ∘ A.π) ∘ y = 0 from funext fun i => by simpa using congrFun hc i, show (_ ∘ A.π) ∘ s = 0 from funext fun i => by
        simpa [st (pl_of_pm_homomorphismSpace (rp.1 i).choose_spec.choose_spec) ((hJ _).1 (cg i).1).1 (cg i).2.1] using c1] at b
      simpa [a2, fun i => show l i (x j) = _ from congrFun (l2 i).1 j, Pi.single_apply, -Fintype.sum_sum_type] using b
    have a := li.fintype_card_le_finrank
    have b := ((systemsCocyclesSecondHomology_holds p Y O).2 h x sy).1
    have := O.quotient_finite_of_isOpen sy.1
    have := O.finiteIndex_of_finite_quotient
    have c := Nat.mul_le_mul (i5.trans (Subgroup.index_antitone le)) (show 1 ≤ Y.g - 1 by have := Y.sf.1; omega)
    simp at a
    omega
  have := isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ ht
  have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have nh : ¬ IsHyperelliptic₂ (Qb p) L := by
    have kp : ∀ s ∈ A.J, ∀ z : L, s z.1 ∈ L := fun s m z => hL.ge fun g k => by
      have : s⁻¹ * g * s ∈ A.LayerAutomorphismSet O := ⟨mul_mem (mul_mem (inv_mem m) k.1) m, by
        rw [A.mp.mul _ (mul_mem (inv_mem m) k.1) _ m, A.mp.mul _ (inv_mem m) _ k.1, co_inv A.mp m]
        simpa using (ch (MulAut.conj (A.π s)⁻¹) (by show Continuous fun u => (A.π s)⁻¹ * u * (A.π s)⁻¹⁻¹; fun_prop) _).2 k.2⟩
      exact s.symm_apply_eq.1 (hL.le z.2 _ this)
    have fr : ∀ s (m : s ∈ A.J), A.π s ∉ N → ∀ P : Place (Qb p) L, ¬ ∀ z, z ∈ P.1 ↔ ⟨_, kp s m z⟩ ∈ P.1 := fun s m n P k => by
      obtain ⟨W, w⟩ := exists_valuationSubring_extension (algebraMap L X.Ω) P.1
      obtain ⟨g, g1, g2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := L) W (s⁻¹ • W)).1 (SetLike.ext fun z => mem_smul_valuationSubring_iff_inv_apply_mem.trans (by rw [← w] at k; exact (k z).symm))
      have := st ((pl_iff_exists_place_comap_eq₂ W).2 ⟨P, w⟩) (mul_mem m ((hJ g).1 g1).1) (by rw [mul_smul, g2, smul_inv_smul])
      rw [A.mp.mul _ m _ ((hJ g).1 g1).1] at this
      exact n (le (eq_inv_of_mul_eq_one_left this ▸ inv_mem ((hJ g).1 g1).2))
    obtain ⟨s, m, rfl⟩ := on d
    let σ : L ≃ₐ[Qb p] L :=
      { toFun := fun z => ⟨_, kp s m z⟩
        invFun := fun z => ⟨_, kp _ (inv_mem m) z⟩
        left_inv := fun z => Subtype.ext (s.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (s.apply_symm_apply z.1)
        map_mul' := fun y z => Subtype.ext (map_mul s y.1 z.1)
        map_add' := fun y z => Subtype.ext (map_add s y.1 z.1)
        commutes' := fun c => Subtype.ext (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 m) c) }
    exact (canonical_map_birational_or_hyperelliptic (by omega)).2.1 (SurfaceActionLimitTower.C.can_eq_top_of_no_fixed_place σ (by omega) (fr s m n1) (fr (s * s) (mul_mem m m) (A.mp.mul _ m _ m ▸ n2)))
  have := exists_place (k := Qb p) (F := L)
  choose! pl hpl using fun W : X.ValuationRings => (pl_iff_exists_place_comap_eq₂ (L := L) W).1
  have ur : ∀ W : A.P, formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W => basePoints_aux (hpl _ W.2.1) hp (hτ ▸ mp.rc) (by rw [hτ]; exact W.2)
  have dv : ∀ ω : L, ω ≠ 0 → ∃ f : L, f ≠ 0 ∧ ∀ R : Place (Qb p) L, formOrder₂ R ω = ord R f + formOrder₂ R (dx (Qb p) L τ) := fun ω o =>
    ⟨ω / _, div_ne_zero o hd, fun R => by rw [← ordw_mul_eq_ord_add_ordw R (div_ne_zero o hd) hd, div_mul_cancel₀ _ hd]⟩
  have lw : ∀ f : L, f ≠ 0 → (∀ R : Place (Qb p) L, 0 ≤ ord R f + formOrder₂ R (dx (Qb p) L τ)) → A.Lw O f := fun f f0 m => by
    refine ⟨hL.le f.2, fun W => (i4_mem (hpl _ W.2.1) f).2 (by have := m (pl W); have := ur W; omega), fun W w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have a := m (pl W)
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 f0]
    exact ⟨by omega, .inr (.inr (by omega))⟩
  have zr : ∀ (W : A.P) {f : L}, f ≠ 0 → 0 ≤ ord (pl W) f → (X.ev W f = 0 ↔ 1 ≤ ord (pl W) f) := fun W f f0 o => by
    rw [ev_eq_zero_iff_valuation_lt_one W.2.1 ((i4_mem (hpl _ W.2.1) _).2 o), i4_lt (hpl _ W.2.1), or_iff_right f0]
  have bs : ∀ W, ∃ f : L, f ≠ 0 ∧ A.Lw O f ∧ ord (pl W) f + formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W => by
    obtain ⟨ω, o, a, b⟩ := exists_regular_differential_ord_eq_zero (by omega) (pl W)
    obtain ⟨f, f0, e⟩ := dv ω o
    exact ⟨f, f0, lw f f0 fun R => e R ▸ a R, e _ ▸ b⟩
  obtain ⟨D, dt⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  have z2 : ∀ (W : A.P) {f : L}, 1 ≤ ord (pl W) f → (X.ev W (D f) = 0 ↔ 2 ≤ ord (pl W) f) := fun W f o => by
    obtain ⟨c, hc⟩ := SurfaceActionLimitTower.C.exists_derivation_algebraMap_eq_dx_mul (F := L) D
    obtain ⟨a, b⟩ := ordw_dx_eq_ord_sub_one (pl W) (f := f) (by omega)
    have q := ordw_mul_eq_ord_add_ordw (pl W) (div_ne_zero a hd) hd
    rw [div_mul_cancel₀ _ hd, ur, b] at q
    have c1 : (dx (Qb p) L τ).1 * c = 1 := (hc τ).symm.trans ((congrArg D hτ).trans dt)
    rw [show D f.1 = (dx (Qb p) L f / dx (Qb p) L τ).1 from (hc f).trans (by rw [eq_inv_of_mul_eq_one_right c1, IntermediateField.coe_div, div_eq_mul_inv]; rfl), zr W (div_ne_zero a hd) (by omega)]
    omega
  intro n G T S hS sp
  obtain ⟨a, m, V, li, zs, vs, u, u0, rel⟩ := derived_relation_at_zeros_of_generic_form hp A sy.1 dt (fun W => by
    obtain ⟨f, f0, l, h2⟩ := bs W
    refine ⟨f, l, fun w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have b := ord_mul (pl W) u0 f0
    rw [← IntermediateField.coe_mul]
    refine .inr ⟨nc W, hL.le (u * f).2, (i4_lt (hpl _ v) _).2 (.inr (by omega)), fun z m l => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z' : L, z'.1 = z := ⟨⟨z, hL.ge m⟩, rfl⟩
    rcases eq_or_ne z 0 with rfl | z0
    · simp
    have := ((i4_lt (hpl _ v) _).1 l).resolve_left z0
    rw [i4_le (hpl _ v) z0 (mul_ne_zero u0 f0)]
    omega) (fun W => by
    obtain ⟨f, f0, l, h2⟩ := bs W
    rw [ur] at h2
    exact ⟨f, l, fun e => by have := (zr W f0 (by omega)).1 e; omega⟩) n G T S hS sp
  refine ⟨a, m, V, li, zs, vs, fun j i ji => by_contra fun no => ?_⟩
  have lb : ∀ b : Fin n → Qb p, A.Lw O (∑ i, b i • G i) := fun b => (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, rfl⟩)
  have eb : ∀ l b, Fintype.linearCombination (Qb p) (fun i => X.ev (V l) (G i)) b = X.ev (V l) (∑ i, b i • G i) := fun l b =>
    (sum_smul_mem_and_eval_sum (V l).2.1 b fun i => ((sp _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 _).2.symm
  obtain ⟨c, R, o, c1, c2, c3, c4, c5⟩ := exists_minimal_support_linear_relation (fun l => Fintype.linearCombination (Qb p) fun i => X.ev (V l) (G i)) j i ji fun b k => by_contra fun e =>
    no ⟨_, lb b, eb j b ▸ e, fun l => eb _ b ▸ k l⟩
  simp only [eb] at c1 c5
  replace c1 : ∀ H, A.Lw O H → ∑ l, c l * X.ev (V l) H = 0 := fun H k => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 k)
    exact c1 b
  refine not_eq_case_special_divisor_bound nh g6 (R.image fun l => pl (V l)) (pl (V o)) (fun k => ?_) (Finset.card_image_le.trans c2) fun ω ω0 r1 r2 => ?_
  · obtain ⟨l, k, e⟩ := Finset.mem_image.1 k
    obtain ⟨s, s1, s2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := L) (V o) (V l)).1 (by rw [hpl _ (V l).2.1, hpl _ (V o).2.1, e])
    exact c3 (zs.2.1 o l ⟨s, (hJ s).1 s1, s2⟩ ▸ k)
  obtain ⟨f, f0, e⟩ := dv ω ω0
  simp only [Finset.forall_mem_image, e, ur, add_zero] at r1 r2 ⊢
  have l := lw f f0 r1
  have r0 : ∀ W : A.P, 0 ≤ ord (pl W) f := fun W => by have := r1 (pl W); rwa [ur, add_zero] at this
  have q := c1 f l
  rw [Finset.sum_eq_single o (fun b _ k => by
    by_cases c0 : c b = 0
    · rw [c0, zero_mul]
    · rw [(zr _ f0 (r0 _)).2 (r2 (((c4 b).1 c0).resolve_left k)), mul_zero]) (by simp), mul_eq_zero, or_iff_right ((c4 o).2 (.inl rfl))] at q
  have q1 := (zr _ f0 (r0 _)).1 q
  refine ⟨q1, fun q2 b k => ?_⟩
  have := congrFun (c5 _ (fun b => rel c c1 f l (fun b k => ((c4 b).1 k).elim (· ▸ q) fun k => (zr _ f0 (r0 _)).2 (r2 k)) _ (lb b)) fun b k =>
    ((c4 b).1 (left_ne_zero_of_mul (left_ne_zero_of_mul k))).resolve_left fun e => k (by rw [e, (z2 _ q1).2 q2, mul_zero, zero_mul])) b
  exact (z2 _ (r2 k)).1 (by simpa [u0, (c4 b).2 (.inr k)] using this)
end ProPGrothendieck.HyperbolicCurves
