import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.RationalApproximation

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology Classical
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t w w' : X.Ω} {B : Set (Qb p)} {k : AnnulusChart X} {a : Qb p} {η δ : ℝ}
theorem norm_ev_mul_trace_sub_sum_cocycle_le (ev : PlaceValuesAndConjugacy) (km : KummerCocyclesFixedFields) (cg : InertiaGeneration) (hp : p ≠ 2) (M : CompletedChartRing k) {L : IntermediateField (Qb p) X.Ω} (tL : t ∈ L) (ht : Transcendental (Qb p) t) (gm : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup L))
    (le : X.PointwiseFixingSubgroup L ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (ne : IsNearestPoint t B k a) (y : k.Y0 ⊆ X.PP t Bᶜ) {ι : Type} [Fintype ι] {r : ι → X.Au} (h : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (X.PointwiseFixingSubgroup L) r) {θ : M.A}
    {c : X.Au → ℂ_[p]} (d : 0 ≤ δ) (h2 : ∀ s : k.G, s.1 ∈ X.PointwiseFixingSubgroup L → ‖s • θ - θ‖ ≤ δ) (h3 : ∀ (W : k.Y) (r : ℕ → X.Ω) w', IsParameterWithDlog t B W (r 0) w' → (∀ m, r (m + 1) ^ p = r m) →
      ∀ s ∈ X.PointwiseFixingSubgroup L, ∀ x, s • W.1 = W.1 → X.Km r s x → c s = zC p x * X.ev W (w' / (t - X.c a)) * M.e W θ) {n : ℕ} {V : Fin n → X.ValuationRings} {s : Fin n → X.Au} (hs : ∀ i, IsCanonicalInertiaGenerator X L (V i) (s i))
    (hV : ∀ W w w', IsParameterWithDlog t B W w w' → ∃! i, ∃ g ∈ X.PointwiseFixingSubgroup L, g • V i = W) (W : k.Y) (pm : IsParameterWithDlog t B W w w') (U : ι → k.Y) (hU : ∀ q, (U q).1 = (r q)⁻¹ • W.1) :
    ‖X.ev W (w' / (t - X.c a)) * ∑ q, M.e (U q) θ - ∑ i with V i ∈ X.PP w {0}, c (s i)‖ ≤ δ := by
  obtain ⟨hw, v, -, q, -, wm, -, pg⟩ := transcendental_and_mem_adjoin_and_pm_smul ht pm
  have q' := fixer_insert_eq_of_affine_or_inverse_parameter ht k ⟨a, ne.2.1⟩
  have kG : ∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), g ∈ k.G ∧ g ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := fun g m => mem_fx_insert_tau_iff.1 (q' ▸ m)
  obtain ⟨sg, sn⟩ := div_sub_mem_and_norm_ev_le_one ht ne y W.2 pm
  choose I hI uI using fun q => hV _ w w' (pg _ (inv_mem (h.1 q)))
  choose g gJ hg using fun q => hI q
  have eV : ∀ q, V (I q) = (r q * g q)⁻¹ • W.1 := fun q => by rw [mul_inv_rev, mul_smul, ← hg, inv_smul_smul]
  have mG : ∀ q, (r q * g q)⁻¹ ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := fun q => inv_mem (mul_mem (h.1 q) (le (gJ q)))
  have mY : ∀ q, V (I q) ∈ k.Y := fun q => eV q ▸ smul_mem_Y_of_mem_G (kG _ (mG q)).1 W.2
  have e1 : ∑ i with V i ∈ X.PP w {0}, c (s i) = ∑ q, X.ev W (w' / (t - X.c a)) * M.e ⟨_, mY q⟩ θ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := .univ) (t := {i | V i ∈ X.PP w {0}}) (g := I) fun j _ => Finset.mem_filter.2 ⟨by simp, eV j ▸ smul_mem_PP_of_mem_Fx_insert_Cs (q ▸ mG j) v⟩]
    refine Finset.sum_congr rfl fun i m => ?_
    obtain ⟨u, uG, hu⟩ := (((ev p X hp).2 w hw).2.1 0).2 _ v _ (Finset.mem_filter.1 m).2
    rw [q] at uG
    have iY : V i ∈ k.Y := hu ▸ smul_mem_Y_of_mem_G (kG _ uG).1 W.2
    have ip : IsParameterWithDlog t B (V i) w w' := hu ▸ pg _ uG
    obtain ⟨e, k1, k2⟩ := exists_kummer_ramification_relIndex cg hp tL ht gm ip
    obtain ⟨ρ, rfl, rt⟩ := (km p X hp).1 w
    have := ev_smul_apply_of_fixes_c v.1 (mem_Fx_insert_Cs_iff.1 uG).2 sg
    rw [hu, apply_eq_self_of_mem_adjoin (f := w' / (t - X.c a)) uG (div_mem wm (sub_mem (mem_adjoin_simple_self _ t) (IntermediateField.algebraMap_mem _ a)))] at this
    rw [h3 ⟨_, iY⟩ ρ w' ip rt _ (hs i).1 _ (hs i).2.1 (k1 _ ρ (hs i) rfl rt), this, map_natCast, mul_assoc, ← nsmul_eq_mul]
    rw [Finset.sum_congr rfl (g := fun _ => X.ev W (w' / (t - X.c a)) * M.e ⟨_, iY⟩ θ) fun j m => by simp only [(Finset.mem_filter.1 m).2], Finset.sum_const,
      ← k2, ← card_reps_orbit_eq_relIndex_stabilizer (h.left uG) le, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    refine Finset.filter_congr fun j _ => ?_
    rw [mul_inv_rev, mul_smul, inv_smul_eq_iff.2 hu.symm]
    exact ⟨fun e => (uI j i e).symm, fun e => e ▸ hI j⟩
  rw [e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d fun j _ => ?_
  rw [← mul_sub, norm_mul, PadicComplex.norm_extends, ← e_smul_eq_of_mem_fx_Cs M (s := ⟨g j, (kG _ (le (gJ j))).1⟩) (kG _ (le (gJ j))).2 ⟨_, mY j⟩ (U j) ((hU j).trans (hg j).symm), ← map_sub]
  exact (mul_le_of_le_one_left (norm_nonneg _) sn).trans ((norm_e_le_norm M _ _).trans (norm_sub_rev θ _ ▸ h2 _ (gJ j)))
theorem eventually_norm_ev_mul_sub_ev_mul_le (ht : Transcendental (Qb p) t) (ne : IsNearestPoint t B k a) (y : k.Y0 ⊆ X.PP t Bᶜ) {φ : X.ValuationRings → ℂ_[p]} {f : X.Ω} (hf : f ∈ (Qb p)⟮t⟯) (d : 0 < δ)
    (ap : k.IsApproximatedBy₂ (fun V => (X.ev V t - a : Qb p) * φ V) δ f) {W : X.ValuationRings} (m : W ∈ k.Y) (pm : IsParameterWithDlog t B W w w') :
    ∀ᶠ z in 𝓝 0, ∀ V ∈ X.PP w {z}, V ∈ X.PP t Bᶜ → ‖X.ev V w' * φ V - X.ev W (w' / (t - X.c a)) * X.ev W f‖ ≤ δ := by
  obtain ⟨hw, v, -, q, -, wm, wV, -⟩ := transcendental_and_mem_adjoin_and_pm_smul ht pm
  obtain ⟨sg, sn⟩ := div_sub_mem_and_norm_ev_le_one ht ne y m pm
  obtain ⟨⟨N, bd⟩, ap⟩ := ap
  have tw : ∀ x ∈ (Qb p)⟮t⟯, x ∈ (Qb p)⟮w⟯ := fun x h => (mem_adjoin_iff_fixed hw).2 fun s hs => apply_eq_self_of_mem_adjoin (q ▸ hs) h
  have sm := div_mem wm (sub_mem (mem_adjoin_simple_self _ t) (IntermediateField.algebraMap_mem _ a))
  have Tm : k.τ 0 ∈ (Qb p)⟮w⟯ := (mem_adjoin_iff_fixed hw).2 fun s hs => (mem_Fx_insert_Cs_iff.1 (fixer_insert_eq_of_affine_or_inverse_parameter ht k ⟨a, ne.2.1⟩ ▸ q ▸ hs)).1
  filter_upwards [eventually_mem_and_ev_mem_nhds hw Tm v m.2.1 ((isOpen_Z k).mem_nhds m.2.2), eventually_mem_and_ev_mem_nhds hw (tw _ sm) v sg
    ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).mem_nhds (mem_closedBall_zero_iff.2 sn)),
    eventually_mem_and_ev_mem_nhds hw (tw _ (mul_mem sm hf)) v (mul_mem sg (bd W m).1) (Metric.closedBall_mem_nhds _ d)] with z h1 h2 h3 V mV b
  have vY : V ∈ k.Y := ⟨b.1, h1 V mV⟩
  have na : X.ev V t ≠ a := fun e => b.2.2 (e ▸ ne.1)
  have v0 : V ∈ k.Y0 := by_contra fun n => na (ev_eq_of_mem_Y_of_notMem_Y0 ne vY n b.2.1)
  have e1 : X.ev V (t - X.c a) = X.ev V t - a := by rw [place_ev_sub b.1 b.2.1 (c_mem_valuationSubring b.1 a), placeValue_const b.1]
  have e2 : X.ev V w' = X.ev V (w' / (t - X.c a)) * (X.ev V t - a) := by
    rw [(div_mem_and_ev_div b.1 (wV V b.1 b.2.1) (sub_mem b.2.1 (c_mem_valuationSubring b.1 a)) (e1 ▸ sub_ne_zero.2 na)).2, e1, div_mul_cancel₀ _ (sub_ne_zero.2 na)]
  have k3 : ‖X.ev V (w' / (t - X.c a) * f) - X.ev W (w' / (t - X.c a) * f)‖ ≤ δ := mem_closedBall_iff_norm.1 (h3 V mV).2
  have k4 : w' / (t - X.c a) ∈ V := (h2 V mV).1
  rw [place_ev_mul b.1 k4 (bd V vY).1, place_ev_mul m.1 sg (bd W m).1, ← PadicComplex.norm_extends, coe_Qb_sub, coe_Qb_mul, coe_Qb_mul] at k3
  have k2 : ‖(X.ev V (w' / (t - X.c a)) : ℂ_[p]) * ((X.ev V t - a : Qb p) * φ V - X.ev V f)‖ ≤ δ := by
    rw [norm_mul, PadicComplex.norm_extends]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 (h2 V mV).2)).trans (ap V v0)
  refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_add_le_of_le₁₀ k2 k3)
  rw [e2, coe_Qb_mul]; ring
theorem lp_hz' : W0 → FieldOnChart → NormOffFiniteFibres → BoundaryPlacesOnCharts → KummerCocyclesFixedFields → InertiaGeneration → ChartReductionStatement → CornerRules → FX → SumOfResidues₃ → ReciprocityStatement := by
  intro w0 hth yi pc km cg cn hcr fx rz p _ X hp t B L l l' c η n V s tL nB h l1 l0 nm hs hV
  have ht := h.1
  have hJ : X.PointwiseFixingSubgroup L ≤ X.PointwiseFixingSubgroup {t} := Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 tL)
  have le := re_le h hJ
  have gm : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup L) := (h.2.2.2.2.2.1 1 one_pos).imp fun _ a => ⟨a.1, fun s m => (a.2 s m).1⟩
  have := Subgroup.fintypeOfIndexNeZero ((km p X hp).2.2 t _ ht le gm).1
  obtain ⟨r, hr⟩ : ∃ r : _ → X.Au, IsCosetRepresentativeSystem₂ _ _ r := ⟨_, isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (X.PointwiseFixingSubgroup L)⟩
  obtain ⟨m, k, co, ne⟩ := cn p X hp t B ht h.2.1 nB
  choose a ne using ne
  have y : ∀ i, (k i).Y0 ⊆ X.PP t Bᶜ := fun i => co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (k i).Y0) i
  have p1 : (1 : ℝ) ≤ p ^ 8 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have pt := fun w (hw : Transcendental (Qb p) w) z => ((((W0.ev w0) p X hp).2 w hw).2.1 z).1
  have e0 : 0 ≤ η := by
    obtain ⟨z, hz⟩ := h.2.1.infinite_compl.nonempty
    obtain ⟨W, u⟩ := pt t ht z
    obtain ⟨b, -, u⟩ := nm W (PP_mono (Set.singleton_subset_iff.2 hz) u)
    exact le_trans (by positivity) u
  rw [← div_le_iff₀' (by positivity)]
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_
  rw [div_le_iff₀' (by positivity)]
  have d := e0.trans_lt hδ
  let φ : X.ValuationRings → ℂ_[p] := fun W => ∑ q, th X t (fun s => !![1, l s, c s; 0, 1, l' s; 0, 0, 1]) ((r q)⁻¹ • W) 0 2
  have ch : ∀ i, ∃ f ∈ (Qb p)⟮t⟯, (k i).IsApproximatedBy₂ (fun V => (X.ev V t - a i : Qb p) * φ V) (p ^ 8 * δ) f ∧ ∀ W ∈ (k i).Y, ∀ w w', IsParameterWithDlog t B W w w' →
      ‖X.ev W (w' / (t - X.c (a i))) * X.ev W f - ∑ j with V j ∈ X.PP w {0}, c (s j)‖ ≤ p ^ 8 * δ := fun i => by
    obtain ⟨M⟩ := W0.mo w0 p X hp (k i)
    have q := fixer_insert_eq_of_affine_or_inverse_parameter ht (k i) ⟨_, (ne i).2.1⟩
    obtain ⟨θ, h1, h2, h3⟩ := cocycle_eq_zC_mul_ev_mul_e_of_km hth yi hcr hp M h hJ l1 l0 nm (ne i) (y i)
    obtain ⟨f, f1, f2, f3⟩ := exists_rational_approx_sum_e_conj (r := r) fx hp M (by rw [← q]; exact hr) d fun s m => (h2 s m).trans hδ.le
    have rG : ∀ j, (r j)⁻¹ ∈ (k i).G := fun j => inv_mem (mem_fx_insert_tau_iff.1 (q ▸ hr.1 j)).1
    refine ⟨f, (mem_adjoin_iff_fixed ht).2 fun s m => apply_eq_self_of_mem_adjoin (q ▸ m) f1, ⟨f2.2, fun W m => ?_⟩, fun W m w w' pm => ?_⟩
    · refine le_of_eq_of_le (congrArg (‖· - _‖) ?_) (f3 ⟨W, Y0_subset_Y m⟩ (fun j => ⟨_, smul_mem_Y_of_mem_G (rG j) (Y0_subset_Y m)⟩) fun _ => rfl)
      simp only [φ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1 _ (smul_mem_Y0_of_mem_G (rG j) m), show X.ev ((r j)⁻¹ • W) t = X.ev W t from (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {X.ev W t}) (inv_mem (hr.1 j)) ⟨m.1, (y i m).2.1, rfl⟩).2.2]
    · have k1 := norm_ev_mul_trace_sub_sum_cocycle_le (W0.ev w0) km cg hp M tL ht gm le (ne i) (y i) hr e0 h2 h3 (fun j => (hs j).1) hV ⟨W, m⟩ pm (fun j => ⟨_, smul_mem_Y_of_mem_G (rG j) m⟩) fun _ => rfl
      have k2 := (mul_le_of_le_one_left (norm_nonneg _) (div_sub_mem_and_norm_ev_le_one ht (ne i) (y i) m pm).2).trans (f3 ⟨W, m⟩ (fun j => ⟨_, smul_mem_Y_of_mem_G (rG j) m⟩) fun _ => rfl)
      rw [← PadicComplex.norm_extends, ← norm_mul] at k2
      refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_sub_le_of_le₇ (k1.trans (by nlinarith)) k2)
      ring
  choose f f1 f2 f3 using ch
  have nr : ∀ W w w', IsParameterWithDlog t B W w w' → ∀ᶠ z in 𝓝 0, ∀ U ∈ X.PP w {z}, U ∈ X.PP t Bᶜ → ‖X.ev U w' * φ U - ∑ j with V j ∈ X.PP w {0}, c (s j)‖ ≤ p ^ 8 * δ := fun W w w' pm => by
    obtain ⟨i, m⟩ := pc p X hp t B _ k co W w w' pm
    refine (eventually_norm_ev_mul_sub_ev_mul_le ht (ne i) (y i) (f1 i) (by positivity) (f2 i) m pm).mono fun z u U m1 m2 => ?_
    simpa using ultrametric_norm_add_le_of_le₁₀ (u U m1 m2) (f3 i W m w w' pm)
  have t0 : t ≠ 0 := fun k => ht (k ▸ isAlgebraic_zero)
  have pi : ∀ U : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] U → (U ∈ X.PP t⁻¹ {0} ↔ t ∉ U) := fun U u => ⟨fun m => by simpa [t0] using Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one u m.2.1).1 m.2.2), fun m => ⟨u, inv_mem_and_ev_inv_eq_zero_of_notMem u m⟩⟩
  have pf : ∀ (U : X.ValuationRings) b, IsPlaceTrivialOnConstants ℚ_[p] U → (U ∈ X.PP (t - X.c b) {0} ↔ t ∈ U ∧ X.ev U t = b) := fun U b u => by
    simp [mem_PP_iff₂, u, mem_and_ev_eq_iff_valuation_sub_c_lt_one u]
  obtain ⟨W, hW⟩ := pt t⁻¹ (fun a => ht (by simpa using a.inv)) 0
  lift B to Finset (Qb p) using h.2.1
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((nr W _ _ (.inr ⟨hW.1, (pi W hW.1).1 hW, rfl, rfl⟩)).and ((eventually_all_finset B).2 fun b m =>
    (pt t ht b).elim fun U u => nr U (t - X.c b) (t - X.c b) (.inl ⟨PP_mono (Set.singleton_subset_iff.2 m) u, by rw [show X.ev U t = b from u.2.2], rfl⟩)))
  have vp : ∀ j, IsPlaceTrivialOnConstants ℚ_[p] (V j) ∧ (t ∈ V j → X.ev (V j) t ∈ B) := fun j => by
    obtain ⟨_, _, u | u⟩ := (hs j).2
    exacts [⟨u.1.1, fun _ => u.1.2.2⟩, ⟨u.1, fun m => (u.2.1 m).elim⟩]
  refine le_of_eq_of_le (congrArg norm ?_) (rz p X hp t B m k φ (fun b => ∑ j with V j ∈ X.PP (t - X.c b) {0}, c (s j)) (-∑ j with V j ∈ X.PP t⁻¹ {0}, c (s j)) _ ρ co ρ0
    (fun i => ⟨a i, ne i, f i, f1 i, f2 i⟩) fun U u => ⟨fun b => ?_, fun b m e => ?_⟩)
  · rw [sub_neg_eq_add, ← Finset.sum_filter_add_sum_filter_not _ (t ∈ V ·), ← Finset.sum_fiberwise_of_maps_to (t := B) (g := fun j => X.ev (V j) t) fun j m => (vp j).2 (Finset.mem_filter.1 m).2]
    simp only [pi _ (vp _).1, pf _ _ (vp _).1, Finset.filter_filter]
  · have z : 0 < ‖X.ev U t‖ := (inv_pos.2 ρ0).trans_le b
    have := (hρ (x := (X.ev U t)⁻¹) (by simpa using inv_le_of_inv_le₀ ρ0 b)).1 U ⟨u.1, inv_mem_and_ev_inv u.1 u.2.1 (norm_pos_iff.1 z)⟩ u
    rw [place_ev_neg u.1 u.2.1, ← norm_neg, coe_Qb_eq_algebraMap, map_neg, ← coe_Qb_eq_algebraMap] at this
    refine le_of_eq_of_le (congrArg norm ?_) this
    ring
  · have e1 : X.ev U (t - X.c b) = X.ev U t - b := by rw [place_ev_sub u.1 u.2.1 (c_mem_valuationSubring u.1 b), placeValue_const u.1]
    exact e1 ▸ (hρ (mem_closedBall_zero_iff.2 e)).2 b m U ⟨u.1, sub_mem u.2.1 (c_mem_valuationSubring u.1 b), e1⟩ u
end ProPGrothendieck.PadicSimpsonCocycles
