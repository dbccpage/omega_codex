import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.InducedGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.TrivialAutomorphisms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (A : Cu X Y.Q)
theorem exists_weight_basis_of_homs (tg : A.IsProPGroupOfCurve₂) : ∃ (m n : ℕ) (e : Fin m → Y.Q → ℂ_[p]) (l : Fin n → Y.Q → ℂ_[p]) (G : Fin n → X.Ω), LinearIndependent (Qb p) G ∧
    (∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) ∧ (∀ i, A.HasWeight₂ ⊤ 0 (e i) ∧ A.bz 1 (e i) = 0) ∧ (∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (G i)) ∧
    ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃! a : (Fin m → ℂ_[p]) × (Fin n → ℂ_[p]), ∀ u ∈ (⊤ : Subgroup Y.Q), c u = ∑ i, a.1 i * e i u + ∑ i, a.2 i * l i u :=
  weightsZeroAndOne_holds p X Y.odd _ A tg ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩
theorem near_exists_galois_action (tg : A.IsProPGroupOfCurve₂) : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ := nearOne_mono ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 ⊤).1 fun _ k => k.imp fun _ a => a.1
theorem formValue_smul_add (a : ℂ_[p]) {l m : Y.Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (k : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) (V) : A.bz 1 (a • l + m) V = a * A.bz 1 l V + A.bz 1 m V :=
  congrFun (((co_holds p X Y.odd _ _ _ _ _ A.mp ⊤).2 1 l h).2.1 a m k) V
theorem formValue_eq_zero_of_frequently {l : Y.Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (k : ∃ᶠ V in A.𝓩, A.bz 1 l V = 0) : A.bz 1 l = 0 :=
  (zeros_lemma_holds p X Y.odd _ _ A.mp.rc.1 A.mp.rc.2.1).1 _ (((co_holds p X Y.odd _ _ _ _ _ A.mp ⊤).2 1 l h).2.2.1 rfl)
    ((frequently_cofinite_iff_infinite.1 (frequently_comap.1 k)).mono fun _ e => e.imp fun _ e => e.symm)
theorem exists_rational_logForms_of_weight_one (tg : A.IsProPGroupOfCurve₂) {I : Type} {c : I → Y.Q → ℂ_[p]} (h : ∀ i, A.HasWeight₂ ⊤ 1 (c i)) : ∃ g : I → X.Ω, (∀ i, A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (c i) V = X.ev V (g i)) ∧
    ∀ i j (a : Qb p), a • g j + g i = 0 → (a : ℂ_[p]) • c j + c i = 0 := by
  obtain ⟨m, n, e, l, G, li, lw, he, hl, un⟩ := exists_weight_basis_of_homs A tg
  choose b hb using fun i => exists_algebraic_coeffs_of_weight_one Y.odd (near_exists_galois_action A tg) (fun i => (he i).1) (fun i => (hl i).1) un (h i)
  refine ⟨fun i => ∑ k, b i k • G k, fun i => ⟨(lw _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩), fun V => ?_⟩, fun i j a q => funext fun u => ?_⟩
  · rw [bz_eq_sum_ev ⊤ he hl (a := 0) (b := fun k => b i k) (fun u _ => by simpa using hb i u), (eval_sum_smul_of_mem V.2.1 _ fun k => ((lw _).2 (Submodule.subset_span ⟨k, rfl⟩)).2.1 V).2]
    simp only [coe_Qb_eq_algebraMap, map_sum, map_mul]
  · have := Fintype.linearIndependent_iff.1 li (a • b j + b i) (by simpa [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul] using q)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← add_mul, coe_Qb_eq_algebraMap, ← map_mul, ← map_add] at this ⊢
    simp [this]
variable {Y₀ : ClosedProPSurfaceGroup p} {A} {A₀ : Cu X Y₀.Q} {u} (uq : IsInjectiveLinearOnHoms A₀ A u)
include uq
theorem weight_one_map (tg : A.IsProPGroupOfCurve₂) {l} (h : A.HasWeight₂ ⊤ 1 l) : A₀.HasWeight₂ ⊤ 1 (u l) := by
  have z := d1_zero (p := p) (⊤ : Subgroup Y.Q)
  have u0 : u 0 = 0 := by simpa using (uq.1 0 z).2.2 1 0 z
  refine ⟨(uq.1 l h.1).1, nearOne_mono (nearOne_and (nearOne_and uq.2 h.2) (near_exists_galois_action A tg)) fun s ⟨⟨a, b⟩, κ, k⟩ μ m x _ => ?_⟩
  obtain ⟨a1, a2⟩ := a μ κ m k l h.1
  have n : zC p (X.χ s) ≠ 0 := ((X.χ s).isUnit.map (zC p)).ne_zero
  have e : X.res s • l = (zC p (X.χ s))⁻¹ • (l ∘ κ) + 0 := funext fun y => by simp [b κ k y trivial, n]
  rw [e, (uq.1 _ (zc_comp_mulAut_of_mapsTo h.1 k.1 fun _ _ => trivial)).2.2 _ 0 z, a1, u0, add_zero] at a2
  rw [pow_one, show X.res s • u l x = _ from (congrFun a2 x).symm]
  simp [n]
end
theorem sub_div_mul_eq_zero_of_cross_mul {K : Type} [Field K] {a b c d x y : K} (n : b ≠ 0) (m : y ≠ 0) (h : x * b = y * a) (k : a * d = c * b) : c - d / y * x = 0 := by
  field_simp
  exact mul_left_cancel₀ n (by linear_combination -d * h - y * k)
theorem mapFromParallelPairs_holds : MapFromParallelPairs := by
  intro p _ Y _ _ _ _ _ _ X A tg nc _ Y₀ _ A₀ u tg₀ _ nh _ uq fr
  have hp := Y.odd
  obtain ⟨m, n, e, l, G, li, lw, he, hl, un⟩ := exists_weight_basis_of_homs A tg
  obtain ⟨g, hg, dep⟩ := exists_rational_logForms_of_weight_one A₀ tg₀ fun i => weight_one_map uq tg (hl i).1
  obtain ⟨i, j, tr⟩ := exists_transcendental_logForm_ratio hp nh li lw
  have zl := fun i => (hl i).1.1
  have G0 := li.ne_zero j
  have GV := fun k => ((lw _).2 (Submodule.subset_span ⟨k, rfl⟩)).2.1
  have ul := fun a i j => (uq.1 _ (zl j)).2.2 a _ (zl i)
  have dep' : ∀ i (a : Qb p), a • g j + g i = 0 → X.c a * G j + G i = 0 := fun i a q => eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1 fun V v => by
    have k := formValue_smul_add A a (zl j) (zl i) ⟨V, v⟩
    have k0 := formValue_smul_add A 1 (d1_zero _) (d1_zero _) ⟨V, v⟩
    rw [one_smul, add_zero, one_mul, left_eq_add] at k0
    rw [(uq.1 _ (trivial_cocycle_smul_add _ (zl j) (zl i))).2.1 ((ul _ _ _).trans (dep i j a q)), k0, (hl _).2, (hl _).2] at k
    rw [place_ev_add v.1 (mul_mem (c_mem_valuationSubring v.1 a) (GV j ⟨V, v⟩)) (GV i ⟨V, v⟩), place_ev_c_mul v.1 _ (GV j ⟨V, v⟩)]
    exact (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 (by rw [map_add, map_mul]; exact k.symm)
  have g0 : g j ≠ 0 := fun q => G0 (by simpa using dep' j 0 (by simp [q]))
  have tr' : Transcendental (Qb p) (g i / g j) := fun q => by
    obtain ⟨a, q⟩ := isAlgebraic_Qb_iff_mem_Cs.1 q
    have := dep' i (-a) (by rw [Algebra.smul_def, map_neg, ← c_eq_algebraMap₂, q]; field_simp; ring)
    exact tr (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by rw [map_neg] at this; field_simp; linear_combination -this⟩)
  have ht := A₀.mp.rc.1
  have un1 := fun f (o : f ≠ 0) => eventually_places_of_eventually_cofinite (A := A₀) (((ev_holds₂ p X hp).2 _ ht).2.2 f o)
  obtain ⟨θ, hθ⟩ := exists_algEquiv_of_equal_values hp (x := fun k => G k / G j) (y := fun k => g k / g j) ht tr tr' ((frequently_comap.1 (fr.and_eventually (un1 _ g0))).mono fun z ⟨V, v, ⟨W, w⟩, o⟩ => by
    have a := ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 o).2
    have inj := fun x => map_eq_zero (algebraMap (Qb p) ℂ_[p]) (a := x)
    have b : X.ev W (G j) ≠ 0 := fun q => a ((inj _).1 (((hg j).2 V).symm.trans ((w _ (zl j)).2 (((hl j).2 W).trans ((inj _).2 q)))))
    refine ⟨V, ⟨V.2.1, V.2.2.1, v⟩, W, W.2.1, fun k => ?_⟩
    obtain ⟨c1, c2⟩ := div_mem_and_ev_div V.2.1 ((hg k).1.2.1 V) ((hg j).1.2.1 V) a
    obtain ⟨d1, d2⟩ := div_mem_and_ev_div W.2.1 (GV k W) (GV j W) b
    refine ⟨c1, d1, ?_⟩
    have := w _ (trivial_cocycle_smul_add ((-(X.ev W (G k) / X.ev W (G j)) : Qb p) : ℂ_[p]) (zl j) (zl k))
    rw [ul, formValue_smul_add _ _ (uq.1 _ (zl j)).1 (uq.1 _ (zl k)).1, formValue_smul_add _ _ (zl j) (zl k), (hg _).2, (hg _).2, (hl _).2, (hl _).2] at this
    simp only [coe_Qb_eq_algebraMap, ← map_mul, ← map_add, inj] at this
    rw [c2, d2, div_eq_iff a]
    linear_combination this.2 (by field_simp; ring))
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  have cτ : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, q⟩ => q ▸ θ.commutes a
  have hJ : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J := fun s o => by
    have cs := fz_geo τ (A₀.mp.rc.2.2.1 o)
    refine mem_geometric_of_fixes_logForm_ratios hp tg nh cs G0 fun H q => ?_
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((lw H).1 q)
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (τ⁻¹ * s * τ) (G k / G j) = G k / G j := θ.symm_apply_eq.2 (by
      change s (θ _) = _
      rw [hθ, map_div₀, (hg k).1.1 s ⟨o, trivial⟩, (hg j).1.1 s ⟨o, trivial⟩])
    rw [map_div₀, div_eq_div_iff ((map_ne_zero _).2 G0) G0] at this
    rw [Algebra.smul_def, ← c_eq_algebraMap₂, map_mul, mem_Fx_iff_forall_apply_eq.1 cs _ ⟨_, rfl⟩, mul_assoc, this]; ring
  obtain ⟨ψ, A₁, cψ, cm, hψ⟩ := exists_group_hom_of_curve_map nc tg₀ hJ
  have im : A₁.Im A θ := fun s o => ⟨_, hJ s (cm.2.2.1 ▸ o), fun z => (θ.apply_symm_apply _).symm, by rw [cm.2.2.2]; exact (hψ s (cm.2.2.1 ▸ o)).symm⟩
  have zψ : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 (c ∘ ψ) := fun c z => ⟨continuousOn_const, z.2.1.comp cψ.continuousOn fun _ _ => trivial, rfl, fun a _ b _ => by
    simpa using (z.2.2.2 (ψ a) trivial (ψ b) trivial).2⟩
  have kψ : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → (A₀.bz 1 (c ∘ ψ) = 0 ↔ A.bz 1 c = 0) := fun c z => by
    obtain ⟨M, C, k, gh, -, id⟩ := tg
    have fz := j_P.2.2.2.2.2.2.2.2.2.2.2.2.1 p X hp
    obtain ⟨t, B, J, π, mp⟩ := A₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := cm
    exact (fz _ _ _ _ _ mp X M C k θ gh (fun s o => let ⟨s', a, b, d⟩ := im s o; (id s' a).imp fun _ f => ⟨fun x => (b x).trans (congrArg θ (f.1 x)), f.2.trans d⟩) ⊤ c z).symm.trans
      (fz _ _ _ _ _ A.mp X M C k _ gh id ⊤ c z)
  have tw : Transcendental (Qb p) (τ A.t) := fun q => A.mp.rc.1 ((isAlgebraic_algHom_iff θ.toAlgHom θ.injective).1 q)
  obtain ⟨D, d, -, hD⟩ := exists_Rc_change_of_parameter hp ht tw A₀.mp.rc.2.1
  have rc := fun k => affine_matrix_cocycle_comp_openSubgroup A₀.mp ⊤ (zψ _ (zl k))
  have E : ∀ᶠ V in A₀.𝓩, A₀.bz 1 (l j ∘ ψ) V ≠ 0 := not_frequently.1 fun q => G0 (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1 fun V v =>
    (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 (((hl j).2 ⟨V, v⟩).symm.trans (congrFun ((kψ _ (zl j)).1 (formValue_eq_zero_of_frequently A₀ (zψ _ (zl j)) q)) _)))
  refine ⟨ψ, A₁, θ, fun V => X.ev V (g j) / A₀.bz 1 (l j ∘ ψ) V, cm, im, fun c z => ?_⟩
  filter_upwards [E, un1 _ ((map_ne_zero θ).2 G0), eventually_places_of_eventually_cofinite (eventually_places_over_mem_compl hp tw ht (hD _ _ _ (rc j)).2.1), eventually_places_of_eventually_cofinite (eventually_places_over_mem_compl hp tw ht A.mp.rc.2.1)] with V a1 a2 a3 a4
  obtain ⟨W, w⟩ : ∃ W, τ • W = V.1 := ⟨_, smul_inv_smul τ _⟩
  have v : IsPlaceTrivialOnConstants ℚ_[p] W := by simpa [← w] using Pl_smul_valuationSubring V.2.1 τ⁻¹
  have ev : ∀ f ∈ W, X.ev V (θ f) = X.ev W f := fun f o => w ▸ ev_smul_apply_of_fixes_c v (s := τ) θ.commutes o
  have tW : A.t ∈ W := apply_mem_smul_valuationSubring_iff.1 (w ▸ a4.2.1)
  have pW : W ∈ X.PP A.t A.Bᶜ := ⟨v, tW, ev _ tW ▸ a4.2.2⟩
  have F : ∀ k, cr X (τ A.t) 1 ((l k ∘ ψ) ∘ A₀.π) V = X.ev W (G k) := fun k => by
    have := (fieldNaturality_holds p X hp _ _ _ _ _ (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ (zl k)) W pW).2.1 τ
    simp only [chi_eq_one_of_mem_Fx_Cs cτ, res_eq_one_iff_fixes_Cs.2 cτ, one_smul, Units.val_one, map_one, matrix_map_one_smul_galois, w] at this
    refine Eq.trans ?_ ((congrFun (congrFun this 0) 1).trans ((hl k).2 ⟨W, pW⟩))
    exact cr_congr_germ (ψ' := 1) (c' := fun s => l k (A.π (τ⁻¹ * s * τ))) (gm_of_rc_of_forall_mem A₀.mp.rc fun s o => ⟨rfl, congrArg _ (hψ s o)⟩)
  obtain ⟨⟨a, b⟩, ab, -⟩ := un c z
  rw [show c = ∑ k, Sum.elim a b k • Sum.elim e l k from funext fun y => by simpa using ab y trivial, ← sub_eq_zero]
  refine (cocycle_sum_smul_and_map_eq_zero (Φ := fun c => A₀.bz 1 (u c) V - X.ev V (g j) / A₀.bz 1 (l j ∘ ψ) V * A₀.bz 1 (c ∘ ψ) V) (fun a c c' z z' => ?_) _ _ fun k => k.rec (fun k => ⟨(he k).1.1, ?_⟩) fun k => ⟨zl k, ?_⟩).2
  · rw [(uq.1 _ z).2.2 a _ z', formValue_smul_add _ _ (uq.1 _ z).1 (uq.1 _ z').1, show (a • c + c') ∘ ψ = a • c ∘ ψ + c' ∘ ψ from rfl, formValue_smul_add _ _ (zψ _ z) (zψ _ z'), mul_add, mul_left_comm, add_sub_add_comm, mul_sub]
  · rw [Sum.elim_inl, (kψ _ (he k).1.1).2 (he k).2, formValue_eq_zero_of_frequently A₀ (uq.1 _ (he k).1.1).1 (fr.mono fun _ ⟨_, q⟩ => (q _ (he k).1.1).2 (congrFun (he k).2 _))]; simp
  · have P := forms_proportional_two_parameters hp (rc k) (rc j) (hD _ _ _ (rc k)) (hD _ _ _ (rc j)) (fun _ o => A₀.mp.ft o.1) (fun s o => mem_Fx_iff_forall_apply_eq.2 fun _ q => q ▸ θ.symm_apply_eq.1 (mem_Fx_iff_forall_apply_eq.1 (A.mp.ft (hJ s o.1)) _ rfl))
      A₀.mp.ne d V V.2 a3
    rw [F, F] at P
    have n := ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 a2).2
    have R := congrArg (X.ev V) ((div_eq_div_iff ((map_ne_zero θ).2 G0) g0).1 ((map_div₀ θ _ _).symm.trans (hθ k)))
    have m := fun k => show θ (G k) ∈ V.1 from w ▸ apply_mem_smul_valuationSubring_iff.2 (GV k ⟨W, pW⟩)
    rw [place_ev_mul V.2.1 (m k) ((hg j).1.2.1 V), place_ev_mul V.2.1 ((hg k).1.2.1 V) (m j), ev _ (GV k ⟨W, pW⟩), ev _ (GV j ⟨W, pW⟩)] at R
    rw [ev _ (GV j ⟨W, pW⟩)] at n
    rw [Sum.elim_inr, (hg k).2]
    exact sub_div_mul_eq_zero_of_cross_mul ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 n) a1 P (by simpa only [map_mul, coe_Qb_eq_algebraMap] using congrArg (algebraMap (Qb p) ℂ_[p]) R)
end ProPGrothendieck.HyperbolicCurves
