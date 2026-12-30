import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.BasePoints.HyperplaneOfForms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem g1_of (hY : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ KoszulCocycleRows ∧ KernelValuesFinrank) : G1 := by
  classical
  intro p _ Y S O h x sy ch X A tg nc lam s sJ sO kp
  have hp := Y.odd
  have nm : O.Normal := ⟨fun u m q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 m⟩
  obtain ⟨h2, L, hL, gn⟩ := sy.2.elim fun _ k => And.intro k.2.1 (exists_layer_field_genus_of_isProPSurfaceGroup tg nc sy.1 k.2)
  have e : X.PointwiseFixingSubgroup L = co_sub A.mp O := hL ▸ fx_LO_eq_co_sub hp ⟨O, sy.1⟩
  have hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O := fun s => e ▸ Iff.rfl
  have rc : IsUnramifiedContinuousRep X A.t A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := e ▸ co_rc0 A.mp ⟨O, sy.1⟩
  have s2 : A.π (s * s) ∉ O := fun m => by
    obtain ⟨n, hn⟩ := Y.pro ⟨O, sy.1⟩
    obtain ⟨j, hj⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := n)
    have := O.pow_index_mem (A.π s)
    rw [show O.index = _ from hn, hj, pow_succ, pow_mul, sq, ← A.mp.mul _ sJ _ sJ] at this
    exact sO ((mul_mem_cancel_left (pow_mem m j)).1 this)
  have mv : ∀ g ∈ A.J, ∀ f, A.Lw O f → A.Lw O (g f) := fun g m f l => ⟨fun u k => by
    have : g⁻¹ * u * g ∈ A.LayerAutomorphismSet O := ⟨mul_mem (mul_mem (inv_mem m) k.1) m, by
      rw [A.mp.mul _ (mul_mem (inv_mem m) k.1) _ m, A.mp.mul _ (inv_mem m) _ k.1, co_inv A.mp m]
      exact nm.conj_mem' _ k.2 _⟩
    exact g.symm_apply_eq.1 (l.1 _ this), simplePolesAtCusps_apply m l.2⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  have := isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ A.mp.rc.1
  have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have := exists_place (k := Qb p) (F := L)
  choose! pl hpl using fun W : X.ValuationRings => (pl_iff_exists_place_comap_eq₂ (L := L) W).1
  have fr : ∀ g ∈ A.J, A.π g ∉ O → ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → pl W ≠ pl (g⁻¹ • W) := fun g m n W v k => by
    obtain ⟨u, u1, u2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := L) W (g⁻¹ • W)).1 (by rw [hpl _ v, hpl _ (Pl_smul_valuationSubring v _), k])
    have : A.π (g * u) = 1 := by_contra fun c => nc _ ⟨v, _, mul_mem m ((hJ u).1 u1).1, by rw [mul_smul, u2, smul_inv_smul], c⟩
    rw [A.mp.mul _ m _ ((hJ u).1 u1).1] at this
    exact n (eq_inv_of_mul_eq_one_left this ▸ inv_mem ((hJ u).1 u1).2)
  have ur : ∀ W : A.P, formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W => basePoints_aux (hpl _ W.2.1) hp (hτ ▸ rc) (by rw [hτ]; exact W.2)
  have dv : ∀ ω : L, ω ≠ 0 → ∀ R : Place (Qb p) L, formOrder₂ R ω = ord R (ω / dx (Qb p) L τ) + formOrder₂ R (dx (Qb p) L τ) := fun ω o R => by
    rw [← ordw_mul_eq_ord_add_ordw R (div_ne_zero o hd) hd, div_mul_cancel₀ _ hd]
  have lw : ∀ f : L, f ≠ 0 → (∀ R : Place (Qb p) L, 0 ≤ ord R f + formOrder₂ R (dx (Qb p) L τ)) → A.Lw O f := fun f f0 m => by
    refine ⟨hL.le f.2, fun W => (i4_mem (hpl _ W.2.1) f).2 (by have := m (pl W); have := ur W; omega), fun W w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have a := m (pl W)
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 f0]
    exact ⟨by omega, .inr (.inr (by omega))⟩
  have wl : ∀ f : L, f ≠ 0 → A.Lw O f → ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → 0 ≤ ord (pl W) f + formOrder₂ (pl W) (dx (Qb p) L τ) := fun f f0 l W v => by
    by_cases m : W ∈ X.PP A.t A.Bᶜ
    · rw [ur ⟨W, m⟩, add_zero]
      exact (i4_mem (hpl _ v) f).1 (l.2.1 ⟨W, m⟩)
    obtain ⟨w, w', k⟩ : ∃ w w', IsParameterWithDlog A.t A.B W w w' := by
      by_cases tW : A.t ∈ W
      · exact ⟨_, _, .inl ⟨⟨v, tW, not_not.1 fun n => m ⟨v, tW, n⟩⟩, rfl, rfl⟩⟩
      · exact ⟨_, _, .inr ⟨v, tW, rfl, rfl⟩⟩
    have a := (l.2.2 W w w' k).2.resolve_left (nc W)
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    rw [← IntermediateField.coe_mul, i4_lt (hpl _ v), or_iff_right (mul_ne_zero u0 f0), ord_mul _ u0 f0] at a
    omega
  let Ba := fun W : X.ValuationRings => IsPlaceTrivialOnConstants ℚ_[p] W ∧ ∃ f, A.Lw O f ∧ ∀ G, A.Lw O G → lam G = 0 → G ≠ 0 → f / G ∉ W
  have tr : ∀ W, Ba W → Ba (s⁻¹ • W) := fun W ⟨v, f, l, k⟩ => ⟨Pl_smul_valuationSubring v _, _, mv _ (inv_mem sJ) f l, fun G a b c d =>
    k _ (mv s sJ G a) (kp G a b) ((map_ne_zero _).2 c) (by simpa using mem_smul_valuationSubring_iff_inv_apply_mem.1 d)⟩
  have bs : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → ∃ f : L, f ≠ 0 ∧ A.Lw O f ∧ lam f = 0 ∧ ord (pl W) f + formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W v => by
    have nb : ¬ Ba W := fun b => by
      refine not_three_base_points_hyperplane h2 (lam ∘ₗ L.val.toLinearMap ∘ₗ LinearMap.mulRight _ (dx (Qb p) L τ)⁻¹) {pl W, pl (s⁻¹ • W), pl (s⁻¹ • s⁻¹ • W)}
        (Finset.card_eq_three.2 ⟨_, _, _, fr s sJ sO W v, by simpa [mul_smul] using fr _ (mul_mem sJ sJ) s2 W v, fr s sJ sO _ (Pl_smul_valuationSubring v _), rfl⟩) fun ω o m z => ?_
      have : ∀ U, Ba U → 1 ≤ formOrder₂ (pl U) ω := fun U ⟨v, f, l, k⟩ => by
        obtain ⟨f, rfl⟩ : ∃ f' : L, f'.1 = f := ⟨⟨f, hL.ge l.1⟩, rfl⟩
        have o' := div_ne_zero o hd
        have a := k _ (lw _ o' fun R => dv ω o R ▸ m R) (by rw [div_eq_mul_inv]; exact z) (by simpa using o')
        have f0 : f ≠ 0 := by rintro rfl; simp at a
        have := wl f f0 l U v
        rw [← IntermediateField.coe_div, i4_mem (hpl _ v), ord_div _ f0 o'] at a
        rw [dv ω o]
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl | rfl | rfl)
      exacts [this _ b, this _ (tr _ b), this _ (tr _ (tr _ b))]
    obtain ⟨ω, o, a, b⟩ := exists_regular_differential_ord_eq_zero (by omega) (pl W)
    have o' := div_ne_zero o hd
    obtain ⟨G, l, z, G0, m⟩ : ∃ G, A.Lw O G ∧ lam G = 0 ∧ G ≠ 0 ∧ (ω / dx (Qb p) L τ).1 / G ∈ W := by
      by_contra! c
      exact nb ⟨v, _, lw _ o' fun R => dv ω o R ▸ a R, c⟩
    obtain ⟨G, rfl⟩ : ∃ f' : L, f'.1 = G := ⟨⟨G, hL.ge l.1⟩, rfl⟩
    replace G0 : G ≠ 0 := by simpa using G0
    have := wl G G0 l W v
    rw [← IntermediateField.coe_div, i4_mem (hpl _ v), ord_div _ o' G0] at m
    rw [dv ω o] at b
    exact ⟨G, G0, l, z, by omega⟩
  obtain ⟨-, n, -, -, G, -, sp, -⟩ := hY.2.2.2.2.2.2.2.1 p X hp Y.Q A tg ⟨⟨O, sy.1⟩, nm⟩
  have := FiniteDimensional.span_of_finite (Qb p) (Set.finite_range G)
  obtain ⟨m, H, hH⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_inf_left (Submodule.span (Qb p) (Set.range G)) lam.ker))
  have q : ∀ f, f ∈ Submodule.span (Qb p) (Set.range H) ↔ A.Lw O f ∧ lam f = 0 := fun f => by rw [hH]; exact and_congr_left' (sp f).symm
  obtain ⟨f, a, b⟩ := g1_gen hp A sy.1 H (fun f m => ((q f).1 m).1) (fun W v => by
    obtain ⟨f, f0, l, z, h2⟩ := bs W v
    refine ⟨f, (q _).2 ⟨l, z⟩, fun w w' k => ?_⟩
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have b := ord_mul (pl W) u0 f0
    rw [← IntermediateField.coe_mul]
    refine .inr ⟨nc W, hL.le (u * f).2, (i4_lt (hpl _ v) _).2 (.inr (by omega)), fun z m l => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z' : L, z'.1 = z := ⟨⟨z, hL.ge m⟩, rfl⟩
    rcases eq_or_ne z 0 with rfl | z0
    · simp
    have := ((i4_lt (hpl _ v) _).1 l).resolve_left z0
    rw [i4_le (hpl _ v) z0 (mul_ne_zero u0 f0)]
    omega) fun W => by
    obtain ⟨f, f0, l, z, h2⟩ := bs W W.2.1
    rw [ur] at h2
    refine ⟨f, (q _).2 ⟨l, z⟩, fun e => ?_⟩
    rw [ev_eq_zero_iff_valuation_lt_one W.2.1 (l.2.1 W), i4_lt (hpl _ W.2.1), or_iff_right f0] at e
    omega
  exact ⟨f, b, ((q f).1 a).2⟩
end ProPGrothendieck.HyperbolicCurves
