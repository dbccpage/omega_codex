import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B Filter
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {w : AbsoluteValue X.Ω ℝ} {D : Derivation (Qb p) X.Ω X.Ω} {L : IntermediateField (Qb p) X.Ω} {W : ResidueDisc₂ X.Ω} {s : X.Ω}
theorem z_on {g : X.Au} (h : g ∈ X.PointwiseFixingSubgroup L) : ∃ γ, zi L γ = g := ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun a => mem_Fx_iff_forall_apply_eq.1 h a a.2, rfl⟩
theorem lift_mem_fixingSubgroup (γ) : zi L γ ∈ X.PointwiseFixingSubgroup L := mem_Fx_iff_forall_apply_eq.2 fun a m => γ.commutes ⟨a, m⟩
theorem z_cs : X.ConstantField₃ ⊆ L := by rintro _ ⟨a, rfl⟩; exact L.algebraMap_mem a
theorem z_op [IsGalois L X.Ω] {U : Subgroup X.Au} (h : ∃ F : Set X.Ω, F.Finite ∧ X.PointwiseFixingSubgroup (F ∪ X.ConstantField₃) ≤ U) : IsOpen (U.comap (zi L) : Set (X.Ω ≃ₐ[L] X.Ω)) := by
  obtain ⟨F, f, h⟩ := h
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ (((eventually_all_finite f).2 fun c _ => FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq c).mono fun γ m => h (mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (m x) fun o => mem_Fx_iff_forall_apply_eq.1 (lift_mem_fixingSubgroup γ) x (z_cs o)))
theorem exists_smul_eq_of_agree_on_subfield [IsGalois L X.Ω] {V V' : X.ValuationRings} (h : ∀ a ∈ L, a ∈ V ↔ a ∈ V') : ∃ g ∈ X.PointwiseFixingSubgroup L, g • V = V' :=
  let ⟨γ, k⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := L) V V' (SetLike.ext fun z : L => h z z.2); ⟨_, lift_mem_fixingSubgroup γ, smul_valuationSubring_eq_iff₂.2 k⟩
section
variable (na : IsNonarchimedean w) (vc : ∀ a, w (X.c a) = ‖a‖) (dk : IsDiscParameter₂ w D L W s) (d : D s ≠ 0)
include dk d
theorem mem_valuationSubring_of_valuation_lt_one {V V' : X.ValuationRings} (h1 : IsPlaceTrivialOnConstants (Qb p) V) (h2 : IsPlaceTrivialOnConstants (Qb p) V') (l1 : V.valuation s < 1) (l2 : V'.valuation s < 1) (a1 : ∀ a ∈ W.A, a ∈ V) (a2 : ∀ a ∈ W.A, a ∈ V') {a} (m : a ∈ L) (o : a ∈ V) : a ∈ V' := by
  have := MarkedLine.isAlgebraic_over_simple_adjoin X.dim (u1_tr dk d)
  obtain ⟨-, -, -, s0, -, dv, -⟩ := mem_disc_of_series_coeff_le_one s dk
  have z : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants (Qb p) V → V.valuation s < 1 → (∀ a ∈ W.A, a ∈ V) → ∀ b ∈ W.A, V.valuation b < 1 → b / s ∈ W.A := fun V h l aV b m o => by
    obtain ⟨c, c1⟩ := dv b m
    obtain rfl : c = 0 := eq_zero_of_valuation_lt_one_of_Pl h o (by simpa [mul_div_cancel₀, s0] using valuation_mul_lt_one_of_mem₂ l (aV _ c1))
    simpa using c1
  obtain ⟨b, b1, b2, b3⟩ := (dk.2.2.2.2.1 a m).1
  refine mem_place_of_mul_mem_of_div_mem s h2 l2 s0 W.A a2 (fun b b1 b3 b4 => ⟨z _ h2 l2 a2 b b1 b4, z _ h1 l1 a1 _ b3 ?_⟩) b1 b2 b3
  convert valuation_mul_lt_one_of_mem₂ l1 (mul_mem o (a1 _ (z _ h2 l2 a2 b b1 b4))) using 2
  field
theorem z_tr {V : X.ValuationRings} (v : CurveTowers.T.L.PlaceLiesInLocalDisc p W V) (l : V.valuation s < 1) {g : X.Au} (gs : g s = s) (gV : g • V = V) (gL : ∀ a, g a ∈ L ↔ a ∈ L) {a} (m : a ∈ W.A) :
    g a ∈ W.A ∧ ((∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res g c - c‖ < 1) → w (g a - a) < 1) := by
  have := MarkedLine.isAlgebraic_over_simple_adjoin X.dim (u1_tr dk d)
  have := z_gal (u1_tr dk d) dk.2.1.1
  obtain ⟨V', h, l', s0, aV, -, ex, bk⟩ := mem_disc_of_series_coeff_le_one s dk
  have e : ∀ z ∈ L, z ∈ V' ↔ z ∈ V := fun z o => ⟨mem_valuationSubring_of_valuation_lt_one dk d h v.1 l' l aV (fun _ => mem_of_Sz_of_mem_disc dk v) o, mem_valuationSubring_of_valuation_lt_one dk d v.1 h l l' (fun _ => mem_of_Sz_of_mem_disc dk v) aV o⟩
  obtain ⟨γ, γ1, γ2⟩ := exists_smul_eq_of_agree_on_subfield (L := L) (V := g • V') (V' := V') fun z o => by rw [mem_smul_valuationSubring_iff_inv_apply_mem, e _ ((gL _).1 (by rwa [automorphism_apply_inv_apply])), ← mem_smul_valuationSubring_iff_inv_apply_mem, gV, e z o]
  obtain ⟨m1, m2, -⟩ := (dk.2.2.1 a).1 m
  obtain ⟨f, f1, f2, f3⟩ := ex a m
  have mv : (g a, PowerSeries.map (X.res g : Qb p →+* Qb p) f) ∈ huG h l' := mem_Fx_iff_forall_apply_eq.1 γ1 _ ((gL a).2 m1) ▸ map_mem_huG h l' (γ * g : X.Au) (X.res g)
    (fun c => (congrArg γ (c_res_eq_apply_c g c).symm).trans (mem_Fx_iff_forall_apply_eq.1 γ1 _ (L.algebraMap_mem _))) ((congrArg γ gs).trans (mem_Fx_iff_forall_apply_eq.1 γ1 _ dk.2.1.1)) (fun x o => γ2 ▸ apply_mem_smul_valuationSubring_iff.2 (apply_mem_smul_valuationSubring_iff.2 o)) f1
  have b1 : ∀ n, ‖PowerSeries.coeff n (PowerSeries.map (X.res g : Qb p →+* Qb p) f)‖ ≤ 1 := fun n => by
    rw [PowerSeries.coeff_map]; exact (norm_padicAbsGaloisGroup_apply _ _).trans_le ((f2.2 ⟨n, rfl⟩).trans m2)
  obtain ⟨O, hO, -⟩ := exists_valuationSubring_of_isNonarchimedean (NormedField.toAbsoluteValue (Qb p)) IsUltrametricDist.norm_add_le_max
  obtain ⟨R, r⟩ := exists_huD h l' s0 O hO
  obtain ⟨b, c1, c2, c3⟩ := (dk.2.2.2.2.1 _ ((gL a).2 m1)).1
  have k := bk _ ((gL a).2 m1) ((mem_iff_abv_le_one_of_mul_mem h l' r w W.A (fun a o => (ex a o).imp fun _ o => ⟨o.1, o.2.1⟩) c1 c2 c3).1 (r.2 _ _ mv b1).1) _ mv b1 fun c c1 =>
    ((f3 ((X.res g).symm c) ((norm_padicAbsGaloisGroup_apply _ _).trans_lt c1)).map (X.res g : Qb p →+* Qb p) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.continuous_padicAbsGaloisGroup _)).congr fun n => by simp
  refine ⟨k, fun i => ?_⟩
  obtain ⟨f', e1, ⟨⟨n, e2⟩, -⟩, -⟩ := ex _ (sub_mem k m)
  have q : (g a - a - (g a - a), f' - (_ - f)) ∈ huG h l' := sub_mem e1 (sub_mem mv f1)
  rw [sub_self] at q
  rw [← e2, sub_eq_zero.1 (eq_zero_of_zero_mem_huG h l' s0 q)]
  beta_reduce
  rw [map_sub, PowerSeries.coeff_map]
  exact i _ ((f2.2 ⟨n, rfl⟩).trans m2)
include vc
omit d in
theorem z_fr {a} (m : a ∈ L) (l : w a ≤ 1) : ∃ b ∈ W.A, w b = 1 ∧ a * b ∈ W.A := by
  obtain ⟨b, b1, b2, b3⟩ := (dk.2.2.2.2.1 a m).1
  obtain ⟨_, φ, -, k, -⟩ := dk.2.2.2.2.2
  obtain ⟨n, e⟩ := (k ⟨b, b1⟩).2.1.1
  replace e : ‖_‖ = w b := e
  have c0 := norm_pos_iff.1 (e ▸ w.pos b2)
  refine ⟨_, u1_sc vc dk ((dk.2.2.1 b).1 b1).1 ((dk.2.2.1 b).1 b1).2.2 c0 e.ge, by rw [map_mul, vc, norm_inv, e, inv_mul_cancel₀ (w.ne_zero b2)], ?_⟩
  rw [mul_left_comm]
  exact u1_sc vc dk ((dk.2.2.1 _).1 b3).1 ((dk.2.2.1 _).1 b3).2.2 c0 (by rw [map_mul, e]; exact mul_le_of_le_one_left (w.nonneg _) l)
include na
theorem z_rc {c : Qb p} (l : ‖c‖ < 1) : IsDiscParameter₂ w D L W (s - X.c c) ∧ D (s - X.c c) ≠ 0 :=
  have e := valuation_sub_algebraMap_eq_of_norm_lt_one vc dk rfl l
  ⟨Dk_of_Un vc dk (sub_mem dk.2.2.2.2.2.1 (algebraMap_mem_disc_of_norm_le_one vc dk l.le)) e na d ⟨sub_mem dk.2.1.1 (L.algebraMap_mem c), e.trans_lt dk.2.1.2.1, fun a m o => (dk.2.1.2.2 a m o).trans e.ge⟩,
    by rwa [map_sub, show D (X.c c) = 0 from D.map_algebraMap c, sub_zero]⟩
theorem exists_mul_mem_absoluteValueInertiaSet {V : X.ValuationRings} (v : CurveTowers.T.L.PlaceLiesInLocalDisc p W V) (l : V.valuation s < 1) {g : X.Au} (gs : g s = s) (gV : g • V = V) (gL : ∀ a, g a ∈ L ↔ a ∈ L) (i : ∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res g c - c‖ < 1) :
    ∃ h ∈ X.PointwiseFixingSubgroup L, h * g ∈ AbsoluteValueInertiaSet X w := by
  have := isAlgebraic_adjoin_simple_of_transcendental (u1_tr dk d)
  have : CharZero ℚ_[p]⟮s⟯ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  have := isGalois_of_isAlgClosed_charZero ℚ_[p]⟮s⟯ X.Ω
  obtain ⟨γ, e⟩ := (galEquivFixingSubgroup ℚ_[p]⟮s⟯).surjective ⟨g, by rw [Fx_adjoin_eq, mem_Fx_singleton_iff, gs]⟩
  have e : ∀ x, γ x = g x := fun x => DFunLike.congr_fun (congrArg Subtype.val e) x
  obtain ⟨R, r⟩ := on_V na
  obtain ⟨τ, t1, t2⟩ := exists_inertia_lift R (extendScalars (E := L.restrictScalars ℚ_[p]) (adjoin_simple_le_iff.2 dk.2.1.1)) γ fun a m o => (r _).2.2 (by
    have a1 := (r a).1.1 o
    obtain ⟨b, b1, b2, b3⟩ := z_fr vc dk m a1
    have k := (z_tr dk d v l gs gV gL b1).2 i
    have := on_lt na ((z_tr dk d v l gs gV gL b3).2 i) (show w (-(a * (g b - b))) < 1 by rw [w.map_neg, map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right a1 (w.nonneg _) k)
    rwa [map_mul, show g a * g b - a * b + -(a * (g b - b)) = (g a - a) * g b by ring, map_mul, (abv_eq_of_abv_sub_lt₂ na (k.trans_eq b2.symm)).trans b2, mul_one, ← e] at this)
  refine ⟨(galEquivFixingSubgroup _ τ).1 * g⁻¹, mem_Fx_iff_forall_apply_eq.2 fun x m => (t2 (g⁻¹ x) ((gL _).1 (by rwa [automorphism_apply_inv_apply]))).trans ((e _).trans (automorphism_apply_inv_apply g x)), ?_⟩
  rw [inv_mul_cancel_right]
  exact fun a o => (r _).2.1 (t1 a ((r a).1.2 o))
end
end ProPGrothendieck.SO.G
