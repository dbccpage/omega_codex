import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.OneLevel.ZeroFreePolynomial

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {O : Subgroup Q} {s s' : X.Au} {κ κ' : MulAut Q}
theorem k0_gm (a : A.IsCompatibleAutomorphismPair s κ) (b : A.IsCompatibleAutomorphismPair s' κ') : A.IsCompatibleAutomorphismPair (s * s') (κ * κ') := ⟨a.1.comp b.1, fun g m => by
  have e : s * s' * g * (s * s')⁻¹ = s * (s' * g * s'⁻¹) * s⁻¹ := by group
  have f : (s * s')⁻¹ * g * (s * s') = s'⁻¹ * (s⁻¹ * g * s) * s' := by group
  rw [e, f, (a.2 _ (b.2 g m).1).2.2, (b.2 g m).2.2]
  exact ⟨(a.2 _ (b.2 g m).1).1, (b.2 _ (a.2 g m).2.1).2.1, rfl⟩⟩
theorem galois_smul_mul_padicComplex₂ (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := smul_mul' σ a b
theorem galois_mul_smul_padicComplex (σ τ : padicAbsGaloisGroup p) (a : ℂ_[p]) : (σ * τ) • a = σ • τ • a := mul_smul σ τ a
theorem k0_is (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ⁻¹ • σ • a = a ∧ σ • σ⁻¹ • a = a := ⟨inv_smul_smul σ a, smul_inv_smul σ a⟩
theorem k0_kf {Γ : Subgroup X.Au} {a : Qb p} : a ∈ Cu.Kf Γ ↔ ∀ s ∈ Γ, X.res s a = a :=
  ⟨fun h s m => Subfield.closure_le (s := {a | ∀ s ∈ Γ, X.res s a = a}) (t := RingHom.eqLocusField (X.res s : Qb p →+* Qb p) (RingHom.id _)).2 (fun _ o => o s m) h, fun h => Subfield.subset_closure h⟩
theorem k0_geo {g : X.Au} (m : g ∈ A.J) : g ∈ X.PointwiseFixingSubgroup (insert A.t X.ConstantField₃) := mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m) _ rfl, fun a => mem_Fx_iff_forall_apply_eq.1 (A.mp.rc.2.2.1 m) _ ⟨a, rfl⟩⟩
theorem mem_places_over_compl_of_mem_sheet {V : A.P} {ρ b} (h : A.LayerPlaceCondition O V ρ b) {W} (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b) : W ∈ X.PP A.t A.Bᶜ := ⟨m.1.1, m.1.2.1, (h.2.2.2.1 _ m.1.2.2).1⟩
theorem sheet_subset_sheet_of_mem {V W : X.ValuationRings} {ρ r b} (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b) (l : ‖r‖ ≤ ‖ρ‖) : PadicSimpsonCocycles.SheetPlacesOverDisc X A.t W r b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b := fun _ u =>
  ⟨⟨u.1.1, u.1.2.1, (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le (u.1.2.2.trans l) m.1.2.2)⟩, u.2⟩
theorem k0_del {Γ : Subgroup X.Au} (gs : A.IsLayerInertiaGroup O Γ) {V : A.P} (rt : A.IsOrbitStablePlace O Γ V) (m : s ∈ Γ) : ∃ g ∈ A.LayerAutomorphismSet O, g⁻¹ * s ∈ Γ ⊓ MulAction.stabilizer X.Au V.1 ∧ X.res (g⁻¹ * s) = X.res s := by
  obtain ⟨g, o, e⟩ := rt s m
  have k : g ∈ Γ ⊓ X.PointwiseFixingSubgroup X.ConstantField₃ := by rw [← gs.2.1] at o; exact o
  exact ⟨g, o, ⟨Γ.mul_mem (Γ.inv_mem k.1) m, show _ • _ = _ by rw [mul_smul, e, inv_smul_smul]⟩, by rw [map_mul, map_inv, res_eq_one_iff_fixes_Cs.2 k.2, inv_one, one_mul]⟩
theorem fixedField_inf_stabilizer_eq {Γ : Subgroup X.Au} (gs : A.IsLayerInertiaGroup O Γ) {V : A.P} (rt : A.IsOrbitStablePlace O Γ V) : Cu.Kf (Γ ⊓ MulAction.stabilizer X.Au V.1) = Cu.Kf Γ := Subfield.ext fun a => by
  rw [k0_kf, k0_kf]
  refine ⟨fun h s m => ?_, fun h s m => h s m.1⟩
  obtain ⟨g, -, o, e⟩ := k0_del gs rt m
  exact e ▸ h _ o
theorem eval_coordinate_mem_fixedField {Γ : Subgroup X.Au} (gs : A.IsLayerInertiaGroup O Γ) {V : A.P} (rt : A.IsOrbitStablePlace O Γ V) : X.ev V A.t ∈ Cu.Kf Γ := by
  rw [← fixedField_inf_stabilizer_eq gs rt, k0_kf]
  intro s m
  rw [← ev_smul_apply_eq_res_ev V.2.1 s V.2.2.1, (gs.2.2.2.2 s m.1).1, show s • V.1 = V.1 from m.2]
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
omit [IsTopologicalGroup Q] in
theorem k0_gi (a : A.IsCompatibleAutomorphismPair s κ) : A.IsCompatibleAutomorphismPair s⁻¹ κ⁻¹ := ⟨a.1.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv), fun g m => by
  rw [inv_inv]
  refine ⟨(a.2 g m).2.1, (a.2 g m).1, κ.injective ?_⟩
  rw [← (a.2 _ (a.2 g m).2.1).2.2, MulAut.apply_inv_self]
  congr 1; group⟩
omit [IsTopologicalGroup Q] in
theorem weight_one_vector_galois_twist (a : A.IsCompatibleAutomorphismPair s κ) (o : ∀ u ∈ O, κ u ∈ O) {l} (w : A.HasWeight₂ O 1 l) : A.HasWeight₂ O 1 fun u => (X.res s)⁻¹ • l (κ u) := by
  obtain ⟨z, S, f, h⟩ := w
  refine ⟨⟨continuousOn_const, (continuous_const_smul _).comp_continuousOn (z.2.1.comp a.1.continuousOn o), rfl, fun u m v n => ⟨by simp, ?_⟩⟩, (fun x => s⁻¹ x) '' S, f.image _, fun s' m κ' b u n => ?_⟩
  · simp only [map_mul, trivial_cocycle_map_mul z (o u m) (o v n), Pi.one_apply, one_mul]
    exact smul_add _ _ _
  · have := h (s * s' * s⁻¹) (mem_Fx_iff_forall_apply_eq.2 fun x hx => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 m (s⁻¹ x) ⟨x, hx, rfl⟩, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]) _ (k0_gm (k0_gm a b) (k0_gi a)) _ (o u n)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self, map_mul, map_inv, mul_inv_cancel_comm, pow_one] at this
    beta_reduce
    rw [this, galois_smul_mul_padicComplex₂, galois_smul_zC, pow_one]
    exact congrArg _ ((congrArg ((X.res s)⁻¹ • ·) ((galois_mul_smul_padicComplex (X.res s * X.res s') (X.res s)⁻¹ _).trans (galois_mul_smul_padicComplex (X.res s) (X.res s') _))).trans (k0_is (X.res s) _).1)
omit [IsTopologicalGroup Q] in
theorem k0_kap (a : A.IsCompatibleAutomorphismPair s κ) (o : ∀ u ∈ O, κ u ∈ O ∧ ∃ v ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → l (κ u) = l u + p * l v) {n : ℕ} {u : Q} (m : u ∈ valuesDivisibleSubgroup (𝓛 := {l | A.HasWeight₂ O 1 l}) (fun _ h => h.1) n) :
    u⁻¹ * κ u ∈ valuesDivisibleSubgroup (𝓛 := {l | A.HasWeight₂ O 1 l}) (fun _ h => h.1) (n + 1) := by
  obtain ⟨m, v, k, e⟩ := m
  obtain ⟨w, i, j⟩ := (o v k).2
  refine ⟨mul_mem (inv_mem m) (o u m).1, w, i, fun l h => ?_⟩
  have := congrArg (X.res s • ·) (e _ (weight_one_vector_galois_twist a (fun u m => (o u m).1) h))
  have q : X.res s • ((p : ℂ_[p]) ^ n) = p ^ n := by simpa using galois_smul_zC (X.res s) (p ^ n)
  beta_reduce at this
  rw [(k0_is _ _).2, galois_smul_mul_padicComplex₂, q, (k0_is _ _).2] at this
  rw [trivial_cocycle_map_mul h.1 (inv_mem m) (o u m).1, additive_cocycle_inv h.1 m, this, j l h.1, e l h]
  ring
variable [TotallyDisconnectedSpace Q] (s0 : S0) (hp : p ≠ 2) {N : OpenSubgroup Q} {V : A.P} {ρ : Qb p} {b : X.Ω} (h : A.LayerPlaceCondition N.toSubgroup V ρ b)
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem k0_bot (O : Subgroup Q) (V : A.P) (ρ : Qb p) : ∀ s ∈ (⊥ : Subgroup X.Au), s A.t = A.t ∧ s • V.1 = V.1 ∧ X.res s ρ = ρ ∧ ∀ g ∈ A.LayerAutomorphismSet O, s * g * s⁻¹ ∈ A.LayerAutomorphismSet O := by
  intro s m
  obtain rfl := Subgroup.mem_bot.1 m
  simp
include s0 hp h
theorem exists_smul_eq_smul_of_res_eval_eq {Δ : Subgroup X.Au} (d : ∀ s ∈ Δ, s A.t = A.t ∧ s • V.1 = V.1 ∧ X.res s ρ = ρ ∧ ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, s * g * s⁻¹ ∈ A.LayerAutomorphismSet N.toSubgroup)
    {W} (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b) (k : s ∈ Δ) (e : X.res s (X.ev W A.t) = X.ev W A.t) : ∃ g ∈ A.LayerAutomorphismSet N.toSubgroup, s • W = g • W := by
  obtain ⟨⟨b', h', f⟩, u, -⟩ := s0 p X hp Q A N Δ V ρ b h d
  rw [← u b' h'] at m
  have e1 : X.ev (s • W) A.t = X.ev W A.t := by rw [← e, ← ev_smul_apply_eq_res_ev m.1.1 s m.1.2.1, (d s k).1]
  have tm : A.t ∈ s • W := (d s k).1 ▸ apply_mem_smul_valuationSubring_iff.2 m.1.2.1
  have pl := Pl_smul_valuationSubring m.1.1 s
  obtain ⟨g, i, j⟩ := (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.1 (X.ev W A.t)).2 W ⟨m.1.1, m.1.2.1, rfl⟩ _ ⟨pl, tm, e1⟩
  refine ⟨g, h'.2.2.2.2 g i W m (j ▸ ⟨⟨pl, tm, e1 ▸ m.1.2.2⟩, ?_⟩), j.symm⟩
  rw [← f s k, ev_smul_apply_eq_res_ev m.1.1 s ((h'.2.2.2.1 _ m.1.2.2).2.2 W ⟨m.1.1, m.1.2.1, rfl⟩).1, ← map_one (X.res s), ← map_sub, norm_padicAbsGaloisGroup_apply]
  exact m.2
theorem k0_sub {M : OpenSubgroup Q} (le : N ≤ M) {b'} (h' : A.LayerPlaceCondition M.toSubgroup V ρ b') : PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b' := fun W m => by
  obtain ⟨-, u, i, -⟩ := s0 p X hp Q A N ⊥ V ρ b h (k0_bot _ _ _)
  have := i M b' h'
  rw [inf_eq_left.2 (show N.toSubgroup ≤ M.toSubgroup from le)] at this
  have k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ (b * b') := u _ this ▸ m
  have a := (h.2.2.2.1 _ m.1.2.2).2.2 W ⟨m.1.1, m.1.2.1, rfl⟩
  have a' := (h'.2.2.2.1 _ m.1.2.2).2.2 W ⟨m.1.1, m.1.2.1, rfl⟩
  refine ⟨m.1, a'.2.resolve_left fun l => ?_⟩
  have e := k.2
  rw [place_ev_mul m.1.1 a.1 a'.1] at e
  have : ‖(1 : Qb p)‖ < 1 := by
    rw [show (1 : Qb p) = -(X.ev W b * X.ev W b' - 1) + ((X.ev W b - 1) * X.ev W b' + X.ev W b') by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_neg]) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ l)))
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) m.2 l.le
  simp at this
omit s0 in
theorem norm_mul_norm_le_pow_twelve (co : RestrictionCompositionFormRules) {l} (z : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l) (n : ∀ u ∈ N, ‖l u‖ ≤ 1) : ‖ρ‖ * ‖A.bz 1 l V‖ ≤ p ^ 12 := by
  obtain ⟨J, e, R, -⟩ := (co p X hp _ _ _ Q _ A.mp N).1
  have e' : A.LayerAutomorphismSet N.toSubgroup = J := Set.ext fun s => (e s).symm
  have r := R 2 _ (twistedCocycle_upperTriangular_rep z).1 (twistedCocycle_upperTriangular_rep z).2.1 (twistedCocycle_upperTriangular_rep z).2.2
  refine gg_holds₂ p X hp _ _ J _ _ b _ _ (e' ▸ h) (fun s m => A.mp.ft ((e s).1 m).1) r (fun s m => n _ ((e s).1 m).2) (fun W m => ?_) _ h.2.1
  have := (fieldNaturality_holds p X hp _ _ _ _ _ (R 1 _ (twistedCocycle_character_rep z).1 (twistedCocycle_character_rep z).2.1 (twistedCocycle_character_rep z).2.2) W (mem_places_over_compl_of_mem_sheet h m)).2.2 _ 0 r ⟨∅, Set.finite_empty, fun s _ => by
    beta_reduce
    rw [smul_zero, NormedSpace.exp_zero]; exact (twistedCocycle_character_rep z).2.1⟩
  erw [this]
  simp
end ProPGrothendieck.HyperbolicCurves
