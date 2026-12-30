import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.Main

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles NormedSpace Filter
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {S : Set X.Ω} {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℤ_[p]}
theorem g_rc (tr : Transcendental (Qb p) t) (fB : B.Finite) (r : X.IsFixingGroupRep S ρ) (u : X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ)) : IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)) (cx X ρ) := by
  have l : X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ≤ X.PointwiseFixingSubgroup S := Fx_le_Fx_of_subset Set.subset_union_left
  have o : ∀ {s}, ρ s = 1 → cx X ρ s = 1 := fun h => by rw [cx, h]; exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨tr, fB, Fx_le_Fx_of_subset Set.subset_union_right, o r.2.1, fun s a s' b => ?_, fun ε e => ?_, fun V m s a b => ⟨mem_Fx_iff_forall_apply_eq.2 fun x k => ?_, o (u V m s a b).2⟩⟩
  · rw [cx, r.2.2.1 s (l a) s' (l b), Matrix.map_mul]
  · obtain ⟨T, f, h⟩ := r.2.2.2 ε e
    refine ⟨S ∪ T, r.1.union f, fun s a => ⟨Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) a, fun i j => ?_⟩⟩
    have : cx X ρ s - 1 = (ρ s - 1).map (zC p) := ((map_sub (zC p).mapMatrix (ρ s) 1).trans (by rw [map_one]; rfl)).symm
    rw [this, Matrix.map_apply, norm_zC₂]
    exact h s (Fx_le_Fx_of_subset (Set.subset_union_right.trans Set.subset_union_left) a) i j
  · exact k.elim (mem_Fx_iff_forall_apply_eq.1 (u V m s a b).1 x) fun k => mem_Fx_iff_forall_apply_eq.1 a x (.inr k)
def g_res {c c' : AnnulusChart X} (M : CompletedChartRing c) (hY : c'.Y = c.Y) (hO : c'.UnramifiedElements = c.UnramifiedElements) (hG : c'.G ≤ c.G) : CompletedChartRing c' :=
  have b : c'.Rb = c.Rb := by simp only [AnnulusChart.Rb, AnnulusChart.Bd, hY, hO]
  { A := M.A
    ac := MulSemiringAction.compHom _ (Subgroup.inclusion hG)
    e := fun V => M.e ⟨V.1, hY.le V.2⟩
    k := M.k
    j := M.j
    nm := fun a r => (M.nm a r).trans ⟨fun h _ => h _, fun h V => h ⟨V.1, hY.ge V.2⟩⟩
    eq := fun s _ _ a h => M.eq (Subgroup.inclusion hG s) _ _ a h
    ek := fun _ z => M.ek _ z
    ej := fun f h _ => M.ej f (b ▸ h) _
    de := b ▸ M.de }
theorem chart_kummer_cocycle_eq_mul {c c' : AnnulusChart X} {e : ℕ} (h : ∀ m, c'.τ m ^ e = c.τ m) {s : X.Au} (hs : s ∈ c'.G) : c.κ s = e * c'.κ s := kummerCocycle_unique c <| (Km_iff_apply_tau_eq_rootOfUnity_mul c).2 fun m => by
  have q : ∀ k : ℕ, rootOfUnityPadicPow X m (k * c'.κ s) = rootOfUnityPadicPow X m (c'.κ s) ^ k := fun k => by
    induction k with
    | zero => simp [rootOfUnityPadicPow_zero]
    | succ k i =>
      have := rootOfUnityPadicPow_add_cyclotomicChar_mul (X := X) m (k * c'.κ s) (c'.κ s) 1
      rw [map_one, Units.val_one, one_mul, i] at this
      rw [Nat.cast_succ, add_mul, one_mul, this, pow_succ']; rfl
  rw [← h, map_pow, (Km_iff_apply_tau_eq_rootOfUnity_mul c').1 (kummerCocycle_spec c' hs) m, q, mul_pow, map_pow]
theorem g_ne {c : AnnulusChart X} {V : X.ValuationRings} {D : Derivation (Qb p) X.Ω X.Ω} (hV : V ∈ c.Y0) (hD : D t = 1) {a b : Qb p} (e : t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) : X.ev V (D (c.τ 0) / c.τ 0) ≠ 0 := by
  have n := tower_tau_ne_zero c 0
  have z : ∀ a, D (X.c a) = 0 := fun a => D.map_algebraMap a
  have hb := c_mem_valuationSubring hV.1 b
  obtain ⟨y, m, k⟩ : ∃ y ∈ V, D (c.τ 0) / c.τ 0 * y = 1 := by
    rcases e with e | e <;> rw [e] at hD
    · simp only [map_add, z, Derivation.leibniz, smul_eq_mul, mul_zero, add_zero, zero_add] at hD
      exact ⟨_, mul_mem hb hV.2.1, by field_simp; linear_combination hD⟩
    · simp only [map_add, z, Derivation.leibniz_div, smul_eq_mul, mul_zero, zero_add, zero_sub] at hD
      exact ⟨_, neg_mem (mul_mem hb (inv_mem_and_ev_inv hV.1 hV.2.1 hV.2.2.2).1), by field_simp at hD ⊢; linear_combination hD⟩
  intro o
  have := place_ev_mul hV.1 (hf2_mem hV hD e) m
  rw [k, o, placeValue_one hV.1, zero_mul] at this
  exact one_ne_zero this
theorem exists_sen_operators_on_chart (hp : p ≠ 2) (tr : Transcendental (Qb p) t) (fB : B.Finite) (hρ : X.IsFixingGroupRep S ρ) (u : X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ)) (c : AnnulusChart X) (y : c.Y0 ⊆ X.PP t Bᶜ) {a b : Qb p}
    (ab : t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) : ∃ Θ θ : X.ValuationRings → Matrix (Fin n) (Fin n) ℂ_[p], (∀ i j, ∀ η > 0, (∃ f, c.IsApproximatedBy₂ (Θ · i j) η f) ∧ ∃ f, c.IsApproximatedBy₂ (θ · i j) η f) ∧
    ∀ V ∈ c.Y0, Θ V * θ V = θ V * Θ V + θ V ∧ (∃ β : ℂ_[p], X.IsSenOperatorAt ρ V (Θ V + β • θ V)) ∧ ∃ γ : ℂ_[p], γ ≠ 0 ∧ th X t (cx X ρ) V = γ • θ V := by
  classical
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hU : X.IsUnramifiedAtPlaces S ρ (c.τ 0) c.Y0 := fun V m s hs => u V (y m) s (by
    obtain ⟨h1, h2⟩ := mem_Fx_insert_Cs_iff.1 hs
    refine mem_Fx_insert_Cs_iff.2 ⟨?_, h2⟩
    rcases ab with e | e <;> rw [e] <;> simp [h1, h2])
  obtain ⟨e, c', pe, hτ, hY, hY0, hO, h⟩ := ch_holds₂ p X hp c n S ρ ∅ (p : ℝ)⁻¹ hρ hU Set.finite_empty (Set.empty_subset _) (by positivity)
  obtain ⟨M0⟩ := mo_holds₂ p X hp c
  have hG : c'.G ≤ c.G := fun s a => mem_chartGroup_iff_fixes_coord.2 (by rw [← hτ, map_pow, mem_chartGroup_iff_fixes_coord.1 a])
  let M := g_res M0 hY hO hG
  obtain ⟨k, T, sT, fT, -, ok, -, h⟩ := (h M).exists
  let i := c'.G.subtype.comp ((X.PointwiseFixingSubgroup T).subgroupOf c'.G).subtype
  have ts := ok.top M cp_holds₂ i fun _ => rfl
  obtain ⟨d, θ, Θ, ⟨f1, f2, f3, f4⟩, hb⟩ := h _ i rfl fun _ => rfl
  have f2 := f2 (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  let F : Matrix (Fin n) (Fin n) M.A → X.ValuationRings → Matrix (Fin n) (Fin n) ℂ_[p] := fun a V => if h : V ∈ c'.Y then (M.e ⟨V, h⟩).mapMatrix (d.1 * a * d⁻¹.1) else 0
  have ap : ∀ A a b, ∀ η > 0, ∃ f, c.IsApproximatedBy₂ (F A · a b) η f := fun A a b η h => by
    obtain ⟨_, ⟨f, hf, rfl⟩, l⟩ := M.de.exists_dist_lt ((d.1 * A * d⁻¹.1) a b) h
    refine ⟨f, hf.2.imp fun _ h V hV => h V (hY ▸ hV), fun V hV => ?_⟩
    have m : V ∈ c'.Y := hY ▸ Y0_subset_Y hV
    have := (M.nm _ _).1 ((dist_eq_norm _ _).symm.trans_le l.le) ⟨V, m⟩
    rw [map_sub, M.ej f hf] at this
    simp only [F, dif_pos m]
    exact this
  refine ⟨F Θ, F θ, fun a b η h => ⟨ap _ a b η h, ap _ a b η h⟩, fun V hV => ?_⟩
  have m : V ∈ c'.Y := hY ▸ Y0_subset_Y hV
  simp only [F, dif_pos m]
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add]; congr 1
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc Θ, f2]; noncomm_ring
  · obtain ⟨β, hβ⟩ := be_holds p X hp c' V (hY0 ▸ hV)
    exact ⟨-β, senOperator_at_place ex_holds₂ la_holds₂ hp M fT ts m (M.e ⟨V, m⟩).mapMatrix (fun _ _ _ => rfl) d θ Θ _ (fun t => Matrix.ext fun a b => M.ek _ _) f1 f2 f4 (fun a b => (hb a b).2) hβ⟩
  obtain ⟨θ0, h0, uq⟩ := hu_holds p X hp t B _ n _ (g_rc tr fB hρ u) V (y hV)
  obtain ⟨-, -, -, -, -, -, D, -, -, -, hD, -⟩ := id h0
  have e0 : (e : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun o => pe (o ▸ dvd_zero p)
  refine ⟨(X.ev V (D (c.τ 0) / c.τ 0) : Qb p) * algebraMap ℚ_[p] _ (e : ℚ_[p])⁻¹, mul_ne_zero ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 (g_ne hV hD ab)) ((map_ne_zero _).2 (inv_ne_zero e0)),
    (uq _ (Classical.epsilon_spec ⟨_, h0⟩)).trans (uq _ ?_).symm⟩
  refine ⟨c, M0, ⟨V, Y0_subset_Y hV⟩, insert (c'.τ 0) T, d.1, (e : ℚ_[p])⁻¹ • θ, D, rfl, hV, fT.insert _, hD, ⟨a, b, ab⟩,
    ((Matrix.isUnit_iff_isUnit_det _).1 (d.isUnit.map (M.e ⟨V, m⟩).mapMatrix)).ne_zero, ?_, fun s hs => ?_⟩
  · have : ((d.1 * (e : ℚ_[p])⁻¹ • θ).map (M.e ⟨V, m⟩)) = algebraMap ℚ_[p] ℂ_[p] (e : ℚ_[p])⁻¹ • ((M.e ⟨V, m⟩).mapMatrix (d.1 * θ * d⁻¹.1) * (M.e ⟨V, m⟩).mapMatrix d.1) := by
      rw [← map_mul, Units.inv_mul_cancel_right, Matrix.mul_smul]
      exact Matrix.ext fun a b => (eval_padic_smul M _ _ _).trans (Algebra.smul_def _ _)
    rw [Matrix.smul_mul, mul_smul]
    exact congrArg _ this.symm
  · have s1 : s.1 ∈ c'.G := mem_chartGroup_iff_fixes_coord.2 (mem_Fx_iff_forall_apply_eq.1 hs _ (.inl (.inl rfl)))
    let σ : (X.PointwiseFixingSubgroup T).subgroupOf c'.G := ⟨⟨s, s1⟩, Fx_le_Fx_of_subset ((Set.subset_insert _ _).trans Set.subset_union_left) hs⟩
    have ka : (c.κ s : ℚ_[p]) • (e : ℚ_[p])⁻¹ • θ = (c'.κ s : ℚ_[p]) • θ := by
      rw [smul_smul, chart_kummer_cocycle_eq_mul hτ s1]; congr 1; push_cast; field_simp
    refine ⟨Matrix.ext fun a b => (G_smul_padic_smul_comm M0 s _ _).trans (congrArg _ (congrFun (congrFun (f1 σ).1 a) b)), fun a b => ?_, ?_⟩
    · refine (congrArg norm (congrFun (congrFun ka a) b)).trans_le ((norm_smul_le (c'.κ s : ℚ_[p]) (θ a b)).trans ((mul_le_mul_of_nonneg_left (hb a b).2.1 (norm_nonneg _)).trans ?_))
      rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) (ts.kn σ)
    · have := f4 σ 0 (by simp) (by
        have : X.χ s.1 = 1 := by rw [ClosedCurveField.χ, MonoidHom.comp_apply, res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset Set.subset_union_right hs), map_one]
        show _ = ((X.χ s.1 : ℤ_[p]) : ℚ_[p])
        simp [this])
      rw [PadicInt.coe_zero, zero_smul, exp_zero, mul_one] at this
      exact this.trans (congrArg (fun x => d.1 * exp x) ka.symm)
end ProPGrothendieck.SO.G
