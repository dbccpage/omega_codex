import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.LayerCommutation

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
theorem transcendental_parameter_of_fibre {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {A X t S} (f : Z.IsBoundedFibreOverLine A X t S) : Transcendental (Qb p) t := by
  have := S.tr
  obtain ⟨e, -⟩ := f
  cases e
  exact this
theorem mulVec_sum_smul_eq_mulVec_mulVec_sum {C G m n : Type} [Field C] [Fintype G] [Fintype m] [Fintype n] {k : ℕ} {ρ : G → Matrix m m C} {ρ' : G → Matrix n n C} {A : Matrix n m C} {M d d' : Matrix m m C}
    (e : ∀ q, A * ρ q = ρ' q * A) (c : ∀ q α, ρ q *ᵥ (M *ᵥ α) = M *ᵥ (ρ q *ᵥ α)) (z : ∀ α, A *ᵥ (d' *ᵥ α) = A *ᵥ (M *ᵥ (d *ᵥ α))) (g : Fin k → m → C) (u : G × Fin k → C) :
    A *ᵥ ∑ y, u y • ρ y.1 *ᵥ (d' *ᵥ g y.2) = A *ᵥ (M *ᵥ ∑ y, u y • ρ y.1 *ᵥ (d *ᵥ g y.2)) := by
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← c, Matrix.mulVec_mulVec _ A, Matrix.mulVec_mulVec _ A, e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, z]
theorem chartFormLimit_of_chartFrameProjector : NormalisedFormsLimit → NormalisedFormsMoved → OpenGroupOverLine → C.GridRelationsBaseChange → C.RelationMatrixOfFrame → SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → SurfaceActionWeightCriterion.HomActionMatrixExists → SurfaceActionWeightCriterion.FibreAtEachPlace → PeriodMatrixExists → FIL → ChartFormLimit := by
  intro pjl pjt pjo jb nrm sy ro br amx fil p _ Y Z W _ G _ _ h r x t c ly hκ we ht hc X t₀ ρ F B R n hF hD
  have y := sy_ker_of_layer ly
  have h2 := two_le_of_isDeepLayerWithGenerators ly
  obtain ⟨ρ₀, mx, am⟩ := amx p Y.Q G Y.g h r x Y.pro ly ⟨_, _, Y.sf⟩
  obtain ⟨U, T, σ, hσ⟩ := ro p Y Z W _ h x y
  have b : ∀ V ∈ W.P, ∀ S, Z.IsBoundedFibreOverLine (W.De V) X t₀ S → ∀ Θ, W.X.IsSenOperatorAt σ V Θ → Θ * Θ = -Θ ∧ ∀ α, α ∈ S.CocycleValueSpan r.ker x 1 ↔ Θ *ᵥ (α ∘ finSumFinEquiv.symm) = 0 := fun V m S f Θ =>
    ((br p Y Z W V m (we V m).1 (we V m).2 X t₀ (transcendental_parameter_of_fibre f)).2 S f _ h x y).2.2 U T σ Θ hσ
  obtain ⟨T', d, P, fT, ap, hP⟩ := fil p W.X Y.odd c _ T σ hσ.1 (fun V m s hs e => hσ.2.2.2.2.1 V (hc V m).1 s (by
    have g := mem_Fx_insert_Cs_iff.1 hs
    rw [Fx_union_eq_inf]
    exact ⟨(hc V m).2 s (mem_Fx_insert_Cs_iff.2 ⟨apply_eq_self_of_mem_adjoin hs (ht ▸ IntermediateField.mem_adjoin_simple_self _ t), g.2⟩) e, mem_Fx_iff_forall_apply_eq.2 (by rintro _ ⟨a, rfl⟩; exact g.2 a)⟩) e)
    fun V m Θ s => by
      obtain ⟨S, ω, f, -⟩ := hF V (hc V m).1
      exact (b V (hc V m).1 S f Θ s).1
  have key : ∀ V ∈ W.P, ∃ A F', (∃ S, Z.IsBoundedFibreOverLine (W.De V) X t₀ S ∧ IsPulledBackChowForm S r x F' ∧ ∀ α, A *ᵥ α = 0 ↔ α ∈ S.CocycleValueSpan r.ker x 1) ∧ IsNormalisedPullback (F V) A F' ∧ F'.IsHomogeneous (4 * h - 4) ∧
      Function.Surjective A.mulVec ∧ ∀ q, A * ρ₀ q = (ρ V q).map (algebraMap _ _) * A := fun V m => by
    obtain ⟨S, ω, f, z⟩ := hF V m
    obtain ⟨A, F', a, u, o, s, k, e⟩ := am S ω _ _ z
    exact ⟨A, F', ⟨S, f, ⟨ω, _, _, A, z, a, u⟩, k⟩, u, o, s, e⟩
  choose! N F' hS hu ho hs he using key
  obtain ⟨H, hH⟩ := pjo p Y Z W G h r x t c ly hκ we ht hc U T' fT
  set D := A.PlacesOffFiniteSet (io p) t B ∩ A.vl (io p) t ⁻¹' R
  have dP : ∀ V ∈ D, V ∈ W.P := fun V m => (hc V (hD m)).1
  have hn : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  let d' : W.X.ValuationRings → GL (Ix h) ℂ_[p] := fun V => Units.map (Matrix.reindexAlgEquiv ℂ_[p] ℂ_[p] finSumFinEquiv.symm).toMonoidHom (d V)
  have d1 : ∀ V, (d' V).1 = (d V).1.submatrix finSumFinEquiv finSumFinEquiv := fun _ => rfl
  have sb : ∀ a b : Matrix (Fin (h + h)) (Fin (h + h)) ℂ_[p], a.submatrix finSumFinEquiv finSumFinEquiv - b.submatrix finSumFinEquiv finSumFinEquiv = (a - b).submatrix finSumFinEquiv finSumFinEquiv := fun _ _ => rfl
  refine ⟨H, projection_congr_of_eqOn (fun V m => jn_map_eq_of_intertwining jb h2 _ n (hu V (dP V m)) (hs V (dP V m)) (he V (dP V m)))
    (nrm p ℂ_[p] hn _ _ G (Ix h) H.toSubgroup D _ h _ n ρ₀ F' d' h2 (fun V m => ⟨ho V (dP V m), (hu V (dP V m)).1, (hu V (dP V m)).2.1, fun s m' => ?_⟩) (fun i j => ?_) ?_)⟩
  · obtain ⟨e, eU, -, eT, e1, eG, eV, eD⟩ := hH s m'
    have m2 := eD B R V m
    obtain ⟨S, f, cs, -⟩ := hS V (dP V m)
    obtain ⟨S', f', cs', k'⟩ := hS _ (dP _ m2)
    obtain ⟨a, ha⟩ := pjt p Y Z W G h r x t c ly hκ we ht hc X t₀ V (dP V m) e S S' _ _ e1 eG f (eV V ▸ f') cs cs'
    let M : Matrix (Ix h) (Ix h) ℂ_[p] := ((σ (W.π e)).map (zC p)).submatrix finSumFinEquiv finSumFinEquiv
    have hM : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → M *ᵥ (l ∘ x) = fun j => l (Z.κ e⁻¹ (x j)) := fun l z => funext fun j => (hσ.2.2.2.2.2 e eU l z j).symm
    have ki : (Z.κ e).symm = Z.κ e⁻¹ := (map_inv Z.κ e).symm
    have cm := rep_mulVec_comm_of_trivial_on_layer sy y eG (mx_of_mulVec_eq sy y (ki ▸ continuous_kappa_apply₄ e⁻¹) (hκ e) (ki ▸ hM)) mx
    obtain ⟨Θ, sn, kΘ⟩ := (hP _ (hD m2)).2.2.1
    have z : ∀ α, N (s • V) *ᵥ ((d' (s • V)).1 *ᵥ α) = N (s • V) *ᵥ (M *ᵥ ((d' V).1 *ᵥ α)) := fun α => by
      rw [eq_comm, ← sub_eq_zero, ← Matrix.mulVec_sub, k', (b _ (dP _ m2) S' f' Θ sn).2, kΘ, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, d1, d1,
        Matrix.submatrix_mul_equiv, sb, Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
        Matrix.mulVec_mulVec, eV, (hP V (hD m)).2.2.2 _ eT, Matrix.zero_mulVec]
    obtain ⟨w, hw⟩ := (hu _ (dP _ m2)).2.2
    refine ⟨a, fun g u => ?_⟩
    have al := mulVec_sum_smul_eq_mulVec_mulVec_sum (he _ (dP _ m2)) (fun q α => by obtain ⟨q, rfl⟩ := ly.1 q; exact cm q α) z g
    refine (hw _ _).trans ?_
    rw [al, al, ← hw]
    have := fun α β => ha _ _ (zc_hm_ker_and_hm_comp sy y α).1 (zc_hm_ker_and_hm_comp sy y β).1
    simp only [← hM _ (zc_hm_ker_and_hm_comp sy y _).1, (zc_hm_ker_and_hm_comp sy y _).2] at this
    exact this _ _
  · have a : ∀ ε > 0, ∃ f ∈ A.Rb (io p) D, ∀ V ∈ D, ‖(d' V).1 i j - f V‖ ≤ ε := fun ε o => by
      obtain ⟨f, -, ⟨⟨M, bd⟩, a⟩, -⟩ := ap (finSumFinEquiv i) (finSumFinEquiv j) ε o
      have q : ∀ V ∈ D, V ∈ c.Y := fun V m => ⟨(hD m).1, (hD m).2.1, (hD m).2.2.1⟩
      have v : ∀ V ∈ D, A.vl (io p) f V = W.X.ev V f := fun V m => vl_io_eq_ev (hD m).1 (bd V (q V m)).1
      exact ⟨_, ⟨f, rfl, fun V m => (bd V (q V m)).1, M, fun V m => by rw [v V m]; simpa using (bd V (q V m)).2⟩, fun V m => v V m ▸ a V (hD m)⟩
    refine ⟨?_, ⟨1, fun V m => (hP V (hD m)).1 _ _⟩, a⟩
    obtain ⟨f, ⟨_, -, -, bf⟩, a⟩ := a 1 one_pos
    simpa using A.isNormBoundedOn_add (f := fun V => (d' V).1 i j - f V) ⟨1, a⟩ bf
  · intro E _ _ _ _ _ ξ ξ' pt
    obtain ⟨V, m⟩ := A.pt_nonempty pt
    obtain ⟨S₀, -⟩ := hS V (dP V m)
    have : Nonempty (NodalCurveWithGroup p Y.Q Y.g) := ⟨S₀⟩
    choose! S f cs _ using hS
    exact pjl p Y Z W G h r x t c ly hκ we ht hc X t₀ S F' D hD (fun V m => ⟨f V (dP V m), cs V (dP V m)⟩) E ξ ξ' pt
end ProPGrothendieck.SurfaceActionLimitTower.J
