import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.PrincipalDivisorDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.PoleOrders.RiemannRoch

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem relIndex_inf_inf_right {G : Type} [Group G] (J H S : Subgroup G) : (J ⊓ S).relIndex (H ⊓ S) = J.relIndex (H ⊓ S) := by
  rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right J, inf_assoc, inf_eq_right.2 (inf_le_right : H ⊓ S ≤ S)]
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {M : IntermediateField (Qb p) X.Ω} [Algebra.IsAlgebraic M X.Ω]
theorem poleOrder_M (j : A.J = X.PointwiseFixingSubgroup M) : (M : Set X.Ω) = s3M A := by
  have := isGalois_of_isAlgebraic_ambient (L := M)
  refine Set.ext fun z => ⟨fun h s m => mem_Fx_iff_forall_apply_eq.1 (j.le m) z h, fun h => ?_⟩
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2 fun γ => h (fixingAutInclusion M γ) (j.ge ((fixingAutInclusion_range M).le ⟨γ, rfl⟩))
  exact e ▸ y.2
variable [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
theorem s3O_ord_of_comap_eq (hp : p ≠ 2) (j : A.J = X.PointwiseFixingSubgroup M) {b : Place (Qb p) M} {W : X.ValuationRings} (e : W.comap (algebraMap M _) = b.1) {z : M} (z0 : z ≠ 0) : s3O A W z (ord b z) := by
  have v := (pl_iff_exists_place_comap_eq₂ W).2 ⟨b, e⟩
  obtain ⟨u, a, u0, -⟩ := exists_uniformizer_stabilizer_mem_group A hp v
  rw [s3_o1 a]
  obtain ⟨u, rfl⟩ : ∃ y : M, (y : X.Ω) = u := ⟨⟨u, (poleOrder_M j).ge a.1⟩, rfl⟩
  have me : ∀ z : M, W.valuation z ≤ 1 ↔ 0 ≤ ord b z := fun z => by
    rw [ValuationSubring.valuation_le_one_iff, ← mem_iff_ord, ← e]; rfl
  have dv : ∀ y z : M, y ≠ 0 → z ≠ 0 → (W.valuation y ≤ W.valuation z ↔ ord b z ≤ ord b y) := fun y z y0 z0 => by
    rw [← sub_nonneg (a := ord b y), ← ord_div b y0 z0, ← me, ← div_le_one₀ (zero_lt_iff.2 (by simpa using z0)), ← map_div₀]; rfl
  have u1 : u ≠ 0 := fun e => u0 (by simp [e])
  have lt : ∀ z : M, z ≠ 0 → (W.valuation z < 1 ↔ 0 < ord b z) := fun z z0 => by
    have := dv 1 z one_ne_zero z0
    rw [ord_one, OneMemClass.coe_one, map_one] at this
    rw [← not_le, this, not_le]
  obtain ⟨t, t0, t1⟩ := exists_ord_eq b 1
  have h1 := (dv t u t0 u1).1 (a.2.2 t ((poleOrder_M j).le t.2) ((lt t t0).2 (by omega)))
  have h2 := (lt u u1).1 a.2.1
  have o : ord b (u ^ ord b z) = ord b z := by rw [ord_zpow, show ord b u = 1 by omega, mul_one]
  rw [← map_zpow₀]
  refine Eq.trans ?_ (congrArg W.valuation (map_zpow₀ (algebraMap M X.Ω) u _))
  exact le_antisymm ((dv z _ z0 (zpow_ne_zero _ u1)).2 o.le) ((dv _ z (zpow_ne_zero _ u1) z0).2 o.ge)
theorem onePoleHighOrderZero_holds : OnePoleHighOrderZero := by
  intro p _ X hp A
  obtain ⟨M, g, gn, j⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  refine ⟨gen (Qb p) M, fun V V' v v' nc N => ?_⟩
  obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 v
  obtain ⟨b', e'⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V').1 v'
  have ne : b ≠ b' := fun h => by
    obtain ⟨s, a, c⟩ := (comap_eq_comap_iff_exists_smul_eq (L := M) V V').1 (by rw [e, e', h])
    exact nc s (j.ge a) c
  obtain ⟨f, m, n, f0, Nm, m1, nm, o', o1, o2, oV, un⟩ := exists_function_one_pole_maximal_zero ne N
  have hM := poleOrder_M j
  have fJ : ∀ s ∈ A.J, s (f : X.Ω) = f := fun s a => mem_Fx_iff_forall_apply_eq.1 (j.le a) f f.2
  have ht : Transcendental (Qb p) (f : X.Ω) := fun al => by
    obtain ⟨c, h⟩ := const_of_algebraic ((isAlgebraic_algebraMap_iff (algebraMap M X.Ω).injective).1 al)
    rw [h, ord_const] at o'
    omega
  have le : A.J ≤ X.PointwiseFixingSubgroup (insert (f : X.Ω) X.ConstantField₃) := fun s a => mem_Fx_insert_Cs_iff.2 ⟨fJ s a, s3_cs a⟩
  have cg := lp_cg padicSimpson_w0 p X hp M f f.2 ht (j ▸ s3_g A)
  have vl : ∀ {W : X.ValuationRings} {c : Place (Qb p) M}, W.comap (algebraMap M _) = c.1 → ∀ u, IsUniformiserIn X M W u → W.valuation (f : X.Ω) = W.valuation u ^ ord c f :=
    fun h u hu => s3O_ord_of_comap_eq hp j h f0 u (hM ▸ hu)
  have po : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → (f : X.Ω) ∉ W → ∃ s ∈ A.J, s • V = W := fun W w nW => by
    obtain ⟨c, ec⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) W).1 w
    by_cases h : c = b
    · obtain ⟨s, a, r⟩ := (comap_eq_comap_iff_exists_smul_eq (L := M) V W).1 (by rw [e, ec, h])
      exact ⟨s, j.ge a, r⟩
    · have : f ∈ W.comap (algebraMap M X.Ω) := ec ▸ (mem_iff_ord c f).2 (oV c h)
      exact absurd this nW
  obtain ⟨⟨u', hu'⟩, -, q'⟩ := cg V' v'
  have h' : V'.valuation (f : X.Ω) = V'.valuation u' ^ m := by
    have := vl e' u' hu'
    rwa [o', zpow_natCast] at this
  refine ⟨f, m, ht, fun s a => mem_Fx_singleton_iff.2 (fJ s a), ⟨v', (mem_and_ev_eq_iff_valuation_sub_c_lt_one v' (a := 0)).2 ?_⟩, po, Nm, ?_, ?_, fun g ng gV ⟨s, sJ, sV⟩ => ?_⟩
  · rw [map_zero, sub_zero, h']
    exact pow_lt_one₀ zero_le hu'.2.1 (by omega)
  · rw [← (((q' u' hu').2.2 f f.2 m h').2 (by omega)).1, relIndex_inf_inf_right, j]
  · obtain ⟨⟨u, hu⟩, -, q⟩ := cg V v
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = -ord b f := ⟨(-ord b f).toNat, Int.toNat_of_nonneg (by omega)⟩
    have h : V.valuation (f : X.Ω)⁻¹ = V.valuation u ^ r := by
      rw [map_inv₀, vl e u hu, ← zpow_natCast, hr, zpow_neg]
    have c := (((q u hu).2.2 (f : X.Ω)⁻¹ (inv_mem f.2) r h).2 (by omega)).1
    have fx : X.PointwiseFixingSubgroup (insert (f : X.Ω)⁻¹ X.ConstantField₃) = X.PointwiseFixingSubgroup (insert (f : X.Ω) X.ConstantField₃) := Subgroup.ext fun s => by
      rw [mem_Fx_insert_Cs_iff, mem_Fx_insert_Cs_iff, map_inv₀, inv_inj]
    rw [fx, relIndex_inf_inf_right, ← j] at c
    have nV : (f : X.Ω) ∉ V := fun i => by
      have := (mem_iff_ord b f).1 (e ▸ (show f ∈ V.comap (algebraMap M X.Ω) from i))
      omega
    rw [relIndex_eq_relIndex_of_transitive (K := X.PointwiseFixingSubgroup (insert (f : X.Ω) X.ConstantField₃) ⊓ MulAction.stabilizer _ V) inf_le_left fun g a => ?_, c]
    · omega
    obtain ⟨s, sJ, sV⟩ := po (g⁻¹ • V) (Pl_smul_valuationSubring v _) fun i => nV (apply_mem_smul_valuationSubring_iff.1 (((mem_Fx_insert_Cs_iff.1 (inv_mem a)).1).symm ▸ i))
    exact ⟨s, sJ, mul_mem a (le sJ), show (g * s) • V = V by rw [mul_smul, sV, smul_inv_smul]⟩
  · obtain ⟨y, hy⟩ : ∃ y : M, (y : X.Ω) = g f := ⟨⟨g f, hM.ge ((apply_mem_levelField_iff_of_normalizes ng _).2 fJ)⟩, rfl⟩
    have y0 : y ≠ 0 := fun i => f0 (by
      have : g (f : X.Ω) = 0 := by rw [← hy, i]; rfl
      exact Subtype.ext ((map_eq_zero g).1 this))
    have tr : ∀ (W : X.ValuationRings) (c c' : Place (Qb p) M), W.comap (algebraMap M _) = c.1 → (g • W).comap (algebraMap M _) = c'.1 → ord c' y = ord c f := fun W c c' ec ec' =>
      order_at_place_unique hp ((pl_iff_exists_place_comap_eq₂ _).2 ⟨c', ec'⟩) (s3O_ord_of_comap_eq hp j ec' y0) (by rw [hy]; exact (s3_mv ng).2 (s3O_ord_of_comap_eq hp j ec f0))
    have gV' : g • V' = s⁻¹ • V' := by rw [eq_inv_smul_iff, ← mul_smul, sV]
    obtain ⟨c, hc⟩ := un y
      (by rw [tr V' b' b' e' (by rw [gV']; exact ((comap_eq_comap_iff_exists_smul_eq V' (s⁻¹ • V')).2 ⟨s⁻¹, inv_mem (j.le sJ), rfl⟩).trans e'), o'])
      (by rw [tr V b b e (gV.symm ▸ e)]; exact o1) fun c nb => by
        obtain ⟨W, ec⟩ := exists_valuationSubring_extension (algebraMap M X.Ω) c.1
        obtain ⟨c', ec'⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) (g⁻¹ • W)).1 (Pl_smul_valuationSubring ((pl_iff_exists_place_comap_eq₂ W).2 ⟨c, ec⟩) _)
        rw [tr (g⁻¹ • W) c' c ec' (by rw [smul_inv_smul, ec])]
        refine oV c' fun i => nb ?_
        obtain ⟨s', a, r⟩ := (comap_eq_comap_iff_exists_smul_eq (L := M) V (g⁻¹ • W)).1 (by rw [ec', e, i])
        refine Subtype.ext (ec.symm.trans (((comap_eq_comap_iff_exists_smul_eq V W).2 ⟨g * s' * g⁻¹, j.le ((ng.1 s').2 (j.ge a)), ?_⟩).trans e))
        rw [mul_smul, mul_smul, inv_smul_eq_iff.2 gV.symm, r, smul_inv_smul]
    exact ⟨c, by rw [← hy, hc]; rfl⟩
end ProPGrothendieck.CurvesOverTowers
