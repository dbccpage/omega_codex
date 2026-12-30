import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField NumberField.Units

private abbrev MM (K : Type) [Field K] := Additive ((𝓞 K)ˣ ⧸ torsion K)
private def mk' {K : Type} [Field K] (u : (𝓞 K)ˣ) : MM K := Additive.ofMul (QuotientGroup.mk u)
private theorem mk_surj {K : Type} [Field K] (m : MM K) : ∃ u, m = mk' u := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
  exact ⟨u, by simp [mk', hu]⟩
private theorem mk_mul {K : Type} [Field K] (u v : (𝓞 K)ˣ) : mk' (u * v) = mk' u + mk' v := rfl
private theorem mk_prod {K : Type} [Field K] (n : ℕ) (u : ℕ → (𝓞 K)ˣ) :
    mk' (∏ i ∈ Finset.range n, u i) = ∑ i ∈ Finset.range n, mk' (u i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, mk_mul, ih]
private def qq {K L : Type} [Field K] [Field L] (f : 𝓞 K →* 𝓞 L) : MM K →ₗ[ℤ] MM L :=
  (MonoidHom.toAdditive (QuotientGroup.map (torsion K) (torsion L) (Units.map f)
    (fun _ hx => (Units.map f).isOfFinOrder hx))).toIntLinearMap
private theorem qq_mk_eq_mk_unitsMap {K L : Type} [Field K] [Field L] (f : 𝓞 K →* 𝓞 L) (u) : qq f (mk' u) = mk' (Units.map f u) := rfl
private def lg0 (K : Type) [Field K] [NumberField K] : (𝓞 K)ˣ →* Multiplicative (InfinitePlace K → ℝ) where
  toFun u := Multiplicative.ofAdd fun w => w.mult * Real.log (w u)
  map_one' := by ext w; simp
  map_mul' u v := by
    ext w
    simp [Real.log_mul (pos_at_place u w).ne' (pos_at_place v w).ne', mul_add]
private def lg (K : Type) [Field K] [NumberField K] : MM K →+ (InfinitePlace K → ℝ) :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift (torsion K) (lg0 K) fun x hx => by
    ext w
    simp [lg0, (mem_torsion K).1 hx w])
private theorem logEmbedding_mk_apply₂ (K : Type) [Field K] [NumberField K] (u w) : lg K (mk' u) w = w.mult * Real.log (w u) := rfl
private theorem linearIndependent_lg_basisModTorsion (K : Type) [Field K] [NumberField K] : LinearIndependent ℝ fun i => lg K (basisModTorsion K i) := by
  classical
  refine LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ (Subtype.val : {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀} → _)) ?_
  have := ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)).linearIndependent
  refine (congrArg (fun v : Fin (rank K) → dirichletUnitTheorem.logSpace K => LinearIndependent ℝ v) ?_).mpr this
  funext i
  rw [Module.Basis.ofZLatticeBasis_apply, basisUnitLattice, Module.Basis.map_apply]
  obtain ⟨u, hu⟩ := mk_surj (basisModTorsion K i)
  simp only [Function.comp, hu]
  rfl

private def ad {G H : Type} [CommGroup G] [CommGroup H] (f : G →* H) : Additive G →ₗ[ℤ] Additive H :=
  (MonoidHom.toAdditive f).toIntLinearMap
private def ee (K : Type) [Field K] :
    (Additive (𝓞 K)ˣ ⧸ Submodule.torsion ℤ (Additive (𝓞 K)ˣ)) ≃ₗ[ℤ] MM K :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
    exact (QuotientGroup.eq_one_iff (N := torsion K) x.toMul).symm)).trans
    ((ad (QuotientGroup.mk' (torsion K))).quotKerEquivOfSurjective (QuotientGroup.mk'_surjective (torsion K)))
private theorem ee_mk_ofMul (K : Type) [Field K] (u : (𝓞 K)ˣ) :
    ee K (Submodule.Quotient.mk (Additive.ofMul u)) = mk' u := rfl

private theorem mul_natAbs_det_sub_one_add_sum_pow_eq (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [IsTotallyComplex F] (σ : L ≃ₐ[F] L) (n r : ℕ) (hn : n = Module.finrank F L)
    (ho : orderOf σ = n) (hr : Fintype.card (InfinitePlace F) = r + 1) (s : Module.End ℤ (MM L))
    (hs : s = qq (MulDistribMulAction.toMonoidHom (𝓞 L) σ)) :
    n * (LinearMap.det (s - 1 + ∑ i ∈ Finset.range n, s ^ i)).natAbs = n ^ (2 * (r + 1)) := by
  classical
  have h4 := holdsH4
  have h5 := holdsH5
  have : IsTotallyComplex L := isTotallyComplex_of_algebra F L
  obtain ⟨hfree, hcard⟩ := holdsH6 F L
  rw [← hn] at hcard
  have hn0 : 0 < n := hn ▸ Module.finrank_pos
  let π : Equiv.Perm (InfinitePlace L) := MulAction.toPermHom (L ≃ₐ[F] L) _ σ⁻¹
  let Θ : Module.End ℝ (InfinitePlace L → ℝ) := LinearMap.funLeft ℝ ℝ π
  have k4 := h4 (InfinitePlace L) π n (r + 1) hn0 (by rw [← map_pow, inv_pow, ← ho, pow_orderOf_eq_one, inv_one, map_one]) (by
    intro i x hx
    rw [← map_pow] at hx
    have := hfree _ x hx
    rw [inv_pow, inv_eq_one] at this
    rw [← ho]; exact orderOf_dvd_of_pow_eq_one this) (by rw [hcard, hr]) Θ (fun _ _ => rfl)
  have e1 : ∀ m, lg L (s m) = Θ (lg L m) := by
    intro m
    obtain ⟨u, rfl⟩ := mk_surj m
    funext w
    rw [hs]
    change lg L (mk' _) w = lg L (mk' u) (σ⁻¹ • w)
    rw [logEmbedding_mk_apply₂, logEmbedding_mk_apply₂, IsTotallyComplex.mult_eq, IsTotallyComplex.mult_eq]
    rfl
  have e2 : ∀ i m, lg L ((s ^ i) m) = (Θ ^ i) (lg L m) := by
    intro i m
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, e1, ih]
  have e3 : ∀ v, ∑ x, Θ v x = ∑ x, v x := fun v => Equiv.sum_comp π v
  have e4 : ∀ i v, ∑ x, (Θ ^ i) v x = ∑ x, v x := by
    intro i v
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, e3, ih]
  have k5 := h5 (InfinitePlace L) _ (MM L) (basisModTorsion L) (lg L) (s - 1 + ∑ i ∈ Finset.range n, s ^ i)
    (Θ - 1 + ∑ i ∈ Finset.range n, Θ ^ i) n (linearIndependent_lg_basisModTorsion L)
    (by rw [Fintype.card_fin, rank]; exact Nat.succ_pred_eq_of_pos Fintype.card_pos)
    (by
      intro m
      obtain ⟨u, rfl⟩ := mk_surj m
      exact sum_mult_mul_log u)
    (by
      intro m
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, map_add, map_sub, map_sum, e1, e2, Module.End.one_apply])
    (by
      intro v
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.one_apply, Pi.add_apply, Pi.sub_apply,
        Finset.sum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, e3]
      rw [Finset.sum_comm]
      simp [e4])
  rw [k5, abs_mul, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs] at k4
  exact_mod_cast k4

theorem herbrand_quotient_units_of_torsion : HerbrandQuotientTorsion → HerbrandQuotientUnits := by
  intro hq F L _ _ _ _ _ _ _ σ D N hσ hD hN
  classical
  set n := Module.finrank F L with hn
  have hn0 : 0 < n := Module.finrank_pos
  have ho : orderOf σ = n := by rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card (InfinitePlace F) = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let ac : (L ≃ₐ[F] L) → 𝓞 L →* 𝓞 L := fun g => MulDistribMulAction.toMonoidHom (𝓞 L) g
  let S : Module.End ℤ (Additive (𝓞 L)ˣ) := ad (Units.map (ac σ))
  have hS : ∀ (i : ℕ) u, (((S ^ i) u).toMul : 𝓞 L) = σ ^ i • (u.toMul : 𝓞 L) := by
    intro i u
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, mul_smul, ← ih]; rfl
  have hSD : S - 1 = ad D := by
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.sub_apply, sub_eq_iff_eq_add]
    exact Units.ext (hD u.toMul).symm
  have hfix : ∀ u ∈ D.ker, ∀ g : L ≃ₐ[F] L, g • (u : 𝓞 L) = u := by
    intro u hu g
    have h : σ ∈ MulAction.stabilizer (L ≃ₐ[F] L) (u : 𝓞 L) := by
      rw [MulAction.mem_stabilizer_iff, ← hD, (MonoidHom.mem_ker.1 hu), one_mul]
    exact (Subgroup.zpowers_le.2 h) (hσ g)
  have hdown : ∀ u ∈ D.ker, ∃ x : 𝓞 F, algebraMap (𝓞 F) (𝓞 L) x = u := by
    intro u hu
    obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) ((u : 𝓞 L) : L)).2
      fun g => congrArg (fun z : 𝓞 L => (z : L)) (hfix u hu g)
    have hi : IsIntegral ℤ x := by
      rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F L).injective, hx]
      exact (u : 𝓞 L).2
    exact ⟨⟨x, hi⟩, RingOfIntegers.ext hx⟩
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)
  have hker : LinearMap.ker (ad D) = LinearMap.range (ad (Units.map (algebraMap (𝓞 F) (𝓞 L)).toMonoidHom)) := by
    ext u
    constructor
    · intro hu
      obtain ⟨x, hx⟩ := hdown u.toMul hu
      obtain ⟨y, hy⟩ := hdown u.toMul⁻¹ (inv_mem hu)
      have h : x * y = 1 := hinj (by rw [map_mul, hx, hy, map_one, Units.mul_inv])
      exact ⟨Additive.ofMul (Units.mkOfMulEqOne x y h), Units.ext hx⟩
    · rintro ⟨x, rfl⟩
      change D (Units.map (algebraMap (𝓞 F) (𝓞 L)).toMonoidHom x.toMul) = 1
      refine mul_eq_right.1 (Units.ext ((hD _).trans (RingOfIntegers.ext ?_)))
      exact σ.commutes _
  have hrk : Module.finrank ℤ (LinearMap.ker (ad D)) = r := by
    rw [hker, LinearMap.finrank_range_of_inj (Units.map_injective hinj), finrank_eq, rank, hr]
    rfl
  have k := hq (Additive (𝓞 L)ˣ) S (ad N) ((ee L).symm.conjRingEquiv (qq (ac σ))) n hn0
    (LinearMap.ext fun u => Units.ext ((hS n u).trans (by rw [← ho, pow_orderOf_eq_one, one_smul]; rfl)))
    (LinearMap.ext fun u => Additive.toMul.injective (Units.ext ((hN u.toMul).trans (by
      rw [LinearMap.sum_apply, toMul_sum, Units.coe_prod, ← IsCyclic.image_range_orderOf hσ, ho, Finset.prod_image]
      · simp only [hS]
      · intro i hi j hj h
        exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hj) h))))
    (fun a => (ee L).symm_apply_apply (Submodule.Quotient.mk (S a)))
  have k6 := mul_natAbs_det_sub_one_add_sum_pow_eq F L σ n r hn ho hr _ rfl
  have kc : (ee L).symm.conjRingEquiv (qq (ac σ)) - 1 + ∑ i ∈ Finset.range n, (ee L).symm.conjRingEquiv (qq (ac σ)) ^ i =
      (ee L).symm.conjRingEquiv (qq (ac σ) - 1 + ∑ i ∈ Finset.range n, qq (ac σ) ^ i) := by
    simp only [map_add, map_sub, map_one, map_sum, map_pow]
  have kd : ∀ f, LinearMap.det ((ee L).symm.conjRingEquiv f) = LinearMap.det f :=
    fun f => LinearMap.det_conj f (ee L).symm
  rw [kc, kd, hSD, hrk] at k
  change D.range.relIndex N.ker * _ = _ * N.range.relIndex D.ker at k
  constructor
  · have hfg : D.ker.FG := by
      have : (LinearMap.ker (ad D)).FG := IsNoetherian.noetherian _
      exact (Subgroup.fg_iff_add_fg _).2 (Submodule.fg_toAddSubgroup this)
    intro h0
    refine (Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg hfg hn0.ne').relIndex_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left ?_ h0)
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u, Units.ext ((hN u).trans ?_)⟩
    simp only [hfix u hu, Finset.prod_const, Finset.card_univ, powMonoidHom_apply, Units.val_pow_eq_pow_val]
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < n * n ^ (2 * r) by positivity)
    calc _ = n * (D.range.relIndex N.ker * n ^ (2 * r)) := by ring
      _ = _ := by rw [k, ← mul_assoc, k6]; ring

end ProPGrothendieck.MeasureValuedCocycles
