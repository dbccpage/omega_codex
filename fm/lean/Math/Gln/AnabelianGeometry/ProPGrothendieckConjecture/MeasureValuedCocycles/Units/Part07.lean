import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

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
private theorem logEmbedding_mk_apply (K : Type) [Field K] [NumberField K] (u w) : lg K (mk' u) w = w.mult * Real.log (w u) := rfl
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

theorem thH9 : H2 → H3 → H4 → H5 → H6 → H9 := by
  intro h2 h3 h4 h5 h6 F L _ _ _ _ _ _ _ _ hI
  classical
  have : IsTotallyComplex L := isTotallyComplex_of_algebra F L
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[F] L)
  obtain ⟨T, hT, hT2⟩ := h2 F L σ hσ hI
  obtain ⟨hfree, hcard⟩ := h6 F L
  set n := Module.finrank F L with hn
  have hn0 : 0 < n := Module.finrank_pos
  have ho : orderOf σ = n := by rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  let ac : (L ≃ₐ[F] L) → 𝓞 L →* 𝓞 L := fun g => MulDistribMulAction.toMonoidHom (𝓞 L) g
  let s : Module.End ℤ (MM L) := qq (ac σ)
  have hs : ∀ i u, (s ^ i) (mk' u) = mk' (Units.map (ac (σ ^ i)) u) := by
    intro i u
    induction i with
    | zero => exact congrArg mk' (Units.ext (by simp [ac]))
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, ih, qq_mk_eq_mk_unitsMap]
      congr 1; ext1; simp [ac, pow_succ', mul_smul]
  have hN : ∀ u, (∑ i ∈ Finset.range n, s ^ i) (mk' u) =
      qq (algebraMap (𝓞 F) (𝓞 L)).toMonoidHom (mk' (Units.map (RingOfIntegers.norm F) u)) := by
    intro u
    rw [LinearMap.sum_apply, qq_mk_eq_mk_unitsMap]
    simp only [hs]
    rw [← mk_prod]
    congr 1
    ext
    have e : algebraMap F L (Algebra.norm F ((u : 𝓞 L) : L)) = ∏ i ∈ Finset.range n, (σ ^ i) ((u : 𝓞 L) : L) := by
      rw [Algebra.norm_eq_prod_automorphisms, ← IsCyclic.image_range_orderOf hσ, ho, Finset.prod_image]
      intro i hi j hj h
      exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hj) h
    refine Eq.trans ?_ e.symm
    rw [Units.coe_prod, RingOfIntegers.coe_eq_algebraMap, map_prod]
    rfl
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card (InfinitePlace F) = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  have k3 := h3 (MM L) s n r (T.image mk') hn0 (by
    ext m
    obtain ⟨u, rfl⟩ := mk_surj m
    rw [hs, ← ho, pow_orderOf_eq_one]
    congr 2) (by
    have : LinearMap.range (∑ i ∈ Finset.range n, s ^ i) ≤ LinearMap.range (qq (algebraMap (𝓞 F) (𝓞 L)).toMonoidHom) := by
      rintro _ ⟨m, rfl⟩
      obtain ⟨u, rfl⟩ := mk_surj m
      exact ⟨_, (hN u).symm⟩
    refine (Submodule.finrank_mono this).trans ((LinearMap.finrank_range_le _).trans ?_)
    rw [finrank_modTorsion, rank, hr]; simp) (by
    intro m hm
    obtain ⟨u, rfl⟩ := mk_surj m
    rw [hN, qq_mk_eq_mk_unitsMap] at hm
    have h1 : IsOfFinOrder _ := (QuotientGroup.eq_one_iff (N := torsion L) _).1 hm
    have h2 := ((algebraMap (𝓞 L) L).toMonoidHom.comp (Units.coeHom _)).isOfFinOrder h1
    have h3 : IsOfFinOrder (Algebra.norm F ((u : 𝓞 L) : L)) :=
      (Function.Injective.isOfFinOrder_iff (f := (algebraMap F L).toMonoidHom) (algebraMap F L).injective).1 h2
    obtain ⟨t, ht, ε, hε⟩ := hT2 u h3
    refine ⟨mk' t, Finset.mem_image_of_mem _ ht, mk' ε, ?_⟩
    rw [← add_sub_assoc, eq_sub_iff_add_eq, qq_mk_eq_mk_unitsMap, ← mk_mul, ← mk_mul]
    congr 1
    exact Units.ext hε)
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
    change lg L (mk' _) w = lg L (mk' u) (σ⁻¹ • w)
    rw [logEmbedding_mk_apply, logEmbedding_mk_apply, IsTotallyComplex.mult_eq, IsTotallyComplex.mult_eq]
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
  have k6 : n * (LinearMap.det (s - 1 + ∑ i ∈ Finset.range n, s ^ i)).natAbs = n ^ (2 * (r + 1)) := by exact_mod_cast k4
  have k7 : n * n ^ (2 * r) * n ≤ n * n ^ (2 * r) * (T.image mk').card := by
    calc _ = n ^ (2 * (r + 1)) := by ring
      _ ≤ n * ((T.image mk').card * n ^ (2 * r)) := k6 ▸ Nat.mul_le_mul_left _ k3
      _ = _ := by ring
  exact (Nat.le_of_mul_le_mul_left k7 (by positivity)).trans (Finset.card_image_le.trans hT)
end ProPGrothendieck.MeasureValuedCocycles
