import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FixedFormsEigenvalues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerWeights

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem m0_rk {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] {A B : Submodule R M} (ρ : M →ₗ[R] M) (a : Module.finrank R A = 2) (b : Module.finrank R B = 2)
    (m : ∀ l ∈ A, ρ l ∈ B) (i : ∀ l ∈ A, ρ l = 0 → l = 0) {ψ : M} (h : ψ ∈ B) : ∃ c : R, c ≠ 0 ∧ ∃ l ∈ A, c • ψ = ρ l := by
  by_contra n
  obtain ⟨v, li⟩ := exists_linearIndependent_of_le_finrank a.ge
  let r : A →ₗ[R] B := (ρ.domRestrict A).codRestrict B fun l => m l l.2
  have := ((li.map' r (LinearMap.ker_eq_bot'.2 fun l e => Subtype.ext (i l l.2 (congrArg Subtype.val e)))).finCons' ⟨ψ, h⟩ _ fun c y o e => by_contra fun c0 => by
    obtain ⟨l, rfl⟩ : y ∈ r.range := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩) o
    exact n ⟨c, c0, -l, (-l).2, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left (congrArg Subtype.val e)⟩).cardinal_le_rank
  rw [(Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2).2 b, Cardinal.mk_fin] at this
  exact absurd (Nat.cast_le.1 (show ((2 + 1 : ℕ) : Cardinal) ≤ (2 : ℕ) from this)) (by decide)
def m0_One (A : Matrix I I ℤ_[p]) : Prop := ∀ i j, ‖(A - 1) i j‖ ≤ (p : ℝ)⁻¹
theorem m0_ev {A : Matrix I I ℤ_[p]} (h : m0_One A) {β} (m : β ∈ spectrum ℂ_[p] ((zC p).mapMatrix A)) : ‖β - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨v, v0, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((Matrix.eval_charpoly _ β).symm.trans (Matrix.mem_spectrum_iff_isRoot_charpoly.1 m))
  obtain ⟨j, n⟩ := Function.ne_iff.1 v0
  obtain ⟨i, -, k⟩ := Finset.univ.exists_max_image (‖v ·‖) ⟨j, Finset.mem_univ j⟩
  have o : 0 < ‖v i‖ := (norm_pos_iff.2 n).trans_le (k j (Finset.mem_univ j))
  have : (β - 1) * v i = ∑ j, zC p ((A - 1) i j) * v j := by
    have := congrFun e i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero] at this
    simp [sub_mul, this, Matrix.one_apply, apply_ite (zC p), Matrix.mulVec, dotProduct]
  refine le_of_mul_le_mul_right ?_ o
  rw [← norm_mul, this]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j m => by
    rw [norm_mul, norm_zC]; exact mul_le_mul (h i j) (k j m) (norm_nonneg _) (by positivity)
theorem m0_lb (h2 : p ≠ 2) {B : Matrix I I ℤ_[p]} (h : m0_One B) : ∃ δ : ℝ, 0 < δ ∧ ∀ N, ∃ P : ℤ_[p][X],
    (∀ β ∈ spectrum ℂ_[p] ((zC p).mapMatrix B ^ p ^ N), (((X - 1) * P).map (zC p)).eval β = 0) ∧ ((p : ℝ)⁻¹ ^ N * δ) ^ Fintype.card I ≤ ‖P.eval 1‖ := by
  obtain ⟨δ, d0, d1, d⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ α ∈ spectrum ℂ_[p] ((zC p).mapMatrix B), α ≠ 1 → δ ≤ ‖α - 1‖ := by
    obtain ⟨δ, o, e⟩ := (((Matrix.finite_spectrum ((zC p).mapMatrix B)).eventually_all (l := nhdsWithin (0 : ℝ) (Set.Ioi 0)) (p := fun α δ => α ≠ 1 → δ ≤ ‖α - 1‖)).2 fun α _ => by
      by_cases a : α = 1
      · exact .of_forall fun _ n => (n a).elim
      · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (norm_pos_iff.2 (sub_ne_zero.2 a)))).mono fun _ o _ => o).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)).and self_mem_nhdsWithin) |>.exists
    exact ⟨δ, e.2, e.1, o⟩
  refine ⟨δ, d0, fun N => ?_⟩
  obtain ⟨P, q, p1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (B ^ p ^ N).charpoly_monic.ne_zero 1
  rw [dvd_iff_isRoot] at p1
  generalize rootMultiplicity 1 (B ^ p ^ N).charpoly = r at q
  have q' := (Matrix.charpoly_map _ (zC p)).trans (congrArg (Polynomial.map (zC p)) q)
  rw [← RingHom.mapMatrix_apply, map_pow] at q'
  have mo : P.Monic := ((monic_X_sub_C 1).pow r).of_mul_monic_left (q ▸ (B ^ p ^ N).charpoly_monic)
  refine ⟨P, fun β m => ?_, ?_⟩
  · have := (congrArg (eval β) q').symm.trans (Matrix.mem_spectrum_iff_isRoot_charpoly.1 m)
    simp only [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow, mul_eq_zero] at this ⊢
    exact this.imp_left fun o => by simpa using eq_zero_of_pow_eq_zero o
  have pi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hp.1.pos)
  have k0 : 0 ≤ (p : ℝ)⁻¹ ^ N * δ := by positivity
  rw [← norm_zC, ← eval_one_map, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (mo.map _), ← normHom_apply, map_multiset_prod, Multiset.map_map]
  refine (pow_le_pow_of_le_one k0 (mul_le_one₀ (pow_le_one₀ (by positivity) pi) d0.le d1) (show (P.map (zC p)).roots.card ≤ _ from (card_roots' _).trans (natDegree_map_le.trans ?_))).trans ?_
  · exact (natDegree_le_of_dvd (Dvd.intro_left _ q.symm) (B ^ p ^ N).charpoly_monic.ne_zero).trans (Matrix.charpoly_natDegree_eq_dim _).le
  rw [← Multiset.prod_replicate, ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => k0) fun β m => ?_
  have w := isRoot_of_mem_roots m
  have : β ∈ spectrum ℂ_[p] ((zC p).mapMatrix B ^ p ^ N) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 ((congrArg (eval β) q').trans (by simp [w.eq_zero]))
  rw [spectrum.map_pow_of_pos _ (pow_pos hp.1.pos N)] at this
  obtain ⟨α, a, rfl⟩ := this
  change _ ≤ ‖1 - α ^ p ^ N‖
  rw [norm_sub_rev, lifting_the_exponent_norm_pow_sub_one h2 (m0_ev h a), Nat.cast_pow, norm_pow, norm_prime_padicComplex₁₁]
  refine mul_le_mul_of_nonneg_left (d α a ?_) (by positivity)
  rintro rfl
  exact p1 (zC_injective (by simpa [eval_one_map] using w.eq_zero))
theorem aeval_eq_zero_of_spectrum_roots (h2 : p ≠ 2) {A : Matrix J J ℂ_[p]} {B : Matrix I I ℂ_[p]} (a : ∀ β ∈ spectrum ℂ_[p] A, ‖β - 1‖ ≤ (p : ℝ)⁻¹) (b : ∀ β ∈ spectrum ℂ_[p] B, ‖β - 1‖ ≤ (p : ℝ)⁻¹) {k : ℕ} (k0 : k ≠ 0) {d : ℂ_[p]}
    (h : ∀ j : ℕ, 2 - ((A ^ k) ^ j).trace = d * (2 - ((B ^ k) ^ j).trace)) {S S' F : ℂ_[p][X]} (s : S.Separable) (e : aeval A S = 0) (s' : S'.Separable) (e' : aeval (A ^ k) S' = 0)
    (f : F.eval 1 = 0) (g : ∀ β ∈ spectrum ℂ_[p] B, F.eval β = 0) : aeval A F = 0 := by
  have z := t2_lin h s' e' (F := (X - 1) * (B ^ k).charpoly) (c := 1) (by simp) (by simp)
  by_cases F0 : F = 0
  · simp [F0]
  have m := s.of_dvd (minpoly.dvd _ _ e)
  refine aeval_eq_zero_of_dvd_aeval_eq_zero ((IsAlgClosed.splits _).dvd_of_roots_le_roots m.ne_zero ((Multiset.le_iff_subset (nodup_roots m)).2 fun β o => (mem_roots F0).2 ?_)) (minpoly.aeval _ A)
  have u := Matrix.mem_spectrum_iff_isRoot_charpoly.2 ((isRoot_of_mem_roots o).dvd A.minpoly_dvd_charpoly)
  have : Nontrivial (Matrix J J ℂ_[p]) := not_subsingleton_iff_nontrivial.1 fun _ => by simp at u
  have v := spectrum.subset_polynomial_aeval _ ((X - 1) * (B ^ k).charpoly) ⟨_, spectrum.pow_mem_pow A k u, rfl⟩
  rw [z, spectrum.zero_eq] at v
  rcases mul_eq_zero.1 (eval_mul.symm.trans v) with w | w
  · obtain rfl : β = 1 := HyperbolicCurves.pow_injective_of_norm_sub_one_le h2 (a β u) (by simp) k0 (by simpa [sub_eq_zero] using w)
    exact f
  · have := Matrix.mem_spectrum_iff_isRoot_charpoly.2 w
    rw [spectrum.map_pow_of_pos _ k0.bot_lt] at this
    obtain ⟨γ, c, q⟩ := this
    exact HyperbolicCurves.pow_injective_of_norm_sub_one_le h2 (b γ c) (a β u) k0 q ▸ g γ c
variable {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {k : MulAut Y.Q} {l : I → Y.Q → ℤ_[p]} {x : I → Y.Q}
theorem m0_on (b : IsDualBasisOfForms U l x) (h : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom U f → f ∘ k = f) : m0_One (mx l x k) := fun i j => by
  have c : Continuous (PadicInt.toZMod (p := p)) := continuous_of_continuousAt_zero _ (tendsto_nhds_of_eventually_eq (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun a o =>
    (PadicInt.ker_toZMod.ge (PadicInt.mem_nonunits.2 (mem_ball_zero_iff.1 o))).trans (map_zero _).symm))
  have := congrFun (h (PadicInt.toZMod ∘ l i) ⟨c.comp (b.1 i).1.1, fun y o => by simp [(b.1 i).1.2.1 y o], fun y o z q => by simp [(b.1 i).1.2.2 y o z q]⟩) (x j)
  rw [← sub_eq_zero] at this
  have e : (mx l x k - 1) i j ∈ RingHom.ker PadicInt.toZMod := by rw [← b.one]; exact (map_sub _ _ _).trans this
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).2 (by rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod])
theorem pow_card_dvd_relIndex_of_dual_basis (b : IsDualBasisOfForms U l x) {n : ℕ} (h : ∀ y ∈ O, ∀ i, (p : ℤ_[p]) ^ n ∣ l i y) : (p ^ n) ^ Fintype.card I ∣ O.relIndex U := by
  let θ : U →* (I → Multiplicative (ZMod (p ^ n))) := .mk' (fun y i => .ofAdd (PadicInt.toZModPow n (l i y))) fun y z => funext fun i => by
    rw [Subgroup.coe_mul, (b.1 i).1.2.2 _ y.2 _ z.2, map_add]; rfl
  refine .trans (Eq.dvd ?_) (Subgroup.index_dvd_of_le (K := θ.ker) fun y m => funext fun i => (PadicInt.ker_toZModPow n).ge (Ideal.mem_span_singleton.2 (h y m i)))
  rw [Subgroup.index_ker, show θ.range = ⊤ from eq_top_iff.2 fun w _ => Pi.mulSingle_induction (· ∈ θ.range) w (one_mem _) (fun _ _ => mul_mem) fun i m => ⟨⟨x i, (b.1 i).2.1⟩ ^ m.toAdd.val, funext fun j => by
    rw [map_pow, Pi.pow_apply]
    by_cases e : j = i <;> simp [θ, (b.1 j).2.2, (b.1 i).2.2, e, ← ofAdd_nsmul]⟩]
  simp
end ProPGrothendieck.SO.C
