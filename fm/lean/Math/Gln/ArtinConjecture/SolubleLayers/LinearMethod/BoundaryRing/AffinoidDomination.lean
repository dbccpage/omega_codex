import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.WeightDivisor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
open Filter Topology IsUltrametricDist
noncomputable section
namespace ArtinSoluble.L.Chars
variable {p : ℕ} [hp : Fact p.Prime] {ι G C R : Type} [CommGroup G] [TopologicalSpace G] [NontriviallyNormedField C]
  [NormedCommRing R] [NormedAlgebra C R] {F F' : G → R} {M : ℝ}

variable (C F) in
def Dom : Prop := ∃ (U : Set (Chars G C)) (c : ℝ), Affinoid U ∧ 0 < c ∧ ∀ (s : Finset G) (a : G → R) (M : ℝ), 0 < M →
  (∀ χ ∈ U, ‖∑ g ∈ s, (χ g : C) • a g‖ ≤ M) → ‖∑ g ∈ s, F g * a g‖ ≤ c * M

namespace Dom

theorem congr (h : Dom C F) (e : ∀ g, F g = F' g) : Dom C F' := funext e ▸ h

theorem char (χ : Chars G C) (r : R) : Dom C fun g => (χ g : C) • r :=
  ⟨{χ}, ‖r‖ + 1, .singleton χ, by positivity, fun s a M _ h => by
    simpa [Finset.mul_sum] using norm_mul_le_of_le (lt_add_one ‖r‖).le (h χ rfl)⟩

theorem add (h : Dom C F) (k : Dom C F') : Dom C (F + F') := by
  obtain ⟨⟨U, c, hU, c0, h⟩, V, d, hV, d0, k⟩ := And.intro h k
  refine ⟨_, c + d, hU.union hV, by positivity, fun s a M M0 b => ?_⟩
  simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using
    norm_add_le_of_le (h s a M M0 fun χ m => b χ (.inl m)) (k s a M M0 fun χ m => b χ (.inr m))

theorem mul (h : Dom C F) (k : Dom C F') : Dom C (F * F') := by
  obtain ⟨⟨U, c, hU, c0, h⟩, V, d, hV, d0, k⟩ := And.intro h k
  refine ⟨_, c * d, hV.mul hU, by positivity, fun s a M M0 b => ?_⟩
  simp only [Pi.mul_apply, mul_assoc]
  refine h s _ _ (by positivity) fun χ m => ?_
  simp only [← mul_smul_comm]
  exact k s _ M M0 fun ψ n => by simpa [smul_smul] using b _ (Set.mul_mem_mul n m)

theorem of_finite {χ : Chars G C} (h : (Set.range fun g => (χ g : C)).Finite) (f : C → R) : Dom C fun g => f (χ g) := by
  classical
  have pol (P : Polynomial C) (r : R) : Dom C fun g => P.eval (χ g : C) • r := by
    induction P using Polynomial.induction_on' with
    | add _ _ a b => exact (a.add b).congr (by simp [add_smul])
    | monomial n c => exact (char (χ ^ n) (c • r)).congr (by simp [smul_smul, mul_comm])
  refine (Finset.sum_induction (s := h.toFinset) _ (Dom (G := G) (R := R) C) (fun _ _ a b => by exact a.add b) (by exact (char χ (0 : R)).congr (by simp))
    fun x _ => pol (Lagrange.basis h.toFinset id x) (f x)).congr fun g => ?_
  have m := h.mem_toFinset.2 ⟨g, rfl⟩
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem _ m]
  · exact (congrArg (· • _) (Lagrange.eval_basis_self (v := id) (Set.injOn_id _) m)).trans (one_smul C _)
  · exact fun x _ k => smul_eq_zero_of_left (Lagrange.eval_basis_of_ne (v := id) k m) _

variable [IsUltrametricDist C] [IsAlgClosed C] [IsUltrametricDist R]

theorem cauchy {n : ι → ℤ} (hn : n.Injective) {s : Finset ι} {a : ι → R} {t : C}
    (h : ∀ x : C, ‖x‖ = ‖t‖ → ‖∑ i ∈ s, x ^ n i • a i‖ ≤ M) {i} (hi : i ∈ s) : ‖t‖ ^ n i * ‖a i‖ ≤ M := by
  classical
  induction s using Finset.strongInduction generalizing a with | _ s ih
  obtain rfl | k := s.eq_singleton_or_nontrivial hi
  · simpa [norm_smul] using h t rfl
  obtain ⟨j, hj, ne⟩ := k.exists_ne i
  obtain ⟨z, z1, z2⟩ := Laurent.exists_rot C (hn.ne ne.symm)
  have := ih _ (Finset.erase_ssubset hj) (a := fun k => (z ^ n k - z ^ n j) • a k) (fun x hx => ?_) (Finset.mem_erase.2 ⟨ne.symm, hi⟩)
  · simpa only [norm_smul, z2, one_mul] using this
  refine Pow.sub_le (y := z ^ n j • ∑ i ∈ s, x ^ n i • a i) (h (z * x) (by simp [z1, hx])) (by simpa [norm_smul, z1] using h x hx) ?_
  rw [Finset.sum_erase _ (by simp), Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_zpow]; module

variable (C) in
theorem zpow [NormOneClass R] (o : G →ₜ* Multiplicative ℤ) (x : Rˣ) : Dom C fun g => (x ^ (o g).toAdd).val := by
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm C (max ‖x.val‖ ‖x⁻¹.val‖)
  rw [max_lt_iff] at ht
  have t0 := (norm_nonneg _).trans_lt ht.1
  refine ⟨{χ | ∃ y : C, (‖y‖ = ‖t‖ ∨ ‖y‖ = ‖t‖⁻¹) ∧ ∀ g, χ g = y ^ (o g).toAdd}, 1,
    ⟨fun g => ⟨max (‖t‖ ^ (o g).toAdd) (‖t‖⁻¹ ^ (o g).toAdd), ?_⟩, fun ε hε => ?_⟩, one_pos, fun s a M M0 h => ?_⟩
  · rintro χ ⟨y, h | h, e⟩ <;> simp [e, h]
  · filter_upwards [(map_continuous o).tendsto' 1 1 (map_one o) ((isOpen_discrete {1}).mem_nhds rfl)] with g (k : o g = 1) χ ⟨y, _, e⟩
    simp [e, k, hε.le]
  have fib (b : ℤ → R) : ∑ g ∈ s, b (o g).toAdd * a g = ∑ m ∈ s.image (o · |>.toAdd), b m * ∑ g ∈ s with (o g).toAdd = m, a g :=
    (Finset.sum_image' _ fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g k => by rw [(Finset.mem_filter.1 k).2]).symm
  rw [fib fun m => (x ^ m).val, one_mul]
  refine norm_sum_le_of_forall_le_of_nonneg M0.le fun m hm => ?_
  obtain ⟨u, hu, le⟩ : ∃ u : C, (‖u‖ = ‖t‖ ∨ ‖u‖ = ‖t‖⁻¹) ∧ ‖(x ^ m).val‖ ≤ ‖u‖ ^ m := by
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact ⟨t, .inl rfl, by simpa using (_root_.norm_pow_le _ n).trans (pow_le_pow_left₀ (norm_nonneg _) ht.1.le n)⟩
    · exact ⟨t⁻¹, .inr (norm_inv t), by simpa using (_root_.norm_pow_le _ n).trans (pow_le_pow_left₀ (norm_nonneg _) ht.2.le n)⟩
  refine (norm_mul_le_of_le le le_rfl).trans (cauchy Function.injective_id (a := fun m => ∑ g ∈ s with (o g).toAdd = m, a g) (fun y hy => ?_) hm)
  rw [← hy] at hu
  lift y to Cˣ using (norm_pos_iff.1 (by obtain h | h := hu <;> rw [h] <;> positivity : 0 < ‖y‖)).isUnit
  obtain ⟨χ, e⟩ : ∃ χ : Chars G C, ∀ g, χ g = (y : C) ^ (o g).toAdd :=
    ⟨.comp ⟨zpowersHom _ y, continuous_of_discreteTopology⟩ o, fun _ => Units.val_zpow_eq_zpow_val _ _⟩
  simpa only [e, Algebra.smul_def, ← fib, id] using h χ ⟨y, hu, e⟩

variable [NormedAlgebra ℚ_[p] C] [CompleteSpace C]

variable (C) in
theorem exists_radius (κ : Multiplicative ℤ_[p] →ₜ* Rˣ) : ∃ (t : C) (c : ℝ), ‖t‖ < 1 ∧ 1 ≤ c ∧ ∀ m, ‖((κ (.ofAdd 1) : R) - 1) ^ m‖ ≤ c * ‖t‖ ^ m := by
  let _ : Algebra ℤ_[p] R := ((algebraMap C R).comp ((algebraMap ℚ_[p] C).comp PadicInt.Coe.ringHom)).toAlgebra
  have : IsBoundedSMul ℤ_[p] R := .of_norm_smul_le fun a x => by
    change ‖algebraMap C R (algebraMap ℚ_[p] C a) * x‖ ≤ _
    rw [← Algebra.smul_def, norm_smul, norm_algebraMap']; rfl
  have lim : Tendsto (((κ (.ofAdd 1) : R) - 1) ^ ·) atTop (𝓝 0) := AddChar.tendsto_eval_one_sub_pow (p := p)
    (κ := ⟨fun a => (κ (.ofAdd a) : R), by simp, by simp⟩) (Units.continuous_val.comp (κ.continuous.comp continuous_ofAdd))
  generalize (κ (.ofAdd 1) : R) - 1 = y at lim
  obtain ⟨N, N0, hN⟩ := ((eventually_gt_atTop 0).and (lim.norm.eventually_lt_const (u := 1) (by simp))).exists
  have := Laurent.rim_neBot_of_pos p C one_pos
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ := ((Laurent.eventually_rim_lt_norm C one_pos).and
    (((Laurent.tendsto_norm_rim (C := C) 1).pow N).eventually_const_le (hN.trans_eq (one_pow N).symm))).exists
  obtain ⟨c, c1, hc⟩ := ((Set.finite_Iio N).image fun m => ‖y ^ m‖ / ‖t‖ ^ m).bddAbove.exists_ge 1
  refine ⟨t, c, t1, c1, fun m => ?_⟩
  induction m using Nat.strong_induction_on with | _ m ih
  obtain h | h := lt_or_ge m N
  · exact (div_le_iff₀ (by positivity)).1 (hc _ ⟨m, h, rfl⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  simpa only [pow_add, mul_assoc] using norm_mul_le_of_le (ih m (by omega)) ht

variable (C) in
theorem padic (π : G →ₜ* Multiplicative ℤ_[p]) (κ : Multiplicative ℤ_[p] →ₜ* Rˣ) : Dom C fun g => (κ (π g) : R) := by
  obtain ⟨t, c, t1, c1, hc⟩ := exists_radius C κ
  have hU := affinoid_ball (p := p) (G := Multiplicative ℤ_[p]) (C := C) t1
  refine ⟨_, c, hU.comp π, by positivity, fun s a M M0 h => ?_⟩
  have near (x : Multiplicative ℤ_[p]) (r : R) : ∀ᶠ y in 𝓝 x, ‖κ y * r - κ x * r‖ ≤ M ∧
      ∀ χ ∈ ball C .univ ‖t‖, ‖(χ y : C) • r - (χ x : C) • r‖ ≤ M := by
    obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt M0 ‖r‖
    filter_upwards [(((Units.continuous_val.comp (map_continuous κ)).tendsto x).mul_const r).eventually (eventually_norm_sub_lt _ M0),
      (continuous_id.div' (continuous_const (y := x))).tendsto' x 1 (by simp) (hU.equi ε hε)] with y h k
    refine ⟨h.le, fun χ m => le_trans ?_ lt.le⟩
    rw [← sub_smul, norm_smul, mul_comm]; gcongr
    simpa [div_sub_one, norm_eq_one] using k χ m
  have ex (g) : ∃ n : ℕ, ‖κ (.ofAdd (n : ℤ_[p])) * a g - κ (π g) * a g‖ ≤ M ∧ ∀ χ ∈ ball C .univ ‖t‖,
      ‖(χ (Multiplicative.ofAdd (n : ℤ_[p])) : C) • a g - (χ (π g) : C) • a g‖ ≤ M :=
    (PadicInt.denseRange_natCast.mem_nhds (continuous_ofAdd.tendsto (π g).toAdd (near (π g) (a g)))).imp fun _ h => h
  choose n n1 n2 using ex
  have e (n : ℕ) : Multiplicative.ofAdd (n : ℤ_[p]) = .ofAdd 1 ^ n := by rw [← ofAdd_nsmul, nsmul_one]
  simp only [e, map_pow, Units.val_pow_eq_pow_val] at n1 n2
  obtain ⟨P, hP⟩ : ∃ P : Polynomial R, ∀ x, ∑ m ∈ P.support, x ^ m * P.coeff m = ∑ g ∈ s, (x + 1) ^ n g * a g := by
    refine ⟨∑ g ∈ s, (.X + 1) ^ n g * .C (a g), fun x => ?_⟩
    simp only [mul_comm (x ^ _)]
    exact Polynomial.eval_eq_sum.symm.trans (by simp [Polynomial.eval_finset_sum])
  refine Pow.sub_le (x := ∑ m ∈ P.support, ((κ (.ofAdd 1) : R) - 1) ^ m * P.coeff m)
    (norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m hm => ?_)
    ((norm_sum_le_of_forall_le_of_nonneg (s := s) M0.le fun g _ => n1 g).trans (le_mul_of_one_le_left M0.le c1)) (by simp [hP])
  refine (norm_mul_le_of_le (hc m) le_rfl).trans ?_
  rw [mul_assoc, ← zpow_natCast]; gcongr
  refine cauchy Nat.cast_injective (fun x hx => ?_) hm
  obtain ⟨χ, e, b⟩ := exists_of_free (p := p) (g := fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p]))
    (fun _ => ⟨.id _, rfl, by simp⟩) (fun _ => x + 1) (by simpa [hx])
  have b := b ‖t‖ (norm_nonneg _) (by simp [hx])
  exact Pow.add_le (norm_sum_le_of_forall_le_of_nonneg (s := s) M0.le fun g _ => n2 g χ b) (h _ ⟨χ, b, rfl⟩) (by simp [Algebra.smul_def, hP, e ()])

variable (C) in
theorem pi {n : ℕ} (π : G →ₜ* Multiplicative (Fin n → ℤ_[p])) (κ : Multiplicative (Fin n → ℤ_[p]) →ₜ* Rˣ) : Dom C fun g => (κ (π g) : R) := by
  let j (i : Fin n) : Multiplicative ℤ_[p] →ₜ* Multiplicative (Fin n → ℤ_[p]) :=
    ⟨(AddMonoidHom.single (fun _ => ℤ_[p]) i).toMultiplicative, continuous_single (A := fun _ => ℤ_[p]) i⟩
  refine (Finset.prod_induction (s := .univ) _ (Dom (G := G) (R := R) C) (fun _ _ a b => by exact a.mul b) (by exact (char (1 : Chars G C) (1 : R)).congr (by simp))
    fun i _ => padic C ((IsFiniteZpModule.coord i).comp π) (κ.comp (j i))).congr fun g => ?_
  have e : ∏ i, j i (IsFiniteZpModule.coord i (π g)) = π g := Finset.univ_sum_single (π g).toAdd
  rw [Finset.prod_apply, ← e, map_prod, Units.coe_prod]; rfl

open Vec.CoefficientExtension₂ in
variable (p) in
include hp in
theorem units [NormOneClass R] {K : Type} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (j : K →+* C) (hj : Continuous j) (δ : Kˣ →ₜ* Rˣ) : Dom C fun g => (δ g : R) := by
  have := zpFinite p K
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨w, w1, hw⟩ := exists_unif p K
  have inj {m n : ℤ} (e : ‖(w : K)‖ ^ m = ‖(w : K)‖ ^ n) : m = n := zpow_right_injective₀ w.norm_pos w1.ne e
  have ex (u : Kˣ) : ∃ n : ℤ, ‖(w : K)‖ ^ n = ‖(u : K)‖ := by
    obtain ⟨n, a, b⟩ := exists_mem_Ico_zpow u.norm_pos ((one_lt_inv₀ w.norm_pos).2 w1)
    rw [zpow_add_one₀ (by simp), lt_mul_inv_iff₀ w.norm_pos] at b
    refine ⟨-n, (inv_zpow' _ _).symm.trans (a.eq_of_not_lt fun a => b.not_ge ?_)⟩
    have := hw ((w : K)⁻¹ ^ n / u)
    rw [norm_div, norm_zpow, norm_inv, div_lt_one u.norm_pos, div_le_iff₀' u.norm_pos] at this
    exact this a
  choose o' ho using ex
  have o0 (u : Kˣ) (k : ‖(u : K)‖ = 1) : o' u = 0 := inj (by rw [ho, k, zpow_zero])
  let o₁ : Kˣ →* Multiplicative ℤ := .mk' (fun u => .ofAdd (o' u)) fun u v =>
    show o' (u * v) = o' u + o' v from inj (by rw [zpow_add₀ w.norm_pos.ne', ho, ho, ho, Units.val_mul, norm_mul])
  have nb : ∀ᶠ u in 𝓝 1, u ∈ U K := (isOpen_U K).mem_nhds (one_mem (U K))
  let o : Kˣ →ₜ* Multiplicative ℤ := ⟨o₁, continuous_of_continuousAt_one o₁
    (EventuallyEq.continuousAt (y := 1) (nb.mono fun u k => o0 u (Pow.norm_of_sub_one k)))⟩
  let v : Kˣ →ₜ* Kˣ := ContinuousMonoidHom.id _ / .comp ⟨zpowersHom _ w, continuous_of_discreteTopology⟩ o
  have hv (u) : v u = u / w ^ o' u := (div_eq_mul_inv _ _).symm
  obtain ⟨π, hπ⟩ := exists_retract p K
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) (U K)
  have : Finite (CommGroup.torsion (U K)) := inferInstance
  generalize CommGroup.torsion (U K) = T at e this
  let H := Multiplicative (Fin n → ℤ_[p])
  let q : Kˣ →ₜ* H := (ContinuousMonoidHom.snd T H).comp ((e : U K →ₜ* T × H).comp π)
  let s : H →ₜ* Kˣ := (incl K).comp ((e.symm : T × H →ₜ* U K).comp (.inr T H))
  let τ : Chars Kˣ K := ContinuousMonoidHom.id _ / s.comp q
  have τ1 : ∀ᶠ u in 𝓝 1, τ u = 1 := by
    filter_upwards [nb, ((map_continuous e).comp (map_continuous π)).fst.tendsto' 1 1 (by simp) ((isOpen_discrete {1}).mem_nhds rfl)]
      with u h (k : (e (π u)).1 = 1)
    rw [Chars.div_apply, div_eq_one]
    change u = (e.symm (1, (e (π u)).2)).1
    rw [← k, Prod.mk.eta, e.symm_apply_apply, hπ ⟨u, h⟩]
  let i : Metric.sphere (0 : K) 1 →ₜ* Kˣ := ⟨unitSphereToUnits K, Continuous.of_coeHom_comp (f := unitSphereToUnits K) continuous_subtype_val⟩
  obtain ⟨N, N0, hN⟩ := (isOfFinOrder_of_eventually (χ := τ.comp i) (((map_continuous i).tendsto' 1 1 (map_one i)).eventually τ1)).exists_pow_eq_one
  let J : Chars Kˣ C := ofHom (j.toMonoidHom.comp (Units.coeHom K)) (hj.comp Units.continuous_val)
  obtain ⟨l, hl⟩ := (j.injective.comp Units.val_injective).hasLeftInverse
  have fin := of_finite (χ := J.comp (τ.comp v)) ((Polynomial.nthRootsFinset N (1 : C)).finite_toSet.subset
    (Set.range_subset_iff.2 fun u => (Polynomial.mem_nthRootsFinset N0 _).2 ?_)) fun x => (δ (l x) : R)
  · refine ((fin.mul (pi C (q.comp v) (δ.comp s))).mul (zpow C o (δ w))).congr fun u => ?_
    change (δ (l ((j ∘ Units.val) (τ (v u)))) * δ (s.comp q (v u)) * δ w ^ o' u).val = _
    rw [hl, ← map_mul, Chars.div_apply, div_mul_cancel, ← map_zpow, ← map_mul]
    simp only [ContinuousMonoidHom.id_toFun, hv, div_mul_cancel]
  obtain ⟨x, hx⟩ : ∃ x, i x = v u := ⟨⟨v u, by simp [hv, ho]⟩, Units.ext rfl⟩
  have : τ (v u) ^ N = 1 := by simpa [hx] using congr($hN x)
  change (J (τ (v u)) ^ N).val = 1
  rw [← map_pow, this, map_one]; rfl

end Dom
end ArtinSoluble.L.Chars
