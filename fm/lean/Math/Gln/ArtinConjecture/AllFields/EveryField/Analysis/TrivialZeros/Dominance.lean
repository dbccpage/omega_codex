import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.TestVectorLimit
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Density
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.TrivialZeros
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K] {s : Bool}
  {B V : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] {T : Set (GL (Fin N) K)} {m : Emb p K → ℤ} {Ψ ρ : GL (Fin N) K → B} {P : Par N}
local notation "𝔦" => algebraMap (NormalClosureIntegers K) ℂ_[p]

theorem cycPow_mul (k) (a b : Kˣ) : cycPow k (a.val * b.val) = cycPow k a.val * cycPow k b.val := by
  have ne (z : Kˣ) := (z.isUnit.map (Algebra.norm ℚ_[p])).ne_zero
  have e (z : Kˣ) : (EF.Op.cyc z.val : ℚ_[p]) = Algebra.norm ℚ_[p] z.1 / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] z.1).valuation :=
    Function.invFun_eq (f := fun z : ℤ_[p] => (z : ℚ_[p])) ⟨⟨_, by
      rw [norm_div, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation (ne z)]; exact div_self_le_one _⟩, rfl⟩
  rw [cycPow, cycPow, cycPow, ← map_mul, mul_zpow, ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
  refine congrArg _ (PadicInt.ext ?_)
  rw [PadicInt.coe_mul, e, e, e, Units.val_mul, map_mul, Padic.valuation_mul (ne _) (ne _), zpow_add₀ (NeZero.ne _), div_mul_div_comm]

theorem cycPow_one (k) : cycPow k (1 : K) = 1 := ClassicalWeights.inc_inj (by rw [ClassicalWeights.inc_cycPow norm_one, one_zpow, map_one, map_one])

variable (T) in
def IsCut : Prop := ∃ U, IsClopen U ∧ (∀ x ∈ T, ∀ i j, ‖x i j‖ ≤ 1) ∧ ∀ x, x ∈ T ↔ x.val ∈ U

theorem cut_plus (o) : IsCut (plus N K o) := ⟨CofactorAnalyticity.IntegralNearTriangularSet N K o, CofactorAnalyticity.isClopen_pl_and_orientedIwahoriSet.1, fun _ h => h.1, fun _ => .rfl⟩
theorem cut_J (P : Par N) : IsCut (P.J K : Set (GL (Fin N) K)) := ⟨CofactorAnalyticity.OrientedIwahoriSet N K P.o, CofactorAnalyticity.isClopen_pl_and_orientedIwahoriSet.2, fun _ h => (CofactorAnalyticity.ori_mem_iw_iff.1 h).1.1, fun _ => CofactorAnalyticity.ori_mem_iw_iff⟩
theorem IsCut.diff {T'} : IsCut T → IsCut T' → IsCut (T \ T') := fun ⟨_, a, b, c⟩ ⟨_, a', _, c'⟩ => ⟨_, a.diff a', fun x h => b x h.1, fun x => (c x).and (c' x).not⟩

theorem IsCut.under (t : IsCut T) (s h) : ∃ h', ∀ c (f : GL (Fin N) K → V), Under (doms N K s h) c f → Under (doms N K s h') c (T.indicator f) := by
  obtain ⟨U, cl, le, e⟩ := t
  have cc : IsCc ((U ∩ DistributionRules.box 0 0).indicator fun _ : Matrix (Fin N) (Fin N) K => (1 : ℂ_[p])) :=
    ⟨DistributionRules.lc_indicator (cl.inter (DistributionRules.isClopen_box 0 0)) (.const _), .intro (DistributionRules.isCompact_box 0 0) fun _ k => Set.indicator_of_notMem (fun h => k h.2) _⟩
  obtain ⟨h', l, k⟩ := ((eventually_ge_atTop h).and (under_cc (s := s) cc fun x => (norm_indicator_le_norm_self _ _).trans norm_one.le)).exists
  refine ⟨h', fun c f u => BoundedFunctionSets.of_eq ((BoundedFunctionSets.under_doms_smul k (u.under_doms_mono l)).mono (one_mul _).le) fun x => ?_⟩
  by_cases m : x ∈ T
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem, one_smul]
    exact ⟨(e x).1 m, fun i j => by rw [Matrix.zero_apply, sub_zero, pow_zero]; exact le x m i j⟩
  · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem fun h => m ((e x).2 h.1), zero_smul]

variable (s T m Ψ) in
def Sing : Prop := ∃ h c : ℕ, ∀ (d : GL (Fin N) K →₀ NormalClosureIntegers K) (e : ℕ), ↑d.support ⊆ T →
  (∀ g ∈ doms N K s h, ‖d.sum fun x a => algebraMap _ ℂ_[p] a * algHom m x.det * g x‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) → (p : B) ^ e ∣ d.sum fun x a => Polynomial.C a • Ψ x

theorem sub_le (hρ : P.IsSub ρ) : ∃ c : ℕ, ∀ (I : Type) (S : Finset I) (Q : I → (NormalClosureIntegers K)[X]) (y : I → GL (Fin N) K) (e : ℕ), (∀ i ∈ S, y i ∈ mon K N) →
    (∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), ‖∑ i ∈ S, (Q i).aeval ω.w * f (ω.mul (y i))‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) → (p : B) ^ e ∣ ∑ i ∈ S, Q i • ρ (y i) :=
  hρ.le.imp fun c h I S Q y e mem le => by
    have := h (∑ i ∈ S, .single (y i) (Q i)) e (fun x m => by
      obtain ⟨i, a, b⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum m)
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset b) ▸ mem i a) fun f ω =>
      (congrArg norm (Overconvergence.sum_single (Polynomial.aeval ω.w).toRingHom S Q y fun x => f (ω.mul x))).trans_le (le f ω)
    simpa only [← Finsupp.linearCombination_apply, map_sum, Finsupp.linearCombination_single] using this

theorem sing_of (hρ : P.IsSub ρ) (y : GL (Fin N) K → GL (Fin N) K) (mem : ∀ x ∈ T, y x ∈ mon K N) {h r}
    (u : ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), Under (doms N K P.s h) r (T.indicator fun x => f (ω.mul (y x)) / algHom m x.det)) : Sing P.s T m fun x => ρ (y x) := by
  obtain ⟨c, k⟩ := sub_le hρ
  obtain ⟨n, hn⟩ := (BoundedFunctionSets.le_pow p r).exists
  refine ⟨h, c + n, fun d e sub le => k _ d.support _ y e (fun x h => mem x (sub h)) fun f ω => ?_⟩
  refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl fun x m => ?_))
    ((BoundedFunctionSets.elim ((u f ω).mono hn) d.support (fun x => 𝔦 (d x) * algHom m x.det) id (by positivity) le).trans_eq ?_)
  · rw [id, Set.indicator_of_mem (sub m), Polynomial.aeval_C, smul_eq_mul, mul_assoc, mul_div_cancel₀ _ (Units.ne_zero _)]
  · rw [← add_assoc, pow_add _ _ n, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (NeZero.ne _), one_pow, mul_one]

theorem sub_sep (hρ : P.IsSub ρ) (v : B) (h : ∀ n : ℕ, (p : B) ^ n ∣ v) : v = 0 := hρ.complete.haus v fun n => SModEq.zero.2 ((Diag.mem_iff_dvd _).2 (h n))

theorem sub_centre (hρ : P.IsSub ρ) (h0 : algebraMap (NormalClosureIntegers K)[X] B .X = 0) {z : Kˣ} (hz : ‖z.val‖ ≤ 1) :
    ρ (dg N 0 z) = algebraMap (NormalClosureIntegers K)[X] B (.C ((∏ σ, integralEmbedding σ z.val) ^ ∑ i, P.𝒱.hw i)) := sub_eq_zero.1 <| sub_sep hρ _ fun e => by
  obtain ⟨c, k⟩ := sub_le hρ
  obtain ⟨Q, n⟩ := exists_near_pw_prod_embIn (s := P.s) BoundaryVector.two z (e + c)
  have ac := Crit.act_centre (N := N) (𝒱 := P.𝒱) BoundaryVector.two hz n
  generalize (∏ σ, integralEmbedding σ z.val) ^ ∑ i, P.𝒱.hw i = a at ac
  have A := k Bool .univ (cond · 1 (-(.C a * Q))) (cond · (dg N 0 z) 1) e (by rintro (_ | _) _; exacts [one_mem _, stepDiagonal_mem_monoid hz]) fun f ω => by
    have := (Crit.pow_dvd_iff.1 ((ac f).imp fun _ => sub_eq_of_eq_add')) ω
    simp only [Fintype.sum_bool, cond, map_one, one_mul, map_neg, neg_mul, ← sub_eq_add_neg]
    rw [← Crit.act_apply BoundaryVector.two (stepDiagonal_mem_monoid hz), ← Crit.act_apply BoundaryVector.two (one_mem _), show Crit.act P.s P.𝒱 1 f = f from (Crit.isAct (K := K) (s := P.s) (𝒱 := P.𝒱) BoundaryVector.two).one f]; exact this
  obtain ⟨b, hb⟩ : (p : NormalClosureIntegers K) ^ e ∣ 1 - Q.coeff 0 := (pow_dvd_pow _ (e.le_add_right c)).trans <| BoundaryVector.dvd_iff.2 <| by
    rw [map_sub, map_one, Polynomial.coeff_zero_eq_aeval_zero']
    simpa [pw] using n 0 (by simp)
  have E : algebraMap (NormalClosureIntegers K)[X] B (.C a) = algebraMap _ B (.C a * Q + (p ^ e * .C (a * b) - .X * (.C a * Q.divX))) := congrArg _ <| by
    have := congrArg Polynomial.C hb
    simp only [map_sub, map_one, map_mul, map_pow, map_natCast] at this ⊢
    linear_combination .C a * this + .C a * Q.X_mul_divX_add
  rw [E, map_add, map_sub, map_mul _ (Polynomial.X : (NormalClosureIntegers K)[X]), h0, zero_mul, sub_zero, map_mul _ (_ ^ e), map_pow, map_natCast, ← sub_sub]
  refine dvd_sub ?_ (dvd_mul_right _ _)
  simpa only [Fintype.sum_bool, cond, Algebra.smul_def, map_one, one_mul, hρ.one, mul_one, map_neg, ← sub_eq_add_neg] using A

theorem Sing.under [Algebra (NormalClosureIntegers K) B] [IsScalarTower (NormalClosureIntegers K) (NormalClosureIntegers K)[X] B] (sg : Sing s T m Ψ) (t : IsCut T) :
    ∃ h c, ∀ l : B →ₗ[NormalClosureIntegers K] NormalClosureIntegers K, Under (doms N K s h) c fun x => (algHom m x.det).val⁻¹ * T.indicator (fun x => 𝔦 (l (Ψ x))) x := by
  obtain ⟨h, c, k⟩ := sg
  obtain ⟨h', u⟩ := t.under (V := ℂ_[p]) s h
  refine ⟨h', (p : ℝ) ^ (c + 1) * 1, fun l => BoundedFunctionSets.smul_comp (f := T.indicator fun x => 𝔦 (l (Ψ x)))
    (𝔅 := (fun g : _ → ℂ_[p] => T.indicator fun x => (algHom m x.det).val * g x) '' doms N K s h) (BoundedFunctionSets.of_normalClosureIntegers_sharp (K := K) ?_ fun d r r0 le => ?_) _ id zero_le_one ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ x
    by_cases mem : x ∈ T
    · obtain ⟨a, e, ha⟩ := exists_pow_mul_eq_algebraMap_of_mem_doms g hg x
      obtain ⟨n, b, hb⟩ := CritCl.exists_eq_algebraMap_mul_inv_prime_pow (K := K) (a := algHom m x.det) (algHom_apply m _ ▸ prod_mem fun σ _ => zpow_mem (CritCl.emb_mem _ _) _)
      refine ⟨a * b, e + n, ?_⟩
      have : (p : ℂ_[p]) ≠ 0 := NeZero.ne _
      beta_reduce
      rw [Set.indicator_of_mem mem, map_mul, ← ha, hb, pow_add, inv_pow]; field_simp
    · exact ⟨0, 0, by simp [mem]⟩
  · have fl (f : GL (Fin N) K → ℂ_[p]) : (d.sum fun x a => 𝔦 a * T.indicator f x) = (d.filter (· ∈ T)).sum fun x a => 𝔦 a * f x := by
      rw [Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ T <;> simp [h]
    replace k (e) := k (d.filter (· ∈ T)) e fun x h => (Finset.mem_filter.1 h).2
    simp only [Set.forall_mem_image, smul_eq_mul, fl, ← mul_assoc] at le ⊢
    generalize d.filter (· ∈ T) = d at k le
    have : (d.sum fun x a => 𝔦 a * 𝔦 (l (Ψ x))) = 𝔦 (l (d.sum fun x a => Polynomial.C a • Ψ x)) := by
      simp only [Finsupp.sum, map_sum, ← Polynomial.algebraMap_eq, algebraMap_smul, l.map_smul, smul_eq_mul, map_mul]
    rw [this]
    generalize (d.sum fun x a => Polynomial.C a • Ψ x) = v at k
    by_contra! lt
    have p1 := BoundedFunctionSets.one_lt p
    obtain ⟨e, a, b⟩ := exists_nat_pow_near_of_lt_one (lt.trans_le' (by positivity)) ((BoundaryVector.dvd_iff (e := 0) (a := l v)).1 (by simp) |>.trans_eq (pow_zero _))
      (by positivity) (inv_lt_one_of_one_lt₀ p1)
    obtain ⟨y, rfl⟩ := k (e + 1) fun g hg => (le hg).trans <| by
      rw [add_assoc, add_comm 1, pow_add, inv_pow _ (c + 1), le_mul_inv_iff₀ (by positivity), mul_comm]; exact lt.le.trans b
    exact a.not_ge (BoundaryVector.dvd_iff.1 ⟨l y, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]⟩)
  · rintro _ ⟨g, hg, rfl⟩
    exact BoundedFunctionSets.of_eq (u _ _ (.of_mem hg)) fun x => by by_cases h : x ∈ T <;> simp [h]
end ArtinAllFields.EF.An.TrivialZeros
