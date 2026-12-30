import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Iwasawa MC Submodule
variable {p : ℕ} [Fact p.Prime] {B B' G X Y ι ι' : Type} [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B'] [CommGroup G] [TopologicalSpace G]
  [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y] [Fintype ι] [Fintype ι'] {U : OpenSubgroup G} {N : Subgroup G}

theorem co_add (μ ν : 𝔸 B G) (g k) : co (μ + ν) U g k = co μ U g k + co ν U g k := by
  rw [co, map_add]; exact (𝕆.isLinear_coeff k).map_add _ _

theorem co_sum (μ : ι → 𝔸 B G) (g k) : co (∑ i, μ i) U g k = ∑ i, co (μ i) U g k :=
  map_sum (AddMonoidHom.mk' (fun μ : 𝔸 B G => co μ U g k) fun _ _ => co_add ..) _ _

theorem co_smul (b : B) (μ : 𝔸 B G) (g k) : co (algebraMap B _ b * μ) U g k = b * co μ U g k := by
  rw [co, Iwasawa.algebraMap_apply, coeff_proj_algebraMap_mul, ← Algebra.smul_def]; exact (𝕆.isLinear_coeff k).map_smul _ _

theorem coeff_measureMap (f : B →+* B') [IsLocalHom f] (μ : 𝔸 B G) (g k) : co (measureRingMap f μ) U g k = f (co μ U g k) := by
  rw [co, measureRingMap, coeff_proj_mapCoeff, 𝕆.coeff_map, co]

theorem measureMap_comp {A : Type} [CommRing A] [IsCNL A] (f : A →+* B) [IsLocalHom f] (π : B →+* B') [IsLocalHom π] (μ : 𝔸 A G) :
    measureRingMap π (measureRingMap f μ) = measureRingMap (π.comp f) μ := ext_coeff fun U q => by simp only [measureRingMap, coeff_proj_mapCoeff, 𝕆.map_map]

theorem coeff_mul {A Q : Type} [CommRing A] [CommGroup Q] [Fintype Q] (x y : MonoidAlgebra A Q) (q) : (x * y).coeff q = ∑ a, x.coeff a * y.coeff (a⁻¹ * q) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b h k => simp [add_mul, h, k, Finset.sum_add_distrib]
  | single a b => simp [Finsupp.single_apply]

theorem coeff_push {A : Type} [CommRing A] (e : G →ₜ* G) (μ : Iwasawa A G) (g) :
    (Iwasawa.proj U (push A e μ)).coeff (e g : G ⧸ U.toSubgroup) = (Iwasawa.proj (U.comap e.toMonoidHom e.continuous) μ).coeff (QuotientGroup.mk g) := by
  rw [proj_push e _ U (mem_of_mem_comap e U)]
  induction Iwasawa.proj (U.comap e.toMonoidHom e.continuous) μ using Level.induction with
  | add _ _ a b => rw [map_add]; exact congrArg₂ (· + ·) a b
  | single x a =>
    rw [levelMap_single]; simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_congr (by rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]; rfl) rfl rfl

theorem coeff_push_zero {A : Type} [CommRing A] (e : G →ₜ* G) (μ : Iwasawa A G) {q} (h : ∀ g, (e g : G ⧸ U.toSubgroup) ≠ q) : (Iwasawa.proj U (push A e μ)).coeff q = 0 := by
  rw [proj_push e _ U (mem_of_mem_comap e U)]
  induction Iwasawa.proj (U.comap e.toMonoidHom e.continuous) μ using Level.induction with
  | add _ _ a b => rw [map_add]; exact (congrArg₂ (· + ·) a b).trans (add_zero 0)
  | single x a => rw [levelMap_single]; simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (h x)]

def comb (μ : ι → 𝔸 B G) (x : ι → X) (U : OpenSubgroup G) (g : G) (k : ℤ) : X := ∑ i, co (μ i) U g k • x i

theorem map_comb (L : X →ₗ[B] Y) (μ : ι → 𝔸 B G) (x g k) : L (comb μ x U g k) = comb μ (fun i => L (x i)) U g k := by
  simp only [comb, map_sum, map_smul]

theorem rel_mul {y : ι → 𝕆 B} {x : ι → X} (h : ∀ k, ∑ i, (y i).coeff k • x i = 0) (z : 𝕆 B) (k) : ∑ i, (z * y i).coeff k • x i = 0 := by
  wlog fin : Module.Finite B X generalizing X
  · have := @this (span B (Set.range x)) _ _ (fun i => ⟨x i, subset_span ⟨i, rfl⟩⟩) (fun k => Subtype.ext (by simpa using h k))
      (.span_of_finite B (Set.finite_range x))
    simpa using congrArg Subtype.val this
  refine (Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := X) _ (maximalIdeal.isMaximal B).ne_top).le ((Submodule.mem_iInf _).2 fun e => ?_)
  obtain ⟨a, ha⟩ := BoundaryRing₂.tends z e
  obtain ⟨b, hb⟩ := eventually_atBot.1 (eventually_all.2 fun i => 𝕆.exists_iff.1 ⟨y i, fun _ => rfl⟩ e)
  have := Submodule.sum_mem (t := .univ) _ fun i _ => smul_mem_smul (𝕆.coeff_mul ha (fun k l => hb k (le_of_lt l) i) k) (mem_top (R := B) (x := x i))
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul] at this
  rw [Finset.sum_comm] at this
  simpa only [← Finset.smul_sum, h, smul_zero, Finset.sum_const_zero, sub_zero] using this

variable (B N) in
def coefs (a : OpenSubgroup G → G → ℤ → X) : Submodule B X := span B {x | ∃ U g k, N ≤ U.toSubgroup ∧ a U g k = x}

theorem mem_coefs {a : OpenSubgroup G → G → ℤ → X} (l : N ≤ U.toSubgroup) (g k) : a U g k ∈ coefs B N a := subset_span ⟨U, g, k, l, rfl⟩

theorem coefs_le {a : OpenSubgroup G → G → ℤ → X} {V : Submodule B X} (h : ∀ U g k, N ≤ U.toSubgroup → a U g k ∈ V) : coefs B N a ≤ V :=
  span_le.2 fun _ ⟨U, g, k, l, e⟩ => e ▸ h U g k l

theorem comb_mem (μ : ι → 𝔸 B G) (x : ι → X) (g k) : comb μ x U g k ∈ span B (Set.range x) := Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

theorem coefs_fg (μ : ι → 𝔸 B G) (x : ι → X) : (coefs B N (comb μ x)).FG :=
  (fg_span (Set.finite_range x)).of_le (coefs_le fun _ _ _ _ => comb_mem _ _ _ _)

variable (N) in
def NoDiv (𝔭 : Ideal B) (f : 𝔸 B G) : Prop :=
  ∀ ν : 𝔸 B G, (∀ U g k, N ≤ U.toSubgroup → co (f * ν) U g k ∈ 𝔭) → ∀ U g k, N ≤ U.toSubgroup → co ν U g k ∈ 𝔭

theorem NoDiv.mul {𝔭 : Ideal B} {f f' : 𝔸 B G} (h : NoDiv N 𝔭 f) (h' : NoDiv N 𝔭 f') : NoDiv N 𝔭 (f * f') := fun ν z => h' ν (h _ (by rwa [← mul_assoc]))

theorem exists_form [Module.Finite B X] (𝔭 : Ideal B) [q : 𝔭.IsPrime] (h : Module.annihilator B X ≤ 𝔭) : ∃ L : X →ₗ[B] 𝔭.ResidueField, L ≠ 0 := by
  have n := (Module.mem_support_iff_nontrivial_residueField_tensorProduct (M := X) ⟨𝔭, q⟩).1 (Module.mem_support_iff_of_finite.2 h)
  suffices ∀ (k : Type) [Field k] [Algebra B k], Nontrivial (TensorProduct B k X) → ∃ L : X →ₗ[B] k, L ≠ 0 from this _ n
  intro k _ _ _
  have := (LinearMap.liftBaseChangeEquiv (R := B) (M := X) (N := k) k).toEquiv.nontrivial
  exact exists_ne 0

variable [hG : IsFiniteZpModule p G] {μ : ι → 𝔸 B G} {x : ι → X} {μ' : ι' → 𝔸 B G} {v : ι' → X}
include hG

theorem comb_zero (h : ∀ g k, comb μ x U g k = 0) (f : 𝔸 B G) (g k) : comb (fun i => f * μ i) x U g k = 0 := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have s (y : G ⧸ U.toSubgroup → 𝕆 B) : (∑ a, y a).coeff k = ∑ a, (y a).coeff k := map_sum ((𝕆.isLinear_coeff k).mk' _) _ _
  simp only [comb, co, map_mul, coeff_mul, s, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => rel_mul (fun k => ?_) _ _
  obtain ⟨b, e⟩ := QuotientGroup.mk_surjective (a⁻¹ * (g : G ⧸ U.toSubgroup))
  rw [← e]; exact h b k

theorem comb_mul (h : ∀ g k, comb μ x U g k = comb μ' v U g k) (f : 𝔸 B G) (g k) : comb (fun i => f * μ i) x U g k = comb (fun i => f * μ' i) v U g k := by
  have := comb_zero (U := U) (μ := Sum.elim μ μ') (x := Sum.elim x fun i => -v i)
  simp only [comb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, add_neg_eq_zero] at this
  exact this h f g k

theorem NoDiv.unit (𝔭 : Ideal B) {f : 𝔸 B G} (h : IsUnit f) : NoDiv N 𝔭 f := fun ν z U g k l => by
  obtain ⟨b, e⟩ := h.exists_left_inv
  have c (ν : 𝔸 B G) (g k) : comb (fun _ : Unit => ν) (fun _ => 𝔭.mkQ 1) U g k = 0 ↔ co ν U g k ∈ 𝔭 := by
    rw [← map_comb, mkQ_apply, Submodule.Quotient.mk_eq_zero, comb, Fintype.sum_unique, smul_eq_mul, _root_.mul_one]
  have := (c ..).1 (comb_zero (fun g k => (c ..).2 (z U g k l)) b g k)
  rwa [← mul_assoc, e, _root_.one_mul] at this

theorem lift_free {w : ι' → ι → B} (h : ∀ U g k, (fun i => co (μ i) U g k) ∈ span B (Set.range w)) :
    ∃ ν : ι' → 𝔸 B G, ∀ i U g k, co (μ i) U g k = ∑ j, w j i * co (ν j) U g k := by
  obtain ⟨P, _, _, _, _, r, _, t, d, hd⟩ : ∃ (P : Type) (_ : CommRing P) (_ : IsCNL P) (_ : Algebra B P) (_ : IsLocalHom (algebraMap B P)) (r : P →+* B) (_ : IsLocalHom r)
      (t : ι → P) (d : ι → P →ₗ[B] B), ∀ i c s, d i (Fintype.linearCombination B t c * s) = c i * r s := by
    refine ⟨MvPowerSeries ι B, inferInstance, {}, inferInstance, ⟨fun a u => u.map MvPowerSeries.constantCoeff⟩, MvPowerSeries.constantCoeff,
      ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩, .X, fun i => MvPowerSeries.coeff (.single i 1), fun i c s => ?_⟩
    rw [Fintype.linearCombination_apply, Finset.sum_mul, map_sum, Fintype.sum_eq_single i]
    · simp [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    · intro j n; simp [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, Finsupp.single_apply, n, n.symm]
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝔸 P G, ∀ U g k, co θ U g k = Fintype.linearCombination B t fun i => co (μ i) U g k :=
    ⟨∑ i, algebraMap P _ (t i) * measureRingMap (algebraMap B P) (μ i), fun U g k => by
      simp only [co_sum, co_smul, coeff_measureMap, Fintype.linearCombination_apply, Algebra.smul_def, _root_.mul_comm (t _)]⟩
  generalize Fintype.linearCombination B t = L at *
  have m := (MC.mem_map_iff (p := p) (θ := θ) (J := .span (Set.range fun j => L (w j)))).2 fun U g k => by
    rw [hθ]
    exact (span_le (p := ((Ideal.span (Set.range fun j => L (w j))).restrictScalars B).comap L)).2 (Set.range_subset_iff.2 fun j => Ideal.subset_span ⟨j, rfl⟩) (h U g k)
  rw [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at m
  obtain ⟨ν, rfl⟩ := m
  refine ⟨fun j => measureRingMap r (ν j), fun i U g k => ?_⟩
  have := congrArg (d i) ((hθ U g k).trans (_root_.mul_one _).symm)
  rw [hd, map_one, _root_.mul_one] at this
  simpa only [co_sum, _root_.mul_comm (ν _), Function.comp, co_smul, map_sum, hd, coeff_measureMap] using this.symm

variable (hN : N ∈ [⊥, CommGroup.torsion G])
include hN

theorem exists_retr : ∃ e : G →ₜ* G, (∀ g ∈ N, e g = 1) ∧ ∀ g, (e g)⁻¹ * g ∈ N := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  obtain rfl | rfl := hN
  · exact ⟨.id G, fun g h => h, fun g => inv_mul_cancel g⟩
  obtain ⟨n, q, s, hs, h⟩ := IsFiniteZpModule.exists_torus (p := p) G
  exact ⟨s.comp q, fun g m => by simp [(h g).1 m], fun g => (h _).2 (by simp [hs])⟩

theorem lift (h : coefs B N (comb μ x) ≤ span B (Set.range v)) : ∃ ν : ι' → 𝔸 B G, ∀ U, N ≤ U.toSubgroup → ∀ g k, comb μ x U g k = comb ν v U g k := by
  obtain ⟨μ₁, eq, mem⟩ : ∃ μ₁ : ι → 𝔸 B G, (∀ U, N ≤ U.toSubgroup → ∀ g k, comb μ x U g k = comb μ₁ x U g k) ∧ ∀ U g k, comb μ₁ x U g k ∈ span B (Set.range v) := by
    obtain ⟨e, one, id⟩ := exists_retr (p := p) hN
    have c (U : OpenSubgroup G) (a g : G) (k) (q : (e a : G ⧸ U.toSubgroup) = g) :
        comb (fun i => push _ e (μ i)) x U g k = comb μ x (U.comap e.toMonoidHom e.continuous) a k :=
      Finset.sum_congr rfl fun i _ => by rw [co, co, ← q, coeff_push]
    refine ⟨fun i => push _ e (μ i), fun U l g k => ?_, fun U g k => ?_⟩
    · rw [c U g g k (QuotientGroup.eq.2 (l (id g)))]
      refine congrArg (comb μ x · g k) (SetLike.ext fun a => ?_)
      have := U.toSubgroup.mul_mem_cancel_right (y := e a) (l (id a))
      rwa [mul_inv_cancel_left] at this
    by_cases q : ∃ a, (e a : G ⧸ U.toSubgroup) = g
    · obtain ⟨a, q⟩ := q
      rw [c U a g k q]
      exact h (mem_coefs (fun n m => show e n ∈ U by rw [one n m]; exact U.one_mem) _ _)
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [co, coeff_push_zero e _ (not_exists.1 q), (𝕆.isLinear_coeff k).map_zero, zero_smul]; exact zero_mem _
  obtain ⟨m, w, hw⟩ := fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian ((span B (Set.range v)).comap (Fintype.linearCombination B x)))
  obtain ⟨ν, hν⟩ := lift_free (p := p) (μ := μ₁) (w := w) fun U g k => hw.ge (mem U g k)
  choose c hc using fun s => (mem_span_range_iff_exists_fun B).1 (mem_comap.1 (hw.le (subset_span ⟨s, rfl⟩)))
  refine ⟨fun j => ∑ s, algebraMap B _ (c s j) * ν s, fun U l g k => ?_⟩
  rw [eq U l]
  simp only [comb, hν, co_sum, co_smul, Finset.sum_smul]
  rw [Finset.sum_comm, eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [_root_.mul_comm _ (co (ν s) U g k), mul_smul, ← Finset.smul_sum, hc, Fintype.linearCombination_apply]

variable (μ x) {f : 𝔸 B G}

theorem cancel_at {𝔭 : Ideal B} [𝔭.IsPrime] (h : NoDiv N 𝔭 f) : ∃ s ∉ 𝔭, ∀ y ∈ coefs B N (comb μ x), s • y ∈ coefs B N (comb (fun i => f * μ i) x) := by
  obtain ⟨m, v, hv⟩ := fg_iff_exists_fin_generating_family.1 (coefs_fg (N := N) μ x)
  obtain ⟨ν, hν⟩ := lift (p := p) hN hv.ge
  rw [← Fintype.range_linearCombination] at hv
  have c (ν : Fin m → 𝔸 B G) (U g k) : Fintype.linearCombination B v (comb ν (fun i => Pi.single i 1) U g k) = comb ν v U g k := by
    simp only [map_comb, Fintype.linearCombination_apply_single, one_smul]
  generalize Fintype.linearCombination B v = π at *
  generalize (fun i : Fin m => (Pi.single i 1 : Fin m → B)) = b at c
  obtain ⟨Q, hQ⟩ : ∃ Q : Submodule B (Fin m → B), ∀ a, Q.mkQ a = 0 ↔ π a ∈ coefs B N (comb (fun i => f * μ i) x) :=
    ⟨Submodule.comap π (coefs B N (comb (fun i => f * μ i) x)), fun _ => Submodule.Quotient.mk_eq_zero _⟩
  suffices n : ¬ Module.annihilator B (_ ⧸ Q) ≤ 𝔭 by
    obtain ⟨s, a, n⟩ := SetLike.not_le_iff_exists.1 n
    refine ⟨s, n, fun y m => ?_⟩
    obtain ⟨y, rfl⟩ := hv.ge m
    rw [← map_smul, ← hQ, map_smul]; exact Module.mem_annihilator.1 a _
  intro le
  obtain ⟨L, ne⟩ := exists_form 𝔭 le
  obtain ⟨y, hy⟩ : ∃ y : Fin m → B, ∀ (ν : Fin m → 𝔸 B G) U g k, co (∑ i, algebraMap B _ (y i) * ν i) U g k ∈ 𝔭 ↔ L (Q.mkQ (comb ν b U g k)) = 0 := by
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (B ⧸ 𝔭)) fun i => L (Q.mkQ (b i))
    have ex (i) : ∃ y : B, algebraMap B 𝔭.ResidueField y = algebraMap _ _ s.1 * L (Q.mkQ (b i)) := by
      obtain ⟨y, e⟩ := hs i
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨y, e.trans (Algebra.smul_def _ _)⟩
    choose y hy using ex
    refine ⟨y, fun ν U g k => ?_⟩
    rw [← (IsLocalization.map_units 𝔭.ResidueField s).mul_right_eq_zero, ← Ideal.algebraMap_residueField_eq_zero, map_comb, map_comb, co_sum, map_sum, comb, Finset.mul_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    rw [co_smul, map_mul, hy, Algebra.smul_def]; ring
  have z := h (∑ i, algebraMap B _ (y i) * ν i) fun U g k l => by
    simp only [Finset.mul_sum, mul_left_comm f]
    rw [hy, (hQ _).2, map_zero]
    rw [c, ← comb_mul (hν U l)]; exact mem_coefs l g k
  have le : coefs B N (comb μ x) ≤ (LinearMap.ker (L ∘ₗ Q.mkQ)).map π := coefs_le fun U g k l => ⟨_, (hy ..).1 (z U g k l), by rw [c, hν U l]⟩
  refine ne (LinearMap.ext (Q.mkQ_surjective.forall.2 fun a => ?_))
  obtain ⟨a', z, e⟩ := le (hv.le ⟨a, rfl⟩)
  have := (hQ (a - a')).2 (by rw [map_sub, e, sub_self]; exact zero_mem _)
  rw [map_sub, sub_eq_zero] at this
  rw [this]; exact z

theorem cancel {t : B} (h : ∀ 𝔭 : Ideal B, 𝔭.IsPrime → t ∉ 𝔭 → NoDiv N 𝔭 f) :
    ∃ c : ℕ, ∀ y ∈ coefs B N (comb μ x), t ^ c • y ∈ coefs B N (comb (fun i => f * μ i) x) := by
  suffices t ∈ Ideal.radical ((coefs B N (comb (fun i => f * μ i) x)).colon (coefs B N (comb μ x))) from this.imp fun _ => mem_colon.1
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro 𝔭 ⟨le, q⟩
  by_contra n
  obtain ⟨s, n, m⟩ := cancel_at (p := p) μ x hN (h 𝔭 q n)
  exact n (le (mem_colon.2 m))

end ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
