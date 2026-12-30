import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticHondaDiscDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.Series
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main

noncomputable section
open Filter Topology NumberField Function
open scoped ComplexConjugate
namespace ArtinSoluble.L.Op.Kron
open Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) {L L' : AddSubgroup k} {x : k} {n : ℕ}

variable (k) in
def QuadraticIntegers : AddSubgroup k := (integralClosure ℤ k).toSubmodule.toAddSubgroup

theorem isLattice_OK : IsLattice (QuadraticIntegers k) := ⟨(Submodule.fg_iff_addSubgroup_fg _).1 (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite ℤ (𝓞 k)))), fun x => by
  obtain ⟨m, y, h, e⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2 (.of_finite ℚ x)).exists_nsmul_eq (𝓞 k)
  exact ⟨m, h, e ▸ y.2⟩⟩

theorem lat_inf (h : IsLattice L) (h' : IsLattice L') : IsLattice (L ⊓ L') :=
  ⟨(Submodule.fg_iff_addSubgroup_fg (L ⊓ L').toIntSubmodule).1 (((Submodule.fg_iff_addSubgroup_fg L.toIntSubmodule).2 h.fg).of_le fun _ h => h.1), fun x =>
    let ⟨a, a0, ha⟩ := h.full x
    let ⟨b, b0, hb⟩ := h'.full (a • x)
    ⟨b * a, mul_ne_zero b0 a0, mul_smul b a x ▸ ⟨nsmul_mem ha b, hb⟩⟩⟩

theorem away_inf (h : x ∈ away p (L ⊓ L')) : x ∈ away p L ∧ x ∈ away p L' := let ⟨n, h⟩ := h; ⟨⟨n, h.1⟩, n, h.2⟩

theorem away_comm (h : L.FG) (h' : IsLattice L') : ∃ d : ℕ, ¬ p ∣ d ∧ ∀ x ∈ away p L, d • x ∈ away p L' := by
  obtain ⟨s, rfl⟩ := h
  choose m m0 hm using h'.full
  have le : AddSubgroup.closure s ≤ L'.comap (nsmulAddMonoidHom (∏ x ∈ s, m x)) := (AddSubgroup.closure_le _).2 fun x hx => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem m hx
    change (_ : ℕ) • x ∈ L'; rw [e, mul_nsmul]; exact nsmul_mem (hm x) c
  obtain ⟨e, d, hd, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (s.prod_ne_zero_iff.2 fun x _ => m0 x) p hp.1.ne_one
  exact ⟨d, hd, fun x ⟨n, hx⟩ => ⟨e + n, Set.mem_of_eq_of_mem (by rw [eq]; simp; ring) (AddSubgroup.mem_comap.1 (le hx))⟩⟩

theorem bezout (h : ¬ p ∣ n) (r : ℕ) : IsCoprime ((p ^ r : ℕ) : ℤ) n := ((hp.1.coprime_iff_not_dvd.2 h).pow_left r).isCoprime

theorem emb_bij : Bijective Q.emb :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨Bool.injective_iff.2 Q.imag, by rw [Embeddings.card, Q.rank]; rfl⟩

theorem trace_eq (x : k) : (Algebra.trace ℚ k x : ℂ) = Q.emb true x + Q.emb false x :=
  (trace_eq_sum_embeddings ℂ).trans ((((RingHom.equivRatAlgHom k ℂ).bijective.comp (emb_bij Q)).sum_comp _).symm.trans (Fintype.sum_bool _))

theorem norm_eq (x : k) : (Algebra.norm ℚ x : ℂ) = Q.emb true x * Q.emb false x :=
  (Algebra.norm_eq_prod_embeddings ℚ ℂ x).trans ((((RingHom.equivRatAlgHom k ℂ).bijective.comp (emb_bij Q)).prod_comp _).symm.trans (Fintype.prod_bool _))

theorem ι_eq (s) (x : k) : Q.ι (Q.emb s x) = e2 s (Q.e x) := by
  have t : ∀ x, Q.ι (Q.emb true x) = e2 true (Q.e x) := fun x => congrArg (algebraMap _ ℂ_[p]) (Q.coe_e x).symm
  obtain ⟨b, hb⟩ := ((Fintype.bijective_iff_injective_and_card fun s => Q.ι.comp (Q.emb s)).2
    ⟨fun _ _ e => (emb_bij Q).1 ((RingHom.cancel_left Q.ι.injective).1 e), by rw [Embeddings.card, Q.rank]; rfl⟩).2 ((e2 (p := p) false).toRingHom.comp Q.e)
  cases b
  · cases s; exacts [RingHom.congr_fun hb x, t x]
  have c : ∀ s, Continuous (e2 (p := p) s) := fun s => (AddMonoidHomClass.isometry_of_norm _ (C.Rec.norm_emb (p := p) (e2 (p := p) s))).continuous
  cases e2_bijective.1 (DFunLike.coe_injective (Q.dense.equalizer (c true) (c false) (funext fun x => (t x).symm.trans (RingHom.congr_fun hb x))))

theorem norm_ι (s) (x : k) : ‖Q.ι (Q.emb s x)‖ = ‖Q.e x‖ := by rw [ι_eq, C.Rec.norm_emb]

theorem norm_int (h : IsIntegral ℤ x) : ‖Q.e x‖ ≤ 1 := (norm_ι Q true x).ge.trans
  ((Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral
    (h.map_of_comp_eq (Int.castRingHom _) (Q.ι.comp (Q.emb true)) (Subsingleton.elim _ _)))

theorem norm_nat (n : ℕ) : ‖(n : Q2 p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← C.Rec.norm_emb (p := p) (e2 (p := p) true), map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']

theorem norm_le_iff (x : k) : ‖Q.e x‖ ≤ 1 ↔ ∃ n : ℕ, ¬ p ∣ n ∧ IsIntegral ℤ (n * x) := by
  refine ⟨fun h => ?_, fun ⟨n, a, b⟩ => ?_⟩
  swap
  · simpa only [map_mul, norm_mul, map_natCast, norm_nat, Padic.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 a), one_mul] using norm_int Q b
  have den : ∀ q : ℚ, ‖Q.ι q‖ ≤ 1 → ∃ (d : ℕ) (m : ℤ), ¬ p ∣ d ∧ (m : ℂ) = q * d := fun q h => by
    rw [map_ratCast, ← map_ratCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap'] at h
    exact ⟨q.den, q.num, hp.1.coprime_iff_not_dvd.1 (by simpa using PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q h)), mod_cast q.mul_den_eq_num.symm⟩
  have le := fun s => (norm_ι Q s x).trans_le h
  obtain ⟨a, m, ha, e⟩ := den (Algebra.trace ℚ k x) (by rw [trace_eq Q, map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (le _) (le _)))
  obtain ⟨b, n, hb, e'⟩ := den (Algebra.norm ℚ x) (by rw [norm_eq Q, map_mul]; exact (norm_mul_le_of_le (le _) (le _)).trans_eq (one_mul _))
  refine ⟨a * b, hp.1.not_dvd_mul ha hb, .X ^ 2 + .C (-(b * m)) * .X + .C (a ^ 2 * b * n), ?_, (Q.emb true).injective ?_⟩
  · exact (Polynomial.isMonicOfDegree_add_add_two ..).monic
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    simp [e, e', trace_eq Q, norm_eq Q]; ring

theorem small_pow (C : ℝ) {δ : ℝ} (h : 0 < δ) : ∃ r : ℕ, ∀ x, ‖Q.e x‖ ≤ C → ‖Q.e (p ^ r • x)‖ < δ :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))).mul_const C).eventually_lt_const
    (by rwa [zero_mul])).exists.imp fun r hr x hx => lt_of_le_of_lt (by
      rw [nsmul_eq_mul, map_mul, norm_mul, map_natCast, norm_nat, Nat.cast_pow, norm_pow]; gcongr) hr

theorem approx (h : IsLattice L) (x : k) {δ : ℝ} (hδ : 0 < δ) : ∃ a ∈ away p L, ‖Q.e (x - a)‖ < δ := by
  obtain ⟨d, hd, m⟩ := away_comm (p := p) ⟨{x}, rfl⟩ h
  obtain ⟨r, hr⟩ := small_pow Q ‖Q.e x‖ hδ
  obtain ⟨u, v, e⟩ := bezout hd r
  refine ⟨_, zsmul_mem (m x ⟨0, AddSubgroup.subset_closure (by simp)⟩) v, lt_of_eq_of_lt (congrArg (‖Q.e ·‖) ?_)
    (hr (u • x) (by rw [map_zsmul]; exact IsUltrametricDist.norm_zsmul_le ..))⟩
  linear_combination (norm := module) (-e) • x

theorem dense (h : IsLattice L) : Dense (Q.e '' away p L) := dense_closure.1 (Q.dense.mono (Set.range_subset_iff.2 fun x =>
  Metric.mem_closure_iff.2 fun _ hδ => let ⟨a, m, e⟩ := approx Q h x hδ; ⟨_, ⟨a, m, rfl⟩, by rwa [dist_eq_norm, ← map_sub]⟩))

theorem lattice (s) {d : k} (d0 : d ≠ 0) : (∀ R, {l | IsIntegral ℤ (d * l) ∧ ‖Q.emb s l‖ ≤ R}.Finite) ∧
    Summable fun l : {l | IsIntegral ℤ (d * l)} => ‖Q.emb s l ^ (-3 : ℤ)‖ := by
  refine (and_iff_left_of_imp fun fin => ?_).2 fun R => ((Embeddings.finite_of_norm_le k ℂ (‖Q.emb s d‖ * R)).preimage (mul_right_injective₀ d0).injOn).subset
    fun l h => ⟨h.1, (emb_bij Q).2.forall.2 fun t => le_of_eq_of_le (by cases s <;> cases t <;> simp [Quad.emb]) (norm_mul_le_of_le le_rfl h.2)⟩
  let f : 𝓞 k →ₗ[ℤ] ℂ := (AddMonoidHom.mk' (fun x : 𝓞 k => Q.emb s (d⁻¹ * x)) (by simp [mul_add])).toIntLinearMap
  have : DiscreteTopology (LinearMap.range f) := discreteTopology_iff_isOpen_singleton_zero.2
    (isOpen_singleton_of_finite_mem_nhds _ (Metric.closedBall_mem_nhds _ one_pos) ((((fin 1).image (Q.emb s)).preimage Subtype.val_injective.injOn).subset (by
      rintro ⟨_, x, rfl⟩ h
      exact ⟨d⁻¹ * x, ⟨by rw [mul_inv_cancel_left₀ d0]; exact x.2, mem_closedBall_zero_iff.1 h⟩, rfl⟩)))
  have rk := f.finrank_range_le.trans ((RingOfIntegers.rank k).trans Q.rank).le
  have ex : ∀ l : {l | IsIntegral ℤ (d * l)}, ∃ y : LinearMap.range f, y.1 = Q.emb s l := fun l =>
    ⟨⟨Q.emb s l, ⟨d * l, l.2⟩, congrArg (Q.emb s) (inv_mul_cancel_left₀ d0 l.1)⟩, rfl⟩
  choose i hi using ex
  refine ((ZLattice.summable_norm_zpow (LinearMap.range f) (-3) (by omega)).comp_injective (i := i)
    fun a b e => Subtype.ext ((Q.emb s).injective (by rw [← hi, e, hi]))).congr fun l => ?_
  rw [norm_zpow, ← hi, comp_apply, Submodule.coe_norm]

variable {φ : k → ℤ}

theorem exists_kill (h : IsDiv p φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (I : Type) (_ : Fintype I) (u : I → k), ¬ p ∣ Fintype.card I ∧ (∀ i, ‖Q.e (u i)‖ < δ) ∧ ∀ l, ∑ i, φ (l - u i) = 0 := by
  obtain ⟨L, hL, per⟩ := h.tame.per
  obtain ⟨J, _, _, v, hv⟩ : ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (v : J → k), ∀ x, ∑ j, φ (x + v j) = 0 := by
    obtain ⟨c, c0, r, n, u, -, e⟩ := h.kill ∅ le_rfl (by simp)
    exact ⟨Fin n → Fin (c ^ r), _, ⟨fun _ => ⟨0, by positivity⟩⟩, _, e⟩
  let Γ := AddSubgroup.closure (Set.range fun j => (v j : k ⧸ away p L))
  have : ∀ i : Γ, ∃ u : k, ‖Q.e u‖ < δ ∧ u = i.1 := fun i =>
    let ⟨a, m, e⟩ := approx Q hL i.1.out hδ; ⟨_, e, by simpa⟩
  choose u u1 u2 using this
  have zero : ∀ (n : ℕ) i, n • i = 0 ↔ n • u i ∈ away p L := fun n i => by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, u2]; exact Subtype.ext_iff
  have : Finite Γ := AddCommGroup.finite_of_fg_torsion _ fun i => isOfFinAddOrder_iff_nsmul_eq_zero.2
    ((hL.full (u i)).imp fun n h => ⟨Nat.pos_of_ne_zero h.1, (zero n i).2 ⟨0, nsmul_mem h.2 _⟩⟩)
  have := Fintype.ofFinite Γ
  refine ⟨Γ, this, u, fun d => ?_, u1, fun l => ?_⟩
  · obtain ⟨i, hi⟩ := exists_prime_addOrderOf_dvd_card p d
    obtain ⟨a, b⟩ := addOrderOf_eq_prime_iff.1 hi
    obtain ⟨n, hn⟩ := (zero p i).1 a
    exact b ((one_nsmul i).symm.trans ((zero 1 i).2 ⟨n + 1, by rwa [one_smul, pow_succ, mul_smul]⟩))
  have e : ∀ j, ∑ i, φ (l - u i + v j) = ∑ i, φ (l - u i) := fun j =>
    Fintype.sum_equiv (.subRight ⟨v j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩) _ _ fun i =>
      (congrArg φ (add_sub_cancel _ _).symm).trans (per _ ((QuotientAddGroup.eq_zero_iff _).1 (by simp [u2]; abel)) _)
  simpa [e] using Finset.sum_comm.trans (Fintype.sum_eq_zero _ fun i => hv (l - u i))

theorem unif_of_lc {X Y : Type} [UniformSpace X] [Zero Y] {Ψ : X → Y} (lc : IsLocallyConstant Ψ) (cs : HasCompactSupport Ψ) :
    {q : X × X | Ψ q.1 = Ψ q.2} ∈ uniformity X :=
  let _ : UniformSpace Y := ⊥; tendsto_principal.1 (cs.uniformContinuous_of_continuous lc.continuous)

theorem exists_mean (s) (h : IsDiv p φ) {Ψ : Q2 p → ℂ} (lc : IsLocallyConstant Ψ) (cs : HasCompactSupport Ψ) :
    ∃ D : Mean (Q.emb s) fun l => φ l * Ψ (Q.e l), ¬ p ∣ Fintype.card D.I := by
  obtain ⟨δ, δ0, unif⟩ : ∃ δ > 0, ∀ ⦃x y⦄, dist x y < δ → (x, y) ∈ {q : Q2 p × Q2 p | Ψ q.1 = Ψ q.2} :=
    Metric.mem_uniformity_dist.1 (unif_of_lc lc cs)
  obtain ⟨I, _, u, hI, u1, u2⟩ := exists_kill Q h δ0
  have : Nonempty I := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun e => hI (e ▸ dvd_zero p))
  obtain ⟨L, hL, supp⟩ := h.tame.supp
  obtain ⟨d, hd, m⟩ := away_comm (p := p) hL.fg isLattice_OK
  obtain ⟨C, hC⟩ := cs.isCompact.isBounded.exists_norm_le
  obtain ⟨r, hr⟩ := small_pow Q C one_pos
  have int : ∀ l, φ l * Ψ (Q.e l) ≠ 0 → IsIntegral ℤ (d * p ^ r * l) := fun l ne => by
    obtain ⟨a, ha⟩ := m l (supp l (Int.cast_ne_zero.1 (left_ne_zero_of_mul ne)))
    obtain ⟨n, hn, i⟩ := (norm_le_iff Q _).1 (hr l (hC _ (subset_closure (right_ne_zero_of_mul ne)))).le
    obtain ⟨x, y, e⟩ := bezout hn a
    refine (congrArg (IsIntegral ℤ) ?_).mp ((IsIntegral.zsmul ha (x * p ^ r)).add (i.zsmul (y * d)))
    replace e := congrArg (Int.cast : ℤ → k) e
    simp at e ⊢; linear_combination d * p ^ r * l * e
  obtain ⟨fin, sum⟩ := lattice Q s (d := d * p ^ r) (mul_ne_zero (Nat.cast_ne_zero.2 fun e => hd (e ▸ dvd_zero p)) (NeZero.ne _))
  obtain ⟨A, hA⟩ := ((h.tame.finite_range hp.1.ne_zero).image (Int.cast : ℤ → ℂ)).isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := cs.exists_bound_of_continuous lc.continuous
  refine ⟨⟨I, u, fun l => ?_, fun R => (fin R).subset fun l h => ⟨int l h.1, h.2⟩, ?_⟩, hI⟩
  · simp only [fun i => show Ψ (Q.e (l - u i)) = Ψ (Q.e l) from unif (by rw [map_sub, dist_self_sub_left]; exact u1 i)]
    rw [← Finset.sum_mul, ← Int.cast_sum, u2]; simp
  · refine ((Subtype.val_injective (p := (· ∈ {l : k | IsIntegral ℤ (d * p ^ r * l)}))).summable_iff fun l hl => ?_).1
      ((sum.mul_left (A * B)).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun l => mul_le_mul_of_nonneg_right (norm_mul_le_of_le (hA _ ⟨_, ⟨l, rfl⟩, rfl⟩) (hB _)) (norm_nonneg _))
    rw [not_not.1 fun e => hl ⟨⟨l, int l e⟩, rfl⟩, norm_zero, zero_mul]

theorem finite_dilates (h : IsTame p φ) : (Set.range fun (n : ℕ) l => φ (p ^ n * l)).Finite := by
  obtain ⟨⟨L, hL, supp⟩, L', hL', per⟩ := h
  obtain ⟨d, hd, m⟩ := away_comm (p := p) hL.fg hL'
  refine ((Set.finite_Iio d).image fun a => (away p L : Set k).indicator fun l => φ (a • l)).subset (Set.range_subset_iff.2 fun n =>
    ⟨p ^ n % d, Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => hd (e ▸ dvd_zero p)), funext fun l => ?_⟩)
  by_cases a : l ∈ away p L
  · refine (Set.indicator_of_mem a _).trans ?_
    rw [← per _ (m _ (nsmul_mem a (p ^ n / d))), smul_smul, ← add_smul, Nat.mod_add_div]; simp
  · refine (Set.indicator_of_notMem a _).trans (by_contra fun e => a ?_)
    obtain ⟨r, hr⟩ := supp _ (Ne.symm e)
    exact ⟨r + n, by simpa [pow_add, mul_assoc] using hr⟩

end ArtinSoluble.L.Op.Kron
