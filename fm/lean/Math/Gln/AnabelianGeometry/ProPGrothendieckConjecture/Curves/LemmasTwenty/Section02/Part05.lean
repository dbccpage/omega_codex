import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield OrdinarySubgroupMapCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
theorem relIndex_eq_of_le_of_forall_exists_mul_inv_mem {Q : Type} [Group Q] {H I U : Subgroup Q} (h : I ≤ U) (k : ∀ u ∈ U, ∃ d ∈ I, u * d⁻¹ ∈ H) : H.relIndex I = H.relIndex U :=
  Nat.card_eq_of_bijective (Subgroup.quotientSubgroupOfEmbeddingOfLE H h) ⟨Function.Embedding.injective _, fun q => QuotientGroup.induction_on q fun u => (k _ (inv_mem u.2)).elim fun d o =>
    ⟨QuotientGroup.mk ⟨d⁻¹, inv_mem o.1⟩, (Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk H h _).trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 o.2)).symm⟩⟩
section
variable {Q I : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U : OpenSubgroup Q} (x : I → U.toSubgroup) {n n' : I → ℕ}
theorem Kx_le_of_dvd (h : ∀ i, n' i ∣ n i) : Kx x n ≤ Kx x n' := closure_mono (Subgroup.map_mono (Subgroup.normalClosure_le_normal (by
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, e⟩ := h i
  simp only [e, pow_mul]
  exact pow_mem (Subgroup.subset_normalClosure (Set.mem_range_self (f := fun i => x i ^ n' i) i)) c)))
theorem Kl_Kx_of_pow_eq_one {p : ℕ} [Fact p.Prime] {τ : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous τ) (h : ∀ i, τ (x i ^ n i) = 1) : ClassKillsSubgroup (Kx x n) τ := by
  have : Kx x n ≤ τ.ker.map U.toSubgroup.subtype := Subgroup.topologicalClosure_minimal _ (Subgroup.map_mono (Subgroup.normalClosure_le_normal (by rintro _ ⟨i, rfl⟩; exact h i)))
    (U.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage c))
  exact ⟨lt_le x n, c, fun d m => by obtain ⟨y, o, e⟩ := this m; exact Subtype.ext e ▸ o⟩
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem abv_sub_one_le_of_abv_pow_pow_sub_one_le {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {y : F} {k : ℕ} {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ^ p ^ k ≤ 1) (vp : v p ≤ ρ ^ p ^ k) (h : v (y ^ p ^ k - 1) ≤ ρ ^ p ^ k) : v (y - 1) ≤ ρ := by
  have n0 := pow_ne_zero k hp.out.ne_zero
  let O : Subring F := { carrier := {a | v a ≤ 1}, mul_mem' := fun a b => (map_mul v _ _).trans_le (mul_le_one₀ a (v.nonneg _) b), one_mem' := v.map_one.le
                         add_mem' := fun a b => (na _ _).trans (max_le a b), zero_mem' := v.map_zero.trans_le zero_le_one, neg_mem' := fun a => (v.map_neg _).trans_le a }
  have m : y ∈ O := (pow_le_one_iff_of_nonneg (v.nonneg y) n0).1 ((map_pow v _ _).symm.trans_le (show y ^ p ^ k ∈ O by simpa using add_mem (show _ ∈ O from h.trans r1) O.one_mem))
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨y, m⟩ - 1 : O) 1 k
  have e' : (y - 1) ^ p ^ k = (y ^ p ^ k - 1) + -(p * ((⟨y, m⟩ - 1) * r : O)) := by
    have := congrArg Subtype.val e
    push_cast at this ⊢
    linear_combination (exp := 1) (by rw [sub_add_cancel] : (y - 1 + 1) ^ p ^ k = y ^ p ^ k) - this - one_pow (M := F) (p ^ k)
  refine le_of_pow_le_pow_left₀ n0 r0 ?_
  rw [← map_pow, e']
  exact (na _ _).trans (max_le h (by rw [v.map_neg, map_mul]; exact (mul_le_of_le_one_right (v.nonneg _) ((⟨y, m⟩ - 1) * r : O).2).trans vp))
variable {Y : Su p}
theorem mem_Lk_iff {U : Subgroup Y.Q} (τ : U →* Multiplicative ℤ_[p]) (k : ℕ) (d : Y.Q) : d ∈ CharacterLevelSubgroup₂ τ k ↔ ∃ h : d ∈ U, (p : ℤ_[p]) ^ k ∣ (τ ⟨d, h⟩).toAdd :=
  ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, Ideal.mem_span_singleton.1 m⟩, fun ⟨h, m⟩ => ⟨⟨d, h⟩, Ideal.mem_span_singleton.2 m, rfl⟩⟩
theorem isOpen_Lk {U : OpenSubgroup Y.Q} {τ : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous τ) (k : ℕ) : IsOpen (CharacterLevelSubgroup₂ τ k : Set Y.Q) := U.isOpen.isOpenMap_subtype_val _ (by
  rw [← PadicInt.ker_toZModPow]
  exact ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ k).comp_continuous (continuous_toAdd.comp c)).isOpen_fiber 0)
theorem conj_mem_characterLevelSubgroup {U : Subgroup Y.Q} (τ : U →* Multiplicative ℤ_[p]) (k : ℕ) {d u : Y.Q} (hu : u ∈ U) (m : d ∈ CharacterLevelSubgroup₂ τ k) : u⁻¹ * d * u ∈ CharacterLevelSubgroup₂ τ k := by
  obtain ⟨h, m⟩ := (mem_Lk_iff τ k d).1 m
  refine (mem_Lk_iff τ k _).2 ⟨mul_mem (mul_mem (inv_mem hu) h) hu, ?_⟩
  rwa [show τ ⟨u⁻¹ * d * u, _⟩ = τ ((⟨u, hu⟩ : U)⁻¹ * ⟨d, h⟩ * ⟨u, hu⟩) from rfl, τ.map_mul, τ.map_mul, τ.map_inv, inv_mul_cancel_comm]
theorem exists_continuous_monoidHom_of_additiveOn {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {E : G → ℤ_[p]} (h : ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b) : ∃ e : H →* Multiplicative ℤ_[p], Continuous e ∧ ∀ d, (e d).toAdd = E d :=
  ⟨MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (h.2 _ a.2 _ b.2), continuous_ofAdd.comp h.1.domRestrict, fun _ => rfl⟩
theorem additiveOn_of_continuous_monoidHom {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {E : G → ℤ_[p]} {e : H →* Multiplicative ℤ_[p]} (c : Continuous e) (h : ∀ d, (e d).toAdd = E d) : ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b :=
  ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp c).congr h), fun a m b o => by rw [← h ⟨a, m⟩, ← h ⟨b, o⟩, ← toAdd_mul, ← map_mul]; exact (h ⟨_, mul_mem m o⟩).symm⟩
theorem isClassKillingSubgroup_mono {K K' H H' : Subgroup Y.Q} {E} (h : IsClassKillingSubgroup K H E) (a : K' ≤ K) (b : H' ≤ H) (c : K' ≤ H') : IsClassKillingSubgroup K' H' E :=
  ⟨c, ⟨h.2.1.1.mono b, fun x m y o => h.2.1.2 x (b m) y (b o)⟩, fun d m => h.2.2 d (a m)⟩
theorem conj_action_pow_apply {Z : L.Su p} (t : Z.Q) (a : ℕ) (E : Z.Q → ℤ_[p]) (d : Z.Q) : (L.cj t ^ a) E d = E ((t ^ a)⁻¹ * d * t ^ a) := by
  induction a generalizing E with
  | zero => simp
  | succ a i => rw [pow_succ, Module.End.mul_apply, i, pow_succ, mul_inv_rev]; exact congrArg E (by simp only [mul_assoc])
variable {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
include vc in
theorem abv_p_eq_inv : v p = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
include na vc in
theorem leadApproximation_comp_inclusion (lu : K.SmoothLayersFormModPower) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {H H' : OpenSubgroup Y.Q} (h : H'.toSubgroup ≤ H.toSubgroup) {s} (sm : IsSmoothWithCoordinate v D (fx _ T.af H) s) {e : H.toSubgroup →* Multiplicative ℤ_[p]} {ξ ρ}
    (r0 : 0 < ρ) (ld : IsLeadApproximation T v D ζ e ξ ρ) : IsLeadApproximation T v D ζ (e.comp (Subgroup.inclusion h)) ξ ρ := by
  obtain ⟨-, -, ly, ku⟩ := lu p Y T v D ζ H s na vc hζ sm
  obtain ⟨s', sm'⟩ := (ly H' h).1
  have c : Continuous (e.comp (Subgroup.inclusion h)) := ld.1.comp (continuous_inclusion h)
  have tz := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg p) (by rw [abv_p_eq_inv vc]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))).mul_const (v (D s'))
  rw [zero_mul] at tz
  obtain ⟨m, h1, h2⟩ := (ld.2.and (tz.eventually_lt_const r0)).exists
  obtain ⟨y, ky⟩ := (ku e m ld.1).1
  refine ⟨c, (((lu p Y T v D ζ H' s' na vc hζ sm').2.2.2 _ m c).2 ρ y ⟨ky.1, fun d => ky.2 (Subgroup.inclusion h d)⟩ (by rwa [map_mul, map_pow])).2.mono fun n o z kz => ?_⟩
  rw [← sub_add_sub_cancel _ (p ^ m * D y / y)]
  exact (na _ _).trans_lt (max_lt (o z kz) (h1 y ky))
include na vc in
theorem leadApproximation_algebraMap_of_kummerRoot (lu : K.SmoothLayersFormModPower) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {U : OpenSubgroup Y.Q} {X y} (sm : IsSmoothWithCoordinate v D (fx _ T.af U) X) (dx : D X = 1) {τ : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous τ) {ϱ : Qb p}
    (r1 : ‖ϱ‖ < 1) (r2 : (p : ℝ)⁻¹ < ‖ϱ‖) (ky : Km T ζ τ 1 y) (h : v (y ^ p ^ 1 - 1 - ϱ • X) < ‖ϱ‖) : IsLeadApproximation T v D ζ τ (algebraMap _ _ ϱ) ‖ϱ‖ := by
  refine ⟨c, (((lu p Y T v D ζ U X na vc hζ sm).2.2.2 τ 1 c).2 _ y ky (by rwa [dx, mul_one, pow_one, abv_p_eq_inv vc])).2.mono fun n o z kz => ?_⟩
  rw [← sub_add_sub_cancel _ (p ^ 1 * D y / y)]
  refine (na _ _).trans_lt (max_lt (o z kz) ?_)
  have f : y ^ p ^ 1 ∈ fx (Qb p) T.af U := (tower_mem_fixedField_iff T _ _).2 fun d m => by rw [map_pow, ky.2 ⟨d, m⟩, smul_pow, pow_right_comm, (hζ 1).1.pow_eq_one, one_pow, one_smul]
  have d1 := (sm.2.2.2.2 _ (sub_mem (sub_mem f (one_mem _)) (IntermediateField.smul_mem _ sm.1.1 (x := ϱ)))).2
  rw [dx, map_one, mul_one] at d1
  have f1 : v (y ^ p ^ 1 - 1) < 1 := by
    rw [← sub_add_cancel (y ^ p ^ 1 - 1) (ϱ • X)]
    exact (na _ _).trans_lt (max_lt (h.trans r1) (by rw [Algebra.smul_def, map_mul, vc]; exact (mul_le_of_le_one_right (norm_nonneg _) sm.1.2.1).trans_lt r1))
  have f2 : v (y ^ p ^ 1) = 1 := g2_one na f1 v.map_one
  have y0 := ky.1
  have e : (p : T.KK) ^ 1 * D y / y - algebraMap _ _ ϱ = (D (y ^ p ^ 1 - 1 - ϱ • X) + -(algebraMap _ _ ϱ * (y ^ p ^ 1 - 1))) / y ^ p ^ 1 := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 hp.out.pos
    rw [map_sub, map_sub, D.map_smul, dx, D.map_one_eq_zero, D.leibniz_pow, Algebra.smul_def ϱ, pow_one, pow_one]
    generalize algebraMap (Qb p) T.KK ϱ = w
    have : y ^ p = y ^ (p - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [this]
    field_simp
    ring
  rw [e, map_div₀, f2, div_one]
  exact (na _ _).trans_lt (max_lt (d1.trans_lt h) (by rw [v.map_neg, map_mul, vc]; exact mul_lt_of_lt_one_right ((inv_pos.2 (Nat.cast_pos.2 hp.out.pos)).trans r2) f1))
end ProPGrothendieck.CurveTowers.T.B
