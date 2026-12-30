import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinSoluble.L.Crys.WideLevels
open Filter Topology
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime]

theorem ev_inf {M : Type} [CommMonoid M] {x y : M} (h : ¬ IsOfFinOrder x ∨ ¬ IsOfFinOrder y) : ∀ᶠ n : ℕ in atTop, ¬ IsOfFinOrder (x * y ^ n) := by
  have can {a b : M} (f : IsOfFinOrder a) (g : IsOfFinOrder (a * b)) : IsOfFinOrder b :=
    .of_pow (n := orderOf a) (by simpa only [mul_pow, pow_orderOf_eq_one, one_mul] using g.pow (n := orderOf a)) f.orderOf_pos.ne'
  refine not_frequently.1 fun f => ?_
  obtain ⟨n, a⟩ := f.exists
  obtain ⟨m, l, b⟩ := frequently_atTop'.1 f n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  rw [add_assoc, pow_add, ← mul_assoc] at b
  have := (can a b).of_pow k.succ_ne_zero
  exact h.elim (· (can (this.pow (n := n)) (by rwa [mul_comm]))) (· this)

section
variable {C n : Type} [Field C] [IsAlgClosed C] [Fintype n] [DecidableEq n] {c : Cˣ} {M : Matrix n n C}
def Wild (c : Cˣ) (M : Matrix n n C) : Prop := ∀ μ ∈ spectrum C M, ¬ IsOfFinOrder (c * μ)
theorem wild_iff : Wild c M ↔ ∀ N > 0, IsUnit ((c.1 • M) ^ N - 1) := by
  have : ∀ N > 0, (IsUnit ((c.1 • M) ^ N - 1) ↔ ∀ μ ∈ spectrum C M, (c * μ) ^ N ≠ 1) := fun N l => by
    rw [IsUnit.sub_iff, ← (algebraMap C _).map_one, ← spectrum.notMem_iff, spectrum.map_pow_of_pos _ l, ← Units.smul_def, spectrum.unit_smul_eq_smul]
    simp [Set.mem_smul_set, Units.smul_def]
  simp only [forall₂_congr this, Wild, isOfFinOrder_iff_pow_eq_one]
  exact ⟨fun h N l μ m e => h μ m ⟨N, l, e⟩, fun h μ m ⟨N, l, e⟩ => h N l μ m e⟩
theorem Wild.pow (h : Wild c M) {k : ℕ} (l : 0 < k) : Wild (c ^ k) (M ^ k) := wild_iff.2 fun N n => by
  rw [Units.val_pow_eq_pow_val, ← smul_pow, ← pow_mul]; exact wild_iff.1 h _ (mul_pos l n)
theorem ev_wild (c) (M : Matrix n n C) {y : Cˣ} (h : ¬ IsOfFinOrder y) : ∀ᶠ k : ℕ in atTop, Wild (c * y ^ k) M :=
  M.finite_spectrum.eventually_all.2 fun μ _ => (ev_inf (x := c * μ) (.inr (Units.isOfFinOrder_val.not.2 h))).mono fun k h => by push_cast; rwa [mul_right_comm]
end

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] {g : Γ}
theorem exists_int (f : Γ → ℚ_[p]) (c : Continuous f) (a : ∀ x y, f (x * y) = f x + f y) : ∃ F : Γ →ₜ* Multiplicative ℤ_[p], ∀ x, F x = 1 ↔ f x = 0 := by
  obtain ⟨r, r0, b⟩ := (isCompact_range c).isBounded.exists_pos_norm_le
  obtain ⟨t, l⟩ := NormedField.exists_lt_norm ℚ_[p] r
  let F (x) : ℤ_[p] := ⟨f x / t, by rw [norm_div]; exact div_le_one_of_le₀ ((b _ ⟨x, rfl⟩).trans l.le) (norm_nonneg _)⟩
  exact ⟨⟨.mk' (fun x => .ofAdd (F x)) fun x y => Subtype.ext ((congrArg (· / t) (a x y)).trans (add_div _ _ _)), (c.div_const t).subtype_mk _⟩,
    fun x => Subtype.ext_iff.trans (show f x / t = 0 ↔ _ by simp [norm_pos_iff.1 (r0.trans l)])⟩

theorem eq_one_of_dvd {O : Type} [CommRing O] [IsDomain O] [CharZero O] (odd : p ≠ 2) (nu : ¬ IsUnit (p : O)) {x : O} (d : (p : O) ∣ x - 1) (f : IsOfFinOrder x) : x = 1 := by
  obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
  induction n using induction_on_primes with
  | zero => cases n0
  | one => simpa using e
  | prime_mul q n hq ih =>
  refine ih (Nat.pos_of_mul_pos_left n0) (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul _ q).trans (by rw [← pow_mul', e, sub_self]))).resolve_left fun z => nu ?_))
  replace d := d.trans (sub_one_dvd_pow_sub_one x n)
  obtain rfl | ne := eq_or_ne p q
  · obtain ⟨b, e⟩ := d
    have := odd_sq_dvd_geom_sum₂_sub 1 b (hp.out.odd_of_ne_two odd)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 hp.out.ne_zero)).1 (by simpa [← e, z, sq] using this))
  · exact ((Nat.coprime_primes hp.out hq).2 ne).cast.isUnit_of_dvd (by simpa [z] using Finset.dvd_sum (s := .range q) fun i _ => d.trans (sub_one_dvd_pow_sub_one _ i))

theorem null_of_unr {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (odd : p ≠ 2) (η : Γ →* F) (c : Continuous η)
    (le : ∀ x, ‖η x - 1‖ ≤ (p : ℝ)⁻¹) (h : ∀ f : Γ →ₜ* Multiplicative ℤ_[p], (∀ x, η x = 1 → f x = 1) → f g = 1) : η g = 1 := by
  have := FiniteDimensional.complete ℚ_[p] F
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := F)
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  have lg : ∀ x, HasLog p (η x) := fun x => .of_lt p ((le x).trans_lt (Pow.inv_p_lt p))
  have fin := (lg g).padicLog_eq_zero_iff.1 ((Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun l => by
    obtain ⟨f, k⟩ := exists_int (fun x => l (P.padicLogarithm (η x))) (l.continuous_of_finiteDimensional.comp
      (continuous_iff_continuousAt.2 fun x => (lg x).continuousAt_padicLog.comp c.continuousAt)) fun x y => by rw [η.map_mul, (lg x).padicLog_mul (lg y), map_add]
    exact (k g).1 (h f fun x e => by simp [k, e]))
  have np : ‖(p : F)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  let O := (NormedField.valuation (K := F)).integer
  have dv {x : O} : (p : O) ∣ x ↔ ‖x.1‖ ≤ ‖(p : F)‖ := (Valuation.integer.integers _).dvd_iff_le
  exact congrArg Subtype.val (eq_one_of_dvd (O := O) (x := ⟨η g, fin.norm_eq_one.le⟩) odd (fun u => (Pow.inv_p_lt p).not_ge (by simpa [np] using (@dv 1).1 u.dvd))
    (dv.2 ((le g).trans np.ge)) (isOfFinOrder_iff_pow_eq_one.2 (fin.exists_pow_eq_one.imp fun _ h => ⟨h.1, Subtype.ext h.2⟩)))

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
def coord {n : ℕ} (i : Fin n) : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
  ⟨.mk' (fun x => .ofAdd (x.toAdd i)) fun _ _ => rfl, continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)⟩
theorem sep [IsMulTorsionFree G] {x : G} (h : ∀ f : G →ₜ* Multiplicative ℤ_[p], f x = 1) : x = 1 :=
  let ⟨_, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (G := G); e.toMulEquiv.map_eq_one_iff.1 (funext fun i => h ((coord i).comp ⟨e.toMonoidHom, e.continuous⟩))

theorem exists_torus (S : Set (G →ₜ* Multiplicative ℤ_[p])) : ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (_ : IsFiniteZpModule p H) (_ : IsMulTorsionFree H)
    (π : G →ₜ* H), Function.Surjective π ∧ ∀ x, π x = 1 ↔ ∀ f ∈ S, f x = 1 := by
  let N := ⨅ f : S, f.1.toMonoidHom.ker
  have : IsClosed (N : Set G) := by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun f => isClosed_eq f.1.continuous continuous_const
  let π : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, continuous_quot_mk⟩
  have s : Function.Surjective π := Quot.mk_surjective
  have k : ∀ x, π x = 1 ↔ ∀ f ∈ S, f x = 1 := fun x => (QuotientGroup.eq_one_iff x).trans (Subgroup.mem_iInf.trans Subtype.forall)
  refine ⟨_, _, _, .of_surjective π s, .of_not_isOfFinOrder (s.forall.2 fun x ne f => ne ?_), π, s, k⟩
  obtain ⟨n, l, e⟩ := f.exists_pow_eq_one
  rw [← map_pow, k] at e
  exact (k x).2 fun f m => (pow_eq_one_iff_left l.ne').1 (by rw [← map_pow, e f m])

theorem extend [IsMulTorsionFree G] {ι M : Type} {Γ : ι → Type} [∀ i, Group (Γ i)] [∀ i, TopologicalSpace (Γ i)] [Group M] [TopologicalSpace M] (π : ∀ i, Γ i →ₜ* G)
    (wide : ∀ f : ∀ i, Γ i →ₜ* Multiplicative ℤ_[p], ∃ F : G →ₜ* Multiplicative ℤ_[p], ∀ i g, F (π i g) = f i g) (v : ι) [CompactSpace (Γ v)] (η : Γ v →ₜ* M)
    (h : ∀ g, (∀ f : Γ v →ₜ* Multiplicative ℤ_[p], f g = 1) → η g = 1) : ∃ χ : G →ₜ* M, (∀ g, χ (π v g) = η g) ∧ ∀ u ≠ v, ∀ g, χ (π u g) = 1 := by
  classical
  choose F k using fun f => wide (Pi.mulSingle v f)
  let q : Γ v →ₜ* (π v).toMonoidHom.range := ⟨MonoidHom.rangeRestrict _, (π v).continuous.subtype_mk _⟩
  have s : Function.Surjective q := MonoidHom.rangeRestrict_surjective _
  have := IsFiniteZpModule.subgroup (π v).toMonoidHom.range (isCompact_range (π v).continuous).isClosed
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (G := (π v).toMonoidHom.range)
  let r := ContinuousMonoidHom.comp ⟨e.toMonoidHom, e.continuous⟩ q
  obtain ⟨χ, hχ⟩ := BaseAux.descend r (e.surjective.comp s) η fun g z => h g fun f => by
    simpa [show π v g = 1 from congrArg Subtype.val (e.toMulEquiv.map_eq_one_iff.1 z)] using (k f v g).symm
  refine ⟨χ.comp ⟨.mk' (fun x => .ofAdd fun i => (F ((coord i).comp r) x).toAdd) fun x y => funext fun i => map_mul (F _) x y,
    continuous_ofAdd.comp (continuous_pi fun i => continuous_toAdd.comp (F _).continuous)⟩, fun g => (congrArg χ (funext fun i => (k _ v g).trans ?_)).trans (hχ g),
    fun u n g => (congrArg χ (funext fun i => (k _ u g).trans ?_)).trans (map_one χ)⟩
  · rw [Pi.mulSingle_eq_same]; rfl
  · rw [Pi.mulSingle_eq_of_ne n]; rfl

variable {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
def characterZariskiNhds (χ : Chars G C) : Filter (Chars G C) where
  sets := {U | ∃ f : Chars G C → C, Chars.Hol f ∧ f χ ≠ 0 ∧ ∀ χ, f χ ≠ 0 → χ ∈ U}
  univ_sets := ⟨_, .const 1, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨f, a, b, c⟩ l => ⟨f, a, b, fun _ n => l (c _ n)⟩
  inter_sets := fun ⟨_, a, b, c⟩ ⟨_, x, y, z⟩ => ⟨_, a.mul x, mul_ne_zero b y, fun _ n => (mul_ne_zero_iff.1 n).imp (c _) (z _)⟩
theorem zariski_eventually_not_isOfFinOrder (p : ℕ) [Fact p.Prime] [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] {χ : Chars G C} {g : G} {μ : C} (h : ¬ IsOfFinOrder (χ g * μ)) : ∀ᶠ χ in characterZariskiNhds χ, ¬ IsOfFinOrder (χ g * μ) := by
  by_cases e : ∃ χ : Chars G C, IsOfFinOrder (χ g * μ)
  swap; exact .of_forall (not_exists.1 e)
  obtain ⟨η, f⟩ := e
  have lg : ∀ χ : Chars G C, HasLog p (χ g).1 := fun χ => .of_lt p (χ.norm_sub_one_lt g)
  have l : HasLog p μ := by simpa using (lg η).inv.mul (HasLog.of_finOrder f)
  simp only [← ((lg _).mul l).padicLog_eq_zero_iff, (lg _).padicLog_mul l] at h ⊢
  exact ⟨fun χ => P.padicLogarithm (χ g).1 + P.padicLogarithm μ, by simpa using (Chars.hol_logForm p (.single g (1 : C))).add (.const (P.padicLogarithm μ)), h, fun _ => id⟩
end ArtinSoluble.L.Crys.WideLevels
