import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DiscParameter

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
open IntermediateField Pointwise MulAction

variable {K Γ M : Type} [Field K] [Field M] [Algebra K M] [Group Γ] [TopologicalSpace Γ]
  [MulSemiringAction Γ M] {V : ValuationSubring M} {u x : M}

variable (K Γ) in
structure IsCover (u : M) : Prop where
  smooth : ∀ x : M, IsOpen {g : Γ | g • x = x}
  transcendental : Transcendental K u
  fixed : ∀ x : M, (∀ g : Γ, g • x = x) ↔ x ∈ K⟮u⟯

namespace IsCover
variable (h : IsCover K Γ u)
include h

theorem smul_constant (g : Γ) (c : K) : g • algebraMap K M c = algebraMap K M c :=
  (h.fixed _).2 (IntermediateField.algebraMap_mem _ c) g

theorem smul_self (g : Γ) : g • u = u := (h.fixed _).2 (mem_adjoin_simple_self K u) g

theorem sub_ne_zero (a : K) : u - algebraMap K M a ≠ 0 :=
  _root_.sub_ne_zero.2 fun e => h.transcendental (e ▸ isAlgebraic_algebraMap a)

theorem ne_zero : u ≠ 0 := by simpa using h.sub_ne_zero 0

theorem sub (a : K) : IsCover K Γ (u - algebraMap K M a) where
  smooth := h.smooth
  transcendental k := h.transcendental (by simpa using k.add (isAlgebraic_algebraMap a))
  fixed x := by
    have le (y : M) (b : K) : K⟮y - algebraMap K M b⟯ ≤ K⟮y⟯ := adjoin_simple_le_iff.2
      (sub_mem (mem_adjoin_simple_self K y) (IntermediateField.algebraMap_mem _ b))
    rw [h.fixed, (le u a).antisymm (by simpa using le (u - algebraMap K M a) (-a))]

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

theorem isAlgebraic : Algebra.IsAlgebraic K⟮u⟯ M :=
  isAlgebraic_of_fixed h.smooth fun x hx => ⟨⟨x, (h.fixed x).1 hx⟩, rfl⟩

theorem valuation_smul (s : stabilizer Γ V) (x : M) : V.valuation (s • x) = V.valuation x := by
  have key (s : stabilizer Γ V) (x : M) : V.valuation x ≤ V.valuation (s • x) := by
    by_contra! lt
    have (n : ℕ) : V.valuation (s ^ (n + 1) • x) < V.valuation x := by
      induction n with
      | zero => simpa using lt
      | succ n ih =>
        have := (smul_valuation_lt s.1).2 ih
        rw [show s.1 • V = V from s.2] at this
        rw [pow_succ', mul_smul]
        exact this.trans lt
    obtain ⟨n, hn, e⟩ := exists_pow_smul_eq h.smooth s.1 x
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (this n).ne (congrArg _ e)
  exact le_antisymm (by simpa using key s⁻¹ (s • x)) (key s x)

variable [IsAlgClosed K] (hu : IsParameter K V u)
include hu

theorem smul_sub_lt_one (s : stabilizer Γ V) (hx : x ∈ V) : V.valuation (s • x - x) < 1 := by
  obtain ⟨c, hc⟩ := exists_constant hu.ne (h.isAlgebraic.1 x) hx
  simpa [Subgroup.smul_def, smul_sub, h.smul_constant] using
    V.valuation.map_sub_lt ((h.valuation_smul s _).trans_lt hc) hc

variable [Finite Γ]

theorem le_of_fixed (hx : ∀ s : stabilizer Γ V, s • x = x) (h1 : V.valuation x < 1) :
    V.valuation x ≤ V.valuation u := by
  classical
  have := Fintype.ofFinite Γ
  have norm (w : M) (hw : V.valuation w < 1) (H : ∀ g : Γ, g • w = w ∨ V.valuation (g • w) = 1) :
      V.valuation w ≤ V.valuation u := by
    have e : V.valuation (∏ a ∈ (finite_orbit h.smooth w).toFinset, a) = V.valuation w := by
      rw [map_prod]
      refine Finset.prod_eq_single_of_mem w (by simp) fun a ha => ?_
      obtain ⟨g, rfl⟩ := (Set.Finite.mem_toFinset _).1 ha
      exact (H g).resolve_left
    refine e ▸ hu.le_of_lt_one ((h.fixed _).1 fun g => ?_) (e.trans_lt hw)
    rw [Finset.smul_prod']
    exact Finset.prod_equiv (toPerm g) (by simp [← orbit_eq_iff]) fun _ _ => rfl
  choose! a ha using fun (g : Γ) (hg : g • V ≠ V) => show ∃ a ∈ V, g • a ∉ V by
    simpa using mt (smul_eq_of_mapsTo h.smooth) hg
  obtain ⟨y, hy, H⟩ := exists_separating h.smooth V (insert x (Finset.univ.image a))
  have hy1 := valuation_eq_one_of_sub_one hy
  rw [Valuation.map_sub_swap] at hy
  have h₁ := norm (1 - y) hy fun g => (H g).1.imp (fun e => by simp [smul_sub, e])
    fun e => by simpa [smul_sub] using V.valuation.map_one_sub_of_lt e
  have h₂ := norm (1 - y - y * (y * x)) (V.valuation.map_sub_lt hy (by simpa [hy1] using h1))
    fun g => (H g).1.imp (fun e => by
      have : g • x = x := hx ⟨g, by_contra fun hg => (ha g hg).2 <| by
        simpa only [← V.valuation_le_one_iff, smul_mul', map_mul, e, hy1, one_mul] using
          (H g).2 (a g) (by simp) (ha g hg).1⟩
      simp [smul_sub, e, this]) fun e => by
      rw [sub_sub, smul_sub, smul_one, smul_add, smul_mul']
      refine V.valuation.map_one_sub_of_lt (V.valuation.map_add_lt e ?_)
      rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2
        ((H g).2 x (by simp) (V.mem_of_valuation_le_one _ h1.le)))).trans_lt e
  simpa [hy1] using V.valuation.map_sub_le h₁ h₂

omit [Finite Γ] in
theorem exists_pow_eq_monomial (x : M) : ∃ n ≠ 0, ∃ (c : K) (k : ℤ),
    V.valuation x ^ (n : ℕ) = V.valuation (algebraMap K M c) ^ n * V.valuation u ^ k := by
  obtain ⟨n, hn, y, e⟩ := exists_valuation_pow_eq V (h.isAlgebraic.1 x)
  obtain ⟨c, k, e'⟩ := exists_valuation_eq_monomial hu.ne y.2
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
  exact ⟨n, hn, c, k, by simpa using e.trans e'⟩

theorem exists_monomial_of_fixed (hx : ∀ s : stabilizer Γ V, s • x = x) (h0 : x ≠ 0) :
    ∃ (c : K) (k : ℤ), V.valuation (x / algebraMap K M c) = V.valuation u ^ k := by
  obtain ⟨n, hn, c, k, e⟩ := h.exists_pow_eq_monomial hu x
  have hc : c ≠ 0 := by rintro rfl; simp [hn, h0] at e
  have key : V.valuation (x / algebraMap K M c / u ^ (k / n)) ^ n = V.valuation u ^ (k % n) := by
    rw [map_div₀, map_div₀, div_pow, div_pow, e, mul_div_cancel_left₀ _ (by simp [hc]), Int.emod_def,
      zpow_sub₀ hu.pos.ne', zpow_mul', map_zpow₀, zpow_natCast]
  rcases (Int.emod_nonneg k (b := n) (by simpa)).eq_or_lt with hk | hk
  · rw [← hk, zpow_zero, pow_eq_one_iff_left hn, map_div₀, map_zpow₀] at key
    exact ⟨c, _, eq_of_div_eq_one key⟩
  have := h.le_of_fixed hu (x := x / algebraMap K M c / u ^ (k / n)) (fun s => by
    rw [smul_div₀', smul_div₀', hx, Subgroup.smul_def, Subgroup.smul_def, h.smul_constant,
      (h.fixed _).2 (zpow_mem (mem_adjoin_simple_self K u) _)])
    ((pow_lt_one_iff hn).1 (key.trans_lt (zpow_lt_one₀ hu.pos hu.lt_one hk)))
  have := pow_le_pow_left' this n
  rw [key, ← zpow_natCast, zpow_le_zpow_iff_right_of_lt_one₀ hu.pos hu.lt_one] at this
  exact (this.not_gt (Int.emod_lt_of_pos _ (by omega))).elim

theorem exists_generator : ∃ (π : M) (m : ℕ), m ∣ Nat.card (stabilizer Γ V) ∧
    V.valuation π ^ m = V.valuation u ∧
    ∀ x ≠ 0, ∃ (c : K) (j : ℤ), V.valuation (x / algebraMap K M c) = V.valuation π ^ j := by
  have := Fintype.ofFinite (stabilizer Γ V)
  have he := Nat.card_pos (α := stabilizer Γ V)
  let A : AddSubgroup ℤ :=
    { carrier := {k | ∃ x, V.valuation x ^ Nat.card (stabilizer Γ V) = V.valuation u ^ k}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, by rw [map_mul, mul_pow, hx, hy, zpow_add₀ hu.pos.ne']⟩
      neg_mem' := fun ⟨x, hx⟩ => ⟨x⁻¹, by rw [map_inv₀, inv_pow, hx, zpow_neg]⟩ }
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ k, k ∈ A ↔ (d : ℤ) ∣ k := by
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic A
    exact ⟨d.natAbs, fun k => by
      rw [hd, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff, Int.natAbs_dvd]⟩
  obtain ⟨π, hπ⟩ := (hd d).2 dvd_rfl
  obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1 ((hd _).1 ⟨u, (zpow_natCast _ _).symm⟩)
  refine ⟨π, m, Dvd.intro_left d hm.symm, (pow_left_inj₀ zero_le zero_le he.ne').1 ?_, fun x hx => ?_⟩
  · rw [pow_right_comm, hπ, zpow_natCast, hm, pow_mul]
  obtain ⟨c, k, e⟩ := h.exists_monomial_of_fixed hu (x := ∏ s : stabilizer Γ V, s • x)
    (fun s => Finset.smul_prod_perm x s)
    (Finset.prod_ne_zero_iff.2 fun s _ => (smul_ne_zero_iff_ne s).2 hx)
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c he
  replace e : V.valuation (x / algebraMap K M c) ^ Nat.card (stabilizer Γ V) = V.valuation u ^ k := by
    simpa only [map_div₀, map_prod, h.valuation_smul, Finset.prod_const, Finset.card_univ,
      Fintype.card_eq_nat_card, map_pow, div_pow] using e
  obtain ⟨j, rfl⟩ := (hd k).1 ⟨_, e⟩
  refine ⟨c, j, (pow_left_inj₀ zero_le zero_le he.ne').1 ?_⟩
  rw [e, zpow_mul, ← hπ, ← zpow_natCast, ← zpow_natCast, zpow_comm]

variable [FaithfulSMul Γ M] (tame : V.valuation (Nat.card (stabilizer Γ V) : M) = 1)
include tame

omit hu [IsAlgClosed K] [Finite Γ] in
theorem eq_one_of_wild {s : stabilizer Γ V} (hs : ∀ x ≠ 0, V.valuation (s • x - x) < V.valuation x) :
    s = 1 := by
  refine eq_of_smul_eq_smul fun y : M => ?_
  rw [one_smul, ← sub_eq_zero]
  have sum : ∑ i ∈ .range (Nat.card (stabilizer Γ V)), s ^ i • (s • y - y) = 0 := by
    simp only [smul_sub, smul_smul, ← pow_succ]
    rw [Finset.sum_range_sub fun i => s ^ i • y, pow_card_eq_one', pow_zero, sub_self]
  generalize s • y - y = x at sum
  by_contra hx
  have near (i : ℕ) : V.valuation (s ^ i • x - x) < V.valuation x := by
    induction i with
    | zero => simpa [zero_lt_iff] using hx
    | succ i ih =>
      simpa [smul_sub, pow_succ', mul_smul] using
        V.valuation.map_add_lt ((h.valuation_smul s _).trans_lt ih) (hs x hx)
  have := V.valuation.map_sum_lt (s := .range (Nat.card (stabilizer Γ V))) (by simpa using hx)
    fun i _ => near i
  rw [Finset.sum_sub_distrib, sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_sub,
    Valuation.map_neg, map_mul, tame, one_mul] at this
  exact this.false

theorem exists_uniformiser : ∃ π : M, V.valuation π ^ Nat.card (stabilizer Γ V) = V.valuation u ∧
    ∀ s s' : stabilizer Γ V, s ≠ s' → V.valuation (s • π - s' • π) = V.valuation π := by
  classical
  obtain ⟨π, m, hm, hπ, gen⟩ := h.exists_generator hu
  let χ (s : stabilizer Γ V) : M →*₀ IsLocalRing.ResidueField V :=
    (IsLocalRing.residue V).toMonoidWithZeroHom.comp
    { toFun x := ⟨s • x / x, V.mem_of_valuation_le_one _ <| by
        rw [map_div₀, h.valuation_smul]; exact div_self_le_one _⟩
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_mul' x y := by ext; simp [mul_div_mul_comm] }
  have eq_iff (s s') {x : M} (hx : x ≠ 0) :
      χ s x = χ s' x ↔ V.valuation (s • x - s' • x) < V.valuation x := residue_eq_iff.trans <| by
    change V.valuation (s • x / x - s' • x / x) < 1 ↔ _
    rw [← sub_div, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using hx)]
  have one (s) {x : M} (hx : x ≠ 0) (H : V.valuation (s • x - x) < V.valuation x) : χ s x = 1 := by
    refine ((eq_iff s 1 hx).2 (by simpa using H)).trans (Eq.trans ?_ (map_one (IsLocalRing.residue V)))
    exact congrArg (IsLocalRing.residue V) (Subtype.ext (by simp [hx]))
  have congr (s) {x y : M} (e : V.valuation x = V.valuation y) : χ s x = χ s y := by
    obtain ⟨a, rfl⟩ := (V.valuation_eq_iff x y).1 e
    rw [map_mul, one s (by simp) (by simpa using h.smul_sub_lt_one hu s a.1.2), one_mul]
  have m0 : 0 < m := Nat.pos_of_dvd_of_pos hm Nat.card_pos
  have π0 : π ≠ 0 := by rintro rfl; exact hu.pos.ne (by simpa [m0.ne'] using hπ)
  have inj : Function.Injective (χ · π) := fun s s' e => by
    refine (inv_mul_eq_one.1 <| h.eq_one_of_wild tame fun x hx => ?_).symm
    obtain ⟨c, j, hc⟩ := gen x hx
    have c0 : algebraMap K M c ≠ 0 := fun k =>
      zpow_ne_zero j (V.valuation.ne_zero_iff.2 π0) (by simp [← hc, k])
    have (s : stabilizer Γ V) : χ s x = χ s π ^ j := by
      rw [← map_zpow₀, ← congr s (hc.trans (map_zpow₀ ..).symm), map_div₀,
        one s c0 (by simpa [Subgroup.smul_def, h.smul_constant, zero_lt_iff] using c0), div_one]
    rw [← h.valuation_smul s', smul_sub, smul_smul, mul_inv_cancel_left, ← eq_iff _ _ hx, this, this]
    exact congrArg (· ^ j) e
  have root (s) : χ s π ^ m = 1 := by
    rw [← map_pow, congr s ((map_pow ..).trans hπ)]
    exact one s hu.ne_zero (by simpa [Subgroup.smul_def, h.smul_self] using hu.pos)
  have : Nat.card (stabilizer Γ V) ≤ m := by
    have := Fintype.ofFinite (stabilizer Γ V)
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_le_card_of_injOn (χ · π) (fun s _ => by simp [m0, root]) inj.injOn).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots m 1))
  refine ⟨π, this.antisymm (Nat.le_of_dvd Nat.card_pos hm) ▸ hπ, fun s s' ne => ?_⟩
  exact (V.valuation.map_sub_le (h.valuation_smul s π).le (h.valuation_smul s' π).le).eq_of_not_lt
    fun k => ne (inj ((eq_iff s s' π0).2 k))

theorem exists_integral_basis {n : ℕ} (σ : Fin (n + 1) ≃ stabilizer Γ V) : ∃ π : M, V.valuation π < 1 ∧
    V.valuation (Matrix.vandermonde (σ · • π)).det ^ 2 = V.valuation u ^ n ∧
    ∀ x ∈ V, ∃ a : Fin (n + 1) → M, (∀ j, a j ∈ V ∧ ∀ s : stabilizer Γ V, s • a j = a j) ∧
      ∀ s : stabilizer Γ V, s • x = ∑ j : Fin (n + 1), (s • π) ^ j.1 * a j := by
  obtain ⟨π, hπ, apart⟩ := h.exists_uniformiser hu tame
  rw [← Nat.card_congr σ, Nat.card_fin] at hπ
  have π1 : V.valuation π < 1 := (pow_lt_one_iff (by simp)).1 (hπ.trans_lt hu.lt_one)
  have π0 : π ≠ 0 := by rintro rfl; exact hu.pos.ne (by simpa using hπ)
  have pos : 0 < V.valuation π := by simpa [zero_lt_iff] using π0
  have apart' (i j) (hj : j ∈ Finset.Ioi i) := apart _ _ (σ.injective.ne (Finset.mem_Ioi.1 hj).ne')
  refine ⟨π, π1, ?_, fun x hx => ?_⟩
  · simp only [Matrix.det_vandermonde, map_prod]
    rw [Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl (apart' i), sq]
    simp only [← Finset.prod_mul_distrib]
    rw [Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun _ _ => V.valuation π, ← hπ, pow_right_comm]
    simp [Finset.card_compl]
  let w (i) : V := ⟨σ i • π / π, (valuation_le_iff_div_mem π0).1 (h.valuation_smul _ _).le⟩
  have : IsUnit (Matrix.vandermonde w) := by
    simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde, IsUnit.prod_iff]
    intro i _ j hj
    simp [V.valuation_eq_one_iff, w, ← sub_div, apart' i j hj, π0]
  obtain ⟨b, hb⟩ := Matrix.mulVec_surjective_iff_isUnit.2 this fun i =>
    ⟨σ i • x, by rwa [← V.valuation_le_one_iff, h.valuation_smul, V.valuation_le_one_iff]⟩
  obtain ⟨a, ha, sum⟩ : ∃ a : Fin (n + 1) → M, (∀ j, V.valuation (a j) * V.valuation π ^ j.1 ≤ 1) ∧
      ∀ s : stabilizer Γ V, s • x = ∑ j : Fin (n + 1), (s • π) ^ j.1 * a j := by
    refine ⟨fun j => b j / π ^ j.1, fun j => by simp [π0], σ.surjective.forall.2 fun i => ?_⟩
    simpa [Matrix.mulVec, dotProduct, w, div_pow, div_mul_eq_mul_div, mul_div_assoc] using
      congrArg V.subtype (congrFun hb i).symm
  have fixed (j) (s : stabilizer Γ V) : s • a j = a j := by
    refine sub_eq_zero.1 (congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      (f := (σ · • π)) (v := fun j => s • a j - a j) (fun i j e => ?_) fun i => ?_) j)
    · exact σ.injective (by_contra fun ne => pos.ne (by simpa [e] using apart _ _ ne))
    · have := congrArg (s • ·) (sum (s⁻¹ * σ i))
      simp only [Finset.smul_sum, smul_mul', smul_pow', smul_smul, mul_inv_cancel_left] at this
      simp only [mul_sub, Finset.sum_sub_distrib, ← this, ← sum, sub_self]
  refine ⟨a, fun j => ⟨by_contra fun hj => ?_, fixed j⟩, sum⟩
  have := (h.le_of_fixed hu (x := (a j)⁻¹) (fun s => by rw [smul_inv'', fixed])
    (V.inv_mem_nonunits_iff.2 (.inr hj))).trans_lt (hπ ▸ pow_lt_pow_right_of_lt_one₀ pos π1 j.2)
  rw [← V.valuation_le_one_iff, not_le] at hj
  rw [map_inv₀, inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hj)] at this
  exact this.not_ge (ha j)

end IsCover
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
