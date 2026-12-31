import Gln.AnabelianGeometry.Foundations.Combinatorics.SubmoduleMobius.IntervalSum
noncomputable section
open Classical Module Set
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics
open Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {k : ℕ}

theorem exists_generator_maximalIdeal_and_isNoetherianRing {Om : Type} [Field Om] {ψ : AddChar K Om} (H : Fr O π ψ) :
    ∃ p : O, (p : K) = π ∧ IsLocalRing.maximalIdeal O = Ideal.span {p} ∧
      (∀ x : O, x ≠ 0 → ∃ n : ℕ, Associated (p ^ n) x) ∧ IsNoetherianRing O := by
  obtain ⟨-, h1, h2, -⟩ := H
  let p : O := ⟨π, O.mem_of_valuation_le_one _ h1.le⟩
  have h0 : 0 < O.valuation π := zero_lt_iff.2 (by simp)
  have hp : p ∈ IsLocalRing.maximalIdeal O := (O.valuation_lt_one_iff p).2 h1
  have a : ∀ x : O, x ≠ 0 → ∃ n : ℕ, Associated (p ^ n) x := fun x hx => by
    obtain ⟨n, hn⟩ := h2 x (by simpa using hx)
    have : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ h0 h1).1 (hn ▸ O.valuation_le_one x)
    lift n to ℕ using this
    rw [zpow_natCast, ← map_pow, O.valuation_eq_iff] at hn
    obtain ⟨u, hu⟩ := hn
    exact ⟨n, u, Subtype.ext (by rw [← hu, mul_comm]; simp [p])⟩
  have b : IsLocalRing.maximalIdeal O = Ideal.span {p} := by
    refine le_antisymm (fun x hx => ?_) (by simpa using hp)
    by_cases h : x = 0
    · simp [h]
    obtain ⟨_ | n, hn⟩ := a x h
    · exact absurd (associated_one_iff_isUnit.1 (by simpa using hn.symm)) hx
    · exact Ideal.mem_span_singleton.2 ((dvd_pow_self p n.succ_ne_zero).trans hn.dvd)
  have := IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨p, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal p (fun h => π.ne_zero (congrArg Subtype.val h)) b, a _⟩
  exact ⟨p, rfl, b, a, inferInstance⟩

theorem exists_pow_smul_mem_of_span_eq_top {p : O} (a : ∀ x : O, x ≠ 0 → ∃ n : ℕ, Associated (p ^ n) x) {L : Submodule O (Fin k → K)}
    (h : Submodule.span K (L : Set (Fin k → K)) = ⊤) (y : Fin k → K) : ∃ j : ℕ, p ^ j • y ∈ L := by
  have hy : y ∈ Submodule.span K (L : Set (Fin k → K)) := h ▸ trivial
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨0, by simpa using hx⟩
  | zero => simp
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, mul_smul]; exact L.smul_mem _ hi
    · rw [pow_add, mul_smul]; exact L.smul_mem _ hj
  | smul c x _ hx =>
    obtain ⟨i, hi⟩ := hx
    by_cases hc : c ∈ O
    · exact ⟨i, by rw [smul_comm]; exact L.smul_mem ⟨c, hc⟩ hi⟩
    have h0 : c ≠ 0 := fun h => hc (h ▸ zero_mem _)
    obtain ⟨n, hn⟩ := a ⟨c⁻¹, (O.mem_or_inv_mem c).resolve_left hc⟩ fun h => inv_ne_zero h0 (congrArg Subtype.val h)
    obtain ⟨u, hu⟩ := hn.symm.dvd
    refine ⟨i + n, ?_⟩
    rw [pow_add, hu, ← mul_assoc, mul_comm, mul_smul, mul_smul]
    refine L.smul_mem _ ?_
    change p ^ i • c⁻¹ • c • x ∈ L
    rwa [inv_smul_smul₀ h0]

theorem exists_not_and_succ {P : ℕ → Prop} (h0 : ¬ P 0) {n : ℕ} (h : P n) : ∃ i, ¬ P i ∧ P (i + 1) := by
  induction n with
  | zero => exact absurd h h0
  | succ n ih => by_cases h' : P n; exacts [ih h', ⟨n, h', h⟩]

variable {φ : (Fin k → K) ≃+ (Fin k → K)}

theorem finsum_lattices_eq_finsum_Icc [IsNoetherianRing O] {A B : Submodule O (Fin k → K)} [Finite (Icc A B)] (hB : B.FG)
    (hA : Submodule.span K (A : Set (Fin k → K)) = ⊤) (hφ : ∀ x ∈ B, φ x ∈ A) (F : Lat O φ → ℤ)
    (G : Submodule O (Fin k → K) → ℤ) (h : ∀ L, F L = if L.1 ∈ Icc A B then G L.1 else 0) :
    {L | F L ≠ 0}.Finite ∧ ∑ᶠ L, F L = ∑ᶠ W : Icc A B, G W.1 := by
  let ι : Icc A B → Lat O φ := fun W => ⟨W.1, hB.of_le W.2.2,
    eq_top_iff.2 (hA ▸ Submodule.span_mono W.2.1), fun x hx => W.2.1 (hφ x (W.2.2 hx))⟩
  have hi : Function.Injective ι := fun a b e => Subtype.ext (congrArg (fun L : Lat O φ => L.1) e)
  have hs : ∀ L, F L ≠ 0 → L ∈ range ι := fun L hL =>
    ⟨⟨L.1, by by_contra hn; exact hL (by rw [h, if_neg hn])⟩, rfl⟩
  refine ⟨(finite_range ι).subset hs, ?_⟩
  have : ∑ᶠ W : Icc A B, G W.1 = ∑ᶠ W, F (ι W) := finsum_congr fun W => by rw [h, if_pos W.2]
  rw [this, ← finsum_mem_range hi, ← finsum_mem_univ F]
  exact finsum_mem_inter_support_eq _ _ _ (Set.ext fun b => ⟨fun h => ⟨hs b h.2, h.2⟩, fun h => ⟨trivial, h.2⟩⟩)

variable {Om : Type} [Field Om] {ψ : AddChar K Om} (H : Fr O π ψ) {si : K ≃+* K}
  (hs : ∀ x, si x ∈ O ↔ x ∈ O) (hφ : ∀ c x, φ (c • x) = si c • φ x)
include H hs hφ

theorem finsum_mobius_le_eq_zero (L : Lat O φ) (M : Submodule O (Fin k → K)) (hM : L.1 ≤ M) {y : Fin k → K}
    (h1 : y ∈ M) (h2 : y ∉ L.1) (h3 : φ y ∈ L.1) :
    {L' : Lat O φ | (if L'.1 ≤ M then mu O π φ L L' else 0) ≠ 0}.Finite ∧
      ∑ᶠ L' : Lat O φ, (if L'.1 ≤ M then mu O π φ L L' else 0) = 0 := by
  obtain ⟨p, hp, b, a, _⟩ := exists_generator_maximalIdeal_and_isNoetherianRing H
  have := H.1
  have sm : ∀ (c : O) x, φ x ∈ L.1 → φ (c • x) ∈ L.1 := fun c x hx => by
    have := L.1.smul_mem ⟨si c, (hs _).2 c.2⟩ hx
    change φ ((c : K) • x) ∈ _
    rw [hφ]; exact this
  have ps : ∀ x : Fin k → K, (π : K) • x = p • x := fun x => by rw [← hp]; rfl
  let U : Submodule O (Fin k → K) :=
    { carrier := {x | x ∈ M ∧ φ x ∈ L.1 ∧ (π : K) • x ∈ L.1}
      add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2.1 hy.2.1,
        by rw [smul_add]; exact add_mem hx.2.2 hy.2.2⟩
      zero_mem' := by simp
      smul_mem' := fun c x hx => ⟨M.smul_mem c hx.1, sm c x hx.2.1, by rw [smul_comm]; exact L.1.smul_mem c hx.2.2⟩ }
  have hU : U.FG := (L.2.1.map ((π : K)⁻¹ • LinearMap.id)).of_le fun x hx => ⟨_, hx.2.2, by simp⟩
  have hle : L.1 ≤ U := fun x hx => ⟨hM hx, L.2.2.2 x hx, ps x ▸ L.1.smul_mem p hx⟩
  obtain ⟨_, hz⟩ := finsum_subspaceMoebiusWeight_eq_zero hle hU fun c hc x hx => by
    rw [b, Ideal.mem_span_singleton'] at hc
    obtain ⟨c, rfl⟩ := hc
    rw [mul_smul, ← ps]; exact L.1.smul_mem c hx.2.2
  have hne : L.1 ≠ U := fun e => by
    obtain ⟨j, hj⟩ := exists_pow_smul_mem_of_span_eq_top a L.2.2.1 y
    obtain ⟨i, hi, hi'⟩ := exists_not_and_succ (P := fun j => p ^ j • y ∈ L.1) (by simpa using h2) hj
    refine hi (e.ge ⟨M.smul_mem _ h1, sm _ _ h3, ?_⟩)
    rwa [ps, ← mul_smul, ← pow_succ']
  have := finsum_lattices_eq_finsum_Icc hU L.2.2.1 (fun x hx => hx.2.1) (fun L' : Lat O φ => if L'.1 ≤ M then mu O π φ L L' else 0)
    (fun W => SubspaceMoebiusWeight (Nat.card (κ O)) (length O (W ⧸ L.1.submoduleOf W))) fun L' => by
      rw [mu, ← ite_and]
      exact if_congr ⟨fun h => ⟨h.2.1, fun x hx => ⟨h.1 hx, h.2.2 x hx⟩⟩,
        fun h => ⟨fun x hx => (h.2 hx).1, h.1, fun x hx => (h.2 hx).2⟩⟩ rfl rfl
  exact ⟨this.1, this.2.trans (hz hne).2⟩

theorem finsum_mobius_left_eq_zero (L : Lat O φ) {y : Fin k → K} (h1 : y ∈ L.1) (h2 : φ.symm y ∉ L.1) :
    {L' : Lat O φ | mu O π φ L' L ≠ 0}.Finite ∧ ∑ᶠ L' : Lat O φ, mu O π φ L' L = 0 := by
  obtain ⟨p, hp, b, a, _⟩ := exists_generator_maximalIdeal_and_isNoetherianRing H
  have := H.1
  have ps : ∀ x : Fin k → K, (π : K) • x = p • x := fun x => by rw [← hp]; rfl
  have hpm : p ∈ IsLocalRing.maximalIdeal O := b ▸ Ideal.mem_span_singleton_self p
  let P : Submodule O (Fin k → K) :=
    { carrier := {x | φ.symm x ∈ L.1}
      add_mem' := fun hx hy => by rw [mem_ofPred, map_add]; exact add_mem hx hy
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        have := L.1.smul_mem ⟨si.symm c, (hs _).1 (by simp)⟩ hx
        have e : φ.symm (c • x) = si.symm c • φ.symm x := by
          rw [AddEquiv.symm_apply_eq, hφ]; simp; rfl
        rw [mem_ofPred, e]; exact this }
  let A := P ⊔ IsLocalRing.maximalIdeal O • L.1
  have hA : ∀ W : Submodule O (Fin k → K), A ≤ W ↔ ∀ x ∈ L.1, φ x ∈ W ∧ (π : K) • x ∈ W := fun W => by
    rw [sup_le_iff, Submodule.smul_le]
    refine ⟨fun h x hx => ⟨h.1 (show φ.symm (φ x) ∈ L.1 by simpa using hx), ps x ▸ h.2 p hpm x hx⟩,
      fun h => ⟨fun x hx => by simpa using (h _ hx).1, fun c hc x hx => ?_⟩⟩
    rw [b, Ideal.mem_span_singleton'] at hc
    obtain ⟨c, rfl⟩ := hc
    rw [mul_smul, ← ps]; exact W.smul_mem c (h x hx).2
  have hle : A ≤ L.1 := (hA _).2 fun x hx => ⟨L.2.2.2 x hx, ps x ▸ L.1.smul_mem p hx⟩
  obtain ⟨_, hz⟩ := finsum_subspaceMoebiusWeight_eq_zero hle L.2.1 fun c hc x hx =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul hc hx)
  have hne : A ≠ L.1 := fun e => h2 (Submodule.le_of_le_smul_of_le_jacobson_bot L.2.1
    (IsLocalRing.maximalIdeal_le_jacobson _) e.ge h1)
  have hsp : Submodule.span K (A : Set (Fin k → K)) = ⊤ := by
    rw [eq_top_iff, ← L.2.2.1, Submodule.span_le]
    intro x hx
    have := Submodule.smul_mem _ (π : K)⁻¹ (Submodule.subset_span (R := K) ((hA A).1 le_rfl x hx).2)
    rwa [inv_smul_smul₀ π.ne_zero] at this
  have := finsum_lattices_eq_finsum_Icc L.2.1 hsp (fun x hx => ((hA A).1 le_rfl x hx).1) (fun L' : Lat O φ => mu O π φ L' L)
    (fun W => SubspaceMoebiusWeight (Nat.card (κ O)) (length O (L.1 ⧸ W.submoduleOf L.1))) fun L' => by
      rw [mu]
      exact if_congr (by rw [mem_Icc, hA, and_comm]) rfl rfl
  exact ⟨this.1, this.2.trans (hz hne).1⟩

omit H hs hφ in
theorem lattice_moebius_inversion : MoebiusInversionSemilinear := by
  intro K _ O π Om _ ψ k H si φ hs hφ
  refine ⟨fun L ⟨x, h1, h2⟩ => ?_, fun L M N hle hN => ?_⟩
  · have r := finsum_mobius_left_eq_zero H hs hφ L h1 h2
    have c := finsum_mobius_le_eq_zero H hs hφ L ⊤ le_top trivial h2 (by simpa using h1)
    simp only [le_top, if_true] at c
    exact ⟨r.1, c.1, r.2, c.2⟩
  simp only [finsum_eq_if]
  split_ifs with e
  · subst e
    rw [finsum_eq_single _ L]
    · have hπ : (π : K) ∈ O := O.mem_of_valuation_le_one _ H.2.1.le
      rw [if_pos le_rfl, mu, if_pos ⟨le_rfl, fun x hx => ⟨L.2.2.2 x hx, L.1.smul_mem ⟨_, hπ⟩ hx⟩⟩,
        Submodule.submoduleOf_self, length_eq_zero]
      simp
    · intro L' hne
      rw [mu, ← ite_and, if_neg]
      exact fun h => hne (Subtype.ext (le_antisymm h.1 h.2.1))
  · obtain ⟨x, h1, h2⟩ := SetLike.exists_of_lt (hle.lt_of_ne fun h => e (Subtype.ext h))
    obtain ⟨i, hi, hi'⟩ := exists_not_and_succ (P := fun j => φ^[j] x ∈ L.1) h2 (hN x h1)
    rw [Function.iterate_succ_apply'] at hi'
    refine (finsum_mobius_le_eq_zero H hs hφ L M.1 hle ?_ hi hi').2
    exact MapsTo.iterate (f := φ) (s := (M.1 : Set (Fin k → K))) M.2.2.2 i h1
end PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics
