import Gln.AnabelianGeometry.PadicSection.Index.MattuckDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
open AddSubgroup Function

variable {A : Type} [AddCommGroup A] {V P : AddSubgroup A} {N n : ℕ}

def divisionIndex (V : AddSubgroup A) (N : ℕ) : ℕ := V.relIndex (V.comap (nsmulAddMonoidHom N))

private theorem le_comap_nsmul (V : AddSubgroup A) (N : ℕ) : V ≤ V.comap (nsmulAddMonoidHom N) :=
  fun _ h => V.nsmul_mem h N

private theorem relIndex_comap_nsmul (hN : Surjective (nsmulAddMonoidHom (α := A) N)) (h : V ≤ P) :
    V.relIndex (P.comap (nsmulAddMonoidHom N)) = divisionIndex V N * V.relIndex P := by
  rw [← relIndex_mul_relIndex _ _ _ (le_comap_nsmul V N) (comap_mono h), relIndex_comap,
    map_comap_eq_self_of_surjective hN, divisionIndex]

theorem divisionIndex_eq (hN : Surjective (nsmulAddMonoidHom (α := A) N)) (h : V ≤ P)
    (hfin : V.relIndex P ≠ 0) : divisionIndex V N = divisionIndex P N := by
  refine mul_right_cancel₀ hfin ?_
  rw [← relIndex_comap_nsmul hN h, ← relIndex_mul_relIndex _ _ _ h (le_comap_nsmul P N), mul_comm,
    divisionIndex]

theorem divisionIndex_pow (hn : Surjective (nsmulAddMonoidHom (α := A) n)) (V : AddSubgroup A)
    (r : ℕ) : divisionIndex V (n ^ r) = divisionIndex V n ^ r := by
  induction r with
  | zero => exact relIndex_eq_one.2 fun x hx => by simpa using hx
  | succ r ih =>
    have h : V.comap (nsmulAddMonoidHom (n ^ (r + 1))) =
        (V.comap (nsmulAddMonoidHom (n ^ r))).comap (nsmulAddMonoidHom n) := by
      ext x
      simp only [mem_comap, nsmulAddMonoidHom_apply, pow_succ, mul_smul]
    rw [divisionIndex, h, relIndex_comap_nsmul hn (le_comap_nsmul V _), pow_succ', ← ih]
    rfl

private theorem mul_le_divisionIndex (hN : Surjective (nsmulAddMonoidHom (α := A) N))
    (hV : ∀ x ∈ V, N • x = 0 → x = 0) (hfin : divisionIndex V N ≠ 0) {k : ℕ} {x : Fin k → A}
    (hx : ∀ i, x i ∈ V) (hsep : ∀ i j, ∀ z ∈ V, x i - x j = N • z → i = j) :
    {t : A | N • t = 0}.ncard * k ≤ divisionIndex V N := by
  choose y hy using fun i => hN (x i)
  simp only [nsmulAddMonoidHom_apply] at hy
  let W := V.comap (nsmulAddMonoidHom N)
  have : Finite (W ⧸ V.addSubgroupOf W) := Nat.finite_of_card_ne_zero hfin
  have hmul (t : {t : A | N • t = 0}) (i) : N • (t.1 + y i) = x i := by
    rw [smul_add, hy, t.2, zero_add]
  let f (q : {t : A | N • t = 0} × Fin k) : W ⧸ V.addSubgroupOf W :=
    QuotientAddGroup.mk ⟨q.1 + y q.2, show N • _ ∈ V from (hmul q.1 q.2).symm ▸ hx q.2⟩
  have hf : Injective f := by
    rintro ⟨t, i⟩ ⟨s, j⟩ h
    have hmem : t.1 + y i - (s.1 + y j) ∈ V :=
      mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 h)
    obtain rfl := hsep i j _ hmem (by rw [smul_sub, hmul, hmul])
    have := hV _ hmem (by rw [smul_sub, hmul, hmul, sub_self])
    exact Prod.ext (Subtype.ext (add_right_cancel (sub_eq_zero.1 this))) rfl
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin] at this

private theorem le_of_pow_le_pow_add {a q m₀ : ℕ} (hq : q ≠ 0) (h : ∀ m, a ^ m ≤ q ^ (m + m₀)) :
    a ≤ q := by
  by_contra! hlt
  have hq' : (0 : ℚ) < q := by positivity
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((q : ℚ) ^ m₀) ((one_lt_div hq').2 (Nat.cast_lt.2 hlt))
  rw [div_pow, lt_div_iff₀' (by positivity), ← pow_add] at hm
  exact (h m).not_gt (mod_cast hm)

theorem pow_le_divisionIndex {d e : ℕ} (hn : 0 < n)
    (hdiv : ∀ r, Surjective (nsmulAddMonoidHom (α := A) (n ^ r)))
    (hcard : ∀ r, {t : A | n ^ r • t = 0}.ncard = (n ^ r) ^ d) (hV : ∀ x ∈ V, n • x = 0 → x = 0)
    (hg : HasGrowth n e V) (hfin : divisionIndex V n ≠ 0) : n ^ (d + e) ≤ divisionIndex V n := by
  have hpow := divisionIndex_pow (pow_one n ▸ hdiv 1) V
  have hV' (r : ℕ) : ∀ x ∈ V, n ^ r • x = 0 → x = 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      exact fun x hx h => hV x hx (ih _ (V.nsmul_mem hx n) (by rwa [smul_smul, ← pow_succ]))
  obtain ⟨m₀, hg⟩ := hg
  refine le_of_pow_le_pow_add (m₀ := m₀) hfin fun m => ?_
  obtain ⟨x, hx, hsep⟩ := hg m
  have h := mul_le_divisionIndex (hdiv _) (hV' _) (by rw [hpow]; positivity) hx hsep
  rw [hpow, hcard, ← pow_mul, ← pow_add] at h
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hn (by nlinarith [Nat.zero_le (m₀ * d)])).trans h

theorem HasGrowth.comap {G : Type} [AddCommGroup G] {φ : A →+ G} {U : AddSubgroup G} {e : ℕ}
    (h : HasGrowth n e (P.map φ ⊓ U)) : HasGrowth n e (U.comap φ ⊓ P) := by
  obtain ⟨m₀, h⟩ := h
  refine ⟨m₀, fun m => ?_⟩
  obtain ⟨x, hx, hsep⟩ := h m
  choose y hy hxy using fun i => (hx i).1
  refine ⟨y, fun i => ⟨show φ _ ∈ U from (hxy i).symm ▸ (hx i).2, hy i⟩, fun i j z hz hij => ?_⟩
  exact hsep i j (φ z) ⟨⟨z, hz.2, rfl⟩, hz.1⟩ (by rw [← hxy, ← hxy, ← map_sub, hij, map_nsmul])

end MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
