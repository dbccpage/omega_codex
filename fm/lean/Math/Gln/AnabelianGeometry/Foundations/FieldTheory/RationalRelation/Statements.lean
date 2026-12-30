import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Statements

noncomputable section

namespace PadicSections
namespace G

def RootFixedByFrobeniusPower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (P : Polynomial E) (t : E), P ≠ 0 →
    (∀ n, ∃ k, 1 ≤ k ∧ P.coeff n ^ (p ^ k) = P.coeff n) → P.eval t = 0 →
    ∃ k, 1 ≤ k ∧ t ^ (p ^ k) = t

def GeometricElementInAllLevels : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (K : Type) [Field K] [CharP K p]
    (D : HE.Datum K) (m' : ℕ) (g : HE.GK K), IsGeometricOfLevel p l D m' g → ∀ b, 1 ≤ b → g ∈ HE.GLa l D m' b

def GeometricIdentitySubgroup : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ (y : HE.Cl K) (si0 si0' : HE.Cl K → HE.Cl K), y ∉ HE.kSet (K := K) p →
      GeometricElementsFix p l D y m → PointwiseKummerIdentity p l D io ch t y m → HE.IsInverseConstantAutPair (K := K) p si0 si0' →
      ∀ m', m ≤ m' → ∀ si si' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair (K := K) p si si' →
        KummerCharacterIdentityAt p l D io ch t y si0 si' m' 1 ∧
        (∀ g h, IsGeometricOfLevel p l D m' g → IsGeometricOfLevel p l D m' h → KummerCharacterIdentityAt p l D io ch t y si0 si' m' g →
          KummerCharacterIdentityAt p l D io ch t y si0 si' m' h → KummerCharacterIdentityAt p l D io ch t y si0 si' m' (g * h)) ∧
        (∀ g, IsGeometricOfLevel p l D m' g → KummerCharacterIdentityAt p l D io ch t y si0 si' m' g →
          KummerCharacterIdentityAt p l D io ch t y si0 si' m' g⁻¹)

def GeometricIdentitySetClosed : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ (y : HE.Cl K) (si0 si0' : HE.Cl K → HE.Cl K), y ∉ HE.kSet (K := K) p →
      GeometricElementsFix p l D y m → PointwiseKummerIdentity p l D io ch t y m → HE.IsInverseConstantAutPair (K := K) p si0 si0' →
      ∀ m', m ≤ m' → ∀ si si' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair (K := K) p si si' →
        IsClosed {g : HE.GK K | IsGeometricOfLevel p l D m' g ∧ KummerCharacterIdentityAt p l D io ch t y si0 si' m' g}

end G
end PadicSections

namespace PadicSections
namespace G

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₆ {M : Type} [Monoid M] {p n : ℕ} {x : M} (h : x ^ (p ^ n) = x) :
    ∀ k, x ^ (p ^ (n * k)) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem mul_mem_kSet₃ {K : Type} [Field K] {p : ℕ} {a b : HE.Cl K} (ha : a ∈ HE.kSet (K := K) p)
    (hb : b ∈ HE.kSet (K := K) p) : a * b ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hna⟩ := ha
  obtain ⟨k, hk, hkb⟩ := hb
  refine ⟨n * k, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, pow_pow_mul_eq_self_of_pow_pow_eq_self₆ hna k, mul_comm n k, pow_pow_mul_eq_self_of_pow_pow_eq_self₆ hkb n]

theorem pow_mem_kSet₂ {K : Type} [Field K] {p : ℕ} {a : HE.Cl K} (ha : a ∈ HE.kSet (K := K) p) :
    ∀ k, a ^ k ∈ HE.kSet (K := K) p := by
  intro k
  induction k with
  | zero => exact ⟨1, le_rfl, by simp⟩
  | succ j ih => rw [pow_succ]; exact mul_mem_kSet₃ ih ha

theorem autK_map_mul {K : Type} [Field K] {p : ℕ} {si si' : HE.Cl K → HE.Cl K}
    (hA : HE.IsInverseConstantAutPair (K := K) p si si') {a b : HE.Cl K} (ha : a ∈ HE.kSet (K := K) p)
    (hb : b ∈ HE.kSet (K := K) p) : si' (a * b) = si' a * si' b := by
  have ha' := hA.2.1 ha
  have hb' := hA.2.1 hb
  have e : a * b = si (si' a * si' b) := by
    rw [(hA.2.2.2.2 _ ha' _ hb').2, (hA.2.2.1 a ha).1, (hA.2.2.1 b hb).1]
  rw [e, (hA.2.2.1 _ (mul_mem_kSet₃ ha' hb')).2]

theorem autK_map_pow₂ {K : Type} [Field K] {p : ℕ} {si si' : HE.Cl K → HE.Cl K}
    (hA : HE.IsInverseConstantAutPair (K := K) p si si') {a : HE.Cl K} (ha : a ∈ HE.kSet (K := K) p) :
    ∀ k, si' (a ^ k) = si' a ^ k := by
  intro k
  induction k with
  | zero =>
    have h1 : (1 : HE.Cl K) ∈ HE.kSet (K := K) p := ⟨1, le_rfl, by simp⟩
    have := (hA.2.2.1 1 h1).2
    rw [hA.2.2.2.1] at this
    simpa using this
  | succ k ih =>
    have hk : a ^ k ∈ HE.kSet (K := K) p := pow_mem_kSet₂ ha k
    rw [pow_succ, autK_map_mul hA hk ha, ih, pow_succ]

theorem exists_frobenius_pow_fixing_finite_constants {K : Type} [Field K] {p : ℕ} (S : Set (HE.Cl K)) (hS : S.Finite)
    (hk : S ⊆ HE.kSet (K := K) p) : ∃ N, 1 ≤ N ∧ ∀ x ∈ S, x ^ (p ^ N) = x := by
  classical
  have hk' : ∀ x : HE.Cl K, ∃ n, 1 ≤ n ∧ (x ∈ S → x ^ (p ^ n) = x) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨n, hn, h⟩ := hk hx
      exact ⟨n, hn, fun _ => h⟩
    · exact ⟨1, le_rfl, fun h => absurd h hx⟩
  choose n hn1 hn using hk'
  refine ⟨∏ x ∈ hS.toFinset, n x, ?_, fun x hx => ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun x _ => by have := hn1 x; omega)
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (hS.mem_toFinset.mpr hx)
    rw [hc]
    exact pow_pow_mul_eq_self_of_pow_pow_eq_self₆ (hn x hx) c

theorem finite_frobenius_pow_fixedPoints {K : Type} [Field K] {p N : ℕ} (hp : 1 < p) (hN : 1 ≤ N) :
    {z : HE.Cl K | z ^ (p ^ N) = z}.Finite := by
  classical
  have hne : ((Polynomial.X : Polynomial (HE.Cl K)) ^ (p ^ N) - Polynomial.X) ≠ 0 := by
    intro h
    have h2 := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] at h2
    · simp at h2
      have : 1 < p ^ N := Nat.one_lt_pow (by omega) hp
      omega
    · simp
      exact Nat.one_lt_pow (by omega) hp
  refine (Multiset.toFinset (Polynomial.roots
    ((Polynomial.X : Polynomial (HE.Cl K)) ^ (p ^ N) - Polynomial.X))).finite_toSet.subset ?_
  intro z hz
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Set.mem_setOf_eq.mp hz, sub_self]

end G
end PadicSections

namespace PadicSections
namespace G

theorem exists_open_nhds_one_subset_of_finiteIndex {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (Y : Subgroup H) (hY : IsClosed (Y : Set H)) (hf : Y.FiniteIndex) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ U, ∀ hg : g ∈ H, (⟨g, hg⟩ : H) ∈ Y := by
  have ho := Subgroup.isOpen_of_isClosed_of_finiteIndex Y hY
  rw [isOpen_induced_iff] at ho
  obtain ⟨U, hU, hUY⟩ := ho
  refine ⟨U, hU, ?_, fun g hgU hg => ?_⟩
  · have h1 : (1 : H) ∈ (Y : Set H) := Y.one_mem
    rw [← hUY] at h1
    exact h1
  · have : (⟨g, hg⟩ : H) ∈ Subtype.val ⁻¹' U := hgU
    rw [hUY] at this
    exact this

open scoped Pointwise in
theorem closedCoverHasOpenSubgroup_of (hb : FinitelyManyConstantsAtLevel) (hD : GeometricElementInAllLevels) (hG : GeometricIdentitySubgroup) (hC : GeometricIdentitySetClosed) : ClosedCoverHasOpenSubgroup := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 hO
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  intro m' hm'
  obtain ⟨Z, hZc, hZn, hZo⟩ := hO m' hm'
  have hG' := hG p l hl hpl ka K hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 m' hm'
  have hC' := hC p l hl hpl ka K hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 m' hm'
  have hD1 : ∀ g, IsGeometricOfLevel p l D m' g → g ∈ HE.GLa l D m' 1 :=
    fun g hg => hD p l hl hpl K D m' g hg 1 le_rfl
  let H : Subgroup (HE.GK K) :=
    { carrier := {g | IsGeometricOfLevel p l D m' g}
      one_mem' := ⟨⟨Subgroup.mem_top _, fun x _ => rfl⟩, 1, le_rfl, (HE.GLa l D m' 1).one_mem⟩
      mul_mem' := by
        intro a b ha hb
        refine ⟨⟨Subgroup.mem_top _, fun x hx => ?_⟩, 1, le_rfl,
          (HE.GLa l D m' 1).mul_mem (hD1 a ha) (hD1 b hb)⟩
        rw [AlgEquiv.mul_apply, hb.1.2 x hx, ha.1.2 x hx]
      inv_mem' := by
        intro a ha
        refine ⟨⟨Subgroup.mem_top _, fun x hx => ?_⟩, 1, le_rfl,
          (HE.GLa l D m' 1).inv_mem (hD1 a ha)⟩
        have e := ha.1.2 x hx
        calc a⁻¹ x = a⁻¹ (a x) := by rw [e]
          _ = x := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] }
  have hSf := (hb p l hl hpl ka K hK D hR io ch hKo m').image io
  set S := io '' {x : D.Om | x ∈ HE.algebraicConstants p D ∧ x ∈ D.Omm m'} with hSdef
  have hSk : S ⊆ HE.kSet (K := K) p := by
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hKo.1.2.1 hx
  obtain ⟨N, hN1, hN⟩ := exists_frobenius_pow_fixing_finite_constants S hSf hSk
  have hTf := finite_frobenius_pow_fixedPoints (K := K) (p := p) (Fact.out : p.Prime).one_lt hN1
  set T := {z : HE.Cl K | z ^ (p ^ N) = z} with hTdef
  have hST : ∀ si si' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair (K := K) p si si' → ∀ x ∈ S, si' x ∈ T := by
    intro si si' hA x hx
    show si' x ^ (p ^ N) = si' x
    rw [← autK_map_pow₂ hA (hSk hx), hN x hx]
  have hOff : ∀ g : {g : HE.GK K // IsGeometricOfLevel p l D m' g ∧ g ∉ Z}, ∃ si si' : HE.Cl K → HE.Cl K,
      HE.IsInverseConstantAutPair (K := K) p si si' ∧ (∀ (z : HE.Cl K) (c : ℕ), z ^ (l ^ c) = 1 → si z = si0 z) ∧
      KummerCharacterIdentityAt p l D io ch t y si0 si' m' g := fun g => hZo g.1 g.2.1 g.2.2
  choose sg tg hsg using hOff
  haveI : Finite S := hSf.to_subtype
  haveI : Finite T := hTf.to_subtype
  let rr : {g : HE.GK K // IsGeometricOfLevel p l D m' g ∧ g ∉ Z} → (S → T) :=
    fun g x => ⟨tg g x, hST _ _ (hsg g).1 x x.2⟩
  let I := Set.range rr
  haveI : Finite I := Subtype.finite
  have hrep : ∀ i : I, ∃ g, rr g = i := fun i => i.2
  choose rep hrepe using hrep
  let Yg : {g : HE.GK K // IsGeometricOfLevel p l D m' g ∧ g ∉ Z} → Subgroup H := fun g =>
    { carrier := {x : H | KummerCharacterIdentityAt p l D io ch t y si0 (tg g) m' x}
      one_mem' := (hG' _ _ (hsg g).1).1
      mul_mem' := fun {a b} ha hb => (hG' _ _ (hsg g).1).2.1 a b a.2 b.2 ha hb
      inv_mem' := fun {a} ha => (hG' _ _ (hsg g).1).2.2 a a.2 ha }
  let Hs : Option I → Subgroup H := fun o => Option.elim o (Z.comap H.subtype) (fun i => Yg (rep i))
  haveI : Fintype (Option I) := Fintype.ofFinite _
  have hcov : ⋃ i ∈ (Finset.univ : Finset (Option I)), (fun _ => (1 : H)) i • (Hs i : Set H) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    simp only [Finset.mem_univ, Set.iUnion_true, one_smul, Set.mem_iUnion, SetLike.mem_coe]
    by_cases hxZ : (x : HE.GK K) ∈ Z
    · exact ⟨none, hxZ⟩
    · let g : {g : HE.GK K // IsGeometricOfLevel p l D m' g ∧ g ∉ Z} := ⟨x, x.2, hxZ⟩
      let i : I := ⟨rr g, g, rfl⟩
      refine ⟨some i, ?_⟩
      show KummerCharacterIdentityAt p l D io ch t y si0 (tg (rep i)) m' x
      refine kummerCharacterIdentity_congr_on_constants D io ch t y si0 (tg g) (tg (rep i)) m' x (fun z hz => ?_) (hsg g).2.2
      have e := congrArg (fun f => ((f ⟨z, hz⟩ : T) : HE.Cl K)) (hrepe i)
      exact e.symm
  obtain ⟨k, -, hk⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
  cases k with
  | none =>
    exfalso
    have hcl : IsClosed ((Hs none : Subgroup H) : Set H) := hZc.preimage continuous_subtype_val
    obtain ⟨U, hU, h1, hUY⟩ := exists_open_nhds_one_subset_of_finiteIndex H (Hs none) hcl hk
    exact hZn ⟨U, hU, h1, fun g hgU hd => hUY g hgU hd⟩
  | some i =>
    have hcl : IsClosed ((Hs (some i) : Subgroup H) : Set H) := by
      have e : ((Hs (some i) : Subgroup H) : Set H) = Subtype.val ⁻¹'
          {g : HE.GK K | IsGeometricOfLevel p l D m' g ∧ KummerCharacterIdentityAt p l D io ch t y si0 (tg (rep i)) m' g} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
      rw [e]
      exact (hC' _ _ (hsg (rep i)).1).preimage continuous_subtype_val
    obtain ⟨U, hU, h1, hUY⟩ := exists_open_nhds_one_subset_of_finiteIndex H (Hs (some i)) hcl hk
    exact ⟨sg (rep i), tg (rep i), (hsg (rep i)).1, (hsg (rep i)).2.1, U, hU, h1,
      fun g hgU hd => hUY g hgU hd⟩

end G
end PadicSections
