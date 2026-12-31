import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ChainFixerKummerCharacters

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR

section Pw

variable {M : Type} [CommRing M] [IsDomain M] {ζ : M} {l : ℕ} [NeZero l]

theorem primitiveRoot_pow_val_inj₂ (h : IsPrimitiveRoot ζ l) {e e' : ZMod l} (he : ζ ^ e.val = ζ ^ e'.val) : e = e' :=
  ZMod.val_injective _ (h.pow_inj (ZMod.val_lt e) (ZMod.val_lt e') he)

theorem primitiveRoot_pow_mod (h : IsPrimitiveRoot ζ l) (i : ℕ) : ζ ^ (i % l) = ζ ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i l, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

theorem primitiveRoot_pow_val_natCast₂ (h : IsPrimitiveRoot ζ l) (i : ℕ) : ζ ^ ((i : ZMod l).val) = ζ ^ i := by
  rw [ZMod.val_natCast, primitiveRoot_pow_mod h]

theorem primitiveRoot_pow_val_add₇ (h : IsPrimitiveRoot ζ l) (e e' : ZMod l) :
    ζ ^ (e + e').val = ζ ^ e.val * ζ ^ e'.val := by
  rw [← pow_add, ZMod.val_add, primitiveRoot_pow_mod h]

theorem pow_val_pow_eq_pow_mul_val (h : IsPrimitiveRoot ζ l) (e : ZMod l) (m : ℕ) :
    (ζ ^ e.val) ^ m = ζ ^ ((m : ZMod l) * e).val := by
  rw [← pow_mul, ← primitiveRoot_pow_val_natCast₂ h (e.val * m), Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]

theorem primitiveRoot_prod_pow_val_pow (h : IsPrimitiveRoot ζ l) {ι : Type} (s : Finset ι) (m : ι → ℕ) (e : ι → ZMod l) :
    ∏ c ∈ s, (ζ ^ (e c).val) ^ m c = ζ ^ (∑ c ∈ s, (m c : ZMod l) * e c).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.prod_insert hc, Finset.sum_insert hc, ih, pow_val_pow_eq_pow_mul_val h, primitiveRoot_pow_val_add₇ h]

end Pw

variable {k : Type} [Field k]

theorem cM_prim {l n : ℕ} {a : Fin n → Option k} {ze : k} (hze : IsPrimitiveRoot ze l) :
    IsPrimitiveRoot (cM l a ze) l :=
  hze.map_of_injective (f := (algebraMap (RatFunc k) (MarkedLineTower l a)).comp (algebraMap k (RatFunc k)))
    (RingHom.injective _)

theorem mem_fx_iff₃ {l n : ℕ} {a : Fin n → Option k} (x : MarkedLineGaloisGroup l a) (u : MarkedLineTower l a) :
    x ∈ fx l a (u : AlgebraicClosure (RatFunc k)) ↔ x u = u := ⟨fun h => h u.2, fun h _ => h⟩

theorem cM_coe {l n : ℕ} {a : Fin n → Option k} (c : k) :
    ((cM l a c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = algebraMap k _ c := by
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
  rfl

theorem cM_fix {l n : ℕ} {a : Fin n → Option k} (σ : MarkedLineGaloisGroup l a) (c : k) : σ (cM l a c) = cM l a c :=
  σ.commutes _

theorem kc {l n : ℕ} {a : Fin n → Option k} (hl : l.Prime) {ze : k} (hze : IsPrimitiveRoot ze l)
    (H : Subgroup (MarkedLineGaloisGroup l a)) (w : MarkedLineTower l a) (hw : w ≠ 0) (hH : ∀ x ∈ H, x (w ^ l) = w ^ l) :
    ∃ χ : H →* Multiplicative (ZMod l), ∀ x : H,
      (x : MarkedLineGaloisGroup l a) w = cM l a ze ^ (Multiplicative.toAdd (χ x)).val * w := by
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have hz' := cM_prim (l := l) (a := a) hze
  have hex : ∀ x : H, ∃ e : ZMod l, (x : MarkedLineGaloisGroup l a) w = cM l a ze ^ e.val * w := by
    intro x
    have h1 : ((x : MarkedLineGaloisGroup l a) w / w) ^ l = 1 := by
      rw [div_pow, ← map_pow, hH x x.2, div_self (pow_ne_zero _ hw)]
    obtain ⟨i, -, hi'⟩ := hz'.eq_pow_of_pow_eq_one h1
    refine ⟨i, ?_⟩
    rw [primitiveRoot_pow_val_natCast₂ hz' i, hi', div_mul_cancel₀ _ hw]
  choose e he using hex
  have hmul : ∀ x y : H, e (x * y) = e x + e y := by
    intro x y
    apply primitiveRoot_pow_val_inj₂ hz'
    have h2 : ((x * y : H) : MarkedLineGaloisGroup l a) w = cM l a ze ^ (e x + e y).val * w := by
      rw [Subgroup.coe_mul, AlgEquiv.mul_apply, he y, map_mul, map_pow, cM_fix, he x, primitiveRoot_pow_val_add₇ hz']
      ring
    rw [he (x * y)] at h2
    exact mul_right_cancel₀ hw h2
  have h1 : e 1 = 0 := by
    have := hmul 1 1
    rw [mul_one] at this
    linear_combination -this
  refine ⟨{ toFun := fun x => Multiplicative.ofAdd (e x), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · rw [h1]; rfl
  · intro x y; rw [hmul]; rfl
  · intro x; exact he x

end ChainFixerKummerCharacters

open MoebiusChainField ChainFixerTower ChainFixerKummerCharacters GenusZeroSpecialisation HR

theorem chainFixerCharacterSpan_of (hKC : ChainFixerCharacterIsKummer) (hCi : NormalisedChainInTower) : ChainFixerCharacterSpan := by
  classical
  intro k _ p l n a hy j ch hch
  obtain ⟨hk, hp, hcp, -, hl, hpl, hn, ha⟩ := hy
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  haveI : NeZero l := ⟨hl.ne_zero⟩
  haveI : NeZero (l : k) := ⟨hl0⟩
  obtain ⟨ze, hze⟩ : ∃ ze : k, IsPrimitiveRoot ze l := by
    obtain ⟨ze, hze⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l k) (by
      rw [Polynomial.degree_cyclotomic]
      exact_mod_cast (Nat.totient_pos.2 hl.pos).ne')
    exact ⟨ze, (Polynomial.isRoot_cyclotomic_iff).mp hze⟩
  have hz' := cM_prim (l := l) (a := a) hze
  let z := j.1.1
  let S := j.1.2
  have hj : Chain l a z S := j.2
  obtain ⟨hzM, -, hinf, -, htz, -, -⟩ := hCi k l n a hk hl hl0 hn ha z S hj
  have hker : IsOpen ((ch.ker : Subgroup (ChainFixer l a j)) : Set (ChainFixer l a j)) :=
    hch.isOpen_preimage _ (isOpen_discrete {1})
  obtain ⟨y, s, m, hsS, -, hyl, hys⟩ := hKC k l n a hk hl hl0 hn ha z S hj ze hze ch hker
  have hzc : ∀ c : k, z - algebraMap k (AlgebraicClosure (RatFunc k)) c ≠ 0 := by
    intro c hc
    have hzc' : z = algebraMap k _ c := sub_eq_zero.mp hc
    have hle : Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z}) ≤
        (algebraMap k (AlgebraicClosure (RatFunc k))).fieldRange := by
      rw [Subfield.closure_le]
      rintro x (⟨c', rfl⟩ | hx)
      · exact ⟨c', rfl⟩
      · rw [Set.mem_singleton_iff.mp hx, hzc']; exact ⟨c, rfl⟩
    obtain ⟨c1, hc1⟩ := hle htz
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))] at hc1
    have := congrArg RatFunc.intDegree ((algebraMap (RatFunc k) _).injective hc1)
    rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_X, RatFunc.intDegree_C] at this
    exact absurd this (by decide)
  have hw : ∀ c : k, ∃ w : AlgebraicClosure (RatFunc k), w ^ l = z - algebraMap k _ c :=
    fun c => IsAlgClosed.exists_pow_nat_eq _ hl.pos
  choose w hwl using hw
  have hwc : ∀ c, some c ∈ S → Chain l a (w c) (ovr l (some c) none S) := fun c hc =>
    Chain.step hj hc hinf (by simp) (by rw [hwl c]; rfl)
  have hwM : ∀ c, some c ∈ S → w c ∈ (MarkedLineTower l a : IntermediateField _ _) := fun c hc =>
    (hCi k l n a hk hl hl0 hn ha (w c) _ (hwc c hc)).fst
  have hw0 : ∀ c, w c ≠ 0 := fun c h0 => hzc c (by rw [← hwl c, h0, zero_pow hl.ne_zero])
  let wM : k → MarkedLineTower l a := fun c => if h : some c ∈ S then ⟨w c, hwM c h⟩ else 1
  have hwMv : ∀ c (h : some c ∈ S), wM c = ⟨w c, hwM c h⟩ := fun c h => dif_pos h
  have wM_ne : ∀ c, some c ∈ S → wM c ≠ 0 := by
    intro c h h0
    rw [hwMv c h] at h0
    exact hw0 c (congrArg Subtype.val h0)
  have hzMe : ∀ c, some c ∈ S → (wM c) ^ l = (⟨z, hzM⟩ : MarkedLineTower l a) - cM l a c := by
    intro c h
    rw [hwMv c h, eq_sub_iff_add_eq]
    apply Subtype.ext
    change w c ^ l + ((cM l a c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = z
    rw [cM_coe, hwl c, sub_add_cancel]
  have hχ : ∀ c, ∃ χ : ChainFixer l a j →* Multiplicative (ZMod l), some c ∈ S →
      ∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) (wM c) = cM l a ze ^ (Multiplicative.toAdd (χ x)).val * wM c := by
    intro c
    by_cases h : some c ∈ S
    · obtain ⟨χ, hχ⟩ := kc hl hze (ChainFixer l a j) (wM c) (wM_ne c h) (by
        intro x hx
        rw [hzMe c h, map_sub, cM_fix, (mem_fx_iff₃ x ⟨z, hzM⟩).mp hx])
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose χ hχ using hχ
  let idx : k → ChainIndex₂ l a := fun c =>
    if h : some c ∈ S then ⟨(w c, ovr l (some c) none S), hwc c h⟩ else ⟨(z, S), hj⟩
  have hidx : ∀ c (h : some c ∈ S), idx c = ⟨(w c, ovr l (some c) none S), hwc c h⟩ :=
    fun c h => dif_pos h
  have heq : ∀ c, some c ∈ S → ChainFixer l a (idx c) = fx l a ((wM c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) := by
    intro c h
    rw [hidx c h, hwMv c h]
    rfl
  have hinj : ∀ c ∈ s, ∀ c' ∈ s, idx c = idx c' → c = c' := by
    intro c hc c' hc' h
    rw [hidx c (hsS c hc), hidx c' (hsS c' hc')] at h
    have h1 : w c = w c' := congrArg (fun i : ChainIndex₂ l a => i.1.1) h
    have h2 : z - algebraMap k _ c = z - algebraMap k _ c' := by rw [← hwl, ← hwl, h1]
    exact (algebraMap k (AlgebraicClosure (RatFunc k))).injective (sub_right_injective h2)
  have hch_c : ∀ c ∈ s, ∀ (h : ∃ c' ∈ s, idx c' = idx c), h.choose = c :=
    fun c hc h => hinj _ h.choose_spec.1 c hc h.choose_spec.2
  refine ⟨s.image idx, fun i => if h : ∃ c ∈ s, idx c = i then (m h.choose : ZMod l) else 0,
    fun i => if h : ∃ c ∈ s, idx c = i then χ h.choose else 1, ?_, ?_⟩
  · intro i hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    have hex : ∃ c' ∈ s, idx c' = idx c := ⟨c, hc, rfl⟩
    have hS' := hsS c hc
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [heq c hS', mem_fx_iff₃] at hx
      show x ∈ fx l a ((⟨z, hzM⟩ : MarkedLineTower l a) : AlgebraicClosure (RatFunc k))
      rw [mem_fx_iff₃, ← sub_add_cancel (⟨z, hzM⟩ : MarkedLineTower l a) (cM l a c), ← hzMe c hS', map_add, map_pow, hx, cM_fix]
    · intro x
      simp only [dif_pos hex, hch_c c hc hex]
      rw [heq c hS', mem_fx_iff₃, hχ c hS' x]
      constructor
      · intro h1
        simp [h1]
      · intro h1
        have h2 : cM l a ze ^ (Multiplicative.toAdd (χ c x)).val = cM l a ze ^ (0 : ZMod l).val := by
          rw [ZMod.val_zero, pow_zero]
          exact mul_right_cancel₀ (wM_ne c hS') (h1.trans (one_mul _).symm)
        exact primitiveRoot_pow_val_inj₂ hz' h2
  · intro x
    rw [Finset.sum_image (fun c hc c' hc' h => hinj c hc c' hc' h)]
    have hsc : ∀ c ∈ s,
        (fun i => if h : ∃ c ∈ s, idx c = i then (m h.choose : ZMod l) else 0) (idx c) *
          Multiplicative.toAdd ((fun i => if h : ∃ c ∈ s, idx c = i then χ h.choose else 1) (idx c) x) =
        (m c : ZMod l) * Multiplicative.toAdd (χ c x) := by
      intro c hc
      dsimp only
      rw [dif_pos ⟨c, hc, rfl⟩, dif_pos ⟨c, hc, rfl⟩, hch_c c hc ⟨c, hc, rfl⟩]
    rw [Finset.sum_congr rfl hsc]
    apply primitiveRoot_pow_val_inj₂ hz'
    set v : MarkedLineTower l a := ∏ c ∈ s, (wM c) ^ (m c) with hv
    have hv0 : v ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun c hc => pow_ne_zero _ (wM_ne c (hsS c hc)))
    have hyv : y ^ l = v ^ l := by
      apply Subtype.ext
      change (MarkedLineTower l a).val (y ^ l) = (MarkedLineTower l a).val (v ^ l)
      rw [map_pow, map_pow, hv, map_prod, ← Finset.prod_pow]
      change (y : AlgebraicClosure (RatFunc k)) ^ l = _
      rw [hyl]
      apply Finset.prod_congr rfl
      intro c hc
      rw [map_pow, hwMv c (hsS c hc)]
      change _ = (w c ^ m c) ^ l
      rw [← pow_mul, mul_comm, pow_mul, hwl c, IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
    have hy0 : y ≠ 0 := by
      intro h0
      apply hv0
      apply (pow_eq_zero_iff hl.ne_zero).mp
      rw [← hyv, h0, zero_pow hl.ne_zero]
    have hxi : (y / v) ^ l = 1 := by rw [div_pow, hyv, div_self (pow_ne_zero _ hv0)]
    obtain ⟨i, -, hi⟩ := hz'.eq_pow_of_pow_eq_one hxi
    have hxv : (x : MarkedLineGaloisGroup l a) v =
        cM l a ze ^ (∑ c ∈ s, (m c : ZMod l) * Multiplicative.toAdd (χ c x)).val * v := by
      rw [hv, map_prod, Finset.prod_congr rfl (fun c hc => by rw [map_pow, hχ c (hsS c hc) x, mul_pow]),
        Finset.prod_mul_distrib, primitiveRoot_prod_pow_val_pow hz']
    have hyy : y = cM l a ze ^ i * v := by rw [hi, div_mul_cancel₀ _ hv0]
    have h3 := hys x
    rw [hyy, map_mul, map_pow, cM_fix, hxv] at h3
    apply mul_right_cancel₀ hy0
    rw [hyy]
    linear_combination -h3

end G
end PadicSections
