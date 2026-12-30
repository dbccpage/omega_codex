import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
namespace SemilinearLangTheorem
open Polynomial Module
variable {κ : Type} [Field κ] [IsAlgClosed κ] {σ : κ →+* κ}
theorem exists_root_add (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (a : Fin (m + 1) → κ) (ha : a 0 ≠ 0) :
    ∃ x : κ, x ≠ 0 ∧ x ^ q ^ (m + 1) = ∑ i, a i * x ^ q ^ (i : ℕ) := by
  have hq0 : 0 < q := by omega
  have hpos : ∀ j, 1 ≤ q ^ j := fun j => Nat.one_le_pow _ _ hq0
  have hlt : ∀ i j : ℕ, i < j → q ^ i - 1 < q ^ j - 1 := fun i j h => by
    have := Nat.pow_lt_pow_right (a := q) (by omega) h
    have := hpos i
    omega
  set N := q ^ (m + 1) - 1 with hN
  have hN0 : 0 < N := by
    have h := hlt 0 (m + 1) (by omega)
    rw [pow_zero] at h
    omega
  set T : κ[X] := ∑ i : Fin (m + 1), C (a i) * X ^ (q ^ (i : ℕ) - 1) with hT
  have hdeg : T.degree < (N : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).2 fun i _ => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    have h2 : q ^ (i : ℕ) - 1 < N := hlt (i : ℕ) (m + 1) (by have := i.2; omega)
    exact Nat.cast_lt.2 h2
  have hmon : (X ^ N - T).Monic := monic_X_pow_sub hdeg
  have hd : (X ^ N - T).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact_mod_cast hN0.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hev : x ^ N = ∑ i : Fin (m + 1), a i * x ^ (q ^ (i : ℕ) - 1) := by
    have := hx
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, hT, eval_finsetSum, eval_mul, eval_C] at this
    exact sub_eq_zero.1 this
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Fin.sum_univ_succ] at hev
    have h1 : ∀ i : Fin m, a i.succ * (0 : κ) ^ (q ^ ((i.succ : Fin (m + 1)) : ℕ) - 1) = 0 := fun i => by
      have h := hlt 0 ((i.succ : Fin (m + 1)) : ℕ) (by simp)
      rw [pow_zero] at h
      rw [zero_pow (by omega), mul_zero]
    simp only [h1, Finset.sum_const_zero, add_zero, zero_pow hN0.ne'] at hev
    simp at hev
    exact ha hev.symm
  refine ⟨x, hx0, ?_⟩
  have e1 : ∀ j, x ^ q ^ j = x * x ^ (q ^ j - 1) := fun j => by
    rw [← pow_succ', Nat.sub_add_cancel (hpos j)]
  rw [e1, ← hN, hev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e1 (i : ℕ)]
  ring
theorem exists_artin (q : ℕ) (hq : 2 ≤ q) (c : κ) : ∃ y : κ, y ^ q + c = y := by
  have hd : (X ^ q - (X - C c) : κ[X]).degree ≠ 0 := by
    have h1 : (X - C c : κ[X]).degree < ((X : κ[X]) ^ q).degree := by
      rw [degree_X_sub_C, degree_X_pow]
      exact_mod_cast (by omega : 1 < q)
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
    exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨y, ?_⟩
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hy
  linear_combination hy
theorem functional_of_simple {Q : Type} [AddCommGroup Q] [Module κ Q] [Module.Finite κ Q] [Nontrivial Q]
    (q : ℕ) (hq : 2 ≤ q) (hσ : ∀ a, σ a = a ^ q) (Φ : Q →ₛₗ[σ] Q) (hinj : Function.Injective Φ)
    (hs : ∀ T : Submodule κ Q, (∀ w ∈ T, Φ w ∈ T) → T = ⊥ ∨ T = ⊤) :
    ∃ l : Q →ₗ[κ] κ, l ≠ 0 ∧ ∀ w, l (Φ w) = σ (l w) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Q)
  set g : ℕ → Q := fun i => Φ^[i] v with hg
  have gs : ∀ i, Φ (g i) = g (i + 1) := fun i => (Function.iterate_succ_apply' Φ i v).symm
  have g0 : g 0 = v := rfl
  let A : ℕ → Prop := fun k => LinearIndependent κ (fun i : Fin k => g i)
  have hsn : ∀ k, A (k + 1) ↔ A k ∧ g k ∉ Submodule.span κ (Set.range fun i : Fin k => g i) := fun k => by
    have e : (fun i : Fin (k + 1) => g i) = Fin.snoc (α := fun _ => Q) (fun i : Fin k => g i) (g k) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    show LinearIndependent κ _ ↔ _
    rw [e]
    exact linearIndependent_finSnoc
  have hex : ∃ k, ¬ A k := ⟨finrank κ Q + 1, fun h => by
    have := h.fintype_card_le_finrank
    simp at this⟩
  classical
  have hA0 : A 0 := linearIndependent_empty_type
  have hA1 : A 1 := (hsn 0).2 ⟨hA0, by simpa [g0] using hv⟩
  obtain ⟨k, hk1, hk2⟩ : ∃ k, A (k + 1) ∧ ¬ A (k + 2) := by
    have hf := Nat.find_spec hex
    have hm := fun j => Nat.find_min (H := hex) (m := j)
    rcases hN : Nat.find hex with _ | _ | k
    · rw [hN] at hf; exact absurd hA0 hf
    · rw [hN] at hf; exact absurd hA1 hf
    · rw [hN] at hf
      exact ⟨k, not_not.1 (hm (k + 1) (by omega)), hf⟩
  have hmem : g (k + 1) ∈ Submodule.span κ (Set.range fun i : Fin (k + 1) => g i) := by
    by_contra h
    exact hk2 ((hsn (k + 1)).2 ⟨hk1, h⟩)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 hmem
  have hqpos : 0 < q := by omega
  have hroot : ∀ y : κ, ∃ z, σ z = y := fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y hqpos
    exact ⟨z, by rw [hσ, hz]⟩
  have ha0 : a 0 ≠ 0 := by
    intro h0
    choose r hr using hroot
    have hz : Φ (g k - ∑ i : Fin k, r (a i.succ) • g i) = 0 := by
      rw [map_sub, map_sum, gs, ← ha, Fin.sum_univ_succ, h0, zero_smul, zero_add, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, hr, gs]
      rfl
    have hz' := hinj (hz.trans (map_zero Φ).symm)
    refine ((hsn k).1 hk1).2 ?_
    rw [sub_eq_zero.1 hz']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨x, hx0, hx⟩ := exists_root_add q hq k a ha0
  set T := Submodule.span κ (Set.range fun i : Fin (k + 1) => g i) with hTd
  have hgT : ∀ j, j ≤ k + 1 → g j ∈ T := fun j hj => by
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact Submodule.subset_span ⟨⟨j, h⟩, rfl⟩
    · rw [show j = k + 1 by omega]; exact hmem
  have hst : ∀ w ∈ T, Φ w ∈ T := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      show Φ (g i) ∈ T
      rw [gs]
      exact hgT _ (by have := i.2; omega)
    | zero => rw [map_zero]; exact T.zero_mem
    | add y z _ _ h1 h2 => rw [map_add]; exact T.add_mem h1 h2
    | smul c y _ h => rw [map_smulₛₗ]; exact T.smul_mem _ h
  have hTtop : T = ⊤ := by
    rcases hs T hst with h | h
    · exact absurd ((Submodule.mem_bot κ).1 (h ▸ hgT 0 (by omega))) hv
    · exact h
  have hk1' : LinearIndependent κ (fun i : Fin (k + 1) => g i) := hk1
  have hsp : ⊤ ≤ Submodule.span κ (Set.range fun i : Fin (k + 1) => g i) := hTtop.ge
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (k + 1)) κ Q, ∀ i, b i = g i :=
    ⟨Basis.mk hk1' hsp, fun i => Basis.mk_apply hk1' hsp i⟩
  obtain ⟨l, hl⟩ : ∃ l : Q →ₗ[κ] κ, ∀ i : Fin (k + 1), l (g i) = x ^ q ^ (i : ℕ) :=
    ⟨b.constr κ (fun i : Fin (k + 1) => x ^ q ^ (i : ℕ)), fun i => by
      rw [← hb]
      exact b.constr_basis κ _ i⟩
  refine ⟨l, fun h => ?_, fun w => ?_⟩
  · have := hl 0
    rw [h] at this
    simp at this
    exact hx0 this.symm
  · have hw : w ∈ T := hTtop ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      show l (Φ (g i)) = σ (l (g i))
      rw [gs, hl, hσ, ← pow_mul, ← pow_succ]
      rcases Nat.lt_or_ge ((i : ℕ) + 1) (k + 1) with h | h
      · exact hl ⟨(i : ℕ) + 1, h⟩
      · have hi : (i : ℕ) = k := by have := i.2; omega
        rw [hi, ← ha, map_sum, hx]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hl, smul_eq_mul]
    | zero => simp
    | add y z _ _ h1 h2 => rw [map_add, map_add, map_add, h1, h2, map_add σ]
    | smul c y _ h => rw [map_smulₛₗ, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, h]
def restrictTo {V : Type} [AddCommGroup V] [Module κ V] (Φ : V →ₛₗ[σ] V) (T : Submodule κ V) (h : ∀ w ∈ T, Φ w ∈ T) :
    T →ₛₗ[σ] T where
  toFun w := ⟨Φ w, h w w.2⟩
  map_add' x y := Subtype.ext (map_add Φ (x : V) (y : V))
  map_smul' a x := Subtype.ext (map_smulₛₗ Φ a (x : V))
theorem restrictTo_inj {V : Type} [AddCommGroup V] [Module κ V] {Φ : V →ₛₗ[σ] V} {T : Submodule κ V} (h : ∀ w ∈ T, Φ w ∈ T)
    (hi : Function.Injective Φ) : Function.Injective (restrictTo Φ T h) := fun x y e =>
  Subtype.ext (hi (congrArg Subtype.val e))
theorem sum_val {V : Type} [AddCommGroup V] [Module κ V] {T : Submodule κ V} {n : ℕ} (b : Basis (Fin n) κ T) (x : T) :
    (x : V) = ∑ i, b.repr x i • (b i : V) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Submodule.coe_sum]
  rfl
theorem pre_mem {V : Type} [AddCommGroup V] [Module κ V] {Φ : V →ₛₗ[σ] V} {T : Submodule κ V} (h : ∀ w ∈ T, Φ w ∈ T)
    (hi : Function.Injective Φ) (hr : ∀ y : κ, ∃ z, σ z = y) {n : ℕ} (b : Basis (Fin n) κ T)
    (hb : ∀ i, restrictTo Φ T h (b i) = b i) {w : V} (hw : Φ w ∈ T) : w ∈ T := by
  choose r hr using hr
  have e : Φ (∑ i, r (b.repr ⟨Φ w, hw⟩ i) • (b i : V)) = Φ w := by
    have h1 : Φ w = ∑ i, b.repr ⟨Φ w, hw⟩ i • (b i : V) := sum_val b ⟨Φ w, hw⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1.symm
    have h2 : Φ (b i : V) = b i := congrArg Subtype.val (hb i)
    rw [map_smulₛₗ, hr, h2]
  rw [← hi e]
  exact T.sum_mem fun i _ => T.smul_mem _ (b i).2
theorem lang_aux (q : ℕ) (hq : 2 ≤ q) (hσ : ∀ a, σ a = a ^ q) (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module κ V]
    [Module.Finite κ V] (Φ : V →ₛₗ[σ] V), finrank κ V = n → Function.Injective Φ →
    ∃ b : Basis (Fin n) κ V, ∀ i, Φ (b i) = b i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ Φ hn hi
  rcases n with _ | n
  · exact ⟨Module.finBasisOfFinrankEq κ V hn, fun i => i.elim0⟩
  have hr : ∀ y : κ, ∃ z, σ z = y := fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (by omega : 0 < q)
    exact ⟨z, by rw [hσ, hz]⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := κ) (by omega)
  obtain ⟨U, ⟨hUs, hUt⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian κ V)
    {U : Submodule κ V | (∀ w ∈ U, Φ w ∈ U) ∧ U ≠ ⊤} ⟨⊥, by simp, bot_ne_top⟩
  have hUlt : finrank κ U < n + 1 := hn ▸ Submodule.finrank_lt hUt
  obtain ⟨bU, hbU⟩ := ih _ hUlt U (restrictTo Φ U hUs) rfl (restrictTo_inj hUs hi)
  have hpre : ∀ w, Φ w ∈ U → w ∈ U := fun w hw => pre_mem hUs hi hr bU hbU hw
  have hle : U ≤ U.comap Φ := fun w hw => hUs w hw
  have : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.2 hUt
  have hinj : Function.Injective (U.mapQ U Φ hle) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero U).2 (hpre w hx)
  obtain ⟨l₀, hl₀, hc₀⟩ := functional_of_simple q hq hσ (U.mapQ U Φ hle) hinj (fun T hT => by
    have hT' : ∀ w ∈ T.comap U.mkQ, Φ w ∈ T.comap U.mkQ := fun w hw => hT _ hw
    by_cases htop : T.comap U.mkQ = ⊤
    · right
      exact Submodule.comap_injective_of_surjective U.mkQ_surjective (by rw [htop, Submodule.comap_top])
    · left
      have hUT : U ≤ T.comap U.mkQ := fun w hw => by
        have : U.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero U).2 hw
        simp [Submodule.mem_comap, this]
      have hEq : U = T.comap U.mkQ := by
        by_contra hne
        exact hmax _ ⟨hT', htop⟩ (lt_of_le_of_ne hUT hne)
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      induction x using Submodule.Quotient.induction_on with
      | H w =>
        have : w ∈ T.comap U.mkQ := hx
        exact (Submodule.Quotient.mk_eq_zero U).2 (hEq ▸ this))
  set l : V →ₗ[κ] κ := l₀ ∘ₗ U.mkQ with hl
  have hc : ∀ w, l (Φ w) = σ (l w) := fun w => hc₀ (U.mkQ w)
  have hl0 : l ≠ 0 := fun h => hl₀ (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H w => exact LinearMap.congr_fun h w)
  have hst : ∀ w ∈ LinearMap.ker l, Φ w ∈ LinearMap.ker l := fun w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hc, hw, map_zero]
  have hfr : finrank κ (LinearMap.ker l) = n := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := l) hl0
    omega
  obtain ⟨b, hb⟩ := ih n (by omega) _ (restrictTo Φ _ hst) hfr (restrictTo_inj hst hi)
  have hbv : ∀ i, Φ (b i : V) = b i := fun i => congrArg Subtype.val (hb i)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, l e₀ ≠ 0 := by
    by_contra h
    exact hl0 (LinearMap.ext fun x => by_contra fun hx => h ⟨x, hx⟩)
  obtain ⟨e, he⟩ : ∃ e, l e = 1 := ⟨(l e₀)⁻¹ • e₀, by simp [he₀]⟩
  have hd : Φ e - e ∈ LinearMap.ker l := by
    rw [LinearMap.mem_ker, map_sub, hc, he, map_one, sub_self]
  have hart : ∀ c : κ, ∃ y, σ y + c = y := fun c => by
    obtain ⟨y, hy⟩ := exists_artin q hq c
    exact ⟨y, by rw [hσ, hy]⟩
  choose a ha using hart
  set c := b.repr ⟨Φ e - e, hd⟩ with hcd
  set e' : V := e + ∑ i, a (c i) • (b i : V) with he'
  have hle' : l e' = 1 := by
    have : ∀ i, l (b i : V) = 0 := fun i => LinearMap.mem_ker.1 (b i).2
    simp [he', he, this]
  have hfix : Φ e' = e' := by
    have h1 : Φ e - e = ∑ i, c i • (b i : V) := sum_val b ⟨Φ e - e, hd⟩
    have h2 : Φ e = e + ∑ i, c i • (b i : V) := by rw [← h1]; abel
    rw [he', map_add, map_sum, h2, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, hbv, ← add_smul, add_comm, ha]
  refine ⟨b.mkFinCons e' (fun x y hy h0 => ?_) (fun z => ⟨- l z, ?_⟩), fun i => ?_⟩
  · have := congrArg l h0
    simpa [hle', LinearMap.mem_ker.1 hy] using this
  · rw [LinearMap.mem_ker]
    simp [hle']
  · rw [Basis.coe_mkFinCons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hfix
    · simpa using hbv j
end SemilinearLangTheorem
theorem langSemilinearFixedBasis_holds₂ : LangSemilinearFixedBasis₂ := by
  intro κ _ _ p f n V _ _ _ Φ hp hpc hf hn hi hs
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).2 hpc
  have : Fact p.Prime := ⟨hp⟩
  let σ : κ →+* κ := iterateFrobenius κ p f
  have hσ : ∀ a, σ a = a ^ p ^ f := fun a => iterateFrobenius_def p f a
  have hq : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow hf.ne' p)
  let Ψ : V →ₛₗ[σ] V :=
    { toFun := Φ, map_add' := map_add Φ, map_smul' := fun a x => by rw [hs, hσ] }
  exact SemilinearLangTheorem.lang_aux (p ^ f) hq hσ n V Ψ hn hi
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.PointsAtPlaceDichotomy
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem perf (hl : (L.l : κ) = 0) : Function.Bijective (fun y : κ => y ^ L.l) := by
  have : Fact L.l.Prime := ⟨L.prime⟩
  have : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hl
  have h := bijective_frobenius κ L.l
  rwa [show (frobenius κ L.l : κ → κ) = fun y => y ^ L.l from funext fun y => frobenius_def L.l y] at h
def NoPt (w : W) (X : AbelianSchemeWithAction₂ O κ g) : Prop := ∀ x : X.X.P κ, L.IsPrimaryPoint₂ X w x → x = 0
theorem map_comp {n : ℕ} {X X' Y Y' Z Z' : AbelianSchemeWithAction₂ O κ g} {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} {τ'' : L.FrobeniusTwist₂ n Z Z'}
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} {k : Hom Y.X Z.X} {k' : Hom Y'.X Z'.X} (h₁ : τ.Map τ' f f')
    (h₂ : τ'.Map τ'' k k') : τ.Map τ'' (Hom.comp k f) (Hom.comp k' f') := by
  unfold SplitPlaceIdempotents₂.FrobeniusTwist₂.Map at *
  simp only [Hom.comp_m, Category.assoc]
  rw [h₂, ← Category.assoc, h₁, Category.assoc]
theorem map_act {n : ℕ} {X X' : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ n X X') (b : O) :
    τ.Map τ (End.h (X.i b)) (End.h (X'.i b)) := τ.lin b
theorem map_mul {n : ℕ} {X X' : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ n X X') (r : ℕ) : τ.Map τ (L.mul X r) (L.mul X' r) := by
  have h := map_act L τ ((L.l ^ r : ℕ) : O)
  rwa [act_nat, act_nat] at h
section twist
variable (K : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0)
include K hl
variable {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction₂ O κ g}
theorem isLinearWithQuasiInverse_frobenius (τ : L.FrobeniusTwist₂ n X X') : IsLinearWithQuasiInverse τ.F := ((K.tw O W L g κ hl).2.2 n X X' τ).1
theorem isLinearWithQuasiInverse_verschiebung (τ : L.FrobeniusTwist₂ n X X') : IsLinearWithQuasiInverse τ.V := ((K.tw O W L g κ hl).2.2 n X X' τ).2.1
theorem frobenius_comp_verschiebung₂ (τ : L.FrobeniusTwist₂ n X X') : Hom.comp τ.F τ.V = L.mul X' n := ((K.tw O W L g κ hl).2.2 n X X' τ).2.2.1
theorem ex_up (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n Y Y') (f : Hom X.X Y.X) : ∃ f', τ.Map τ' f f' :=
  (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').1 f
theorem ex_dn (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n Y Y') (f' : Hom X'.X Y'.X) : ∃ f, τ.Map τ' f f' :=
  (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.1 (perf L hl) f'
theorem sq_F {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f') :
    Hom.comp τ'.F f = Hom.comp f' τ.F := ((((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm).1
theorem sq_V {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f') :
    Hom.comp f τ.V = Hom.comp τ'.V f' := ((((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm).2.1
theorem map_q {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f')
    (hq : IsLinearWithQuasiInverse f') : IsLinearWithQuasiInverse f :=
  (((((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm).2.2 (perf L hl)).1 hq
theorem map_fun {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} {f : Hom X.X Y.X} {f₁ f₂ : Hom X'.X Y'.X} (h₁ : τ.Map τ' f f₁)
    (h₂ : τ.Map τ' f f₂) : f₁ = f₂ :=
  cancel (isLinearWithQuasiInverse_frobenius L K hl τ).2 ((sq_F L K hl h₁).symm.trans (sq_F L K hl h₂))
theorem map_inj {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} {f₁ f₂ : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (h₁ : τ.Map τ' f₁ f')
    (h₂ : τ.Map τ' f₂ f') : f₁ = f₂ := by
  have e := congrArg (Hom.comp τ'.V) ((sq_F L K hl h₁).trans (sq_F L K hl h₂).symm)
  rw [← Hom.comp_assoc, ← Hom.comp_assoc, τ'.VF] at e
  unfold SplitPlaceIdempotents₂.mul at e
  rw [Hom.nsmul_id_comp, Hom.nsmul_id_comp] at e
  exact tors_free (pow_pos L.prime.pos n) e
theorem map_F {X₁ : AbelianSchemeWithAction₂ O κ g} (τ₁ : L.FrobeniusTwist₂ n X₁ X) (τ : L.FrobeniusTwist₂ n X X') : τ₁.Map τ τ₁.F τ.F := by
  obtain ⟨f', hm⟩ := ex_up L K hl τ₁ τ τ₁.F
  have := cancel (isLinearWithQuasiInverse_frobenius L K hl τ₁).2 (sq_F L K hl hm)
  rwa [← this] at hm
theorem map_V {X₁ : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ n X X') (τ₁ : L.FrobeniusTwist₂ n X₁ X) : τ.Map τ₁ τ₁.V τ.V := by
  obtain ⟨f', hm⟩ := ex_up L K hl τ τ₁ τ₁.V
  have e := sq_F L K hl hm
  rw [frobenius_comp_verschiebung₂ L K hl τ₁, ← τ.VF] at e
  rwa [← cancel (isLinearWithQuasiInverse_frobenius L K hl τ).2 e] at hm
theorem dividesAt_twist_iff (w : W) {Y₁ Y₁' Y₂ Y₂' : AbelianSchemeWithAction₂ O κ g} {τ : L.FrobeniusTwist₂ n X X'} {τ₁ : L.FrobeniusTwist₂ n Y₁ Y₁'} {τ₂ : L.FrobeniusTwist₂ n Y₂ Y₂'}
    {f₁ : Hom X.X Y₁.X} {f₁' : Hom X'.X Y₁'.X} {f₂ : Hom X.X Y₂.X} {f₂' : Hom X'.X Y₂'.X} (h₁ : τ.Map τ₁ f₁ f₁')
    (h₂ : τ.Map τ₂ f₂ f₂') : L.DividesAtPlace₂ w f₁ f₂ ↔ L.DividesAtPlace₂ w f₁' f₂' := by
  constructor
  · rintro ⟨b, ρ, hU, he⟩
    obtain ⟨ρ', hm⟩ := ex_up L K hl τ₁ τ₂ ρ
    refine ⟨b, ρ', hU, map_fun L K hl (f := Hom.comp f₂ (End.h (X.i b))) (map_comp L (map_act L τ b) h₂) ?_⟩
    rw [he]; exact map_comp L h₁ hm
  · rintro ⟨b, ρ', hU, he⟩
    obtain ⟨ρ, hm⟩ := ex_dn L K hl τ₁ τ₂ ρ'
    refine ⟨b, ρ, hU, map_inj L K hl (map_comp L (map_act L τ b) h₂) ?_⟩
    rw [he]; exact map_comp L h₁ hm
theorem degreeAt_of_twist (w : W) {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f')
    (hq : IsLinearWithQuasiInverse f') {d : ℕ} (hd : L.HasDegreeAtPlace w f' d) : IsLinearWithQuasiInverse f ∧ L.HasDegreeAtPlace w f d := by
  have hf := map_q L K hl hm hq
  obtain ⟨e, he⟩ := exists_degreeAt_field L K w f hf
  have := degreeAt_unique_field L K w hq (degreeAt_twist₂ L K w τ τ' hm hf he).2 hd
  exact ⟨hf, this ▸ he⟩
end twist
section points
variable {R : Type} [CommRing R]
theorem primary_annihilator_exponent_mono {X : AbelianSchemeWithAction₂ O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t} {n m : ℕ} (h : n ≤ m)
    (a : L.l ^ n • x = 0) (b : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) :
    L.l ^ m • x = 0 ∧ orderActionOnPoints X.i ((1 - L.e w) ^ m) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨by rw [pow_add, mul_comm, mul_smul, a, smul_zero], ?_⟩
  rw [pow_add, mul_comm, pt_mul, b]; exact map_zero _
theorem primary_point_zero (X : AbelianSchemeWithAction₂ O R g) (w : W) {S : SmallScheme₄} {t : S ⟶ Sp R} : L.IsPrimaryPoint₂ X w (0 : X.X.Pt t) :=
  ⟨0, smul_zero _, map_zero _⟩
theorem primary_sub_of_primary {X : AbelianSchemeWithAction₂ O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x y : X.X.Pt t} (hx : L.IsPrimaryPoint₂ X w x)
    (hy : L.IsPrimaryPoint₂ X w y) : L.IsPrimaryPoint₂ X w (x - y) := by
  obtain ⟨n, a, b⟩ := hx
  obtain ⟨m, c, d⟩ := hy
  obtain ⟨a', b'⟩ := primary_annihilator_exponent_mono L (Nat.le_add_right n m) a b
  obtain ⟨c', d'⟩ := primary_annihilator_exponent_mono L (Nat.le_add_left m n) c d
  refine ⟨n + m, by rw [smul_sub, a', c', sub_zero], ?_⟩
  rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, map_sub, ← IsogenyPointLifting.orderActionOnPoints_eq_actHom, ← IsogenyPointLifting.orderActionOnPoints_eq_actHom, b', d', sub_zero]
theorem primary_app_of_primary {X Y : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R}
    {x : X.X.Pt t} (hx : L.IsPrimaryPoint₂ X w x) : L.IsPrimaryPoint₂ Y w (Hom.app f t x) := by
  obtain ⟨n, a, b⟩ := hx
  exact ⟨n, by rw [← map_nsmul, a, map_zero], by rw [← IsogenyPointLifting.isOrderLinearHom_app hf, b, map_zero]⟩
theorem lin_act (X : AbelianSchemeWithAction₂ O R g) (b : O) : IsOrderLinearHom X.i X.i (End.h (X.i b)) := fun b' => by
  rw [← act_mul, ← act_mul, mul_comm]
theorem lin_id (X : AbelianSchemeWithAction₂ O R g) : IsOrderLinearHom X.i X.i (Hom.id X.X) := fun b' => by rw [Hom.comp_id, Hom.id_comp]
theorem primary_action_stable {X : AbelianSchemeWithAction₂ O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t} (hx : L.IsPrimaryPoint₂ X w x) (b : O) :
    L.IsPrimaryPoint₂ X w (orderActionOnPoints X.i b x) := primary_app_of_primary L (lin_act X b) hx
theorem unitAt_pow₂ (w : W) {b : O} (h : L.IsUnitAtPlace₂ w b) (k : ℕ) : L.IsUnitAtPlace₂ w (b ^ k) := by
  induction k with
  | zero => simpa using unitAt_one₃ L w
  | succ k ih => rw [pow_succ]; exact unitAt_mul₃ L w ih h
end points
section dg
variable (K : LocalIsogenyCalculus₂)
include K
variable {X Y Z : AbelianSchemeWithAction₂ O κ g}
theorem dividesAt_symm_of_degreeAt_eq (w : W) {f : Hom X.X Y.X} {f' : Hom X.X Z.X} (hf : IsLinearWithQuasiInverse f) (hf' : IsLinearWithQuasiInverse f') {d : ℕ} (h : L.HasDegreeAtPlace w f d)
    (h' : L.HasDegreeAtPlace w f' d) (hv : L.DividesAtPlace₂ w f f') : L.DividesAtPlace₂ w f' f :=
  ((K.dg O W L g κ w X Y Z f hf).2.2.2.1 f' d d hf' h h' hv).2 rfl
theorem degreeAt_unit_action_zero (w : W) {b : O} (hU : L.IsUnitAtPlace₂ w b) : L.HasDegreeAtPlace w (End.h (X.i b)) 0 :=
  (K.dg O W L g κ w X X X _ (q_act X (ne_zero_of_unitAt₂ L w hU))).2.2.2.2.2 b hU
theorem dividesAt_id_of_degreeAt_zero (w : W) {f : Hom X.X Y.X} (hf : IsLinearWithQuasiInverse f) (h : L.HasDegreeAtPlace w f 0) : L.DividesAtPlace₂ w f (Hom.id X.X) :=
  ((K.dg O W L g κ w X Y X f hf).2.2.2.2.1).1 h
theorem unit_inj (w : W) {b : O} (hU : L.IsUnitAtPlace₂ w b) {T : Type} [CommRing T] [Algebra κ T] {x : X.X.P T}
    (hp : L.IsPrimaryPoint₂ X w x) (h0 : orderActionOnPoints X.i b x = 0) : x = 0 := by
  have dv := dividesAt_id_of_degreeAt_zero L K w (q_act X (ne_zero_of_unitAt₂ L w hU)) (degreeAt_unit_action_zero L K w hU)
  have := (kernelAt_le_of_dividesAt₂ L (lin_id X) dv T x ⟨h0, hp⟩).1
  rwa [Hom.app_id] at this
end dg
section pts
variable (K : LocalIsogenyCalculus₂)
theorem lie_ex (X : AbS κ g) : Nonempty X.Lie := (lieEx_holds κ g X).1
theorem pt_surj {X Y : AbS κ g} (f : Hom X Y) (hq : HasQuasiInverse f) (y : Y.P κ) : ∃ x : X.P κ, Hom.app f _ x = y := by
  obtain ⟨ψ, n, hn, e⟩ := hq
  obtain ⟨-, -, hs⟩ := (isogOf_holds κ g X Y f ψ n hn e).1
  exact HeckeRelationIntegrality.lift_pt f y (IsLocalRing.closedPoint κ) (hs.surj _)
theorem app_nsmul_id₂ {R : Type} [CommRing R] {X : AbS R g} (N : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    Hom.app (N • Hom.id X) t x = N • x := by
  induction N with
  | zero => rw [zero_smul, zero_smul]; exact Hom.app_zero t x
  | succ N ih => rw [succ_nsmul, Hom.add_app, ih, Hom.app_id, succ_nsmul]
include K
theorem noPt_of_isQ {w : W} {X Y : AbelianSchemeWithAction₂ O κ g} (h : NoPt L w X) {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) : NoPt L w Y := by
  intro y hp
  obtain ⟨x, rfl⟩ := pt_surj f hq.2 y
  obtain ⟨n, h1, -⟩ := id hp
  obtain ⟨ψ, N, hN, e⟩ := hq.2
  obtain ⟨a, m, hm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' L.l L.prime.ne_one
  have t0 : L.l ^ (n + a) • (m • x) = 0 := by
    have e1 : N • x = Hom.app ψ _ (Hom.app f _ x) := by rw [← Hom.comp_app, e, app_nsmul_id₂]
    have e2 : L.l ^ (n + a) • (m • x) = L.l ^ n • (N • x) := by
      rw [smul_smul, smul_smul, hNm, pow_add, mul_assoc]
    rw [e2, e1, ← map_nsmul, h1, map_zero]
  obtain ⟨c, hc⟩ := idem_dvd L w
  have p1 : L.IsPrimaryPoint₂ X w (orderActionOnPoints X.i (L.e w ^ (n + a)) (m • x)) := by
    refine ⟨n + a, by rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, ← map_nsmul, t0, map_zero], ?_⟩
    rw [← pt_mul, show (1 - L.e w) ^ (n + a) * L.e w ^ (n + a) = c ^ (n + a) * ((L.l ^ (n + a) : ℕ) : O) by
      rw [← mul_pow, mul_comm (1 - L.e w), hc, mul_pow]; push_cast; ring]
    exact pt_kill X.i _ _ _ t0
  have z := h _ p1
  refine unit_inj L K w (unitAt_mul₃ L w (unitAt_pow₂ L w (unitAt_idempotent₂ L w) (n + a)) (unitAt_natCast_of_not_dvd₂ L w hm)) hp ?_
  rw [pt_mul, pt_nat, ← map_nsmul, ← IsogenyPointLifting.isOrderLinearHom_app hq.1, z, map_zero]
theorem frob_inj {X X' : AbelianSchemeWithAction₂ O κ g} (hl : (L.l : κ) = 0) (τ : L.FrobeniusTwist₂ 1 X X') (x : X.X.P κ)
    (h : Hom.app τ.F _ x = 0) : x = 0 := by
  have e1 := τ.frob κ τ.σ x τ.hσ
  have e0 := τ.frob κ τ.σ (0 : X.X.P κ) τ.hσ
  rw [h] at e1
  rw [map_zero] at e0
  have hb : Function.Bijective τ.σ := by
    have := perf L hl
    convert this using 2 with y
    rw [τ.hσ, pow_one]
  have : IsIso (CommRingCat.ofHom τ.σ) := (RingEquiv.ofBijective τ.σ hb).toCommRingCatIso.isIso_hom
  exact Subtype.ext ((cancel_epi (spm τ.σ)).1 (e1.symm.trans e0))
theorem divides_or_kernel_disjoint₂ (w : W) {X Y X₁ : AbelianSchemeWithAction₂ O κ g} {h : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse h) (hd : L.HasDegreeAtPlace w h 1) {V : Hom X.X X₁.X}
    (hV : IsOrderLinearHom X.i X₁.i V) : L.DividesAtPlace₂ w h V ∨ ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T),
      L.KernelAtPlace₂ w h T x → Hom.app V _ x = 0 → x = 0 := by
  obtain ⟨d⟩ := lie_ex X.X
  obtain ⟨n', -, ho⟩ := (K.fs κ g X.X d (L.KernelAtPlace₂ w h) (L.l ^ 1) hd).1 g X₁.X V
  obtain ⟨ψ, N, hN, e⟩ := hq.2
  have kill : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), L.KernelAtPlace₂ w h T x → N • x = 0 :=
    fun T _ _ x hx => by rw [← app_nsmul_id₂, ← e, Hom.comp_app, hx.1, map_zero]
  have hg : ((L.KernelAtPlace₂ w h).ker V).IsGrp := fun T _ _ => ⟨⟨⟨map_zero _, primary_point_zero L X w⟩, map_zero _⟩, fun x y hx hy =>
    ⟨⟨by rw [map_sub, hx.1.1, hy.1.1, sub_zero], primary_sub_of_primary L hx.1.2 hy.1.2⟩, by rw [map_sub, hx.2, hy.2, sub_zero]⟩⟩
  obtain ⟨Q, π, π', lin, e', ker⟩ := K.qt O g κ X _ n' N hg ho hN fun T _ _ x hx => ⟨kill T x hx.1, fun b =>
    ⟨⟨by rw [IsogenyPointLifting.isOrderLinearHom_app hq.1, hx.1.1]; exact map_zero _, primary_action_stable L hx.1.2 b⟩,
      by rw [IsogenyPointLifting.isOrderLinearHom_app hV, hx.2]; exact map_zero _⟩⟩
  have hπ : IsLinearWithQuasiInverse π := ⟨lin, π', N, hN, e'⟩
  have kπ : (L.KernelAtPlace₂ w π).le (L.KernelAtPlace₂ w h) := fun T _ _ x hx => ((ker T x).1 hx.1).1
  obtain ⟨b, ρ, hU, he⟩ := dividesAt_of_kernelAt_le₂ L hπ kπ
  have hb := q_act X (ne_zero_of_unitAt₂ L w hU)
  have hρ : IsLinearWithQuasiInverse ρ := q_cancel hπ (he ▸ q_comp hb hq)
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K w π hπ
  obtain ⟨a', ha'⟩ := exists_degreeAt_field L K w ρ hρ
  have hs := degreeAt_add_eq_of_comm_square L K w hπ hρ hb hq he.symm ha ha' (degreeAt_unit_action_zero L K w hU) hd
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · right
    intro T _ _ x hx hv
    have := (kernelAt_le_of_dividesAt₂ L (lin_id X) (dividesAt_id_of_degreeAt_zero L K w hπ ha) T x ⟨(ker T x).2 ⟨hx, hv⟩, hx.2⟩).1
    rwa [Hom.app_id] at this
  · left
    have hv : L.DividesAtPlace₂ w h π := dividesAt_symm_of_degreeAt_eq L K w hπ hq ha hd ⟨b, ρ, hU, he⟩
    refine dividesAt_of_kernelAt_le₂ L hq fun T _ _ x hx => ?_
    have := kernelAt_le_of_dividesAt₂ L lin hv T x hx
    exact ⟨((ker T x).1 this.1).2, hx.2⟩
end pts
end MiddleDegreeVanishing.PointsAtPlaceDichotomy
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SuperspecialTwist
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] (K : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0)
include K hl
theorem tw_up (n : ℕ) (X : AbelianSchemeWithAction₂ O κ g) : ∃ X', Nonempty (L.FrobeniusTwist₂ n X X') := (K.tw O W L g κ hl).1 n X
theorem tw_dn (n : ℕ) (X' : AbelianSchemeWithAction₂ O κ g) : ∃ X, Nonempty (L.FrobeniusTwist₂ n X X') := (K.tw O W L g κ hl).2.1 n X' (perf L hl)
theorem degreeAt_twist_verschiebung {n : ℕ} {X₁ X : AbelianSchemeWithAction₂ O κ g} (w : W) (hR : L.HasHeightFourDimensionTwo X₁) (τ : L.FrobeniusTwist₂ n X₁ X) : L.HasDegreeAtPlace w τ.V (2 * n) :=
  (((rankCalculus_of_localIsogenyCalculus K O W L g κ hl X₁).2 hR).2.2 w n X τ).2.1
theorem a_part {w : W} {X Y X' : AbelianSchemeWithAction₂ O κ g} (hn : NoPt L w X) {h : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse h) (hd : L.HasDegreeAtPlace w h 1)
    (τ : L.FrobeniusTwist₂ 1 X X') : L.DividesAtPlace₂ w h τ.F := by
  obtain ⟨d⟩ := lie_ex X.X
  have fs := (K.fs κ g X.X d (L.KernelAtPlace₂ w h) (L.l ^ 1) hd).2.2.2.2.1 ⟨map_zero _, primary_point_zero L X w⟩ fun x hx => hn x hx.2
  have := (fs.2 L.l 1 τ.σ X'.X τ.gA τ.F L.prime hl τ.hσ τ.bc τ.frob).1 le_rfl
  exact dividesAt_of_kernelAt_le₂ L hq fun T _ _ x hx => ⟨(this T x hx).2, hx.2⟩
theorem a_kill {w : W} {X Y : AbelianSchemeWithAction₂ O κ g} (hn : NoPt L w X) {h : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse h) (hd : L.HasDegreeAtPlace w h 1) :
    L.DividesAtPlace₂ w h (L.mul X 1) := by
  obtain ⟨X', ⟨τ⟩⟩ := tw_up L K hl 1 X
  exact dividesAt_trans₃ L (a_part L K hl hn hq hd τ) ⟨1, τ.V, unitAt_one₃ L w, by rw [act_one, Hom.comp_id, τ.VF]⟩
theorem v_indep {w : W} {X Y X₁ X₂ : AbelianSchemeWithAction₂ O κ g} {h : Hom X.X Y.X} (τ₁ : L.FrobeniusTwist₂ 1 X₁ X) (τ₂ : L.FrobeniusTwist₂ 1 X₂ X)
    (hv : L.DividesAtPlace₂ w h τ₂.V) : L.DividesAtPlace₂ w h τ₁.V := by
  obtain ⟨X', ⟨τ₀⟩⟩ := tw_up L K hl 1 X
  obtain ⟨Y', ⟨σ₀⟩⟩ := tw_up L K hl 1 Y
  obtain ⟨hh, hm⟩ := ex_up L K hl τ₀ σ₀ h
  exact (dividesAt_twist_iff L K hl w hm (map_V L K hl τ₀ τ₁)).2 ((dividesAt_twist_iff L K hl w hm (map_V L K hl τ₀ τ₂)).1 hv)
theorem b_inj (w : W) (n : ℕ) : ∀ (X Y : AbelianSchemeWithAction₂ O κ g) (h : Hom X.X Y.X), IsLinearWithQuasiInverse h → L.HasDegreeAtPlace w h 1 →
    (∀ X₁ (τ₁ : L.FrobeniusTwist₂ 1 X₁ X), ¬ L.DividesAtPlace₂ w h τ₁.V) → ∃ X', ∃ τ : L.FrobeniusTwist₂ n X' X, ∀ (T : Type) [CommRing T] [Algebra κ T]
      (x : X.X.P T), L.KernelAtPlace₂ w h T x → Hom.app τ.V _ x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro X Y h _ _ _
    obtain ⟨X', ⟨τ⟩⟩ := tw_dn L K hl 0 X
    refine ⟨X', τ, fun T _ _ x _ hv => ?_⟩
    have e := congrArg (fun f => Hom.app f _ x) (frobenius_comp_verschiebung₂ L K hl τ)
    simp only [Hom.comp_app, hv, map_zero] at e
    unfold SplitPlaceIdempotents₂.mul at e
    rw [app_nsmul_id₂, pow_zero, one_smul] at e
    exact e.symm
  | succ n ih =>
    intro X Y h hq hd hn
    obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_dn L K hl 1 X
    obtain ⟨Y₁, ⟨σ⟩⟩ := tw_dn L K hl 1 Y
    obtain ⟨h₁, hm⟩ := ex_dn L K hl τ₁ σ h
    obtain ⟨hq₁, hd₁⟩ := degreeAt_of_twist L K hl w hm hq hd
    obtain ⟨X', τ', hi⟩ := ih X₁ Y₁ h₁ hq₁ hd₁ fun X₂ τ₂ hv =>
      hn X₁ τ₁ ((dividesAt_twist_iff L K hl w hm (map_V L K hl τ₁ τ₂)).1 hv)
    obtain ⟨τc, -, -, hV⟩ := ((K.tw O W L g κ hl).2.2 n X' X₁ τ').2.2.2.2.2.1 1 X τ₁
    refine ⟨X', τc, fun T _ _ x hx hv => ?_⟩
    rw [hV, Hom.comp_app] at hv
    have hy : L.KernelAtPlace₂ w h₁ T (Hom.app τ₁.V _ x) :=
      ⟨by rw [← Hom.comp_app, sq_V L K hl hm, Hom.comp_app, hx.1, map_zero], primary_app_of_primary L (isLinearWithQuasiInverse_verschiebung L K hl τ₁).1 hx.2⟩
    exact ((divides_or_kernel_disjoint₂ L K w hq hd (isLinearWithQuasiInverse_verschiebung L K hl τ₁).1).resolve_left (hn X₁ τ₁)) T x hx (hi T _ hy hv)
theorem b_part {w : W} {X Y X₁ : AbelianSchemeWithAction₂ O κ g} (hN : L.Nil w X) (hn : NoPt L w X) {h : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse h)
    (hd : L.HasDegreeAtPlace w h 1) (τ₁ : L.FrobeniusTwist₂ 1 X₁ X) : L.DividesAtPlace₂ w h τ₁.V := by
  by_contra hc
  obtain ⟨n, X', τ, hτ⟩ := hN
  obtain ⟨X₂, τ₂, hi⟩ := b_inj L K hl w n X Y h hq hd fun X₂ τ₂ hv => hc (v_indep L K hl τ₁ τ₂ hv)
  have hv : L.DividesAtPlace₂ w (L.mul X 1) τ₂.V := (dividesAt_twist_iff L K hl w (map_mul L τ 1) (map_V L K hl τ τ₂)).2 hτ
  have h0 : L.DividesAtPlace₂ w h (Hom.id X.X) := dividesAt_of_kernelAt_le₂ L hq fun T _ _ x hx => by
    have := hi T x hx (kernelAt_le_of_dividesAt₂ L (isLinearWithQuasiInverse_verschiebung L K hl τ₂).1 hv T x
      (kernelAt_le_of_dividesAt₂ L (lin_mul L X 1) (a_kill L K hl hn hq hd) T x hx)).1
    exact ⟨by rw [this]; exact map_zero _, hx.2⟩
  have := ((K.dg O W L g κ w X Y X h hq).2.2.2.2.1).2 h0
  exact absurd (degreeAt_unique_field L K w hq hd this) one_ne_zero
theorem uniq_eqv (nil : NilCalc) {w : W} {X Y Y' : AbelianSchemeWithAction₂ O κ g} (hR : L.HasHeightFourDimensionTwo X) (hN : L.Nil w X) (hn : NoPt L w X)
    (hS : ¬ L.SSp w X) {h : Hom X.X Y.X} {h' : Hom X.X Y'.X} (hq : IsLinearWithQuasiInverse h) (hq' : IsLinearWithQuasiInverse h') (hd : L.HasDegreeAtPlace w h 1)
    (hd' : L.HasDegreeAtPlace w h' 1) : L.Eqv w h h' := by
  obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_dn L K hl 1 X
  obtain ⟨X₀, ⟨τ₀⟩⟩ := tw_up L K hl 1 X
  have hR₁ : L.HasHeightFourDimensionTwo X₁ := (rk_iff L K hl τ₁.F (isLinearWithQuasiInverse_frobenius L K hl τ₁)).2 hR
  obtain ⟨d⟩ := lie_ex X.X
  have NC := (nil O W L g κ hl w X₁ hR₁).2.1 X τ₁ d
  have hne : L.TangentKernelAtPlace₂ w X d τ₁.V ≠ L.LieAtPlace w X d := fun e => hS (NC.2.2.1.1 (NC.1.2 e))
  have hfin : Module.finrank κ (L.LieAtPlace w X d) = 2 :=
    ((rankCalculus_of_localIsogenyCalculus K O W L g κ hl X).1 d fun u => (hR u).1).2 hR w
  have h1 : Module.finrank κ (L.TangentKernelAtPlace₂ w X d τ₁.V) ≤ 1 := by
    have := d.fin
    have : Module.finrank κ (L.TangentKernelAtPlace₂ w X d τ₁.V) < Module.finrank κ (L.LieAtPlace w X d) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_left : L.TangentKernelAtPlace₂ w X d τ₁.V ≤ _) hne)
    omega
  have hdV := degreeAt_twist_verschiebung L K hl w hR₁ τ₁
  have E := (K.fs κ g X.X d (L.KernelAtPlace₂ w τ₁.V) (L.l ^ (2 * 1)) hdV).2.2.2.2.1 ⟨map_zero _, primary_point_zero L X w⟩ fun x hx => hn x hx.2
  have DZ := ((K.dz O W L g κ hl w X X₀ τ₀ d).2.1 X₁ τ₁.V (isLinearWithQuasiInverse_verschiebung L K hl τ₁).1).1
  have hli : ∀ v v', TanIn d (L.KernelAtPlace₂ w τ₁.V) v → TanIn d (L.KernelAtPlace₂ w τ₁.V) v' → ¬ LinearIndependent κ ![v, v'] := by
    intro v v' hv hv' li
    have li' : LinearIndependent κ ![(⟨v, (DZ v).2 hv⟩ : L.TangentKernelAtPlace₂ w X d τ₁.V), ⟨v', (DZ v').2 hv'⟩] := by
      refine LinearIndependent.of_comp (Submodule.subtype _) ?_
      convert li using 1
      ext i; fin_cases i <;> rfl
    have := d.fin
    have := li'.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  have l1 := kernelAt_le_of_dividesAt₂ L (isLinearWithQuasiInverse_verschiebung L K hl τ₁).1 (b_part L K hl hN hn hq hd τ₁)
  have l2 := kernelAt_le_of_dividesAt₂ L (isLinearWithQuasiInverse_verschiebung L K hl τ₁).1 (b_part L K hl hN hn hq' hd' τ₁)
  rcases E.1 hli _ _ _ _ hd hd' l1 l2 with c | c
  · have v := dividesAt_of_kernelAt_le₂ L hq c
    exact ⟨v, dividesAt_symm_of_degreeAt_eq L K w hq hq' hd hd' v⟩
  · have v := dividesAt_of_kernelAt_le₂ L hq' c
    exact ⟨dividesAt_symm_of_degreeAt_eq L K w hq' hq hd' hd v, v⟩
theorem part2 (nil : NilCalc) {w : W} {X Y : AbelianSchemeWithAction₂ O κ g} (hR : L.HasHeightFourDimensionTwo X) (hN : L.Nil w X) (hn : NoPt L w X)
    {h : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse h) (hd : L.HasDegreeAtPlace w h 3) (hv : L.DividesAtPlace₂ w h (L.mul X 1)) :
    (∀ X' (τ : L.FrobeniusTwist₂ 1 X X'), L.DividesAtPlace₂ w τ.F h) ∧ ∀ X' (τ : L.FrobeniusTwist₂ 1 X' X), L.DividesAtPlace₂ w τ.V h := by
  obtain ⟨b, h', hU, he⟩ := hv
  have hb := q_act X (ne_zero_of_unitAt₂ L w hU)
  have hq' : IsLinearWithQuasiInverse h' := q_cancel hq (he ▸ q_comp hb (q_mul L X 1))
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K w h' hq'
  have hs := degreeAt_add_eq_of_comm_square L K w hb (q_mul L X 1) hq hq' he (degreeAt_unit_action_zero L K w hU) (hR w).1 hd ha
  obtain rfl : a = 1 := by omega
  have hNY := ((nil O W L g κ hl w X hR).2.2.2.2.2.1 Y h hq).1.1 hN
  have hnY := noPt_of_isQ L K hn hq
  have hl0 : L.DividesAtPlace₂ w (L.mul X 1) (Hom.comp h' h) :=
    ⟨1, End.h (X.i b), unitAt_one₃ L w, by rw [act_one, Hom.comp_id, ← he]; exact lin_mul L X 1 b⟩
  refine ⟨fun X' τ => ?_, fun X₁ τ₁ => ?_⟩
  · obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_dn L K hl 1 X
    obtain ⟨Y₁, ⟨σ₁⟩⟩ := tw_dn L K hl 1 Y
    obtain ⟨h₁, hm⟩ := ex_dn L K hl τ₁ σ₁ h
    have c := dividesAt_trans₃ L hl0 (dividesAt_comp_right₂ L hq.1 (b_part L K hl hNY hnY hq' ha σ₁))
    rw [← sq_V L K hl hm, ← frobenius_comp_verschiebung₂ L K hl τ₁] at c
    exact (dividesAt_twist_iff L K hl w (map_F L K hl τ₁ τ) hm).1 ((dividesAt_comp_right_iff₂ L (isLinearWithQuasiInverse_verschiebung L K hl τ₁)).1 c)
  · obtain ⟨X₀, ⟨τ₀⟩⟩ := tw_up L K hl 1 X
    obtain ⟨Y₀, ⟨σ₀⟩⟩ := tw_up L K hl 1 Y
    obtain ⟨hh, hm⟩ := ex_up L K hl τ₀ σ₀ h
    have c := dividesAt_trans₃ L hl0 (dividesAt_comp_right₂ L hq.1 (a_part L K hl hnY hq' ha σ₀))
    rw [sq_F L K hl hm, ← τ₀.VF] at c
    exact (dividesAt_twist_iff L K hl w (map_V L K hl τ₀ τ₁) hm).2 ((dividesAt_comp_right_iff₂ L (isLinearWithQuasiInverse_frobenius L K hl τ₀)).1 c)
theorem superspecial_of_degree_one_isogeny (nil : NilCalc) {w : W} {X Y : AbelianSchemeWithAction₂ O κ g} (hR : L.HasHeightFourDimensionTwo X) (hN : L.Nil w X) (hn : NoPt L w X)
    (hS : ¬ L.SSp w X) {h : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse h) (hd : L.HasDegreeAtPlace w h 1) : L.SSp w Y := by
  obtain ⟨X₀, ⟨τ₀⟩⟩ := tw_up L K hl 1 X
  obtain ⟨Y₀, ⟨σ₀⟩⟩ := tw_up L K hl 1 Y
  obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_dn L K hl 1 X
  obtain ⟨Y₁, ⟨σ₁⟩⟩ := tw_dn L K hl 1 Y
  obtain ⟨Y₂, ⟨ρ₀⟩⟩ := tw_up L K hl 1 Y₀
  obtain ⟨hp₀, hp⟩ := ex_up L K hl τ₀ σ₀ h
  obtain ⟨h₁, hm⟩ := ex_dn L K hl τ₁ σ₁ h
  obtain ⟨hq₀, hd₀⟩ := degreeAt_twist₂ L K w τ₀ σ₀ hp hq hd
  obtain ⟨hq₁, hd₁⟩ := degreeAt_of_twist L K hl w hm hq hd
  have hqF := isLinearWithQuasiInverse_frobenius L K hl τ₀
  have hqV := isLinearWithQuasiInverse_verschiebung L K hl τ₁
  have a2 : L.DividesAtPlace₂ w h₁ τ₁.F := (dividesAt_twist_iff L K hl w hm (map_F L K hl τ₁ τ₀)).2 (a_part L K hl hn hq hd τ₀)
  have b2 : L.DividesAtPlace₂ w hp₀ τ₀.V := (dividesAt_twist_iff L K hl w hp (map_V L K hl τ₀ τ₁)).1 (b_part L K hl hN hn hq hd τ₁)
  have hR₁ : L.HasHeightFourDimensionTwo X₁ := (rk_iff L K hl τ₁.F (isLinearWithQuasiInverse_frobenius L K hl τ₁)).2 hR
  have dF := (hR w).2 X₀ τ₀
  have d2 : L.HasDegreeAtPlace w (Hom.comp h₁ τ₁.V) 3 := degreeAt_comp_field L K w hqV hq₁ (degreeAt_twist_verschiebung L K hl w hR₁ τ₁) hd₁
  have v2 : L.DividesAtPlace₂ w (Hom.comp h₁ τ₁.V) (L.mul X 1) := by
    have := dividesAt_comp_right₂ L hqV.1 a2
    rwa [frobenius_comp_verschiebung₂ L K hl τ₁] at this
  have hk := q_comp hqV hq₁
  obtain ⟨b, ρ, hU, he⟩ := (part2 L K hl nil hR hN hn hk d2 v2).1 X₀ τ₀
  have hb := q_act X (ne_zero_of_unitAt₂ L w hU)
  have hqρ : IsLinearWithQuasiInverse ρ := q_cancel hqF (he ▸ q_comp hb hk)
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K w ρ hqρ
  have hs := degreeAt_add_eq_of_comm_square L K w hqF hqρ hb hk he.symm dF ha (degreeAt_unit_action_zero L K w hU) d2
  obtain rfl : a = 1 := by omega
  obtain ⟨d₀⟩ := lie_ex X₀.X
  have NX := nil O W L g κ hl w X hR
  have hS₀ : ¬ L.SSp w X₀ := fun s => hS ((NX.2.1 X₀ τ₀ d₀).2.2.1.2 s)
  have e := uniq_eqv L K hl nil ((rk_iff L K hl τ₀.F hqF).1 hR) ((NX.2.2.2.2.2.1 X₀ τ₀.F hqF).1.1 hN)
    (noPt_of_isQ L K hn hqF) hS₀ hq₀ hqρ hd₀ ha
  have c : L.DividesAtPlace₂ w (Hom.comp hp₀ τ₀.F) (Hom.comp h₁ τ₁.V) :=
    dividesAt_trans₃ L (dividesAt_comp_right₂ L hqF.1 e.1) ⟨b, Hom.id _, hU, by rw [he, Hom.id_comp]⟩
  rw [← sq_F L K hl hp, sq_V L K hl hm] at c
  have c3 : L.DividesAtPlace₂ w ρ₀.F σ₀.V := (dividesAt_twist_iff L K hl w (map_F L K hl σ₀ ρ₀) (map_V L K hl σ₀ σ₁)).1 ((dividesAt_comp_right_iff₂ L hq).1 c)
  obtain ⟨d'⟩ := lie_ex Y₀.X
  have t := ((K.dz O W L g κ hl w Y₀ Y₂ ρ₀ d').2.1 Y σ₀.V (isLinearWithQuasiInverse_verschiebung L K hl σ₀).1).2.1 c3
  exact ((nil O W L g κ hl w Y ((rk_iff L K hl h hq).1 hR)).2.1 Y₀ σ₀ d').1.2 t
end MiddleDegreeVanishing.SuperspecialTwist
namespace MiddleDegreeVanishing
open MiddleDegreeVanishing.SuperspecialTwist
theorem smallSub_of_calculus (K : LocalIsogenyCalculus₂) (nil : NilCalc) : SmallSub := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w X hR hN hn Y h hq
  exact ⟨fun hd => ⟨fun X' τ => a_part L K hl hn hq hd τ, fun X' τ => b_part L K hl hN hn hq hd τ,
    fun hS => ⟨superspecial_of_degree_one_isogeny L K hl nil hR hN hn hS hq hd, fun Y' h' hq' hd' => uniq_eqv L K hl nil hR hN hn hS hq hq' hd hd'⟩⟩,
    fun hd hv => part2 L K hl nil hR hN hn hq hd hv⟩
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.FrobeniusTwistNeighbour
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy MiddleDegreeVanishing.SuperspecialTwist
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem pmap_self {R : Type} [CommRing R] (X : AbS R g) {T : Type} [CommRing T] [Algebra R T] (x : X.P T) :
    P.map X (AlgHom.id R T) x = x := by
  apply Subtype.ext
  show spm (RingHom.id T) ≫ x.1 = x.1
  rw [spm, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
section dvs
variable {R : Type} [CommRing R] [IsNoetherianRing R]
theorem dividesAt_postcomp {u : W} {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ O R g} {a : Hom X.X Y₁.X} {b : Hom X.X Y₂.X} (θ : Hom Y₂.X Y₃.X)
    (h : L.DividesAtPlace₂ u a b) : L.DividesAtPlace₂ u a (Hom.comp θ b) := by
  obtain ⟨c, ρ, hU, he⟩ := h
  exact ⟨c, Hom.comp θ ρ, hU, by rw [Hom.comp_assoc, he, Hom.comp_assoc]⟩
theorem dividesAt_comp_action {u : W} {X Y : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (b : O) :
    L.DividesAtPlace₂ u f (Hom.comp f (End.h (X.i b))) :=
  ⟨1, End.h (Y.i b), unitAt_one₃ L u, by rw [act_one, Hom.comp_id, hf b]⟩
theorem comp_action_dividesAt_of_unitAt {u : W} {X Y : AbelianSchemeWithAction₂ O R g} (f : Hom X.X Y.X) {b : O} (hU : L.IsUnitAtPlace₂ u b) :
    L.DividesAtPlace₂ u (Hom.comp f (End.h (X.i b))) f := ⟨b, Hom.id _, hU, by rw [Hom.id_comp]⟩
end dvs
variable (K : LocalIsogenyCalculus₂)
section deg
include K
theorem degreeAt_of_eqv {u : W} {X Y Z : AbelianSchemeWithAction₂ O κ g} {f : Hom X.X Y.X} {f' : Hom X.X Z.X} (hf : IsLinearWithQuasiInverse f) (hf' : IsLinearWithQuasiInverse f')
    (h : L.Eqv u f f') {d : ℕ} (hd : L.HasDegreeAtPlace u f' d) : L.HasDegreeAtPlace u f d := by
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K u f hf
  have h1 := ((K.dg O W L g κ u X Y Z f hf).2.2.2.1 f' a d hf' ha hd h.1).1
  have h2 := ((K.dg O W L g κ u X Z Y f' hf').2.2.2.1 f d a hf hd ha h.2).1
  rwa [le_antisymm h1 h2] at ha
end deg
variable (hl : (L.l : κ) = 0)
include K hl
theorem dv_mul_one_F_independent_of_tower {u : W} {X X' X'' : AbelianSchemeWithAction₂ O κ g} {τ : L.FrobeniusTwist₂ 2 X X'} (h : L.DividesAtPlace₂ u (L.mul X 1) τ.F) (τ' : L.FrobeniusTwist₂ 2 X X'') :
    L.DividesAtPlace₂ u (L.mul X 1) τ'.F := by
  obtain ⟨θ, -, -, -, e, -⟩ := ((K.tw O W L g κ hl).2.2 2 X X' τ).2.2.2.2.1 X'' τ'
  rw [← e]; exact dividesAt_postcomp L θ h
theorem exists_dual_degreeAt_one_of_type_one {w : W} {Y X₁ : AbelianSchemeWithAction₂ O κ g} {c : Cl.Pic Y.X.A} {c₁ : Cl.Pic X₁.X.A} {φ : Hom X₁.X Y.X}
    (hR : L.HasHeightFourDimensionTwo Y) (hT : L.IsHeckeTypeIsogeny w 1 c₁ c φ) : ∃ (ψ : Hom Y.X X₁.X) (ρ : Hom Y.X X₁.X) (b : O), Hom.comp ψ φ = L.mul X₁ 2 ∧
      L.AtW w 1 c c₁ ψ ∧ L.IsUnitAtPlace₂ w b ∧ Hom.comp ψ (End.h (Y.i b)) = Hom.comp (L.mul X₁ 1) ρ ∧ IsLinearWithQuasiInverse ρ ∧ L.HasDegreeAtPlace w ρ 1 ∧ IsLinearWithQuasiInverse φ := by
  have A := (K.atPlace₃ O W L g κ w X₁ Y X₁ c₁ c c₁).2 1 φ hT.toAtW
  obtain ⟨ψ, hψ⟩ := hT.toAtW.qi
  obtain ⟨b, ρ, hU, he⟩ := hT.dv
  have hb := q_act X₁ (ne_zero_of_unitAt₂ L w hU)
  have hq := A.1
  have hρ : IsLinearWithQuasiInverse ρ := q_cancel hq (he ▸ q_comp hb (q_mul L X₁ 1))
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K w ρ hρ
  have hR₁ := (rk_iff L K hl φ hq).2 hR
  have hs := degreeAt_add_eq_of_comm_square L K w hq hρ hb (q_mul L X₁ 1) he.symm hT.dg ha (degreeAt_unit_action_zero L K w hU) (hR₁ w).1
  have ha1 : a = 1 := by omega
  subst ha1
  refine ⟨ψ, ρ, b, hψ, A.2.2.2.2.2.1 ψ hψ, hU, cancel hq.2 ?_, hρ, ha, hq⟩
  rw [Hom.comp_assoc, ← hT.lin b, ← Hom.comp_assoc, hψ, Hom.comp_assoc, ← he, ← Hom.comp_assoc, mul_comp]
theorem eqv_of {w : W} {Y X₁ X₂ : AbelianSchemeWithAction₂ O κ g} {ψ₁ ρ₁ : Hom Y.X X₁.X} {ψ₂ ρ₂ : Hom Y.X X₂.X} {b₁ b₂ : O}
    (l₁ : IsOrderLinearHom Y.i X₁.i ψ₁) (u₂ : L.IsUnitAtPlace₂ w b₂) (e₁ : Hom.comp ψ₁ (End.h (Y.i b₁)) = Hom.comp (L.mul X₁ 1) ρ₁)
    (e₂ : Hom.comp ψ₂ (End.h (Y.i b₂)) = Hom.comp (L.mul X₂ 1) ρ₂) (h : L.DividesAtPlace₂ w ρ₁ ρ₂) : L.DividesAtPlace₂ w ψ₁ ψ₂ := by
  have h' := (dividesAt_nsmul_iff₂ L (pow_pos L.prime.pos 1)).2 h
  have r₁ : Hom.comp (L.mul X₁ 1) ρ₁ = L.l ^ 1 • ρ₁ := Hom.nsmul_id_comp _ _
  have r₂ : Hom.comp (L.mul X₂ 1) ρ₂ = L.l ^ 1 • ρ₂ := Hom.nsmul_id_comp _ _
  rw [← r₁, ← r₂, ← e₁, ← e₂] at h'
  exact dividesAt_trans₃ L (dividesAt_comp_action L l₁ b₁) (dividesAt_trans₃ L h' (comp_action_dividesAt_of_unitAt L ψ₂ u₂))
theorem kill_F (nil : NilCalc) {w : W} {X Y X' : AbelianSchemeWithAction₂ O κ g} {f : Hom X.X Y.X} (hR : L.HasHeightFourDimensionTwo X) (hq : IsLinearWithQuasiInverse f)
    (hO : L.IsOrdinaryAt₂ w X) (hv : L.DividesAtPlace₂ w f (L.mul X 1)) {e : ℕ} (hd : L.HasDegreeAtPlace w f e)
    (hno : ∀ x : X.X.P κ, L.KernelAtPlace₂ w f κ x → x = 0) (τ : L.FrobeniusTwist₂ 1 X X') : L.DividesAtPlace₂ w f τ.F := by
  obtain ⟨B, _, _, x₀, hfin, -, hrk, hrep⟩ := hd
  have hnt : Nontrivial B := by
    by_contra hc
    have := not_nontrivial_iff_subsingleton.1 hc
    have h0 : Module.finrank κ B = 0 := Module.finrank_zero_of_subsingleton
    have := pow_pos L.prime.pos e
    omega
  have hx₀ : L.KernelAtPlace₂ w f B x₀ := (hrep B x₀).1.2 ⟨AlgHom.id κ B, pmap_self _ _⟩
  have hpt : ∀ t : B →ₐ[κ] κ, P.map X.X t x₀ = 0 := fun t => hno _ ((hrep κ _).1.2 ⟨t, rfl⟩)
  have hun : ∀ t t' : B →ₐ[κ] κ, t = t' := fun t t' => (hrep κ (P.map X.X t x₀)).2 t t' (by rw [hpt, hpt])
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  obtain ⟨t, ht⟩ := DerivationCotangentSquare.max_pt (κ := κ) M
  have : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' => by
    obtain ⟨t', ht'⟩ := DerivationCotangentSquare.max_pt (κ := κ) M'
    rw [← ht, ← ht', hun t t']⟩
  obtain ⟨d⟩ := lie_ex X'.X
  have hF := ((nil O W L g κ hl w X hR).2.1 X' τ d).2.2.2 hO B x₀ t (kernelAt_le_of_dividesAt₂ L (lin_mul L X 1) hv B x₀ hx₀) (hpt t)
  refine dividesAt_of_kernelAt_le₂ L hq fun T _ _ x hx => ⟨?_, hx.2⟩
  obtain ⟨u, rfl⟩ := (hrep T x).1.1 hx
  exact (Hom.app_res τ.F _ _ x₀).trans (by rw [hF]; exact map_zero _)
theorem phi_c {w : W} {t : ℕ} {Y Z Y₂ : AbelianSchemeWithAction₂ O κ g} {c' : Cl.Pic Y.X.A} {c'' : Cl.Pic Z.X.A} {h : Hom Y.X Z.X}
    (ht : ¬ L.l ∣ t) (hp' : IsPol Y c' t) (hpZ : IsPol Z c'' t) (hA : L.AtW w 1 c' c'' h) (σ : L.FrobeniusTwist₂ 2 Y Y₂)
    (hE : L.Eqv w h σ.F) : L.Eqv (L.c w) h σ.F := by
  obtain ⟨ψ, hψ⟩ := hA.qi
  have ob := twist_isActionBaseChange L K σ σ.σ σ.hσ
  have hp2 : IsPol Y₂ (Cl.pbc σ.gA c') t :=
    ((K.bc O W L g κ κ σ.σ).2 Y Y Y Y₂ Y₂ Y₂ σ.gA σ.gA σ.gA ob ob ob).1 c' t hp'
  have m2 := (((K.tw O W L g κ hl).2.2 2 Y Y₂ σ).2.2.2.1 c').1
  have H1 := (K.fw O W L g κ w 2 t Y Z Y₂ c' c'' (Cl.pbc σ.gA c') h σ.F ht hpZ hp2).1 ψ σ.V hA.lin
    (isLinearWithQuasiInverse_frobenius L K hl σ).1 hψ σ.VF hA.mult m2
  have H2 := (K.fw O W L g κ w 2 t Y Y₂ Z c' (Cl.pbc σ.gA c') c'' σ.F h ht hp2 hpZ).1 σ.V ψ (isLinearWithQuasiInverse_frobenius L K hl σ).1
    hA.lin σ.VF hψ m2 hA.mult
  exact ⟨H2.1.1 hE.2, H1.1.1 hE.1⟩
theorem exists_type_one_smul_eq_comp_of_superspecial (nil : NilCalc) {w : W} {t : ℕ} {X Y Z : AbelianSchemeWithAction₂ O κ g} {c : Cl.Pic X.X.A} {c' : Cl.Pic Y.X.A}
    {c'' : Cl.Pic Z.X.A} {φ : Hom X.X Y.X} {h : Hom Y.X Z.X} (ht : ¬ L.l ∣ t) (hR : L.HasHeightFourDimensionTwo X) (hp : IsPol X c t)
    (hp' : IsPol Y c' t) (hpZ : IsPol Z c'' t) (hS : L.SSp w X) (hT : L.IsHeckeTypeIsogeny w 1 c c' φ) (hP : L.IsPhi w c' c'' h) :
    ∃ φ₃, L.IsHeckeTypeIsogeny w 1 c c'' φ₃ ∧ L.l • φ₃ = Hom.comp h φ := by
  have A := (K.atPlace₃ O W L g κ w X Y Z c c' c'').2 1 φ hT.toAtW
  have hqφ := A.1
  have hqh := ((K.atPlace₃ O W L g κ w Y Z Z c' c'' c'').2 1 h hP.1).1
  have hRY := (rk_iff L K hl φ hqφ).1 hR
  obtain ⟨X₂, ⟨τ₂⟩⟩ := tw_up L K hl 2 X
  obtain ⟨Y₂, ⟨σ₂⟩⟩ := tw_up L K hl 2 Y
  obtain ⟨φ₂, hm⟩ := ex_up L K hl τ₂ σ₂ φ
  have sq := sq_F L K hl hm
  have hF := isLinearWithQuasiInverse_frobenius L K hl σ₂
  have hFX := isLinearWithQuasiInverse_frobenius L K hl τ₂
  obtain ⟨X₃, τ₃, hτ₃⟩ := id hS
  have lW : L.DividesAtPlace₂ w (L.mul X 1) τ₂.F := dv_mul_one_F_independent_of_tower L K hl hτ₃ τ₂
  obtain ⟨X₄, τ₄, hτ₄⟩ := ((nil O W L g κ hl w X hR).2.2.2.2.2.2.2 c t ht hp).1.1 hS
  have lC : L.DividesAtPlace₂ (L.c w) (L.mul X 1) τ₂.F := dv_mul_one_F_independent_of_tower L K hl hτ₄ τ₂
  have hEw := hP.2 Y₂ σ₂
  have hEc := phi_c L K hl ht hp' hpZ hP.1 σ₂ hEw
  have key : ∀ u, L.DividesAtPlace₂ u (L.mul X 1) τ₂.F → L.DividesAtPlace₂ u σ₂.F h → L.DividesAtPlace₂ u (L.mul X 1) (Hom.comp h φ) := fun u a b => by
    have := dividesAt_postcomp L φ₂ a
    rw [← sq] at this
    exact dividesAt_trans₃ L this (dividesAt_comp_right₂ L hT.lin b)
  have hall : ∀ u, L.DividesAtPlace₂ u (L.mul X 1) (Hom.comp h φ) := fun u => by
    by_cases h1 : u = w
    · rw [h1]; exact key _ lW hEw.2
    by_cases h2 : u = L.c w
    · rw [h2]; exact key _ lC hEc.2
    have := dividesAt_comp_right₂ L hT.lin (hP.1.off u h1 h2).2
    rw [mul_left] at this
    exact dividesAt_trans₃ L ⟨1, φ, unitAt_one₃ L u, by rw [act_one, Hom.comp_id]⟩ this
  obtain ⟨φ₃, e₃⟩ := factor_all L (lin_mul L X 1) (f' := Hom.id X.X) (r := 1) (by rw [Hom.id_comp]) hall
  have esm : Hom.comp φ₃ (L.mul X 1) = L.l • φ₃ := by
    unfold SplitPlaceIdempotents₂.mul; rw [pow_one, Hom.comp_nsmul_id]
  have hq₃ : IsLinearWithQuasiInverse φ₃ := q_cancel (q_mul L X 1) (e₃ ▸ q_comp hqφ hqh)
  have At : L.AtW w 1 c c'' φ₃ := by
    have C := (K.atPlace₃ O W L g κ w X Z Z c c'' c'').2 (1 + 1) _ (A.2.2.2.1 1 h hP.1)
    exact C.2.2.2.2.2.2 1 t φ₃ ht hp (by rw [← e₃, pow_one, esm]) (by omega)
  have hdw := degreeAt_of_eqv L K hqh hF hEw (degreeAt_frobenius₂ L K hl w 2 Y Y₂ σ₂ hRY)
  have hdc := degreeAt_of_eqv L K hqh hF hEc (degreeAt_frobenius₂ L K hl (L.c w) 2 Y Y₂ σ₂ hRY)
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K w φ₃ hq₃
  obtain ⟨a', ha'⟩ := exists_degreeAt_field L K (L.c w) φ₃ hq₃
  have s₁ := degreeAt_add_eq_of_comm_square L K w (q_mul L X 1) hq₃ hqφ hqh e₃ (hR w).1 ha hT.dg hdw
  have s₂ := degreeAt_add_eq_of_comm_square L K _ (q_mul L X 1) hq₃ hqφ hqh e₃ (hR (L.c w)).1 ha' hT.dgc hdc
  have a3 : a = 4 - 1 := by omega
  have a5 : a' = 4 + 1 := by omega
  obtain ⟨b, ρ, hU, he⟩ := lW
  have hb := q_act X (ne_zero_of_unitAt₂ L w hU)
  have hqρ : IsLinearWithQuasiInverse ρ := q_cancel (q_mul L X 1) (he ▸ q_comp hb hFX)
  obtain ⟨r, hr⟩ := exists_degreeAt_field L K w ρ hqρ
  have s₃ := degreeAt_add_eq_of_comm_square L K w (q_mul L X 1) hqρ hb hFX he.symm (hR w).1 hr (degreeAt_unit_action_zero L K w hU) (degreeAt_frobenius₂ L K hl w 2 X X₂ τ₂ hR)
  have r0 : r = 0 := by omega
  subst r0
  have e5 : Hom.comp (Hom.comp φ₂ ρ) (L.mul X 1) = Hom.comp (Hom.comp σ₂.F φ) (End.h (X.i b)) := by
    rw [Hom.comp_assoc, ← he, ← Hom.comp_assoc, ← sq]
  have hk : L.DividesAtPlace₂ w (Hom.comp φ₃ (L.mul X 1)) (Hom.comp (Hom.comp φ₂ ρ) (L.mul X 1)) := by
    rw [e₃, e5]
    exact dividesAt_trans₃ L (dividesAt_comp_right₂ L hT.lin hEw.1) (dividesAt_comp_action L (q_comp hqφ hF).1 b)
  have h7 : L.DividesAtPlace₂ w φ₂ (L.mul X₂ 1) := (dividesAt_twist_iff L K hl w hm (map_mul L τ₂ 1)).1 hT.dv
  have h8 := dividesAt_comp_right₂ L hqρ.1 h7
  rw [mul_left] at h8
  have h9 := dividesAt_comp_right₂ L (lin_mul L X 1) (dividesAt_id_of_degreeAt_zero L K w hqρ hr)
  rw [Hom.id_comp] at h9
  exact ⟨φ₃, ⟨At, dividesAt_trans₃ L ((dividesAt_comp_right_iff₂ L (q_mul L X 1)).1 hk) (dividesAt_trans₃ L h8 h9), a3 ▸ ha, a5 ▸ ha'⟩,
    by rw [← e₃, esm]⟩
end MiddleDegreeVanishing.FrobeniusTwistNeighbour
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy MiddleDegreeVanishing.SuperspecialTwist MiddleDegreeVanishing.FrobeniusTwistNeighbour
theorem nonSuperspecialNeighbour_of_calculus (K : LocalIsogenyCalculus₂) (nil : NilCalc) : NonSuperspecialNeighbour := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w t Y X₁ c c₁ φ₁ ht hR hp hp₁ hB hS hT
  obtain ⟨ψ₁, ρ₁, b₁, e₁, A₁, u₁, f₁, q₁, d₁, hq₁⟩ := exists_dual_degreeAt_one_of_type_one L K hl hR hT
  have hn : NoPt L w Y := ((nil O W L g κ hl w Y hR).2.2.2.2.2.2.2 c t ht hp).2.1 hB.2
  refine ⟨superspecial_of_degree_one_isogeny L K hl nil hR hB.1 hn hS q₁ d₁, fun X₂ c₂ φ₂ hp₂ hT₂ => ?_⟩
  obtain ⟨ψ₂, ρ₂, b₂, e₂, A₂, u₂, f₂, q₂, d₂, hq₂⟩ := exists_dual_degreeAt_one_of_type_one L K hl hR hT₂
  have E := uniq_eqv L K hl nil hR hB.1 hn hS q₁ q₂ d₁ d₂
  obtain ⟨θ, hi, hlin, hm, hθ⟩ := (K.fw O W L g κ w 1 t Y X₁ X₂ c c₁ c₂ ψ₁ ψ₂ ht hp₁ hp₂).2 A₁ A₂
    (Or.inl ⟨eqv_of L K hl A₁.lin u₂ f₁ f₂ E.1, eqv_of L K hl A₂.lin u₁ f₂ f₁ E.2⟩)
  refine ⟨θ, hi, hlin, hm, ?_⟩
  obtain ⟨hq', k₁⟩ := q_flip (pow_pos L.prime.pos 2) hT.lin e₁
  obtain ⟨-, k₂⟩ := q_flip (pow_pos L.prime.pos 2) hT₂.lin e₂
  exact cancel hq'.2 (by rw [Hom.comp_assoc, hθ, k₁, k₂])
theorem frobeniusAtPlaceRecognition_of_calculus (K : LocalIsogenyCalculus₂) (nil : NilCalc) : FrobeniusAtPlaceRecognition := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w t X Y c c' ht hR hp hp'
  refine ⟨fun f d hT => ?_, fun f hT hO => ?_, fun h hP hS => ?_, fun Z c'' φ h hpZ hS hT hP =>
    exists_type_one_smul_eq_comp_of_superspecial L K hl nil ht hR hp hp' hpZ hS hT hP⟩
  · have hq := ((K.atPlace₃ O W L g κ w X Y Y c c' c').2 1 _ hT.toAtW).1
    obtain ⟨X₀, ⟨τ₀⟩⟩ := tw_up L K hl 1 X
    constructor
    · rintro ⟨-, hE⟩
      exact ((K.dz O W L g κ hl w X X₀ τ₀ d).2.1 Y f hT.lin).2.1 (hE X₀ τ₀).2
    · intro e
      refine ⟨hT, fun X' τ => ?_⟩
      have v := ((K.dz O W L g κ hl w X X' τ d).2.1 Y f hT.lin).2.2 e
      exact ⟨dividesAt_symm_of_degreeAt_eq L K w (isLinearWithQuasiInverse_frobenius L K hl τ) hq ((hR w).2 X' τ) hT.dg v, v⟩
  · have hq := ((K.atPlace₃ O W L g κ w X Y Y c c' c').2 1 _ hT.toAtW).1
    constructor
    · rintro ⟨-, hE⟩ x hx
      obtain ⟨X₀, ⟨τ₀⟩⟩ := tw_up L K hl 1 X
      exact frob_inj L K hl τ₀ x (kernelAt_le_of_dividesAt₂ L (isLinearWithQuasiInverse_frobenius L K hl τ₀).1 (hE X₀ τ₀).1 κ x hx).1
    · intro hno
      refine ⟨hT, fun X' τ => ?_⟩
      have v := kill_F L K hl nil hR hq hO hT.dv hT.dg hno τ
      exact ⟨v, dividesAt_symm_of_degreeAt_eq L K w hq (isLinearWithQuasiInverse_frobenius L K hl τ) hT.dg ((hR w).2 X' τ) v⟩
  · obtain ⟨X', τ, hτ⟩ := hS
    have hE := hP.2 X' τ
    have back := dividesAt_symm_of_degreeAt_eq L K w (q_mul L X 1) (isLinearWithQuasiInverse_frobenius L K hl τ) (hR w).1 (degreeAt_frobenius₂ L K hl w 2 X X' τ hR) hτ
    exact (K.fw O W L g κ w 1 t X X Y c c c' (L.mul X 1) h ht hp hp').2 ((K.atPlace₃ O W L g κ w X Y Y c c' c').1 1) hP.1
      (Or.inl ⟨dividesAt_trans₃ L hτ hE.2, dividesAt_trans₃ L hE.1 back⟩)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace MiddleDegreeVanishing.TangentVectorLieBase
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension
section generic
variable {R R' : Type} [Field R] [Field R'] [Algebra R R'] {g : ℕ}
def tangentDualPoint {X : AbS R g} (d : X.Lie) (v : d.V) : X.P (DualNumber R') :=
  d.τ (DualNumber R') (dualNumberEpsIdeal R') dualNumberEpsIdeal_mul_self₂ (⟨DualNumber.eps, rfl⟩ ⊗ₜ v)
def IsTangentBaseChange₂ {X : AbS R g} {X' : AbS R' g} (a : X'.A ⟶ X.A) (d : X.Lie) (d' : X'.Lie) (β : d.V → d'.V) : Prop :=
  ∀ v, (tv d' (β v)).1 ≫ a = (tangentDualPoint (R' := R') d v).1
theorem pt_ext {X : AbS R g} {X' : AbS R' g} {a : X'.A ⟶ X.A} (h : IsBC (algebraMap R R') X X' a) {S : SmallScheme₄}
    {t : S ⟶ Sp R'} {x y : X'.Pt t} (e : x.1 ≫ a = y.1 ≫ a) : x = y :=
  Subtype.ext (h.pb.hom_ext e (x.2.trans y.2.symm))
theorem isTangentBaseChange_map {X Y : AbS R g} {X' Y' : AbS R' g} {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A}
    (hY : IsBC (algebraMap R R') Y Y' b) {dX : X.Lie} {dY : Y.Lie} {dX' : X'.Lie} {dY' : Y'.Lie}
    {β : dX.V → dX'.V} {β' : dY.V → dY'.V} (hβ : IsTangentBaseChange₂ a dX dX' β) (hβ' : IsTangentBaseChange₂ b dY dY' β')
    {f : Hom X Y} {f' : Hom X' Y'} (hm : Hom.m f' ≫ b = a ≫ Hom.m f) {D : dX.V →ₗ[R] dY.V}
    {D' : dX'.V →ₗ[R'] dY'.V} (hD : Lie.IsDifferentialOf dX dY f D) (hD' : Lie.IsDifferentialOf dX' dY' f' D') (v : dX.V) :
    D' (β v) = β' (D v) := by
  refine tangentVector_injective dY' (pt_ext hY ?_)
  rw [← app_tv_eq_tv_of_isD hD', hβ', Hom.app_val, Category.assoc, hm, ← Category.assoc, hβ]
  have := hD (DualNumber R') (dualNumberEpsIdeal R') dualNumberEpsIdeal_mul_self₂ ⟨DualNumber.eps, rfl⟩ v
  exact (congrArg Subtype.val this)
theorem exists_isTangentBaseChange {X : AbS R g} {X' : AbS R' g} {a : X'.A ⟶ X.A} (h : IsBC (algebraMap R R') X X' a)
    (d : X.Lie) (d' : X'.Lie) : ∃ β : d.V →+ d'.V, Function.Injective β ∧
      (∀ (c : R) v, β (c • v) = algebraMap R R' c • β v) ∧ IsTangentBaseChange₂ a d d' β := by
  obtain ⟨e, he⟩ := lieBC_holds R R' g X X' a h d d'
  refine ⟨e.toLinearMap.toAddMonoidHom.comp (TensorProduct.mk R R' d.V 1).toAddMonoidHom, ?_, ?_, ?_⟩
  · intro v v' hv
    exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := R') d.V (e.injective hv)
  · intro c v
    show e (1 ⊗ₜ (c • v)) = _ • e (1 ⊗ₜ v)
    rw [← map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  · intro v
    exact he (DualNumber R') (dualNumberEpsIdeal R') dualNumberEpsIdeal_mul_self₂ ⟨DualNumber.eps, rfl⟩ v
end generic
section twist
variable {κ : Type} [Field κ] {g : ℕ}
structure TwBeta (σ : κ →+* κ) {X X' : AbS κ g} (a : X'.A ⟶ X.A) (d : X.Lie) (d' : X'.Lie) (β : d.V →+ d'.V) : Prop where
  inj : Function.Injective β
  sl : ∀ (c : κ) v, β (c • v) = σ c • β v
  lie : @IsTangentBaseChange₂ κ κ _ _ σ.toAlgebra g X X' a d d' β
theorem exists_twBeta {σ : κ →+* κ} {X X' : AbS κ g} {a : X'.A ⟶ X.A} (h : IsBC σ X X' a) (d : X.Lie) (d' : X'.Lie) :
    ∃ β, TwBeta σ a d d' β := by
  letI := σ.toAlgebra
  obtain ⟨β, h1, h2, h3⟩ := exists_isTangentBaseChange (R := κ) (R' := κ) (a := a) h d d'
  exact ⟨β, h1, h2, h3⟩
theorem twBeta_map_differential {σ : κ →+* κ} {X X' Y Y' : AbS κ g} {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A} (hY : IsBC σ Y Y' b)
    {dX : X.Lie} {dY : Y.Lie} {dX' : X'.Lie} {dY' : Y'.Lie} {β : dX.V →+ dX'.V} {β' : dY.V →+ dY'.V}
    (hβ : TwBeta σ a dX dX' β) (hβ' : TwBeta σ b dY dY' β') {f : Hom X Y} {f' : Hom X' Y'}
    (hm : Hom.m f' ≫ b = a ≫ Hom.m f) {D : dX.V →ₗ[κ] dY.V} {D' : dX'.V →ₗ[κ] dY'.V}
    (hD : Lie.IsDifferentialOf dX dY f D) (hD' : Lie.IsDifferentialOf dX' dY' f' D') (v : dX.V) : D' (β v) = β' (D v) := by
  letI := σ.toAlgebra
  exact isTangentBaseChange_map (R := κ) (R' := κ) hY hβ.lie hβ'.lie hm hD hD' v
end twist
end MiddleDegreeVanishing.TangentVectorLieBase
namespace MiddleDegreeVanishing.TangentVectorLieBase
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.DifferentialTangentAction MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W}
theorem mem_tangentKernel_iff₂ {X : AbelianSchemeWithAction₂ O κ g} {Y : AbS κ g} {d : X.X.Lie} (d' : Y.Lie) {h : Hom X.X Y} {D : d.V →ₗ[κ] d'.V}
    (hD : Lie.IsDifferentialOf d d' h D) (v : d.V) : v ∈ L.TangentKernelAtPlace₂ w X d h ↔ v ∈ L.LieAtPlace w X d ∧ D v = 0 := by
  simp only [SplitPlaceIdempotents₂.TangentKernelAtPlace₂, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun ⟨a, b⟩ => ⟨a, b d' D hD⟩, fun ⟨a, b⟩ => ⟨a, fun d₂ D₂ h₂ => tangentVector_injective d₂ ?_⟩⟩
  rw [← app_tv_eq_tv_of_isD h₂, app_tv_eq_tv_of_isD hD, b, map_zero, map_zero]
theorem isGrp_kernelAt_hom {X : AbelianSchemeWithAction₂ O κ g} {Y : AbS κ g} (f : Hom X.X Y) : (L.KernelAtPlace₂ w f).IsGrp := fun T _ _ =>
  ⟨⟨map_zero _, primary_point_zero L X w⟩, fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_zero], primary_sub_of_primary L hx.2 hy.2⟩⟩
section
variable (hl : (L.l : κ) = 0)
include hl
theorem tangentKernel_le_of_dividesAt {X Y₁ Y₂ : AbelianSchemeWithAction₂ O κ g} (d : X.X.Lie) {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    (h₂ : IsOrderLinearHom X.i Y₂.i f₂) (h : L.DividesAtPlace₂ w f₁ f₂) : L.TangentKernelAtPlace₂ w X d f₁ ≤ L.TangentKernelAtPlace₂ w X d f₂ := fun v hv => by
  rw [mem_tangentKernel_iff_tanIn L hl] at hv ⊢
  exact fun e => kernelAt_le_of_dividesAt₂ L h₂ h _ _ (hv e)
theorem tangentKernel_eq_of_eqv {X Y₁ Y₂ : AbelianSchemeWithAction₂ O κ g} (d : X.X.Lie) {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    (h₁ : IsOrderLinearHom X.i Y₁.i f₁) (h₂ : IsOrderLinearHom X.i Y₂.i f₂) (h : L.Eqv w f₁ f₂) : L.TangentKernelAtPlace₂ w X d f₁ = L.TangentKernelAtPlace₂ w X d f₂ :=
  le_antisymm (tangentKernel_le_of_dividesAt L hl d h₂ h.1) (tangentKernel_le_of_dividesAt L hl d h₁ h.2)
theorem eq_of_tan (K : LocalIsogenyCalculus₂) {X Y₁ Y₂ : AbelianSchemeWithAction₂ O κ g} (d : X.X.Lie) {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    (h₁ : IsLinearWithQuasiInverse f₁) (h₂ : IsLinearWithQuasiInverse f₂) (e₁ : L.HasDegreeAtPlace w f₁ 1) (e₂ : L.HasDegreeAtPlace w f₂ 1) {v : d.V} (hv : v ≠ 0)
    (m₁ : v ∈ L.TangentKernelAtPlace₂ w X d f₁) (m₂ : v ∈ L.TangentKernelAtPlace₂ w X d f₂) : L.Eqv w f₁ f₂ := by
  have hd : L.DividesAtPlace₂ w f₁ f₂ := by
    refine (divides_or_kernel_disjoint₂ L K w h₁ e₁ h₂.1).resolve_right fun H => hv (tangentVector_injective d ?_)
    rw [mem_tangentKernel_iff_tanIn L hl] at m₁ m₂
    have a := m₁ span_sq
    have b := m₂ span_sq
    simp only [tan_eq] at a b
    rw [map_zero]
    exact H _ _ a b.1
  exact ⟨hd, dividesAt_symm_of_degreeAt_eq L K w h₁ h₂ e₁ e₂ hd⟩
theorem tan_ne (K : LocalIsogenyCalculus₂) {X Y : AbelianSchemeWithAction₂ O κ g} (d : X.X.Lie) (hn : NoPt L w X) {f : Hom X.X Y.X} {e : ℕ}
    (he : L.HasDegreeAtPlace w f e) (h0 : 0 < e) : L.TangentKernelAtPlace₂ w X d f ≠ ⊥ := by
  intro hb
  have H := ((K.fs κ g X.X d (L.KernelAtPlace₂ w f) (L.l ^ e) he).2.2.2.1 (isGrp_kernelAt_hom L f)).2 fun v hv => by
    rw [← mem_tangentKernel_iff_tanIn L hl, hb] at hv
    simpa using hv
  have h1 : Nat.card {x : X.X.P κ // L.KernelAtPlace₂ w f κ x} = 1 := by
    have : Unique {x : X.X.P κ // L.KernelAtPlace₂ w f κ x} :=
      ⟨⟨⟨0, (isGrp_kernelAt_hom L f κ).1⟩⟩, fun x => Subtype.ext (hn x.1 x.2.2)⟩
    simp
  rw [h1] at H
  exact (Nat.one_lt_pow h0.ne' L.prime.one_lt).ne H
theorem finrank_lieAtPlace_eq_two (K : LocalIsogenyCalculus₂) {X : AbelianSchemeWithAction₂ O κ g} (hr : L.HasHeightFourDimensionTwo X) (d : X.X.Lie) (w : W) :
    Module.finrank κ (L.LieAtPlace w X d) = 2 :=
  (((rankCalculus_of_localIsogenyCalculus K) O W L g κ hl X).1 d fun u => (hr u).1).2 hr w
theorem tan_ne_top (K : LocalIsogenyCalculus₂) {X Y : AbelianSchemeWithAction₂ O κ g} (hr : L.HasHeightFourDimensionTwo X) (d : X.X.Lie) {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) {e : ℕ}
    (he : L.HasDegreeAtPlace w f e) (h2 : e < 2) : L.TangentKernelAtPlace₂ w X d f ≠ L.LieAtPlace w X d := by
  intro H
  obtain ⟨X', ⟨τ⟩⟩ := FrobeniusTypeIsogeny.tw_ex K.tw hl 1 X
  have a := ((K.dz O W L g κ hl w X X' τ d).2.1 Y f hq.1).2.2 H
  have b := ((K.dg O W L g κ w X X' Y τ.F (isLinearWithQuasiInverse_frobenius L K hl τ)).2.2.2.1 f 2 e hq ((hr w).2 X' τ) he a).1
  omega
theorem finrank_one (K : LocalIsogenyCalculus₂) {X Y : AbelianSchemeWithAction₂ O κ g} (hr : L.HasHeightFourDimensionTwo X) (d : X.X.Lie) (hn : NoPt L w X) {f : Hom X.X Y.X}
    (hq : IsLinearWithQuasiInverse f) (he : L.HasDegreeAtPlace w f 1) : Module.finrank κ (L.TangentKernelAtPlace₂ w X d f) = 1 := by
  have h0 := tan_ne L hl K d hn he one_pos
  have h1 := tan_ne_top L hl K hr d hq he one_lt_two
  have h2 := finrank_lieAtPlace_eq_two L hl K hr d w
  have hle : L.TangentKernelAtPlace₂ w X d f ≤ L.LieAtPlace w X d := inf_le_left
  have h3 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle h1)
  have h4 : Module.finrank κ (L.TangentKernelAtPlace₂ w X d f) ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.1 h)
  omega
end
theorem eqv_unit {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {X Y : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X}
    (hf : IsOrderLinearHom X.i Y.i f) {b : O} (hb : L.IsUnitAtPlace₂ w b) : L.Eqv w f (Hom.comp f (End.h (X.i b))) := by
  refine ⟨?_, b, Hom.id Y.X, hb, by rw [Hom.id_comp]⟩
  rw [hf b]
  exact FrobeniusTypeIsogeny.dividesAt_comp_self f _
theorem eqv_cancel {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X}
    {f₂ : Hom X.X Y₂.X} {n : ℕ} (hn : 0 < n) (h : L.Eqv w (n • f₁) (n • f₂)) : L.Eqv w f₁ f₂ :=
  ⟨(dividesAt_nsmul_iff₂ L hn).1 h.1, (dividesAt_nsmul_iff₂ L hn).1 h.2⟩
section
variable (K : LocalIsogenyCalculus₂) {X Y : AbelianSchemeWithAction₂ O κ g}
include K
theorem div_l (hr : L.HasHeightFourDimensionTwo X) {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) {b : O} (hb : L.IsUnitAtPlace₂ w b) {f₀ : Hom X.X Y.X}
    (he : Hom.comp f (End.h (X.i b)) = L.l • f₀) {e : ℕ} (hd : L.HasDegreeAtPlace w f (4 + e)) : IsLinearWithQuasiInverse f₀ ∧ L.HasDegreeAtPlace w f₀ e := by
  have e' : Hom.comp f (End.h (X.i b)) = Hom.comp f₀ (L.mul X 1) := by
    rw [he]; unfold SplitPlaceIdempotents₂.mul; rw [Hom.comp_nsmul_id, pow_one]
  have hqb := q_act X (ne_zero_of_unitAt₂ L w hb)
  have hm := q_mul L X 1
  have h0 : IsLinearWithQuasiInverse f₀ := q_cancel hm (e' ▸ q_comp hqb hq)
  obtain ⟨e₀, h1⟩ := exists_degreeAt_field L K w f₀ h0
  have := degreeAt_add_eq_of_comm_square L K w hqb hq hm h0 e' (degreeAt_unit_action_zero L K w hb) hd (hr w).1 h1
  have : e₀ = e := by omega
  exact ⟨h0, this ▸ h1⟩
end
end MiddleDegreeVanishing.TangentVectorLieBase
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace MiddleDegreeVanishing.SemilinearDifferentialSpan
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.DifferentialTangentAction MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy MiddleDegreeVanishing.TangentVectorLieBase
theorem exists_phi {κ : Type} [Field κ] {M M'' : Type} [AddCommGroup M] [Module κ M] [AddCommGroup M''] [Module κ M'']
    [Module.Finite κ M] [Module.Finite κ M''] (S : Submodule κ M) (S'' : Submodule κ M'') (σ : κ →+* κ) (β : M →+ M'')
    (hβ : Function.Injective β) (sl : ∀ (c : κ) v, β (c • v) = σ c • β v) (hS : ∀ v ∈ S, β v ∈ S'') (A : M →ₗ[κ] M'')
    (hA : ∀ v ∈ S, A v ∈ S'') (hi : ∀ v ∈ S, A v = 0 → v = 0) (hf : Module.finrank κ S = Module.finrank κ S'') :
    ∃ Φ : S →+ S, Function.Injective Φ ∧ (∀ (c : κ) v, Φ (c • v) = σ c • Φ v) ∧ ∀ v : S, A (Φ v : M) = β v := by
  let A' : S →ₗ[κ] S'' := A.restrict hA
  have h1 : Function.Injective A' := (injective_iff_map_eq_zero A').2 fun v hv =>
    Subtype.ext (hi v v.2 (congrArg Subtype.val hv))
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).1 h1
  let e := LinearEquiv.ofBijective A' ⟨h1, h2⟩
  let B : S →+ S'' := AddMonoidHom.mk' (fun v => ⟨β v, hS v v.2⟩) fun a b => Subtype.ext (by simp)
  refine ⟨e.symm.toLinearMap.toAddMonoidHom.comp B, ?_, ?_, ?_⟩
  · intro a b h
    have := e.symm.injective h
    exact Subtype.ext (hβ (congrArg Subtype.val this))
  · intro c v
    have : B (c • v) = σ c • B v := Subtype.ext (sl c v)
    show e.symm (B (c • v)) = σ c • e.symm (B v)
    rw [this, map_smul]
  · intro v
    have := e.apply_symm_apply (B v)
    exact congrArg Subtype.val this
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {u : W}
theorem dif_lin {X Y : AbelianSchemeWithAction₂ O κ g} {d : X.X.Lie} {d' : Y.X.Lie} {f : Hom X.X Y.X} {D : d.V →ₗ[κ] d'.V}
    (hD : Lie.IsDifferentialOf d d' f D) (hf : IsOrderLinearHom X.i Y.i f) (b : O) (v : d.V) :
    D (actionDifferential₂ X.i d b v) = actionDifferential₂ Y.i d' b (D v) := by
  have a := isDifferential_comp₆ (isDifferential_actionDifferential₂ X.i d b) hD
  have c := isDifferential_comp₆ hD (isDifferential_actionDifferential₂ Y.i d' b)
  rw [hf b] at a
  exact LinearMap.congr_fun (isDifferential_unique₄ a c) v
variable (hl : (L.l : κ) = 0)
include hl
theorem dif_inj (K : LocalIsogenyCalculus₂) {X Y : AbelianSchemeWithAction₂ O κ g} {d : X.X.Lie} {d' : Y.X.Lie} {f : Hom X.X Y.X} {D : d.V →ₗ[κ] d'.V}
    (hD : Lie.IsDifferentialOf d d' f D) (hq : IsLinearWithQuasiInverse f) (h0 : L.HasDegreeAtPlace u f 0) {v : d.V} (hv : v ∈ L.LieAtPlace u X d) (h : D v = 0) : v = 0 := by
  obtain ⟨b, ρ, hU, he⟩ := dividesAt_id_of_degreeAt_zero L K u hq h0
  obtain ⟨E, hE⟩ := exists_isDifferential₃ d' d ρ
  rw [Hom.id_comp] at he
  have h1 := isDifferential_comp₆ hD hE
  rw [← he] at h1
  have h2 := LinearMap.congr_fun (isDifferential_unique₄ h1 (isDifferential_actionDifferential₂ X.i d b)) v
  obtain ⟨c, hc, h3⟩ := proj_unit L hl (actionDifferential₂ X.i d) hU
  have h4 := (mem_lieAtPlace_iff L hl X d u _ (isDifferential_actionDifferential₂ X.i d) v).1 hv
  have h5 := LinearMap.congr_fun h3 v
  simp only [Module.End.mul_apply, h4, LinearMap.smul_apply] at h5
  simp only [LinearMap.comp_apply, h, map_zero] at h2
  rw [← h2] at h5
  exact (smul_eq_zero.1 h5.symm).resolve_left hc
theorem phi_basis (K : LocalIsogenyCalculus₂) (lb : LangSemilinearFixedBasis₂) {X : AbelianSchemeWithAction₂ O κ g} (hr : L.HasHeightFourDimensionTwo X) (hs : L.SSp u X) (d : X.X.Lie) :
    ∃ (X'' : AbelianSchemeWithAction₂ O κ g) (τ : L.FrobeniusTwist₂ 2 X X'') (ι : Hom X.X X''.X) (b₁ : O) (b : Fin 2 → d.V),
      L.IsUnitAtPlace₂ u b₁ ∧ Hom.comp τ.F (End.h (X.i b₁)) = L.l • ι ∧ IsLinearWithQuasiInverse ι ∧ L.HasDegreeAtPlace u ι 0 ∧
      LinearIndependent κ b ∧ Submodule.span κ (Set.range b) = L.LieAtPlace u X d ∧
      ∀ (s s' : κ) (A A'' : AbelianSchemeWithAction₂ O κ g) (τA : L.FrobeniusTwist₂ 2 A A'') (f : Hom X.X A.X) (f'' : Hom X''.X A''.X),
        τ.Map τA f f'' → s • b 0 + s' • b 1 ∈ L.TangentKernelAtPlace₂ u X d f →
        s ^ L.l ^ 2 • b 0 + s' ^ L.l ^ 2 • b 1 ∈ L.TangentKernelAtPlace₂ u X d (Hom.comp f'' ι) := by
  obtain ⟨X'', τ, b₁, ι, hU, he⟩ := hs
  have hF := isLinearWithQuasiInverse_frobenius L K hl τ
  have he' : Hom.comp τ.F (End.h (X.i b₁)) = L.l • ι := by
    rw [he]; unfold SplitPlaceIdempotents₂.mul; rw [Hom.comp_nsmul_id, pow_one]
  have hR := (rankCalculus_of_localIsogenyCalculus K) O W L g κ hl X
  obtain ⟨hι, h0⟩ := TangentVectorLieBase.div_l L K hr hF hU he' (e := 0) ((hR.2 hr).2.2 u 2 X'' τ).1
  obtain ⟨d''⟩ := lie_ex X''.X
  obtain ⟨D, hD⟩ := exists_isDifferential₃ d d'' ι
  obtain ⟨β, hβ⟩ := exists_twBeta τ.bc d d''
  have hr'' : L.HasHeightFourDimensionTwo X'' := (hR.2 hr).1 X'' τ.F hF
  have mS := fun (v : d.V) => mem_lieAtPlace_iff L hl X d u _ (isDifferential_actionDifferential₂ X.i d) v
  have mS'' := fun (v : d''.V) => mem_lieAtPlace_iff L hl X'' d'' u _ (isDifferential_actionDifferential₂ X''.i d'') v
  obtain ⟨Φ, i1, i2, i3⟩ := exists_phi (L.LieAtPlace u X d) (L.LieAtPlace u X'' d'') τ.σ β hβ.inj hβ.sl
    (fun v hv => (mS'' _).2 (by
      rw [twBeta_map_differential τ.bc hβ hβ (τ.lin (L.e u)) (isDifferential_actionDifferential₂ X.i d _) (isDifferential_actionDifferential₂ X''.i d'' _), (mS v).1 hv]))
    D (fun v hv => (mS'' _).2 (by rw [← dif_lin hD hι.1, (mS v).1 hv]))
    (fun v hv h => dif_inj L hl K hD hι h0 hv h)
    (by rw [finrank_lieAtPlace_eq_two L hl K hr, finrank_lieAtPlace_eq_two L hl K hr''])
  obtain ⟨B, hB⟩ := lb κ L.l 2 2 (L.LieAtPlace u X d) (Φ) L.prime hl two_pos (finrank_lieAtPlace_eq_two L hl K hr d u) i1
    fun a v => by rw [i2, τ.hσ]
  refine ⟨X'', τ, ι, b₁, fun i => (B i : d.V), hU, he', hι, h0, ?_, ?_, ?_⟩
  · exact B.linearIndependent.map' (L.LieAtPlace u X d).subtype (Submodule.ker_subtype _)
  · have : Set.range (fun i => (B i : d.V)) = (L.LieAtPlace u X d).subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  · intro s s' A A'' τA f f'' hm hp
    obtain ⟨dA⟩ := lie_ex A.X
    obtain ⟨dA''⟩ := lie_ex A''.X
    obtain ⟨Df, hDf⟩ := exists_isDifferential₃ d dA f
    obtain ⟨Df'', hDf''⟩ := exists_isDifferential₃ d'' dA'' f''
    obtain ⟨βA, hβA⟩ := exists_twBeta (twist_isActionBaseChange L K τA τ.σ τ.hσ).bc dA dA''
    obtain ⟨p1, p2⟩ := (mem_tangentKernel_iff₂ L dA hDf _).1 hp
    let P : L.LieAtPlace u X d := s • B 0 + s' • B 1
    have e1 : (Φ P : d.V) = s ^ L.l ^ 2 • (B 0 : d.V) + s' ^ L.l ^ 2 • (B 1 : d.V) := by
      simp only [P, map_add, i2, hB, τ.hσ]; rfl
    rw [← e1, mem_tangentKernel_iff₂ L dA'' (isDifferential_comp₆ hD hDf'')]
    refine ⟨(Φ P).2, ?_⟩
    rw [LinearMap.comp_apply, i3 P]
    have e2 : (P : d.V) = s • (B 0 : d.V) + s' • (B 1 : d.V) := rfl
    rw [twBeta_map_differential (twist_isActionBaseChange L K τA τ.σ τ.hσ).bc hβ hβA hm hDf hDf'' P, e2, p2, map_zero]
end MiddleDegreeVanishing.SemilinearDifferentialSpan
namespace MiddleDegreeVanishing
namespace SemilinearDifferentialSpan
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.DifferentialTangentAction MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy MiddleDegreeVanishing.TangentVectorLieBase
  MiddleDegreeVanishing.FrobeniusTypeIsogeny
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {u w : W}
theorem lin_comp {X Y Z : AbelianSchemeWithAction₂ O κ g} {f : Hom X.X Y.X} {k : Hom Y.X Z.X} (hf : IsOrderLinearHom X.i Y.i f) (hk : IsOrderLinearHom Y.i Z.i k) :
    IsOrderLinearHom X.i Z.i (Hom.comp k f) := fun b => by
  rw [Hom.comp_assoc, hf b, ← Hom.comp_assoc, hk b, Hom.comp_assoc]
theorem eqv_next {X X'' Y Y'' Z : AbelianSchemeWithAction₂ O κ g} {φ f₀ : Hom X.X Y.X} {ψ fz : Hom X.X Z.X} {h : Hom Y.X Z.X}
    {F : Hom X.X X''.X} {FY : Hom Y.X Y''.X} {f'' : Hom X''.X Y''.X} {ι : Hom X.X X''.X} {b bz b₁ : O}
    (lψ : IsOrderLinearHom X.i Z.i ψ) (l₀ : IsOrderLinearHom X.i Y.i f₀) (lG : IsOrderLinearHom X.i Y''.i (Hom.comp FY f₀)) (hh : L.Eqv u h FY)
    (e₀ : Hom.comp φ (End.h (X.i b)) = L.l • f₀) (ez : Hom.comp ψ (End.h (X.i bz)) = L.l • fz)
    (ei : Hom.comp F (End.h (X.i b₁)) = L.l • ι) (hz : L.l • ψ = Hom.comp h φ)
    (hsq : Hom.comp FY f₀ = Hom.comp f'' F) (hb : L.IsUnitAtPlace₂ u b) (hbz : L.IsUnitAtPlace₂ u bz) (hb₁ : L.IsUnitAtPlace₂ u b₁) :
    L.Eqv u fz (Hom.comp f'' ι) := by
  have lp := l_pos L
  have a : L.Eqv u (L.l • fz) (Hom.comp h f₀) := by
    refine eqv_cancel L lp ?_
    have e2 : L.l • Hom.comp h f₀ = L.l • Hom.comp ψ (End.h (X.i b)) := by
      rw [← Hom.comp_nsmul, ← e₀, ← Hom.comp_assoc, ← hz, Hom.nsmul_comp]
    rw [← ez, e2]
    exact eqv_smul lp (eqv_trans (eqv_symm (eqv_unit L lψ hbz)) (eqv_unit L lψ hb))
  have d : L.Eqv u (Hom.comp FY f₀) (L.l • Hom.comp f'' ι) := by
    have e3 : L.l • Hom.comp f'' ι = Hom.comp (Hom.comp FY f₀) (End.h (X.i b₁)) := by
      rw [hsq, Hom.comp_assoc, ei, Hom.comp_nsmul]
    rw [e3]
    exact eqv_unit L lG hb₁
  exact eqv_cancel L lp (eqv_trans (eqv_trans a (eqv_pre l₀ hh)) d)
section
variable (hl : (L.l : κ) = 0) (K : LocalIsogenyCalculus₂)
include hl K
theorem pol_tw {n t : ℕ} {Y Y' : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ n Y Y') {c : Cl.Pic Y.X.A} (hp : IsPol Y c t) :
    IsPol Y' (Cl.pbc τ.gA c) t :=
  ((K.bc O W L g κ κ τ.σ).2 Y Y Y Y' Y' Y' τ.gA τ.gA τ.gA ⟨τ.bc, τ.lin⟩ ⟨τ.bc, τ.lin⟩ ⟨τ.bc, τ.lin⟩).1 c t hp
theorem phi_eqv {t : ℕ} {Y Z Y' : AbelianSchemeWithAction₂ O κ g} {c : Cl.Pic Y.X.A} {c' : Cl.Pic Z.X.A} (ht : ¬ L.l ∣ t)
    (pY : IsPol Y c t) (pZ : IsPol Z c' t) {h : Hom Y.X Z.X} (hP : L.IsPhi w c c' h) (τ : L.FrobeniusTwist₂ 2 Y Y') :
    L.Eqv (L.c w) h τ.F := by
  obtain ⟨a, b⟩ := hP.2 Y' τ
  obtain ⟨h', e⟩ := hP.1.qi
  have hT := (K.tw O W L g κ hl).2.2 2 Y Y' τ
  have m := (hT.2.2.2.1 c).1
  have p' := pol_tw L hl K τ pY
  exact ⟨((K.fw O W L g κ w 2 t Y Y' Z c _ c' τ.F h ht p' pZ).1 τ.V h' hT.1.1 hP.1.lin τ.VF e m hP.1.mult).1.1 b,
    ((K.fw O W L g κ w 2 t Y Z Y' c c' _ h τ.F ht pZ p').1 h' τ.V hP.1.lin hT.1.1 e τ.VF hP.1.mult m).1.1 a⟩
theorem noPt_both_places_of_superspecial (nc : NilCalc) {t : ℕ} {X : AbelianSchemeWithAction₂ O κ g} {c : Cl.Pic X.X.A} (ht : ¬ L.l ∣ t) (hr : L.HasHeightFourDimensionTwo X)
    (hp : IsPol X c t) (hs : L.SSp w X) : NoPt L w X ∧ NoPt L (L.c w) X ∧ L.SSp (L.c w) X := by
  have H := nc O W L g κ hl w X hr
  have H' := nc O W L g κ hl (L.c w) X hr
  have a := H.2.2.2.2.2.2.2 c t ht hp
  have b := H'.2.2.2.2.2.2.2 c t ht hp
  have hs' := a.1.1 hs
  refine ⟨a.2.1 (H'.2.2.2.1 hs'), b.2.1 ?_, hs'⟩
  rw [L.cc]
  exact H.2.2.2.1 hs
theorem line_ex {t : ℕ} {X Y : AbelianSchemeWithAction₂ O κ g} {c : Cl.Pic X.X.A} {c' : Cl.Pic Y.X.A} (ht : ¬ L.l ∣ t) (hr : L.HasHeightFourDimensionTwo X)
    (hp : IsPol X c t) (pY : IsPol Y c' t) {f : Hom X.X Y.X} (hy : L.IsHeckeTypeIsogeny w 1 c c' f) :
    ∃ (b : O) (f₀ : Hom X.X Y.X), L.IsUnitAtPlace₂ (L.c w) b ∧ Hom.comp f (End.h (X.i b)) = L.l • f₀ := by
  obtain ⟨b, f₀, hU, he⟩ := mul_dividesAt_of_ne_place K ht hp pY hy.toAtW hy.dv (L.c_ne w)
  refine ⟨b, f₀, hU, ?_⟩
  rw [he]; unfold SplitPlaceIdempotents₂.mul; rw [Hom.comp_nsmul_id, pow_one]
end
theorem pair_ne {V : Type} [AddCommGroup V] [Module κ V] {b : Fin 2 → V} (hb : LinearIndependent κ b) {q : ℕ} (hq : 0 < q)
    {s s' : κ} (h : s • b 0 + s' • b 1 ≠ 0) : s ^ q • b 0 + s' ^ q • b 1 ≠ 0 := fun e => by
  have H := Fintype.linearIndependent_iff.1 hb ![s ^ q, s' ^ q] (by simpa [Fin.sum_univ_two] using e)
  have a := pow_eq_zero_iff hq.ne' |>.1 (H 0)
  have c := pow_eq_zero_iff hq.ne' |>.1 (H 1)
  exact h (by rw [a, c]; simp)
theorem span_eq {V : Type} [AddCommGroup V] [Module κ V] [Module.Finite κ V] {S : Submodule κ V}
    (h : Module.finrank κ S = 1) {q : V} (hq : q ≠ 0) (hm : q ∈ S) : Submodule.span κ {q} = S :=
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hm)
    (by rw [h, finrank_span_singleton hq])
end SemilinearDifferentialSpan
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy MiddleDegreeVanishing.TangentVectorLieBase MiddleDegreeVanishing.SemilinearDifferentialSpan MiddleDegreeVanishing.FrobeniusTypeIsogeny
theorem lines_of_calculus (K : LocalIsogenyCalculus₂) (nc : NilCalc) : Lines := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w t X c d ht hr hp hs
  obtain ⟨nw, nu, hsu⟩ := noPt_both_places_of_superspecial L hl K nc ht hr hp hs
  have dvl : ∀ (y : Tgt X t) {b f₀}, L.IsHeckeTypeIsogeny w 1 c y.c y.f → L.IsUnitAtPlace₂ (L.c w) b →
      Hom.comp y.f (End.h (X.i b)) = L.l • f₀ → IsLinearWithQuasiInverse f₀ ∧ L.HasDegreeAtPlace (L.c w) f₀ 1 := fun y _ _ hy hU he =>
    div_l L K hr (quasiInverse_of_isogenyAtPlace hy.toAtW) hU he hy.dgc
  refine ⟨fun y hy => ?_, fun y y' ℓ₀ hy hy' h₁ h₂ => ?_, ?_⟩
  · obtain ⟨b, f₀, hU, he⟩ := line_ex L hl K ht hr hp y.pol hy
    obtain ⟨hq, hd⟩ := dvl y hy hU he
    refine ⟨_, ⟨b, f₀, hU, he, rfl⟩, finrank_one L hl K hr d nu hq hd, inf_le_left, ?_⟩
    rintro _ ⟨b', f₁, hU', he', rfl⟩
    have hq₁ := (dvl y hy hU' he').1
    have hf := (quasiInverse_of_isogenyAtPlace hy.toAtW).1
    refine tangentKernel_eq_of_eqv L hl d hq₁.1 hq.1 (eqv_cancel L (l_pos L) ?_)
    rw [← he, ← he']
    exact eqv_trans (eqv_symm (eqv_unit L hf hU')) (eqv_unit L hf hU)
  · obtain ⟨b, f₀, hU, he, rfl⟩ := h₁
    obtain ⟨b', f₀', hU', he', e⟩ := h₂
    obtain ⟨hq, hd⟩ := dvl y hy hU he
    obtain ⟨hq', hd'⟩ := dvl y' hy' hU' he'
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (tan_ne L hl K d nu hd one_pos)
    have E := eq_of_tan L hl K d hq hq' hd hd' hv0 hv (e ▸ hv)
    have E' : L.Eqv (L.c w) y.f y'.f := by
      refine eqv_trans (eqv_unit L (quasiInverse_of_isogenyAtPlace hy.toAtW).1 hU) (eqv_trans ?_ (eqv_symm (eqv_unit L (quasiInverse_of_isogenyAtPlace hy'.toAtW).1 hU')))
      rw [he, he']
      exact eqv_smul (l_pos L) E
    exact (K.fw O W L g κ w 1 t X y.Y y'.Y c y.c y'.c y.f y'.f ht y.pol y'.pol).2 hy.toAtW hy'.toAtW (Or.inr E')
  · obtain ⟨X'', τ, ι, b₁, b, hU₁, hi, hι, h0, hLI, hsp, hΦ⟩ := phi_basis L hl K langSemilinearFixedBasis_holds₂ hr hsu d
    refine ⟨b, hLI, hsp, fun y z h s s' hy hz hP hlz hline => ?_⟩
    obtain ⟨bb, f₀, hU, he, hℓ⟩ := hline
    obtain ⟨bz, fz, hUz, hez⟩ := line_ex L hl K ht hr hp z.pol hz
    obtain ⟨hq, hd⟩ := dvl y hy hU he
    obtain ⟨hqz, hdz⟩ := dvl z hz hUz hez
    refine ⟨bz, fz, hUz, hez, ?_⟩
    obtain ⟨Y'', ⟨τY⟩⟩ := FrobeniusTypeIsogeny.tw_ex K.tw hl 2 y.Y
    obtain ⟨f'', hm⟩ := ex_up L K hl τ τY f₀
    have hp0 : s • b 0 + s' • b 1 ∈ L.TangentKernelAtPlace₂ (L.c w) X d f₀ := hℓ ▸ Submodule.mem_span_singleton_self _
    have hne : s • b 0 + s' • b 1 ≠ 0 := fun e0 => by
      rw [e0, Submodule.span_zero_singleton] at hℓ
      exact tan_ne L hl K d nu hd one_pos hℓ.symm
    have hq' := hΦ s s' y.Y Y'' τY f₀ f'' hm hp0
    have hF := isLinearWithQuasiInverse_frobenius L K hl τ
    have hFY := isLinearWithQuasiInverse_frobenius L K hl τY
    have hsq := sq_F L K hl hm
    have hq'' := (degreeAt_twist₂ L K (L.c w) τ τY hm hq hd).1
    have E := eqv_next L (quasiInverse_of_isogenyAtPlace hz.toAtW).1 hq.1 (lin_comp hq.1 hFY.1) (phi_eqv L hl K ht y.pol z.pol hP τY) he hez hi
      hlz hsq hU hUz hU₁
    have e1 := tangentKernel_eq_of_eqv L hl d hqz.1 (lin_comp hι.1 hq''.1) E
    exact span_eq (finrank_one L hl K hr d nu hqz hdz) (pair_ne hLI (pow_pos (l_pos L) 2) hne) (e1 ▸ hq')
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
namespace StableLineStep
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.DifferentialTangentAction MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy MiddleDegreeVanishing.TangentVectorLieBase
  MiddleDegreeVanishing.SemilinearDifferentialSpan MiddleDegreeVanishing.FrobeniusTypeIsogeny
def Stab {κ V : Type} [Field κ] [AddCommGroup V] [Module κ V] (q : ℕ) (b : Fin 2 → V) (ℓ : Submodule κ V) : Prop :=
  ∃ s s' : κ, s • b 0 + s' • b 1 ≠ 0 ∧ ℓ = Submodule.span κ {s • b 0 + s' • b 1} ∧ s ^ q • b 0 + s' ^ q • b 1 ∈ ℓ
theorem stab_fin {κ V : Type} [Field κ] [AddCommGroup V] [Module κ V] {q : ℕ} (hq : 2 ≤ q) {b : Fin 2 → V}
    (hb : LinearIndependent κ b) : {ℓ : Submodule κ V | Stab q b ℓ}.Finite := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have h0 : (Polynomial.X ^ (n + 1) - Polynomial.X : Polynomial κ) ≠ 0 :=
    (Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 < n + 1))).ne_zero
  have hfin : {t : κ | t ^ (n + 1) = t}.Finite := by
    refine (Polynomial.roots (Polynomial.X ^ (n + 1) - Polynomial.X : Polynomial κ)).toFinset.finite_toSet.subset
      fun t ht => ?_
    have ht' : t ^ (n + 1) = t := ht
    simp [Polynomial.mem_roots h0, ht']
  refine (((Set.finite_singleton (Submodule.span κ {b 1})).union
    (hfin.image fun t => Submodule.span κ {b 0 + t • b 1}))).subset ?_
  rintro ℓ ⟨s, s', hne, rfl, hm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  have H := Fintype.linearIndependent_iff.1 hb ![c * s - s ^ (n + 1), c * s' - s' ^ (n + 1)] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul, mul_smul]
    rw [smul_add] at hc
    rw [sub_add_sub_comm, hc, sub_self])
  have e0 : c * s = s ^ (n + 1) := sub_eq_zero.1 (H 0)
  have e1 : c * s' = s' ^ (n + 1) := sub_eq_zero.1 (H 1)
  by_cases hs : s = 0
  · left
    have hs' : s' ≠ 0 := fun h => hne (by rw [hs, h]; simp)
    simp only [hs, zero_smul, zero_add]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs') _
  · right
    refine ⟨s' / s, ?_, ?_⟩
    · have hc0 : c ≠ 0 := fun h => hs (by
        rw [h, zero_mul] at e0; exact pow_eq_zero_iff (by omega) |>.1 e0.symm)
      show (s' / s) ^ (n + 1) = s' / s
      rw [div_pow, ← e0, ← e1, mul_div_mul_left _ _ hc0]
    · have : s • b 0 + s' • b 1 = s • (b 0 + (s' / s) • b 1) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hs]
      simp only [this]
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs) _).symm
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W}
def KerSet (w : W) (d : ℕ) (X : AbelianSchemeWithAction₂ O κ g) : Set (PointSubfunctor₂ X.X) :=
  {S | ∃ (Y : AbelianSchemeWithAction₂ O κ g) (f : Hom X.X Y.X), IsLinearWithQuasiInverse f ∧ L.HasDegreeAtPlace w f d ∧ L.SSp w Y ∧ S = L.KernelAtPlace₂ w f}
def preAt (w : W) {X Z : AbelianSchemeWithAction₂ O κ g} (π : Hom X.X Z.X) (S' : PointSubfunctor₂ Z.X) : PointSubfunctor₂ X.X :=
  fun _ _ _ x => S' _ (Hom.app π _ x) ∧ L.IsPrimaryPoint₂ X w x
theorem kernelAt_comp {X Z Y : AbelianSchemeWithAction₂ O κ g} {π : Hom X.X Z.X} (hπ : IsOrderLinearHom X.i Z.i π) (ρ : Hom Z.X Y.X) :
    L.KernelAtPlace₂ w (Hom.comp ρ π) = preAt L w π (L.KernelAtPlace₂ w ρ) := by
  funext T _ _ x
  refine propext ⟨fun ⟨h, p⟩ => ⟨⟨by rwa [Hom.comp_app] at h, primary_app_of_primary L hπ p⟩, p⟩, fun ⟨⟨h, _⟩, p⟩ => ⟨?_, p⟩⟩
  rwa [Hom.comp_app]
theorem kernelAt_eq_of_eqv {X Y₁ Y₂ : AbelianSchemeWithAction₂ O κ g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : IsOrderLinearHom X.i Y₁.i f₁)
    (h₂ : IsOrderLinearHom X.i Y₂.i f₂) (h : L.Eqv w f₁ f₂) : L.KernelAtPlace₂ w f₁ = L.KernelAtPlace₂ w f₂ := by
  funext T _ _ x
  exact propext ⟨kernelAt_le_of_dividesAt₂ L h₂ h.1 T x, kernelAt_le_of_dividesAt₂ L h₁ h.2 T x⟩
theorem kernelAt_mem_preAt_image_kerSet (K : LocalIsogenyCalculus₂) {X Z Y : AbelianSchemeWithAction₂ O κ g} {π : Hom X.X Z.X} (hπ : IsLinearWithQuasiInverse π) {e d : ℕ} (he : L.HasDegreeAtPlace w π e) {f : Hom X.X Y.X}
    (hf : IsLinearWithQuasiInverse f) (hd : L.HasDegreeAtPlace w f d) (hv : L.DividesAtPlace₂ w π f) (hY : L.SSp w Y) :
    e ≤ d ∧ L.KernelAtPlace₂ w f ∈ preAt L w π '' KerSet L w (d - e) Z := by
  obtain ⟨b, ρ, hU, h⟩ := hv
  have hb := q_act X (ne_zero_of_unitAt₂ L w hU)
  have hρ : IsLinearWithQuasiInverse ρ := q_cancel hπ (h ▸ q_comp hb hf)
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K w ρ hρ
  have hs := degreeAt_add_eq_of_comm_square L K w hb hf hπ hρ h (degreeAt_unit_action_zero L K w hU) hd he ha
  have hs' : a = d - e := by omega
  refine ⟨by omega, L.KernelAtPlace₂ w ρ, ⟨Y, ρ, hρ, hs' ▸ ha, hY, rfl⟩, ?_⟩
  rw [← kernelAt_comp L hπ.1, ← h]
  exact (kernelAt_eq_of_eqv L hf.1 (q_comp hb hf).1 (eqv_unit L hf.1 hU)).symm
variable (hl : (L.l : κ) = 0)
include hl
theorem dep_one {V : Type} [AddCommGroup V] [Module κ V] [Module.Finite κ V] {S : Submodule κ V}
    (h : Module.finrank κ S = 1) {v v' : V} (hv : v ∈ S) (hv' : v' ∈ S) : ¬ LinearIndependent κ ![v, v'] := fun hI => by
  have h1 := finrank_span_eq_card hI
  have h2 := Submodule.finrank_mono (s := Submodule.span κ (Set.range ![v, v'])) (t := S) (Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hv
    · exact hv'))
  rw [h1, h] at h2
  simp at h2
theorem line_step (K : LocalIsogenyCalculus₂) {X X₁ Y : AbelianSchemeWithAction₂ O κ g} (hr : L.HasHeightFourDimensionTwo X) (hn : NoPt L w X) (d : X.X.Lie) (τ₁ : L.FrobeniusTwist₂ 1 X X₁)
    {f : Hom X.X Y.X} (hf : IsLinearWithQuasiInverse f) {e : ℕ} (he : L.HasDegreeAtPlace w f e) (h1 : Module.finrank κ (L.TangentKernelAtPlace₂ w X d f) = 1) :
    ∃ (Z : AbelianSchemeWithAction₂ O κ g) (π : Hom X.X Z.X), IsLinearWithQuasiInverse π ∧ L.HasDegreeAtPlace w π 1 ∧ L.DividesAtPlace₂ w π f ∧ L.TangentKernelAtPlace₂ w X d π = L.TangentKernelAtPlace₂ w X d f := by
  obtain ⟨n', -, ho⟩ := (K.fs κ g X.X d (L.KernelAtPlace₂ w f) (L.l ^ e) he).1 g X₁.X τ₁.F
  have lF := (isLinearWithQuasiInverse_frobenius L K hl τ₁).1
  have kill : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), ((L.KernelAtPlace₂ w f).ker τ₁.F) T x → (L.l ^ 1) • x = 0 :=
    fun T _ _ x hx => by
      have e0 : Hom.comp τ₁.V τ₁.F = L.l ^ 1 • Hom.id X.X := τ₁.VF
      rw [← app_nsmul_id₂, ← e0, Hom.comp_app, hx.2, map_zero]
  have hg : ((L.KernelAtPlace₂ w f).ker τ₁.F).IsGrp := fun T _ _ => ⟨⟨(isGrp_kernelAt_hom L f T).1, map_zero _⟩, fun x y hx hy =>
    ⟨(isGrp_kernelAt_hom L f T).2 x y hx.1 hy.1, by rw [map_sub, hx.2, hy.2, sub_zero]⟩⟩
  have lp : 0 < L.l ^ 1 := pow_pos L.prime.pos 1
  obtain ⟨Z, π, π', lin, e', ker⟩ := K.qt O g κ X _ n' (L.l ^ 1) hg ho lp fun T _ _ x hx => ⟨kill T x hx, fun b =>
    ⟨⟨by rw [IsogenyPointLifting.isOrderLinearHom_app hf.1, hx.1.1]; exact map_zero _, primary_action_stable L hx.1.2 b⟩,
      by rw [IsogenyPointLifting.isOrderLinearHom_app lF, hx.2]; exact map_zero _⟩⟩
  have hπ : IsLinearWithQuasiInverse π := ⟨lin, π', _, lp, e'⟩
  have kπ : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), L.KernelAtPlace₂ w π T x ↔ ((L.KernelAtPlace₂ w f).ker τ₁.F) T x :=
    fun T _ _ x => ⟨fun h => (ker T x).1 h.1, fun h => ⟨(ker T x).2 h, h.1.2⟩⟩
  have hv : L.DividesAtPlace₂ w π f := dividesAt_of_kernelAt_le₂ L hπ fun T _ _ x hx => ((kπ T x).1 hx).1
  have hT : L.TangentKernelAtPlace₂ w X d π = L.TangentKernelAtPlace₂ w X d f := by
    refine le_antisymm (tangentKernel_le_of_dividesAt L hl d hf.1 hv) fun v hv' => ?_
    have hF := ((K.dz O W L g κ hl w X X₁ τ₁ d).2.1 X₁ τ₁.F lF).2.1 (dividesAt_refl₂ L w _)
    have hvF : v ∈ L.TangentKernelAtPlace₂ w X d τ₁.F := hF ▸ hv'.1
    rw [mem_tangentKernel_iff_tanIn L hl] at hv' hvF ⊢
    exact fun h => (kπ _ _).2 ⟨hv' h, (hvF h).1⟩
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K w π hπ
  have h2 : a ≤ 1 := by
    have H := ((K.fs κ g X.X d (L.KernelAtPlace₂ w π) (L.l ^ a) ha).2.2.2.2.1 (isGrp_kernelAt_hom L π κ).1 fun x hx => hn x hx.2).2 L.l 1 τ₁.σ X₁.X
      τ₁.gA τ₁.F L.prime hl τ₁.hσ τ₁.bc τ₁.frob
    have H' := H.2 (fun v v' a₁ a₂ => dep_one L hl h1 (hT ▸ (mem_tangentKernel_iff_tanIn L hl X d π w v).2 a₁) (hT ▸ (mem_tangentKernel_iff_tanIn L hl X d π w v').2 a₂))
      fun T _ _ x hx => ⟨hx, ((kπ T x).1 hx).2⟩
    exact (Nat.pow_le_pow_iff_right L.prime.one_lt).1 H'
  have h3 : a ≠ 0 := by
    rintro rfl
    have h0 : L.TangentKernelAtPlace₂ w X d f ≠ ⊥ := fun hb => by
      rw [hb] at h1; simp at h1
    obtain ⟨v, hv₁, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨d'⟩ := lie_ex Z.X
    obtain ⟨D, hD⟩ := exists_isDifferential₃ d d' π
    obtain ⟨m1, m2⟩ := (mem_tangentKernel_iff₂ L d' hD v).1 (hT ▸ hv₁)
    exact hv₀ (dif_inj L hl K hD hπ ha m1 m2)
  obtain rfl : a = 1 := by omega
  exact ⟨Z, π, hπ, ha, hv, hT⟩
end StableLineStep
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
namespace SuperspecialStableLine
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.DifferentialTangentAction MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy MiddleDegreeVanishing.TangentVectorLieBase
  MiddleDegreeVanishing.SemilinearDifferentialSpan MiddleDegreeVanishing.StableLineStep MiddleDegreeVanishing.FrobeniusTypeIsogeny
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W}
structure PhiData {X X'' : AbelianSchemeWithAction₂ O κ g} (w : W) (d : X.X.Lie) (τ : L.FrobeniusTwist₂ 2 X X'') (ι : Hom X.X X''.X) (b₁ : O) (b : Fin 2 → d.V) : Prop where
  un : L.IsUnitAtPlace₂ w b₁
  ei : Hom.comp τ.F (End.h (X.i b₁)) = L.l • ι
  qi : IsLinearWithQuasiInverse ι
  h0 : L.HasDegreeAtPlace w ι 0
  li : LinearIndependent κ b
  sp : Submodule.span κ (Set.range b) = L.LieAtPlace w X d
  ph : ∀ (s s' : κ) (A A'' : AbelianSchemeWithAction₂ O κ g) (τA : L.FrobeniusTwist₂ 2 A A'') (f : Hom X.X A.X) (f'' : Hom X''.X A''.X),
    τ.Map τA f f'' → s • b 0 + s' • b 1 ∈ L.TangentKernelAtPlace₂ w X d f →
    s ^ L.l ^ 2 • b 0 + s' ^ L.l ^ 2 • b 1 ∈ L.TangentKernelAtPlace₂ w X d (Hom.comp f'' ι)
variable (hl : (L.l : κ) = 0) (K : LocalIsogenyCalculus₂)
include hl K
variable {X X'' Y Y'' Z : AbelianSchemeWithAction₂ O κ g} {d : X.X.Lie} {τ : L.FrobeniusTwist₂ 2 X X''} {ι : Hom X.X X''.X} {b₁ : O} {b : Fin 2 → d.V}
theorem eqv_stable (P : PhiData L w d τ ι b₁ b) (hr : L.HasHeightFourDimensionTwo X) (τY : L.FrobeniusTwist₂ 2 Y Y'') {f : Hom X.X Y.X} (hf : IsLinearWithQuasiInverse f)
    {f'' : Hom X''.X Y''.X} (hm : τ.Map τY f f'') (hs : L.DividesAtPlace₂ w (L.mul Y 1) τY.F) : L.Eqv w f (Hom.comp f'' ι) := by
  obtain ⟨c₁, ιY, hU, he⟩ := hs
  have hR := (rankCalculus_of_localIsogenyCalculus K) O W L g κ hl
  have hrY : L.HasHeightFourDimensionTwo Y := ((hR X).2 hr).1 Y f hf
  have hFY := isLinearWithQuasiInverse_frobenius L K hl τY
  have he' : Hom.comp τY.F (End.h (Y.i c₁)) = L.l • ιY := by
    rw [he]; unfold SplitPlaceIdempotents₂.mul; rw [Hom.comp_nsmul_id, pow_one]
  obtain ⟨hι, h0⟩ := div_l L K hrY hFY hU he' (e := 0) (((hR Y).2 hrY).2.2 w 2 Y'' τY).1
  have lp := l_pos L
  have hA : L.Eqv w τY.F (L.l • ιY) := he' ▸ eqv_unit L hFY.1 hU
  have hB : L.Eqv w (Hom.comp τY.F f) (L.l • Hom.comp ιY f) := by
    rw [← Hom.nsmul_comp]; exact eqv_pre hf.1 hA
  have hC : L.Eqv w f (Hom.comp ιY f) := by
    refine ⟨dividesAt_comp_self f ιY, ?_⟩
    have := dividesAt_comp_right₂ L hf.1 (dividesAt_id_of_degreeAt_zero L K w hι h0)
    rwa [Hom.id_comp] at this
  have lG := lin_comp hf.1 hFY.1
  have e3 : L.l • Hom.comp f'' ι = Hom.comp (Hom.comp τY.F f) (End.h (X.i b₁)) := by
    rw [sq_F L K hl hm, Hom.comp_assoc, P.ei, Hom.comp_nsmul]
  refine eqv_cancel L lp (eqv_trans (eqv_smul lp hC) (eqv_trans (eqv_symm hB) ?_))
  rw [e3]
  exact eqv_unit L lG P.un
theorem tan_stab (P : PhiData L w d τ ι b₁ b) (hr : L.HasHeightFourDimensionTwo X) (hn : NoPt L w X) {f : Hom X.X Y.X} (hf : IsLinearWithQuasiInverse f) {e : ℕ}
    (he : L.HasDegreeAtPlace w f e) (h0 : 0 < e) (hY : L.SSp w Y) (hT : L.TangentKernelAtPlace₂ w X d f ≠ L.LieAtPlace w X d) :
    Module.finrank κ (L.TangentKernelAtPlace₂ w X d f) = 1 ∧ Stab (L.l ^ 2) b (L.TangentKernelAtPlace₂ w X d f) := by
  have hb := tan_ne L hl K d hn he h0
  have h1 : Module.finrank κ (L.TangentKernelAtPlace₂ w X d f) = 1 := by
    have h2 := finrank_lieAtPlace_eq_two L hl K hr d w
    have hle : L.TangentKernelAtPlace₂ w X d f ≤ L.LieAtPlace w X d := inf_le_left
    have h3 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hT)
    have h4 : Module.finrank κ (L.TangentKernelAtPlace₂ w X d f) ≠ 0 := fun h => hb (Submodule.finrank_eq_zero.1 h)
    omega
  refine ⟨h1, ?_⟩
  obtain ⟨Y', τY, hs⟩ := hY
  obtain ⟨f'', hm⟩ := ex_up L K hl τ τY f
  have E := eqv_stable L hl K P hr τY hf hm hs
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hpL : p ∈ Submodule.span κ (Set.range b) := P.sp ▸ (inf_le_left : L.TangentKernelAtPlace₂ w X d f ≤ _) hp
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 hpL
  rw [Fin.sum_univ_two] at hp hp0
  have hq := degreeAt_twist₂ L K w τ τY hm hf he
  refine ⟨c 0, c 1, hp0, (span_eq h1 hp0 hp).symm, ?_⟩
  rw [tangentKernel_eq_of_eqv L hl d hf.1 (lin_comp P.qi.1 hq.1.1) E]
  exact P.ph _ _ Y Y' τY f f'' hm hp
theorem superspecial_quotient_of_stable_tangent_line (P : PhiData L w d τ ι b₁ b) (hn : NoPt L w X) {π : Hom X.X Z.X} (hπ : IsLinearWithQuasiInverse π) (h1 : L.HasDegreeAtPlace w π 1)
    (hS : Stab (L.l ^ 2) b (L.TangentKernelAtPlace₂ w X d π)) : L.SSp w Z := by
  obtain ⟨s, s', hne, hℓ, hQ⟩ := hS
  obtain ⟨Z', ⟨τZ⟩⟩ := FrobeniusTypeIsogeny.tw_ex K.tw hl 2 Z
  obtain ⟨π'', hm⟩ := ex_up L K hl τ τZ π
  obtain ⟨hq'', hd''⟩ := degreeAt_twist₂ L K w τ τZ hm hπ h1
  have hQ' := P.ph s s' Z Z' τZ π π'' hm (hℓ ▸ Submodule.mem_span_singleton_self _)
  have hne' := pair_ne P.li (pow_pos (l_pos L) 2) hne
  have E := eq_of_tan L hl K d hπ (q_comp P.qi hq'') h1 (degreeAt_comp_field L K w P.qi hq'' P.h0 hd'') hne' hQ hQ'
  have hF := isLinearWithQuasiInverse_frobenius L K hl τ
  have lG := lin_comp hF.1 hq''.1
  refine ⟨Z', τZ, (dividesAt_comp_right_iff₂ L hπ).1 ?_⟩
  rw [sq_F L K hl hm]
  show L.DividesAtPlace₂ w (Hom.comp (L.l ^ 1 • Hom.id Z.X) π) _
  rw [Hom.nsmul_id_comp, pow_one]
  have A := (dividesAt_nsmul_iff₂ L (l_pos L)).2 E.1
  have e3 : L.l • Hom.comp π'' ι = Hom.comp (Hom.comp π'' τ.F) (End.h (X.i b₁)) := by
    rw [Hom.comp_assoc, P.ei, Hom.comp_nsmul]
  rw [e3] at A
  exact dividesAt_trans₃ L A (eqv_unit L lG P.un).2
theorem finiteness_statement (nc : NilCalc) (w : W) (d : ℕ) : ∀ X : AbelianSchemeWithAction₂ O κ g, L.HasHeightFourDimensionTwo X → L.SSp w X → NoPt L w X → (KerSet L w d X).Finite := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro X hr hs hn
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (Set.finite_singleton (L.KernelAtPlace₂ w (Hom.id X.X))).subset ?_
    rintro _ ⟨Y, f, hf, hdf, -, rfl⟩
    exact kernelAt_eq_of_eqv L hf.1 (lin_id X) ⟨dividesAt_id_of_degreeAt_zero L K w hf hdf, id_dividesAt f⟩
  obtain ⟨dd⟩ := lie_ex X.X
  obtain ⟨X₁, ⟨τ₁⟩⟩ := FrobeniusTypeIsogeny.tw_ex K.tw hl 1 X
  obtain ⟨X'', τ, ι, b₁, b, a1, a2, a3, a4, a5, a6, a7⟩ := phi_basis L hl K langSemilinearFixedBasis_holds₂ hr hs dd
  have P : PhiData L w dd τ ι b₁ b := ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have hF := isLinearWithQuasiInverse_frobenius L K hl τ₁
  have hR := ((rankCalculus_of_localIsogenyCalculus K) O W L g κ hl X).2 hr
  obtain ⟨d₁⟩ := lie_ex X₁.X
  have hA : (preAt L w τ₁.F '' KerSet L w (d - 2) X₁).Finite := (ih (d - 2) (by omega) X₁ (hR.1 X₁ τ₁.F hF)
    ((((nc O W L g κ hl w X hr).2.1 X₁ τ₁ d₁).2.2.1).1 hs) (noPt_of_isQ L K hn hF)).image _
  let Cov : Submodule κ dd.V → Set (PointSubfunctor₂ X.X) := fun ℓ => {S | ∃ (Y : AbelianSchemeWithAction₂ O κ g) (f : Hom X.X Y.X), IsLinearWithQuasiInverse f ∧ L.HasDegreeAtPlace w f d ∧
    L.SSp w Y ∧ S = L.KernelAtPlace₂ w f ∧ L.TangentKernelAtPlace₂ w X dd f = ℓ ∧ Module.finrank κ ℓ = 1}
  have hC : ∀ ℓ ∈ {ℓ | Stab (L.l ^ 2) b ℓ}, (Cov ℓ).Finite := by
    intro ℓ hℓ
    by_cases he : (Cov ℓ).Nonempty
    · obtain ⟨_, Y₁, f₁, q₁, g₁, y₁, -, rfl, h₁⟩ := he
      obtain ⟨Z, π, hπ, hπ1, hv, hT⟩ := line_step L hl K hr hn dd τ₁ q₁ g₁ h₁
      have sZ := superspecial_quotient_of_stable_tangent_line L hl K P hn hπ hπ1 (hT ▸ hℓ)
      refine ((ih (d - 1) (by omega) Z (hR.1 Z π hπ) sZ (noPt_of_isQ L K hn hπ)).image (preAt L w π)).subset ?_
      rintro _ ⟨Y, f, q, dg, y, rfl, t, h1⟩
      obtain ⟨Z', π', hπ', hπ1', hv', hT'⟩ := line_step L hl K hr hn dd τ₁ q dg (t ▸ h₁)
      have h0 : L.TangentKernelAtPlace₂ w X dd π ≠ ⊥ := tan_ne L hl K dd hn hπ1 one_pos
      obtain ⟨v, hv₁, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      have hv₂ : v ∈ L.TangentKernelAtPlace₂ w X dd π' := by rw [hT', t, ← hT]; exact hv₁
      have E := eq_of_tan L hl K dd hπ hπ' hπ1 hπ1' hv₀ hv₁ hv₂
      exact (kernelAt_mem_preAt_image_kerSet L K hπ hπ1 q dg (dividesAt_trans₃ L E.1 hv') y).2
    · rw [Set.not_nonempty_iff_eq_empty] at he
      rw [he]; exact Set.finite_empty
  have hq : 2 ≤ L.l ^ 2 := le_trans L.prime.two_le (Nat.le_self_pow two_ne_zero _)
  refine (hA.union ((stab_fin hq P.li).biUnion hC)).subset ?_
  rintro _ ⟨Y, f, q, dg, y, rfl⟩
  by_cases hT : L.TangentKernelAtPlace₂ w X dd f = L.LieAtPlace w X dd
  · left
    exact (kernelAt_mem_preAt_image_kerSet L K hF ((hr w).2 X₁ τ₁) q dg (((K.dz O W L g κ hl w X X₁ τ₁ dd).2.1 Y f q.1).2.2 hT) y).2
  · right
    obtain ⟨h1, st⟩ := tan_stab L hl K P hr hn q dg hd y hT
    exact Set.mem_biUnion st ⟨Y, f, q, dg, y, rfl, rfl, h1⟩
end SuperspecialStableLine
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy MiddleDegreeVanishing.SemilinearDifferentialSpan MiddleDegreeVanishing.StableLineStep MiddleDegreeVanishing.SuperspecialStableLine
theorem superspecialFinite_of_calculus (K : LocalIsogenyCalculus₂) (nc : NilCalc) : SuperspecialFinite := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w r t X c ht hr hp hs
  classical
  obtain ⟨nw, -, -⟩ := noPt_both_places_of_superspecial L hl K nc ht hr hp hs
  let A : Set (PointSubfunctor₂ X.X) := ⋃ d ∈ Set.Iic (8 * r), KerSet L w d X
  have hfin : A.Finite := (Set.finite_Iic _).biUnion fun d _ => finiteness_statement L hl K nc w d X hr hs nw
  have mem : ∀ y : Tgt X t, L.AtW w r c y.c y.f → L.SSp w y.Y → L.KernelAtPlace₂ w y.f ∈ A := fun y a s => by
    have hq := quasiInverse_of_isogenyAtPlace a
    obtain ⟨f', e⟩ := a.qi
    have hq' : IsLinearWithQuasiInverse f' := q_cancel hq (e ▸ q_mul L X _)
    obtain ⟨d, hd⟩ := exists_degreeAt_field L K w y.f hq
    obtain ⟨d', hd'⟩ := exists_degreeAt_field L K w f' hq'
    have h1 := degreeAt_comp_field L K w hq hq' hd hd'
    rw [e] at h1
    have h2 := degreeAt_unique_field L K w (q_mul L X _) h1 (degreeAt_mul_eq_four_mul L K w X (hr w).1 (2 * r))
    exact Set.mem_biUnion (show d ∈ Set.Iic (8 * r) by simp only [Set.mem_Iic]; omega) ⟨y.Y, y.f, hq, hd, s, rfl⟩
  have : Finite A := hfin
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨Option (Fin n), inferInstance, fun y => if h : L.KernelAtPlace₂ w y.f ∈ A then some (e ⟨_, h⟩) else none,
    fun y y' ⟨a, s⟩ ⟨a', s'⟩ he => ?_⟩
  simp only [dif_pos (mem y a s), dif_pos (mem y' a' s'), Option.some.injEq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at he
  have E : L.Eqv w y.f y'.f := ⟨dividesAt_of_kernelAt_le₂ L (quasiInverse_of_isogenyAtPlace a) fun T _ _ x hx => he ▸ hx, dividesAt_of_kernelAt_le₂ L (quasiInverse_of_isogenyAtPlace a') fun T _ _ x hx => he ▸ hx⟩
  exact (K.fw O W L g κ w r t X y.Y y'.Y c y.c y'.c y.f y'.f ht y.pol y'.pol).2 a a' (Or.inl E)
end MiddleDegreeVanishing
end
end
