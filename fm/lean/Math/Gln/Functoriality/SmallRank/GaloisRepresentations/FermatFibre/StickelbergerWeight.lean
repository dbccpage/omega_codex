import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.EmbeddingExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.RankTwoFibres
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.D.w
open DworkFamily
variable {N : ℕ}

def wb (N : ℕ) (x : ZMod N) : ℤ := if N ≤ 2 * x.val then 1 else 0

theorem wb_eq_zero_or_eq_one (x : ZMod N) : wb N x = 0 ∨ wb N x = 1 := by
  unfold wb; split_ifs <;> simp

theorem odd_of_Pr (h : RankTwoDworkParameters N) : Odd N := h.1.odd

theorem neZ (h : RankTwoDworkParameters N) : NeZero N := ⟨by have := h.2; omega⟩

theorem u_neg (h : RankTwoDworkParameters N) : ((N - 1 : ℕ) : ZMod N) = -1 := by
  have : 1 ≤ N := by have := h.2; omega
  rw [Nat.cast_sub this]; simp

theorem inA_iff_eq_one_or_neg_one (h : RankTwoDworkParameters N) {a : ZMod N} : MemPowersMod N 2 (N - 1) a ↔ a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [u_neg h]
    interval_cases j <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by rw [u_neg h]; simp⟩

theorem one_ne_neg (h : RankTwoDworkParameters N) : (1 : ZMod N) ≠ -1 := fun e => by
  have : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination e
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd two_pos this
  have := h.2
  omega

theorem one_ne_zero' (h : RankTwoDworkParameters N) : (1 : ZMod N) ≠ 0 := fun e => by
  have : ((1 : ℕ) : ZMod N) = 0 := by simpa using e
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this
  have := h.2
  omega

theorem lab_eq_ite (h : RankTwoDworkParameters N) (k : ZMod N) :
    lab N 2 (N - 1) k = if k = 0 ∨ k = 1 ∨ k = -1 then 0 else k := by
  simp only [lab, inA_iff_eq_one_or_neg_one h]

theorem zmod_val_add_self [NeZero N] (a : ZMod N) :
    ((a + a).val : ℤ) = 2 * a.val - N * (if N ≤ 2 * a.val then 1 else 0) := by
  have ha := ZMod.val_lt a
  rw [ZMod.val_add]
  split_ifs with h
  · have : (a.val + a.val) % N = a.val + a.val - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sum_fin' [NeZero N] (F : ZMod N → ℤ) : ∑ k : Fin N, F (k.val : ZMod N) = ∑ y : ZMod N, F y := by
  have bij : Function.Bijective (fun k : Fin N => (k.val : ZMod N)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, by simp [ZMod.card]⟩
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  exact Function.Bijective.sum_comp bij F

theorem sum_vals [NeZero N] : 2 * ∑ y : ZMod N, (y.val : ℤ) = N * (N - 1) := by
  rw [← sum_fin' fun y => (y.val : ℤ)]
  have e : ∀ k : Fin N, (((k.val : ZMod N)).val : ℤ) = (k.val : ℤ) := fun k => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.2]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) N, ← Nat.cast_sum]
  have := Finset.sum_range_id_mul_two N
  have h1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  have t : ((∑ i ∈ Finset.range (1 + d), i) * 2 : ℕ) = (1 + d) * d := by simpa using this
  have t' : ((∑ i ∈ Finset.range (1 + d), i : ℕ) : ℤ) * 2 = (1 + d) * d := by exact_mod_cast t
  push_cast at t' ⊢
  linarith

abbrev aa (N : ℕ) (b : ZMod N) : Fin N → ZMod N := CyclotomicEmbeddingExponent.aa N 2 (N - 1) b

theorem wt_eq (h : RankTwoDworkParameters N) {t b : ZMod N} (ht : IsUnit t) (hb : b = 1 ∨ b = -1) :
    Z.wt N N (aa N b) t = (((N - 3) / 2 : ℕ) : ℤ) + wb N (t * b) := by
  have := neZ h
  have n1 := one_ne_neg h
  have n0 := one_ne_zero' h
  set x := t * b with hx
  have b2 : b * b = 1 := by rcases hb with rfl | rfl <;> simp
  have b0 : b ≠ 0 := by rcases hb with rfl | rfl <;> [exact n0; exact neg_ne_zero.2 n0]
  have bn : b ≠ -b := by rcases hb with rfl | rfl <;> [exact n1; exact fun e => n1 (by simpa using e.symm)]
  set G : ZMod N → ℤ := fun y => ((t * (y + b)).val : ℤ) with hG
  have tot : 2 * ∑ y : ZMod N, G y = N * (N - 1) := by
    rw [← sum_vals]
    congr 1
    obtain ⟨u, rfl⟩ := ht
    have bj : Function.Bijective fun y : ZMod N => (u : ZMod N) * (y + b) :=
      ⟨fun p q e => by
        have := congrArg (fun y => (↑u⁻¹ : ZMod N) * y) e
        simpa using this, fun y => ⟨(↑u⁻¹ : ZMod N) * y - b, by simp⟩⟩
    exact bj.sum_comp fun y => (y.val : ℤ)
  have e1 : ∑ k : Fin N, ((t * aa N b k).val : ℤ) = ∑ y : ZMod N, ((t * (lab N 2 (N - 1) y + b)).val : ℤ) :=
    sum_fin' fun y => ((t * (lab N 2 (N - 1) y + b)).val : ℤ)
  have e2 : ∀ y : ZMod N, ((t * (lab N 2 (N - 1) y + b)).val : ℤ) =
      G y + (if y ∈ ({0, b, -b} : Finset (ZMod N)) then (x.val : ℤ) - G y else 0) := fun y => by
    have c : y ∈ ({0, b, -b} : Finset (ZMod N)) ↔ (y = 0 ∨ y = 1 ∨ y = -1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hb with rfl | rfl
      · rfl
      · rw [neg_neg]; tauto
    rw [lab_eq_ite h]
    by_cases m : y = 0 ∨ y = 1 ∨ y = -1
    · rw [if_pos m, if_pos (c.2 m), zero_add, ← hx]; ring
    · rw [if_neg m, if_neg (mt c.1 m), add_zero]
  have e3 : ∑ y ∈ ({0, b, -b} : Finset (ZMod N)), ((x.val : ℤ) - G y) = 2 * x.val - (x + x).val := by
    rw [Finset.sum_insert (by simp [b0, Ne.symm b0]), Finset.sum_insert (by simpa using bn), Finset.sum_singleton]
    have g0 : G 0 = x.val := by simp [hG, hx]
    have g1 : G b = (x + x).val := by simp only [hG, hx]; congr 2; ring
    have g2 : G (-b) = 0 := by simp [hG]
    rw [g0, g1, g2]; ring
  have e4 : ∑ k : Fin N, ((t * aa N b k).val : ℤ) = ∑ y, G y + (2 * x.val - (x + x).val) := by
    rw [e1, Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, e3]
  obtain ⟨r, hr⟩ := odd_of_Pr h
  have r3 : 3 ≤ r := by have := h.2; omega
  have tot' : ∑ y, G y = N * r := by
    have : (N : ℤ) - 1 = 2 * r := by rw [hr]; push_cast; ring
    rw [this] at tot
    linarith
  have e5 : (∑ k : Fin N, ((t * aa N b k).val : ℤ)) = N * (r + wb N x) := by
    rw [e4, tot', zmod_val_add_self, wb]; ring
  rw [Z.wt, e5, Int.mul_ediv_cancel_left _ (by have := h.2; omega)]
  have e6 : (((N - 3) / 2 : ℕ) : ℤ) = r - 1 := by omega
  rw [e6]
  ring

theorem wb_add_wb_neg_eq_one (h : RankTwoDworkParameters N) {x : ZMod N} (hx : x ≠ 0) : wb N x + wb N (-x) = 1 := by
  have := neZ h
  obtain ⟨r, hr⟩ := odd_of_Pr h
  have e : x.val + (-x).val = N := by
    have h0 := ZMod.val_lt x
    rw [ZMod.neg_val, if_neg hx]
    omega
  unfold wb
  split_ifs <;> omega

section
variable {K : Type} [Field K]

theorem ex_t (h : 0 < N) (f f₀ : Qb →+* K) :
    ∃ t : ZMod N, IsUnit t ∧ ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t.val := by
  have : NeZero N := ⟨h.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := hζ.map_of_injective f.injective
  have h0 := hζ.map_of_injective f₀.injective
  obtain ⟨i, hi, e⟩ := h1.eq_pow_of_pow_eq_one h0.pow_eq_one
  refine ⟨(i : ZMod N), ?_, fun z hz => ?_⟩
  · rw [ZMod.isUnit_iff_coprime]
    exact (h1.pow_iff_coprime h i).1 (e ▸ h0)
  · obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

theorem uniq_t (h : 0 < N) (f f₀ : Qb →+* K) {t t' : ZMod N}
    (e : ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t.val) (e' : ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t'.val) : t = t' := by
  have : NeZero N := ⟨h.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := hζ.map_of_injective f.injective
  have c := (e ζ hζ.pow_eq_one).symm.trans (e' ζ hζ.pow_eq_one)
  exact ZMod.val_injective N (h1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) c)
end

variable {l : ℕ} [Fact l.Prime]

theorem tOf_spec (h : 0 < N) (τ j : Qb →+* Ql l) : IsUnit (Z.tOf N τ j) ∧
    ∀ z : Qb, z ^ N = 1 → j z = τ z ^ (Z.tOf N τ j).val := by
  obtain ⟨t, t0, ht⟩ := ex_t h τ j
  have e : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → j z = τ z ^ t.val := ⟨t, ht⟩
  rw [Z.tOf, dif_pos e, uniq_t h τ j e.choose_spec ht]
  exact ⟨t0, ht⟩

theorem tOf_comp (h : 0 < N) (τ j : Qb →+* Ql l) {g : G} {a : ZMod N} (hg : ActsOnRootsOfUnityByPow N g a) :
    a * Z.tOf N (τ.comp (g : Qb →+* Qb)) j = Z.tOf N τ j := by
  have : NeZero N := ⟨h.ne'⟩
  refine uniq_t h τ j (fun z hz => ?_) (tOf_spec h τ j).2
  have e := (tOf_spec h (τ.comp (g : Qb →+* Qb)) j).2 z hz
  have e' : τ (g z) = τ z ^ a.val := by rw [hg z hz, map_pow]
  have h1 : (τ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  rw [e]
  show τ (g z) ^ _ = _
  rw [e', ← pow_mul, ZMod.val_mul]
  exact pow_eq_pow_mod _ h1

end TotallyRealModularity.D.w
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.D.w
open DworkFamily PolarisedDeformation CyclotomicEmbeddingExponent
variable {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}

abbrev un (N : ℕ) (i : Fin 2) : ZMod N := ((N - 1 : ℕ) : ZMod N) ^ i.val

theorem fermat_fibre_iso_induced_jacobi_character (h : RankTwoDworkParameters N) (F : RankTwoDworkFamily N l j J) {k : Fld} (fd : FiniteDimensional ℚ k) (hk : K0 N 2 (N - 1) ≤ k)
    {σ : Fin 2 → G} (hσ : ∀ i, σ i ∈ Gal k ∧ ActsOnRootsOfUnityByPow N (σ i) (un N i)) :
    ∃ (b : ZMod N) (θ : G → (Ol l)ˣ) (W : Rep 2 (Ol l)), (b = 1 ∨ b = -1) ∧ IsRep (Gal (k ⊔ cyc N)) (c1 θ) ∧
      (∀ g ∈ Gal (k ⊔ cyc N), θ g = J.th N N (aa N b) g) ∧ TensorProductLifting.IsInd k (k ⊔ cyc N) σ θ W ∧ Iso (Gal k) W (F.R 1 0) := by
  obtain ⟨θ, b, e, hb, -, rθ, hθ, hind⟩ := F.fer k 1 fd hk (one_mem _) one_ne_zero
  obtain ⟨W, iW, hW⟩ := hind σ hσ
  refine ⟨b, θ, W, ?_, rθ, fun g hg => ?_, iW, hW⟩
  · rcases (inA_iff_eq_one_or_neg_one h).1 hb with e | e
    · right; rw [← e, neg_neg]
    · left; exact neg_injective e
  · have h2 := hθ 1 (one_pow _) g hg
    refine Units.ext (Subtype.ext ?_)
    simp only [map_one, div_one, one_pow, mul_one] at h2
    exact h2

theorem aa_ne_zero_of_eq_one_or_neg_one (h : RankTwoDworkParameters N) {b : ZMod N} (hb : b = 1 ∨ b = -1) (k : Fin N) : aa N b k ≠ 0 := fun e => by
  have n0 := one_ne_zero' h
  have b0 : b ≠ 0 := by rcases hb with rfl | rfl <;> [exact n0; exact neg_ne_zero.2 n0]
  have e' : lab N 2 (N - 1) (k.val : ZMod N) + b = 0 := e
  rw [lab_eq_ite h] at e'
  split_ifs at e' with c
  · exact b0 (by simpa using e')
  · refine c (.inr ?_)
    have : (k.val : ZMod N) = -b := eq_neg_of_add_eq_zero_left e'
    rw [this]
    rcases hb with rfl | rfl <;> simp

theorem sum_z (h : RankTwoDworkParameters N) [NeZero N] : ∑ y : ZMod N, y = 0 := by
  obtain ⟨r, hr⟩ := odd_of_Pr h
  have e : ∑ y : ZMod N, (y.val : ℤ) = ((N * r : ℕ) : ℤ) := by
    have := sum_vals (N := N)
    have t : (N : ℤ) - 1 = 2 * r := by rw [hr]; push_cast; ring
    rw [t] at this
    push_cast
    linarith
  have c : ((∑ y : ZMod N, (y.val : ℤ) : ℤ) : ZMod N) = ∑ y : ZMod N, y := by
    push_cast
    exact Finset.sum_congr rfl fun y _ => by simp
  rw [← c, e]
  simp

theorem sum_aa_eq_zero (h : RankTwoDworkParameters N) (b : ZMod N) : ∑ k, aa N b k = 0 := by
  have := neZ h
  have n1 := one_ne_neg h
  have n0 := one_ne_zero' h
  have bij : Function.Bijective (fun k : Fin N => (k.val : ZMod N)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, by simp [ZMod.card]⟩
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  have e1 : ∑ k, aa N b k = ∑ y : ZMod N, (lab N 2 (N - 1) y + b) :=
    bij.sum_comp fun y => lab N 2 (N - 1) y + b
  have e2 : ∀ y : ZMod N, lab N 2 (N - 1) y = y - if y ∈ ({0, 1, -1} : Finset (ZMod N)) then y else 0 := fun y => by
    rw [lab_eq_ite h]
    by_cases c : y = 0 ∨ y = 1 ∨ y = -1
    · rw [if_pos c, if_pos (by simpa using c)]; simp
    · rw [if_neg c, if_neg (by simpa using c)]; simp
  rw [e1, Finset.sum_add_distrib, Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_sub_distrib, sum_z h,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_insert (by simp [n0.symm, neg_ne_zero.2 n0, Ne.symm (neg_ne_zero.2 n0)]),
    Finset.sum_insert (by simpa using n1), Finset.sum_singleton]
  simp

theorem two_le (h : RankTwoDworkParameters N) : 2 ≤ N := by have := h.2; omega

theorem eq_of_un_eq (h : RankTwoDworkParameters N) {i i' : Fin 2} (e : un N i = un N i') : i = i' := by
  have := one_ne_neg h
  simp only [un, u_neg h] at e
  fin_cases i <;> fin_cases i' <;> simp_all

theorem om_unique₄ (h : RankTwoDworkParameters N) {s s' : G} {a a' : ZMod N} (ha : ActsOnRootsOfUnityByPow N s a) (ha' : ActsOnRootsOfUnityByPow N s' a')
    (e : ∀ z : Qb, z ^ N = 1 → s z = s' z) : a = a' := by
  have := neZ h
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have e3 := e ζ hζ.pow_eq_one
  rw [ha ζ hζ.pow_eq_one, ha' ζ hζ.pow_eq_one] at e3
  exact ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e3)

theorem off2 (h : RankTwoDworkParameters N) {σ : Fin 2 → G} (hσ : ∀ i, ActsOnRootsOfUnityByPow N (σ i) (un N i)) {g : G} (hg : g ∈ Gal (cyc N))
    {i i' : Fin 2} (m : (σ i)⁻¹ * g * σ i' ∈ Gal (cyc N)) : i = i' := by
  refine eq_of_un_eq h (om_unique₄ h (hσ i) (hσ i') fun z hz => ?_)
  have w : (σ i' z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have e2 : (σ i)⁻¹ (g (σ i' z)) = z := mem_Gal_cyc.1 m z hz
  rw [mem_Gal_cyc.1 hg _ w] at e2
  have := congrArg (σ i) e2
  simpa using this.symm

theorem induced_eq_diagonal_conj_jacobiSum {k : Fld} {σ : Fin 2 → G} {θ χ : G → (Ol l)ˣ} {W : Rep 2 (Ol l)} (h : RankTwoDworkParameters N) (hk : ∀ i, σ i ∈ Gal k)
    (hσ : ∀ i, ActsOnRootsOfUnityByPow N (σ i) (un N i)) (hχ : ∀ g ∈ Gal (k ⊔ cyc N), θ g = χ g) (iW : TensorProductLifting.IsInd k (k ⊔ cyc N) σ θ W)
    {g : G} (hg : g ∈ Gal (k ⊔ cyc N)) : W g = TensorProductLifting.dg (fun i g => χ ((σ i)⁻¹ * g * σ i)) g := by
  have hg' := hg
  rw [Gal_sup] at hg'
  ext i i'
  rw [iW g hg'.1 i i', TensorProductLifting.diagonalCharacters_val₂]
  by_cases c : i = i'
  · subst c
    have m : (σ i)⁻¹ * g * σ i ∈ Gal (k ⊔ cyc N) := by
      rw [Gal_sup]
      exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem (hk i)) hg'.1) (hk i), cyc_conj hg'.2 _⟩
    simp [m, hχ _ m]
  · rw [if_neg, Matrix.diagonal_apply_ne _ c]
    intro m
    rw [Gal_sup] at m
    exact c (off2 h hσ hg'.2 m.2)

theorem cw_jacobiSum_conj (h : RankTwoDworkParameters N) (hlN : ¬ l ∣ N) {a : Fin N → ZMod N} (a0 : ∀ i, a i ≠ 0) (as : ∑ i, a i = 0) {x : ZMod N}
    (H : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.dR 1 l (cyc N) P (c1 (J.th N N a)) fun τ => {Z.wt N N a (x * Z.tOf N τ j)}) (s : G) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    IsCrystallineCharOfWeight (cyc N) P (fun g => J.th N N a (s⁻¹ * g * s)) fun j' => Z.wt N N a (x * Z.tOf N (j'.comp (s : Qb →+* Qb)) j) := by
  have N0 : 0 < N := by have := h.2; omega
  have fdc : FiniteDimensional ℚ (cyc N) := fd_cyc N0
  set Q := s⁻¹ • P with hQ
  have hQm : Q.IsMaximal := WeilDeligneTheory.A.max_smul hP _
  have hQl : (l : Zb) ∈ Q := nat_smul_mem hl _
  have c0 : IsCrystallineCharOfWeight (cyc N) Q (J.th N N a) fun τ => Z.wt N N a (x * Z.tOf N τ j) :=
    ⟨(J.cris N N a Q N0 hlN (two_le h) a0 as hQm hQl).1, H Q hQm hQl⟩
  have := c0.conj s fdc (k' := cyc N) (a' := fun g => J.th N N a (s⁻¹ * g * s)) (fun g hg => cyc_conj hg.2 _) fun g _ => rfl
  rwa [hQ, smul_inv_smul] at this

theorem eu_eq_cyclotomic_epsO (g : G) : eu l g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g := by
  refine Units.ext (Subtype.ext ?_)
  rw [WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
  rfl

theorem tw_eq {n : ℕ} (r : Rep n (Ol l)) (e : ℕ) (g : G) :
    (gen (TensorProductLifting.tw r fun g => eu l g ^ e) g).val = (eps l g ^ e) • (gen r g).val := by
  have s : (TensorProductLifting.dg (fun _ : Fin n => fun g => eu l g ^ e) g).val = ((eu l g ^ e : (Ol l)ˣ) : Ol l) • (1 : Matrix (Fin n) (Fin n) (Ol l)) := by
    rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.smul_one_eq_diagonal]
  have t : (TensorProductLifting.tw r (fun g => eu l g ^ e) g).val = (TensorProductLifting.dg (fun _ : Fin n => fun g => eu l g ^ e) g).val * (r g).val := rfl
  ext a b
  have q : ((eu l g : (Ol l)ˣ) : Ql l) = eps l g := by rw [eu_eq_cyclotomic_epsO, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
  simp [gen, t, s, q]

theorem isCh_eu_pow (H : Subgroup G) (e : ℕ) : TensorProductLifting.IsCh H fun g => eu l g ^ e := by
  have := WeilDeligneTheory.A.isWeilCharacter_zpow (H := H) (l := l) WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter (e : ℤ)
  simpa [eu_eq_cyclotomic_epsO] using this

theorem tw_cris {n : ℕ} {k : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} (e : ℕ) (c : PadicHodge.cris n l k P R) :
    PadicHodge.cris n l k P (TensorProductLifting.tw R fun g => eu l g ^ e) := by
  refine PadicHodge.cris_mk ⟨c.1.1, c.1.2.1, c.1.2.2.1⟩ fun j' hj => ?_
  refine ((PadicHodge.local_admissibility_laws l).twist n _ _ _ (e : ℤ) fun g _ => ?_).1 (c.2 j' hj)
  have := tw_eq R e (PadicHodge.res j' g)
  simpa [PadicHodge.localPullbackRep, (PadicHodge.trans l).eps] using this

theorem deRham_twist_cyclotomic_pow {n : ℕ} {k : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} {M} (e : ℕ) (d : PadicHodge.deRhamWithHodgeTateWeights n l k P R M) :
    PadicHodge.deRhamWithHodgeTateWeights n l k P (TensorProductLifting.tw R fun g => eu l g ^ e) fun j' => (M j').map (· - (e : ℤ)) := by
  refine PadicHodge.dR_of_forall_deR_hasHT ⟨d.1.1, d.1.2.1, d.1.2.2.1⟩ fun j' hj => ?_
  have c : ∀ g ∈ PadicHodge.localGaloisComap j' k P, (PadicHodge.localPullbackRep j' (TensorProductLifting.tw R fun g => eu l g ^ e) g).val =
      ((PadicHodge.epsL g ^ (e : ℤ) : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l) • (PadicHodge.localPullbackRep j' R g).val := fun g _ => by
    have := tw_eq R e (PadicHodge.res j' g)
    simpa [PadicHodge.localPullbackRep, (PadicHodge.trans l).eps] using this
  exact ⟨((PadicHodge.local_admissibility_laws l).twist n _ _ _ (e : ℤ) c).2.2.1 (d.2 j' hj).1, PadicHodge.hasHT_of_epsL_zpow_twist (PadicHodge.local_admissibility_laws l) (e : ℤ) c (d.2 j' hj).2⟩

end TotallyRealModularity.D.w
end
end
