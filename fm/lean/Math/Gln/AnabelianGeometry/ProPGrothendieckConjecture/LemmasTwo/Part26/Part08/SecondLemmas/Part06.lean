import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferCharacters.ProductOfConjugates

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Multiplicative

def smallImpliesSmallOn {F : Type} (A : Set F) (f f' : F → ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ a ∈ A, f' a ≤ δ → f a ≤ ε

theorem smallImpliesSmallOn_trans {F : Type} {A : Set F} {f g h : F → ℝ} (a : smallImpliesSmallOn A f g) (b : smallImpliesSmallOn A g h) : smallImpliesSmallOn A f h := fun ε e =>
  let ⟨δ, d, x⟩ := a ε e
  let ⟨η, n, y⟩ := b δ d
  ⟨η, n, fun z m k => x z m (y z m k)⟩

theorem exists_normal_index_prime_ge_of_ne_top {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, M.Normal ∧ M.index = p ∧ H ≤ M := by
  obtain ⟨M, hM, le⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have := hG.isNilpotent
  have nM : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  refine ⟨M, nM, ?_, le⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (hG.to_quotient M)
  have n0 : n ≠ 0 := by
    rintro rfl
    exact hM.1 (Subgroup.index_eq_one.1 (by rw [Subgroup.index, hn, pow_zero]))
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G ⧸ M) p (n := 1) (by
    rw [hn]
    exact pow_dvd_pow p (Nat.one_le_iff_ne_zero.2 n0))
  have sj : Function.Surjective (QuotientGroup.mk' M) := QuotientGroup.mk'_surjective M
  have h1 : M ≤ K.comap (QuotientGroup.mk' M) := fun x hx => by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact K.one_mem
  rcases hM.le_iff.1 h1 with h | h
  · have e : K = ⊤ := by rw [← Subgroup.map_comap_eq_self_of_surjective sj K, h, Subgroup.map_top_of_surjective _ sj]
    rw [e, Subgroup.card_top, pow_one] at hK
    exact hK
  · have e : K = ⊥ := by
      rw [← Subgroup.map_comap_eq_self_of_surjective sj K, h]
      exact (Subgroup.map_eq_bot_iff M).2 (QuotientGroup.ker_mk' M).ge
    rw [e, Subgroup.card_bot, pow_one] at hK
    exact absurd hK.symm (Fact.out : p.Prime).one_lt.ne'

theorem exists_hom_zmod_le_ker_of_ne_top₂ {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] {N : Subgroup Γ} [N.Normal] {e : ℕ} (ix : N.index = p ^ e) {H : Subgroup Γ} (le : N ≤ H) (ne : H ≠ ⊤) :
    ∃ l : Γ →* Multiplicative (ZMod p), N ≤ l.ker ∧ H ≤ l.ker ∧ ∃ γ, γ ∉ l.ker := by
  have : N.FiniteIndex := ⟨by rw [ix]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hG : IsPGroup p (Γ ⧸ N) := IsPGroup.of_card (n := e) ix
  have hH : H.map (QuotientGroup.mk' N) ≠ ⊤ := fun h => ne (by
    have := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 le, Subgroup.comap_top] at this)
  obtain ⟨M, nM, iM, hle⟩ := exists_normal_index_prime_ge_of_ne_top hG hH
  obtain ⟨χ, hχ⟩ := RestrictedRamification.H.exists_eq_ker_of_index_eq_prime M iM
  refine ⟨χ.comp (QuotientGroup.mk' N), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx, map_one]
  · have : QuotientGroup.mk' N x ∈ χ.ker := hχ ▸ hle (Subgroup.mem_map_of_mem _ hx)
    exact this
  · by_contra hc
    push Not at hc
    have : M = ⊤ := eq_top_iff.2 fun q _ => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
      rw [hχ]
      exact hc x
    rw [this, Subgroup.index_top] at iM
    exact (Fact.out : p.Prime).one_lt.ne iM

theorem nonarchimedean_le_add_of_lt {F : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {b y : F} (h : w y < w b) : w b ≤ w (b + y) := by
  have h0 := na (b + y) (-y)
  rw [add_neg_cancel_right, w.map_neg] at h0
  exact (le_max_iff.1 h0).resolve_right (not_le.2 h)

variable {F Γ : Type} [Field F] [Group Γ]

structure boundedFunctionActionData (ρ : Γ →* RingAut F) (N : Subgroup Γ) (S : Set (AbsoluteValue F ℝ)) (A : Set F) (c : F) (π : ℝ) : Prop where
  na : ∀ w ∈ S, IsNonarchimedean w
  wc : ∀ w ∈ S, w c = π
  p0 : 0 < π
  p1 : π < 1
  st : ∀ w ∈ S, ∀ g, comapRingAut w (ρ g) ∈ S
  le : ∀ w ∈ S, ∀ a ∈ A, w a ≤ 1
  a0 : (0 : F) ∈ A
  on : (1 : F) ∈ A
  mu : ∀ b b', b ∈ A → b' ∈ A → b * b' ∈ A
  ad : ∀ b ∈ A, ∀ b' ∈ A, ∀ j : ℕ, b + c ^ j * b' ∈ A
  ag : ∀ a ∈ A, ∀ g, ρ g a ∈ A
  an : ∀ a ∈ A, ∀ n ∈ N, ρ n a = a

variable {ρ : Γ →* RingAut F} {N : Subgroup Γ} {S : Set (AbsoluteValue F ℝ)} {A : Set F} {c : F} {π : ℝ}

theorem exists_small_and_forall_le_of_not_smallImpliesSmallOn (D : boundedFunctionActionData ρ N S A c π) {ι : Type} (s : Finset ι) (v : ι → AbsoluteValue F ℝ) {w' : AbsoluteValue F ℝ} (hw : w' ∈ S)
    (hv : ∀ i ∈ s, v i ∈ S) (hn : ∀ i ∈ s, ¬ smallImpliesSmallOn A (v i) w') : ∃ ε > 0, ∀ δ > 0, ∃ a ∈ A, w' a ≤ δ ∧ ∀ i ∈ s, ε ≤ v i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun δ d => ⟨0, D.a0, by rw [map_zero]; exact d.le, by simp⟩⟩
  | insert i s ni ih =>
    obtain ⟨ε₁, e1, h1⟩ := ih (fun t m => hv t (Finset.mem_insert_of_mem m)) (fun t m => hn t (Finset.mem_insert_of_mem m))
    have h2 := hn i (Finset.mem_insert_self i s)
    unfold smallImpliesSmallOn at h2
    push Not at h2
    obtain ⟨ε₂, e2, h2⟩ := h2
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one e1 D.p1
    refine ⟨min ε₁ (π ^ j * ε₂), lt_min e1 (mul_pos (pow_pos D.p0 j) e2), fun δ d => ?_⟩
    obtain ⟨b, bA, bw, bs⟩ := h1 δ d
    obtain ⟨b', bA', bw', bi⟩ := h2 δ d
    have vi := hv i (Finset.mem_insert_self i s)
    have key : ∀ k, j ≤ k → b + c ^ k * b' ∈ A ∧ w' (b + c ^ k * b') ≤ δ ∧ ∀ t ∈ s, ε₁ ≤ v t (b + c ^ k * b') := fun k jk => by
      refine ⟨D.ad b bA b' bA' k, ?_, fun t m => ?_⟩
      · refine (D.na w' hw _ _).trans (max_le bw ?_)
        rw [map_mul, map_pow, D.wc w' hw]
        exact (mul_le_of_le_one_left (w'.nonneg _) (pow_le_one₀ D.p0.le D.p1.le)).trans bw'
      · have tS := hv t (Finset.mem_insert_of_mem m)
        refine (bs t m).trans (nonarchimedean_le_add_of_lt (D.na _ tS) ?_)
        rw [map_mul, map_pow, D.wc _ tS]
        calc π ^ k * v t b' ≤ π ^ k * 1 := mul_le_mul_of_nonneg_left (D.le _ tS _ bA') (pow_pos D.p0 k).le
          _ = π ^ k := mul_one _
          _ ≤ π ^ j := pow_le_pow_of_le_one D.p0.le D.p1.le jk
          _ < ε₁ := hj
          _ ≤ v t b := bs t m
    have hi : π ^ j * ε₂ ≤ max (v i (b + c ^ j * b')) (v i (b + c ^ (j + 1) * b')) := by
      have e : c ^ j * b' = ((b + c ^ j * b') + -(b + c ^ (j + 1) * b')) + c ^ (j + 1) * b' := by ring
      have h3 := D.na _ vi ((b + c ^ j * b') + -(b + c ^ (j + 1) * b')) (c ^ (j + 1) * b')
      rw [← e] at h3
      have h4 := D.na _ vi (b + c ^ j * b') (-(b + c ^ (j + 1) * b'))
      rw [(v i).map_neg] at h4
      have h5 : v i (c ^ (j + 1) * b') < v i (c ^ j * b') := by
        rw [map_mul, map_mul, map_pow, map_pow, D.wc _ vi, pow_succ, mul_assoc]
        exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (e2.trans bi) D.p1) (pow_pos D.p0 j)
      refine le_trans ?_ (((le_max_iff.1 h3).resolve_right (not_le.2 h5)).trans h4)
      rw [map_mul, map_pow, D.wc _ vi]
      exact mul_le_mul_of_nonneg_left bi.le (pow_pos D.p0 j).le
    have fin : ∀ k, j ≤ k → π ^ j * ε₂ ≤ v i (b + c ^ k * b') → ∃ a ∈ A, w' a ≤ δ ∧ ∀ t ∈ insert i s, min ε₁ (π ^ j * ε₂) ≤ v t a := fun k jk h => by
      obtain ⟨x1, x2, x3⟩ := key k jk
      refine ⟨_, x1, x2, fun t m => ?_⟩
      rcases Finset.mem_insert.1 m with rfl | m
      · exact (min_le_right _ _).trans h
      · exact (min_le_left _ _).trans (x3 t m)
    rcases le_max_iff.1 hi with h | h
    · exact fin j le_rfl h
    · exact fin (j + 1) (Nat.le_succ j) h

theorem exists_smallImpliesSmallOn_comapRingAut [N.Normal] [N.FiniteIndex] (D : boundedFunctionActionData ρ N S A c π) (M : Subgroup Γ) (le : N ≤ M)
    (hM : ∀ w ∈ S, ∀ w' ∈ S, smallImpliesSmallOn {a ∈ A | ∀ g ∈ M, ρ g a = a} w w') {v w' : AbsoluteValue F ℝ} (hv : v ∈ S) (hw : w' ∈ S) :
    ∃ m ∈ M, smallImpliesSmallOn A (comapRingAut v (ρ m)) w' := by
  classical
  by_contra hc
  push Not at hc
  let Mb : Subgroup (Γ ⧸ N) := M.map (QuotientGroup.mk' N)
  have : Fintype Mb := Fintype.ofFinite _
  have out : ∀ q : Mb, q.1.out ∈ M := fun q => by
    obtain ⟨m, hm, e⟩ := q.2
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N m
    have e' : q.1.out = m * n := by rw [← e]; exact hn
    rw [e']
    exact M.mul_mem hm (le n.2)
  have φ : ∀ a ∈ A, ∀ g : Γ, ρ ((g : Γ ⧸ N).out) a = ρ g a := fun a ha g => by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
    rw [hn, map_mul, RingAut.mul_apply, D.an a ha n n.2]
  obtain ⟨ε, e0, h⟩ := exists_small_and_forall_le_of_not_smallImpliesSmallOn D Finset.univ (fun q : Mb => comapRingAut v (ρ q.1.out)) hw (fun q _ => D.st v hv _) (fun q _ => hc _ (out q))
  obtain ⟨δ, d0, hδ⟩ := hM v hv w' hw (ε ^ Fintype.card Mb / 2) (half_pos (pow_pos e0 _))
  obtain ⟨a, aA, aw, as⟩ := h δ d0
  have nA : (∏ q : Mb, ρ q.1.out a) ∈ A := Finset.prod_induction _ (· ∈ A) D.mu D.on (fun q _ => D.ag a aA _)
  have nf : ∀ g ∈ M, ρ g (∏ q : Mb, ρ q.1.out a) = ∏ q : Mb, ρ q.1.out a := fun g hg => by
    let gb : Mb := ⟨QuotientGroup.mk' N g, Subgroup.mem_map_of_mem _ hg⟩
    rw [map_prod, ← Equiv.prod_comp (Equiv.mulLeft gb) (fun q : Mb => ρ q.1.out a)]
    refine Finset.prod_congr rfl fun q _ => ?_
    have e : (Equiv.mulLeft gb q).1 = ((g * q.1.out : Γ) : Γ ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
      rfl
    rw [e, φ a aA, map_mul, RingAut.mul_apply]
  have n1 : w' (∏ q : Mb, ρ q.1.out a) ≤ δ := by
    have e : ρ (1 : Mb).1.out a = a := by
      have := φ a aA 1
      rwa [map_one, RingAut.one_apply] at this
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Mb)), e]
    exact (mul_le_of_le_one_right (w'.nonneg _) (Finset.prod_le_one₀ (fun _ _ => w'.nonneg _) (fun q _ => D.le w' hw _ (D.ag a aA _)))).trans aw
  have n2 : ε ^ Fintype.card Mb ≤ v (∏ q : Mb, ρ q.1.out a) := by
    rw [map_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => e0.le) (fun q _ => as q (Finset.mem_univ q))
  have := hδ _ ⟨nA, nf⟩ n1
  linarith [pow_pos e0 (Fintype.card Mb)]

theorem smallImpliesSmallOn_of_forall_hom_zmod {p : ℕ} [Fact p.Prime] [N.Normal] {e : ℕ} (ix : N.index = p ^ e) (D : boundedFunctionActionData ρ N S A c π)
    (hl : ∀ l : Γ →* Multiplicative (ZMod p), N ≤ l.ker → ∀ w ∈ S, ∀ w' ∈ S, smallImpliesSmallOn {a ∈ A | ∀ g ∈ l.ker, ρ g a = a} w w') :
    ∀ w ∈ S, ∀ w' ∈ S, smallImpliesSmallOn A w w' := by
  have i0 : N.index ≠ 0 := by rw [ix]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : N.FiniteIndex := ⟨i0⟩
  have B : ∀ w ∈ S, ∀ g, smallImpliesSmallOn A (comapRingAut w (ρ g)) w := fun w hw => by
    have hm : ∀ g h, smallImpliesSmallOn A (comapRingAut w (ρ g)) w → smallImpliesSmallOn A (comapRingAut w (ρ h)) w → smallImpliesSmallOn A (comapRingAut w (ρ (g * h))) w := fun g h x y ε e => by
      obtain ⟨δ, d, x⟩ := x ε e
      obtain ⟨η, n, y⟩ := y δ d
      refine ⟨η, n, fun a m k => ?_⟩
      have := x _ (D.ag a m h) (y a m k)
      rw [map_mul]
      exact this
    have hN : ∀ n ∈ N, smallImpliesSmallOn A (comapRingAut w (ρ n)) w := fun n hn ε e => ⟨ε, e, fun a m k => by
      show w (ρ n a) ≤ ε
      rw [D.an a m n hn]
      exact k⟩
    have hp : ∀ g, smallImpliesSmallOn A (comapRingAut w (ρ g)) w → ∀ k : ℕ, smallImpliesSmallOn A (comapRingAut w (ρ (g ^ k))) w := fun g hg k => by
      induction k with
      | zero => rw [pow_zero]; exact hN 1 N.one_mem
      | succ k ih => rw [pow_succ]; exact hm _ _ ih hg
    let H : Subgroup Γ :=
      { carrier := {g | smallImpliesSmallOn A (comapRingAut w (ρ g)) w}
        mul_mem' := fun x y => hm _ _ x y
        one_mem' := hN 1 N.one_mem
        inv_mem' := fun {g} hg => by
          have e1 : g⁻¹ = (g ^ N.index)⁻¹ * g ^ (N.index - 1) := by
            rw [← pow_sub_one_mul i0 g, mul_inv_rev, inv_mul_cancel_right]
          show smallImpliesSmallOn A (comapRingAut w (ρ g⁻¹)) w
          rw [e1]
          exact hm _ _ (hN _ (N.inv_mem (N.pow_index_mem g))) (hp g hg _) }
    by_contra hc
    push Not at hc
    obtain ⟨g0, hg0⟩ := hc
    have ne : H ≠ ⊤ := fun h => hg0 (h ▸ Subgroup.mem_top g0 : g0 ∈ H)
    obtain ⟨l, lN, lH, γ, hγ⟩ := exists_hom_zmod_le_ker_of_ne_top₂ ix (H := H) (fun n hn => hN n hn) ne
    obtain ⟨m, hm', k⟩ := exists_smallImpliesSmallOn_comapRingAut D l.ker lN (hl l lN) (D.st w hw γ) hw
    have h1 : γ * m ∈ H := by
      show smallImpliesSmallOn A (comapRingAut w (ρ (γ * m))) w
      rw [map_mul]
      exact k
    have h2 := lH h1
    rw [MonoidHom.mem_ker, map_mul, MonoidHom.mem_ker.1 hm', mul_one] at h2
    exact hγ h2
  intro w hw w' hw'
  obtain ⟨g, -, k⟩ := exists_smallImpliesSmallOn_comapRingAut D (1 : Γ →* Multiplicative (ZMod p)).ker (fun _ _ => rfl) (hl 1 (fun _ _ => rfl)) hw hw'
  have b := B _ (D.st w hw g) g⁻¹
  have e : (comapRingAut (comapRingAut w (ρ g)) (ρ g⁻¹) : F → ℝ) = w := funext fun a => by
    show w (ρ g (ρ g⁻¹ a)) = w a
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
  rw [e] at b
  exact smallImpliesSmallOn_trans b k
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
