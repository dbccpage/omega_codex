import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.FixedFamily

noncomputable section
namespace ProPGrothendieck.SO.U
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C
variable {p : ℕ} [hp : Fact p.Prime] {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : Subgroup Φ} {U : ℕ → Subgroup Φ} {f : ℕ → Φ → Φ → ℤ_[p]} {β : ℕ → Φ → ℤ_[p]}
variable (R U f) in
def isLevelTrivialFormCocycle : Prop := (∀ i y, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U i) (f i y)) ∧ (∀ i y y', ∀ r ∈ R, f i (y * y') r = f i y r + f i y' (y⁻¹ * r * y)) ∧ (∀ i, ∀ v ∈ U i, ∀ r ∈ R, f i v r = 0) ∧
  ∀ i j, i ≤ j → ∀ y, ∀ z ∈ U j, f i y z = cor (U i) (U j) (f j y) z
variable (R U) in
def isNormFromAllLevels (l : Φ → ℤ_[p]) : Prop := ∀ k, ∃ m, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U k) m ∧ (∀ r ∈ R, m r = 0) ∧ ∀ z ∈ U k, l z = cor (U 0) (U k) m z
theorem u2_rec {N a : ℕ → ℤ_[p]} (h : ∀ i, (p : ℤ_[p]) ∣ N i) (e : ∀ i, a i = N i * a (i + 1)) (i) : a i = 0 :=
  padicInt_eq_zero_of_forall_pow_dvd₅ fun k => k.rec (motive := fun k => ∀ i, (p : ℤ_[p]) ^ k ∣ a i) (by simp) (fun k q i => by rw [e, pow_succ']; exact mul_dvd_mul (h i) (q _)) i
omit [TopologicalSpace Φ] in
theorem finsum_quotient_conj {M : Type} [AddCommMonoid M] {V W : Subgroup Φ} (a : V.Normal) (b : W.Normal) [Finite (V ⧸ W.subgroupOf V)] {F : Φ → M} (h : ∀ g, ∀ v ∈ W, F (g * v) = F g) (y : Φ) :
    ∑ᶠ q : V ⧸ W.subgroupOf V, F (y * q.out.1 * y⁻¹) = ∑ᶠ q : V ⧸ W.subgroupOf V, F q.out.1 := by
  refine finsum_eq_of_bijective (fun q => ((⟨_, a.conj_mem _ q.out.2 y⟩ : V) : V ⧸ W.subgroupOf V)) (Finite.injective_iff_bijective.1 fun q q' e => ?_) fun q => ?_
  · rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (by simpa [mul_assoc, Subgroup.mem_subgroupOf] using inv_mul_mul_mem_of_normal b (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)) y)
  · obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul (W.subgroupOf V) ⟨_, a.conj_mem _ q.out.2 y⟩
    rw [e]
    exact (h _ _ c.2).symm
variable [IsTopologicalGroup Φ] [CompactSpace Φ] (T : IsCofinalOpenNormalTower R U)
include T
theorem u2_lam (hP : ProP p Φ) (st : ∀ i, U (i + 1) ≠ U i) (h : isLevelTrivialFormCocycle R U f) : ∃ β, Fam R U β ∧ ∀ i y, ∀ r ∈ R, β i (y⁻¹ * r * y) - β i r = f i y r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have t := T.2.2.2.1
  have fi i := finite_quotient_subgroupOf_of_isOpen (U i) _ (t (i + 1)).2.1
  have ft i := Fintype.ofFinite (U i ⧸ (U (i + 1)).subgroupOf (U i))
  let N i : ℤ_[p] := Fintype.card (U i ⧸ (U (i + 1)).subgroupOf (U i))
  have hN i : (p : ℤ_[p]) ∣ N i := by
    obtain ⟨e, he⟩ := hP _ (t (i + 1)).2.1 (t (i + 1)).1
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp.1).1 ((Subgroup.relIndex_dvd_index_of_le (t i).2.2.1).trans he.dvd)
    rw [show N i = ((p ^ e : ℕ) : ℤ_[p]) from congrArg Nat.cast (Fintype.card_eq_nat_card.trans he), Nat.cast_pow]
    exact dvd_pow_self _ fun o => st i ((t i).2.2.1.antisymm (Subgroup.relIndex_eq_one.1 (by rw [he, o, pow_zero])))
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Φ → ℤ_[p], ∀ i r, s i r = ∑ q : U i ⧸ (U (i + 1)).subgroupOf (U i), f (i + 1) q.out.1 r := ⟨_, fun _ _ => rfl⟩
  choose β hβ using fun r => exists_compatible_seq_of_compactSpace (X := fun _ => ℤ_[p]) (fun _ => Set.univ) (fun i => {z | z.1 = N i * z.2 + s i r}) (fun _ => isClosed_univ) (fun _ => isClosed_eq continuous_fst (by fun_prop)) fun j => by
    obtain ⟨F, -, -, e⟩ := exists_finite_descending_chain (fun _ _ => True) (fun i a b => a = N i * b + s i r) (fun _ _ _ => ⟨_, trivial, rfl⟩) j 0 trivial
    exact ⟨F, fun _ _ => trivial, e⟩
  replace hβ r i : β r i = N i * β r (i + 1) + s i r := (hβ r i).2
  have cj i y r (m : r ∈ R) : β (y⁻¹ * r * y) i - β r i = f i y r := sub_eq_zero.1 (u2_rec (a := fun i => β (y⁻¹ * r * y) i - β r i - f i y r) hN (fun i => by
    have := finsum_quotient_conj (t i).1 (t (i + 1)).1 (F := fun g => f (i + 1) (g * y) r) (fun g v u => by
      rw [show g * v * y = g * y * (y⁻¹ * v * y) by group, h2 _ (g * y) _ r m, h3 _ _ (inv_mul_mul_mem_of_normal (t _).1 u y) _ (inv_mul_mul_mem_of_normal T.1 m _), add_zero]) y
    simp only [inv_mul_cancel_right, h2 _ _ _ r m, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, ← hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [hβ _ i, hβ r i, h4 i (i + 1) i.le_succ y r ((t _).2.2.2 m), cor, finsum_eq_sum_of_fintype]
    linear_combination this) i)
  refine ⟨fun i r => β r i, ⟨fun i => ⟨⟨continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_, fun y a z b => sub_eq_zero.1 (u2_rec (a := fun i => β (y * z) i - (β y i + β z i)) hN (fun i => ?_) i)⟩, fun u a r m => ?_⟩, fun i r m => ?_⟩, cj⟩
  · obtain ⟨ε, e0, he⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p e0
    obtain ⟨F, c, d⟩ : ∃ F, ContinuousOn F R ∧ ∀ r, (p : ℤ_[p]) ^ k ∣ β r i - F r := k.rec (motive := fun k => ∀ i, ∃ F, ContinuousOn F R ∧ ∀ r, (p : ℤ_[p]) ^ k ∣ β r i - F r) (fun _ => ⟨0, continuousOn_const, by simp⟩) (fun k q i =>
      let ⟨F, c, d⟩ := q (i + 1); ⟨fun r => N i * F r + s i r, (continuousOn_const.mul c).add (funext (hs i) ▸ continuousOn_finsetSum _ fun _ _ => (h1 _ _).1.mono (t _).2.2.2), fun r => by
        rw [hβ, add_sub_add_right_eq_sub, ← mul_sub, pow_succ']; exact mul_dvd_mul (hN i) (d r)⟩) i
    exact ⟨F, c, fun r _ => he (by rw [dist_eq_norm]; exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.mem_span_singleton.2 (d r))).trans_lt hk)⟩
  · rw [hβ _ i, hβ y i, hβ z i, hs, hs, hs, Finset.sum_congr rfl fun q _ => (h1 _ _).2 y ((t _).2.2.2 a) z ((t _).2.2.2 b), Finset.sum_add_distrib]
    ring
  · simpa [h3 i _ (inv_mem a) r m, sub_eq_zero] using cj i u⁻¹ r m
  · rw [cor, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun q _ => (sub_eq_iff_eq_add.1 (cj _ q.out.1 r m)), Finset.sum_add_distrib, ← hs]
    simp [hβ r i, N, add_comm]
theorem isNormFromAllLevels_of_extends (h : isLevelTrivialFormCocycle R U f) (e : ∀ i y, ∀ r ∈ R, β i (y⁻¹ * r * y) - β i r = f i y r) (x : ∀ i, Ext R (U i) (β i)) (y) : isNormFromAllLevels R U (f 0 y) := fun k => by
  obtain ⟨χ, a, b⟩ := x k
  have t := T.2.2.2.1
  have := (t k).1
  have := (t 0).1
  have := finite_quotient_subgroupOf_of_isOpen (U 0) _ (t k).2.1
  have u z : z ∈ U 0 := T.2.2.1 ▸ Subgroup.mem_top z
  obtain ⟨χ', a', b'⟩ := u2_t (V := U 0) (t k).1 (t k).2.1 (fun z _ => u z) a
  have c := (cl_inv_sub (u2_hi (h.1 k y) le_rfl) (cl_inv_sub (cl_inv_conj (t k).1 (fun z m => (t k).1.conj_mem z m y⁻¹) (u2_hi a le_rfl)) (u2_hi a le_rfl))).1
  refine ⟨_, c, fun r m => by rw [inv_inv, b r m, b _ (inv_mul_mul_mem_of_normal T.1 m y), e k y r m, sub_self], fun z m => ?_⟩
  rw [corestriction_sub, corestriction_sub, corestriction_conj (U k) _ _ (u2_hi a le_rfl).2 _ m, ← b' z m, ← b' _ ((t k).1.conj_mem z m _), hom_conj_eq_of_mem a' (u _) (u _), sub_self, sub_zero, h.2.2.2 0 k k.zero_le y z m]
omit T [IsTopologicalGroup Φ] [CompactSpace Φ] in
theorem u2_hc {V : Subgroup Φ} {l m : Φ → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V l) (h' : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V m) (a b : ℤ_[p]) : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V fun z => a * l z + b * m z :=
  ⟨(continuousOn_const.mul h.1).add (continuousOn_const.mul h'.1), fun y u z v => by simp only [h.2 y u z v, h'.2 y u z v]; ring⟩
theorem u2_cc (i j) (l m : Φ → ℤ_[p]) (a b : ℤ_[p]) (z) : cor (U i) (U j) (fun z => a * l z + b * m z) z = a * cor (U i) (U j) l z + b * cor (U i) (U j) m z := by
  have := finite_quotient_subgroupOf_of_isOpen (U i) _ (T.2.2.2.1 j).2.1
  have := Fintype.ofFinite (U i ⧸ (U j).subgroupOf (U i))
  simp only [cor, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.mul_sum]
variable [T2Space Φ] [TotallyDisconnectedSpace Φ] (hP : ProP p Φ) (hF : IsFreeProP p (⊤ : Subgroup Φ))
include hP hF
theorem u2_b {i₀} (H : ∀ j ≥ i₀, ∀ l : Φ → ℤ_[p], AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) l → (∀ k ≥ j, ∃ k' ≥ k, ∃ m, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U k') m ∧ (∀ r ∈ R, m r = 0) ∧ ∀ z ∈ U k', l z = cor (U j) (U k') m z) → ∀ y ∈ U j, ∃ z, l y = p * z)
    {l : Φ → ℤ_[p]} (hl : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U 0) l) (n : isNormFromAllLevels R U l) (y) : l y = 0 := by
  have t := T.2.2.2.1
  have an := antitone_nat_of_succ_le fun i => (t i).2.2.1
  have fi i j := finite_quotient_subgroupOf_of_isOpen (U i) _ (t j).2.1
  have tr {i j k} (a : i ≤ j) (b : j ≤ k) {m χ : Φ → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U k) m) (e : ∀ z ∈ U k, χ z = cor (U j) (U k) m z) z (u : z ∈ U k) : cor (U i) (U j) χ z = cor (U i) (U k) m z :=
    (corestriction_congr _ _ fun v _ => e _ (inv_mul_mul_mem_of_normal (t k).1 u v)).trans (corestriction_trans (t k).1 (an a) (an b) (u2_hi h le_rfl).2 u).symm
  choose d a ha using fun i => AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hF (U i) (t i).2.1
  choose E e1 _ e3 e4 using fun i => exists_coordinates_hom_of_freeSys p (U i) (t i).2.1 (ha i)
  have cc i j z : Continuous fun c => cor (U i) (U j) (E j c) z := by
    have := Fintype.ofFinite (U i ⧸ (U j).subgroupOf (U i))
    simp only [cor, finsum_eq_sum_of_fintype]
    exact continuous_finsetSum _ fun _ _ => e3 _ _
  obtain ⟨c, hc⟩ := exists_compatible_seq_of_compactSpace (X := fun i => Fin (d i) → ℤ_[p]) (fun i => {c | (∀ r ∈ R, E i c r = 0) ∧ ∀ z ∈ U i, l z = cor (U 0) (U i) (E i c) z}) (fun i => {c | ∀ z ∈ U (i + 1), E i c.1 z = cor (U i) (U (i + 1)) (E _ c.2) z})
    (fun i => by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (e3 _ _) continuous_const).inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq continuous_const (cc _ _ _)))
    (fun i => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ((e3 _ _).comp continuous_fst) ((cc _ _ _).comp continuous_snd)) fun j => by
    obtain ⟨m, m1, m2, m3⟩ := n j
    choose! χ c1 c2 using fun i (o : i ≤ j) => u2_t (t j).1 (t j).2.1 (an o) m1
    have q i (o : i ≤ j) z (u : z ∈ U j) := (e4 i _ (c1 i o) z (an o u)).symm.trans (c2 i o z u)
    have w {i k} (b : i ≤ k) (o : k ≤ j) {L} (hL : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U i) L) (e : ∀ z ∈ U j, L z = cor (U i) (U j) m z) z (u : z ∈ U k) : L z = cor (U i) (U k) (E k fun s => χ k (a k s)) z := by
      obtain ⟨ψ, s1, s2⟩ := u2_t (t k).1 (t k).2.1 (an b) (e1 k fun s => χ k (a k s))
      exact (form_eq_of_eq_on_inter (t j).1 (t j).2.1 hL s1 (fun z u _ => (e z u).trans ((s2 z (an o u)).trans (tr b o m1 (q k o) z u)).symm) z (an b u)).trans (s2 z u)
    exact ⟨fun i s => χ i (a i s), fun i o => ⟨fun r u => (q i o r ((t j).2.2.2 u)).trans (u2_c0 T.1 m2 u), w i.zero_le o hl m3⟩, fun i o => w i.le_succ o (e1 _ _) (q i o.le)⟩
  have key (k : ℕ) : ∀ L : ℕ → Φ → ℤ_[p], (∀ i ≥ i₀, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U i) (L i) ∧ (∀ r ∈ R, L i r = 0) ∧ ∀ z ∈ U (i + 1), L i z = cor (U i) (U (i + 1)) (L (i + 1)) z) → ∀ i ≥ i₀, ∀ y ∈ U i, (p : ℤ_[p]) ^ k ∣ L i y := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro L hL
      have dv i (o : i ≥ i₀) : ∀ y ∈ U i, ∃ z, L i y = (p : ℤ_[p]) ^ 1 * z := by
        have up (s : ℕ) : ∀ z ∈ U (i + s + 1), L i z = cor (U i) (U (i + s + 1)) (L (i + s + 1)) z := s.rec (hL i o).2.2 fun s q z u =>
          (q z ((t _).2.2.1 u)).trans (tr (by omega) (Nat.le_succ _) (hL _ (by omega)).1 (hL _ (by omega)).2.2 z u)
        simpa using H i o _ (hL i o).1 fun s _ => ⟨i + s + 1, by omega, _, (hL _ (by omega)).1, (hL _ (by omega)).2.1, up s⟩
      have sp i o y u := prime_pow_mul_divPrimePow p (dv i o y u)
      have ne := padicInt_prime_pow_ne_zero p 1
      intro i o y u
      rw [← sp i o y u, pow_succ', pow_one]
      refine mul_dvd_mul_left _ (ih (fun i y => padicIntDivPrimePow p 1 (L i y)) (fun i o => ⟨⟨continuousOn_divPrimePow p (hL i o).1.1 (dv i o), fun y u z v => mul_left_cancel₀ ne ?_⟩,
        fun r m => divPrimePow_eq_of_eq_mul p (by rw [(hL i o).2.1 r m, mul_zero]), fun z u => mul_left_cancel₀ ne ?_⟩) i o y u)
      · rw [mul_add, sp i o _ u, sp i o _ v, sp i o _ (mul_mem u v), (hL i o).1.2 y u z v]
      · rw [sp i o _ ((t i).2.2.1 u)]
        exact ((hL i o).2.2 z u).trans ((corestriction_congr _ _ fun v _ => (sp (i + 1) (by omega) _ (inv_mul_mul_mem_of_normal (t _).1 u v)).symm).trans (corestriction_map _ _ (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ 1)) (fun y => padicIntDivPrimePow p 1 (L (i + 1) y)) z))
  exact form_eq_of_eq_on_inter (t i₀).1 (t i₀).2.1 hl (b := 0) ⟨continuousOn_const, by simp⟩ (fun z u _ => ((hc i₀).1.2 z u).trans (u2_c0 (t i₀).1
    (fun r m => padicInt_eq_zero_of_forall_pow_dvd₅ fun k => key k (fun i => E i (c i)) (fun i _ => ⟨e1 _ _, (hc i).1.1, (hc i).2⟩) i₀ le_rfl r m) u)) y (T.2.2.1 ▸ Subgroup.mem_top y)
theorem norms_or_dependent (st : R = ⊤ ∨ ∀ i, U (i + 1) ≠ U i) : (∀ f : ℕ → Φ → Φ → ℤ_[p], isLevelTrivialFormCocycle R U f → ∀ y, isNormFromAllLevels R U (f 0 y)) ∨
    ∀ f g : ℕ → Φ → Φ → ℤ_[p], isLevelTrivialFormCocycle R U f → isLevelTrivialFormCocycle R U g → ∃ a b, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ y z, a * f 0 y z + b * g 0 y z = 0 := by
  have t := T.2.2.2.1
  obtain rfl | st := st
  · exact .inl fun f h y k => ⟨0, ⟨continuousOn_const, by simp⟩, by simp, fun z _ => (h.2.2.1 0 y (T.2.2.1 ▸ trivial) z trivial).trans finsum_zero.symm⟩
  refine or_iff_not_imp_left.2 fun n f g hf hg => ?_
  push Not at n
  obtain ⟨f₀, h₀, y₀, n⟩ := n
  have fx {f β} (h : isLevelTrivialFormCocycle (p := p) R U f) (e : ∀ i y, ∀ r ∈ R, β i (y⁻¹ * r * y) - β i r = f i y r) : Fix R U β := fun i y => ⟨_, h.1 i y⁻¹, fun r m => by rw [← e i _ r m, inv_inv]⟩
  obtain ⟨β₀, b1, b2⟩ := u2_lam T hP st h₀
  obtain ⟨b, c1, c2, i₀, c3⟩ := exists_fixed_family_mod_p_not_extend T hP hF b1 (fx h₀ b2) fun x => n (isNormFromAllLevels_of_extends T h₀ b2 x y₀)
  have on j (o : j ≥ i₀) : (∃ s, ∀ η : Φ → ℤ_[p], Inv R (U j) η → η s = 0 → Ext R (U j) η) ∧ ∀ l : Φ → ℤ_[p], AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) l →
      (∀ k ≥ j, ∃ k' ≥ k, ∃ m, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U k') m ∧ (∀ r ∈ R, m r = 0) ∧ ∀ z ∈ U k', l z = cor (U j) (U k') m z) → ∀ y ∈ U j, ∃ z, l y = p * z := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le o
    have nx : ¬ Ext R (U (i₀ + j)) (cor (U (i₀ + j)) (U (i₀ + j + 1)) (b (i₀ + j + 1))) := fun ⟨χ, u, v⟩ => c3 (u2_dn T c1 i₀ j ⟨χ, u, fun r m => (v r m).trans (c1.2 _ r m).symm⟩)
    have iv := c1.1 (i₀ + j)
    exact u2_on T (surfaceQuotient_one_relator p as_h2 Φ R U b _ _ hP hF T c1 c2 (t _).2.2.1 nx) ⟨⟨iv.1.1.congr fun r m => (c1.2 _ r m).symm, fun y u z v => by
      rw [← c1.2 _ _ u, ← c1.2 _ _ v, ← c1.2 _ _ (mul_mem u v), iv.1.2 y u z v]⟩, fun y u z v => by rw [← c1.2 _ _ v, ← c1.2 _ _ (T.1.conj_mem z v y), iv.2 y u z v]⟩ nx
  obtain ⟨β, f1, f2⟩ := u2_lam T hP st hf
  obtain ⟨γ, g1, g2⟩ := u2_lam T hP st hg
  have fm a b : Fam R U fun i r => a * β i r + b * γ i r := ⟨fun i => ⟨u2_hc (f1.1 i).1 (g1.1 i).1 a b, fun y u z v => by simp only [(f1.1 i).2 y u z v, (g1.1 i).2 y u z v]⟩,
    fun i r m => by rw [u2_cc T, ← f1.2 i r m, ← g1.2 i r m]⟩
  have ee i (x : ℤ_[p] × ℤ_[p]) : (∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U i) χ ∧ ∀ r ∈ R, ∃ z, x.1 * β i r + x.2 * γ i r - χ r = 0 * z) ↔ Ext R (U i) fun r => x.1 * β i r + x.2 * γ i r := by simp [AbsoluteGrothendieck.SurfaceGroupFreeCover.Ext, sub_eq_zero, eq_comm]
  have cl i : IsClosed {x : ℤ_[p] × ℤ_[p] | (x.1 = -1 ∨ x.2 = -1) ∧ Ext R (U i) fun r => x.1 * β i r + x.2 * γ i r} := ((isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_snd continuous_const)).inter (show IsClosed {x : ℤ_[p] × ℤ_[p] | Ext R (U i) fun r => x.1 * β i r + x.2 * γ i r} by
    simpa only [ee] using (u2_cl hP hF (t i).2.1 (t i).2.2.2 (β := fun (x : ℤ_[p] × ℤ_[p]) r => x.1 * β i r + x.2 * γ i r) (fun _ => by fun_prop) 0).1)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i => {x : ℤ_[p] × ℤ_[p] | (x.1 = -1 ∨ x.2 = -1) ∧ Ext R (U i) fun r => x.1 * β i r + x.2 * γ i r}) (fun i x u => ⟨u.1, u2_dn T (fm _ _) i 1 u.2⟩) (fun i => by
    obtain ⟨s, hs⟩ := (on (i + i₀) (by omega)).1
    obtain ⟨c, e | e⟩ := ValuationRing.cond (β (i + i₀) s) (γ (i + i₀) s)
    · exact ⟨(c, -1), .inr rfl, u2_dn T (fm _ _) i i₀ (hs _ ((fm _ _).1 _) (by linear_combination e))⟩
    · exact ⟨(-1, c), .inl rfl, u2_dn T (fm _ _) i i₀ (hs _ ((fm _ _).1 _) (by linear_combination e))⟩) (cl 0).isCompact cl
  rw [Set.mem_iInter] at hx
  have h : isLevelTrivialFormCocycle R U fun i y z => x.1 * f i y z + x.2 * g i y z := ⟨fun i y => u2_hc (hf.1 i y) (hg.1 i y) _ _, fun i y z r m => by simp only [hf.2.1 i y z r m, hg.2.1 i y z r m]; ring,
    fun i y u r m => by simp [hf.2.2.1 i y u r m, hg.2.2.1 i y u r m], fun i j o y z u => by rw [u2_cc T, ← hf.2.2.2 i j o y z u, ← hg.2.2.2 i j o y z u]⟩
  exact ⟨_, _, (hx 0).1.imp (by simp [·]) (by simp [·]), fun y => u2_b T hP hF (fun j o => (on j o).2) (h.1 0 y)
    (isNormFromAllLevels_of_extends T h (fun i y r m => by rw [← f2 i y r m, ← g2 i y r m]; ring) (fun i => (hx i).2) y)⟩
end ProPGrothendieck.SO.U
