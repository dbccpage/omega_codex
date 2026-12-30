import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part04
namespace ComplementsTheory
section
open scoped Matrix Classical Pointwise NumberField
open TB9 TC9 TotallyRealFieldSetting.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilGroupLocal
variable {n : ℕ} {b : Prop}
lemma Reps.conj' {Γ T : Type} [Group Γ] {S S' U : Subgroup Γ} {r : T → Γ} (h : Reps S U r) [hU : U.Normal]
    {s : Γ} (hs : ∀ x, s⁻¹ * x * s ∈ S' ↔ x ∈ S) : Reps S' U fun t => s⁻¹ * r t * s where
  mem t := (hs _).2 (h.mem t)
  ex x hx := by
    obtain ⟨t, ht⟩ := h.ex (s * x * s⁻¹) ((hs _).1 (by simpa [mul_assoc] using hx))
    exact ⟨t, by simpa [mul_assoc] using hU.conj_mem _ ht s⁻¹⟩
  inj t t' e := h.inj t t' (by simpa [mul_assoc] using hU.conj_mem _ e s)
lemma Reps.sum_sub' {Γ T T' : Type} [Group Γ] {S S' U : Subgroup Γ} {r : T → Γ} {r' : T' → Γ} [Fintype T]
    [Fintype T'] (h : Reps S U r) (h' : Reps S' U r') (hle : S' ≤ S) (hU : ∀ u ∈ S, u ∈ U → u ∈ S')
    (F : Γ → ℂ) (hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ U → F (s * u) = F s) (h0 : ∀ s ∈ S, s ∉ S' → F s = 0) :
    ∑ t, F (r t) = ∑ t, F (r' t) := by
  have := h.sum_sub h' hle hU (fun s => if s ∈ S then F s else 0)
    (fun s hs u hu hu' => by simp [hs, S.mul_mem hs hu, hF s hs u hu hu'])
    fun s hs => by split_ifs with e; exacts [h0 s e hs, rfl]
  simpa [h.mem, hle (h'.mem _)] using this
variable (hW : T.Weil) {x y : Pt} {s : G}
include hW
lemma mem_inertiaSubgroupOver_iff_deg_eq_zero {g} (hg : g ∈ x.W) : g ∈ InertiaSubgroupOver x.k x.P ↔ deg x.k x.P g = 0 := (hW.ker x g hg).1.symm
lemma IrreducibleWeilCharacter.avg (c : IrreducibleWeilCharacter x.k x.P) : ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ N : Fld, (Gal N).Normal →
    Gal N ≤ Gal N₀ → (∀ g, ∀ u ∈ InertiaSubgroupOver x.k x.P, u ∈ Gal N → c.1 (g * u) = c.1 g) ∧
    ∀ (T : Type) [Fintype T] (r : T → G), Reps (InertiaSubgroupOver x.k x.P) (Gal N) r → ∀ g ∈ x.W,
      ∑ t, c.1 (g * r t) = if IsUnramifiedWeilCharacter c then Fintype.card T * c.1 g else 0 := by
  obtain ⟨n, ρ, ⟨N₀, a1, a2⟩, a3, -, e⟩ := c.2
  refine ⟨N₀, a1, fun N hN hle => ⟨fun g u hu hu' => ?_, fun T _ r hr g hg => ?_⟩⟩
  · by_cases hg : g ∈ x.W
    · have := extendByZero_mul_left ρ ⟨g, hg⟩ u
      rw [extendByZero_of_mem₅ _ ((hW.le x).1 hu), a2 ⟨u, (hW.le x).1 hu⟩ hu (hle hu'), mul_one] at this
      rw [e, character_eq_trace_extendByZero, character_eq_trace_extendByZero, this, extendByZero_of_mem₅ _ hg]
    · rw [c.not_mem hg, c.not_mem (mt (Subgroup.mul_mem_cancel_right _ ((hW.le x).1 hu)).1 hg)]
  have hm := fun t => (hW.le x).1 (hr.mem t)
  split_ifs with h
  · rw [Finset.sum_congr rfl fun t _ => show c.1 (g * r t) = c.1 g by
      rw [h.val hW x hg, h.val hW x (mul_mem hg (hm t)), hW.mul x _ hg _ (hm t),
        (mem_inertiaSubgroupOver_iff_deg_eq_zero hW (hm t)).1 (hr.mem t), add_zero]]
    simp
  have hI : ∀ g : x.W, g ∈ (InertiaSubgroupOver x.k x.P).subgroupOf x.W ↔ dg hW x g = 1 := fun g => mem_inertiaSubgroupOver_iff_deg_eq_zero hW g.2
  have : ((InertiaSubgroupOver x.k x.P).subgroupOf x.W).Normal := ⟨fun a ha g => (hI _).2 (by simp [(hI _).1 ha])⟩
  have hr' : Reps ((InertiaSubgroupOver x.k x.P).subgroupOf x.W) ((Gal N).subgroupOf x.W) fun t => ⟨r t, hm t⟩ :=
    ⟨hr.mem, fun s hs => hr.ex s hs, hr.inj⟩
  rcases avg_irr hr' a3 fun u hu hu' => a2 u hu (hle hu') with h0 | h0
  · have : ∀ t, c.1 (g * r t) = (ρ ⟨g, hg⟩ * ρ ⟨r t, hm t⟩).trace := fun t => by
      rw [e, ← map_mul]; exact extendByZero_of_mem₅ _ (mul_mem hg (hm t))
    simp only [this, ← Matrix.trace_sum, ← Finset.mul_sum, h0, mul_zero, Matrix.trace_zero]
  · obtain rfl : n = 1 := a3.eq_one fun g g' => by
      rw [← map_mul, ← map_mul, ← one_mul (ρ (g' * g)), ← h0 (g * g' * g⁻¹ * g'⁻¹) ((hI _).2 (by simp)),
        ← map_mul]; simp
    exact absurd (fun g hg => by rw [e, ch, extendByZero_of_mem₅ _ ((hW.le x).1 hg), h0 _ hg]; simp) h
theorem unr_sum (h : Ov x y s) {f : ℕ} (f0 : 0 < f) (h2 : ∀ g ∈ y.W, deg x.k y.P g = f * deg y.k y.P g)
    (h3 : y.W.relIndex (WW x.k y.P) = (InertiaSubgroupOver y.k y.P).relIndex (InertiaSubgroupOver x.k y.P) * f) (a : IrreducibleWeilCharacter y.k y.P) {g}
    (hg : g ∈ x.W) : (((irreducibleDecomposition x.k x.P (conjRestrictCharacter x.W s⁻¹ (inducedCharacter₂ (WW x.k y.P) y.W a.1))).filter IsUnramifiedWeilCharacter).map
      fun c => c.1 g).sum = if IsUnramifiedWeilCharacter a ∧ (f : ℤ) ∣ deg x.k x.P g then
        f * a.1 (Phi y.k y.P) ^ (-(deg x.k x.P g / f)) else 0 := by
  obtain ⟨n, -, ha⟩ := a.isB (b := True)
  have e0 := (h.ind hW ha).sum_constituents_eq_of_isBoundedSmoothWeilCharacter
  generalize irreducibleDecomposition x.k x.P _ = M at e0
  obtain ⟨T, _, r, hr⟩ := h.reps hW
  choose Nc c1 c2 using fun c : IrreducibleWeilCharacter x.k x.P => c.avg hW
  obtain ⟨Na, a1, a2⟩ := a.avg hW
  obtain ⟨N₁, n1, -, n2⟩ := exists_big (fun c : M.toFinset => Nc c) fun c => c1 c
  obtain ⟨N₂, n3, -, n4, n5⟩ := exists_normal_gal_le_gal_both a1 y.fd
  obtain ⟨N, n6, hN, n7, n8⟩ := exists_normal_gal_le_gal_both n1 n3
  have := gal_finiteIndex_of_finiteDimensional n6
  obtain ⟨T₁, _, r₁, hr₁⟩ := exists_reps (InertiaSubgroupOver x.k x.P) (Gal N) inferInstance
  obtain ⟨T₂, _, r₂, hr₂⟩ := exists_reps (InertiaSubgroupOver y.k y.P) (Gal N) inferInstance
  obtain ⟨a3, a4⟩ := a2 N hN (n8.trans n4)
  have hIy : ∀ u ∈ InertiaSubgroupOver x.k y.P, u ∈ Gal N → u ∈ InertiaSubgroupOver y.k y.P := fun u a b => ⟨a.1, n5 (n8 b)⟩
  have hc : ∀ τ, Reps (InertiaSubgroupOver x.k y.P) (Gal N) fun t => (s⁻¹ * r τ)⁻¹ * r₁ t * (s⁻¹ * r τ) := fun τ =>
    hr₁.conj' fun z => by
      have h1 := (hW.le h.mid).2 (hr.mem τ)
      have h2 : Ov h.mid h.mid (r τ) := ⟨le_rfl, h1.2, (mem_Dec.1 h1.1).symm⟩
      have h3 := (h2.memI (g := s * z * s⁻¹)).symm.trans (h.memI (g := s * z * s⁻¹))
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h3 ⊢
      exact h3
  have L : ∑ t, (M.map fun c => c.1).sum (g * r₁ t) =
      Fintype.card T₁ * ((M.filter IsUnramifiedWeilCharacter).map fun c => c.1 g).sum := by
    simp only [multiset_map_sum_apply₂, ← Multiset.sum_map_sum]
    rw [Multiset.map_congr rfl fun c hc => (c2 c N hN (n7.trans (n2 ⟨c, Multiset.mem_toFinset.2 hc⟩))).2
      T₁ r₁ hr₁ g hg, ← Multiset.sum_map_mul_left]
    clear e0 n2
    induction M using Multiset.induction_on with
    | empty => simp
    | cons c M ih => by_cases e : IsUnramifiedWeilCharacter c <;> simp [e, ih]
  have R : ∀ τ, ∑ t, a.1 ((s⁻¹ * r τ)⁻¹ * (g * r₁ t) * (s⁻¹ * r τ)) =
      if IsUnramifiedWeilCharacter a ∧ (f : ℤ) ∣ deg x.k x.P g then
        Fintype.card T₂ * a.1 (Phi y.k y.P) ^ (-(deg x.k x.P g / f)) else 0 := fun τ => by
    have hu := (hW.le x).2 ((h.memW hW).1 (hr.mem τ))
    have k1 : (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) ∈ WW x.k y.P := (h.memW hW).2 (by
      simpa [mul_assoc] using (conj_D hW hu g).1.2 hg)
    have k2 : deg x.k y.P ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) = deg x.k x.P g := by
      rw [h.deg hW, ← (conj_D hW hu g).2]; simp [mul_assoc]
    have k3 : ∀ t, (s⁻¹ * r τ)⁻¹ * (g * r₁ t) * (s⁻¹ * r τ) = (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) *
      ((s⁻¹ * r τ)⁻¹ * r₁ t * (s⁻¹ * r τ)) := fun t => by group
    obtain ⟨r', hr', k4⟩ : ∃ r', Reps (InertiaSubgroupOver x.k y.P) (Gal N) r' ∧
      ∀ t, (s⁻¹ * r τ)⁻¹ * r₁ t * (s⁻¹ * r τ) = r' t := ⟨_, hc τ, fun _ => rfl⟩
    simp only [k3, k4]
    generalize (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) = z at k1 k2
    have hm := hW.mul h.mid
    have hI := fun g (hg : g ∈ InertiaSubgroupOver x.k y.P) => (hW.le h.mid).1 hg
    by_cases e : (f : ℤ) ∣ deg x.k x.P g
    · obtain ⟨j, hj⟩ := e
      have p1 : Phi y.k y.P ^ (-j) ∈ y.W := zpow_mem (hW.phi y).1 _
      have p2 : deg y.k y.P (Phi y.k y.P ^ (-j)) = j := by
        rw [weil_deg_zpow₂ hW y (hW.phi y).1, (hW.phi y).2.1]; simp
      have p3 : (Phi y.k y.P ^ (-j))⁻¹ * z ∈ InertiaSubgroupOver x.k y.P :=
        (mem_inertiaSubgroupOver_iff_deg_eq_zero hW (x := h.mid) (mul_mem (inv_mem (h.leW hW p1)) k1)).2 (by
          refine (hm _ (inv_mem (h.leW hW p1)) _ k1).trans ?_
          rw [weil_deg_inv hW h.mid (h.leW hW p1)]
          show -deg x.k y.P _ + deg x.k y.P _ = 0
          rw [h2 _ p1, p2, k2, hj]; simp)
      have := (hr'.mul_left p3).sum_sub' hr₂ h.leI hIy (fun u => a.1 (Phi y.k y.P ^ (-j) * u))
        (fun u _ v hv hv' => by rw [← mul_assoc, a3 _ v (hIy v hv hv') hv']) fun u hu hu' =>
          a.not_mem fun e => hu' ⟨hu.1, ((hW.le y).2 ((Subgroup.mul_mem_cancel_left _ p1).1 e)).2⟩
      simp only [← mul_assoc, mul_inv_cancel, one_mul] at this
      rw [this, a4 T₂ r₂ hr₂ _ p1, hj, Int.mul_ediv_cancel_left _ (by omega)]
      by_cases ha : IsUnramifiedWeilCharacter a
      · rw [if_pos ha, if_pos ⟨ha, j, rfl⟩, ha.val hW y p1, p2]
      · rw [if_neg ha, if_neg fun e => ha e.1]
    · rw [if_neg fun e' => e e'.2]
      refine Finset.sum_eq_zero fun t _ => a.not_mem fun e' => e ⟨deg y.k y.P (z * r' t), ?_⟩
      rw [← h2 _ e', ← k2]
      have := hm _ k1 _ (hI _ (hr'.mem t))
      rw [(mem_inertiaSubgroupOver_iff_deg_eq_zero hW (x := h.mid) (hI _ (hr'.mem t))).1 (hr'.mem t), add_zero] at this
      exact this.symm
  simp only [e0, h.ind_eq hW hr ha] at L
  rw [Finset.sum_comm, Finset.sum_congr rfl fun τ _ => R τ, Finset.sum_const, Finset.card_univ] at L
  obtain ⟨τ, -⟩ := hr.ex 1 (one_mem _)
  obtain ⟨t, -⟩ := hr₁.ex 1 (one_mem _)
  have c0 : (Fintype.card T₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨t⟩).ne'
  have cc : Fintype.card T * Fintype.card T₂ = Fintype.card T₁ * f := by
    have := Subgroup.relIndex_mul_relIndex (Gal N ⊓ InertiaSubgroupOver y.k y.P) _ _ inf_le_right h.leI
    rw [Subgroup.inf_relIndex_right, show Gal N ⊓ InertiaSubgroupOver y.k y.P = Gal N ⊓ InertiaSubgroupOver x.k y.P from
      le_antisymm (inf_le_inf_left _ h.leI) fun u hu => ⟨hu.1, hIy u hu.2 hu.1⟩,
      Subgroup.inf_relIndex_right] at this
    rw [hr.card, hr₂.card, (hc τ).card, h3, ← this]; ring
  refine mul_left_cancel₀ c0 (L.symm.trans ?_)
  split_ifs
  · rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, cc, Nat.cast_mul]
  · simp
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise
open TB9 TC9 ClassFieldAuxiliary IsDedekindDomain IntermediateField NumberField
namespace WeilGroupLocal
variable {l : ℕ} [hl : Fact l.Prime] {k : Fld} {P : Ideal AlgebraicIntegers₂}
lemma prim_pow_eq {ζ : Qb} {n : ℕ} (h : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (a b : ℕ) :
    ζ ^ a = ζ ^ b ↔ (a : ZMod n) = b := by
  have h' := h.isUnit_unit hn
  rw [ZMod.natCast_eq_natCast_iff, h'.eq_orderOf, ← pow_eq_pow_iff_modEq, Units.ext_iff]; simp
omit hl in
lemma root_int {z : Qb} {r p : ℕ} (hr : r ≠ 0) (hz : z ^ r = p) : ∃ y : AlgebraicIntegers₂, (y : Qb) = z ∧ y ^ r = p :=
  ⟨⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero hr) (hz ▸ isIntegral_natCast p)⟩, rfl,
    RingOfIntegers.ext hz⟩
omit hl in
lemma inertia_fixes_rootOfUnity₂ [P.IsMaximal] {r : ℕ} (hr : (r : AlgebraicIntegers₂) ∉ P) {z : Qb} (hz : z ^ r = 1) {g : G}
    (hg : g ∈ Ine P) : g z = z := by
  obtain ⟨y, rfl, hy⟩ := root_int (p := 1) (r := r) (z := z) (by rintro rfl; simp at hr) (by simpa using hz)
  exact congrArg (fun y : AlgebraicIntegers₂ => (y : Qb)) (inertia_smul_rootOfUnity hr (by simpa using hy) hg)
omit hl in
lemma frob_root [hP : P.IsMaximal] {r : ℕ} (hr : (r : AlgebraicIntegers₂) ∉ P) {z : Qb} (hz : z ^ r = 1) {g : G}
    (hg : IsFrob k P g) : g z = z ^ qq k P := by
  have r0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨y, rfl, hy⟩ := root_int (p := 1) r0 (by simpa using hz)
  rw [Nat.cast_one] at hy
  refine congrArg (fun y : AlgebraicIntegers₂ => (y : Qb)) (kummer_eq hr (y := y ^ qq k P) (y' := g • y)
    (fun h => hP.ne_top ?_) ?_ (hg.2 y))
  · exact (Ideal.eq_top_iff_one _).2 (hy ▸ P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ h) _
      (Nat.pos_of_ne_zero r0))
  · rw [← smul_pow', pow_right_comm, hy, smul_one, one_pow]
end WeilGroupLocal
end
section
open scoped NumberField Pointwise Topology
open TB9 TC9 ClassFieldAuxiliary IntermediateField
open IsNilpotent hiding pow_succ
namespace WeilGroupLocal
variable {l : ℕ} [hl : Fact l.Prime] {k N : Fld} {P : Ideal AlgebraicIntegers₂} {H : Subgroup G} {n : ℕ}
lemma isOpen_smul (x : AlgebraicIntegers₂) (Q : AlgebraicIntegers₂ → Prop) : IsOpen {g : G | Q (g • x)} := by
  refine isOpen_iff_mem_nhds.2 fun g hg => ?_
  have := fd_adjoin (x : Qb)
  have ho : IsOpen ((fun s => g⁻¹ * s) ⁻¹' (Gal ℚ⟮(x : Qb)⟯ : Set G)) :=
    (isOpen_Gal _).preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp)] with s hs
  have : (g⁻¹ * s) • x = x := NumberField.RingOfIntegers.ext (mem_Gal_adjoin.1 hs)
  rw [mul_smul, inv_smul_eq_iff] at this
  change Q (s • x); rw [this]; exact hg
end WeilGroupLocal
end
section
open scoped Matrix Classical Pointwise NumberField
open TB9 TC9 TotallyRealFieldSetting.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilGroupLocal
variable (hW : T.Weil) {x y : Pt} {s : G}
include hW
lemma unr_pow (h : Ov x y s) {f : ℕ} (f0 : 0 < f) (h2 : ∀ g ∈ y.W, deg x.k y.P g = f * deg y.k y.P g)
    (h3 : y.W.relIndex (WW x.k y.P) = (InertiaSubgroupOver y.k y.P).relIndex (InertiaSubgroupOver x.k y.P) * f) (a : IrreducibleWeilCharacter y.k y.P) (k : ℕ) :
    ((((irreducibleDecomposition x.k x.P (conjRestrictCharacter x.W s⁻¹ (inducedCharacter₂ (WW x.k y.P) y.W a.1))).filter IsUnramifiedWeilCharacter).map
      fun c => c.1 (Phi x.k x.P)).map (· ^ k)).sum =
      if IsUnramifiedWeilCharacter a ∧ f ∣ k then f * a.1 (Phi y.k y.P) ^ (k / f) else 0 := by
  have hd : deg x.k x.P (Phi x.k x.P ^ (k : ℤ)) = -k := by
    rw [weil_deg_zpow₂ hW x (hW.phi x).1, (hW.phi x).2.1]; simp
  have := unr_sum hW h f0 h2 h3 a (zpow_mem (hW.phi x).1 (k : ℤ))
  rw [Multiset.map_congr rfl fun c hc => (Multiset.of_mem_filter hc).val hW x (zpow_mem (hW.phi x).1 _),
    hd] at this
  simp only [neg_neg, zpow_natCast, dvd_neg, Int.natCast_dvd_natCast] at this
  rw [Multiset.map_map]
  refine this.trans ?_
  split_ifs with e
  · rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.2 e.2), neg_neg, ← Int.natCast_ediv, zpow_natCast]
  · rfl
lemma induced_unramified_and_trace_pow (h : Ov x y s) {f : ℕ} (f0 : 0 < f) (h2 : ∀ g ∈ y.W, deg x.k y.P g = f * deg y.k y.P g)
    (h3 : y.W.relIndex (WW x.k y.P) = (InertiaSubgroupOver y.k y.P).relIndex (InertiaSubgroupOver x.k y.P) * f)
    (h4 : (InertiaSubgroupOver y.k y.P).relIndex (InertiaSubgroupOver x.k y.P) = 1) (a : IndecomposableWeilDeligne y) (ha : (locOf y).unr a) :
    (∀ c ∈ weilDeligneInduction x y s a, (locOf x).unr c) ∧ ∀ k : ℕ, S10.trPow ((weilDeligneInduction x y s a).map (locOf x).ev) k
      = if f ∣ k then f * (locOf y).ev a ^ (k / f) else 0 := by
  have key := unr_pow hW h f0 h2 h3 a.1
  have hb := h.ind hW ha.2.isB
  have e0 := (multiset_map_sum_apply₂ _ _ 1).symm.trans ((congrFun hb.sum_constituents_eq_of_isBoundedSmoothWeilCharacter 1).trans hb.one)
  simp only [weilDeligneInduction, Multiset.map_map]
  generalize irreducibleDecomposition x.k x.P _ = M at key e0
  have e : M.filter IsUnramifiedWeilCharacter = M := by
    choose m m0 m1 using fun c : IrreducibleWeilCharacter x.k x.P => c.isB (b := False)
    have k0 := key 0
    simp only [ha.2, dvd_zero, and_self, if_true, pow_zero, Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul, mul_one, Nat.zero_div, Nat.cast_inj, Multiset.card_map] at k0
    rw [Multiset.map_congr rfl fun c _ => (m1 c).one, h3, h4, one_mul, mul_one,
      ← Function.comp_def Nat.cast m, ← Multiset.map_map, ← Nat.cast_multiset_sum, Nat.cast_inj] at e0
    have := Multiset.card_nsmul_le_sum (s := M.map m) (a := 1) fun b hb => by
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb; exact m0 c
    refine Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) ?_
    simpa [e0, k0] using this
  refine ⟨fun c hc => ?_, fun k => ?_⟩
  · obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.1 hc
    exact ⟨ha.1, Multiset.filter_eq_self.1 e c hc'⟩
  · have := key k
    rw [e] at this
    simpa [ha.2, S10.trPow, locOf] using this
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical WithZeroTopology Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace E
namespace F
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
abbrev PlaceCompletion₄ (v : HeightOneSpectrum (𝓞 K)) : Type := v.adicCompletion K
lemma cont_val (v : HeightOneSpectrum (𝓞 K)) : Continuous (Valued.v : PlaceCompletion₄ v → ℤᵐ⁰) :=
  Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective K)
variable {v : HeightOneSpectrum (𝓞 K)}
def od (a : (PlaceCompletion₄ v)ˣ) : ℤ := -log (Valued.v (a : PlaceCompletion₄ v))
lemma v_ne (a : (PlaceCompletion₄ v)ˣ) : Valued.v (a : PlaceCompletion₄ v) ≠ 0 := (Valuation.ne_zero_iff _).2 a.ne_zero
lemma completion_valued_eq_exp_neg_ord (a : (PlaceCompletion₄ v)ˣ) : Valued.v (a : PlaceCompletion₄ v) = exp (-od a) := by rw [od, neg_neg, exp_log (v_ne a)]
lemma completionOrd_mul (a b : (PlaceCompletion₄ v)ˣ) : od (a * b) = od a + od b := by
  simp only [od, Units.val_mul, map_mul, log_mul (v_ne a) (v_ne b)]; ring
lemma completionOrd_zpow (a : (PlaceCompletion₄ v)ˣ) (n : ℤ) : od (a ^ n) = n * od a := by
  simp [od, log_zpow]
lemma completionOrd_eq_iff {a : (PlaceCompletion₄ v)ˣ} {n : ℤ} : od a = n ↔ Valued.v (a : PlaceCompletion₄ v) = exp (-n) := by
  rw [completion_valued_eq_exp_neg_ord, exp_inj, neg_inj]
lemma ex_pi (v : HeightOneSpectrum (𝓞 K)) : ∃ π : (PlaceCompletion₄ v)ˣ, od π = 1 := by
  obtain ⟨p, hp⟩ := exists_unif v
  exact ⟨Units.mk0 p (by rintro rfl; exact exp_ne_zero (hp.symm.trans (map_zero _))), completionOrd_eq_iff.2 hp⟩
def CompletionUnitGroup (v : HeightOneSpectrum (𝓞 K)) : Subgroup (PlaceCompletion₄ v)ˣ where
  carrier := {a | od a = 0}
  one_mem' := by simp [od]
  mul_mem' {a b} ha hb := by simp_all [completionOrd_mul]
  inv_mem' {a} ha := by rw [Set.mem_setOf_eq, ← zpow_neg_one, completionOrd_zpow, ha, mul_zero]
lemma mem_completionUnitGroup_iff_ord {a : (PlaceCompletion₄ v)ˣ} : a ∈ CompletionUnitGroup v ↔ od a = 0 := Iff.rfl
lemma mem_completionUnitGroup_iff_valued {a : (PlaceCompletion₄ v)ˣ} : a ∈ CompletionUnitGroup v ↔ Valued.v (a : PlaceCompletion₄ v) = 1 := by rw [mem_completionUnitGroup_iff_ord, completionOrd_eq_iff]; rfl
lemma isOpen_completionUnitGroup (v : HeightOneSpectrum (𝓞 K)) : IsOpen (CompletionUnitGroup v : Set (PlaceCompletion₄ v)ˣ) := by
  have : (CompletionUnitGroup v : Set (PlaceCompletion₄ v)ˣ) = (fun a : (PlaceCompletion₄ v)ˣ => Valued.v (a : PlaceCompletion₄ v)) ⁻¹' {1} := Set.ext fun _ => mem_completionUnitGroup_iff_valued
  rw [this]
  exact (WithZeroTopology.isOpen_iff.2 (.inl (by simp))).preimage ((cont_val v).comp Units.continuous_val)
end F
end E
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 IsDedekindDomain NumberField Module
noncomputable section
namespace WeilGroupLocal
lemma idem_trace {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [IsNoetherianRing R] (f : M →ₗ[R] M)
    (hf : IsIdempotentElem f) (h0 : f ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ r ≤ finrank R M ∧ LinearMap.trace R M f = r := by
  have hp : LinearMap.IsProj (LinearMap.range f) f := LinearMap.IsIdempotentElem.isProj_range f hf
  have hc := hp.isCompl
  let e := Submodule.prodEquivOfIsCompl _ _ hc
  have : Module.Projective R (LinearMap.range f) := Module.Projective.of_split
    (e.toLinearMap ∘ₗ LinearMap.inl R _ _) (LinearMap.fst R _ _ ∘ₗ e.symm.toLinearMap) (by ext; simp)
  have : Module.Projective R (LinearMap.ker f) := Module.Projective.of_split
    (e.toLinearMap ∘ₗ LinearMap.inr R _ _) (LinearMap.snd R _ _ ∘ₗ e.symm.toLinearMap) (by ext; simp)
  have : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  refine ⟨_, Nat.pos_of_ne_zero fun h => h0 ?_, ?_, hp.trace⟩
  · rw [Module.finrank_eq_zero_iff_of_free] at h
    rwa [Submodule.subsingleton_iff_eq_bot, LinearMap.range_eq_bot] at h
  · rw [← e.finrank_eq, Module.finrank_prod]; omega
lemma trace_not_dvd {O : Type} [CommRing O] [Module.Free ℤ O] [Module.Finite ℤ O] {p k : ℕ}
    (hp : p.Prime) (hk : finrank ℤ O ≤ k) {x y : O} (h : x * x - x = (p : O) ^ k * y)
    (hx : ¬ (p : O) ^ k ∣ x) : ¬ (p : ℤ) ^ k ∣ Algebra.trace ℤ O x := by
  have := Fact.mk hp
  have hk0 : k ≠ 0 := by rintro rfl; simp at hx
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk0 hp.one_lt⟩
  have : IsLocalRing (ZMod (p ^ k)) :=
    IsLocalRing.of_surjective' (PadicInt.toZModPow k) (ZMod.ringHom_surjective _)
  let b := Module.Free.chooseBasis ℤ O
  let ψ : O →+* Matrix _ _ (ZMod (p ^ k)) :=
    (Int.castRingHom (ZMod (p ^ k))).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
  have h1 : ψ x * ψ x = ψ x := by
    rw [← sub_eq_zero, ← map_mul, ← map_sub, h, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
      ← map_natCast (algebraMap (ZMod (p ^ k)) _), ZMod.natCast_self]; simp
  obtain ⟨r, r0, r1, r2⟩ := idem_trace (Matrix.toLin' (ψ x))
    (by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h1]) (fun e => hx (by
      rw [map_eq_zero_iff _ Matrix.toLin'.injective] at e
      have e1 : ∀ j, (p : O) ^ k ∣ x * b j := fun j => by
        rw [← b.sum_repr (x * b j)]
        refine Finset.dvd_sum fun i _ => ?_
        have := congrFun (congrFun e i) j
        simp only [ψ, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
          eq_intCast, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.leftMulMatrix_eq_repr_mul,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at this
        obtain ⟨c, hc⟩ := this
        rw [hc, zsmul_eq_mul]; push_cast
        exact (dvd_mul_right _ _).mul_right _
      rw [← mul_one x, ← b.sum_repr 1, Finset.mul_sum]
      exact Finset.dvd_sum fun j _ => by
        rw [mul_smul_comm, zsmul_eq_mul]; exact (e1 j).mul_left _))
  intro hd
  rw [Matrix.trace_toLin'_eq] at r2
  have h2 : (ψ x).trace = ((Algebra.trace ℤ O x : ℤ) : ZMod (p ^ k)) := by
    rw [Algebra.trace_eq_matrix_trace b]; simp [ψ, Matrix.trace]
  rw [h2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast hd), eq_comm,
    ZMod.natCast_eq_zero_iff] at r2
  rw [Module.finrank_pi, ← Module.finrank_eq_card_chooseBasisIndex] at r1
  have := Nat.le_of_dvd r0 r2
  have := Nat.lt_pow_self (n := k) hp.one_lt
  omega
lemma diff_dvd (K : Type) [Field K] [NumberField K] {N k : ℕ} (hk : finrank ℚ K ≤ k)
    (h : ∀ (P : Ideal (𝓞 K)) (_ : P.IsPrime), ¬ Algebra.IsUnramifiedAt ℤ P →
      ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (p : 𝓞 K) ∈ P) :
    differentIdeal ℤ (𝓞 K) ∣ Ideal.span {(N : 𝓞 K) ^ k} := by
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot]
  intro P hP
  have hPp : P.IsPrime := Ideal.isPrime_of_prime hP
  by_cases hu : Algebra.IsUnramifiedAt ℤ P
  · rw [emultiplicity_eq_zero.2 (not_dvd_differentIdeal_iff.2 hu)]; exact zero_le
  obtain ⟨p, hp, hpN, hpP⟩ := h P hPp hu
  have hne : Ideal.span {(p : 𝓞 K) ^ k} ≠ 0 := by simp [hp.ne_zero]
  obtain ⟨a, Q, hQ, e⟩ := WfDvdMonoid.max_power_factor hne hP.irreducible
  have hmax : P.IsMaximal := hPp.isMaximal hP.ne_zero
  have hk0 : k ≠ 0 := by have := finrank_pos (R := ℚ) (M := K); omega
  have hc : IsCoprime (P ^ a) Q := IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.2 (by
    by_contra hc
    exact hQ (Ideal.dvd_iff_le.2 ((hmax.eq_of_le hc le_sup_left) ▸ le_sup_right))))
  obtain ⟨u, hu, x, hx, hux⟩ := Ideal.isCoprime_iff_exists.1 hc
  have ha : a ≠ 0 := by
    rintro rfl
    refine hQ (Ideal.dvd_iff_le.2 ?_)
    rw [pow_zero, one_mul] at e
    rw [← e, Ideal.span_singleton_le_iff_mem]
    exact P.pow_mem_of_mem hpP k (Nat.pos_of_ne_zero hk0)
  have h1 : x * x - x ∈ Ideal.span {(p : 𝓞 K) ^ k} := by
    rw [e, show x * x - x = -(u * x) by linear_combination x * hux]
    exact neg_mem (Ideal.mul_mem_mul hu hx)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h1
  have h2 := trace_not_dvd hp (by rwa [RingOfIntegers.rank]) hy (fun hd => hPp.ne_top (by
    rw [Ideal.eq_top_iff_one, ← hux]
    exact P.add_mem (Ideal.pow_le_self ha hu)
      (P.mem_of_dvd hd (P.pow_mem_of_mem hpP k (Nat.pos_of_ne_zero hk0)))))
  have h3 := not_dvd_differentIdeal_of_intTrace_not_mem ℤ (p := Ideal.span {(p : ℤ) ^ k}) (P ^ a) Q
    (by rw [← e, Ideal.map_span]; simp) x hx
    (by rwa [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton])
  refine (emultiplicity_lt_iff_not_dvd.2 h3).le.trans (le_emultiplicity_of_pow_dvd ?_)
  refine (Dvd.intro _ e.symm).trans ?_
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow_of_dvd (Nat.cast_dvd_cast hpN) k
lemma unram_int (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] (h : Ine P ≤ Gal k) :
    Algebra.IsUnramifiedAt ℤ (P.under (𝓞 k)) := by
  have h1 := (unramAt_iff k P).1 h
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := Rat.ringOfIntegersEquiv.symm) (by simp))
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) (P.under (𝓞 k)) := Ideal.ramificationIdx_eq_one_iff.1 h1
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) _
theorem hermite : TC9.Hermite := by
  intro k B n hk
  obtain ⟨m, hm, h⟩ := ram_finite k
  let N := m * ∏ p ∈ B.filter Nat.Prime, p
  have hN : 0 < N := Nat.mul_pos (Nat.pos_of_ne_zero hm)
    (Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos)
  let d := finrank ℚ k * n
  have hf := NumberField.finite_of_discr_bdd Qb ((N ^ d) ^ d)
  have := hf.to_subtype
  refine ⟨⨆ K : hf.toFinset, K.1.1, ?_, fun Ω hΩ hle hr hu => ?_⟩
  · have : ∀ K : hf.toFinset, FiniteDimensional ℚ K.1.1 := fun K => K.1.2
    infer_instance
  have := nf Ω
  have hd : finrank ℚ Ω ≤ d := by
    rw [← IntermediateField.finrank_bot_mul_relfinrank hle]
    exact Nat.mul_le_mul_left _ hr
  have h1 := diff_dvd Ω (N := N) hd fun Q hQ hn => by
    have hQ0 : Q ≠ ⊥ := fun e => hn (by
      subst e
      exact not_dvd_differentIdeal_iff.1 fun e => differentIdeal_ne_bot (zero_dvd_iff.1 e))
    have := hQ.isMaximal hQ0
    obtain ⟨P, hP, rfl⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₂) Q (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 Ω) AlgebraicIntegers₂)).1
        (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
    by_contra hc
    push Not at hc
    refine hn (unram_int Ω P fun g hg => hu P hP (fun p hp hpp hpP => ?_) ⟨hg, h P (fun hmP => ?_) hg⟩)
    · exact hc p hpp ((Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, hpp⟩)).mul_left _)
        ((nat_mem_under Ω P p).2 hpP)
    · obtain ⟨p, hp, hpP⟩ := exists_prime_mem hm hmP
      exact hc p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).mul_right _)
        ((nat_mem_under Ω P p).2 hpP)
  have h2 := map_dvd Ideal.absNorm h1
  rw [NumberField.absNorm_differentIdeal Ω, ← Nat.cast_pow, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at h2
  have h3 := (Nat.le_of_dvd (by positivity) h2).trans (Nat.pow_le_pow_right (by positivity) hd)
  refine le_iSup (fun K : hf.toFinset => K.1.1) ⟨⟨Ω, hΩ⟩, ?_⟩
  rw [Set.Finite.mem_toFinset]
  show |discr Ω| ≤ _
  rw [Int.abs_eq_natAbs]; exact_mod_cast h3
end WeilGroupLocal
end
end
section
open scoped Classical Matrix WithZeroTopology
open Finset TB9 TC9 MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace E
variable {x y : Pt}
def om (x : Pt) (s : ℂ) : x.Kˣ →* ℂˣ where
  toFun a := Units.mk0 ((x.q : ℂ) ^ (-(F.od a : ℂ) * s)) fun e => q_ne weil x ((Complex.cpow_eq_zero_iff _ _).1 e).1
  map_one' := by ext; simp [F.od]
  map_mul' a b := by
    ext; simp only [F.completionOrd_mul, Units.val_mk0, Units.val_mul]
    rw [← Complex.cpow_add _ _ (q_ne weil x)]; congr 1; push_cast; ring
theorem coe_unramifiedQuasiCharacter (s a) : (om x s a : ℂ) = (x.q : ℂ) ^ (-(F.od a : ℂ) * s) := rfl
theorem unramifiedQuasiCharacter_unit (s) {a : x.Kˣ} (h : Valued.v (a : x.K) = 1) : om x s a = 1 := by
  ext; simp [coe_unramifiedQuasiCharacter, F.mem_completionUnitGroup_iff_ord.1 (F.mem_completionUnitGroup_iff_valued.2 h)]
theorem continuous_unramifiedQuasiCharacter (s) : Continuous (om x s) :=
  continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr (by
    filter_upwards [(F.isOpen_completionUnitGroup x.v).mem_nhds (one_mem _)] with a ha
    rw [unramifiedQuasiCharacter_unit s (F.mem_completionUnitGroup_iff_valued.1 ha)]))
theorem weilCharacter_mul_unramifiedQuasiCharacter (hR : T.Rec) (χ : x.Kˣ →* ℂˣ) (s) : chQ x (χ * om x s) = chQ x χ * nrm x.k x.P s := by
  funext g
  by_cases hg : g ∈ x.W
  · lift g to x.W using hg
    have : F.od (localWeilReciprocity x g) = -deg x.k x.P g := F.completionOrd_eq_iff.2 (by rw [hR.val, neg_neg])
    simp [chQ, coe_unramifiedQuasiCharacter, this, nrm]
  · simp [chQ, extendByZero_of_not_mem₂ _ hg]
theorem conductor_mul_unramifiedQuasiCharacter (χ : x.Kˣ →* ℂˣ) (s) : cond x (χ * om x s) = cond x χ := by
  unfold cond
  congr 1; ext m
  exact forall_congr' fun u => forall_congr' fun h => by simp [unramifiedQuasiCharacter_unit s h]
theorem tate_mul_unramifiedQuasiCharacter (χ : x.Kˣ →* ℂˣ) (ψ dx s) : tate x (χ * om x s) ψ dx =
    tate x χ ψ dx * (((x.q : ℝ) ^ (-(cond x χ + nPsi x ψ : ℤ)) : ℝ) : ℂ) ^ s := by
  have hq : ∀ m : ℤ, (((x.q : ℝ) ^ m : ℝ) : ℂ) ^ s = (x.q : ℂ) ^ (m * s) := fun m => by
    rw [← Real.rpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
      Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
  rw [hq]
  unfold tate
  rw [conductor_mul_unramifiedQuasiCharacter]
  split_ifs with h
  · have : F.od (Classical.epsilon fun π : x.Kˣ => x.Unif π) = 1 := F.completionOrd_eq_iff.2
      (Classical.epsilon_spec (p := fun π : x.Kˣ => x.Unif π)
        ((F.ex_pi x.v).imp fun π h => F.completionOrd_eq_iff.1 h))
    rw [MonoidHom.mul_apply, Units.val_mul, coe_unramifiedQuasiCharacter, this, h, mul_right_comm _ _ (x.q : ℂ), mul_zpow,
      ← Complex.cpow_int_mul]
    rw [mul_right_comm]; congr 2; push_cast; ring
  · have : BorelSpace x.K := ⟨rfl⟩
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (isClosed_eq (F.cont_val x.v) continuous_const).measurableSet fun z hz => ?_
    have h0 : z ≠ 0 := by rintro rfl; exact exp_ne_zero (hz.symm.trans (map_zero _))
    have : F.od (Units.mk0 z h0) = -(cond x χ + nPsi x ψ : ℤ) := F.completionOrd_eq_iff.2 (by rw [neg_neg]; exact hz)
    simp only [dif_neg h0, MonoidHom.mul_apply, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, coe_unramifiedQuasiCharacter, this]
    rw [← Complex.cpow_neg, mul_right_comm]; congr 2; push_cast; ring
variable (hD : DeligneEpsilonExistsUnique) (hR : T.Rec) (hP : T.Psi) (hT : T.TrGood) {ψ : AddChar x.K Circle} {dx : Measure x.K}
include hD
omit hD in
theorem liesOver_one_of_le (h : x.FieldWithPlaceLe y) : Ov x y 1 := ⟨h.1, one_mem _, by simp [h.2]⟩
omit hD in
theorem inducedCharacter_mul_weilNorm (h : x.FieldWithPlaceLe y) {n θ} (hθ : IsCh y.k y.P n θ) (s) :
    inducedCharacter₂ x.W y.W (θ * nrm y.k y.P s) = inducedCharacter₂ x.W y.W θ * nrm x.k x.P s := by
  funext g
  by_cases hg : g ∈ x.W
  swap; · simp [inducedCharacter₂, extendByZero_of_not_mem₂ _ hg]
  simp only [inducedCharacter₂, extendByZero_of_mem₅ _ hg, Pi.mul_apply]
  have := (weil.sub x y h).2.choose_spec.2.2.2.1
  have : Fintype (x.W ⧸ y.W.subgroupOf x.W) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases h2 : ((t.out⁻¹ * ⟨g, hg⟩ * t.out : x.W) : G) ∈ y.W
  · rw [(liesOver_one_of_le h).nrm weil s h2]
    simp [nrm_conj weil s ((weil.le x).2 t.out.2)]
  · rw [(isSmoothWeilCharacter_iff.1 hθ).not_mem h2]; simp
end E
end WeilGroupLocal
end
end
section
open scoped NumberField
open IsDedekindDomain TB9
namespace WeilGroupLocal
def Chevalley : Prop := ∀ (k : Fld) [NumberField k] (S B : Finset (HeightOneSpectrum (𝓞 k))) (n : ℕ),
  0 < n → ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ ∀ u : kˣ,
    (∀ v ∉ S, v.valuation k (u : k) = 1) → (∀ t ∈ T, t.valuation k ((u : k) - 1) < 1) →
    ∃ b : kˣ, (∀ v ∉ S, v.valuation k (b : k) = 1) ∧ u = b ^ n
end WeilGroupLocal
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField
noncomputable section
namespace IdelicClassFields
abbrev Pl (k : Type) [Field k] [NumberField k] : Type := HeightOneSpectrum (𝓞 k)
section
variable {k : Type} [Field k] [NumberField k] {A : Type} [CommGroup A]
def C0 (k : Type) [Field k] [NumberField k] : Subgroup (IdeleGroup₂ k) where
  carrier := {a | a.2 = 1 ∧ ∀ v, 0 < (a.1.1 v : ℝ)}
  one_mem' := ⟨rfl, fun _ => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun v => by simpa using mul_pos (ha.2 v) (hb.2 v)⟩
  inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun v => by simpa using ha.2 v⟩
def IsOpenKernelHeckeCharacter (ω : IdeleGroup₂ k →* A) : Prop := IsOpen (ω.ker : Set (IdeleGroup₂ k)) ∧ ∀ u, ω (principalIdele₃ k u) = 1
def UnrAt (ω : IdeleGroup₂ k →* A) (v : Pl k) : Prop := ∀ u ∈ LocalUnitGroup v, ω (atI v u) = 1
end
def IdelicNormGroup (k L : Fld) [NumberField k] : Subgroup (IdeleGroup₂ k) := Subgroup.closure (NmI k L) ⊔ (principalIdele₃ k).range
def IsArt (k : Fld) [NumberField k] {A : Type} [CommGroup A] (χ : Gal k →* A) (ω : IdeleGroup₂ k →* A) : Prop :=
  IsOpenKernelHeckeCharacter ω ∧ ∀ (v : Pl k) (P : Ideal AlgebraicIntegers₂), P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
    (∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1) → ∀ φ : Gal k, IsFrob k P φ → ∀ a, ω (atI v a) = χ φ ^ od a
def IsCyclicQuotient (H H' : Subgroup G) : Prop := ∃ σ ∈ H, ∀ g ∈ H, ∃ n : ℤ, (σ ^ n)⁻¹ * g ∈ H'
def NmS (x y : Pt) : Subgroup x.Kˣ := Subgroup.closure (x.LocalNormSet y)
def ContainsRootsOfUnity (k : Fld) (n : ℕ) : Prop := ∀ z : Qb, z ^ n = 1 → z ∈ k
namespace T
def WeakApproximation₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (Z : Subgroup (IdeleGroup₂ k)) (S : Finset (Pl k)),
  IsOpen (Z : Set (IdeleGroup₂ k)) → (principalIdele₃ k).range ≤ Z → (∀ v ∉ S, ∀ b, atI v b ∈ Z) → Z = ⊤
def OpenSub : Prop := ∀ (k : Type) [Field k] [NumberField k] (Z : Subgroup (IdeleGroup₂ k)), IsOpen (Z : Set (IdeleGroup₂ k)) →
  C0 k ≤ Z ∧ (∃ S : Finset (Pl k), ∀ a : IdeleGroup₂ k, a.1 = 1 → (∀ v, evI v a ∈ LocalUnitGroup v) → (∀ v ∈ S, evI v a = 1) → a ∈ Z) ∧
  ((principalIdele₃ k).range ≤ Z → Z.FiniteIndex) ∧
  ∀ a : IdeleGroup₂ k, (∀ v, atI v (evI v a) ∈ Z) → (∀ v, atR v (a.1.1 v) ∈ Z) → a ∈ Z
def IsIdelicNorm {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) (n : IdeleGroup₂ L →* IdeleGroup₂ k) : Prop := Continuous n ∧
  (∀ (u : Lˣ) (a : kˣ), (letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; (a : k) = Algebra.norm k (u : L)) →
    n (principalIdele₃ L u) * (principalIdele₃ k a)⁻¹ ∈ C0 k) ∧
  (∀ v, ∀ w ∈ placesOver₂ h v, ∀ (b : (ptV L w).Kˣ) (a : (ptV k v).Kˣ), (a : (ptV k v).K) = (ptV k v).nm (ptV L w) b →
    n (atI w b) = atI v a) ∧
  (∀ w b, n (atR w b) = atR (reBelow h w) b) ∧ (∀ z, n ((1, z), 1) = 1) ∧
  (GalOver k L → ∀ a, a ∈ NmI k L ↔ a ∈ n.range ⊔ C0 k)
def IdelicNormExistence : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L), ∃ n, IsIdelicNorm h n
def NormGroupProperties : Prop := ∀ (k L : Fld) [NumberField k], FiniteDimensional ℚ L → GalOver k L →
  IsOpen (IdelicNormGroup k L : Set (IdeleGroup₂ k)) ∧ ∀ a, a ∈ IdelicNormGroup k L ↔ ∃ u, ∃ b ∈ NmI k L, a = principalIdele₃ k u * b
def HerbrandMultiplicativity : Prop := ∀ (M' M M'' : Type) [CommGroup M'] [CommGroup M] [CommGroup M''] (i : M' →* M) (p : M →* M'')
  (f' g' : M' →* M') (f g : M →* M) (f'' g'' : M'' →* M''), Function.Injective i → Function.Surjective p →
  i.range = p.ker → f.comp g = 1 → g.comp f = 1 → i.comp f' = f.comp i → i.comp g' = g.comp i →
  p.comp f = f''.comp p → p.comp g = g''.comp p →
  let a' := g'.range.relIndex f'.ker; let b' := f'.range.relIndex g'.ker
  let a := g.range.relIndex f.ker; let b := f.range.relIndex g.ker
  let a'' := g''.range.relIndex f''.ker; let b'' := f''.range.relIndex g''.ker
  (a' * b' ≠ 0 → a'' * b'' ≠ 0 → a * b ≠ 0) ∧ (a' * b' ≠ 0 → a * b ≠ 0 → a'' * b'' ≠ 0) ∧
  (a * b ≠ 0 → a'' * b'' ≠ 0 → a' * b' ≠ 0) ∧
  (a' * b' ≠ 0 → a'' * b'' ≠ 0 → a * (b' * b'') = b * (a' * a'')) ∧ (Finite M → a = b ∧ a ≠ 0)
def LocGal : Prop := ∀ x y : Pt, x.FieldWithPlaceLe y → (∀ g ∈ x.D, ∀ h ∈ y.D, g * h * g⁻¹ ∈ y.D) → ∀ f, x.IsExt y f →
  letI := f.toAlgebra; IsGalois x.K y.K ∧ ∃ r : x.D →* (y.K ≃ₐ[x.K] y.K), Function.Surjective r ∧
    (∀ g, r g = 1 ↔ (g : G) ∈ y.D) ∧ (∀ g b, Valued.v (r g b) = Valued.v b) ∧
    ∀ (g : x.D) (a b : y.k), (b : Qb) = (g : G) a → r g (algebraMap y.k y.K a) = algebraMap y.k y.K b
def LocCyc : Prop := ∀ x y : Pt, x.IsAbelianLocalExtension y → IsCyclicQuotient x.D y.D → (NmS x y).index = y.D.relIndex x.D
def LocUnr : Prop := ∀ x y : Pt, x.FieldWithPlaceLe y → InertiaSubgroupOver x.k x.P ≤ y.D → ∀ u ∈ LocalUnitGroup x.v, u ∈ x.LocalNormSet y
def LocAb : Prop := ∀ x y : Pt, x.IsAbelianLocalExtension y → (NmS x y).index ≤ y.D.relIndex x.D ∧ (NmS x y).index ≠ 0
def LocalNormSubgroupOpen : Prop := ∀ x y : Pt, x.FieldWithPlaceLe y → (NmS x y : Set x.Kˣ) = x.LocalNormSet y ∧ IsOpen (x.LocalNormSet y) ∧
  (y.D = x.D → x.LocalNormSet y = Set.univ) ∧ ∀ y', x.FieldWithPlaceLe y' → y'.D ≤ y.D → x.LocalNormSet y' ⊆ x.LocalNormSet y
def LocPow : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (m : (AdicCompletionAt v)ˣ), (m : AdicCompletionAt v) = n →
  (powMonoidHom n : (AdicCompletionAt v)ˣ →* (AdicCompletionAt v)ˣ).range.index =
    n * Nat.card {z : AdicCompletionAt v // z ^ n = 1} * Ideal.absNorm v.asIdeal ^ (od m).toNat
def FirstNormIndexInequality : Prop := ∀ (k L : Fld) [NumberField k], AbG k L → IsCyclicQuotient (Gal k) (Gal L) →
  (Gal L).relIndex (Gal k) ≤ (IdelicNormGroup k L).index
def HasseF : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L), AbG k L → IsCyclicQuotient (Gal k) (Gal L) →
  (IdelicNormGroup k L).index ≤ (Gal L).relIndex (Gal k) → ∀ a : kˣ, principalIdele₃ k a ∈ NmI k L →
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; ∃ b : L, Algebra.norm k b = a
def SUnitPowerIndex : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (Pl k)) (n : ℕ) (U : Subgroup kˣ), 0 < n → ContainsRootsOfUnity k n →
  (∀ u, u ∈ U ↔ ∀ v ∉ S, v.valuation k (u : k) = 1) →
  (U.map (powMonoidHom n)).relIndex U = n ^ (S.card + Fintype.card (InfinitePlace k))
def SecondNormIndexInequality : Prop := ∀ (k L : Fld) [NumberField k], FiniteDimensional ℚ L → GalOver k L →
  (IdelicNormGroup k L).index ≤ (Gal L).relIndex (Gal k)
def Recip : Prop := ∀ (k L : Fld) [NumberField k], AbG k L → ∀ (A : Type) [CommGroup A] (χ : Gal k →* A),
  (∀ g, χ g = 1 ↔ (g : G) ∈ Gal L) → ∃ ω, IsArt k χ ω ∧ ω.ker = IdelicNormGroup k L ∧ ω.range = χ.range
def KummerExistence : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ), 0 < n → ContainsRootsOfUnity k n → ∀ U : Subgroup (IdeleGroup₂ k),
  IsOpen (U : Set (IdeleGroup₂ k)) → (principalIdele₃ k).range ≤ U → (∀ a : IdeleGroup₂ k, a ^ n ∈ U) → ∃ L, AbG k L ∧ IdelicNormGroup k L ≤ U
def KummerExtensionLocalProperties : Prop := ∀ (k L : Fld) [NumberField k] (n : ℕ), 0 < n → ContainsRootsOfUnity k n → AbG k L → (∀ g ∈ Gal k, g ^ n ∈ Gal L) →
  (∀ (v : Pl k) (P : Ideal AlgebraicIntegers₂), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → (∀ b, atI v b ∈ IdelicNormGroup k L) →
    TC9.loc k P ≤ Gal L) ∧
  ∀ v c, IsConjAt k v.1 c → atR v (-1) ∈ IdelicNormGroup k L → c ∈ Gal L
def LocGlob : Prop := ∀ (x y : Pt), x.FieldWithPlaceLe y → AbG x.k y.k → ∀ (A : Type) [CommGroup A] (χ : Gal x.k →* A)
  (ω : IdeleGroup₂ x.k →* A), (∀ g, χ g = 1 ↔ (g : G) ∈ Gal y.k) → IsArt x.k χ ω →
  (∀ b, ω (atI x.v b) = 1 ↔ b ∈ x.LocalNormSet y) ∧
  ∀ z, (∃ b, ω (atI x.v b) = z) ↔ ∃ g : Gal x.k, (g : G) ∈ x.D ∧ χ g = z
def RealGlob : Prop := ∀ (k L : Fld) [NumberField k], AbG k L → ∀ (A : Type) [CommGroup A] (χ : Gal k →* A)
  (ω : IdeleGroup₂ k →* A), (∀ g, χ g = 1 ↔ (g : G) ∈ Gal L) → IsArt k χ ω →
  ∀ v (c : Gal k), IsConjAt k v.1 c → ω (atR v (-1)) = χ c
end T
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilGroupLocal
namespace L
open F
variable {x y z : Pt} {φ : x.Kˣ →* Ab x.D} {ψ : y.Kˣ →* Ab y.D}
lemma D_le (h : x.FieldWithPlaceLe y) : y.D ≤ x.D := (ab_D h).le.trans inf_le_left
lemma ab_incl (h : x.FieldWithPlaceLe y) {a b : y.D} (e : toAb a = toAb b) {a' b' : x.D} (ea : (a' : G) = a)
    (eb : (b' : G) = b) : toAb a' = toAb b' := by
  rw [← inv_mul_eq_one, ← toAb_inv, ← toAb_mul]
  by_contra hn
  obtain ⟨z, hz, m⟩ := exists_abelian_not_mem_of_toAb_ne_one hn
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ea, eb] at m
  exact m (mem_of_toAb (N := z.k) ((inf_le_inf_right _ (D_le h)).trans (ab_D hz.1).ge)
    (fun a ha b hb => hz.2 a (D_le h ha) b (D_le h hb)) e)
lemma lift (h : x.FieldWithPlaceLe y) (a : y.D) : ∃ a' : x.D, (a' : G) = a := ⟨⟨a, D_le h a.2⟩, rfl⟩
lemma mem_decomposition_of_artin_localNorm (hφ : IsPhiL x φ) (hψ : IsPhiL y ψ) (h : x.FieldWithPlaceLe y) {a : x.Kˣ} {b : y.Kˣ}
    (e : (a : x.K) = x.nm y b) {σ : y.D} {τ : x.D} (hσ : ψ b = toAb σ) (hτ : φ a = toAb τ)
    (hz : x.IsAbelianLocalExtension z) (m : (σ : G) ∈ z.D) : (τ : G) ∈ z.D := by
  let t := ptP (y.k ⊔ z.k) inferInstance y.P y.max
  have l1 : y.FieldWithPlaceLe t := ⟨le_sup_left, rfl⟩
  have l2 : z.FieldWithPlaceLe t := ⟨le_sup_right, hz.1.2.symm.trans h.2⟩
  have key : ∀ g ∈ y.D, g ∈ z.D → g ∈ t.D := fun g a b => ⟨a.1, mem_Gal_sup.2 ⟨a.2, b.2⟩⟩
  obtain ⟨c, hc⟩ := ((hψ.2 t ⟨l1, fun a ha b hb => key _ ((ab_self y).2 a ha b hb)
    (hz.2 a (D_le h ha) b (D_le h hb))⟩).1 b σ hσ).1 (key _ σ.2 m)
  obtain ⟨n, hn⟩ := exists_localNorm_monoidHom l2
  exact ((hφ.2 z hz).1 a τ hτ).2 ⟨n c, by rw [e, hc, hn, localNorm_trans h l1, localNorm_trans hz.1 l2]⟩
lemma ab_conj (hz : x.IsAbelianLocalExtension z) {g n : G} (hg : g ∈ x.D) (hn : n ∈ z.D) : g * n * g⁻¹ ∈ z.D := by
  simpa using mul_mem (hz.2 g hg n (D_le hz.1 hn)) hn
lemma exists_zpow_inv_mul_mem_decomposition {σ τ : x.D} (H : ∀ z, x.IsAbelianLocalExtension z → (σ : G) ∈ z.D → (τ : G) ∈ z.D) (hz : x.IsAbelianLocalExtension z) :
    ∃ a : ℤ, ((σ : G) ^ a)⁻¹ * τ ∈ z.D := by
  have : (z.D.subgroupOf x.D).Normal := ⟨fun n hn g => ab_conj hz g.2 hn⟩
  have l : z.D ≤ (Subgroup.zpowers σ ⊔ z.D.subgroupOf x.D).map x.D.subtype := fun g hg =>
    ⟨⟨g, D_le hz.1 hg⟩, Subgroup.mem_sup_right hg, rfl⟩
  obtain ⟨t, ht, e⟩ := exists_pt x (Subgroup.map_subtype_le _) ((ab_D hz.1).ge.trans l)
  obtain ⟨g, hg, e'⟩ := e.le (H t ⟨ht, fun a ha b hb => e.ge (l (hz.2 a ha b hb))⟩
    (e.ge ⟨σ, Subgroup.mem_sup_left (Subgroup.mem_zpowers σ), rfl⟩))
  obtain rfl : g = τ := Subtype.ext e'
  obtain ⟨_, ⟨a, rfl⟩, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  exact ⟨a, by simpa [Subgroup.mem_subgroupOf] using hn⟩
lemma toAb_eq_of_isDeg_eq (hφ : IsPhiL x φ) {σ τ : x.D} (H : ∀ z, x.IsAbelianLocalExtension z → (σ : G) ∈ z.D → (τ : G) ∈ z.D) {f : ℕ}
    (f0 : 0 < f) (dσ : IsDeg x.k x.P σ f) (dτ : IsDeg x.k x.P τ f) : toAb σ = toAb τ := by
  rw [← inv_mul_eq_one, ← toAb_inv, ← toAb_mul]
  by_contra hn
  obtain ⟨y, hy, m⟩ := exists_abelian_not_mem_of_toAb_ne_one hn
  have := finiteIndex_gal y.k
  obtain ⟨N, hN, -, hFN⟩ := (Gal y.k).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero σ
  obtain ⟨z, hz, h1, h2⟩ := exists_unr x (Nat.mul_pos f0 hN).ne'
  obtain ⟨t, ht, l1, l2⟩ := ab_sup hy ⟨hz, fun a ha b hb => h1 (by
    simpa using inv_mul_mem_inertiaSubgroupOver_of_toAb_eq hφ (toAb_one.trans (toAb_comm ⟨a, ha⟩ ⟨b, hb⟩).symm))⟩
  obtain ⟨a, ha⟩ := exists_zpow_inv_mul_mem_decomposition H ht
  have wσ := mem_localWeilGroup_iff.2 ⟨_, dσ⟩
  have d := (isDeg_deg (zpow_mem wσ a)).inv.mul dτ
  obtain ⟨k, hk⟩ := h2 _ (mem_localWeilGroup_iff.2 ⟨_, d⟩) (l2 ha)
  rw [d.deg_eq, deg_zpow wσ, dσ.deg_eq] at hk
  have e : a = 1 + N * -k := mul_left_cancel₀ (Nat.cast_ne_zero.2 f0.ne' : (f : ℤ) ≠ 0) (by
    push_cast at hk; linear_combination -hk)
  have a1 : ((σ : G) ^ (N : ℤ)) ^ (-k) ∈ y.D := by
    rw [ab_D hy.1]
    exact zpow_mem (Subgroup.mem_inf.2 ⟨zpow_mem σ.2 _, by simpa using hFN⟩) _
  have := mul_mem a1 (l1 ha)
  rw [e, zpow_add, zpow_mul] at this
  exact m (by simpa [← mul_assoc] using this)
lemma unif (hφ : IsPhiL x φ) (hψ : IsPhiL y ψ) (h : x.FieldWithPlaceLe y) {a : x.Kˣ} {b : y.Kˣ}
    (e : (a : x.K) = x.nm y b) (hb : od b = 1) {σ : y.D} (hσ : ψ b = toAb σ) {σ' : x.D}
    (es : (σ' : G) = σ) : φ a = toAb σ' := by
  obtain ⟨τ, hτ⟩ := toAb_surj (φ a)
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow h.1 x.P
  have d1 := phi_deg hφ hτ
  rw [ord_localNorm_eq_inertiaDeg_mul h f0 hf e, hb, mul_one] at d1
  have d2 := phi_deg hψ hσ
  rw [hb] at d2
  have d3 : IsDeg y.k x.P σ 1 := by rw [h.2]; exact d2
  have d4 := isDeg_sub h.1 hf d3
  rw [mul_one, ← es] at d4
  refine hτ.trans (toAb_eq_of_isDeg_eq hφ (fun z hz m => ?_) f0 d4 d1).symm
  rw [es] at m
  exact mem_decomposition_of_artin_localNorm hφ hψ h e hσ hτ hz m
end L
end WeilGroupLocal
namespace WeilGroupLocal
open F L
theorem locNorm' (h1 : LocRec) : LocNorm := fun x y h b a g g' eg e hb => by
  have hφ := phi_spec h1 x
  have hψ := phi_spec h1 y
  obtain ⟨n, hn⟩ := exists_localNorm_monoidHom h
  obtain rfl : a = n b := Units.ext (e.trans (hn b).symm)
  obtain ⟨π, hπ⟩ := ex_pi y.v
  obtain ⟨F, hF⟩ := toAb_surj (localArtinMap y π)
  obtain ⟨F', hF'⟩ := toAb_surj (localArtinMap y (b * π ^ (1 - od b)))
  have h3 : toAb (F' * F ^ (od b - 1)) = toAb g := by
    rw [toAb_mul, toAb_zpow, ← hF, ← hF', ← hb, ← map_zpow, ← map_mul, mul_assoc, ← zpow_add]; simp
  obtain ⟨E, eE⟩ := lift h F
  obtain ⟨E', eE'⟩ := lift h F'
  have h4 := ab_incl h h3 (a' := E' * E ^ (od b - 1))
    (by simp only [Subgroup.coe_mul, Subgroup.coe_zpow, eE, eE']) eg
  rw [← h4, toAb_mul, toAb_zpow, ← unif hφ hψ h (hn π) hπ hF eE,
    ← unif hφ hψ h (hn _) (by rw [localOrd_mul, localOrd_zpow, hπ]; ring) hF' eE', ← map_zpow, ← map_mul, ← map_zpow,
    ← map_mul, mul_assoc, ← zpow_add]
  simp
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical commutatorElement
open TB9 TC9 IsDedekindDomain NumberField
noncomputable section
namespace WeilGroupLocal
namespace B
section
variable {R Γ : Type} [CommRing R] [Group Γ] [MulSemiringAction Γ R]
def IsStableIdeal (Γ : Type) [Group Γ] [MulSemiringAction Γ R] (I : Ideal R) : Prop := ∀ (g : Γ), ∀ x ∈ I, g • x ∈ I
def Tr (g : Γ) (I J : Ideal R) : Prop := ∀ x ∈ I, g • x - x ∈ J
lemma IsStableIdeal.pow {I : Ideal R} (h : IsStableIdeal Γ I) (n : ℕ) : IsStableIdeal Γ (I ^ n) := by
  induction n with
  | zero => intro g x _; simp
  | succ n ih =>
    intro g x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [smul_mul']; exact Ideal.mul_mem_mul (ih g a ha) (h g b hb)
    · rw [smul_add]; exact add_mem ha hb
def TrS {I J : Ideal R} (hI : IsStableIdeal Γ I) (hJ : IsStableIdeal Γ J) : Subgroup Γ where
  carrier := {g | Tr g I J}
  one_mem' x _ := by simp
  mul_mem' {a b} ha hb x hx := by
    have := add_mem (hJ a _ (hb x hx)) (ha x hx)
    simpa [smul_sub, mul_smul] using this
  inv_mem' {a} ha x hx := by
    have := neg_mem (ha _ (hI a⁻¹ x hx)); simpa using this
lemma Tr.comm {I J : Ideal R} (hI : IsStableIdeal Γ I) {g h : Γ} (H : ∀ x ∈ I, g • h • x - h • g • x ∈ J) :
    Tr ⁅g, h⁆ I J := fun x hx => by
  have := H _ (hI g⁻¹ _ (hI h⁻¹ x hx))
  simpa [commutatorElement_def, mul_smul] using this
lemma Tr.pow {p : Ideal R} (hp : IsStableIdeal Γ p) {g : Γ} (h : Tr g p (p ^ 2)) (h0 : Tr g ⊤ p) (n : ℕ) :
    Tr g (p ^ n) (p ^ (n + 1)) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [smul_mul', show g • a * g • b - a * b = g • a * (g • b - b) + (g • a - a) * b by ring]
      refine add_mem ?_ (pow_succ p (n + 1) ▸ Ideal.mul_mem_mul (ih a ha) hb)
      exact pow_add p n 2 ▸ Ideal.mul_mem_mul (hp.pow n g a ha) (h b hb)
    · rw [smul_add, add_sub_add_comm]; exact add_mem ha hb
lemma der_tr [IsDedekindDomain R] {p : Ideal R} [p.IsPrime] (h0 : p ≠ ⊥) (hp : IsStableIdeal Γ p)
    (hc : ∀ (g h : Γ) (x : R), g • h • x - h • g • x ∈ p) (n : ℕ) :
    ∀ g ∈ derivedSeries Γ (n + 2), Tr g ⊤ (p ^ (n + 1)) := by
  have ht : IsStableIdeal Γ (⊤ : Ideal R) := fun _ _ _ => trivial
  have d1 : derivedSeries Γ 1 ≤ TrS ht hp :=
    Subgroup.commutator_le.2 fun g _ h _ => Tr.comm ht fun x _ => hc g h x
  obtain ⟨π, hπ, hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ p h0 Ideal.IsPrime.ne_top' 1
  have e : Ideal.span {π} ⊔ p ^ 2 = p ^ 1 := Ideal.eq_prime_pow_of_succ_lt_of_le h0
    (right_lt_sup.2 fun h => hπ2 (h (Ideal.mem_span_singleton_self _)))
    (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hπ) (Ideal.pow_le_pow_right (by norm_num)))
  rw [pow_one] at e hπ
  have dec : ∀ x ∈ p, ∃ c, ∃ y ∈ p ^ 2, x = c * π + y := fun x hx => by
    rw [← e] at hx
    obtain ⟨_, ha, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    exact ⟨c, y, hy, rfl⟩
  have d2 : derivedSeries Γ 2 ≤ TrS hp (hp.pow 2) :=
    Subgroup.commutator_le.2 fun g hg h hh => Tr.comm hp fun x hx => by
      obtain ⟨c, y, hy, rfl⟩ := dec x hx
      obtain ⟨a, u, hu, ea⟩ := dec _ (hp g π hπ)
      obtain ⟨b, w, hw, eb⟩ := dec _ (hp h π hπ)
      have key : ∀ g h : Γ, Tr g ⊤ p → Tr h ⊤ p → ∀ a u b w, u ∈ p ^ 2 → w ∈ p ^ 2 → g • π = a * π + u →
          h • π = b * π + w → g • h • (c * π + y) - c * a * b * π ∈ p ^ 2 := by
        intro g h hg hh a u b w hu hw ea eb
        have m : ∀ z ∈ p, z * π ∈ p ^ 2 := fun z hz => pow_two p ▸ Ideal.mul_mem_mul hz hπ
        have s := hp.pow 2
        have : g • h • (c * π + y) - c * a * b * π = (g • (h • c * b) - h • c * b) * π * a +
            (h • c - c) * π * (a * b) + g • (h • c * b) * u + g • (h • c * w) + g • h • y := by
          simp only [smul_add, smul_mul', eb, ea]; ring
        rw [this]
        exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ (m _ (hg _ trivial)))
          (Ideal.mul_mem_right _ _ (m _ (hh _ trivial)))) (Ideal.mul_mem_left _ _ hu))
          (s g _ (Ideal.mul_mem_left _ _ hw))) (s g _ (s h _ hy))
      have := sub_mem (key g h (d1 hg) (d1 hh) a u b w hu hw ea eb)
        (key h g (d1 hh) (d1 hg) b w a u hw hu eb ea)
      convert this using 1; ring
  have anti : Antitone (derivedSeries Γ) := antitone_nat_of_succ_le fun n =>
    Subgroup.commutator_le_left _ _
  induction n with
  | zero => intro g hg; rw [zero_add, pow_one]; exact d1 (anti (by norm_num) hg)
  | succ n ih =>
    refine fun g hg => (Subgroup.commutator_le (H₃ := TrS ht (hp.pow _))).2
      (fun g hg h hh => Tr.comm ht fun x _ => ?_) hg
    have t : ∀ g ∈ derivedSeries Γ (n + 2), Tr g (p ^ (n + 1)) (p ^ (n + 1 + 1)) := fun g hg =>
      Tr.pow hp (d2 (anti (by omega) hg)) (d1 (anti (by omega) hg)) _
    have := sub_mem (t g hg _ (ih h hh x trivial)) (t h hh _ (ih g hg x trivial))
    convert this using 1
    simp only [smul_sub]; ring
lemma solv_of [IsDedekindDomain R] [Finite Γ] [FaithfulSMul Γ R] {p : Ideal R} [p.IsPrime] (h0 : p ≠ ⊥)
    (hp : IsStableIdeal Γ p) (hc : ∀ (g h : Γ) (x : R), g • h • x - h • g • x ∈ p) : Group.IsSolvable Γ := by
  have h : ∀ g : Γ, ∃ n, g ≠ 1 → ¬ Tr g ⊤ (p ^ n) := fun g => by
    by_contra! hn
    refine (hn 0).1 (eq_of_smul_eq_smul (α := R) fun x => ?_)
    rw [one_smul, ← sub_eq_zero, ← Ideal.mem_bot,
      ← Ideal.iInf_pow_eq_bot_of_isDomain p Ideal.IsPrime.ne_top', Ideal.mem_iInf]
    exact fun n => (hn n).2 x trivial
  choose f hf using h
  obtain ⟨n, hn⟩ := Finite.bddAbove_range f
  refine ⟨n + 2, eq_bot_iff.2 fun g hg => by_contra fun h => hf g h fun x _ => ?_⟩
  exact Ideal.pow_le_pow_right ((hn ⟨g, rfl⟩).trans n.le_succ) (der_tr h0 hp hc n g hg x trivial)
end
attribute [local instance] Ideal.Quotient.field in
lemma dec_solv (N : Fld) [FiniteDimensional ℚ N] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    ∃ n, ∀ g ∈ derivedSeries (TB9.Dec P) n, (g : G) ∈ Gal N := by
  let L := IntermediateField.normalClosure ℚ N Qb
  have := nf L
  have : Normal ℚ L := normalClosure.normal ℚ N Qb
  let p := P.under (𝓞 L)
  have h0 : p ≠ ⊥ := under_ne_bot L P
  let Γ := MulAction.stabilizer (L ≃ₐ[ℚ] L) p
  have : Finite (𝓞 L ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _ h0
  have : (p.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ p
  have : FaithfulSMul Γ (𝓞 L) := ⟨fun {a b} h => Subtype.ext (AlgEquiv.ext fun x => by
    obtain ⟨u, w, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
    have e : ∀ y : 𝓞 L, a.1 (algebraMap _ L y) = b.1 (algebraMap _ L y) := fun y =>
      congrArg (fun z : 𝓞 L => (z : L)) (h y)
    rw [map_div₀, map_div₀, e, e])⟩
  have : Group.IsSolvable Γ := solv_of (R := 𝓞 L) h0 (fun g x hx => by
    have := Ideal.smul_mem_pointwise_smul (g : L ≃ₐ[ℚ] L) x p hx
    rwa [g.2] at this) fun g h x => by
      let f := Ideal.Quotient.stabilizerHom p (p.under ℤ) (L ≃ₐ[ℚ] L)
      have := congrArg (fun σ => σ (Ideal.Quotient.mk p x)) (mul_comm' (f g) (f h))
      exact Ideal.Quotient.eq.1 this
  have e : ∀ (g : G) (x : 𝓞 L), algebraMap (𝓞 L) AlgebraicIntegers₂ (AlgEquiv.restrictNormalHom L g • x) =
      g • algebraMap (𝓞 L) AlgebraicIntegers₂ x := fun g x =>
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes g L x)
  let f : TB9.Dec P →* Γ := ((AlgEquiv.restrictNormalHom L).comp (TB9.Dec P).subtype).codRestrict _
    fun g => by
      ext x
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
      simp only [p, Ideal.under, Ideal.mem_comap, MonoidHom.comp_apply, e]
      exact smul_mem_iff_of_Dec (g⁻¹).2 _
  obtain ⟨n, hn⟩ := this
  refine ⟨n, fun g hg => Gal_anti (IntermediateField.le_normalClosure N) (mem_Gal.2 fun x hx => ?_)⟩
  have h1 : f g = 1 := by
    have := map_derivedSeries_le_derivedSeries f n ⟨g, hg, rfl⟩
    rwa [hn] at this
  have h2 : AlgEquiv.restrictNormalHom L (g : G) = 1 := congrArg Subtype.val h1
  have := AlgEquiv.restrictNormal_commutes (g : G) L ⟨x, hx⟩
  rw [show (g : G).restrictNormal L = 1 from h2] at this
  exact this.symm
end B
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain TB9
namespace WeilGroupLocal
namespace B
lemma root_fixed_of_approximation {k : Fld} [NumberField k] {P : Ideal AlgebraicIntegers₂} [hP : P.IsMaximal] {r : ℕ}
    (hr : (r : AlgebraicIntegers₂) ∉ P) (u : kˣ) {c : k} (hc : (placeUnderMaximalIdeal₂ k P).valuation k (c ^ r / u - 1) < 1) {y : Qb}
    (hy : y ^ r = ((u : k) : Qb)) {g : G} (hg : g ∈ Gal k) (hD : g ∈ Dec P)
    (hμ : ∀ e : AlgebraicIntegers₂, e ^ r = 1 → g • e = e) : g y = y := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨a, b, hab⟩ := (placeUnderMaximalIdeal₂ k P).exists_primeCompl_mul_eq_of_integer (K := k) _ hc.le
  have hb : (b : 𝓞 k) ∉ (placeUnderMaximalIdeal₂ k P).asIdeal := b.2
  have ha : a ∈ (placeUnderMaximalIdeal₂ k P).asIdeal := by
    rw [← (placeUnderMaximalIdeal₂ k P).valuation_lt_one_iff_mem (K := k)]
    have h1 := ((placeUnderMaximalIdeal₂ k P).valuation_eq_one_iff_notMem (K := k)).2 hb
    have h2 := congrArg ((placeUnderMaximalIdeal₂ k P).valuation k) hab
    rw [map_mul] at h2
    change _ * (placeUnderMaximalIdeal₂ k P).valuation k (b : 𝓞 k) = (placeUnderMaximalIdeal₂ k P).valuation k a at h2
    rw [← h2, h1, mul_one]; exact hc
  set A := algebraMap (𝓞 k) AlgebraicIntegers₂ a
  set B := algebraMap (𝓞 k) AlgebraicIntegers₂ b
  have hA : A ∈ P := ha
  have hB : B ∉ P := hb
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hr0] at hy; exact u.ne_zero (by exact_mod_cast hy.symm)
  have hq : (((c : Qb) / y) ^ r - 1) * (B : Qb) = A := by
    rw [div_pow, hy]
    have := congrArg (fun x : k => (x : Qb)) hab
    push_cast at this
    exact this
  have hY : ((B : Qb) * (c / y)) ^ r = ((B ^ r + B ^ (r - 1) * A : AlgebraicIntegers₂) : Qb) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    change _ = (B : Qb) ^ s.succ + (B : Qb) ^ (s.succ - 1) * (A : Qb)
    rw [← hq, mul_pow]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have hint : IsIntegral ℤ ((B : Qb) * (c / y)) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hr0) (hY ▸ (B ^ r + B ^ (r - 1) * A).2)
  let Y : AlgebraicIntegers₂ := ⟨_, hint⟩
  have hY' : Y ^ r = B ^ r + B ^ (r - 1) * A := NumberField.RingOfIntegers.ext hY
  have : NeZero r := ⟨hr0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have hζ' := hζ.toInteger_isPrimitiveRoot
  have hp := hζ'.pow_sub_pow_eq_prod_sub_mul Y B (Nat.pos_of_ne_zero hr0)
  have hm : Y ^ r - B ^ r ∈ P := by rw [hY', add_sub_cancel_left]; exact P.mul_mem_left _ hA
  rw [hp, Ideal.IsPrime.prod_mem_iff] at hm
  obtain ⟨e, he, hm⟩ := hm
  rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hr0)] at he
  have hgB : g • B = B := smul_alg hg _
  have hgA : g • A = A := smul_alg hg _
  have key : g • Y = Y := by
    refine kummer_eq hr (fun hYP => hB (hP.isPrime.mem_of_pow_mem r ?_)) ?_ ?_
    · have := P.sub_mem (P.pow_mem_of_mem hYP r (Nat.pos_of_ne_zero hr0))
        (P.mul_mem_left (B ^ (r - 1)) hA)
      rwa [hY', add_sub_cancel_right] at this
    · rw [← smul_pow', hY', smul_add, smul_mul', smul_pow', smul_pow', hgA, hgB]
    · have := P.sub_mem ((smul_mem_iff_of_Dec hD _).2 hm) hm
      rw [smul_sub, smul_mul', hμ e he, hgB] at this
      simpa using this
  have key' : g ((B : Qb) * (c / y)) = (B : Qb) * (c / y) := congrArg (fun x : AlgebraicIntegers₂ => (x : Qb)) key
  have hB0 : (B : Qb) ≠ 0 := fun h => hB (by
    have : B = 0 := NumberField.RingOfIntegers.ext h
    rw [this]; exact P.zero_mem)
  have hc0 : (c : Qb) ≠ 0 := fun h => by
    have : c = 0 := by exact_mod_cast h
    simp [this, hr0] at hc
  have e1 : g (B : Qb) = B := congrArg (fun x : AlgebraicIntegers₂ => (x : Qb)) hgB
  rw [map_mul, map_div₀, e1, mem_Gal.1 hg c c.2] at key'
  have hgy : g y ≠ 0 := by simpa using hy0
  field_simp at key'
  exact key'.symm
lemma fix_mu' {m : ℕ} (hm : 0 < m) {ζ : Qb} (hζ : IsPrimitiveRoot ζ m) {h : G} (hh : h ζ = ζ)
    {e : Qb} (he : e ^ m = 1) : h e = e := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one he
  rw [map_pow, hh]
lemma exists_B {k : Fld} [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k))) {m : ℕ} (hm : m ≠ 0) :
    ∃ B : Finset ℕ, (∀ p ∈ B, p.Prime) ∧ (∀ v ∈ S, ∃ p ∈ B, (p : 𝓞 k) ∈ v.asIdeal) ∧
      ∀ (Q : Ideal AlgebraicIntegers₂) [Q.IsMaximal], (∀ p ∈ B, (p : AlgebraicIntegers₂) ∉ Q) → placeUnderMaximalIdeal₂ k Q ∉ S ∧ (m : AlgebraicIntegers₂) ∉ Q := by
  have : ∀ v : HeightOneSpectrum (𝓞 k), ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, rfl⟩ := TB9.exists_over v
    obtain ⟨p, h1, h2⟩ := exists_prime_under P
    exact ⟨p, h1, (nat_mem_under k P p).2 h2⟩
  choose f h1 h2 using this
  refine ⟨S.image f ∪ m.primeFactors, fun p hp => ?_,
    fun v hv => ⟨f v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv), h2 v⟩,
    fun Q _ h => ⟨fun hs => ?_, fun hq => ?_⟩⟩
  · rcases Finset.mem_union.1 hp with h | h
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h; exact h1 v
    · exact Nat.prime_of_mem_primeFactors h
  · exact h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)) ((nat_mem_under k Q _).1 (h2 (placeUnderMaximalIdeal₂ k Q)))
  · obtain ⟨p, a, b⟩ := exists_prime_mem hm hq
    exact h p (Finset.mem_union_right _ a) b
lemma exists_T (hC : Chebotarev) (k : Fld) [NumberField k] (S B : Finset (HeightOneSpectrum (𝓞 k)))
    {m : ℕ} (hm : 0 < m) {ζ : Qb} (hζ : IsPrimitiveRoot ζ m) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ ∀ u : kˣ, (∀ v ∉ S, (m : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ c : k, t.valuation k (c ^ m / u - 1) < 1) →
      ∃ y : Qb, y ^ m = ((u : k) : Qb) ∧ ∀ h ∈ Gal k, h ζ = ζ → h y = y := by
  have := fd_adjoin ζ
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hm.ne'
  obtain ⟨U, hU⟩ := vFinite k m hm S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hm
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hC
    (le_sup_left : k ≤ k ⊔ IntermediateField.adjoin ℚ {ζ}) B' hB (y u)
  refine ⟨U.image fun u => placeUnderMaximalIdeal₂ k (Q u), Finset.disjoint_left.2 fun v hv => ?_, fun u hu hT => ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hB' _ (hQB u)).1
  obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
  have hyN : y u₀ ∈ k ⊔ IntermediateField.adjoin ℚ {ζ} := by
    by_contra hc
    obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
    obtain ⟨c, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
    refine hne (root_fixed_of_approximation (hB' _ (hQB u₀)).2 u₀ (c := c / b) ?_ (hy u₀) hφ.2 hφ.1
      fun e he => NumberField.RingOfIntegers.ext ?_)
    · rw [div_pow, div_div, mul_comm]; simpa using hz
    · exact fix_mu' hm hζ (mem_Gal_adjoin.1 (Gal_anti le_sup_right (hQs u₀ hφ)))
        (congrArg (fun x : AlgebraicIntegers₂ => (x : Qb)) he)
  refine ⟨y u₀ * ((b : k) : Qb), by rw [mul_pow, hy]; simp, fun h hh e => ?_⟩
  rw [map_mul, mem_Gal.1 hh _ (b : k).2,
    mem_Gal.1 (show h ∈ Gal _ by rw [Gal_sup]; exact ⟨hh, mem_Gal_adjoin.2 e⟩) _ hyN]
lemma sah_exists_pow_eq_pow_of_radical_fixed {k : Fld} {m : ℕ} (hm : 0 < m) {ζ y : Qb} (hζ : IsPrimitiveRoot ζ m) (u : kˣ)
    (hy : y ^ m = ((u : k) : Qb)) (hf : ∀ h ∈ Gal k, h ζ = ζ → h y = y) :
    ∃ d j : ℕ, m = d * j ∧ ζ ^ j ∈ k ∧ ∃ w : kˣ, u ^ d = w ^ m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hu0 : ((u : k) : Qb) ≠ 0 := by simp
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hy; exact hu0 hy.symm
  have hz0 := hζ.ne_zero hm.ne'
  let H : AddSubgroup ℤ :=
    { carrier := {e | ∃ w : kˣ, u ^ e = w ^ m}
      add_mem' := by rintro a b ⟨v, hv⟩ ⟨w, hw⟩; exact ⟨v * w, by rw [zpow_add, hv, hw, mul_pow]⟩
      zero_mem' := ⟨1, by simp⟩
      neg_mem' := by rintro a ⟨v, hv⟩; exact ⟨v⁻¹, by rw [zpow_neg, hv, inv_pow]⟩ }
  have ex : ∀ σ : G, ∃ a : ℕ, σ ζ = ζ ^ a := fun σ => by
    obtain ⟨a, -, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    exact ⟨a, h.symm⟩
  have key : ∀ σ ∈ Gal k, ∀ a : ℕ, σ ζ = ζ ^ a → (a : ℤ) - 1 ∈ H := fun σ hσ a ha => by
    have hs0 : σ y ≠ 0 := by simpa using hy0
    have hz : y ^ a / σ y ∈ k := mem_of_fixed fun τ hτ => by
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ y / y) (by
        rw [div_pow, ← map_pow, hy, mem_Gal.1 hτ _ (u : k).2, div_self hu0])
      have e1 : τ y = ζ ^ i * y := by rw [hi]; field_simp
      obtain ⟨b, hb⟩ := ex τ
      have e2 : τ (σ y) = σ (τ y) := by
        have := hf ((σ * τ)⁻¹ * (τ * σ)) (mul_mem (inv_mem (mul_mem hσ hτ)) (mul_mem hτ hσ)) (by
          rw [AlgEquiv.mul_apply, show (τ * σ) ζ = (σ * τ) ζ by
            simp only [AlgEquiv.mul_apply, ha, hb, map_pow, ← pow_mul, mul_comm],
            ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl)
        have h2 := congrArg (σ * τ) this
        rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h2
      rw [map_div₀, map_pow, e2, e1, map_mul, map_pow, ha, mul_pow, ← pow_mul, ← pow_mul, mul_comm i]
      field_simp
    have h0 : (⟨_, hz⟩ : k) ≠ 0 := fun h => div_ne_zero (pow_ne_zero a hy0) hs0 (congrArg Subtype.val h)
    refine ⟨Units.mk0 _ h0, Units.ext (Subtype.ext ?_)⟩
    rw [zpow_sub, zpow_natCast, zpow_one]
    push_cast
    simp only [Units.val_mk0]
    rw [div_pow, ← map_pow, hy, mem_Gal.1 hσ _ (u : k).2, ← pow_mul, mul_comm a, pow_mul, hy,
      div_eq_mul_inv]
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
  have hH : ∀ e ∈ H, (d.natAbs : ℤ) ∣ e := fun e he => by
    rw [hd, AddSubgroup.mem_closure_singleton] at he
    obtain ⟨n, rfl⟩ := he
    simp
  obtain ⟨j, hj⟩ : d.natAbs ∣ m := by exact_mod_cast hH m ⟨u, by simp⟩
  have hdH : (d.natAbs : ℤ) ∈ H := by
    have : d ∈ H := hd ▸ AddSubgroup.subset_closure rfl
    rcases Int.natAbs_eq d with h | h
    · exact h ▸ this
    · rw [h] at this; simpa using H.neg_mem this
  refine ⟨_, j, hj, mem_of_fixed fun σ hσ => ?_, hdH.imp fun w h => by rw [← h, zpow_natCast]⟩
  obtain ⟨a, ha⟩ := ex σ
  obtain ⟨s, hs⟩ := hH _ (key σ hσ a ha)
  rw [map_pow, ha, ← pow_mul, ← zpow_natCast, ← zpow_natCast ζ j, Nat.cast_mul,
    show (a : ℤ) * j = m * s + j by rw [hj, ← sub_eq_iff_eq_add, ← sub_one_mul, hs]; push_cast; ring,
    zpow_add₀ hz0, zpow_mul, zpow_natCast, hζ.pow_eq_one]
  simp
end B
end WeilGroupLocal
end
section
open scoped NumberField Pointwise Classical commutatorElement
open TB9 TC9 IsDedekindDomain NumberField
noncomputable section
namespace WeilGroupLocal
namespace B
lemma conj_mem {F : Fld} {v : InfinitePlace F} (hv : v.IsReal) {c : G} (h : IsConjAt F v c) :
    c ∈ Gal F := by
  obtain ⟨φ, rfl, h⟩ := h
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hv
  exact mem_Gal.2 fun x hx => φ.injective ((h x).trans (RingHom.congr_fun hv ⟨x, hx⟩))
end B
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField
noncomputable section
namespace IdelicClassFields
namespace K
structure Hyp : Prop where
  rc : T.Recip
  wa : T.WeakApproximation₂
  os : T.OpenSub
  ni : T.IdelicNormExistence
  ng : T.NormGroupProperties
variable {k L F : Fld} [NumberField k] {A B : Type} [CommGroup A] [CommGroup B]
def IsWeakArtinPair (k : Fld) [NumberField k] (χ : Gal k →* A) (ω : IdeleGroup₂ k →* A) : Prop :=
  IsOpenKernelHeckeCharacter ω ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ (v : Pl k) (P : Ideal AlgebraicIntegers₂), P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
    (m : AlgebraicIntegers₂) ∉ P → ∀ (g : Gal k) a, IsDeg k P g (od a) → ω (atI v a) = χ g
def Cut (χ : Gal k →* A) (L : Fld) : Prop := ∀ g, χ g = 1 ↔ (g : G) ∈ Gal L
def HasOpenKernelGalois (χ : Gal k →* A) : Prop := ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1
variable {χ χ' : Gal k →* A} {ω ω' : IdeleGroup₂ k →* A}
lemma HasOpenKernelGalois.cut (h : HasOpenKernelGalois χ) : ∃ L, AbG k L ∧ Cut χ L := by
  obtain ⟨N, _, hN⟩ := h
  have : FiniteDimensional ℚ k := inferInstance
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_fld' (H := Gal k) (V := χ.ker.map (Gal k).subtype) (N := N) le_rfl
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, hg.1⟩, hN _ hg.2, rfl⟩
  have c : Cut χ L := fun g => ⟨fun e => h3 ⟨g, e, rfl⟩, fun e => by
    obtain ⟨g', e1, e2⟩ := h4 ⊤ le_top inf_le_right ⟨trivial, e⟩
    rwa [← show g' = g from Subtype.ext e2]⟩
  have e : ∀ a b : Gal k, χ (a * b * a⁻¹ * b⁻¹) = 1 := fun a b => by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (χ a), mul_inv_cancel_right, mul_inv_cancel]
  exact ⟨L, ⟨h2, h1, fun a ha b hb => (c _).1 (e ⟨a, ha⟩ ⟨b, hb⟩)⟩, c⟩
omit [NumberField k] in
lemma HasOpenKernelGalois.comp (h : HasOpenKernelGalois χ) (q : A →* B) : HasOpenKernelGalois (q.comp χ) := h.imp fun _ h => ⟨h.1, fun g e => by simp [h.2 g e]⟩
omit [NumberField k] in
lemma HasOpenKernelGalois.prod {χ' : Gal k →* B} (h : HasOpenKernelGalois χ) (h' : HasOpenKernelGalois χ') : HasOpenKernelGalois (χ.prod χ') := by
  obtain ⟨N, _, h⟩ := h
  obtain ⟨N', _, h'⟩ := h'
  exact ⟨N ⊔ N', inferInstance, fun g e => Prod.ext (h g (Gal_anti le_sup_left e)) (h' g (Gal_anti le_sup_right e))⟩
omit [NumberField k] in
lemma Cut.op (h : Cut χ L) (hL : AbG k L) : HasOpenKernelGalois χ := ⟨L, hL.2.1, fun g => (h g).2⟩
abbrev res (h : k ≤ F) (χ : Gal k →* A) : Gal F →* A := χ.comp (Subgroup.inclusion (Gal_anti h))
omit [NumberField k] in
lemma HasOpenKernelGalois.res (h : HasOpenKernelGalois χ) (hF : k ≤ F) : HasOpenKernelGalois (res hF χ) := h.imp fun _ h => ⟨h.1, fun _ e => h.2 _ e⟩
omit [NumberField k] in
lemma galOver_of_abelian (h : AbG k L) : GalOver k L := ⟨h.1, fun g hg n hn => by
  simpa using mul_mem (h.2.2 g hg n (Gal_anti h.1 hn)) hn⟩
omit [NumberField k] in
lemma ex_char (h : AbG k L) : ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (χ : Gal k →* A),
    Function.Surjective χ ∧ Cut χ L := by
  have : ((Gal L).subgroupOf (Gal k)).Normal := ⟨fun n hn g => (galOver_of_abelian h).2 g g.2 n hn⟩
  have := h.2.1
  have := finiteIndex_gal L
  refine ⟨_, { (inferInstance : Group (Gal k ⧸ (Gal L).subgroupOf (Gal k))) with mul_comm := fun a b => ?_ },
    inferInstance, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, fun g => QuotientGroup.eq_one_iff _⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  refine QuotientGroup.eq.2 ?_
  simpa [Subgroup.mem_subgroupOf, mul_assoc] using h.2.2 _ (inv_mem b.2) _ (inv_mem a.2)
lemma isArt_deg (h : IsArt k χ ω) {v : Pl k} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (hu : ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1) (g : Gal k) (a) (hg : IsDeg k P g (od a)) :
    ω (atI v a) = χ g := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  rw [h.2 v P hP ho hu ⟨φ, hφ.1⟩ hφ a, ← map_zpow, eq_comm, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact hu _ ((isDeg_iff hφ).1 hg).1
lemma ex_deg (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] (n : ℤ) : ∃ g : Gal k, IsDeg k P g n := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  exact ⟨⟨φ, hφ.1⟩ ^ n, (isDeg_iff hφ).2 (by simp)⟩
lemma isArt_w (h : IsArt k χ ω) (ho : HasOpenKernelGalois χ) : IsWeakArtinPair k χ ω := by
  obtain ⟨N, _, hN⟩ := ho
  obtain ⟨m, h0, hm⟩ := ram_finite N
  exact ⟨h.1, m, h0, fun v P hP ho hn => isArt_deg h hP ho fun g e => hN g (hm P hn e)⟩
lemma IsOpenKernelHeckeCharacter₂.comp (h : IsOpenKernelHeckeCharacter ω) (q : A →* B) : IsOpenKernelHeckeCharacter (q.comp ω) :=
  ⟨Subgroup.isOpen_mono (fun a e => by simp [MonoidHom.mem_ker.1 e]) h.1, fun u => by simp [h.2 u]⟩
lemma IsWeakArtinPair.comp (h : IsWeakArtinPair k χ ω) (q : A →* B) : IsWeakArtinPair k (q.comp χ) (q.comp ω) :=
  ⟨IsOpenKernelHeckeCharacter₂.comp h.1 q, h.2.imp fun _ h => ⟨h.1, fun v P a b c g d e => congrArg q (h.2 v P a b c g d e)⟩⟩
lemma ex_S {K : Type} [Field K] [NumberField K] {m : ℕ} (h : m ≠ 0) :
    ∃ S : Finset (Pl K), ∀ v, v ∈ S ↔ (m : 𝓞 K) ∈ v.asIdeal :=
  ⟨(Ideal.finite_factors (I := Ideal.span {(m : 𝓞 K)}) (by simpa)).toFinset, fun v => by
    simp [Ideal.dvd_span_singleton]⟩
lemma heckeCharacter_ext_outside_finset (H : Hyp) (h : IsOpenKernelHeckeCharacter ω) (h' : IsOpenKernelHeckeCharacter ω') (S : Finset (Pl k)) (e : ∀ v ∉ S, ∀ b, ω (atI v b) = ω' (atI v b)) :
    ω = ω' := by
  have := H.wa k (ω.eqLocus ω') S (Subgroup.isOpen_mono (H₁ := ω.ker ⊓ ω'.ker)
    (fun a e => e.1.trans e.2.symm) (h.1.inter h'.1)) (by rintro _ ⟨u, rfl⟩; exact (h.2 u).trans (h'.2 u).symm) e
  exact MonoidHom.ext fun a => (this.ge trivial : a ∈ ω.eqLocus ω')
lemma IsWeakArtinPair.uniq (H : Hyp) (h : IsWeakArtinPair k χ ω) (h' : IsWeakArtinPair k χ ω') : ω = ω' := by
  obtain ⟨m, h0, hm⟩ := h.2
  obtain ⟨m', h0', hm'⟩ := h'.2
  obtain ⟨S, hS⟩ := ex_S (K := k) (mul_ne_zero h0 h0')
  refine heckeCharacter_ext_outside_finset H h.1 h'.1 S fun v hv b => ?_
  obtain ⟨P, hP, ho⟩ := exists_over k v
  rw [hS, ← ho, nat_mem_under, Nat.cast_mul] at hv
  obtain ⟨g, hg⟩ := ex_deg k P (od b)
  rw [hm v P hP ho (fun e => hv (P.mul_mem_right _ e)) g b hg, hm' v P hP ho (fun e => hv (P.mul_mem_left _ e)) g b hg]
lemma IsWeakArtinPair.spec (H : Hyp) (h : IsWeakArtinPair k χ ω) (hL : AbG k L) (c : Cut χ L) :
    IsArt k χ ω ∧ ω.ker = IdelicNormGroup k L ∧ ω.range = χ.range := by
  obtain ⟨ω', h'⟩ := H.rc k L hL A χ c
  rwa [h.uniq H (isArt_w h'.1 (c.op hL))]
lemma HasOpenKernelGalois.art (H : Hyp) (h : HasOpenKernelGalois χ) : ∃ ω, IsWeakArtinPair k χ ω ∧ ω.range = χ.range := by
  obtain ⟨L, hL, c⟩ := h.cut
  obtain ⟨ω', h'⟩ := H.rc k L hL A χ c
  exact ⟨ω', isArt_w h'.1 h, h'.2.2⟩
lemma IsWeakArtinPair.rel (H : Hyp) {χ' : Gal k →* B} {ω' : IdeleGroup₂ k →* B} (h : IsWeakArtinPair k χ ω) (h' : IsWeakArtinPair k χ' ω') (o : HasOpenKernelGalois χ)
    (o' : HasOpenKernelGalois χ') (g : Gal k) : ∃ a, ω a = χ g ∧ ω' a = χ' g := by
  obtain ⟨μ, hμ, e⟩ := (o.prod o').art H
  obtain ⟨a, ha⟩ := e.ge ⟨g, rfl⟩
  refine ⟨a, ?_, ?_⟩
  · rw [h.uniq H (hμ.comp (MonoidHom.fst _ _))]; exact congrArg Prod.fst ha
  · rw [h'.uniq H (hμ.comp (MonoidHom.snd _ _))]; exact congrArg Prod.snd ha
lemma exists_artinPair_of_abelian (H : Hyp) (h : AbG k L) : ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (χ : Gal k →* A)
    (ω : IdeleGroup₂ k →* A), Function.Surjective χ ∧ Function.Surjective ω ∧ Cut χ L ∧ IsArt k χ ω ∧ ω.ker = IdelicNormGroup k L := by
  obtain ⟨A, _, _, χ, h1, c⟩ := ex_char h
  obtain ⟨ω, h2, h3, h4⟩ := H.rc k L h A χ c
  exact ⟨A, _, ‹_›, χ, ω, h1, MonoidHom.range_eq_top.1 (h4.trans (MonoidHom.range_eq_top.2 h1)), c, h2, h3⟩
lemma gal_le (H : Hyp) (h : AbG k L) (h' : AbG k F) (e : IdelicNormGroup k L ≤ IdelicNormGroup k F) : Gal L ≤ Gal F := fun g hg => by
  obtain ⟨A, _, _, χ, ω, -, -, c, a, n⟩ := exists_artinPair_of_abelian H h
  obtain ⟨A', _, _, χ', ω', -, -, c', a', n'⟩ := exists_artinPair_of_abelian H h'
  obtain ⟨b, b1, b2⟩ := (isArt_w a (c.op h)).rel H (isArt_w a' (c'.op h')) (c.op h) (c'.op h') ⟨g, Gal_anti h.1 hg⟩
  rw [(c _).2 hg, ← MonoidHom.mem_ker, n] at b1
  exact (c' _).1 (b2.symm.trans (n'.ge (e b1)))
lemma idelicNormGroup_index_eq_relIndex (H : Hyp) (h : AbG k L) : (IdelicNormGroup k L).index = (Gal L).relIndex (Gal k) := by
  obtain ⟨A, _, _, χ, ω, s, s', c, -, n⟩ := exists_artinPair_of_abelian H h
  rw [← n, Subgroup.index_ker, Subgroup.relIndex,
    show (Gal L).subgroupOf (Gal k) = χ.ker from Subgroup.ext fun g => (c g).symm, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 s, MonoidHom.range_eq_top.2 s']
section norm
variable [NumberField F] {h : k ≤ F} {n : IdeleGroup₂ F →* IdeleGroup₂ k}
lemma C0_le (H : Hyp) (hω : IsOpenKernelHeckeCharacter ω) : C0 k ≤ ω.ker := (H.os k _ hω.1).1
lemma IsOpenKernelHeckeCharacter₂.norm (H : Hyp) (hn : T.IsIdelicNorm h n) (hω : IsOpenKernelHeckeCharacter ω) : IsOpenKernelHeckeCharacter (ω.comp n) := ⟨hω.1.preimage hn.1, fun u => by
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := C0_le H hω (hn.2.1 u (Units.map (Algebra.norm k) u) rfl)
  simpa [hω.2] using this⟩
lemma idelicNorm_localIdele_eq (hn : T.IsIdelicNorm h n) {v : Pl k} {w : Pl F} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (hv : P.under (𝓞 k) = v.asIdeal)
    (hw : P.under (𝓞 F) = w.asIdeal) {b : (AdicCompletionAt w)ˣ} {a : (AdicCompletionAt v)ˣ}
    (e : (a : AdicCompletionAt v) = Pt.nm ⟨k, inferInstance, v, P, hP, hv⟩ ⟨F, inferInstance, w, P, hP, hw⟩ b.val) :
    n (atI w b) = atI v a :=
  hn.2.2.1 v w ((mem_plOver h v).2 (by rw [← hw, ← hv]; rfl)) b a e
lemma exists_idelicNorm_localIdele_isDeg (hn : T.IsIdelicNorm h n) {v : Pl k} {w : Pl F} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (hv : P.under (𝓞 k) = v.asIdeal)
    (hw : P.under (𝓞 F) = w.asIdeal) (b : (AdicCompletionAt w)ˣ) : ∃ a, n (atI w b) = atI v a ∧
      ∀ g, IsDeg F P g (od b) → IsDeg k P g (od a) := by
  have l : Pt.FieldWithPlaceLe ⟨k, inferInstance, v, P, hP, hv⟩ ⟨F, inferInstance, w, P, hP, hw⟩ := ⟨h, rfl⟩
  obtain ⟨N, hN⟩ := exists_localNorm_monoidHom l
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow h P
  exact ⟨N b, idelicNorm_localIdele_eq hn hP hv hw (hN b), fun g hg => L.ord_localNorm_eq_inertiaDeg_mul l f0 hf (hN b) ▸ isDeg_sub h hf hg⟩
lemma IsWeakArtinPair.norm (H : Hyp) (hn : T.IsIdelicNorm h n) (hω : IsWeakArtinPair k χ ω) : IsWeakArtinPair F (res h χ) (ω.comp n) :=
  ⟨IsOpenKernelHeckeCharacter₂.norm H hn hω.1, hω.2.imp fun m hm => ⟨hm.1, fun w P hP hw c g b e => by
    obtain ⟨a, e1, e2⟩ := exists_idelicNorm_localIdele_isDeg hn (v := placeUnderMaximalIdeal₂ k P) hP rfl hw b
    rw [MonoidHom.comp_apply, e1]
    exact hm.2 _ P hP rfl c _ a (e2 _ e)⟩⟩
lemma idelicNorm_mem_idelicNormGroup (hn : T.IsIdelicNorm h n) (hF : GalOver k F) (b) : n b ∈ IdelicNormGroup k F :=
  Subgroup.mem_sup_left (Subgroup.subset_closure ((hn.2.2.2.2.2 hF _).2 (Subgroup.mem_sup_left ⟨b, rfl⟩)))
lemma idelicNormGroup_le_ker (H : Hyp) (hn : T.IsIdelicNorm h n) (hF : GalOver k F) (hω : IsOpenKernelHeckeCharacter ω) (e : ω.comp n = 1) : IdelicNormGroup k F ≤ ω.ker :=
  sup_le ((Subgroup.closure_le _).2 fun a ha => sup_le (by rintro _ ⟨b, rfl⟩; exact DFunLike.congr_fun e b)
    (C0_le H hω) ((hn.2.2.2.2.2 hF _).1 ha)) (by rintro _ ⟨u, rfl⟩; exact hω.2 u)
end norm
end K
end IdelicClassFields
end
end
end ComplementsTheory
