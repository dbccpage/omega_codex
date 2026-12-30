import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open MulAction
theorem l2_out {H X : Type} [Group H] [MulAction H X] {V : Subgroup H} {x : X} (h : ∀ v ∈ V, v • x = x) (g : H) (c : H ⧸ V) : (g • c).out • x = g • c.out • x := by
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul V (g * c.out)
  rw [← Quotient.mk_smul_out, smul_eq_mul, e, mul_smul, h v v.2, mul_smul]
variable {p : ℕ} [Fact p.Prime] {G : Subgroup (G0 p)}
theorem norm_galois_apply (g : G0 p) (z : Qb p) : ‖g z‖ = ‖z‖ := (spectralNorm_eq_of_equiv g z).symm
theorem l2_val (o : IsOpen (G : Set (G0 p))) : ∃ d ≠ 0, ∀ y ≠ 0, IsFixedBySubgroup₅ G y → ∃ v : ℤ, ‖y‖ ^ d = (p : ℝ) ^ v := by
  have := G.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (G0 p ⧸ G)
  refine ⟨Fintype.card (G0 p ⧸ G), Fintype.card_ne_zero, fun y y0 h => ?_⟩
  obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (∏ c : G0 p ⧸ G, c.out y)).2 fun g => by
    rw [map_prod]
    exact Fintype.prod_equiv (toPerm g) _ _ fun c => (l2_out (x := y) h g c).symm
  have n := congrArg norm e
  simp only [norm_algebraMap', norm_prod, norm_galois_apply, Finset.prod_const, Finset.card_univ] at n
  exact ⟨_, n.symm.trans (Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.1 (n ▸ pow_ne_zero _ (norm_ne_zero_iff.2 y0))))⟩
theorem l2_lev (l1 : L1) (o : IsOpen (G : Set (G0 p))) {z : Qb p} (h : IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) z) : ∃ m, ¬ p ∣ m ∧ IsFixedBySubgroup₅ (G ⊓ RootsOfUnityFixer p m) z := by
  by_contra! ne
  have pp : p.Prime := Fact.out
  have : Nonempty {m // ¬ p ∣ m} := ⟨⟨1, pp.not_dvd_one⟩⟩
  have cl : ∀ m : {m // ¬ p ∣ m}, IsClosed ((G : Set (G0 p)) ∩ RootsOfUnityFixer p m ∩ (stabilizer (G0 p) z : Set (G0 p))ᶜ) := fun m =>
    ((G.isClosed_of_isOpen o).inter ((l1 p).2.2.2.2 _ (.inr ⟨_, rfl⟩)).2).inter (stabilizer_isOpen_of_isIntegral z).isClosed_compl
  have le : ∀ m n, RootsOfUnityFixer p (m * n) ≤ RootsOfUnityFixer p m := fun m n => fixingSubgroup_antitone _ _ fun x (e : x ^ m = 1) => show x ^ (m * n) = 1 by rw [pow_mul, e, one_pow]
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun m : {m // ¬ p ∣ m} => (G : Set (G0 p)) ∩ RootsOfUnityFixer p m ∩ (stabilizer (G0 p) z : Set (G0 p))ᶜ)
    (fun m n => ⟨⟨m.1 * n.1, pp.not_dvd_mul m.2 n.2⟩, fun _ a => ⟨⟨a.1.1, le _ _ a.1.2⟩, a.2⟩, fun _ a => ⟨⟨a.1.1, le _ m.1 (mul_comm m.1 n.1 ▸ a.1.2)⟩, a.2⟩⟩)
    (fun m => by
      obtain ⟨g, a⟩ := not_forall.1 (ne m.1 m.2)
      obtain ⟨a, b⟩ := Classical.not_imp.1 a
      exact ⟨g, a, b⟩) (fun m => (cl m).isCompact) cl
  rw [Set.mem_iInter] at hg
  exact (hg this.some).2 (h g ⟨(hg this.some).1.1, (mem_fixingSubgroup_iff _).2 fun x ⟨n, a, b⟩ => (mem_fixingSubgroup_iff _).1 (hg ⟨n, a⟩).1.2 x b⟩)
theorem l2_tr {m : ℕ} (hm : ¬ p ∣ m) {z : Qb p} (z0 : z ≠ 0) (h : IsFixedBySubgroup₅ (G ⊓ RootsOfUnityFixer p m) z) : ∃ y, IsFixedBySubgroup₅ G y ∧ ‖y‖ = ‖z‖ := by
  classical
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  have : NeZero m := ⟨m0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) m
  have ζ0 := hζ.ne_zero m0
  have ζ1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) m0).1 (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have := (stabilizer (G0 p) ζ).quotient_finite_of_isOpen (stabilizer_isOpen_of_isIntegral ζ)
  have := Subgroup.finiteIndex_of_finite_quotient (H := stabilizer (G0 p) ζ)
  obtain ⟨V, _, hV⟩ : ∃ V : Subgroup G, V.FiniteIndex ∧ ∀ g, g ∈ V ↔ g.1 ζ = ζ := ⟨(stabilizer (G0 p) ζ).subgroupOf G, inferInstance, fun _ => Iff.rfl⟩
  have := Fintype.ofFinite (G ⧸ V)
  have fz : ∀ g ∈ V, g.1 z = z := fun g a => h g ⟨g.2, (mem_fixingSubgroup_iff _).2 fun x b => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one b
    exact (map_pow g.1 ζ i).trans (by rw [(hV g).1 a])⟩
  let y : ℕ → Qb p := fun i => ∑ c : G ⧸ V, c.out.1 (ζ ^ i * z)
  have fy : ∀ i, IsFixedBySubgroup₅ G (y i) := fun i g a => by
    rw [map_sum]
    exact Fintype.sum_equiv (toPerm (⟨g, a⟩ : G)) _ _ fun c => (l2_out (x := ζ ^ i * z) (fun v b => show v.1 _ = _ by rw [map_mul, map_pow, (hV v).1 b, fz v b]) ⟨g, a⟩ c).symm
  have ly : ∀ i, ‖y i‖ ≤ ‖z‖ := fun i => Finset.sum_induction _ (‖·‖ ≤ ‖z‖) (fun a b s t => (IsUltrametricDist.norm_add_le_max a b).trans (max_le s t)) (by simp) fun c _ => by simp [norm_galois_apply, ζ1]
  have e : ∑ i ∈ Finset.range m, ζ⁻¹ ^ i * y i = m * z := by
    have k : ∀ c : G ⧸ V, c.out ∈ V ↔ c = (1 : G) := fun c => by
      nth_rw 2 [← c.out_eq']
      exact (inv_mem_iff.symm.trans (by rw [mul_one])).trans QuotientGroup.eq.symm
    simp only [y, Finset.mul_sum, map_mul, map_pow, ← mul_assoc, ← mul_pow]
    rw [Finset.sum_comm, Finset.sum_eq_single ((1 : G) : G ⧸ V) (fun c _ a => ?_) (by simp)]
    · simp [(hV _).1 ((k _).2 rfl), fz _ ((k _).2 rfl), ζ0]
    · have := mul_geom_sum (ζ⁻¹ * c.out.1 ζ) m
      rw [mul_pow _ _ m, ← map_pow, inv_pow, hζ.pow_eq_one, map_one, inv_one, one_mul, sub_self, mul_eq_zero, sub_eq_zero, inv_mul_eq_one₀ ζ0] at this
      rw [← Finset.sum_mul, this.resolve_left fun b => a ((k c).1 ((hV _).2 b.symm)), zero_mul]
  by_contra! ne
  have := Finset.sum_induction (s := Finset.range m) (fun i => ζ⁻¹ ^ i * y i) (‖·‖ < ‖z‖) (fun a b s t => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt s t)) (by simpa using z0)
    fun i _ => by simpa [ζ1] using (ly i).lt_of_ne (ne _ (fy i))
  rw [e, norm_mul, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hm), one_mul] at this
  exact this.false
theorem l2_of (l1 : L1) : L2 := by
  intro p _ G o
  obtain ⟨d, d0, hd⟩ := l2_val o
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have p0 : (p : ℝ) ≠ 0 := (one_pos.trans p1).ne'
  let S : AddSubgroup ℤ :=
    { carrier := {v | ∃ y ≠ 0, IsFixedBySubgroup₅ G y ∧ ‖y‖ ^ d = (p : ℝ) ^ v}
      zero_mem' := ⟨1, one_ne_zero, fun g _ => map_one g, by simp⟩
      add_mem' := fun ⟨x, a, b, c⟩ ⟨y, a', b', c'⟩ => ⟨x * y, mul_ne_zero a a', fun g m => by rw [map_mul, b g m, b' g m], by rw [norm_mul, mul_pow, c, c', zpow_add₀ p0]⟩
      neg_mem' := fun ⟨x, a, b, c⟩ => ⟨x⁻¹, inv_ne_zero a, fun g m => by rw [map_inv₀, b g m], by rw [norm_inv, inv_pow, c, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic S
  have k : ∀ v, v ∈ S ↔ -|a| ∣ v := fun v => by rw [ha, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff, neg_dvd, abs_dvd]
  have a0 : a ≠ 0 := fun e => d0 (by
    simpa [e] using (k (-d)).1 ⟨p, Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero, fun g _ => map_natCast g p, by
      rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]⟩)
  obtain ⟨π, π0, f, e⟩ := (k _).2 dvd_rfl
  refine ⟨π, f, fun g m => f g m.1, π0, (pow_lt_one_iff_of_nonneg (norm_nonneg π) d0).1 (e ▸ zpow_lt_one_of_neg₀ p1 (neg_neg_of_pos (abs_pos.2 a0))), fun z z0 h => ?_⟩
  obtain ⟨m, hm, h⟩ := l2_lev l1 o h
  obtain ⟨y, fy, ny⟩ := l2_tr hm z0 h
  have y0 : y ≠ 0 := norm_ne_zero_iff.1 (ny ▸ norm_ne_zero_iff.2 z0)
  obtain ⟨v, hv⟩ := hd y y0 fy
  obtain ⟨n, rfl⟩ := (k v).1 ⟨y, y0, fy, hv⟩
  refine ⟨n, (pow_left_inj₀ (norm_nonneg z) (zpow_nonneg (norm_nonneg π) n) d0).1 ?_⟩
  rw [← ny, hv, zpow_mul, ← e, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
