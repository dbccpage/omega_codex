import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology Multiplicative
variable {p : ℕ} [hp : Fact p.Prime]
private theorem nakayama_exists_mem_pow_dvd_sub_of_basis_mod_p {I : Type} [Fintype I] (A : AddSubgroup (I → ℤ_[p])) (h : ∀ i, ∃ x ∈ A, ∀ a, (p : ℤ_[p]) ∣ x a ↔ a ≠ i) (j : ℕ) (v : I → ℤ_[p]) :
    ∃ x ∈ A, ∀ a, (p : ℤ_[p]) ^ j ∣ v a - x a := by
  classical
  induction j with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy, e⟩ := ih
    choose w hw using e
    choose x xA hx using h
    have : ∀ i, ∃ n : ℕ, (p : ℤ_[p]) ∣ w i - n * x i i := fun i => by
      obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.2 ((PadicInt.norm_le_one _).eq_of_not_lt fun o => (hx i i).1 ((PadicInt.norm_lt_one_iff_dvd _).1 o) rfl)).exists_left_inv
      refine ⟨(w i * u).appr 1, ?_⟩
      have := (Ideal.mem_span_singleton.1 ((w i * u).appr_spec 1)).mul_right (x i i)
      rwa [pow_one, sub_mul, mul_assoc, hu, mul_one] at this
    choose n hn using this
    refine ⟨y + p ^ j • ∑ i, n i • x i, add_mem hy (nsmul_mem (sum_mem fun i _ => nsmul_mem (xA i) _) _), fun a => ?_⟩
    rw [Pi.add_apply, ← sub_sub, hw, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, ← mul_sub, pow_succ, Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← sub_sub]
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact mul_dvd_mul_left _ ((hn a).sub (Finset.dvd_sum fun i o => ((hx i a).2 (Finset.ne_of_mem_erase o).symm).mul_left _))
private theorem r2_main {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (t : Q →* Q) (tt : ∀ y, t (t y) = t y) (O : Subgroup Q) [O.Normal]
    (o : IsOpen (O : Set Q)) (l : O →* Multiplicative ℤ_[p]) (m : ℕ) (h : ConjugatesIndependentOnKernel t O l) (c : Continuous l) :
    ∃ S : OpenSubgroup Q, S.toSubgroup.map t = t.range ∧ S.toSubgroup ≤ O ⊔ t.range ∧ ∀ y : O, y.1 ∈ S → (p : ℤ_[p]) ^ m ∣ (l y).toAdd := by
  obtain ⟨x, x1, x2⟩ := h
  have := O.quotient_finite_of_isOpen o
  have := QuotientGroup.discreteTopology o
  obtain ⟨F, hF⟩ : ∃ F, F = t.range.map (QuotientGroup.mk' O) := ⟨_, rfl⟩
  have : ∀ a : Q ⧸ O, ∃ d : Q, (d : Q ⧸ O) = a ∧ (a ∈ F → d ∈ t.range) ∧ (a = 1 → d = 1) := fun a => by
    by_cases e : a = 1
    · exact ⟨1, e.symm, fun _ => one_mem _, fun _ => rfl⟩
    by_cases e' : a ∈ F
    · exact (hF.le e').imp fun d b => ⟨b.2, fun _ => b.1, fun q => (e q).elim⟩
    · exact (QuotientGroup.mk_surjective a).imp fun d b => ⟨b, fun q => (e' q).elim, fun q => (e q).elim⟩
  choose s hs sF s1 using this
  obtain ⟨T, hT⟩ : ∃ T : Q → Q ⧸ O → O, ∀ u a, (T u a).1 = (s (u * a))⁻¹ * (u * s a) := ⟨fun u a => ⟨_, QuotientGroup.eq.1 (by simp [hs])⟩, fun _ _ => rfl⟩
  have Tm : ∀ u v a, (l (T (u * v) a)).toAdd = (l (T u (v * a))).toAdd + (l (T v a)).toAdd := fun u v a => by
    rw [← toAdd_mul, ← map_mul]; exact congrArg (fun z => (l z).toAdd) (Subtype.ext (by simp [hT, mul_assoc]))
  have T1 : ∀ a, (l (T 1 a)).toAdd = 0 := fun a => by simpa using Tm 1 1 a
  have mO : ∀ u ∈ O, (u : Q ⧸ O) = 1 := fun u => (QuotientGroup.eq_one_iff u).2
  let S : Subgroup Q := ⟨⟨⟨{u | (u : Q ⧸ O) ∈ F ∧ ∀ a ∈ F, (p : ℤ_[p]) ^ m ∣ (l (T u a)).toAdd}, fun a b => ⟨F.mul_mem a.1 b.1, fun z e => Tm _ _ _ ▸ (a.2 _ (F.mul_mem b.1 e)).add (b.2 z e)⟩⟩,
    F.one_mem, fun z _ => by simp [T1]⟩, fun {u} a => ⟨F.inv_mem a.1, fun z e => by
      have := Tm u u⁻¹ z
      rw [mul_inv_cancel, T1] at this
      exact (dvd_add_right (a.2 _ (F.mul_mem (F.inv_mem a.1) e))).1 (this ▸ dvd_zero _)⟩⟩
  refine ⟨⟨S, S.isOpen_of_mem_nhds (g := 1) ?_⟩, le_antisymm (Subgroup.map_le_range _ _) ?_, fun u a => ?_, fun y a => ?_⟩
  · have : ∀ a, ∀ᶠ u in 𝓝 (1 : Q), (p : ℤ_[p]) ^ m ∣ (l (T u a)).toAdd := fun a => by
      have cs : Continuous s := continuous_of_discreteTopology
      have ct : Continuous fun u => (l (T u a)).toAdd := continuous_toAdd.comp (c.comp (continuous_induced_rng.2 (Continuous.congr (by fun_prop) fun u => (hT u a).symm)))
      filter_upwards [(ct.tendsto 1).eventually (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 hp.out.pos : (0 : ℝ) < p) (-m : ℤ)))] with u e
      rw [T1, dist_zero_right] at e
      exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 e)
    filter_upwards [eventually_all.2 this, o.mem_nhds O.one_mem] with u a b
    exact ⟨mO u b ▸ F.one_mem, fun z _ => a z⟩
  · rintro _ ⟨f, rfl⟩
    have := Fintype.ofFinite F
    let φ : Additive ↥(O ⊓ t.ker) →+ F → ℤ_[p] := .mk' (fun k a => (l (T k.toMul.1 a)).toAdd) fun k k' => funext fun a => (Tm _ _ _).trans (by rw [mO _ k'.toMul.2.1, one_mul]; rfl)
    obtain ⟨_, ⟨k, rfl⟩, e⟩ := nakayama_exists_mem_pow_dvd_sub_of_basis_mod_p φ.range (fun i => by
      have b := ‹O.Normal›.conj_mem _ x.2 (s i)
      refine ⟨_, ⟨.ofMul ⟨_, b, t.normal_ker.conj_mem _ x1 _⟩, rfl⟩, fun a => ?_⟩
      show _ ∣ (l (T (s i * x * (s i)⁻¹) a)).toAdd ↔ _
      rw [show T (s i * x * (s i)⁻¹) a = MulAut.conjNormal ((s a)⁻¹ * s i) x from Subtype.ext (by rw [hT, mO _ b]; simp [mul_assoc]),
        x2 _ (mul_mem (inv_mem (sF _ a.2)) (sF _ i.2)), ← QuotientGroup.eq, hs, hs, Subtype.coe_inj]) m fun a => -(l (T (t f) a)).toAdd
    refine ⟨t f * k.toMul.1, ⟨?_, fun a b => ?_⟩, by rw [map_mul, tt, show t k.toMul.1 = 1 from k.toMul.2.2, mul_one]⟩
    · rw [QuotientGroup.mk_mul, mO _ k.toMul.2.1, mul_one]
      exact hF.ge ⟨_, ⟨f, rfl⟩, rfl⟩
    · rw [Tm, mO _ k.toMul.2.1, one_mul, ← dvd_neg, neg_add']
      exact e ⟨a, b⟩
  · obtain ⟨d, b, e⟩ := hF.le a.1
    rw [← mul_inv_cancel_left d u, sup_comm]
    exact Subgroup.mul_mem_sup b (QuotientGroup.eq.1 e)
  · convert a.2 1 F.one_mem
    exact Subtype.ext (by simp [hT, mO _ y.2, s1 1 rfl])
theorem r2_holds : R2 := fun _ _ _ t O r _ _ l m h c => r2_main t r.2.1 O.toSubgroup O.isOpen l m h c
end ProPGrothendieck.CurveTowers
