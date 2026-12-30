import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.SymplecticBasis

namespace AbsoluteGrothendieck.CurveSurfaceGroup
variable (p : ℕ) [Fact p.Prime] (N : ℕ)

def mk_red : ZMod (p ^ (N + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero N)) (ZMod p)

theorem mk_unit_iff (a : ZMod (p ^ (N + 1))) : IsUnit a ↔ mk_red p N a ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ (N + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos N), Ne,
    ZMod.natCast_eq_zero_iff]

theorem mk_local : IsLocalRing (ZMod (p ^ (N + 1))) := by
  have : Nontrivial (ZMod (p ^ (N + 1))) := (mk_red p N).domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : mk_red p N a = 0
  · exact Or.inr ((mk_unit_iff p N _).2 (by rw [map_sub, map_one, h, sub_zero]; exact one_ne_zero))
  · exact Or.inl ((mk_unit_iff p N _).2 h)

theorem mk_lin {d : ℕ} (W : Fin d → Fin d → ℤ) (h0 : ∀ i, W i i = 0) (ha : ∀ i j, W j i = -W i j)
    (hn : ∀ κ : Fin d → ZMod p, (∀ j, ∑ i, κ i * (W i j : ZMod p) = 0) → κ = 0) :
    ∃ (g : ℕ) (a b : Fin g → Fin d → ℤ), d = 2 * g ∧
      (∀ i j, (W i j : ZMod (p ^ (N + 1))) =
        ((∑ l, (a l i * b l j - a l j * b l i) : ℤ) : ZMod (p ^ (N + 1)))) ∧
      ∀ κ : Fin d → ZMod p, (∀ l, ∑ i, κ i * (a l i : ZMod p) = 0) → (∀ l, ∑ i, κ i * (b l i : ZMod p) = 0) →
        κ = 0 := by
  have := mk_local p N
  let M : Matrix (Fin d) (Fin d) (ZMod (p ^ (N + 1))) := Matrix.of fun i j => (W i j : ZMod (p ^ (N + 1)))
  have hdet : IsUnit M.det := by
    rw [mk_unit_iff, RingHom.map_det, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
    rintro ⟨v, hv, h⟩
    refine hv (hn v fun j => ?_)
    have := congrFun h j
    simpa [Matrix.vecMul, dotProduct, M] using this
  obtain ⟨g, a, b, hd, hW, hs⟩ := mk_symp (ZMod (p ^ (N + 1))) d M (fun i => by simp [M, h0])
    (fun i j => by simp [M, ha i j]) hdet
  choose a' ha' using fun l i => ZMod.intCast_surjective (a l i)
  choose b' hb' using fun l i => ZMod.intCast_surjective (b l i)
  refine ⟨g, a', b', hd, fun i j => ?_, fun κ h1 h2 => ?_⟩
  · have := hW i j
    push_cast
    simp only [ha', hb']
    exact this
  · let K : Submodule (ZMod (p ^ (N + 1))) (Fin d → ZMod (p ^ (N + 1))) :=
      { carrier := {v | ∑ i, κ i * mk_red p N (v i) = 0}
        add_mem' := fun {v w} hv hw => by
          simp only [Set.mem_setOf_eq, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at hv hw ⊢
          rw [hv, hw, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c v hv => by
          simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul] at hv ⊢
          have : ∑ i, κ i * (mk_red p N c * mk_red p N (v i)) = mk_red p N c * ∑ i, κ i * mk_red p N (v i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hv, mul_zero] }
    have hK : ⊤ ≤ K := by
      rw [← hs]
      refine Submodule.span_le.2 ?_
      rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
      · show ∑ i, κ i * mk_red p N (a l i) = 0
        simp only [← ha', map_intCast]
        exact h1 l
      · show ∑ i, κ i * mk_red p N (b l i) = 0
        simp only [← hb', map_intCast]
        exact h2 l
    funext j
    have h : ∑ i, κ i * mk_red p N ((Pi.single j 1 : Fin d → ZMod (p ^ (N + 1))) i) = 0 :=
      hK (Submodule.mem_top (x := Pi.single j 1))
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, map_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, map_one, mul_one] at h
    exact h

end AbsoluteGrothendieck.CurveSurfaceGroup
