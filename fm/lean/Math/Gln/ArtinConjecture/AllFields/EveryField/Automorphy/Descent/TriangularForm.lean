import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
open ArtinSoluble Gal
open scoped Matrix
variable {p n : ℕ} [Fact p.Prime]

section
variable {R G H : Type} [CommRing R] {x y z : G → Mat n R}
theorem conj_trans : Conj x y → Conj y z → Conj x z
  | ⟨a, u, e⟩, ⟨b, v, f⟩ => ⟨a * b, u.mul v, fun g => by rw [← mul_assoc, e, mul_assoc, f, mul_assoc]⟩
theorem conj_comp (f : H → G) : Conj x y → Conj (fun g => x (f g)) fun g => y (f g)
  | ⟨a, u, e⟩ => ⟨a, u, fun _ => e _⟩
theorem conj_eq : Conj x y → ∃ u : (Mat n R)ˣ, ∀ g, y g = u⁻¹.1 * x g * u.1
  | ⟨_, ⟨u, rfl⟩, e⟩ => ⟨u, fun g => by rw [mul_assoc, e, Units.inv_mul_cancel_left]⟩
theorem conj_transpose (h : Conj x y) : Conj (fun g => (x g)ᵀ) fun g => (y g)ᵀ := by
  obtain ⟨u, e⟩ := conj_eq h
  exact ⟨u⁻¹.1ᵀ, (Matrix.isUnit_transpose _).2 u⁻¹.isUnit, fun g => by
    simp only [← Matrix.transpose_mul, e, Units.mul_inv_cancel_right]⟩
end

def toQHom : ℤ_[p]ˣ →* PadicAlgCl p := ⟨⟨toQ, by simp [toQ]⟩, by simp [toQ]⟩
theorem toQ_zpow (u : ℤ_[p]ˣ) (m : ℤ) : toQ (u ^ m) = toQ u ^ m := map_zpow toQHom u m
theorem toQ_inv (u : ℤ_[p]ˣ) : toQ u⁻¹ = (toQ u)⁻¹ := map_inv toQHom u
theorem toQ_ne (u : ℤ_[p]ˣ) : toQ u ≠ 0 := ((Group.isUnit u).map toQHom).ne_zero

theorem eigen_lt {A : Mat n (PadicAlgCl p)} (h : ∀ i k, ‖A i k‖ < 1) {a : PadicAlgCl p} (d : (A - a • 1).det = 0) : ‖a‖ < 1 := by
  obtain ⟨v, v0, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  have pos := norm_pos_iff.2 v0
  rw [← mul_lt_iff_lt_one_left pos, ← norm_smul, ← e, pi_norm_lt_iff pos]
  intro i
  obtain ⟨k, -, l⟩ := IsUltrametricDist.exists_norm_finsetSum_le .univ fun k => A i k * v k
  refine l.trans_lt ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left pos (h i k))

theorem exists_small {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {x T : G → Mat n (PadicAlgCl p)} (hx : IsLiftQ x) (h : Conj x T) {s}
    (tri : ∀ g i k, Out s i k → T g i k = 0) : ∃ c, IsLiftQ c ∧ Conj x c ∧ (∀ g i k, Out s i k → c g i k = 0) ∧ ∀ g i, c g i i = T g i i := by
  obtain ⟨u, hu⟩ := conj_eq h
  have ct : Continuous T := ((continuous_const.mul hx.cont).mul continuous_const).congr fun g => (hu g).symm
  obtain ⟨b, b0, hb⟩ := (isCompact_iUnion fun i => isCompact_iUnion fun k => isCompact_range (ct.matrix_elem i k)).isBounded.exists_pos_norm_le
  obtain ⟨t, lt⟩ := NormedField.exists_lt_norm (PadicAlgCl p) (b + 1)
  have t0 : t ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → ℤ, ∀ i k, ¬ Out s i k → i ≠ k → 1 ≤ e i - e k := by
    refine ⟨fun i => if s then -(i.1 : ℤ) else i.1, fun i k => ?_⟩
    cases s <;> simp only [Out, Bool.false_eq_true, if_true, if_false] <;> omega
  obtain ⟨c, hc⟩ : ∃ c : G → Mat n (PadicAlgCl p), ∀ g i k, c g i k = T g i k / t ^ (e i - e k) := ⟨fun g => .of fun i k => _, fun _ _ _ => rfl⟩
  have cj : Conj x c := conj_trans h ⟨.diagonal fun i => t ^ e i, Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (zpow_ne_zero _ t0).isUnit), fun g => by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hc, zpow_sub₀ t0]; field_simp⟩
  obtain ⟨v, hv⟩ := conj_eq cj
  refine ⟨c, ⟨fun a b => by simp only [hv, hx.mul, mul_assoc, Units.mul_inv_cancel_left],
    ((continuous_const.mul hx.cont).mul continuous_const).congr fun g => (hv g).symm, fun g i k => ?_⟩, cj, fun g i k o => by simp [hc, tri g i k o], by simp [hc]⟩
  obtain rfl | ne := eq_or_ne i k
  · refine eigen_lt (hx.res g) ?_
    have d (A : Mat n (PadicAlgCl p)) (h : ∀ i k, Out s i k → A i k = 0) : A.det = ∏ i, A i i := by
      cases s
      · exact Matrix.det_of_lowerTriangular A fun i k l => h i k l
      · exact Matrix.det_of_upperTriangular fun i k l => h i k l
    rw [← Matrix.det_units_conj' u, show u⁻¹.1 * (x g - 1 - (c g - 1) i i • 1) * u.1 = T g - T g i i • 1 by
      simp [hc, sub_smul, mul_sub, sub_mul, ← hu, -Matrix.coe_units_inv], d]
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · intro a b o
      have : a ≠ b := by rintro rfl; simp [Out] at o
      simp [tri g a b o, this]
  by_cases o : Out s i k
  · simp [hc, tri g i k o, ne]
  have l := zpow_le_zpow_right₀ (a := ‖t‖) (by linarith) (he i k o ne)
  have := hb (T g i k) (Set.mem_iUnion₂.2 ⟨i, k, g, rfl⟩)
  rw [zpow_one] at l
  rw [Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero, hc, norm_div, norm_zpow, div_lt_one] <;> linarith

theorem exists_triangular_conj {E : ImagQuad p} {F : Fld E} {v : F.Prime} (wild : v.place ∈ pPlaces p) {x T : Dec v → Mat n (PadicAlgCl p)} (hx : IsLiftQ x)
    (m : Fin (n + 1) → ℤ) (gap : ∀ i k, m i ≠ 1 + m k) (h : Conj x T) (tri : ∀ g i k, Out (up v) i k → T g i k = 0)
    (wt : ∀ g, g.1.1 ∈ v.place.I → ∀ i, T g i i = toQ (F.ε g.1) ^ m i) :
    ∃ c, IsTriQ c ∧ Conj x c ∧ ∀ g, g.1.1 ∈ v.place.I → ∀ i, c g i i = toQ (F.ε g.1) ^ m i := by
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage (continuous_subtype_val (p := (· ∈ F.G)))).isCompact
  obtain ⟨c, hc, cj, tri, e⟩ := exists_small hx h tri
  simp only [← e] at wt
  refine ⟨c, ⟨⟨tri, fun g t i => ?_⟩, hc, fun i k _ => ?_⟩, cj, wt⟩
  · have res (g) : ‖c g i i - 1‖ < 1 := by simpa using hc.res g i i
    let j : v.D →ₜ* Dec v := ⟨⟨⟨fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
    obtain ⟨g, rfl⟩ : ∃ x, j x = g := ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩
    let χ : Dec v →* PadicAlgCl p := ⟨⟨(c · i i), by simp [wt 1 (one_mem _), toQ]⟩, fun a b => by
      dsimp only
      rw [hc.mul, Matrix.mul_apply]
      refine Fintype.sum_eq_single i fun k ne => ?_
      obtain o | o : Out (up v) i k ∨ Out (up v) k i := by unfold Out; split_ifs <;> omega
      all_goals simp [tri _ _ _ o]⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ : v.D →* PadicAlgCl p, ∀ g, ψ g = c (j g) i i * toQ (eps p g ^ (-m i)) :=
      ⟨χ.comp j.toMonoidHom * toQHom.comp ((zpowGroupHom (-m i)).comp ((eps p).toMonoidHom.comp v.D.subtype)), fun _ => rfl⟩
    have cq : Continuous (toQ (p := p)) := (continuous_algebraMap ℚ_[p] _).comp (continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p])))
    have := unr_tors ψ ((((hc.cont.comp j.continuous).matrix_elem i i).mul (cq.comp (((eps p).continuous.comp continuous_subtype_val).zpow _))).congr fun g => (hψ g).symm)
      (fun g => by
        rw [hψ, mul_comm]
        refine (near_mul (res _)).trans_lt (max_lt ?_ (res _))
        rw [← map_zpow, toQ, ← map_one (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_sub, norm_algebraMap']
        exact (PadicInt.norm_lt_one_iff_dvd _).2 (F.mu _ (F.G.zpow_mem g.2.2 (-m i))))
      (fun g k => by rw [hψ, wt _ k, toQ_zpow, zpow_neg]; exact mul_inv_cancel₀ (zpow_ne_zero _ (toQ_ne _))) (g := g) t.2
    rw [hψ, eps_tors F.odd (fun g : v.D => F.mu _ g.2.2) (g := g) t.2] at this
    simpa [toQ] using this
  · obtain ⟨u, hu⟩ : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
    obtain ⟨g, hg, rfl⟩ := exists_mem_I_eps_eq wild u
    obtain ⟨a, a0, -, ha⟩ := F.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
    refine ⟨⟨⟨_, ha⟩, v.place.I_le_D (pow_mem hg a)⟩, fun e => gap i k ?_⟩
    have q : toQ (F.ε ⟨_, ha⟩) = (((p + 1) ^ a : ℚ) : PadicAlgCl p) := by
      change toQ (eps p (g ^ a)) = _
      simp [toQ, hu]
    rw [wt _ (pow_mem hg a), wt _ (pow_mem hg a), ← zpow_one_add₀ (toQ_ne _), q, ← Rat.cast_zpow, ← Rat.cast_zpow, Rat.cast_inj] at e
    exact (zpow_right_strictMono₀ (one_lt_pow₀ (by simpa using NeZero.pos p) a0.ne')).injective e

end ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
