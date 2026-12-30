import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.ChoiceOfRadii.TwistedLine

namespace AbsoluteGrothendieck.TM.HolonomyTower.ChoiceOfRadii
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : AbsoluteGrothendieck.TM.Ctx p} (T : Tow X)

theorem tower_level_le_base (i : ℕ) : T.W i ≤ T.V := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (T.anti i).trans ih

theorem pow_prime_pow_mem_tower_level (i : ℕ) {v : X.F} (hv : v ∈ T.V) : v ^ p ^ i ∈ T.W i := by
  induction i with
  | zero => rw [pow_zero, pow_one]; exact hv
  | succ i ih => rw [pow_succ, pow_mul]; exact T.pw i _ ih

theorem exists_bound_tower_form : ∃ C : ℝ, 0 < C ∧ ∀ v ∈ T.V, ‖T.ζ v‖ ≤ C := by
  have : CompactSpace T.V := isCompact_iff_compactSpace.1 (T.V.isClosed_of_isOpen (T.opn 0)).isCompact
  obtain ⟨C, hC0, hC⟩ := (isCompact_range T.hom.1).isBounded.exists_pos_norm_le
  exact ⟨C, hC0, fun v hv => hC _ ⟨⟨v, hv⟩, rfl⟩⟩

theorem tower_level_index_ne_zero (i : ℕ) : (T.W i).index ≠ 0 := by
  have := (T.W i).quotient_finite_of_isOpen (T.opn i)
  exact Subgroup.index_ne_zero_of_finite

theorem tower_relIndex_mul_index (i : ℕ) : (T.W i).relIndex (T.W 0) * T.V.index = (T.W i).index :=
  Subgroup.relIndex_mul_index (tower_level_le_base T i)

theorem tower_relIndex_ne_zero (i : ℕ) : (T.W i).relIndex (T.W 0) ≠ 0 := fun h0 =>
  tower_level_index_ne_zero T i (by rw [← tower_relIndex_mul_index, h0, zero_mul])

theorem tower_level_subgroupOf_normal (i : ℕ) : ((T.W i).subgroupOf T.V).Normal := ⟨fun y hy v => by
  have h := (T.keep i v v.2 1 T.H.one_mem y).2 hy
  rw [map_one] at h
  exact h⟩

theorem prime_dvd_tower_index_of_not_mem (i : ℕ) {v : X.F} (hv : v ∈ T.V) (hv' : v ∉ T.W i) : p ∣ (T.W i).index := by
  have hN := tower_level_subgroupOf_normal T i
  have hne : ((T.W i).subgroupOf T.V).index ≠ 0 := tower_relIndex_ne_zero T i
  have hF : Finite (T.V ⧸ (T.W i).subgroupOf T.V) := Nat.finite_of_card_ne_zero hne
  have hP : IsPGroup p (T.V ⧸ (T.W i).subgroupOf T.V) := fun x => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨i, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact pow_prime_pow_mem_tower_level T i y.2
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
  have hn' : (T.W i).relIndex (T.W 0) = p ^ n := hn
  rw [← tower_relIndex_mul_index]
  refine Dvd.dvd.mul_right ?_ _
  rw [hn']
  refine dvd_pow_self p fun h0 => hv' ?_
  rw [h0, pow_zero] at hn'
  exact Subgroup.relIndex_eq_one.1 hn' hv

theorem not_prime_dvd_mul_sub_one {a s : ℕ} (ha : p ∣ a) (ha0 : a ≠ 0) (hs : 1 ≤ s) : ¬ p ∣ a * s - 1 := fun h => by
  have h1 : 1 ≤ a * s := Nat.mul_pos (Nat.pos_of_ne_zero ha0) hs
  have h2 : p ∣ a * s - (a * s - 1) := Nat.dvd_sub (ha.mul_right s) h
  rw [Nat.sub_sub_self h1] at h2
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h2)

theorem norm_le_of_norm_mul_add_mul_le {b t m : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ t) (htm : t ≤ m) {x y : ℂ_[p]} {ε R : ℝ} (hε : 0 < ε)
    (hy : ‖y‖ ≤ ε / (m + 1)) (hR : b * (m + 1) / ε ≤ R)
    (h : ‖(t : ℂ_[p]) * ((b : ℂ_[p]) * x) + (b : ℂ_[p]) * y‖ * R ≤ 1) : ‖x‖ ≤ ε := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [show (t : ℂ_[p]) * ((b : ℂ_[p]) * x) + (b : ℂ_[p]) * y = b * (t * x + y) by ring, norm_mul] at h
  have h1 : ‖(t : ℂ_[p]) * x + y‖ * R ≤ b :=
    calc ‖(t : ℂ_[p]) * x + y‖ * R = 1 * (‖(t : ℂ_[p]) * x + y‖ * R) := (one_mul _).symm
      _ ≤ (b * ‖(b : ℂ_[p])‖) * (‖(t : ℂ_[p]) * x + y‖ * R) := by gcongr; exact one_le_mul_norm_natCast_complexPadic b hb
      _ = b * (‖(b : ℂ_[p])‖ * ‖(t : ℂ_[p]) * x + y‖ * R) := by ring
      _ ≤ b * 1 := by gcongr
      _ = b := mul_one _
  have h2 : ‖(t : ℂ_[p]) * x + y‖ ≤ ε / (m + 1) := by
    have h3 : ‖(t : ℂ_[p]) * x + y‖ * (b * (m + 1) / ε) ≤ b := le_trans (by gcongr) h1
    rw [← mul_div_assoc, div_le_iff₀ hε] at h3
    rw [le_div_iff₀ hm0]
    exact le_of_mul_le_mul_left (by linarith) hb0
  have h4 : ‖(t : ℂ_[p]) * x‖ ≤ ε / (m + 1) := by
    rw [show (t : ℂ_[p]) * x = (t * x + y) + -y by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 (by rwa [norm_neg]))
  have htm' : (t : ℝ) ≤ m + 1 := by exact_mod_cast htm.trans (Nat.le_succ m)
  calc ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
    _ ≤ (t * ‖(t : ℂ_[p])‖) * ‖x‖ := by gcongr; exact one_le_mul_norm_natCast_complexPadic t ht
    _ = t * ‖(t : ℂ_[p]) * x‖ := by rw [norm_mul, mul_assoc]
    _ ≤ (m + 1) * (ε / (m + 1)) := by gcongr
    _ = ε := by field_simp

end
end AbsoluteGrothendieck.TM.HolonomyTower.ChoiceOfRadii
