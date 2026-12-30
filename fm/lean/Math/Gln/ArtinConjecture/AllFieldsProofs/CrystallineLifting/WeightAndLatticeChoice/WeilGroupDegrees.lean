import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees

noncomputable section
namespace ArtinAllFieldsProofs.WeightLatticeChoice
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deg_iff (s : PadicAbsoluteGaloisGroup₂ p) (n : ℕ) : PadicHodge.Deg s 0 n ↔ HasDeg s n := by
  simp [PadicHodge.Deg, HasDeg]

theorem mem_H0_iff {g : PadicHodge.Γ p} : g ∈ H0 p ↔ ∀ x : PadicHodge.Qp p, x ^ (p ^ 2 - 1) = 1 → g x = x := by
  refine ⟨fun h x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x (IntermediateField.subset_adjoin _ _ hx),
    fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact AlgEquiv.commutes g x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem pow_sq_pow {x : PadicHodge.Qp p} (h : x ^ p ^ 2 = x) : ∀ m : ℕ, x ^ p ^ (2 * m) = x
  | 0 => by simp
  | m + 1 => by rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_mul, pow_sq_pow h m, h]

theorem sq_of_root {x : PadicHodge.Qp p} (h : x ^ (p ^ 2 - 1) = 1) : x ^ p ^ 2 = x := by
  have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [show p ^ 2 = p ^ 2 - 1 + 1 by omega, pow_succ, h, one_mul]

theorem mem_H0_of_hasDeg {s : PadicHodge.Γ p} {m : ℕ} (h : HasDeg s (2 * m)) : s ∈ H0 p := by
  refine mem_H0_iff.2 fun x hx => ?_
  have e := sq_of_root hx
  have := (Blk.WeilDegreesDigits.hasDeg_iff s (2 * m)).1 h x ⟨2, two_pos, e⟩
  rwa [← map_pow, pow_sq_pow e m] at this

theorem even_of_hasDeg {s : PadicHodge.Γ p} {n : ℕ} (h : HasDeg s n) (hs : s ∈ H0 p) : Even n := by
  have hp := (Fact.out : p.Prime)
  have h1 : 0 < p ^ 2 - 1 := by have := Nat.one_lt_pow two_ne_zero hp.one_lt; omega
  have : NeZero (p ^ 2 - 1) := ⟨h1.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicHodge.Qp p) (p ^ 2 - 1)
  have e := sq_of_root hζ.pow_eq_one
  have hn := (Blk.WeilDegreesDigits.hasDeg_iff s n).1 h ζ ⟨2, two_pos, e⟩
  rw [mem_H0_iff.1 hs ζ hζ.pow_eq_one] at hn
  by_contra odd
  obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 odd
  rw [pow_succ, pow_mul, pow_sq_pow e m] at hn
  have hζ1 : ζ ^ (p - 1) = 1 := by
    have : ζ ^ (p - 1) * ζ = ζ := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]; exact hn
    exact mul_right_cancel₀ (hζ.ne_zero h1.ne') (by rw [this, one_mul])
  have := Nat.le_of_dvd (by have := hp.two_le; omega) (hζ.dvd_of_pow_eq_one _ hζ1)
  have : p < p ^ 2 := by nlinarith [hp.two_le]
  omega

theorem gal_mem_of_even {w : Blk.Weil p} {m : ℤ} (h : Blk.deg w = 2 * m) : Blk.gal w ∈ H0 p := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact mem_H0_of_hasDeg ((Blk.exists_weil_iff _ (2 * k)).1 ⟨w, rfl, by simpa using h⟩)
  · have : Blk.gal w⁻¹ ∈ H0 p :=
      mem_H0_of_hasDeg ((Blk.exists_weil_iff _ (2 * k)).1 ⟨w⁻¹, rfl, by simp [h]⟩)
    rwa [map_inv, inv_mem_iff] at this

theorem even_of_gal_mem {w : Blk.Weil p} (h : Blk.gal w ∈ H0 p) : Even (Blk.deg w) := by
  obtain ⟨k, hk | hk⟩ := (Blk.deg w).eq_nat_or_neg
  · exact hk ▸ (Int.even_coe_nat k).2 (even_of_hasDeg ((Blk.exists_weil_iff _ k).1 ⟨w, rfl, hk⟩) h)
  · have := even_of_hasDeg ((Blk.exists_weil_iff _ k).1 ⟨w⁻¹, rfl, by simp [hk]⟩)
      (by rw [map_inv]; exact inv_mem h)
    rw [hk]; exact ((Int.even_coe_nat k).2 this).neg

theorem isOpen_fix (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    IsOpen (𝒦.fixingSubgroup : Set (PadicHodge.Γ p)) := 𝒦.fixingSubgroup_isOpen

theorem resDeg_spec (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (le : 𝒦.fixingSubgroup ≤ H0 p) :
    ∃ m : ℕ, 0 < m ∧ resDeg 𝒦 = 2 * m ∧ EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (2 * m) := by
  obtain ⟨Φ, pos, -⟩ := Blk.exists_isFrob 𝒦
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le pos.le
  have ne : ∃ f, 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f :=
    ⟨k, by omega, Blk.gal Φ.1, Φ.2, (Blk.exists_weil_iff _ k).1 ⟨Φ.1, rfl, hk⟩⟩
  obtain ⟨f0, s, hs, hd⟩ := Nat.sInf_mem (s := {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}) ne
  obtain ⟨m, hm⟩ := even_of_hasDeg hd (le hs)
  have e : resDeg 𝒦 = 2 * m := by rw [two_mul]; exact hm
  refine ⟨m, ?_, e, ?_⟩
  · by_contra h0
    simp only [resDeg] at e
    omega
  · rw [← e]
    exact PeriodModule.UnitValueMap.residueDegree_of_frobenius hs f0 ((deg_iff s _).2 hd)

theorem residueDegree_baseGroup_two : EichlerShimuraIwahori.ResidueFieldDegreeDivides (H0 p) 2 := by
  obtain ⟨w, hw⟩ := Blk.deg_surjective (p := p) 2
  exact PeriodModule.UnitValueMap.residueDegree_of_frobenius (gal_mem_of_even (m := 1) (by simpa using hw)) two_pos
    ((deg_iff _ _).2 ((Blk.exists_weil_iff _ 2).1 ⟨w, rfl, by simpa using hw⟩))

theorem isOpen_H0 : IsOpen (H0 p : Set (PadicHodge.Γ p)) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 0 < p ^ 2 - 1 := by have := Nat.one_lt_pow two_ne_zero hp.one_lt; omega
  classical
  have : FiniteDimensional ℚ_[p] (K0 p) := by
    have : Finite {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1} :=
      ((Polynomial.nthRoots (p ^ 2 - 1) (1 : PadicAlgCl p)).toFinset.finite_toSet.subset
        fun x hx => by simpa [Polynomial.mem_nthRoots h1] using hx).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact isOpen_fix (K0 p)

section unr
variable {u : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {z : PadicHodge.Qp p}

theorem character_map_mul_of_isRep₄ (h : PadicHodge.IsRepL (H0 p) (PadicHodge.dgL fun _ : Fin 1 => u)) {a b : PadicHodge.Γ p} (ha : a ∈ H0 p) (hb : b ∈ H0 p) :
    u (a * b) = u a * u b := by
  have := congrArg (fun x : GL (Fin 1) (PadicHodge.Qp p) => x.val 0 0) (h.2.1 a ha b hb)
  exact Units.ext (by simpa [PadicHodge.dgL] using this)

theorem character_map_one_of_isRep₂ (h : PadicHodge.IsRepL (H0 p) (PadicHodge.dgL fun _ : Fin 1 => u)) : u 1 = 1 := by
  have := character_map_mul_of_isRep₄ h (one_mem _) (one_mem _)
  rwa [mul_one, left_eq_mul] at this

theorem character_map_inv_of_isRep₂ (h : PadicHodge.IsRepL (H0 p) (PadicHodge.dgL fun _ : Fin 1 => u)) {a : PadicHodge.Γ p} (ha : a ∈ H0 p) : u a⁻¹ = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← character_map_mul_of_isRep₄ h (inv_mem ha) ha, inv_mul_cancel, character_map_one_of_isRep₂ h])

def diagonalCharacterHom (h : PadicHodge.IsRepL (H0 p) (PadicHodge.dgL fun _ : Fin 1 => u)) : H0 p →* (PadicHodge.Qp p)ˣ where
  toFun g := u g
  map_one' := character_map_one_of_isRep₂ h
  map_mul' a b := character_map_mul_of_isRep₄ h a.2 b.2

theorem gal_val (h : IsUnr u z) {w : Blk.Weil p} {m : ℤ} (hw : Blk.deg w = 2 * m) :
    (u (Blk.gal w) : PadicHodge.Qp p) = z ^ m := by
  obtain ⟨w₂, h2⟩ := Blk.deg_surjective (p := p) 2
  have m2 : Blk.gal w₂ ∈ H0 p := gal_mem_of_even (m := 1) (by simpa using h2)
  have z2 : (u (Blk.gal w₂) : PadicHodge.Qp p) = z :=
    h.frob _ m2 ((deg_iff _ _).2 ((Blk.exists_weil_iff _ 2).1 ⟨w₂, rfl, by simpa using h2⟩))
  let i := (w₂ ^ m)⁻¹ * w
  have di : Blk.deg i = 0 := by simp [i, h2, hw]; ring
  have mi : Blk.gal i ∈ H0 p := gal_mem_of_even (m := 0) (by simpa using di)
  have ei : u (Blk.gal i) = 1 :=
    h.inert _ mi ((deg_iff _ _).2 ((Blk.exists_weil_iff _ 0).1 ⟨i, rfl, by simpa using di⟩))
  have e : (⟨Blk.gal w, gal_mem_of_even hw⟩ : H0 p) = ⟨Blk.gal w₂, m2⟩ ^ m * ⟨Blk.gal i, mi⟩ := by
    apply Subtype.ext
    simp [i, map_zpow]
  have := congrArg (fun g => ((diagonalCharacterHom h.rep g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)) e
  rw [map_mul, map_zpow] at this
  simp only [diagonalCharacterHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_zpow_eq_zpow_val] at this
  rw [this, z2, ei, Units.val_one, mul_one]

theorem hasDeg_val (h : IsUnr u z) {g : PadicHodge.Γ p} {m : ℕ} (hg : HasDeg g (2 * m)) : (u g : PadicHodge.Qp p) = z ^ m := by
  obtain ⟨w, rfl, hw⟩ := (Blk.exists_weil_iff g (2 * m)).2 hg
  simpa using gal_val h (m := (m : ℤ)) (by simpa using hw)

theorem norm_mul_sub_one {a b : PadicHodge.Qp p} {c : ℝ} (c1 : c < 1) (ha : ‖a - 1‖ ≤ c) (hb : ‖b - 1‖ ≤ c) :
    ‖a * b - 1‖ ≤ c := by
  have a1 : ‖a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (a - 1) 1
    simp only [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (ha.trans c1.le) le_rfl)
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) a1).trans hb

theorem norm_pow_sub_one {a : PadicHodge.Qp p} {c : ℝ} (c1 : c < 1) (c0 : 0 ≤ c) (ha : ‖a - 1‖ ≤ c) :
    ∀ k : ℕ, ‖a ^ k - 1‖ ≤ c
  | 0 => by simpa using c0
  | k + 1 => by rw [pow_succ]; exact norm_mul_sub_one c1 (norm_pow_sub_one c1 c0 ha k) ha

theorem norm_inv_sub_one {a : PadicHodge.Qp p} {c : ℝ} (c1 : c < 1) (ha : ‖a - 1‖ ≤ c) : ‖a⁻¹ - 1‖ ≤ c := by
  have e : ‖a‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1) (by rw [norm_one]; linarith)
    rw [sub_add_cancel, norm_one] at this
    rw [this, max_eq_right (ha.trans c1.le)]
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (e ▸ one_ne_zero)
  rw [show a⁻¹ - 1 = a⁻¹ * (1 - a) by field_simp, norm_mul, norm_inv, e, inv_one, one_mul, norm_sub_rev]
  exact ha

theorem norm_p_lt : ‖(p : PadicHodge.Qp p)‖ < 1 ∧ 0 < ‖(p : PadicHodge.Qp p)‖ := by
  have hp := (Fact.out : p.Prime)
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  exact ⟨inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt), inv_pos.2 (by exact_mod_cast hp.pos)⟩

def small (h : PadicHodge.IsRepL (H0 p) (PadicHodge.dgL fun _ : Fin 1 => u)) : Subgroup (PadicHodge.Γ p) where
  carrier := {g | g ∈ H0 p ∧ ‖(u g : PadicHodge.Qp p) - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖}
  one_mem' := ⟨one_mem _, by simp [character_map_one_of_isRep₂ h]⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [character_map_mul_of_isRep₄ h ha.1 hb.1, Units.val_mul]; exact norm_mul_sub_one norm_p_lt.1 ha.2 hb.2⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    rw [character_map_inv_of_isRep₂ h ha.1, Units.val_inv_eq_inv_val]; exact norm_inv_sub_one norm_p_lt.1 ha.2⟩

theorem unr_small (h : IsUnr u z) (hz : ‖z - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖) {g : PadicHodge.Γ p} (hg : g ∈ H0 p) :
    ‖(u g : PadicHodge.Qp p) - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖ := by
  have c : ContinuousOn (fun g => (u g : PadicHodge.Qp p)) (H0 p : Set (PadicHodge.Γ p)) := by
    have := (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp_continuousOn h.rep.2.2
    exact this.congr fun g _ => (Matrix.diagonal_apply_eq (fun _ : Fin 1 => ((u g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)) 0).symm
  have near : (small h.rep : Set (PadicHodge.Γ p)) ∈ nhds (1 : PadicHodge.Γ p) := by
    have h1 : (fun g => (u g : PadicHodge.Qp p)) ⁻¹' Metric.closedBall 1 ‖(p : PadicHodge.Qp p)‖ ∈ nhds (1 : PadicHodge.Γ p) :=
      (c.continuousAt (isOpen_H0.mem_nhds (one_mem _))).preimage_mem_nhds
        (by simpa [character_map_one_of_isRep₂ h.rep] using Metric.closedBall_mem_nhds (1 : PadicHodge.Qp p) norm_p_lt.2)
    filter_upwards [h1, isOpen_H0.mem_nhds (one_mem _)] with g ha hb
    exact ⟨hb, mem_closedBall_iff_norm.1 ha⟩
  obtain ⟨F, fF, hF⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 near
  have := fF
  obtain ⟨w, hw⟩ := Blk.exists_weil_emb (K := F) ((g : PadicAbsoluteGaloisGroup₂ p).toAlgHom.comp F.val)
  have hd : (Blk.gal w)⁻¹ * g ∈ small h.rep :=
    hF ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      (AlgEquiv.symm_apply_eq (Blk.gal w)).2 (hw ⟨x, hx⟩).symm)
  have mw : Blk.gal w ∈ H0 p := by
    have := mul_mem hg (inv_mem hd.1)
    simpa using this
  obtain ⟨m, hm⟩ := even_of_gal_mem mw
  have hwS : Blk.gal w ∈ small h.rep := by
    refine ⟨mw, ?_⟩
    rw [gal_val h (m := m) (by rw [hm]; ring)]
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [zpow_natCast]; exact norm_pow_sub_one norm_p_lt.1 (norm_nonneg _) hz k
    · rw [zpow_neg, zpow_natCast]
      exact norm_inv_sub_one norm_p_lt.1 (norm_pow_sub_one norm_p_lt.1 (norm_nonneg _) hz k)
  have := mul_mem hwS hd
  rw [mul_inv_cancel_left] at this
  exact this.2

end unr
end ArtinAllFieldsProofs.WeightLatticeChoice
