import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
section
open Topology Metric
namespace SimpleTraceFormula.Div
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

theorem norm_one_of {x : D} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have e : x = (x - 1) + 1 := by abel
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne), norm_one,
    max_eq_right h.le]

def PrincipalUnitBall (r : ℝ) (h0 : 0 ≤ r) (hr : r < 1) : Subgroup Dˣ where
  carrier := {x | ‖(x : D) - 1‖ ≤ r}
  one_mem' := by simpa using h0
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    have e : (a : D) * b - 1 = a * (b - 1) + (a - 1) := by noncomm_ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
    rw [norm_mul, norm_one_of (ha.trans_lt hr), one_mul]; exact hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have ha1 := norm_one_of (ha.trans_lt hr)
    have e : ((a⁻¹ : Dˣ) : D) - 1 = (a⁻¹ : Dˣ) * (1 - a) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    rw [e, norm_mul, norm_sub_rev, Units.val_inv_eq_inv_val, norm_inv, ha1, inv_one, one_mul]
    exact ha

theorem mem_Jr_iff_norm_sub_one_le {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) (x : Dˣ) : x ∈ PrincipalUnitBall r h0 hr ↔ ‖(x : D) - 1‖ ≤ r := Iff.rfl

theorem unitsB (k : Type) [NontriviallyNormedField k] [CompleteSpace k] [ProperSpace k] [NormedAlgebra k D]
    [FiniteDimensional k D] : IsOpenEmbedding (Units.val : Dˣ → D) ∧ IsTopologicalGroup Dˣ ∧ LocallyCompactSpace Dˣ ∧
    T2Space Dˣ ∧ SecondCountableTopology Dˣ ∧ LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis Dˣ := by
  have : CompleteSpace D := FiniteDimensional.complete k D
  have : ProperSpace D := FiniteDimensional.proper k D
  have oe : IsOpenEmbedding (Units.val : Dˣ → D) := Units.isOpenEmbedding_val
  refine ⟨oe, inferInstance, oe.locallyCompactSpace, oe.isEmbedding.t2Space,
    oe.isEmbedding.isInducing.secondCountableTopology, ?_⟩
  intro U hU
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (oe.isOpenMap.image_mem_nhds hU)
  have hr : min (ε / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have r0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine ⟨PrincipalUnitBall _ r0.le hr, ?_, ?_, ?_⟩
  · convert (IsUltrametricDist.isOpen_closedBall (1 : D) r0.ne').preimage oe.continuous using 1
    ext x; simp [mem_Jr_iff_norm_sub_one_le, dist_eq_norm]
  · rw [oe.isInducing.isCompact_iff]
    convert isCompact_closedBall (1 : D) (min (ε / 2) (1 / 2)) using 1
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, mem_Jr_iff_norm_sub_one_le, mem_closedBall, dist_eq_norm]
    refine ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hy => ?_⟩
    have y0 : y ≠ 0 := by
      rintro rfl; simp at hy; linarith [min_le_right (ε / 2) (1 / 2)]
    exact ⟨Units.mk0 y y0, hy, rfl⟩
  · intro x hx
    have : (x : D) ∈ ball (1 : D) ε := by
      rw [mem_ball, dist_eq_norm]; exact (mem_Jr_iff_norm_sub_one_le r0.le hr x).1 hx |>.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    obtain ⟨y, hy, e⟩ := hε this
    rwa [← Units.ext e]

end SimpleTraceFormula.Div
end
section
open Topology
namespace SimpleTraceFormula.Div
variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]

theorem irreducible_characters_linearIndependent {S : Set G} (hS : Dense S) {ι : Type} [Fintype ι] (d : ι → ℕ)
    (r : ∀ k, G →* WeilDeligneTheory.Mat (d k) ℂ) (c : ι → ℂ) (ho : ∀ k, IsOpen {g | r k g = 1})
    (hi : ∀ k, WeilDeligneTheory.Irred (r k)) (hd : ∀ k k', (∀ g, (r k g).trace = (r k' g).trace) → k = k')
    (h0 : ∀ g ∈ S, ∑ k, c k * (r k g).trace = 0) : c = 0 := by
  have hall : ∀ g, ∑ k, c k * (r k g).trace = 0 := by
    intro g
    let U := ⋂ k, {x | r k x = 1}
    have hU : IsOpen U := isOpen_iInter_of_finite ho
    let V := (fun x => g⁻¹ * x) ⁻¹' U
    have hV : IsOpen V := hU.preimage (continuous_const.mul continuous_id)
    have gV : g ∈ V := by simp [V, U]
    obtain ⟨h, hhV, hhS⟩ := hS.inter_open_nonempty V hV ⟨g, gV⟩
    have e : ∀ k, r k h = r k g := fun k => by
      have hk : r k (g⁻¹ * h) = 1 := Set.mem_iInter.1 hhV k
      calc r k h = r k (g * (g⁻¹ * h)) := by rw [mul_inv_cancel_left]
        _ = r k g := by rw [map_mul, hk, mul_one]
    rw [← h0 h hhS]
    simp [e]
  let φ : ι → WeilDeligneTheory.IrreducibleCharacters ℂ G := fun k => ⟨WeilDeligneTheory.trc (r k), d k, r k, hi k, rfl⟩
  have inj : Function.Injective φ := fun k k' e => hd k k' fun g => congrFun (congrArg Subtype.val e) g
  have li := (WeilDeligneTheory.linearIndependent_irreducibleCharacters (E := ℂ) (H := G)).comp φ inj
  funext k
  refine Fintype.linearIndependent_iff.1 li c ?_ k
  funext g
  simpa [φ, WeilDeligneTheory.trc, Finset.sum_apply] using hall g

end SimpleTraceFormula.Div
end
section
open Topology Metric AdelicSymplecticBasics
namespace SimpleTraceFormula.Div
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem disc {m a : ℤ} : SymplecticTransfer.qv v ^ a < SymplecticTransfer.qv v ^ m ↔ SymplecticTransfer.qv v ^ (a + 1) ≤ SymplecticTransfer.qv v ^ m := by
  rw [zpow_lt_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v), zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)]; omega

theorem zpow_le_iff_lt_zpow_add_one {m a : ℤ} : SymplecticTransfer.qv v ^ m ≤ SymplecticTransfer.qv v ^ a ↔ SymplecticTransfer.qv v ^ m < SymplecticTransfer.qv v ^ (a + 1) := by
  rw [zpow_lt_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v), zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)]; omega

variable {n : ℕ} {D : Type} [NormedDivisionRing D] [IsUltrametricDist D] [NormedAlgebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [Algebra.IsCentral (Fv F v) D] (hn : 0 < n)
  (hd : Module.finrank (Fv F v) D = n ^ 2) (ha : ∀ x : D, ‖x‖ ^ n = ‖DefiniteUnitaryGroup.reducedNorm₂ n (Fv F v) x‖)
include hn hd ha

theorem normN (x : D) : ‖Algebra.norm (Fv F v) x‖ = ‖x‖ ^ (n ^ 2) := by
  rw [← nrd_pow_eq_algebraNorm hn hd, norm_pow, ← ha, ← pow_mul, sq]

theorem mem_window_iff_norm (x : Dˣ) : x ∈ UniformizerFundamentalDomain v D ↔ (SymplecticTransfer.qv v)⁻¹ < ‖(x : D)‖ ∧ ‖(x : D)‖ ≤ 1 := by
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have n2 : n ^ 2 ≠ 0 := pow_ne_zero _ hn.ne'
  simp only [UniformizerFundamentalDomain, Set.mem_ofPred_eq, normN hn hd ha, hd, ← inv_pow]
  rw [pow_lt_pow_iff_left₀ (inv_nonneg.2 q0.le) (norm_nonneg _) n2, pow_le_one_iff_of_nonneg (norm_nonneg _) n2]

theorem exists_norm_pow_eq_residueCard_zpow (x : D) (hx : x ≠ 0) : ∃ m : ℤ, ‖x‖ ^ n = SymplecticTransfer.qv v ^ m := by
  rw [ha]
  refine SymplecticTransfer.exists_norm_zpow fun h => hx ?_
  have := nrd_pow_eq_algebraNorm hn hd x
  rw [h, zero_pow hn.ne', eq_comm, Algebra.norm_eq_zero_iff] at this
  exact this

theorem mem_window_iff_norm₂ (x : Dˣ) : (x ∈ UniformizerFundamentalDomain v D ↔
    (SymplecticTransfer.qv v ^ (-(n : ℤ)) < ‖(x : D)‖ ^ n ∧ ‖(x : D)‖ ^ n < SymplecticTransfer.qv v)) ∧
    (x ∈ UniformizerFundamentalDomain v D ↔ (SymplecticTransfer.qv v ^ (1 - (n : ℤ)) ≤ ‖(x : D)‖ ^ n ∧ ‖(x : D)‖ ≤ 1)) := by
  obtain ⟨m, hm⟩ := exists_norm_pow_eq_residueCard_zpow hn hd ha _ x.ne_zero
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have e1 : SymplecticTransfer.qv v ^ (-(n : ℤ)) = (SymplecticTransfer.qv v)⁻¹ ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
  have hB : SymplecticTransfer.qv v ^ m ≤ 1 ↔ SymplecticTransfer.qv v ^ m < SymplecticTransfer.qv v := by
    have := zpow_le_iff_lt_zpow_add_one (v := v) (m := m) (a := 0); simpa using this
  have hA : SymplecticTransfer.qv v ^ (-(n : ℤ)) < SymplecticTransfer.qv v ^ m ↔ SymplecticTransfer.qv v ^ (1 - (n : ℤ)) ≤ SymplecticTransfer.qv v ^ m := by
    rw [disc]; ring_nf
  have h1 : (SymplecticTransfer.qv v)⁻¹ < ‖(x : D)‖ ↔ SymplecticTransfer.qv v ^ (-(n : ℤ)) < ‖(x : D)‖ ^ n := by
    rw [e1, pow_lt_pow_iff_left₀ (inv_nonneg.2 q0.le) (norm_nonneg _) hn.ne']
  have h2 : ‖(x : D)‖ ≤ 1 ↔ ‖(x : D)‖ ^ n ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').symm
  constructor <;> rw [mem_window_iff_norm hn hd ha, h1, h2, hm]
  · rw [hB]
  · rw [hA]

theorem isOpen_isCompact_window : IsOpen (UniformizerFundamentalDomain v D) ∧ IsCompact (UniformizerFundamentalDomain v D) := by
  have := DefiniteUnitaryGroup.properSpace_adicCompletion₂ v
  have : ProperSpace D := FiniteDimensional.proper (Fv F v) D
  have oe := (unitsB (D := D) (Fv F v)).1
  constructor
  · have : UniformizerFundamentalDomain v D = Units.val ⁻¹' {y : D | SymplecticTransfer.qv v ^ (-(n : ℤ)) < ‖y‖ ^ n ∧ ‖y‖ ^ n < SymplecticTransfer.qv v} := by
      ext x; exact (mem_window_iff_norm₂ hn hd ha x).1
    rw [this]
    exact ((isOpen_lt continuous_const (continuous_norm.pow n)).inter
      (isOpen_lt (continuous_norm.pow n) continuous_const)).preimage Units.continuous_val
  · rw [oe.isInducing.isCompact_iff]
    have : Units.val '' UniformizerFundamentalDomain v D = {y : D | SymplecticTransfer.qv v ^ (1 - (n : ℤ)) ≤ ‖y‖ ^ n ∧ ‖y‖ ≤ 1} := by
      ext y
      refine ⟨fun ⟨x, hx, e⟩ => e ▸ (mem_window_iff_norm₂ hn hd ha x).2.1 hx, fun hy => ?_⟩
      have y0 : y ≠ 0 := by
        rintro rfl
        have := hy.1
        rw [norm_zero, zero_pow hn.ne'] at this
        exact (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _).not_ge this
      exact ⟨Units.mk0 y y0, (mem_window_iff_norm₂ hn hd ha _).2.2 hy, rfl⟩
    rw [this]
    refine (isCompact_closedBall (0 : D) 1).of_isClosed_subset ?_ fun y hy => by simpa using hy.2
    exact (isClosed_le continuous_const (continuous_norm.pow n)).inter (isClosed_le continuous_norm continuous_const)

theorem existsUnique_unif_zpow_mul_mem_window (x : Dˣ) : ∃! k : ℤ,
    Units.map (algebraMap (Fv F v) D).toMonoidHom (SymplecticTransfer.unif v) ^ k * x ∈ UniformizerFundamentalDomain v D := by
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have s0 : 0 < ‖(x : D)‖ := norm_pos_iff.2 x.ne_zero
  set L := Real.logb (SymplecticTransfer.qv v) ‖(x : D)‖
  have cond : ∀ k : ℤ, Units.map (algebraMap (Fv F v) D).toMonoidHom (SymplecticTransfer.unif v) ^ k * x ∈ UniformizerFundamentalDomain v D ↔
      (k : ℝ) - 1 < L ∧ L ≤ k := by
    intro k
    have e : ((Units.map (algebraMap (Fv F v) D).toMonoidHom (SymplecticTransfer.unif v) ^ k * x : Dˣ) : D) =
        algebraMap (Fv F v) D ((SymplecticTransfer.unif v ^ k : (Fv F v)ˣ) : Fv F v) * x := by rw [← map_zpow]; rfl
    rw [mem_window_iff_norm hn hd ha, e, norm_mul, norm_algebraMap', SymplecticTransfer.norm_unif_zpow, zpow_neg,
      lt_inv_mul_iff₀ (zpow_pos q0 k), inv_mul_le_iff₀ (zpow_pos q0 k), mul_one, ← zpow_sub_one₀ q0.ne',
      Real.lt_logb_iff_rpow_lt q1 s0, Real.logb_le_iff_le_rpow q1 s0, ← Real.rpow_intCast,
      ← Real.rpow_intCast, Int.cast_sub, Int.cast_one]
  exact ⟨⌈L⌉, (cond _).2 (Int.ceil_eq_iff.1 rfl), fun k hk => (Int.ceil_eq_iff.2 ((cond k).1 hk)).symm⟩

end SimpleTraceFormula.Div
end
section
open Polynomial AdelicSymplecticBasics
namespace SimpleTraceFormula.Div
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [DivisionRing D]
  [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [Algebra.IsCentral (Fv F v) D] (hn : 0 < n)
  (hd : Module.finrank (Fv F v) D = n ^ 2)
include hn hd

theorem matchE (g : AutomorphicComparison.GLv (Fin n) v) (g' : Dˣ) :
    DefiniteUnitaryGroup.Match g g' ↔ IsEllipticRegularDivision v n g' ∧ g.val.charpoly = minpoly (Fv F v) (g' : D) := by
  have hx : IsIntegral (Fv F v) (g' : D) := Algebra.IsIntegral.isIntegral _
  obtain ⟨j, hj, hjn⟩ := exists_isPrd_minpoly_pow hn hd (g' : D)
  constructor
  · rintro ⟨hs, hp⟩
    have e := isPrd_unique hn hp hj
    rw [e] at hs
    rcases hs.of_pow' with hu | ⟨-, h1⟩ | h0
    · exact absurd hu (minpoly.irreducible hx).not_isUnit
    · subst h1; rw [pow_one] at e; rw [one_mul] at hjn; exact ⟨hjn, e⟩
    · subst h0; rw [zero_mul] at hjn; omega
  · rintro ⟨he, hc⟩
    have : j = 1 := by
      rw [IsEllipticRegularDivision] at he; rw [he] at hjn; exact Nat.eq_of_mul_eq_mul_right hn (by rw [hjn, one_mul])
    subst this; rw [pow_one] at hj
    exact ⟨by rw [hc]; exact (minpoly.irreducible hx).separable, hc ▸ hj⟩

omit hd [Algebra.IsCentral (Fv F v) D] in
theorem match_det {g : AutomorphicComparison.GLv (Fin n) v} {g' : Dˣ} (h : DefiniteUnitaryGroup.Match g g') :
    g.val.det = DefiniteUnitaryGroup.reducedNorm₂ n (Fv F v) (g' : D) := by
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₂ hn h.2, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]

omit hn hd [Algebra.IsCentral (Fv F v) D] in
theorem norm_mat (M : Matrix (Fin n) (Fin n) (Fv F v)) : Algebra.norm (Fv F v) M = M.det ^ n := by
  rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  change _ * (LinearMap.mulLeft (Fv F v) M).charpoly.coeff 0 = _
  rw [DefiniteUnitaryGroup.charpoly_mulLeft_matrix, Module.finrank_matrix, Fintype.card_fin, Matrix.det_eq_sign_charpoly_coeff,
    Fintype.card_fin, coeff_zero_eq_eval_zero (_ ^ n), eval_pow, ← coeff_zero_eq_eval_zero, mul_pow,
    ← pow_mul, Module.finrank_self, mul_one]

theorem mem_WG_iff_mem_Win_of_match {g : AutomorphicComparison.GLv (Fin n) v} {g' : Dˣ} (h : DefiniteUnitaryGroup.Match g g') : g ∈ GLUniformizerDomain v n ↔ g' ∈ UniformizerFundamentalDomain v D := by
  have e : Algebra.norm (Fv F v) g.val = Algebra.norm (Fv F v) (g' : D) := by
    rw [norm_mat, match_det hn h, nrd_pow_eq_algebraNorm hn hd]
  simp only [GLUniformizerDomain, UniformizerFundamentalDomain, Set.mem_ofPred_eq, e, Module.finrank_matrix, hd, Fintype.card_fin, sq, Module.finrank_self, mul_one]

end SimpleTraceFormula.Div
end
section
open Polynomial AdelicSymplecticBasics
namespace SimpleTraceFormula.Div
noncomputable def lft {K A : Type} [Field K] [Ring A] [Algebra K A] (P : K[X]) (x : A) (hx : aeval x P = 0) :
    AdjoinRoot P →ₐ[K] A :=
  Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
    rw [map_mul, hx, zero_mul]

theorem lft_adjoinRoot_root {K A : Type} [Field K] [Ring A] [Algebra K A] (P : K[X]) (x : A) (hx : aeval x P = 0) :
    lft P x hx (AdjoinRoot.root P) = x := aeval_X x

variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [DivisionRing D]
  [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [Algebra.IsCentral (Fv F v) D] (hn : 0 < n)
  (hd : Module.finrank (Fv F v) D = n ^ 2)
include hn hd

theorem match_inv {g : AutomorphicComparison.GLv (Fin n) v} {g' : Dˣ} (h : DefiniteUnitaryGroup.Match g g') : DefiniteUnitaryGroup.Match g⁻¹ g'⁻¹ := by
  obtain ⟨he, hc⟩ := (matchE hn hd g g').1 h
  have hx : IsIntegral (Fv F v) (g' : D) := Algebra.IsIntegral.isIntegral _
  have hp := minpoly.irreducible hx
  have : Fact (Irreducible (minpoly (Fv F v) (g' : D))) := ⟨hp⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let φ := lft (minpoly (Fv F v) (g' : D)) g.val (by rw [← hc]; exact Matrix.aeval_self_charpoly _)
  let φ' := lft (minpoly (Fv F v) (g' : D)) (g' : D) (minpoly.aeval _ _)
  set r := AdjoinRoot.root (minpoly (Fv F v) (g' : D))
  have hφ : φ r = g.val := lft_adjoinRoot_root _ _ _
  have hφ' : φ' r = (g' : D) := lft_adjoinRoot_root _ _ _
  have r0 : r ≠ 0 := fun h0 => g'.ne_zero (by rw [← hφ', h0, map_zero])
  have i1 : ((g'⁻¹ : Dˣ) : D) = φ' r⁻¹ := by rw [map_inv₀, hφ', Units.val_inv_eq_inv_val]
  have i2 : ((g⁻¹ : AutomorphicComparison.GLv (Fin n) v) : Matrix (Fin n) (Fin n) (Fv F v)) = φ r⁻¹ := by
    rw [Matrix.coe_units_inv]
    refine Matrix.inv_eq_left_inv ?_
    rw [← hφ, ← map_mul, inv_mul_cancel₀ r0, map_one]
  have m1 : minpoly (Fv F v) ((g'⁻¹ : Dˣ) : D) = minpoly (Fv F v) r⁻¹ := by
    rw [i1]; exact minpoly.algHom_eq φ' φ'.toRingHom.injective _
  have m2 : minpoly (Fv F v) ((g⁻¹ : AutomorphicComparison.GLv (Fin n) v) : Matrix (Fin n) (Fin n) (Fv F v)) =
      minpoly (Fv F v) r⁻¹ := by
    rw [i2]; exact minpoly.algHom_eq φ φ.toRingHom.injective _
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  have : FiniteDimensional (Fv F v) (AdjoinRoot (minpoly (Fv F v) (g' : D))) := pb.finite
  have hr : IsIntegral (Fv F v) r⁻¹ := Algebra.IsIntegral.isIntegral _
  have top : IntermediateField.adjoin (Fv F v) {r⁻¹} = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hr' : r ∈ IntermediateField.adjoin (Fv F v) {r⁻¹} := by
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self (Fv F v) r⁻¹)
    induction y using AdjoinRoot.induction_on with
    | ih f =>
      rw [← AdjoinRoot.aeval_eq]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hr') (aeval_mem_adjoin_singleton _ _)
  have fr := IntermediateField.adjoin.finrank hr
  rw [top, IntermediateField.finrank_top', pb.finrank, AdjoinRoot.powerBasis_dim] at fr
  rw [IsEllipticRegularDivision] at he
  rw [he] at fr
  refine (matchE hn hd _ _).2 ⟨by rw [IsEllipticRegularDivision, m1, ← fr], ?_⟩
  rw [m1, ← m2]
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (Matrix.charpoly_monic _) (minpoly.dvd _ _ (Matrix.aeval_self_charpoly _))
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, m2, ← fr])

theorem match_ex {g' : Dˣ} (he : IsEllipticRegularDivision v n g') : ∃ g : AutomorphicComparison.GLv (Fin n) v, DefiniteUnitaryGroup.Match g g' := by
  have hx : IsIntegral (Fv F v) (g' : D) := Algebra.IsIntegral.isIntegral _
  have hp := minpoly.irreducible hx
  have : Fact (Irreducible (minpoly (Fv F v) (g' : D))) := ⟨hp⟩
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  have e : pb.dim = n := by rw [AdjoinRoot.powerBasis_dim]; exact he
  let M := Matrix.reindexAlgEquiv (Fv F v) (Fv F v) (finCongr e)
    (Algebra.leftMulMatrix pb.basis (AdjoinRoot.root _))
  have r0 : AdjoinRoot.root (minpoly (Fv F v) (g' : D)) ≠ 0 := by
    intro h0
    have h1 : aeval (AdjoinRoot.root (minpoly (Fv F v) (g' : D))) (minpoly (Fv F v) (g' : D)) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [h0, ← coeff_zero_eq_aeval_zero'] at h1
    exact minpoly.coeff_zero_ne_zero hx g'.ne_zero ((algebraMap (Fv F v) _).injective (h1.trans (map_zero _).symm))
  have hu : IsUnit M := ((IsUnit.mk0 _ r0).map (Algebra.leftMulMatrix pb.basis)).map _
  refine ⟨hu.unit, (matchE hn hd _ _).2 ⟨he, ?_⟩⟩
  change M.charpoly = _
  simp only [M, Matrix.coe_reindexAlgEquiv, Matrix.charpoly_reindex]
  rw [show AdjoinRoot.root (minpoly (Fv F v) (g' : D)) = pb.gen from (AdjoinRoot.powerBasis_gen hp.ne_zero).symm,
    charpoly_leftMulMatrix, AdjoinRoot.powerBasis_gen,
    AdjoinRoot.minpoly_root hp.ne_zero, (minpoly.monic hx).leadingCoeff, inv_one, map_one, mul_one]

end SimpleTraceFormula.Div
end
section
open Polynomial AdelicSymplecticBasics Topology
namespace SimpleTraceFormula.Div
section alg
variable {K D : Type} [NontriviallyNormedField K] [CharZero K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {n : ℕ} (hn : 0 < n) (hd : Module.finrank K D = n ^ 2)
include hn hd

theorem deg_le (x : D) : (minpoly K x).natDegree ≤ n := by
  obtain ⟨j, -, hj⟩ := exists_isPrd_minpoly_pow hn hd x
  rcases Nat.eq_zero_or_pos j with rfl | h
  · omega
  · rw [← hj]; exact Nat.le_mul_of_pos_left _ h

theorem natDegree_minpoly_eq_iff_linearIndependent_pow (x : D) : (minpoly K x).natDegree = n ↔ LinearIndependent K (fun i : Fin n => x ^ (i : ℕ)) := by
  constructor
  · intro h; subst h; exact linearIndependent_pow x
  · intro hli
    refine (deg_le hn hd x).antisymm (not_lt.1 fun hm => ?_)
    have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have := Fintype.linearIndependent_iff.1 hli (fun i => (minpoly K x).coeff i) (by
      rw [Fin.sum_univ_eq_sum_range (fun i => (minpoly K x).coeff i • x ^ i), ← aeval_eq_sum_range' hm,
        minpoly.aeval]) ⟨_, hm⟩
    rw [show (minpoly K x).coeff (minpoly K x).natDegree = 1 from minpoly.monic hx] at this
    exact one_ne_zero this

end alg

section top
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [NormedDivisionRing D]
  [IsUltrametricDist D] [NormedAlgebra (Fv F v) D] [FiniteDimensional (Fv F v) D]
  [Algebra.IsCentral (Fv F v) D] (hn : 0 < n) (hd : Module.finrank (Fv F v) D = n ^ 2)
include hn hd

theorem ell_open : IsOpen {g : Dˣ | IsEllipticRegularDivision v n g} := by
  have : {g : Dˣ | IsEllipticRegularDivision v n g} = (fun g : Dˣ => fun i : Fin n => (g : D) ^ (i : ℕ)) ⁻¹'
      {f | LinearIndependent (Fv F v) f} := by
    ext g; exact natDegree_minpoly_eq_iff_linearIndependent_pow hn hd _
  rw [this]
  exact isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun i => Units.continuous_val.pow _)

theorem ell_ex (ha : ∀ x : D, ‖x‖ ^ n = ‖DefiniteUnitaryGroup.reducedNorm₂ n (Fv F v) x‖)
    (H1 : ∀ x : D, ‖x‖ ≤ 1 → ∀ i, ‖(minpoly (Fv F v) x).coeff i‖ ≤ 1) : ∃ g : Dˣ, IsEllipticRegularDivision v n g := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have := DefiniteUnitaryGroup.properSpace_adicCompletion₂ v
    have : ProperSpace D := FiniteDimensional.proper (Fv F v) D
    have := DefiniteUnitaryGroup.res_fin v
    have := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
    obtain ⟨r⟩ := DefiniteUnitaryGroup.nonempty_residueData_adicCompletion v
    obtain ⟨κ, _, _, ⟨ρ⟩⟩ := DefiniteUnitaryGroup.exists_res D
    obtain ⟨φ, hρ⟩ := DefiniteUnitaryGroup.exists_alg r ρ
    letI := φ.toAlgebra
    have H2 : ∀ x : D, (minpoly (Fv F v) x).natDegree ≤ n := deg_le hn hd
    have h0 : (SymplecticTransfer.unif v).val ≠ 0 := (SymplecticTransfer.unif v).ne_zero
    have H3 : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ ^ n = ‖(SymplecticTransfer.unif v).val‖ ^ m := fun x hx => by
      obtain ⟨m, hm⟩ := exists_norm_pow_eq_residueCard_zpow hn hd ha x hx
      exact ⟨-m, by rw [hm, SymplecticTransfer.norm_unif, inv_zpow', neg_neg]⟩
    obtain ⟨hf, -⟩ := DefiniteUnitaryGroup.e_f r ρ hρ H1 H2 h1 hd _ h0 H3
    obtain ⟨x, hx⟩ := DefiniteUnitaryGroup.exists_gen (F := IsLocalRing.ResidueField (v.adicCompletionIntegers F)) ρ
    have hle := DefiniteUnitaryGroup.deg_red_le r ρ hρ H1 x
    have hdeg : (minpoly (Fv F v) (x : D)).natDegree = n :=
      le_antisymm (H2 _) (by rw [← hf, ← hx]; exact hle)
    have x0 : (x : D) ≠ 0 := by
      intro h; rw [h, minpoly.zero, natDegree_X] at hdeg; omega
    exact ⟨Units.mk0 _ x0, hdeg⟩
  · refine ⟨1, ?_⟩
    show (minpoly (Fv F v) (1 : D)).natDegree = n
    rw [minpoly.one, ← C_1, natDegree_X_sub_C]; omega

end top

end SimpleTraceFormula.Div
end
section
open Polynomial Topology Filter
namespace SimpleTraceFormula.Div
variable {k D : Type} [NontriviallyNormedField k] [DivisionRing D] [Algebra k D] {n : ℕ}

noncomputable def evalAtCentralScalar (t : k) : D[X] →+* D :=
  eval₂RingHom' (RingHom.id D) (algebraMap k D t) fun a => (Algebra.commutes t a).symm

theorem evalScalar_apply (t : k) (p : D[X]) : evalAtCentralScalar t p = p.eval₂ (RingHom.id D) (algebraMap k D t) := rfl

noncomputable def psi (ℓ : D →ₗ[k] (Fin n → k)) (j : Fin n) (p : D[X]) : k[X] :=
  p.sum fun m d => C (ℓ d j) * X ^ m

theorem psi_eval (ℓ : D →ₗ[k] (Fin n → k)) (j : Fin n) (t : k) (p : D[X]) :
    ℓ (evalAtCentralScalar t p) j = eval t (psi ℓ j p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Pi.add_apply, hp, hq, psi, psi, psi, sum_add_index, eval_add]
    · intro i; simp
    · intro i a b; simp [add_mul]
  | monomial m d =>
    rw [psi, sum_monomial_index _ _ (by simp), evalScalar_apply, eval₂_monomial, RingHom.id_apply,
      ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, eval_mul,
      eval_C, eval_pow, eval_X, mul_comm]

theorem det_poly (ℓ : D →ₗ[k] (Fin n → k)) (x w : D) : ∃ Q : k[X], ∀ t : k,
    eval t Q = (Matrix.of fun i j : Fin n => ℓ ((x + t • w) ^ (i : ℕ)) j).det := by
  refine ⟨(Matrix.of fun i j : Fin n => psi ℓ j ((C x + C w * X) ^ (i : ℕ))).det, fun t => ?_⟩
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, ← psi_eval]
  congr 2
  rw [map_pow, map_add, map_mul, evalScalar_apply, evalScalar_apply, evalScalar_apply, eval₂_C, eval₂_C, eval₂_X, RingHom.id_apply,
    RingHom.id_apply, Algebra.smul_def, Algebra.commutes]

end SimpleTraceFormula.Div
end
section
open Polynomial Topology Filter Matrix
namespace SimpleTraceFormula.Div
variable {k D : Type} [NontriviallyNormedField k] [CompleteSpace k] [ProperSpace k] [NormedDivisionRing D]
  [IsUltrametricDist D] [NormedAlgebra k D] [FiniteDimensional k D] {n : ℕ}

theorem dense_linearIndependent_pow {y : D} (hy : LinearIndependent k (fun i : Fin n => y ^ (i : ℕ))) :
    Dense {g : Dˣ | LinearIndependent k (fun i : Fin n => (g : D) ^ (i : ℕ))} := by
  classical
  obtain ⟨ℓ, hℓ⟩ := (Fintype.linearCombination k (fun i : Fin n => y ^ (i : ℕ))).exists_leftInverse_of_injective
    (by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact funext (Fintype.linearIndependent_iff.1 hy c (by rwa [Fintype.linearCombination_apply] at hc)))
  have hℓy : ∀ i : Fin n, ℓ (y ^ (i : ℕ)) = Pi.single i 1 := fun i => by
    have := LinearMap.congr_fun hℓ (Pi.single i 1)
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply] at this
  have crit : ∀ z : D, (Matrix.of fun i j : Fin n => ℓ (z ^ (i : ℕ)) j).det ≠ 0 →
      LinearIndependent k (fun i : Fin n => z ^ (i : ℕ)) := by
    intro z hz
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have : c ᵥ* (Matrix.of fun i j : Fin n => ℓ (z ^ (i : ℕ)) j) = 0 := by
      ext j
      have := congrFun (congrArg ℓ hc) j
      simpa [Matrix.vecMul, dotProduct, map_sum, mul_comm] using this
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hz this)
  rw [dense_iff_inter_open]
  rintro U hU ⟨x₀, hx₀⟩
  obtain ⟨Q, hQ⟩ := det_poly ℓ (x₀ : D) (y - x₀)
  have Q1 : eval 1 Q = 1 := by
    have : (Matrix.of fun i j : Fin n => ℓ (y ^ (i : ℕ)) j) = 1 := by
      ext i j
      simp [hℓy, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hQ, one_smul, add_sub_cancel, this, Matrix.det_one]
  have Q0 : Q ≠ 0 := by rintro rfl; simp at Q1
  have oe := (unitsB (D := D) k).1
  have hV : Units.val '' U ∈ 𝓝 (x₀ : D) := oe.isOpenMap.image_mem_nhds (hU.mem_nhds hx₀)
  have hg : Tendsto (fun t : k => (x₀ : D) + t • (y - x₀)) (𝓝 0) (𝓝 (x₀ : D)) := by
    have : Continuous (fun t : k => (x₀ : D) + t • (y - x₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  have e1 : ∀ᶠ t in 𝓝[≠] (0 : k), (x₀ : D) + t • (y - x₀) ∈ Units.val '' U := nhdsWithin_le_nhds (hg hV)
  have e2 : ∀ᶠ t in 𝓝[≠] (0 : k), eval t Q ≠ 0 := by
    have : ∀ᶠ t in 𝓝[≠] (0 : k), ∀ s ∈ Q.roots.toFinset, t ≠ s := by
      rw [eventually_all_finset]
      intro s _
      rcases eq_or_ne s 0 with rfl | hs
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (eventually_ne_nhds hs.symm)
    filter_upwards [this] with t ht h0
    exact ht t (by simp [Multiset.mem_toFinset, mem_roots Q0, IsRoot, h0]) rfl
  obtain ⟨t, ⟨u, hu, hut⟩, ht⟩ := (e1.and e2).exists
  refine ⟨u, hu, crit _ ?_⟩
  rw [hut, ← hQ]
  exact ht

end SimpleTraceFormula.Div
end
section
open Polynomial DefiniteUnitaryGroup
namespace SimpleTraceFormula.BrauerLocalSplitting
theorem exists_primitiveRoot_natDegree_minpoly_eq {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] [CharZero k]
    [DivisionRing D] [Algebra k D] [FiniteDimensional k D] [Algebra.IsCentral k D] {F : Type} [Field F] [Fintype F]
    (r : Res k F) {n : ℕ} (hn : 1 < n) (hd : Module.finrank k D = n ^ 2)
    (π : k) (h0 : π ≠ 0) (hπ : ∀ c : k, c ≠ 0 → ∃ m : ℤ, ‖c‖ = ‖π‖ ^ m) :
    ∃ x : D, x ^ (Fintype.card F ^ n - 1) = 1 ∧ (∀ j, x ^ j = 1 → (Fintype.card F ^ n - 1) ∣ j) ∧
      (minpoly k x).natDegree = n := by
  have hn0 : 0 < n := by omega
  obtain ⟨a, a1, a2, a3, H1⟩ := exists_abs hn0 hd (unit_n k k hn0) (Div.exists_reducedCharpoly₂ hn0 hd) (Div.reducedNorm_mul_divisionAlgebra hn0 hd)
  let _ : NormedDivisionRing D :=
    { toDivisionRing := inferInstance, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist D := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let _ : NormedAlgebra k D :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  change ∀ x : D, ‖x‖ ^ n = _ at a1
  have := FiniteDimensional.proper k D
  obtain ⟨κ, _, _, ⟨ρ⟩⟩ := exists_res D
  obtain ⟨φ, hρ⟩ := exists_alg r ρ
  let _ := φ.toAlgebra
  have H2 : ∀ x : D, (minpoly k x).natDegree ≤ n := Div.deg_le hn0 hd
  have H3 : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ ^ n = ‖π‖ ^ m := fun x hx => by
    rw [a1]
    apply hπ
    rw [← norm_ne_zero_iff, ← a1]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  obtain ⟨hf, -⟩ := e_f r ρ hρ H1 H2 hn hd π h0 H3
  have hc : Fintype.card κ = Fintype.card F ^ n := by rw [Module.card_eq_pow_finrank (K := F), hf]
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := κˣ)
  classical
  have hord : orderOf γ = Fintype.card F ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units, hc]
  set m := Fintype.card F ^ n - 1
  let g : (closedUnitBallSubring₉ k)[X] := X ^ m - 1
  have h1 : ((m : ℕ) : κ) ≠ 0 := by
    have : ((Fintype.card κ : ℕ) : κ) = 0 := FiniteField.cast_card_eq_zero κ
    have hm : Fintype.card κ = m + 1 := by have := Fintype.card_pos (α := κ); omega
    rw [hm, Nat.cast_add, Nat.cast_one, add_eq_zero_iff_eq_neg] at this
    rw [this]; exact neg_ne_zero.2 one_ne_zero
  obtain ⟨x, hx, hgx⟩ := hensel r ρ hρ g γ (by simp [g, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one])
    (by simp [g, derivative_X_pow, h1])
  have xm : (x : D) ^ m = 1 := by
    have := congrArg Subtype.val hgx
    rw [coe_unitBallEval] at this
    simpa [g, sub_eq_zero] using this
  refine ⟨x, xm, fun j hj => ?_, le_antisymm (H2 _) ?_⟩
  · rw [← hord]
    refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
    have : x ^ j = 1 := Subtype.ext (by simpa using hj)
    simpa [← hx] using congrArg ρ.red this
  · have htop : IntermediateField.adjoin F {(γ : κ)} = ⊤ := by
      refine eq_top_iff.2 fun z _ => ?_
      by_cases hz : z = 0
      · rw [hz]; exact zero_mem _
      obtain ⟨j, hj⟩ := hγ (Units.mk0 z hz)
      have : (((γ ^ j : κˣ)) : κ) = z := by rw [show γ ^ j = Units.mk0 z hz from hj]; rfl
      rw [← this, Units.val_zpow_eq_zpow_val]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self F _) _
    have := (Field.primitive_element_iff_minpoly_natDegree_eq F (γ : κ)).1 htop
    rw [← hf, ← this, ← hx]
    exact deg_red_le r ρ hρ H1 x
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (HasChar Match IsPrd reducedNorm₂ IsUnramifiedTwist LocalAlgebraAt Spl)
open WeilDeligneTheory (Mat)
namespace SimpleTraceFormula.Div
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [NormedDivisionRing D]
  [IsUltrametricDist D] [NormedAlgebra (Fv F v) D] [FiniteDimensional (Fv F v) D]
  [Algebra.IsCentral (Fv F v) D]

theorem divCore (hn : 0 < n) (hd : Module.finrank (Fv F v) D = n ^ 2)
    (ha : ∀ x : D, ‖x‖ ^ n = ‖reducedNorm₂ n (Fv F v) x‖)
    (H1 : ∀ x : D, ‖x‖ ≤ 1 → ∀ i, ‖(minpoly (Fv F v) x).coeff i‖ ≤ 1) :
    IsTopologicalGroup Dˣ ∧ LocallyCompactSpace Dˣ ∧ T2Space Dˣ ∧
  SecondCountableTopology Dˣ ∧ LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis Dˣ ∧ IsCompact (UniformizerFundamentalDomain v D) ∧ IsOpen (UniformizerFundamentalDomain v D) ∧
  (∀ x : Dˣ, ∃! k : ℤ, Units.map (algebraMap (Fv F v) D).toMonoidHom (SymplecticTransfer.unif v) ^ k * x ∈ UniformizerFundamentalDomain v D) ∧
  (∀ x : D, ∃ q, IsPrd n (Fv F v) x q) ∧ (∀ x : D, reducedNorm₂ n (Fv F v) x ^ n = Algebra.norm (Fv F v) x) ∧
  IsOpen {g : Dˣ | IsEllipticRegularDivision v n g} ∧ Dense {g : Dˣ | IsEllipticRegularDivision v n g} ∧
  (∀ (g : GLv (Fin n) v) (g' : Dˣ), Match g g' ↔ IsEllipticRegularDivision v n g' ∧ g.val.charpoly = minpoly (Fv F v) g'.val) ∧
  (∀ (g : GLv (Fin n) v) (g' : Dˣ), Match g g' → Ell g ∧ Match g⁻¹ g'⁻¹ ∧ (g ∈ GLUniformizerDomain v n ↔ g' ∈ UniformizerFundamentalDomain v D) ∧
    g.val.det = reducedNorm₂ n (Fv F v) g'.val ∧ ∀ g'', Match g g'' → IsConj g' g'') ∧
  (∀ g' : Dˣ, IsEllipticRegularDivision v n g' → ∃ g : GLv (Fin n) v, Match g g') ∧
  ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (r : ∀ k, Dˣ →* Mat (d k) ℂ) (c : ι → ℂ), (∀ k, IsIrreducibleSmoothDivisionRep (r k)) →
    (∀ k k', (∀ g, (r k g).trace = (r k' g).trace) → k = k') →
    (∀ g, IsEllipticRegularDivision v n g → ∑ k, c k * (r k g).trace = 0) → c = 0 := by
  have := DefiniteUnitaryGroup.properSpace_adicCompletion₂ v
  obtain ⟨-, tg, lc, t2, sc, lg⟩ := unitsB (D := D) (Fv F v)
  have dn : Dense {g : Dˣ | IsEllipticRegularDivision v n g} := by
    obtain ⟨y, hy⟩ := ell_ex hn hd ha H1
    have e : {g : Dˣ | IsEllipticRegularDivision v n g} =
        {g : Dˣ | LinearIndependent (Fv F v) (fun i : Fin n => (g : D) ^ (i : ℕ))} :=
      Set.ext fun g => natDegree_minpoly_eq_iff_linearIndependent_pow hn hd _
    rw [e]
    exact dense_linearIndependent_pow ((natDegree_minpoly_eq_iff_linearIndependent_pow hn hd _).1 hy)
  refine ⟨tg, lc, t2, sc, lg, (isOpen_isCompact_window hn hd ha).2, (isOpen_isCompact_window hn hd ha).1, existsUnique_unif_zpow_mul_mem_window hn hd ha, exists_reducedCharpoly₂ hn hd,
    nrd_pow_eq_algebraNorm hn hd, ell_open hn hd, dn, fun g g' => matchE hn hd g g', fun g g' h => ⟨?_,
    match_inv hn hd h, mem_WG_iff_mem_Win_of_match hn hd h, match_det hn h, fun g'' h' => ?_⟩, fun g' he => match_ex hn hd he,
    fun ι _ d r c hirr hdist h0 => irreducible_characters_linearIndependent dn d r c (fun k => (hirr k).1) (fun k => (hirr k).2) hdist h0⟩
  · show Irreducible g.val.charpoly
    rw [((matchE hn hd g g').1 h).2]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  · obtain ⟨c, c0, hc⟩ := sn hn hd h.2 h'.2
    have hc' : Units.mk0 c c0 * g' = g'' * Units.mk0 c c0 := Units.ext hc
    exact isConj_iff.2 ⟨Units.mk0 c c0, by rw [hc', mul_inv_cancel_right]⟩

end SimpleTraceFormula.Div
end
section
open AdelicSymplecticBasics (Pl Fv)
namespace SimpleTraceFormula

theorem Div.topEq {K D : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedRing D] [NormedAlgebra K D]
    [FiniteDimensional K D] :
    ∀ τ : TopologicalSpace D, @IsModuleTopology K _ D _ _ τ → τ = UniformSpace.toTopologicalSpace := by
  have h2 : IsModuleTopology K D := isModuleTopologyOfFiniteDimensional
  intro τ h
  exact h.eq_moduleTopology'.trans h2.eq_moduleTopology'.symm

theorem div : DivisionAlgebraUnitsProperties := by
  intro F _ _ v n D _ _ _ τ _ hn hu _ hd
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hd]; positivity)
  let DR : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun h => Or.inl (hu a h)
  obtain ⟨a, a1, a2, a3, H1⟩ := DefiniteUnitaryGroup.exists_abs (k := Fv F v) (D := D) hn hd (DefiniteUnitaryGroup.unit_n (Fv F v) _ hn)
    (Div.exists_reducedCharpoly₂ hn hd) (Div.reducedNorm_mul_divisionAlgebra hn hd)
  let N : NormedDivisionRing D :=
    { toDivisionRing := DR, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist D := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let NA : NormedAlgebra (Fv F v) D :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  have := DefiniteUnitaryGroup.properSpace_adicCompletion₂ v
  have e : τ = UniformSpace.toTopologicalSpace := Div.topEq τ ‹_›
  have core := Div.divCore (v := v) (D := D) hn hd a1 H1
  beta_reduce
  subst e
  exact core

end SimpleTraceFormula
end
