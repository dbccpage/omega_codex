import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeRelation.TwoVariableRelation

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CentralPolynomialRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem exists_bl_mul_uni_eq_uni_mul_bl (hbl : AllBlockMatrixIdentities) {R : Type} [CommRing R] {i l : ℕ} (a : GL (Fin i) R) (d : GL (Fin l) R) (X : Blk (i + l) i → R) :
    ∃ X' : Blk (i + l) i → R, bl a d * uni X = uni X' * bl a d := by
  obtain ⟨γ, hγ⟩ := ((hbl R i l).val a d).2.2.2
  have := hγ R (RingHom.id R) X
  simp only [GeneralLinearGroup.map_id, MonoidHom.id_apply] at this
  exact ⟨_, this⟩

theorem bl_one_pow (hbl : AllBlockMatrixIdentities) {R : Type} [CommRing R] {i l : ℕ} (a : GL (Fin i) R) (n : ℕ) :
    (bl a (1 : GL (Fin l) R)) ^ n = bl (a ^ n) 1 := by
  induction n with
  | zero => simp [(hbl R i l).mul.1]
  | succ n ih => rw [pow_succ, ih, ← (hbl R i l).mul.2, pow_succ, mul_one]

variable {k : Type} [Field k] [NumberField k] {u : Pl k} {i l : ℕ}

theorem comm (C : AdelicGLComponentProperties k i) {g : G k i} (hg : gv u g = 1) (x : GL (Fin i) (u.adicCompletion k)) :
    g * finitePlaceEmbedding u x = finitePlaceEmbedding u x * g := by
  apply C.ext
  · simp [map_mul, (C.jF u x).1]
  · intro v
    by_cases hv : v = u
    · subst hv; simp [map_mul, (C.jF v x).2.1, hg]
    · simp [map_mul, (C.jF u x).2.2 v hv]

theorem jFin_bl₂ (hbl : AllBlockMatrixIdentities) (a : GL (Fin i) (u.adicCompletion k)) (d : GL (Fin l) (u.adicCompletion k)) :
    finitePlaceEmbedding u (bl a d) = bl (finitePlaceEmbedding u a) (finitePlaceEmbedding u d) := by
  unfold finitePlaceEmbedding; exact (((hbl _ i l).map (Ad k) a d).2 _).1

theorem j_uni (hbl : AllBlockMatrixIdentities) (X : Blk (i + l) i → u.adicCompletion k) : ∃ Y : Blk (i + l) i → Ad k, finitePlaceEmbedding u (uni X) = uni Y := by
  unfold finitePlaceEmbedding; exact ⟨_, (((hbl _ i l).map (Ad k) 1 1).2 _).2.2 X⟩

theorem bl_mem_KO (hbl : AllBlockMatrixIdentities) {κ : GL (Fin i) (u.adicCompletion k)} {κ' : GL (Fin l) (u.adicCompletion k)} (h : κ ∈ KO u i)
    (h' : κ' ∈ KO u l) : bl κ κ' ∈ KO u (i + l) := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨bl x y, ((hbl _ i l).map _ x y).1 _⟩

section
variable (hbl : AllBlockMatrixIdentities) {Θ : G k (i + l) → ℂ} {g' : G k (i + l)} (hg : ∀ x, g' * finitePlaceEmbedding u x = finitePlaceEmbedding u x * g')
include hbl hg

omit Θ in
theorem fid (a : G k i) (d : G k l) x y : bl (a * finitePlaceEmbedding u x) (d * finitePlaceEmbedding u y) * g' = bl a d * g' * finitePlaceEmbedding u (bl x y) := by
  rw [(hbl _ i l).mul.2, ← jFin_bl₂ hbl, mul_assoc, mul_assoc, hg]

theorem f_inv {a : Multiset ℂ} (hS : Sat u Θ a) : (fun z : G k i × G k l => Θ (bl z.1 z.2 * g')) ∈ Inv u i l :=
  fun κ hκ κ' hκ' a d => by
    show Θ (bl (a * finitePlaceEmbedding u κ) (d * finitePlaceEmbedding u κ') * g') = Θ (bl a d * g')
    rw [fid hbl hg, hS.2.1 _ (bl_mem_KO hbl hκ hκ')]

theorem f_rel (hcos : St_cos) (hsat : St_sat) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {a : Multiset ℂ} (hS : Sat u Θ a)
    (hU : ∀ (x : Blk (i + l) i → Ad k) g, Θ (uni x * g) = Θ g) (j : ℕ) (hj : j ≤ i + l) (z : G k i × G k l) :
    ∑ p ∈ ad i l j, (q u : ℂ) ^ (p.1 * (l - p.2)) *
      TA u ϖ i l p.1 (RightHeckeOperator u ϖ i l p.2 fun z : G k i × G k l => Θ (bl z.1 z.2 * g')) z =
      hecke u (blockScalarDiagonal j ϖ) Θ (bl z.1 z.2 * g') := by
  have h := hsat k u i l ϖ (fun x => Θ (bl z.1 z.2 * g' * finitePlaceEmbedding u x)) hϖ (fun X y => by
      obtain ⟨Y, hY⟩ := j_uni hbl X
      obtain ⟨Y', hY'⟩ := exists_bl_mul_uni_eq_uni_mul_bl hbl z.1 z.2 Y
      show Θ (bl z.1 z.2 * g' * finitePlaceEmbedding u (uni X * y)) = Θ (bl z.1 z.2 * g' * finitePlaceEmbedding u y)
      rw [map_mul, ← mul_assoc, mul_assoc (bl z.1 z.2), hg, hY, ← mul_assoc, hY', mul_assoc, mul_assoc, hU, ← mul_assoc])
    (fun x hx y => by
      show Θ (bl z.1 z.2 * g' * finitePlaceEmbedding u (y * x)) = Θ (bl z.1 z.2 * g' * finitePlaceEmbedding u y)
      rw [map_mul, ← mul_assoc, hS.2.1 x hx]) j hj
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
  rw [TA_eq_sum_cosets, sum_oS_eq_finsum_orbit u ϖ hcos hϖ hp.1.1]
  simp only [TB_eq_sum_cosets, sum_oS_eq_finsum_orbit u ϖ hcos hϖ hp.1.2, fid hbl hg]
end

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.St_sim → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → AllBlockMatrixIdentities → St_sat → St_nil → St_pol := by
  intro hb hiwa hsim hcm hbl hsat hnil k _ _ u i l ϖ a hϖ
  by_cases ha : a.card = i + l
  swap
  · exact ⟨1, one_ne_zero, fun Θ _ hS => absurd hS.1 ha⟩
  have hq : 0 < q u := by
    obtain ⟨⟨lp, f, h⟩, -⟩ := hsim k
    rw [(h u).2.2.1]
    exact pow_pos (by exact_mod_cast (h u).1.pos) _
  have hs : ((√(q u) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hs2 : ((√(q u) : ℝ) : ℂ) ^ 2 = (q u : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq.le
  obtain ⟨P, hP, h⟩ := core hnil hb.cos hcm hϖ a ha _ hs
  refine ⟨P, hP, fun Θ hU hS g => ?_⟩
  have C := hb.cmp k (i + l)
  obtain ⟨g', hg', hgg⟩ : ∃ g', gv u g' = 1 ∧ g = finitePlaceEmbedding u (gv u g) * g' :=
    ⟨(finitePlaceEmbedding u (gv u g))⁻¹ * g, by simp [map_mul, (C.jF u _).2.1], by simp⟩
  have hc := comm C hg'
  obtain ⟨t, ⟨y, κ, hy, hκ, hx0⟩, -⟩ := hiwa k u (i + l) ϖ hϖ (gv u g)
  obtain ⟨X, a1, d1, -, -, rfl⟩ := ((hbl _ i l).uni y).1 hy
  rw [(hbl _ i l).dg, mul_assoc (uni X), ← (hbl _ i l).mul.2] at hx0
  set a0 := a1 * dg fun a => ϖ ^ t (Fin.castAdd l a) with ha0
  set d0 := d1 * dg fun a => ϖ ^ t (Fin.natAdd i a) with hd0
  have key : ∀ n : ℕ, Θ ((finitePlaceEmbedding u (blockScalarDiagonal i ϖ) : G k (i + l)) ^ n * g) =
      Θ (bl (finitePlaceEmbedding u a0 * finitePlaceEmbedding u (blockScalarDiagonal i ϖ) ^ n) (finitePlaceEmbedding u d0) * g') := by
    intro n
    obtain ⟨X', hX'⟩ := exists_bl_mul_uni_eq_uni_mul_bl hbl ((blockScalarDiagonal i ϖ : GL (Fin i) (u.adicCompletion k)) ^ n) (1 : GL (Fin l) _) X
    obtain ⟨Y, hY⟩ := j_uni hbl X'
    have e : (blockScalarDiagonal i ϖ : GL (Fin (i + l)) (u.adicCompletion k)) ^ n * gv u g =
        uni X' * bl (a0 * blockScalarDiagonal i ϖ ^ n) d0 * κ := by
      rw [hx0, (hbl _ i l).diagonalEqBlock, bl_one_pow hbl, ← mul_assoc, ← mul_assoc, hX', mul_assoc (uni X'), ← (hbl _ i l).mul.2, one_mul,
        (Commute.pow_left (show Commute (blockScalarDiagonal i ϖ) a0 from GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃ ϖ a0) n).eq]
    rw [hgg, ← map_pow, ← mul_assoc, ← map_mul, e, map_mul, map_mul, hY, mul_assoc, ← hc, ← mul_assoc, hS.2.1 κ hκ,
      mul_assoc, hU, jFin_bl₂ hbl, map_mul, map_pow]
  simp only [key]
  refine h _ (f_inv hbl hc hS) (fun j hj z => ?_) (finitePlaceEmbedding u a0, finitePlaceEmbedding u d0)
  rw [hs2, f_rel hbl hc hb.cos hsat hϖ hS hU j hj z]
  exact hS.2.2 ϖ hϖ j hj _

end GeneralLinearForms.GodementJacquet.CentralPolynomialRelation
