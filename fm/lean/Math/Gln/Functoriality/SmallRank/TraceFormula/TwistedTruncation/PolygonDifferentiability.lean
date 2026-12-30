import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonInvariance
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.BlockDegree
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.NormalisedPolygon
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
section
open NumberField Matrix Module Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Cx
open MinorNorms MatrixEntryBounds₄ FundamentalDomainFolding
variable {N : ℕ} {K : Type} [Field K] [NumberField K]
theorem blockTriangular_mul_standardInclusion {R : Type} [CommRing R] {i : ℕ} {g : Matrix (Fin N) (Fin N) R} (h : ∀ a c : Fin N, (c : ℕ) < i → i ≤ (a : ℕ) → g a c = 0) :
    g * MatrixEntryBounds₄.sI R N i = MatrixEntryBounds₄.sI R N i * g.submatrix Subtype.val Subtype.val := by
  ext a c
  rw [MatrixEntryBounds₄.mul_initialInclusion_apply]
  refine Eq.trans ?_ (MatrixEntryBounds₄.initialInclusion_mul_apply (g.submatrix Subtype.val Subtype.val) a c).symm
  split_ifs with e
  · rfl
  · exact h a c.1 c.2 (not_lt.1 e)
theorem blockTriangular_inv₂ {i : ℕ} {b : GL (Fin N) ℂ} (h : ∀ a c : Fin N, (c : ℕ) < i → i ≤ (a : ℕ) → b.val a c = 0) :
    ∀ a c : Fin N, (c : ℕ) < i → i ≤ (a : ℕ) → (b⁻¹).val a c = 0 := by
  let _ : Invertible b.val := b.invertible
  let f : Fin N → ℕ := fun a => if (a : ℕ) < i then 0 else 1
  have hb : b.val.BlockTriangular f := fun a c hac => by
    simp only [f] at hac
    split_ifs at hac with h1 h2
    · omega
    · exact h a c h1 (not_lt.1 h2)
    · omega
    · omega
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  rw [← Matrix.coe_units_inv] at this
  intro a c h1 h2
  exact this (by simp only [f]; rw [if_pos h1, if_neg (not_lt.2 h2)]; omega)
theorem hasDerivAt_degree_standardSubspace (i : ℕ) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (w : AutomorphicRepresentationsGL.CP K) (b k : GL (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) (hY : Yᴴ = Y)
    (hb : ∀ a c : Fin N, (c : ℕ) < i → i ≤ (a : ℕ) → b.val a c = 0) (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) (hx : x.1.2 w = b * k) :
    HasDerivAt (fun t : ℝ => deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y t)) (standardFlagSubspace K N i))
      (2 * (∑ a : Fin N, if (a : ℕ) < i then (k.val * Y * (k⁻¹).val) a a else 0).re) 0 := by
  obtain ⟨T, T', hB, h1, h2⟩ := std_bas K N i
  set B := columnMatrix₄ (fun j => ((Module.finBasis K (standardFlagSubspace K N i) j : standardFlagSubspace K N i) : Fin N → K)) with hBd
  set S := MatrixEntryBounds₄.sI ℂ N i with hS
  let Tc := T.map (AutomorphicRepresentationsGL.coE w)
  let Tc' := T'.map (AutomorphicRepresentationsGL.coE w)
  have hT1 : Tc * Tc' = 1 := by
    simp only [Tc, Tc']; rw [← Matrix.map_mul, h1]; simp
  have hT2 : Tc' * Tc = 1 := by
    simp only [Tc, Tc']; rw [← Matrix.map_mul, h2]; simp
  let E : Matrix {a : Fin N // (a : ℕ) < i} {a : Fin N // (a : ℕ) < i} ℂ := (b⁻¹).val.submatrix Subtype.val Subtype.val
  let F : Matrix {a : Fin N // (a : ℕ) < i} {a : Fin N // (a : ℕ) < i} ℂ := b.val.submatrix Subtype.val Subtype.val
  have t1 : b.val * S = S * F := blockTriangular_mul_standardInclusion hb
  have t2 : (b⁻¹).val * S = S * E := blockTriangular_mul_standardInclusion (blockTriangular_inv₂ hb)
  have cancel : ∀ {P Q : Matrix {a : Fin N // (a : ℕ) < i} {a : Fin N // (a : ℕ) < i} ℂ}, S * P = S * Q → P = Q := fun {P Q} h => by
    have := congrArg (fun Z => Sᴴ * Z) h
    simpa only [← Matrix.mul_assoc, MatrixEntryBounds₄.conjTranspose_sI_mul_self, hS, Matrix.one_mul] using this
  have hEF : E * F = 1 := cancel (by
    rw [Matrix.mul_one, ← Matrix.mul_assoc, ← t2, Matrix.mul_assoc, ← t1, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul])
  have hFE : F * E = 1 := cancel (by
    rw [Matrix.mul_one, ← Matrix.mul_assoc, ← t1, Matrix.mul_assoc, ← t2, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul])
  let D := E * Tc
  let D' := Tc' * F
  have hD : D * D' = 1 := by
    calc D * D' = E * (Tc * Tc') * F := by simp only [D, D', Matrix.mul_assoc]
      _ = 1 := by rw [hT1, Matrix.mul_one, hEF]
  have hD' : D' * D = 1 := by
    calc D' * D = Tc' * (F * E) * Tc := by simp only [D, D', Matrix.mul_assoc]
      _ = 1 := by rw [hFE, Matrix.mul_one, hT2]
  let U := (k⁻¹).val * S
  have hki : (k⁻¹).val = k.valᴴ := inv_eq_conjTranspose_of_mem_KU hk
  have hkk : k.val * k.valᴴ = 1 := by rw [← hki]; exact Units.mul_inv k
  have hU : Uᴴ * U = 1 := by
    calc Uᴴ * U = Sᴴ * (k.val * k.valᴴ) * S := by
          simp only [U, conjTranspose_mul, hki, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hkk, Matrix.mul_one]; exact MatrixEntryBounds₄.conjTranspose_sI_mul_self
  have key := gram_der hU hD hD' hY (matrixDeriv_inv_expG Y) (by simp [AutomorphicRepresentationsGL.Loc.expG_zero])
  have hmap : B.map (AutomorphicRepresentationsGL.coE w) = S * Tc := by
    rw [hB, Matrix.map_mul, MatrixEntryBounds₄.sI_map_ringHom]
  have hinv : ∀ t, ((x.1.2 w * AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w) = ((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * (U * D) := fun t => by
    rw [hx, hmap]
    simp only [_root_.mul_inv_rev, Units.val_mul, U, D, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (b⁻¹).val, t2, Matrix.mul_assoc]
  have fn : (fun t : ℝ => deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y t)) (standardFlagSubspace K N i)) = fun t =>
      (degB x B + Real.log (nuC w (x.1.2 w) B)) -
        Real.log ((((((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * (U * D))ᴴ * (((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * (U * D))).det).re) := by
    funext t
    show degB _ B = _
    rw [basisDegree_mul_jC]
    unfold nuC
    rw [hinv t]
  rw [fn]
  refine (key.const_sub _).congr_deriv ?_
  have e : Uᴴ * Y * U = Sᴴ * (k.val * Y * (k⁻¹).val) * S := by
    simp only [U, conjTranspose_mul, hki, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, MatrixEntryBounds₄.trace_initialInclusion_compression]
  ring
theorem deg_diff (x : AutomorphicRepresentationsGL.GA K (Fin N)) (w : AutomorphicRepresentationsGL.CP K) (Y : Matrix (Fin N) (Fin N) ℂ) (W : Submodule K (Fin N → K)) :
    DifferentiableAt ℝ (fun t : ℝ => deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y t)) W) 0 := by
  obtain ⟨B, hBd⟩ : ∃ B, B = columnMatrix₄ (fun j => ((Module.finBasis K W j : W) : Fin N → K)) := ⟨_, rfl⟩
  have hB : HasNonzeroMaximalMinor B := hBd ▸ AntidiagonalForm.nz_columnMatrix_of_linearIndependent ((Module.finBasis K W).linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  set A := ((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w) with hA
  have hinv : ∀ t, ((x.1.2 w * AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w) = ((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * A := fun t => by
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  have fn : (fun t : ℝ => deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y t)) W) = fun t =>
      (degB x B + Real.log (nuC w (x.1.2 w) B)) -
        Real.log ((((((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * A)ᴴ * (((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * A)).det).re) := by
    funext t
    have : deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y t)) W = degB (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y t)) B := by rw [hBd]; rfl
    rw [this, basisDegree_mul_jC]
    unfold nuC
    rw [hinv t]
  rw [fn]
  have hP := matrixDeriv_mul (matrixDeriv_inv_expG Y) (UnitaryWhittaker.O.HasMatrixDerivAt.const A 0)
  have hd := UnitaryWhittaker.O.HasMatrixDerivAt.det (matrixDeriv_mul (MD_conjTranspose hP) hP)
  have e0 : (((((AutomorphicRepresentationsGL.matrixExpGL Y 0)⁻¹).val * A)ᴴ * (((AutomorphicRepresentationsGL.matrixExpGL Y 0)⁻¹).val * A)).det).re ≠ 0 := by
    have h0 : ((AutomorphicRepresentationsGL.matrixExpGL Y 0)⁻¹).val * A = ((x.1.2 w * AutomorphicRepresentationsGL.matrixExpGL Y 0)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w) := (hinv 0).symm
    have : (((((AutomorphicRepresentationsGL.matrixExpGL Y 0)⁻¹).val * A)ᴴ * (((AutomorphicRepresentationsGL.matrixExpGL Y 0)⁻¹).val * A)).det).re = nuC w (x.1.2 w * AutomorphicRepresentationsGL.matrixExpGL Y 0) B := by
      unfold nuC; rw [h0]
    rw [this, nuC_eq_gramDet]
    exact (gramDet_inv_mul_pos _ _ (nz_map _ hB)).ne'
  have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).differentiableAt
  exact (differentiableAt_const _).sub (DifferentiableAt.log h1 e0)
theorem std_top (K : Type) [Field K] [NumberField K] (N : ℕ) : standardFlagSubspace K N N = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by rw [Ch.rk_std le_rfl]; simp)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem stab {h2 : DegreeSupermodularNorthcott} {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Yᴴ = Y) (x : AdelicGeneralLinear E N) (w : AutomorphicRepresentationsGL.CP E) {k : ℕ} (k1 : 1 ≤ k) (kN : k < N)
    (hg : 0 < (adelicDegreeFunction h2 x).gap k) {W : Submodule E (Fin N → E)} (hW : finrank E W = k) (hd : deg x W = (adelicDegreeFunction h2 x).p k) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (adelicDegreeFunction h2 (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s))).p k = deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) W := by
  obtain ⟨c, hc, hf⟩ := deg_flow (K := E) hY
  have hcont : Continuous fun s : ℝ => 6 * (c * |s|) * k := by fun_prop
  have := (hcont.tendsto 0).eventually (Iio_mem_nhds (a := (adelicDegreeFunction h2 x).gap k) (by simpa using hg))
  filter_upwards [this] with s hs
  exact (Cl.std (cl_flow hf x w s) (by positivity) k1 kN hs hW hd).symm
theorem exists_submodule_degree_eq_polygon_of_gap_pos (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) {k : ℕ} (k1 : 1 ≤ k) (kN : k < N) (hg : 0 < (adelicDegreeFunction h2 x).gap k) :
    ∃ W : Submodule E (Fin N → E), finrank E W = k ∧ deg x W = (adelicDegreeFunction h2 x).p k := by
  have kN' : k < finrank E (Fin N → E) := by simpa using kN
  obtain ⟨W, r, d⟩ := (hn1 E _ (adelicDegreeFunction h2 x)).2.2.1 k kN'.le
  exact ⟨W, r, d.trans ((hn2 E _ (adelicDegreeFunction h2 x)).2.1 k k1 kN' hg)⟩
theorem qv_locally_eq_deg_add_deg_sub_deg_top {h2 : DegreeSupermodularNorthcott} {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Yᴴ = Y) (x : AdelicGeneralLinear E N) (w : AutomorphicRepresentationsGL.CP E) (i : Fin (N / 2))
    (g1 : 0 < (adelicDegreeFunction h2 x).gap ((i : ℕ) + 1)) (g2 : 0 < (adelicDegreeFunction h2 x).gap (N - ((i : ℕ) + 1)))
    {W W' : Submodule E (Fin N → E)} (r : finrank E W = (i : ℕ) + 1) (r' : finrank E W' = N - ((i : ℕ) + 1))
    (d : deg x W = (adelicDegreeFunction h2 x).p ((i : ℕ) + 1)) (d' : deg x W' = (adelicDegreeFunction h2 x).p (N - ((i : ℕ) + 1))) :
    (fun s : ℝ => halfPolygonVector h2 (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) i) =ᶠ[𝓝 0] fun s =>
      deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) W + deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) W' - deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) ⊤ := by
  have hi := i.2
  have l1 : (i : ℕ) + 1 < N := by omega
  have l2 : (i : ℕ) + 1 ≤ N := l1.le
  filter_upwards [stab hY x w (by omega) l1 g1 r d, stab hY x w (by omega) (by omega) g2 r' d'] with s e1 e2
  have hN : (N : ℝ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  unfold halfPolygonVector pol
  rw [e1, e2, Nat.cast_sub l2]
  push_cast
  field_simp
  ring
end Cx
open Cx in
theorem dq : PolygonDifferentiableAlongExp := by
  intro h1 h2 E _ _ _ N x w Y i hY g1 g2
  have hi := i.2
  have l1 : (i : ℕ) + 1 < N := by omega
  obtain ⟨W, r, d⟩ := exists_submodule_degree_eq_polygon_of_gap_pos h2 x (by omega) l1 g1
  obtain ⟨W', r', d'⟩ := exists_submodule_degree_eq_polygon_of_gap_pos h2 x (k := N - ((i : ℕ) + 1)) (by omega) (by omega) g2
  refine ⟨(((deg_diff x w Y W).add (deg_diff x w Y W')).sub (deg_diff x w Y ⊤)).congr_of_eventuallyEq
    (qv_locally_eq_deg_add_deg_sub_deg_top hY x w i g1 g2 r r' d d'), fun b k hb hk hx e1 e2 => ?_⟩
  have f1 := hasDerivAt_degree_standardSubspace ((i : ℕ) + 1) x w b k Y hY (fun a c h h' => hb a c (FundamentalDomainFolding.bk_lt_bk_of_mem (by simp) h h')) hk hx
  have f2 := hasDerivAt_degree_standardSubspace (N - ((i : ℕ) + 1)) x w b k Y hY (fun a c h h' => hb a c (FundamentalDomainFolding.bk_lt_bk_of_mem (by simp) h h')) hk hx
  have f3 := hasDerivAt_degree_standardSubspace N x w b k Y hY (fun a c h h' => absurd a.2 (not_lt.2 h')) hk hx
  rw [std_top] at f3
  refine (((f1.add f2).sub f3).congr_of_eventuallyEq
    (qv_locally_eq_deg_add_deg_sub_deg_top hY x w i g1 g2 (Ch.rk_std l1.le) (Ch.rk_std (by omega)) e1 e2)).congr_deriv ?_
  simp only [lq, Fin.is_lt, if_true, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have : (∑ a : Fin N, (k.val * Y * (k⁻¹).val) a a) = trace (k.val * Y * (k⁻¹).val) := rfl
  simp only [this]
  ring
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace BlockStartIndex
open Ct
theorem low_card {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (hP : ∀ a b : Fin N, a ≤ b → P b → P a) :
    ∀ a : Fin N, P a ↔ (a : ℕ) < (Finset.univ.filter P).card := by
  classical
  have ex : ∃ n : ℕ, ¬ ∃ h : n < N, P ⟨n, h⟩ := ⟨N, fun ⟨h, _⟩ => lt_irrefl _ h⟩
  set n := Nat.find ex with hn
  have h1 : ¬ ∃ h : n < N, P ⟨n, h⟩ := Nat.find_spec ex
  have h2 : ∀ k, k < n → ∃ h : k < N, P ⟨k, h⟩ := fun k hk => by
    have := Nat.find_min ex hk
    exact not_not.1 this
  have hnN : n ≤ N := by
    rcases Nat.eq_zero_or_pos n with h | h
    · omega
    · obtain ⟨q, -⟩ := h2 (n - 1) (by omega)
      omega
  have key : ∀ a : Fin N, P a ↔ (a : ℕ) < n := fun a => by
    constructor
    · intro h
      by_contra hc
      have hlt : n < N := by have := a.2; omega
      exact h1 ⟨hlt, hP ⟨n, hlt⟩ a (by simpa [Fin.le_def] using not_lt.1 hc) h⟩
    · intro h
      obtain ⟨_, q⟩ := h2 a h
      exact q
  have cd : (Finset.univ.filter P).card = n := by
    rw [← Finset.card_range n]
    refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_range.2 ((key a).1 (Finset.mem_filter.1 ha).2)
    · intro a _ b _ e
      exact Fin.ext e
    · intro b hb
      have hb' := Finset.mem_range.1 hb
      exact ⟨⟨b, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (key _).2 hb'⟩, rfl⟩
  intro a
  rw [cd]
  exact key a

theorem blockStart_le₂ (N : ℕ) (I : Finset ℕ) (c : ℕ) : sJ N I c ≤ N := by
  have := Finset.card_le_univ (Finset.univ.filter fun a : Fin N => bk I a < c)
  simpa [sJ] using this

theorem blockStart_eq_zero_or_eq_or_mem (N : ℕ) (I : Finset ℕ) (c : ℕ) : sJ N I c = 0 ∨ sJ N I c = N ∨ sJ N I c ∈ I := by
  by_cases h0 : sJ N I c = 0
  · exact Or.inl h0
  by_cases h1 : sJ N I c = N
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ?_)
  have hle := blockStart_le₂ N I c
  have key := low_card (N := N) (fun a => bk I a < c)
    (fun a b hab h => lt_of_le_of_lt (Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans (Fin.le_def.1 hab)⟩)) h)
  set s := sJ N I c with hs
  have hs' : (Finset.univ.filter fun a : Fin N => bk I a < c).card = s := rfl
  rw [hs'] at key
  have ha : bk I (⟨s - 1, by omega⟩ : Fin N) < c := (key _).2 (by simp; omega)
  have hb : ¬ bk I (⟨s, by omega⟩ : Fin N) < c := fun h => lt_irrefl _ ((key _).1 h)
  by_contra hc
  apply hb
  refine lt_of_le_of_lt (Finset.card_le_card (fun i hi => ?_)) ha
  simp only [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have : i ≠ s := fun e => hc (e ▸ hi.1)
  have := hi.2
  omega

theorem blockStart_succ (N : ℕ) (I : Finset ℕ) (c : ℕ) : sJ N I (c + 1) = sJ N I c + nB N I c := by
  unfold sJ nB
  have : (Finset.univ.filter fun a : Fin N => bk I a < c + 1) =
      (Finset.univ.filter fun a : Fin N => bk I a < c) ∪ (Finset.univ.filter fun a : Fin N => bk I a = c) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  rw [this, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro a _ h e
  omega

theorem nB_le_dim (N : ℕ) (I : Finset ℕ) (c : ℕ) : nB N I c ≤ N := by
  have := Finset.card_le_univ (Finset.univ.filter fun a : Fin N => bk I a = c)
  simpa [nB] using this

variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem std_zero : standardFlagSubspace E N 0 = ⊥ := by
  simp [standardFlagSubspace]

theorem Ec_eq_pol_add (h2 : DegreeSupermodularNorthcott) {I : Finset ℕ} (hI : IsThetaStableBreakSet N I) (hN : 1 ≤ N) (m : AdelicGeneralLinear E N) (hs : standardFlagPolygonIndicator h2 I m = 1) (c : ℕ) :
    StandardBlockDegree I c m = pol h2 m (sJ N I c) + (sJ N I c : ℝ) / N * deg m ⊤ := by
  have hj : ∀ j ∈ I, deg m (standardFlagSubspace E N j) = (adelicDegreeFunction h2 m).p j := by
    by_contra hc
    unfold standardFlagPolygonIndicator at hs
    rw [if_neg hc] at hs
    exact zero_ne_one hs
  obtain ⟨a, b, -⟩ := hn1 E (Fin N → E) (adelicDegreeFunction h2 m)
  rw [Module.finrank_fin_fun] at b
  have e : StandardBlockDegree I c m = (adelicDegreeFunction h2 m).p (sJ N I c) := by
    unfold StandardBlockDegree
    rcases blockStart_eq_zero_or_eq_or_mem N I c with h | h | h
    · rw [h, std_zero, a]
      exact (h2 E N m).1
    · rw [h, Cx.std_top, b]
      rfl
    · exact hj _ h
  rw [e]
  unfold pol
  ring

theorem term_bd {n1 n2 a b a' b' S : ℝ} {M : ℝ} (h1 : 0 ≤ n1) (h1' : n1 ≤ M) (h2 : 0 ≤ n2) (h2' : n2 ≤ M)
    (ha : 0 ≤ a) (ha' : a ≤ S) (hb : 0 ≤ b) (hb' : b ≤ S) (hc : 0 ≤ a') (hc' : a' ≤ S) (hd : 0 ≤ b') (hd' : b' ≤ S) :
    |n2 * (a - b) - n1 * (a' - b')| ≤ 2 * M * S := by
  have x : |a - b| ≤ S := abs_le.2 ⟨by linarith, by linarith⟩
  have y : |a' - b'| ≤ S := abs_le.2 ⟨by linarith, by linarith⟩
  have hS : 0 ≤ S := ha.trans ha'
  have u : |n2 * (a - b)| ≤ M * S := by
    rw [abs_mul, abs_of_nonneg h2]
    exact mul_le_mul h2' x (abs_nonneg _) (h2.trans h2')
  have v : |n1 * (a' - b')| ≤ M * S := by
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul h1' y (abs_nonneg _) (h1.trans h1')
  calc _ ≤ |n2 * (a - b)| + |n1 * (a' - b')| := abs_sub _ _
    _ ≤ _ := by linarith
end BlockStartIndex
namespace Ct
open BlockStartIndex
theorem dbound : ModulusBoundedByPolygon := by
  intro E _ _ N I I' hI hN
  refine ⟨((nestedBlockPairs N I I').card : ℝ) * (2 * N), fun h2 m hm hs S hS hp => ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  set Tt := ∑ r ∈ nestedBlockPairs N I I', ((nB N I' r.2 : ℝ) * BlockLogNormDet I' r.1 m - (nB N I' r.1 : ℝ) * BlockLogNormDet I' r.2 m) with hTt
  have hL : ∀ p, BlockLogNormDet I' p m = pol h2 m (sJ N I' (p + 1)) - pol h2 m (sJ N I' p) + (nB N I' p : ℝ) / N * deg m ⊤ := fun p => by
    unfold BlockLogNormDet
    rw [Ec_eq_pol_add h2 hI hN m hs, Ec_eq_pol_add h2 hI hN m hs, blockStart_succ]
    push_cast
    rw [← blockStart_succ]
    ring
  have hP0 : ∀ c, 0 ≤ pol h2 m (sJ N I' c) := fun c => FiniteTestFunction₂.pol_nonneg h2 hN m (blockStart_le₂ N I' c)
  have hP1 : ∀ c, pol h2 m (sJ N I' c) ≤ S := fun c => hp _ (blockStart_le₂ N I' c)
  have hn0 : ∀ c, (0 : ℝ) ≤ (nB N I' c : ℝ) := fun c => Nat.cast_nonneg _
  have hn1' : ∀ c, (nB N I' c : ℝ) ≤ N := fun c => by exact_mod_cast nB_le_dim N I' c
  have ht : ∀ r ∈ nestedBlockPairs N I I', |(nB N I' r.2 : ℝ) * BlockLogNormDet I' r.1 m - (nB N I' r.1 : ℝ) * BlockLogNormDet I' r.2 m| ≤ 2 * N * S := fun r _ => by
    have e : (nB N I' r.2 : ℝ) * BlockLogNormDet I' r.1 m - (nB N I' r.1 : ℝ) * BlockLogNormDet I' r.2 m =
        (nB N I' r.2 : ℝ) * (pol h2 m (sJ N I' (r.1 + 1)) - pol h2 m (sJ N I' r.1)) -
        (nB N I' r.1 : ℝ) * (pol h2 m (sJ N I' (r.2 + 1)) - pol h2 m (sJ N I' r.2)) := by
      rw [hL, hL]
      ring
    rw [e]
    exact term_bd (hn0 _) (hn1' _) (hn0 _) (hn1' _) (hP0 _) (hP1 _) (hP0 _) (hP1 _) (hP0 _) (hP1 _) (hP0 _) (hP1 _)
  have hb : |Tt| ≤ ((nestedBlockPairs N I I').card : ℝ) * (2 * N) * (S + 1) := by
    calc |Tt| ≤ ∑ r ∈ nestedBlockPairs N I I', |(nB N I' r.2 : ℝ) * BlockLogNormDet I' r.1 m - (nB N I' r.1 : ℝ) * BlockLogNormDet I' r.2 m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ nestedBlockPairs N I I', 2 * (N : ℝ) * S := Finset.sum_le_sum ht
      _ = ((nestedBlockPairs N I I').card : ℝ) * (2 * N) * S := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (by linarith)
          positivity
  have hd : dF I I' m = Real.exp Tt := rfl
  rw [hd, ← Real.exp_neg]
  exact ⟨Real.exp_le_exp.2 (le_trans (le_abs_self _) hb), Real.exp_le_exp.2 (le_trans (neg_le_abs _) hb)⟩
end Ct
end C
end TwistedTraceFormula
end
end
