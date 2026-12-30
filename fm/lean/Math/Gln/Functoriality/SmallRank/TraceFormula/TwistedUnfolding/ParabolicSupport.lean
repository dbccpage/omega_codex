import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Compactness
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviCovering
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.LeviDecomposition
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.BlockDegree
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding
variable {N : ℕ} {E : Type} [Field E]
theorem mem_std' {j : ℕ} {v : Fin N → E} : v ∈ standardFlagSubspace E N j ↔ ∀ a : Fin N, j ≤ a → v a = 0 := by
  constructor
  · intro h a ha
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      have : a ≠ b := fun e => by subst e; exact absurd hb (not_lt.2 ha)
      simp [Pi.single_apply, this]
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · intro h
    rw [pi_eq_sum_univ' v]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : j ≤ a
    · simp [h a ha]
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, not_le.1 ha, ?_⟩)
      ext b; simp [Pi.single_apply, eq_comm]
variable [NumberField E] [IsCMField E]
theorem perp_std {j : ℕ} (hj : j ≤ N) : antidiagonalPerp (standardFlagSubspace E N (N - j)) = standardFlagSubspace E N j := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv w hw
    rw [mem_std'] at hv hw
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : j ≤ (a : ℕ)
    · rw [hv a h]; simp
    · have : N - j ≤ (a.rev : ℕ) := by
        have := a.2
        rw [Fin.val_rev]; omega
      rw [hw _ this]; simp
  · have r := AntidiagonalForm.finrank_antidiagonalPerp_add_finrank (standardFlagSubspace E N (N - j))
    rw [Ch.rk_std (Nat.sub_le _ _), Module.finrank_fin_fun] at r
    rw [Ch.rk_std hj]; omega
omit [NumberField E] [IsCMField E] in
theorem stab_entry {δ : GL (Fin N) E} {j : ℕ} (hs : (standardFlagSubspace E N j).map (Matrix.toLin' δ.val) = standardFlagSubspace E N j)
    {a b : Fin N} (hb : (b : ℕ) < j) (ha : j ≤ (a : ℕ)) : δ.val a b = 0 := by
  have h1 : (Pi.single b (1 : E) : Fin N → E) ∈ standardFlagSubspace E N j := by
    rw [mem_std']; intro c hc
    have : c ≠ b := fun e => by subst e; omega
    simp [this]
  have h2 : Matrix.toLin' δ.val (Pi.single b (1 : E)) ∈ standardFlagSubspace E N j := by
    rw [← hs]; exact Submodule.mem_map_of_mem h1
  have := (mem_std'.1 h2) a ha
  simpa [Matrix.toLin'_apply, Matrix.mulVec_single] using this
end WeightedUnfolding
theorem onlyParabolicContributes_holds : OnlyParabolicContributes := by
  intro h1 h2 hdu hfl E _ _ _ N I I' i st h R x δ k hR hS hx hδ hstd g1 g2 hne
  classical
  have hiN : i < N := by have := st.i1; have := st.i2; omega
  have hz : (thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x ∈ AdelicLevi₂ E (N := N) I :=
    mul_mem (mul_mem (mul_mem (inv_mem (FundamentalDomainFolding.adelicInvolution_mem_adelicLevi st.sym hx)) (FundamentalDomainFolding.rational_mem_adelicLevi hδ)) (FundamentalDomainFolding.twoPowScalar_mem k)) hx
  let h' : AdelicGeneralLinear E N → ℂ := fun z => if z ∈ AdelicLevi₂ E (N := N) I then h z else 0
  have hs' : SupportedInLipBall h' R := by
    intro z hz'
    by_cases m : z ∈ AdelicLevi₂ E (N := N) I
    · exact hS z m (by simpa [h', m] using hz')
    · exact absurd (by simp [h', m]) hz'
  have hne' : h' ((thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x) ≠ 0 := by simpa [h', hz] using hne
  obtain ⟨_, _, key⟩ := hfl h1 hdu E N h2 h' R x δ k hR hs' hne'
  have hp : ∀ j ∈ I', deg x (standardFlagSubspace E N j) = (adelicDegreeFunction h2 x).p j := by
    intro j hj
    by_contra c
    have : standardFlagPolygonIndicator h2 I' x = 0 := by simp only [standardFlagPolygonIndicator]; rw [if_neg]; exact fun a => c (a j hj)
    rw [this] at hstd; exact zero_ne_one hstd
  have hiI : i ∈ I' := by rw [st.eq]; simp
  have hNI : N - i ∈ I' := by rw [st.eq]; simp
  have hRN : ∀ j, j ≤ N → 6 * R * j ≤ 6 * R * N := fun j hj => by
    have : (j : ℝ) ≤ N := by exact_mod_cast hj
    nlinarith
  have s1 : (standardFlagSubspace E N i).map (Matrix.toLin' δ.val) = standardFlagSubspace E N i := by
    rw [key i (standardFlagSubspace E N i) (standardFlagSubspace E N (N - i)) st.i1 hiN (lt_of_le_of_lt (hRN i hiN.le) g1) (Ch.rk_std hiN.le) (hp i hiI)
      (Ch.rk_std (Nat.sub_le _ _)) (hp _ hNI)]
    exact WeightedUnfolding.perp_std hiN.le
  have s2 : (standardFlagSubspace E N (N - i)).map (Matrix.toLin' δ.val) = standardFlagSubspace E N (N - i) := by
    have e : N - (N - i) = i := by omega
    have := key (N - i) (standardFlagSubspace E N (N - i)) (standardFlagSubspace E N i) (by omega) (by have := st.i1; omega)
      (lt_of_le_of_lt (hRN _ (Nat.sub_le _ _)) g2) (Ch.rk_std (Nat.sub_le _ _)) (hp _ hNI)
      (by rw [Ch.rk_std hiN.le]; omega) (by rw [e]; exact hp i hiI)
    have p := WeightedUnfolding.perp_std (E := E) (Nat.sub_le N i)
    rw [e] at p
    exact this.trans p
  rw [FundamentalDomainFolding.mem_rationalParabolic]
  intro a b hab
  by_cases e : bk I a = bk I b
  · obtain ⟨j, hja, hjb⟩ := Finset.exists_mem_notMem_of_card_lt_card hab
    simp only [Finset.mem_filter, not_and, not_le] at hja hjb
    have hjb' : (b : ℕ) < j := hjb hja.1
    have hba : b ≤ a := by
      show (b : ℕ) ≤ a
      have := hja.2; omega
    have hI : j ∉ I := fun c => ((FundamentalDomainFolding.bk_eq_iff_of_le (I := I) hba).1 e.symm j c hjb') hja.2
    have : j = i ∨ j = N - i := by
      have := hja.1
      rw [st.eq] at this
      simpa [hI] using this
    rcases this with rfl | rfl
    · exact WeightedUnfolding.stab_entry s1 hjb' hja.2
    · exact WeightedUnfolding.stab_entry s2 hjb' hja.2
  · exact (FundamentalDomainFolding.mem_rationalLevi.1 hδ) a b e
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ}
theorem blockIndex_eq_of_subset {I I' : Finset ℕ} (h : I ⊆ I') {a b : Fin N} (e : bk I' a = bk I' b) : bk I a = bk I b := by
  wlog l : a ≤ b generalizing a b
  · exact (this e.symm (le_of_not_ge l)).symm
  exact (bk_eq_iff_of_le l).2 fun i hi => (bk_eq_iff_of_le l).1 e i (h hi)
theorem blockDiagonal_of_subset {R : Type} [Zero R] {I I' : Finset ℕ} (h : I ⊆ I') {x : Matrix (Fin N) (Fin N) R} (hx : isBlockDiagonalFor I' x) : isBlockDiagonalFor I x :=
  fun a b e => hx a b fun c => e (blockIndex_eq_of_subset h c)
theorem max_zero_log_mono {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) : max 0 (Real.log a) ≤ max 0 (Real.log b) := by
  rcases h0.eq_or_lt with rfl | h1
  · simp
  · exact max_le_max le_rfl (Real.log_le_log h1 h)
theorem maxEntry_le_of_zero_or_eq {S : Type} [NormedRing S] {A B : Matrix (Fin N) (Fin N) S} (h : ∀ a b, A a b = 0 ∨ A a b = B a b) : mxE A ≤ mxE B := by
  refine MatrixEntryBounds₄.maxEntryNorm_le₃ (MatrixEntryBounds₄.zero_le_maxEntryNorm B) (fun a b => ?_)
  rcases h a b with e | e
  · rw [e, norm_zero]; exact MatrixEntryBounds₄.zero_le_maxEntryNorm B
  · rw [e]; exact MinorNorms.norm_apply_le_maxEntryNorm B a b
theorem dom_map {R S : Type} [Ring R] [Ring S] (f : R →+* S) {A B : Matrix (Fin N) (Fin N) R} (h : ∀ a b, A a b = 0 ∨ A a b = B a b) :
    ∀ a b, (A.map f) a b = 0 ∨ (A.map f) a b = (B.map f) a b := fun a b => by
  rcases h a b with e | e
  · left; simp [e]
  · right; simp [e]
section
variable {A : Type} [CommRing A] {I : Finset ℕ}
theorem dom_val {y n : GL (Fin N) A} (hy : isBlockDiagonalFor I y.val) (hn : isBlockUnipotentFor I n.val) : ∀ a b, y.val a b = 0 ∨ y.val a b = (y * n).val a b := by
  intro a b
  by_cases e : bk I a = bk I b
  · right
    have q := blockUnipotent_iff_leviPart_eq_one.1 hn
    have := leviPart_mul₂ (blockTriangular_of_blockDiagonal hy) q.1
    rw [q.2, mul_one, leviPart_of_blockDiagonal hy] at this
    have := congrFun (congrFun this a) b
    simp only [dgM, of_apply, if_pos e] at this
    exact this.symm
  · left; exact hy a b e
theorem dom_inv {y n : GL (Fin N) A} (hy : isBlockDiagonalFor I y.val) (hn : isBlockUnipotentFor I n.val) :
    ∀ a b, (y⁻¹).val a b = 0 ∨ (y⁻¹).val a b = ((y * n)⁻¹).val a b := by
  intro a b
  have hi := blockDiagonal_inv₂ hy
  by_cases e : bk I a = bk I b
  · right
    have q := blockUnipotent_iff_leviPart_eq_one.1 (blockUnipotent_inv₄ hn)
    have := leviPart_mul₂ q.1 (blockTriangular_of_blockDiagonal hi)
    rw [q.2, one_mul, leviPart_of_blockDiagonal hi] at this
    have := congrFun (congrFun this a) b
    simp only [dgM, of_apply, if_pos e] at this
    rw [_root_.mul_inv_rev]
    exact this.symm
  · left; exact hi a b e
end
variable {E : Type} [Field E] [NumberField E] {I I' : Finset ℕ}
theorem lip_le_of {y z : AdelicGeneralLinear E N} (h1 : ∀ w, mxE ((y.1.1 w)⁻¹).val ≤ mxE ((z.1.1 w)⁻¹).val)
    (h2 : ∀ w, mxE ((y.1.2 w)⁻¹).val ≤ mxE ((z.1.2 w)⁻¹).val)
    (h3 : ∀ v, mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) y.2)⁻¹).val ≤ mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val) :
    lip y ≤ lip z := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  unfold lip
  refine add_le_add (add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)) ?_
  · exact max_zero_log_mono (mul_nonneg hN (MatrixEntryBounds₄.zero_le_maxEntryNorm _)) (mul_le_mul_of_nonneg_left (h1 w) hN)
  · exact mul_le_mul_of_nonneg_left (max_zero_log_mono (mul_nonneg hN (MatrixEntryBounds₄.zero_le_maxEntryNorm _)) (mul_le_mul_of_nonneg_left (h2 w) hN)) zero_le_two
  · classical
    have f1 := MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv y.2
    have f2 := MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv z.2
    rw [finsum_eq_sum_of_support_subset (s := f1.toFinset ∪ f2.toFinset) _ (by
        intro v hv; simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl hv),
      finsum_eq_sum_of_support_subset (s := f1.toFinset ∪ f2.toFinset) _ (by
        intro v hv; simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr hv)]
    exact Finset.sum_le_sum fun v _ => max_zero_log_mono (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (h3 v)
theorem lip_block {y n : AdelicGeneralLinear E N} (hy : y ∈ AdelicLevi₂ E (N := N) I) (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I) :
    lip y ≤ lip (y * n) ∧ lip y⁻¹ ≤ lip (y * n)⁻¹ := by
  obtain ⟨a, b, c⟩ := mem_adelicLevi.1 hy
  obtain ⟨a', b', c'⟩ := mem_adelicUnipotentRadical₂.1 hn
  constructor
  · refine lip_le_of (fun w => maxEntry_le_of_zero_or_eq (dom_inv (a w) (a' w))) (fun w => maxEntry_le_of_zero_or_eq (dom_inv (b w) (b' w))) fun v => ?_
    rw [← map_inv, ← map_inv]
    exact maxEntry_le_of_zero_or_eq (dom_map (AutomorphicRepresentationsGL.ev v) (dom_inv c c'))
  · refine lip_le_of (fun w => ?_) (fun w => ?_) fun v => ?_
    · show mxE ((y.1.1 w)⁻¹⁻¹).val ≤ mxE (((y.1.1 w * n.1.1 w))⁻¹⁻¹).val
      rw [inv_inv, inv_inv]; exact maxEntry_le_of_zero_or_eq (dom_val (a w) (a' w))
    · show mxE ((y.1.2 w)⁻¹⁻¹).val ≤ mxE (((y.1.2 w * n.1.2 w))⁻¹⁻¹).val
      rw [inv_inv, inv_inv]; exact maxEntry_le_of_zero_or_eq (dom_val (b w) (b' w))
    · show mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (y.2)⁻¹)⁻¹).val ≤ mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (y.2 * n.2)⁻¹)⁻¹).val
      rw [map_inv, map_inv, inv_inv, inv_inv]
      exact maxEntry_le_of_zero_or_eq (dom_map (AutomorphicRepresentationsGL.ev v) (dom_val c c'))
theorem rational_mem_adelicUnipotentRadical {γ : GL (Fin N) E} (h : γ ∈ RationalUnipotentRadical E (N := N) I) : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ ∈ AdelicUnipotentRadical₂ E (N := N) I := by
  have h' := mem_NE.1 h
  have q : ∀ {S : Type} [CommRing S] (f : E →+* S), isBlockUnipotentFor I (γ.val.map f) := fun f => by
    refine ⟨blockTriangular_map _ h'.1, fun a b e => ?_⟩
    show f (γ.val a b) = _
    rw [h'.2 a b e]
    by_cases c : a = b <;> simp [c]
  exact mem_adelicUnipotentRadical₂.2 ⟨fun w => q _, fun w => q _, q _⟩
section cm
variable [IsCMField E]
theorem arg_eq (n m : AdelicGeneralLinear E N) (μ : GL (Fin N) E) (u : AdelicGeneralLinear E N) (k : ℤ) :
    (thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u * sc2 E k * (n * m) =
      ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k * m) * (m⁻¹ * ((AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ)⁻¹ * (thJ n)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u * n) * m) := by
  have c := fun x => twoPowScalar_mul_comm (E := E) (N := N) k x
  rw [adelicInvolution_mul]
  have e1 : (thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k * m = sc2 E k * ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * m) := by
    rw [← c ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ), mul_assoc]
  have e2 : (thJ n * thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u * sc2 E k * (n * m) = sc2 E k * ((thJ n * thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u * (n * m)) := by
    rw [← c ((thJ n * thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u), mul_assoc]
  rw [e1, e2]
  group
theorem sym' {i : ℕ} (st : Step N I I' i) : IsThetaStableBreakSet N I' := by
  have h1 := st.i1; have h2 := st.i2
  obtain ⟨p, q⟩ := st.sym
  constructor
  · intro j hj
    rw [st.eq] at hj
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | rfl | rfl
    · exact p j hj
    · omega
    · omega
  · intro j hj
    rw [st.eq] at hj ⊢
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with hj | rfl | rfl
    · exact Or.inl (q j hj)
    · exact Or.inr (Or.inr rfl)
    · right; left; omega
theorem sub' {i : ℕ} (st : Step N I I' i) : I ⊆ I' := by
  rw [st.eq]; exact Finset.subset_union_left
theorem mem_of_mem_adelicLevi_step {i : ℕ} (st : Step N I I' i) {x : AdelicGeneralLinear E N} (h : x ∈ AdelicLevi₂ E (N := N) I') : x ∈ AdelicLevi₂ E (N := N) I := by
  obtain ⟨a, b, c⟩ := mem_adelicLevi.1 h
  exact mem_adelicLevi.2 ⟨fun w => blockDiagonal_of_subset (sub' st) (a w), fun w => blockDiagonal_of_subset (sub' st) (b w), blockDiagonal_of_subset (sub' st) c⟩
theorem mem_ME_of_step {i : ℕ} (st : Step N I I' i) {x : GL (Fin N) E} (h : x ∈ RationalLevi E (N := N) I') : x ∈ RationalLevi E (N := N) I :=
  mem_rationalLevi.2 (blockDiagonal_of_subset (sub' st) (mem_rationalLevi.1 h))
theorem head_mem {i : ℕ} (st : Step N I I' i) {n : AdelicGeneralLinear E N} {μ : GL (Fin N) E} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I)
    (hμ : μ ∈ RationalLevi E (N := N) I') : (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ)⁻¹ * (thJ n)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I := by
  have hR := rational_mem_adelicLevi hμ
  have hR' := mem_of_mem_adelicLevi_step st hR
  refine ⟨?_, ?_⟩
  · have := conj_mem_adelicUnipotentRadical hR ((AdelicUnipotentRadical₂ E (N := N) I').inv_mem (adelicInvolution_mem_unipotentRadical (sym' st) hn.1))
    exact this
  · exact (AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).inv_mem hR')
      ((AdelicLevi₂ E (N := N) I).inv_mem (adelicInvolution_mem_adelicLevi st.sym hn.2))) hR'
theorem conj_mem {i : ℕ} (st : Step N I I' i) {m v : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I') (hv : v ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) :
    m⁻¹ * v * m ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I := by
  have hm' := mem_of_mem_adelicLevi_step st hm
  exact ⟨conj_mem_adelicUnipotentRadical hm hv.1, (AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).inv_mem hm') hv.2) hm'⟩
theorem van {i : ℕ} (st : Step N I I' i) {h : AdelicGeneralLinear E N → ℂ} {R : ℝ} (hS : ∀ z ∈ AdelicLevi₂ E (N := N) I, h z ≠ 0 → lip z ≤ R ∧ lip z⁻¹ ≤ R)
    {n m : AdelicGeneralLinear E N} {μ : GL (Fin N) E} {u : AdelicGeneralLinear E N} {k : ℤ} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (hm : m ∈ AdelicLevi₂ E (N := N) I')
    (hμ : μ ∈ RationalLevi E (N := N) I') (hu : u ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I)
    (hne : h ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u * sc2 E k * (n * m)) ≠ 0) :
    lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k * m) ≤ R ∧ lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k * m)⁻¹ ≤ R := by
  have hm' := mem_of_mem_adelicLevi_step st hm
  have hy : (thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k * m ∈ AdelicLevi₂ E (N := N) I' :=
    (AdelicLevi₂ E (N := N) I').mul_mem ((AdelicLevi₂ E (N := N) I').mul_mem ((AdelicLevi₂ E (N := N) I').mul_mem ((AdelicLevi₂ E (N := N) I').inv_mem (adelicInvolution_mem_adelicLevi (sym' st) hm)) (rational_mem_adelicLevi hμ))
      (twoPowScalar_mem k)) hm
  have hv := conj_mem st hm ((AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I).mul_mem ((AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I).mul_mem (head_mem st hn hμ) hu) hn)
  rw [arg_eq] at hne
  obtain ⟨l1, l2⟩ := hS _ ((AdelicLevi₂ E (N := N) I).mul_mem (mem_of_mem_adelicLevi_step st hy) hv.2) hne
  obtain ⟨b1, b2⟩ := lip_block hy hv.1
  exact ⟨b1.trans l1, b2.trans l2⟩
end cm
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
theorem mainL [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (st : Step N I I' i) {ν : Measure (AdelicRelativeUnipotent E N I I')} [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] {d : AdelicGeneralLinear E N → ℝ} (hd : IsMod I I' ν d) (h : AdelicGeneralLinear E N → ℂ) {n m : AdelicGeneralLinear E N}
    (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (hm : m ∈ AdelicLevi₂ E (N := N) I') {μ : GL (Fin N) E} (hμ : μ ∈ RationalLevi E (N := N) I') (k : ℤ) :
    ∫ u : AdelicRelativeUnipotent E N I I', h ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u.1 * sc2 E k * (n * m)) ∂ν =
      d m * cTh I I' ν h ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k * m) := by
  obtain ⟨a, ha⟩ : ∃ a : AdelicRelativeUnipotent E N I I', a.1 = (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ)⁻¹ * (thJ n)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ := ⟨⟨_, head_mem st hn hμ⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : AdelicRelativeUnipotent E N I I', b.1 = n := ⟨⟨n, hn⟩, rfl⟩
  obtain ⟨Fn, hF⟩ : ∃ Fn : AdelicGeneralLinear E N → ℂ, ∀ v, Fn v = h (((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k * m) * v) := ⟨_, fun _ => rfl⟩
  have e : ∀ u : AdelicRelativeUnipotent E N I I', h ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u.1 * sc2 E k * (n * m)) =
      Fn (m⁻¹ * (a * (u * b)).1 * m) := fun u => by
    rw [hF, arg_eq, Subgroup.coe_mul, Subgroup.coe_mul, ha, hb]
    simp only [mul_assoc]
  have i1 := integral_mul_right_eq_self (μ := ν) (fun u : AdelicRelativeUnipotent E N I I' => Fn (m⁻¹ * (a * u).1 * m)) b
  have i2 := integral_mul_left_eq_self (μ := ν) (fun u : AdelicRelativeUnipotent E N I I' => Fn (m⁻¹ * u.1 * m)) a
  have i3 := hd.sc Fn m hm
  have i4 : ∫ u : AdelicRelativeUnipotent E N I I', h ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * u.1 * sc2 E k * (n * m)) ∂ν =
      ∫ u : AdelicRelativeUnipotent E N I I', Fn (m⁻¹ * (a * (u * b)).1 * m) ∂ν := integral_congr_ae (ae_of_all _ e)
  rw [i4, i1, i2, i3]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun u => hF _)
def idx (st : Step N I I' i) (c : (↥(RationalLevi E (N := N) I') × ℤ) × ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I)) : ↥(RationalLevi E (N := N) I) × ℤ :=
  (⟨c.1.1.1 * c.2.1, (RationalLevi E (N := N) I).mul_mem (mem_ME_of_step st c.1.1.2) c.2.2.2⟩, c.1.2)
theorem idx_inj (st : Step N I I' i) : Function.Injective (idx (E := E) st) := by
  rintro ⟨⟨μ, k⟩, η⟩ ⟨⟨μ', k'⟩, η'⟩ e
  simp only [idx, Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨e1, rfl⟩ := e
  have a : μ'.1⁻¹ * μ.1 = η'.1 * η.1⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]; exact e1
  have hm : μ'.1⁻¹ * μ.1 ∈ RationalLevi E (N := N) I' := (RationalLevi E (N := N) I').mul_mem ((RationalLevi E (N := N) I').inv_mem μ'.2) μ.2
  have hn : μ'.1⁻¹ * μ.1 ∈ RationalUnipotentRadical E (N := N) I' := by
    rw [a]; exact (RationalUnipotentRadical E (N := N) I').mul_mem η'.2.1 ((RationalUnipotentRadical E (N := N) I').inv_mem η.2.1)
  have one := eq_one_of_blockDiagonal_of_blockUnipotent (mem_rationalLevi.1 hm) (mem_NE.1 hn)
  have m1 : μ.1 = μ'.1 := by rwa [inv_mul_eq_one, eq_comm] at one
  have n1 : η.1 = η'.1 := by
    rw [one, eq_comm, mul_inv_eq_one] at a; exact a.symm
  have m2 : μ = μ' := Subtype.ext m1
  have n2 : η = η' := Subtype.ext n1
  rw [m2, n2]
theorem ker_regroup (st : Step N I I' i) (hl : ParabolicLeviDecomposition) (h : AdelicGeneralLinear E N → ℂ) (x : AdelicGeneralLinear E N)
    (hfin : (Function.support fun p : ↥(RationalLevi E (N := N) I) × ℤ => h (FundamentalDomainFolding.yy x p)).Finite)
    (hq : ∀ p : ↥(RationalLevi E (N := N) I) × ℤ, h (FundamentalDomainFolding.yy x p) ≠ 0 → p.1.1 ∈ RationalParabolic₃ E (N := N) I') :
    leviTwistedKernel I h x = ∑' q : ↥(RationalLevi E (N := N) I') × ℤ, ∑' η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I),
      h ((thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (q.1.1 * η.1) * sc2 E q.2 * x) := by
  have hs : Function.support (fun p : ↥(RationalLevi E (N := N) I) × ℤ => h (FundamentalDomainFolding.yy x p)) ⊆ Set.range (idx (E := E) st) := by
    intro p hp
    obtain ⟨η, hη, μ, hμ, e⟩ := (hl E N I I' i st).2 p.1.1 ⟨hq p hp, p.1.2⟩
    exact ⟨((⟨μ, hμ⟩, p.2), ⟨η, hη⟩), by
      refine Prod.ext (Subtype.ext ?_) rfl
      exact e.symm⟩
  rw [FundamentalDomainFolding.leviKernel_eq_tsum, ← (idx_inj st).tsum_eq hs]
  have hsum : Summable fun c => h (FundamentalDomainFolding.yy x (idx (E := E) st c)) := by
    refine summable_of_finite_support ((hfin.preimage (idx_inj st).injOn).subset ?_)
    intro c hc; exact hc
  exact hsum.tsum_prod
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] {I Ik : Finset ℕ}
theorem continuous_gl_entry {A : Type} [CommRing A] [TopologicalSpace A] (a b : Fin N) : Continuous fun g : GL (Fin N) A => g.val a b :=
  (continuous_id.matrix_elem a b).comp Units.continuous_val
theorem continuous_realPlace_entry (w : AutomorphicRepresentationsGL.RP E) (a b : Fin N) : Continuous fun x : AdelicGeneralLinear E N => (x.1.1 w).val a b :=
  (continuous_gl_entry a b).comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
theorem continuous_complexPlace_entry (w : AutomorphicRepresentationsGL.CP E) (a b : Fin N) : Continuous fun x : AdelicGeneralLinear E N => (x.1.2 w).val a b :=
  (continuous_gl_entry a b).comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
theorem continuous_finitePart_entry (a b : Fin N) : Continuous fun x : AdelicGeneralLinear E N => x.2.val a b :=
  (continuous_gl_entry a b).comp continuous_snd
theorem isClosed_coe_adelicLevi : IsClosed ((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) := by
  have e : ((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) =
      (⋂ (w : AutomorphicRepresentationsGL.RP E) (a : Fin N) (b : Fin N) (_ : bk I a ≠ bk I b), {x : AdelicGeneralLinear E N | (x.1.1 w).val a b = 0}) ∩
      (⋂ (w : AutomorphicRepresentationsGL.CP E) (a : Fin N) (b : Fin N) (_ : bk I a ≠ bk I b), {x : AdelicGeneralLinear E N | (x.1.2 w).val a b = 0}) ∩
      (⋂ (a : Fin N) (b : Fin N) (_ : bk I a ≠ bk I b), {x : AdelicGeneralLinear E N | x.2.val a b = 0}) := by
    ext x
    simp only [SetLike.mem_coe, mem_adelicLevi, HoldsAtAllPlaces, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, isBlockDiagonalFor]
    tauto
  rw [e]
  refine ((isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_).inter
    (isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_)
  · exact isClosed_eq (continuous_realPlace_entry w a b) continuous_const
  · exact isClosed_eq (continuous_complexPlace_entry w a b) continuous_const
  · exact isClosed_eq (continuous_finitePart_entry a b) continuous_const
theorem ball_cpt (R : ℝ) : IsCompact {g : GC N | memExpEntryBall R g} := by
  let S : Set (Matrix (Fin N) (Fin N) ℂ) := {A | ∀ a b, ‖A a b‖ ≤ Real.exp R}
  have hS : IsCompact S := by
    have : S = Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 (Real.exp R) := by
      ext A
      exact ⟨fun h a _ b _ => mem_closedBall_zero_iff.2 (h a b), fun h a b => mem_closedBall_zero_iff.1 (h a trivial b trivial)⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hK := hS.prod (hS.image MulOpposite.continuous_op)
  have : {g : GC N | memExpEntryBall R g} = Units.embedProduct _ ⁻¹' (S ×ˢ (MulOpposite.op '' S)) := by
    ext g
    constructor
    · intro h
      exact ⟨fun a b => (h a b).1, ⟨(g⁻¹).val, fun a b => (h a b).2, rfl⟩⟩
    · rintro ⟨h1, A, h2, e⟩ a b
      have e' : A = (g⁻¹).val := MulOpposite.op_injective e
      subst e'
      exact ⟨h1 a b, h2 a b⟩
  rw [this]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hK
section lev
variable [IsCMField E] {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
theorem component_blockDiagonal_of_mem_adelicLevi {z : AdelicGeneralLinear E N} (hz : z ∈ AdelicLevi₂ E (N := N) I) (w : AutomorphicRepresentationsGL.CP E) : inM I ((z.1.2 w : GC N) : Matrix (Fin N) (Fin N) ℂ) :=
  (mem_adelicLevi.1 hz).2.1 w
theorem snd_blk {z : AdelicGeneralLinear E N} (hz : z ∈ AdelicLevi₂ E (N := N) I) : isBlockDiagonalFor I z.2.val := (mem_adelicLevi.1 hz).2.2
theorem fn_ne {z : AdelicGeneralLinear E N} (h : t.fn z ≠ 0) : (∀ w, t.fi w (z.1.2 w) ≠ 0) ∧ t.ff z.2 ≠ 0 := by
  unfold ProductTestFunction₄.fn at h
  refine ⟨fun w => ?_, right_ne_zero_of_mul h⟩
  exact (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h)) w (Finset.mem_univ w)
def lipF (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ℝ := ∑ᶠ v : Pl E, max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) y)⁻¹).val))
theorem finiteLipschitz_le_lipschitz (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : lipF y ≤ lip (((1, 1), y) : AdelicGeneralLinear E N) := by
  unfold lip lipF
  have h1 := Finset.sum_nonneg fun (w : AutomorphicRepresentationsGL.RP E) (_ : w ∈ Finset.univ) => le_max_left 0 (Real.log (N * mxE ((((1, 1), y) : AdelicGeneralLinear E N).1.1 w)⁻¹.val))
  have h2 := Finset.sum_nonneg fun (w : AutomorphicRepresentationsGL.CP E) (_ : w ∈ Finset.univ) => mul_nonneg zero_le_two (le_max_left 0 (Real.log (N * mxE ((((1, 1), y) : AdelicGeneralLinear E N).1.2 w)⁻¹.val)))
  linarith
theorem lip_parts (hN : 1 ≤ N) {z : AdelicGeneralLinear E N} {R : ℝ} (hR : 0 ≤ R) (hc : ∀ w a b, ‖((z.1.2 w)⁻¹).val a b‖ ≤ Real.exp R) (hf : lipF z.2 ≤ R) :
    lip z ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) * (2 * (Real.log N + R)) + R := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN'
  unfold lip
  have e1 : (∑ w : AutomorphicRepresentationsGL.RP E, max 0 (Real.log (N * mxE ((z.1.1 w)⁻¹).val))) = 0 :=
    Finset.sum_eq_zero fun w _ => (no_real w).elim
  have e2 : (∑ w : AutomorphicRepresentationsGL.CP E, 2 * max 0 (Real.log (N * mxE ((z.1.2 w)⁻¹).val))) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) * (2 * (Real.log N + R)) := by
    have : ∀ w ∈ (Finset.univ : Finset (AutomorphicRepresentationsGL.CP E)), 2 * max 0 (Real.log (N * mxE ((z.1.2 w)⁻¹).val)) ≤ 2 * (Real.log N + R) := fun w _ => by
      refine mul_le_mul_of_nonneg_left (max_le (by positivity) ?_) zero_le_two
      rcases (MatrixEntryBounds₄.zero_le_maxEntryNorm ((z.1.2 w)⁻¹).val).eq_or_lt with e | p
      · rw [← e, mul_zero, Real.log_zero]; positivity
      · rw [Real.log_mul hN0.ne' p.ne']
        have : Real.log (mxE ((z.1.2 w)⁻¹).val) ≤ R := by
          rw [← Real.log_exp R]
          exact Real.log_le_log p (MatrixEntryBounds₄.maxEntryNorm_le₃ (Real.exp_pos R).le (hc w))
        linarith
    have := Finset.sum_le_card_nsmul _ _ _ this
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  show _ + _ + lipF z.2 ≤ _
  linarith
variable (E N) in
def cL : ℝ := Fintype.card (AutomorphicRepresentationsGL.CP E) * (2 * (Real.log N + 1)) + 1
theorem lev_lip (hN : 1 ≤ N) (ht : LeviLevelData I Ik J R r B Set.univ t) (hR : 1 ≤ R) {z : AdelicGeneralLinear E N} (hz : z ∈ AdelicLevi₂ E (N := N) I) (h : t.fn z ≠ 0) :
    lip z ≤ cL N E * R ∧ lip z⁻¹ ≤ cL N E * R := by
  obtain ⟨h1, h2⟩ := fn_ne h
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN'
  have hb := fun w => ht.sup w (Set.mem_univ w) _ (component_blockDiagonal_of_mem_adelicLevi hz w) (h1 w)
  obtain ⟨f1, f2⟩ := ht.finite_support_condition _ (snd_blk hz) h2
  have hc : ((Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) * (2 * (Real.log N + R)) + R) ≤ cL N E * R := by
    unfold cL
    have : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.cast_nonneg _
    have : (Real.log N + R) ≤ (Real.log N + 1) * R := by nlinarith
    nlinarith
  constructor
  · exact (lip_parts hN (by linarith) (fun w a b => (hb w a b).2) ((finiteLipschitz_le_lipschitz _).trans f1)).trans hc
  · have e : (((1, 1), z.2⁻¹) : AdelicGeneralLinear E N) = (((1, 1), z.2) : AdelicGeneralLinear E N)⁻¹ := by simp [Prod.inv_mk]
    have f3 : lipF (z⁻¹).2 ≤ R := by
      have := finiteLipschitz_le_lipschitz (E := E) (N := N) z.2⁻¹
      rw [e] at this
      exact this.trans f2
    refine (lip_parts hN (by linarith) (fun w a b => ?_) f3).trans hc
    have := (hb w a b).1
    simpa using this
theorem lev_cpt (ht : LeviLevelData I Ik J R r B Set.univ t) : ∃ C : Set (AdelicGeneralLinear E N), IsCompact C ∧ ∀ z ∈ AdelicLevi₂ E (N := N) I, t.fn z ≠ 0 → z ∈ C := by
  obtain ⟨Q, hQ, hq⟩ := ht.finite_compactSupport
  haveI : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨no_real⟩
  refine ⟨(Set.univ ×ˢ Set.pi Set.univ fun _ => {g : GC N | memExpEntryBall R g}) ×ˢ Q,
    ((isCompact_univ.prod (isCompact_univ_pi fun _ => ball_cpt R))).prod hQ, fun z hz h => ?_⟩
  obtain ⟨h1, h2⟩ := fn_ne h
  exact ⟨⟨trivial, fun w _ => ht.sup w (Set.mem_univ w) _ (component_blockDiagonal_of_mem_adelicLevi hz w) (h1 w)⟩, hq _ (snd_blk hz) h2⟩
theorem lev_cont (ht : LeviLevelData I Ik J R r B Set.univ t) (hJ : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) :
    ContinuousOn t.fn ((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) := by
  unfold ProductTestFunction₄.fn
  refine ContinuousOn.mul (continuousOn_finset_prod _ fun w _ => ?_) ?_
  · intro x hx
    obtain ⟨F, hF, he⟩ := ht.sm w (Set.mem_univ w) (x.1.2 w) (component_blockDiagonal_of_mem_adelicLevi hx w)
    have hc : Continuous fun z : AdelicGeneralLinear E N => z.1.2 w := (continuous_apply w).comp (continuous_snd.comp continuous_fst)
    have c1 : ContinuousWithinAt (fun z : AdelicGeneralLinear E N => F ((z.1.2 w : GC N) : Matrix (Fin N) (Fin N) ℂ))
        ((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) x :=
      (hF.continuous.comp (Units.continuous_val.comp hc)).continuousWithinAt
    refine c1.congr_of_eventuallyEq ?_ (he.self_of_nhds (component_blockDiagonal_of_mem_adelicLevi hx w))
    have he' := hc.continuousAt.eventually he
    filter_upwards [he'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hm
    exact hz (component_blockDiagonal_of_mem_adelicLevi hm w)
  · intro x hx
    have hc : Continuous fun z : AdelicGeneralLinear E N => x.2⁻¹ * z.2 := continuous_const.mul continuous_snd
    have h1 : ∀ᶠ z in 𝓝 x, x.2⁻¹ * z.2 ∈ J := by
      refine hc.continuousAt.eventually (hJ.mem_nhds ?_)
      simp [J.one_mem]
    have : ∀ᶠ z in 𝓝[((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N))] x, t.ff z.2 = t.ff x.2 := by
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hm
      have hb : isBlockDiagonalFor I (x.2⁻¹ * z.2).val := blockDiagonal_mul₄ (blockDiagonal_inv₂ (snd_blk hx)) (snd_blk hm)
      have := (ht.jinv _ hz hb x.2 (snd_blk hx)).2
      rwa [mul_inv_cancel_left] at this
    exact (tendsto_const_nhds.congr' (this.mono fun z hz => hz.symm) : Tendsto _ _ (𝓝 (t.ff x.2)))
theorem meas_ind [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (ht : LeviLevelData I Ik J R r B Set.univ t) (hJ : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) :
    Measurable (((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)).indicator t.fn) := by
  classical
  have := (lev_cont ht hJ).measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const isClosed_coe_adelicLevi.measurableSet
  exact this
end lev
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] {I : Finset ℕ}
theorem isClosed_coe_adelicParabolic : IsClosed ((AdelicParabolic₃ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) := by
  have e : ((AdelicParabolic₃ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) =
      (⋂ (w : AutomorphicRepresentationsGL.RP E) (a : Fin N) (b : Fin N) (_ : bk I b < bk I a), {x : AdelicGeneralLinear E N | (x.1.1 w).val a b = 0}) ∩
      (⋂ (w : AutomorphicRepresentationsGL.CP E) (a : Fin N) (b : Fin N) (_ : bk I b < bk I a), {x : AdelicGeneralLinear E N | (x.1.2 w).val a b = 0}) ∩
      (⋂ (a : Fin N) (b : Fin N) (_ : bk I b < bk I a), {x : AdelicGeneralLinear E N | x.2.val a b = 0}) := by
    ext x
    simp only [SetLike.mem_coe, mem_adelicParabolic, HoldsAtAllPlaces, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, isBlockUpperTriangularFor]
    tauto
  rw [e]
  refine ((isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_).inter
    (isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_)
  · exact isClosed_eq (continuous_realPlace_entry w a b) continuous_const
  · exact isClosed_eq (continuous_complexPlace_entry w a b) continuous_const
  · exact isClosed_eq (continuous_finitePart_entry a b) continuous_const
open Classical in
def lvT (I : Finset ℕ) (x : AdelicGeneralLinear E N) : AdelicGeneralLinear E N := if h : HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x then adelicLeviPart I x h else 1
theorem totalLeviPart_of_mem_adelicParabolic {x : AdelicGeneralLinear E N} (h : x ∈ AdelicParabolic₃ E (N := N) I) : lvT I x = adelicLeviPart I x (mem_adelicParabolic.1 h) := dif_pos _
theorem HA_ext_components {x y : AdelicGeneralLinear E N} (h1 : ∀ w, (x.1.1 w).val = (y.1.1 w).val) (h2 : ∀ w, (x.1.2 w).val = (y.1.2 w).val)
    (h3 : x.2.val = y.2.val) : x = y :=
  Prod.ext (Prod.ext (funext fun w => Units.ext (h1 w)) (funext fun w => Units.ext (h2 w))) (Units.ext h3)
theorem totalLeviPart_mul {x y : AdelicGeneralLinear E N} (hx : x ∈ AdelicParabolic₃ E (N := N) I) (hy : y ∈ AdelicParabolic₃ E (N := N) I) : lvT I (x * y) = lvT I x * lvT I y := by
  rw [totalLeviPart_of_mem_adelicParabolic hx, totalLeviPart_of_mem_adelicParabolic hy, totalLeviPart_of_mem_adelicParabolic ((AdelicParabolic₃ E (N := N) I).mul_mem hx hy)]
  obtain ⟨a, b, c⟩ := mem_adelicParabolic.1 hx
  obtain ⟨a', b', c'⟩ := mem_adelicParabolic.1 hy
  exact HA_ext_components (fun w => leviPart_mul₂ (a w) (a' w)) (fun w => leviPart_mul₂ (b w) (b' w)) (leviPart_mul₂ c c')
theorem totalLeviPart_of_mem_adelicLevi {m : AdelicGeneralLinear E N} (h : m ∈ AdelicLevi₂ E (N := N) I) : lvT I m = m := by
  obtain ⟨a, b, c⟩ := mem_adelicLevi.1 h
  have hq : m ∈ AdelicParabolic₃ E (N := N) I := mem_adelicParabolic.2 ⟨fun w => blockTriangular_of_blockDiagonal (a w), fun w => blockTriangular_of_blockDiagonal (b w), blockTriangular_of_blockDiagonal c⟩
  rw [totalLeviPart_of_mem_adelicParabolic hq]
  exact HA_ext_components (fun w => leviPart_of_blockDiagonal (a w)) (fun w => leviPart_of_blockDiagonal (b w)) (leviPart_of_blockDiagonal c)
theorem M_le_Q {m : AdelicGeneralLinear E N} (h : m ∈ AdelicLevi₂ E (N := N) I) : m ∈ AdelicParabolic₃ E (N := N) I := by
  obtain ⟨a, b, c⟩ := mem_adelicLevi.1 h
  exact mem_adelicParabolic.2 ⟨fun w => blockTriangular_of_blockDiagonal (a w), fun w => blockTriangular_of_blockDiagonal (b w), blockTriangular_of_blockDiagonal c⟩
theorem N_le_Q {n : AdelicGeneralLinear E N} (h : n ∈ AdelicUnipotentRadical₂ E (N := N) I) : n ∈ AdelicParabolic₃ E (N := N) I := by
  obtain ⟨a, b, c⟩ := mem_adelicUnipotentRadical₂.1 h
  exact mem_adelicParabolic.2 ⟨fun w => (a w).1, fun w => (b w).1, c.1⟩
theorem totalLeviPart_of_mem_unipotentRadical {n : AdelicGeneralLinear E N} (h : n ∈ AdelicUnipotentRadical₂ E (N := N) I) : lvT I n = 1 := by
  rw [totalLeviPart_of_mem_adelicParabolic (N_le_Q h)]
  obtain ⟨a, b, c⟩ := mem_adelicUnipotentRadical₂.1 h
  exact HA_ext_components (fun w => (blockUnipotent_iff_leviPart_eq_one.1 (a w)).2) (fun w => (blockUnipotent_iff_leviPart_eq_one.1 (b w)).2) (blockUnipotent_iff_leviPart_eq_one.1 c).2
theorem continuous_leviPart₂ {A : Type} [CommRing A] [TopologicalSpace A] : Continuous (dgM (N := N) (R := A) I) := by
  refine continuous_matrix fun a b => ?_
  simp only [dgM, of_apply]
  by_cases e : bk I a = bk I b
  · simp only [if_pos e]; exact continuous_id.matrix_elem a b
  · simp only [if_neg e]; exact continuous_const
theorem continuous_leviPartGL {A X : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace X] {f : X → GL (Fin N) A}
    (hf : Continuous f) (h : ∀ x, isBlockUpperTriangularFor I (f x).val) : Continuous fun x => dG I (f x) (h x) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_leviPart₂.comp (Units.continuous_val.comp hf), continuous_leviPart₂.comp (Units.continuous_val.comp (continuous_inv.comp hf))⟩
theorem continuousOn_totalLeviPart : ContinuousOn (lvT (E := E) (N := N) I) ((AdelicParabolic₃ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) := by
  rw [continuousOn_iff_continuous_restrict]
  have e : ((AdelicParabolic₃ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)).domRestrict (lvT I) =
      fun x : ((AdelicParabolic₃ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) => adelicLeviPart I x.1 (mem_adelicParabolic.1 x.2) := by
    ext1 x; exact totalLeviPart_of_mem_adelicParabolic x.2
  rw [e]
  have c0 : Continuous fun x : ((AdelicParabolic₃ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) => x.1 := continuous_subtype_val
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)) ?_
  · exact continuous_leviPartGL ((continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp c0))) _
  · exact continuous_leviPartGL ((continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp c0))) _
  · exact continuous_leviPartGL (continuous_snd.comp c0) _
theorem measurable_totalLeviPart [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] : Measurable (lvT (E := E) (N := N) I) := by
  classical
  have := (continuousOn_totalLeviPart (E := E) (N := N) (I := I)).measurable_piecewise (g := fun _ => (1 : AdelicGeneralLinear E N)) continuousOn_const isClosed_coe_adelicParabolic.measurableSet
  convert this using 1
  ext1 x
  by_cases h : x ∈ ((AdelicParabolic₃ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N))
  · simp [h]
  · have h' : ¬ HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x := fun c => h (mem_adelicParabolic.2 c)
    simp [h, lvT, h']
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E]
theorem maxEntry_mul_le_of_ultrametric {F : Type} [NormedField F] [IsUltrametricDist F] (U A : Matrix (Fin N) (Fin N) F) (h : ∀ a c, ‖U a c‖ ≤ 1) :
    mxE (U * A) ≤ mxE A := by
  refine MatrixEntryBounds₄.maxEntryNorm_le₃ (MatrixEntryBounds₄.zero_le_maxEntryNorm A) fun a b => ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (MatrixEntryBounds₄.zero_le_maxEntryNorm A) fun c _ => ?_
  rw [norm_mul]
  calc ‖U a c‖ * ‖A c b‖ ≤ 1 * mxE A := mul_le_mul (h a c) (MinorNorms.norm_apply_le_maxEntryNorm A c b) (norm_nonneg _) zero_le_one
    _ = mxE A := one_mul _
theorem mxE_mul_inv_le (y u : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hu : ∀ a b v, ‖AutomorphicRepresentationsGL.ev v ((u⁻¹).val a b)‖ ≤ 1) (v : Pl E) :
    mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (y * u))⁻¹).val ≤ mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) y)⁻¹).val := by
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul]
  refine maxEntry_mul_le_of_ultrametric _ _ fun a c => ?_
  rw [← map_inv]
  exact hu a c v
theorem finiteLipschitz_mul_integral (y u : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (h1 : ∀ a b v, ‖AutomorphicRepresentationsGL.ev v (u.val a b)‖ ≤ 1) (h2 : ∀ a b v, ‖AutomorphicRepresentationsGL.ev v ((u⁻¹).val a b)‖ ≤ 1) :
    lipF (y * u) = lipF y := by
  unfold lipF
  refine finsum_congr fun v => ?_
  have a := mxE_mul_inv_le y u h2 v
  have b := mxE_mul_inv_le (y * u) u⁻¹ (by simpa using h1) v
  rw [mul_inv_cancel_right] at b
  rw [le_antisymm a b]
theorem continuous_finiteLipschitz : Continuous (lipF (E := E) (N := N)) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hg := MatrixEntryBounds₄.ev_gl (R := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (N := N) MatrixEntryBounds₄.isOpen_integral_finiteAdeles (by simp) (by simp)
  have hc : Continuous fun y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => y₀⁻¹ * y := continuous_mul_left _
  have h1 : Tendsto (fun y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => y₀⁻¹ * y) (𝓝 y₀) (𝓝 1) := by
    have := hc.tendsto y₀; rwa [inv_mul_cancel] at this
  have h2 := h1.eventually hg
  refine continuousAt_const.congr (f := fun _ => lipF y₀) ?_
  filter_upwards [h2] with y hy
  have := finiteLipschitz_mul_integral y₀ (y₀⁻¹ * y) (fun a b v => (hy a b).1 v) (fun a b v => (hy a b).2 v)
  rw [mul_inv_cancel_left] at this
  exact this.symm
theorem continuous_maxEntry {S : Type} [NormedRing S] : Continuous (mxE (R := S) (m := Fin N) (n := Fin N)) := by
  by_cases h : Nonempty (Fin N × Fin N)
  · have e : (mxE (R := S) (m := Fin N) (n := Fin N)) = fun A => (Finset.univ (α := Fin N × Fin N)).sup' Finset.univ_nonempty fun p => ‖A p.1 p.2‖ := by
      ext A
      rw [Finset.sup'_univ_eq_ciSup]
      rfl
    rw [e]
    refine Continuous.finset_sup'_apply _ fun p _ => ?_
    exact (continuous_id.matrix_elem p.1 p.2).norm
  · have : IsEmpty (Fin N × Fin N) := not_nonempty_iff.1 h
    have e : (mxE (R := S) (m := Fin N) (n := Fin N)) = fun _ => 0 := by
      ext A; unfold mxE; exact Real.iSup_of_isEmpty _
    rw [e]; exact continuous_const
theorem max_zero_log_eq_log_max_one {y : ℝ} (hy : 0 ≤ y) : max 0 (Real.log y) = Real.log (max 1 y) := by
  rcases le_total y 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    exact max_eq_left (Real.log_nonpos hy h)
  · rw [max_eq_right h]
    exact max_eq_right (Real.log_nonneg h)
theorem continuous_max_zero_log {X : Type} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    Continuous fun x => max 0 (Real.log (f x)) := by
  simp_rw [max_zero_log_eq_log_max_one (h0 _)]
  exact (continuous_const.max hf).log fun x => by
    have := le_max_left 1 (f x)
    positivity
theorem lip_cont : Continuous (lip (K := E) (N := N)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have e : (lip (K := E) (N := N)) = fun z : AdelicGeneralLinear E N => (∑ w : AutomorphicRepresentationsGL.RP E, max 0 (Real.log (N * mxE ((z.1.1 w)⁻¹).val))) +
      (∑ w : AutomorphicRepresentationsGL.CP E, 2 * max 0 (Real.log (N * mxE ((z.1.2 w)⁻¹).val))) + lipF z.2 := rfl
  rw [e]
  refine Continuous.add (Continuous.add (continuous_finsetSum _ fun w _ => ?_) (continuous_finsetSum _ fun w _ => ?_)) (continuous_finiteLipschitz.comp continuous_snd)
  · refine continuous_max_zero_log (continuous_const.mul (continuous_maxEntry.comp (Units.continuous_val.comp (continuous_inv.comp ?_)))) fun x => mul_nonneg hN (MatrixEntryBounds₄.zero_le_maxEntryNorm _)
    exact (continuous_apply w).comp (continuous_fst.comp continuous_fst)
  · refine continuous_const.mul (continuous_max_zero_log (continuous_const.mul (continuous_maxEntry.comp (Units.continuous_val.comp (continuous_inv.comp ?_)))) fun x => mul_nonneg hN (MatrixEntryBounds₄.zero_le_maxEntryNorm _))
    exact (continuous_apply w).comp (continuous_snd.comp continuous_fst)
theorem isClosed_biinvariantBall (R : ℝ) : IsClosed {y : AdelicGeneralLinear E N | BiinvariantBall R y} := by
  have hB : IsClosed {z : AdelicGeneralLinear E N | lip z ≤ R ∧ lip z⁻¹ ≤ R} :=
    (isClosed_le lip_cont continuous_const).inter (isClosed_le (lip_cont.comp continuous_inv) continuous_const)
  have hK : IsCompact (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N : Set (AdelicGeneralLinear E N)) := AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄
  have e : {y : AdelicGeneralLinear E N | BiinvariantBall R y} = (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N : Set (AdelicGeneralLinear E N)) * {z : AdelicGeneralLinear E N | lip z ≤ R ∧ lip z⁻¹ ≤ R} * (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N : Set (AdelicGeneralLinear E N)) := by
    ext y
    constructor
    · rintro ⟨k₁, h₁, k₂, h₂, l₁, l₂⟩
      refine Set.mem_mul.2 ⟨k₁⁻¹ * (k₁ * y * k₂), Set.mem_mul.2 ⟨k₁⁻¹, inv_mem h₁, _, ⟨l₁, l₂⟩, rfl⟩, k₂⁻¹, inv_mem h₂, by group⟩
    · intro h
      obtain ⟨a, ha, k₂, h₂, rfl⟩ := Set.mem_mul.1 h
      obtain ⟨k₁, h₁, z, hz, rfl⟩ := Set.mem_mul.1 ha
      refine ⟨k₁⁻¹, inv_mem h₁, k₂⁻¹, inv_mem h₂, ?_⟩
      have : k₁⁻¹ * (k₁ * z * k₂) * k₂⁻¹ = z := by group
      rw [this]; exact hz
  rw [e]
  exact (hB.mul_left_of_isCompact hK).mul_right_of_isCompact hK
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ} {E : Type} [Field E] [NumberField E]
section gen
variable {R : Type} [CommRing R]
theorem val_blk {y n : GL (Fin N) R} (hy : isBlockDiagonalFor I' y.val) (hn : n ∈ RelativeUnipotentSubgroup R I I') {a b : Fin N} :
    (y * n).val a b = if bk I' a = bk I' b then y.val a b else (y * n).val a b := by
  split_ifs with e
  · exact mul_blk hy hn e
  · rfl
theorem inv_blk {y n : GL (Fin N) R} (hy : isBlockDiagonalFor I' y.val) (hn : n ∈ RelativeUnipotentSubgroup R I I') {a b : Fin N} (e : bk I' a = bk I' b) :
    ((y * n)⁻¹).val a b = (y⁻¹).val a b := by
  rw [_root_.mul_inv_rev, Units.val_mul]
  exact blk_mul (FundamentalDomainFolding.blockDiagonal_inv₂ hy) (inv_mem hn) e
def prM (I' : Finset ℕ) (X : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  of fun a b => if bk I' a = bk I' b then X a b else 0
theorem leviProjection_mul_unipotent {y n : GL (Fin N) R} (hy : isBlockDiagonalFor I' y.val) (hn : n ∈ RelativeUnipotentSubgroup R I I') : prM I' (y * n).val = y.val := by
  ext a b
  by_cases e : bk I' a = bk I' b
  · simp only [prM, of_apply, if_pos e]; exact mul_blk hy hn e
  · simp only [prM, of_apply, if_neg e]; exact (hy a b e).symm
theorem leviProjection_mul_unipotent_inv {y n : GL (Fin N) R} (hy : isBlockDiagonalFor I' y.val) (hn : n ∈ RelativeUnipotentSubgroup R I I') : prM I' ((y * n)⁻¹).val = (y⁻¹).val := by
  ext a b
  by_cases e : bk I' a = bk I' b
  · simp only [prM, of_apply, if_pos e]; exact inv_blk hy hn e
  · simp only [prM, of_apply, if_neg e]; exact (FundamentalDomainFolding.blockDiagonal_inv₂ hy a b e).symm
theorem continuous_leviProjection [TopologicalSpace R] : Continuous (prM (N := N) (R := R) I') := by
  refine continuous_matrix fun a b => ?_
  by_cases e : bk I' a = bk I' b
  · simpa [prM, e] using continuous_id.matrix_elem a b
  · simpa [prM, e] using continuous_const
end gen
theorem exists_ne_zero_of_finiteConstantTerm_ne_zero {ff : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ} {y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : finiteConstantTerm I I' ff y ≠ 0) :
    ∃ n : FiniteAdelicRelativeUnipotent E N I I', ff (y * n.1) ≠ 0 := by
  by_contra q
  push Not at q
  exact h (by simp [finiteConstantTerm, q])
theorem finiteConstTerm_compact_support (hI : I ⊆ I') {ff : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ} {Q0 : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hQ0 : IsCompact Q0)
    (h : ∀ z : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I z.val → ff z ≠ 0 → z ∈ Q0) :
    ∃ Q : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), IsCompact Q ∧ ∀ y, isBlockDiagonalFor I' y.val → finiteConstantTerm I I' ff y ≠ 0 → y ∈ Q := by
  have c : Continuous fun z : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => (prM I' z.val, prM I' (z⁻¹).val) :=
    (continuous_leviProjection.comp Units.continuous_val).prodMk (continuous_leviProjection.comp (Units.continuous_val.comp continuous_inv))
  refine ⟨_, SymplecticTransfer.gl_closedEmb.isCompact_preimage (hQ0.image c), fun y hy hf => ?_⟩
  obtain ⟨n, hn⟩ := exists_ne_zero_of_finiteConstantTerm_ne_zero hf
  refine ⟨y * n.1, h _ (FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hy) (blkM_of_mem_NS n.2)) hn, ?_⟩
  exact Prod.ext (leviProjection_mul_unipotent hy n.2) (leviProjection_mul_unipotent_inv hy n.2)
def fl (x : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ℝ := ∑ᶠ v : Pl E, max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x)⁻¹).val))
theorem map_inv_apply (v : Pl E) (x : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (a b : Fin N) :
    ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x)⁻¹).val a b = AutomorphicRepresentationsGL.ev v ((x⁻¹).val a b) := by
  rw [← map_inv]; rfl
theorem max_zero_log_mono₂ {a b : ℝ} (h : a ≤ b) (ha : 0 ≤ a) : max 0 (Real.log a) ≤ max 0 (Real.log b) := by
  rcases ha.eq_or_lt with e | e
  · rw [← e]; simp
  · exact max_le_max le_rfl (Real.log_le_log e h)
theorem fs_le {α : Type} {f g : α → ℝ} (hf : f.support.Finite) (hg : g.support.Finite) (h : ∀ a, f a ≤ g a) :
    ∑ᶠ a, f a ≤ ∑ᶠ a, g a := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset ∪ hg.toFinset) (by simp),
    finsum_eq_sum_of_support_subset g (s := hf.toFinset ∪ hg.toFinset) (by simp)]
  exact Finset.sum_le_sum fun a _ => h a
theorem finiteLogNorm_le_of_zero_or_eq {x y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : ∀ a b, (y⁻¹).val a b = 0 ∨ (y⁻¹).val a b = (x⁻¹).val a b) : fl y ≤ fl x := by
  refine fs_le (MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv y) (MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv x) fun v => max_zero_log_mono₂ ?_ (MinorNorms.maxEntryNorm_nonneg₂ _)
  refine WeightedUnfolding.maxEntry_le_of_zero_or_eq fun a b => ?_
  rw [map_inv_apply, map_inv_apply]
  rcases h a b with q | q
  · left; simp [q]
  · right; rw [q]
theorem finiteLogNorm_le_mul_unipotent {y n : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hy : isBlockDiagonalFor I' y.val) (hn : n ∈ RelativeUnipotentSubgroup _ I I') : fl y ≤ fl (y * n) :=
  finiteLogNorm_le_of_zero_or_eq fun a b => by
    by_cases e : bk I' a = bk I' b
    · exact Or.inr (inv_blk hy hn e).symm
    · exact Or.inl (FundamentalDomainFolding.blockDiagonal_inv₂ hy a b e)
theorem fl_inv_le_fl_mul_inv {y n : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hy : isBlockDiagonalFor I' y.val) (hn : n ∈ RelativeUnipotentSubgroup _ I I') : fl y⁻¹ ≤ fl (y * n)⁻¹ :=
  finiteLogNorm_le_of_zero_or_eq fun a b => by
    simp only [inv_inv]
    by_cases e : bk I' a = bk I' b
    · exact Or.inr (mul_blk hy hn e).symm
    · exact Or.inl (hy a b e)
def c0 (E : Type) [Field E] [NumberField E] (N : ℕ) : ℝ := (∑ w : AutomorphicRepresentationsGL.RP E, max 0 (Real.log (N * mxE ((1 : GL (Fin N) ℝ)⁻¹).val))) +
  (∑ w : AutomorphicRepresentationsGL.CP E, 2 * max 0 (Real.log (N * mxE ((1 : GL (Fin N) ℂ)⁻¹).val)))
theorem lip_eq (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : lip (((1, 1), y) : AdelicGeneralLinear E N) = c0 E N + fl y := rfl
theorem lip_eq' (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : lip (((1, 1), y) : AdelicGeneralLinear E N)⁻¹ = c0 E N + fl y⁻¹ := by
  have : (((1, 1), y) : AdelicGeneralLinear E N)⁻¹ = ((1, 1), y⁻¹) := Prod.ext (Prod.ext (by simp) (by simp)) rfl
  rw [this]; exact lip_eq _
theorem c0_nonneg : 0 ≤ c0 E N :=
  add_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (le_max_left _ _))
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ} {E : Type} [Field E] [NumberField E]
theorem nrm_q (v : Pl E) : ‖((Ideal.absNorm v.asIdeal : ℕ) : Fv E v)‖ ≤ (SymplecticTransfer.qv v)⁻¹ := by
  refine (SymplecticTransfer.norm_lt_one_iff _).1 ?_
  have hm : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 E) ∈ v.asIdeal := Ideal.absNorm_mem _
  rw [Valued.toNormedField.norm_lt_one_iff]
  have hv : Valued.v (toV v (algebraMap (𝓞 E) E ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 E))) < 1 := by
    have h0 := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) v _).2 hm
    rw [← IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h0
    exact h0
  have e : toV v (algebraMap (𝓞 E) E ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 E)) = ((Ideal.absNorm v.asIdeal : ℕ) : Fv E v) := by
    rw [map_natCast, map_natCast]
  rwa [e] at hv
theorem natCast_mem_Ohat (A : ℕ) : (A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := natCast_mem _ A
theorem nrm_nat (v : Pl E) (A : ℕ) : ‖(A : Fv E v)‖ ≤ 1 := by
  have := natCast_mem_Ohat (E := E) A v
  rwa [map_natCast] at this
theorem le_exp_max_zero_log₂ {m : ℝ} (h : 0 ≤ m) : m ≤ Real.exp (max 0 (Real.log m)) := by
  rcases h.eq_or_lt with e | e
  · rw [← e]; exact (Real.exp_pos _).le
  · calc m = Real.exp (Real.log m) := (Real.exp_log e).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)
theorem norm_entry_le_maxEntry {S : Type} [NormedRing S] (A : Matrix (Fin N) (Fin N) S) (a b : Fin N) : ‖A a b‖ ≤ mxE A :=
  le_ciSup (f := fun p : Fin N × Fin N => ‖A p.1 p.2‖) (Set.finite_range _).bddAbove (a, b)
theorem ent_bd {y n : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hy : isBlockDiagonalFor I' y.val) (hn : n ∈ RelativeUnipotentSubgroup _ I I') (v : Pl E) (a b : Fin N) :
    ‖AutomorphicRepresentationsGL.ev v (n.val a b)‖ ≤ Real.exp (max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (y * n))⁻¹).val)) +
      max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (y * n)⁻¹)⁻¹).val))) := by
  set x := y * n with hx
  have e : n.val = (y⁻¹).val * x.val := by rw [← Units.val_mul, hx]; simp
  rw [e, mul_apply, _root_.map_sum, Real.exp_add]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (by positivity) fun c _ => ?_
  rw [map_mul, norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le
  · refine le_trans ?_ (le_exp_max_zero_log₂ (MinorNorms.maxEntryNorm_nonneg₂ _))
    by_cases q : bk I' a = bk I' c
    · rw [← inv_blk hy hn q, ← map_inv_apply]; exact norm_entry_le_maxEntry _ a c
    · rw [FundamentalDomainFolding.blockDiagonal_inv₂ hy a c q, map_zero, norm_zero]; exact MinorNorms.maxEntryNorm_nonneg₂ _
  · refine le_trans ?_ (le_exp_max_zero_log₂ (MinorNorms.maxEntryNorm_nonneg₂ _))
    have := norm_entry_le_maxEntry ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x⁻¹)⁻¹).val c b
    rwa [map_inv_apply, inv_inv] at this
theorem qk {v : Pl E} (z : Matrix (Fin N) (Fin N) (Fv E v)) : ∃ k : ℕ, max 1 (mxE z) = SymplecticTransfer.qv v ^ k := by
  by_cases h : mxE z ≤ 1
  · exact ⟨0, by simp [h]⟩
  · push Not at h
    have hne : Nonempty (Fin N × Fin N) := by
      by_contra q
      rw [not_nonempty_iff] at q
      have : mxE z = 0 := by simp [mxE]
      linarith
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : Fin N × Fin N => ‖z p.1 p.2‖)
    have hp' : ‖z p.1 p.2‖ = mxE z := hp
    have h0 : z p.1 p.2 ≠ 0 := by
      intro e
      rw [e, norm_zero] at hp'
      linarith
    obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow h0
    have hk0 : 0 ≤ k := by
      by_contra q
      push Not at q
      have : SymplecticTransfer.qv v ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (SymplecticTransfer.one_lt_residueCard₇ v).le q.le
      rw [← hk, hp'] at this
      linarith
    refine ⟨k.toNat, ?_⟩
    rw [max_eq_right h.le, ← hp', hk, ← zpow_natCast, Int.toNat_of_nonneg hk0]
theorem nat_den {y n : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hy : isBlockDiagonalFor I' y.val) (hn : n ∈ RelativeUnipotentSubgroup _ I I') {R : ℝ} (h1 : fl (y * n) ≤ R)
    (h2 : fl (y * n)⁻¹ ≤ R) :
    ∃ A : ℕ, 1 ≤ A ∧ (A : ℝ) ≤ Real.exp (2 * R) ∧ ∀ a b, (A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * n.val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  classical
  set x := y * n with hx
  set l1 : Pl E → ℝ := fun v => max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x)⁻¹).val)) with hl1
  set l2 : Pl E → ℝ := fun v => max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x⁻¹)⁻¹).val)) with hl2
  have s1 : l1.support.Finite := MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv x
  have s2 : l2.support.Finite := MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv x⁻¹
  set T := s1.toFinset ∪ s2.toFinset with hT
  choose k hk using fun v : Pl E => qk (n.val.map (AutomorphicRepresentationsGL.ev v))
  have eps : ∀ v, SymplecticTransfer.qv v ^ k v ≤ Real.exp (l1 v + l2 v) := fun v => by
    rw [← hk v]
    refine max_le (Real.one_le_exp (add_nonneg (le_max_left _ _) (le_max_left _ _))) ?_
    exact MatrixEntryBounds₄.maxEntryNorm_le₃ (Real.exp_pos _).le fun a b => ent_bd hy hn v a b
  have ent : ∀ v a b, ‖AutomorphicRepresentationsGL.ev v (n.val a b)‖ ≤ SymplecticTransfer.qv v ^ k v := fun v a b => by
    rw [← hk v]
    exact le_max_of_le_right (norm_entry_le_maxEntry (n.val.map (AutomorphicRepresentationsGL.ev v)) a b)
  have f1 : fl x = ∑ v ∈ T, l1 v := finsum_eq_sum_of_support_subset l1 (by simp [hT])
  have f2 : fl x⁻¹ = ∑ v ∈ T, l2 v := finsum_eq_sum_of_support_subset l2 (by simp [hT])
  have qpos : ∀ v : Pl E, 0 < Ideal.absNorm v.asIdeal := fun v => by
    have := SymplecticTransfer.one_lt_residueCard₇ v
    unfold SymplecticTransfer.qv at this
    exact_mod_cast (zero_lt_one.trans this)
  refine ⟨∏ v ∈ T, Ideal.absNorm v.asIdeal ^ k v, ?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (qpos v).ne')
  · calc ((∏ v ∈ T, Ideal.absNorm v.asIdeal ^ k v : ℕ) : ℝ) = ∏ v ∈ T, SymplecticTransfer.qv v ^ k v := by
          push_cast; rfl
      _ ≤ ∏ v ∈ T, Real.exp (l1 v + l2 v) := Finset.prod_le_prod₀ (fun v _ => pow_nonneg (zero_lt_one.trans (SymplecticTransfer.one_lt_residueCard₇ v)).le _) fun v _ => eps v
      _ = Real.exp (fl x + fl x⁻¹) := by rw [← Real.exp_sum, Finset.sum_add_distrib, f1, f2]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · intro a b v
    rw [map_mul, norm_mul, map_natCast]
    by_cases hv : v ∈ T
    · rw [← Finset.mul_prod_erase T _ hv, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
      have q0 : 0 < SymplecticTransfer.qv v := zero_lt_one.trans (SymplecticTransfer.one_lt_residueCard₇ v)
      calc _ ≤ ((SymplecticTransfer.qv v)⁻¹ ^ k v * 1) * SymplecticTransfer.qv v ^ k v :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (nrm_q v) _) (nrm_nat v _) (norm_nonneg _) (by positivity))
              (ent v a b) (norm_nonneg _) (by positivity)
        _ = 1 := by rw [mul_one, ← mul_pow, inv_mul_cancel₀ q0.ne', one_pow]
    · have z1 : l1 v = 0 := by
        by_contra q
        exact hv (Finset.mem_union_left _ (s1.mem_toFinset.2 q))
      have z2 : l2 v = 0 := by
        by_contra q
        exact hv (Finset.mem_union_right _ (s2.mem_toFinset.2 q))
      have := (ent v a b).trans (eps v)
      rw [z1, z2, add_zero, Real.exp_zero] at this
      exact mul_le_one₀ (nrm_nat v _) (norm_nonneg _) this
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ} {E : Type} [Field E] [NumberField E]
theorem inv_val {R : Type} [CommRing R] {x : GL (Fin N) R} (hx : x ∈ RelativeUnipotentSubgroup R I I') : (x⁻¹).val = iV I' (x.val - 1) := by
  have h1 := one_add_mul_iV (A := x.val - 1) hx
  rw [add_sub_cancel] at h1
  calc (x⁻¹).val = (x⁻¹).val * (x.val * iV I' (x.val - 1)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
variable (E) in
def K0 (N : ℕ) (I I' : Finset ℕ) : Set (FiniteAdelicRelativeUnipotent E N I I') := hV I I' '' (Set.univ.pi fun _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
theorem K0_compact : IsCompact (K0 E N I I') :=
  (isCompact_univ_pi fun _ => AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄).image (hV I I').continuous
theorem mem_K0 {n : FiniteAdelicRelativeUnipotent E N I I'} (h : ∀ a b, (n.1.val - 1) a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) : n ∈ K0 E N I I' :=
  ⟨cV I I' (n.1.val - 1), fun p _ => h _ _, (hV I I').right_inv n⟩
theorem pw {v : Pl E} {B : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} {s : ℝ} (hs : 1 ≤ s) (h : ∀ a b, ‖AutomorphicRepresentationsGL.ev v (B a b)‖ ≤ s) (k : ℕ) :
    ∀ a b, ‖AutomorphicRepresentationsGL.ev v ((B ^ k) a b)‖ ≤ s ^ k := by
  induction k with
  | zero =>
    intro a b
    by_cases q : a = b
    · simp [q]
    · simp [one_apply_ne q]
  | succ k ih =>
    intro a b
    rw [pow_succ, mul_apply, _root_.map_sum]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (by positivity) fun c _ => ?_
    rw [map_mul, norm_mul, pow_succ]
    exact mul_le_mul (ih a c) (h c b) (norm_nonneg _) (by positivity)
theorem norm_ev_iV_le_pow {v : Pl E} {B : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} {s : ℝ} (hs : 1 ≤ s) (h : ∀ a b, ‖AutomorphicRepresentationsGL.ev v (B a b)‖ ≤ s) (a b : Fin N) :
    ‖AutomorphicRepresentationsGL.ev v ((iV I' B) a b)‖ ≤ s ^ (I'.card + 1) := by
  rw [iV, Matrix.sum_apply, _root_.map_sum]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (by positivity) fun k hk => ?_
  refine (pw hs (B := -B) (fun a b => by simpa using h a b) k a b).trans (pow_le_pow_right₀ hs (Finset.mem_range.1 hk).le)
theorem nat_pos (v : Pl E) {A : ℕ} (hA : 1 ≤ A) : 0 < ‖(A : Fv E v)‖ := by
  rw [norm_pos_iff]
  exact_mod_cast (by omega : A ≠ 0)
theorem near {A : ℕ} (hA : 1 ≤ A) {n n' : FiniteAdelicRelativeUnipotent E N I I'} (h1 : ∀ a b, (A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * n.1.val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E)
    (h : ∀ v a b, ‖AutomorphicRepresentationsGL.ev v (n'.1.val a b - n.1.val a b)‖ ≤ ‖(A : Fv E v)‖ ^ (I'.card + 1)) : n⁻¹ * n' ∈ K0 E N I I' := by
  refine mem_K0 fun a b v => ?_
  have e : ((n⁻¹ * n').1.val - 1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = (n.1⁻¹).val * (n'.1.val - n.1.val) := by
    have : (n.1⁻¹).val * n.1.val = 1 := Units.inv_mul _
    rw [mul_sub, this]; rfl
  rw [e, mul_apply, _root_.map_sum]
  have r0 := nat_pos (E := E) v hA
  set r := ‖(A : Fv E v)‖ with hr
  have r1 : r ≤ 1 := nrm_nat v A
  have s1 : 1 ≤ r⁻¹ := (one_le_inv₀ r0).2 r1
  have hB : ∀ a b, ‖AutomorphicRepresentationsGL.ev v ((n.1.val - 1) a b)‖ ≤ r⁻¹ := fun a b => by
    have h2 : ‖AutomorphicRepresentationsGL.ev v (n.1.val a b)‖ ≤ r⁻¹ := by
      have := h1 a b v
      rw [map_mul, norm_mul, map_natCast, ← hr] at this
      rw [← one_div, le_div_iff₀' r0]
      exact this
    rw [Matrix.sub_apply, map_sub]
    refine SymplecticTransfer.norm_sub_le_of_le_local h2 ?_
    by_cases q : a = b
    · subst q
      rw [one_apply_eq, map_one, norm_one]
      exact s1
    · simp only [one_apply_ne q, map_zero, norm_zero]; positivity
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun c _ => ?_
  rw [map_mul, norm_mul, inv_val n.2]
  calc _ ≤ r⁻¹ ^ (I'.card + 1) * r ^ (I'.card + 1) := mul_le_mul (norm_ev_iV_le_pow s1 hB a c) (h v c b) (norm_nonneg _) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ r0.ne', one_pow]
theorem approx {c : ℕ} (hc : 1 ≤ c) {w : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hw : w ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) :
    ∃ o : 𝓞 E, ∀ v, ‖AutomorphicRepresentationsGL.ev v (w - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (o : E))‖ ≤ ‖(c : Fv E v)‖ := by
  have c0 : (c : E) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  set ci : AutomorphicRepresentationsGL.FiniteAdeles₄ E := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (c : E)⁻¹ with hci
  have e1 : (c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * ci = 1 := by
    rw [hci, ← map_natCast (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ← map_mul, mul_inv_cancel₀ c0, map_one]
  have hU : IsOpen {x : AutomorphicRepresentationsGL.FiniteAdeles₄ E | ci * (x - w) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E} :=
    AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨a, ha⟩ := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.exists_mem_open hU ⟨w, by simp [zero_mem]⟩
  have ha' : ci * (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a - w) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := ha
  have d : ∀ v, ‖AutomorphicRepresentationsGL.ev v (w - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a)‖ ≤ ‖(c : Fv E v)‖ := fun v => by
    have e2 : w - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a = -((c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (ci * (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a - w))) := by
      rw [← mul_assoc, e1]; ring
    rw [e2, map_neg, norm_neg, map_mul, norm_mul, map_natCast]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha' v)
  have ia : ∀ v, ‖AutomorphicRepresentationsGL.ev v (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a)‖ ≤ 1 := fun v => by
    have e3 : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a = w - (w - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a) := by ring
    rw [e3, map_sub]
    exact SymplecticTransfer.norm_sub_le_of_le_local (hw v) ((d v).trans (nrm_nat v c))
  have : a ∈ (algebraMap (𝓞 E) E).range := by
    obtain ⟨o, ho⟩ : ∃ o : 𝓞 E, algebraMap (𝓞 E) E o = a := by
      refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one E a fun v => ?_
      rw [← IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact (SymplecticTransfer.mem_int_iff _).2 (ia v)
    exact ⟨o, ho⟩
  obtain ⟨o, ho⟩ := this
  refine ⟨o, fun v => ?_⟩
  have : (o : E) = a := ho
  rw [this]; exact d v
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ} {E : Type} [Field E] [NumberField E]
theorem card_Q {c : ℕ} (hc : 1 ≤ c) : Finite ((𝓞 E) ⧸ Ideal.span {(c : 𝓞 E)}) ∧
    Nat.card ((𝓞 E) ⧸ Ideal.span {(c : 𝓞 E)}) = c ^ Module.finrank ℤ (𝓞 E) := by
  have c0 : (c : 𝓞 E) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  refine ⟨Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using c0), ?_⟩
  have e : (c : 𝓞 E) = algebraMap ℤ (𝓞 E) (c : ℤ) := by simp
  have := Ideal.absNorm_span_singleton (c : 𝓞 E)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at this
  rw [this, e, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast]
def UnipotentBoundedDenominator (E : Type) [Field E] [NumberField E] (N : ℕ) (I I' : Finset ℕ) (A : ℕ) : Set (FiniteAdelicRelativeUnipotent E N I I') := {n | ∀ a b, (A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * n.1.val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E}
theorem measure_le_pow_mul_measure_integral_points {A : ℕ} (hA : 1 ≤ A) : nuF E N I I' (UnipotentBoundedDenominator E N I I' A) ≤
    (((A ^ (I'.card + 2)) ^ Module.finrank ℤ (𝓞 E)) ^ Fintype.card (RelativeUnipotentIndex N I I') : ℕ) * nuF E N I I' (K0 E N I I') := by
  classical
  set c := A ^ (I'.card + 2) with hc
  have c1 : 1 ≤ c := Nat.one_le_pow _ _ hA
  obtain ⟨fQ, cQ⟩ := card_Q (E := E) c1
  set J := Ideal.span {(c : 𝓞 E)} with hJ
  let _ : Fintype ((𝓞 E) ⧸ J) := Fintype.ofFinite _
  set S : (RelativeUnipotentIndex N I I' → (𝓞 E) ⧸ J) → Set (FiniteAdelicRelativeUnipotent E N I I') := fun τ => {n | n ∈ UnipotentBoundedDenominator E N I I' A ∧ ∀ p : RelativeUnipotentIndex N I I', ∃ o : 𝓞 E,
    Ideal.Quotient.mk J o = τ p ∧ ∀ v, ‖AutomorphicRepresentationsGL.ev v ((A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * n.1.val p.1.1 p.1.2 - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (o : E))‖ ≤ ‖(c : Fv E v)‖} with hS
  have cov : UnipotentBoundedDenominator E N I I' A ⊆ ⋃ τ, S τ := fun n hn => by
    choose o ho using fun p : RelativeUnipotentIndex N I I' => approx (E := E) c1 (hn p.1.1 p.1.2)
    exact Set.mem_iUnion.2 ⟨fun p => Ideal.Quotient.mk J (o p), hn, fun p => ⟨o p, rfl, ho p⟩⟩
  have each : ∀ τ, nuF E N I I' (S τ) ≤ nuF E N I I' (K0 E N I I') := fun τ => by
    rcases (S τ).eq_empty_or_nonempty with e | ⟨n0, hn0⟩
    · simp [e]
    rw [← measure_preimage_mul (nuF E N I I') n0⁻¹ (K0 E N I I')]
    refine measure_mono fun n hn => ?_
    refine near hA hn0.1 fun v a b => ?_
    have r0 := nat_pos (E := E) v hA
    by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
    · obtain ⟨o, e, h⟩ := hn.2 ⟨(a, b), q⟩
      obtain ⟨o', e', h'⟩ := hn0.2 ⟨(a, b), q⟩
      have hm : o - o' ∈ J := by
        rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
        exact e.trans e'.symm
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hm
      set z := n.1.val a b
      set z' := n0.1.val a b
      have e1 : (A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (z - z') = ((A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * z - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (o : E)) -
          ((A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * z' - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (o' : E)) + (c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (t : E) := by
        have : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (o : E) - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (o' : E) = (c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (t : E) := by
          rw [← map_sub, ← map_natCast (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ← map_mul]
          congr 1
          have := congrArg (algebraMap (𝓞 E) E) ht
          simp only [map_mul, map_sub, map_natCast] at this
          rw [mul_comm]
          exact this.symm
        linear_combination this
      have b1 : ‖AutomorphicRepresentationsGL.ev v ((A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (z - z'))‖ ≤ ‖(c : Fv E v)‖ := by
        rw [e1, map_add, map_sub]
        refine SymplecticTransfer.norm_add_le_of_le_local (SymplecticTransfer.norm_sub_le_of_le_local (h v) (h' v)) ?_
        rw [map_mul, map_natCast, norm_mul, AutomorphicRepresentationsGL.ev_alg]
        exact mul_le_of_le_one_right (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one t)
      rw [map_mul, norm_mul, map_natCast, hc, Nat.cast_pow, norm_pow, pow_succ' _ (I'.card + 1)] at b1
      exact le_of_mul_le_mul_left b1 r0
    · have h1 : (n.1.val - 1) a b = 0 := by_contra fun h => q (n.2 a b h)
      have h2 : (n0.1.val - 1) a b = 0 := by_contra fun h => q (n0.2 a b h)
      have : n.1.val a b - n0.1.val a b = 0 := by
        rw [Matrix.sub_apply] at h1 h2
        linear_combination h1 - h2
      rw [this, map_zero, norm_zero]
      positivity
  calc nuF E N I I' (UnipotentBoundedDenominator E N I I' A) ≤ nuF E N I I' (⋃ τ, S τ) := measure_mono cov
    _ ≤ ∑ τ, nuF E N I I' (S τ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ τ : RelativeUnipotentIndex N I I' → (𝓞 E) ⧸ J, nuF E N I I' (K0 E N I I') := Finset.sum_le_sum fun τ _ => each τ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := (𝓞 E) ⧸ J), cQ]
theorem vol_bd : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R → ∀ y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I' y.val → ∀ S : Set (FiniteAdelicRelativeUnipotent E N I I'),
    (∀ n ∈ S, fl (y * n.1) ≤ R ∧ fl (y * n.1)⁻¹ ≤ R) → nuF E N I I' S ≤ ENNReal.ofReal (C * Real.exp (C * R)) := by
  set D := (I'.card + 2) * Module.finrank ℤ (𝓞 E) * Fintype.card (RelativeUnipotentIndex N I I') with hD
  set V := nuF E N I I' (K0 E N I I') with hV0
  have hVT : V ≠ ⊤ := K0_compact.measure_lt_top.ne
  refine ⟨V.toReal + 1 + 2 * (D + 1), by positivity, fun R hR y hy S hS => ?_⟩
  set L := ⌊Real.exp (2 * R)⌋₊ with hL
  have cov : S ⊆ ⋃ A ∈ Finset.Icc 1 L, UnipotentBoundedDenominator E N I I' A := fun n hn => by
    obtain ⟨A, h1, h2, h3⟩ := nat_den hy n.2 (hS n hn).1 (hS n hn).2
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, Nat.le_floor h2⟩)) h3
  have each : ∀ A ∈ Finset.Icc 1 L, nuF E N I I' (UnipotentBoundedDenominator E N I I' A) ≤ ((L ^ D : ℕ) : ENNReal) * V := fun A hA => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hA
    refine (measure_le_pow_mul_measure_integral_points h1).trans ?_
    have : ((A ^ (I'.card + 2)) ^ Module.finrank ℤ (𝓞 E)) ^ Fintype.card (RelativeUnipotentIndex N I I') ≤ L ^ D := by
      rw [← pow_mul, ← pow_mul, hD, mul_assoc]
      exact Nat.pow_le_pow_left h2 _
    exact mul_le_mul' (Nat.cast_le.2 this) le_rfl
  have b1 : nuF E N I I' S ≤ ((L ^ (D + 1) : ℕ) : ENNReal) * V := by
    calc nuF E N I I' S ≤ nuF E N I I' (⋃ A ∈ Finset.Icc 1 L, UnipotentBoundedDenominator E N I I' A) := measure_mono cov
      _ ≤ ∑ A ∈ Finset.Icc 1 L, nuF E N I I' (UnipotentBoundedDenominator E N I I' A) := measure_biUnion_finset_le _ _
      _ ≤ ∑ A ∈ Finset.Icc 1 L, ((L ^ D : ℕ) : ENNReal) * V := Finset.sum_le_sum each
      _ = _ := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, pow_succ']
        push_cast; rfl
  refine b1.trans ?_
  have l1 : (L : ℝ) ≤ Real.exp (2 * R) := Nat.floor_le (Real.exp_pos _).le
  have v0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
  have : ((L ^ (D + 1) : ℕ) : ENNReal) * V = ENNReal.ofReal ((L : ℝ) ^ (D + 1) * V.toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hVT, ← ENNReal.ofReal_natCast]
    push_cast; rfl
  rw [this]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (2 * R) ^ (D + 1) = Real.exp (2 * (D + 1) * R) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (L : ℝ) ^ (D + 1) * V.toReal ≤ Real.exp (2 * R) ^ (D + 1) * V.toReal := by gcongr
    _ = V.toReal * Real.exp (2 * (D + 1) * R) := by rw [e, mul_comm]
    _ ≤ (V.toReal + 1 + 2 * (D + 1)) * Real.exp ((V.toReal + 1 + 2 * (D + 1)) * R) := by
      refine mul_le_mul (by linarith [show (0:ℝ) ≤ 2 * (D + 1) by positivity]) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      nlinarith
theorem norm_finiteConstantTerm_le (hI : I ⊆ I') : ∃ C : ℝ, 0 < C ∧ ∀ (R B : ℝ) (ff : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ), 0 ≤ R → 0 ≤ B →
    (∀ z : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I z.val → ‖ff z‖ ≤ B) →
    (∀ z : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I z.val → ff z ≠ 0 → fl z ≤ R ∧ fl z⁻¹ ≤ R) →
    ∀ y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I' y.val → ‖finiteConstantTerm I I' ff y‖ ≤ C * Real.exp (C * R) * B := by
  obtain ⟨C, C0, hC⟩ := vol_bd (N := N) (I := I) (I' := I') (E := E)
  refine ⟨C, C0, fun R B ff hR hB h1 h2 y hy => ?_⟩
  have hb : ∀ n : FiniteAdelicRelativeUnipotent E N I I', isBlockDiagonalFor I (y * n.1).val := fun n => FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hy) (blkM_of_mem_NS n.2)
  set S : Set (FiniteAdelicRelativeUnipotent E N I I') := {n | ff (y * n.1) ≠ 0} with hS
  have v := hC R hR y hy S fun n hn => h2 _ (hb n) hn
  have vT : nuF E N I I' S < ⊤ := v.trans_lt ENNReal.ofReal_lt_top
  rw [finiteConstantTerm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun n hn => by simpa [hS] using hn]
  refine (norm_setIntegral_le_of_norm_le_const vT fun n _ => h1 _ (hb n)).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) v
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
abbrev ComplexMatrixSpace (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
structure IsComplexLevelData (I : Finset ℕ) (R : ℝ) (φ : GC N → ℂ) (F : ComplexMatrixSpace N → ℂ) : Prop where
  sm : ContDiff ℝ (⊤ : ℕ∞) F
  eq : ∀ y : GC N, inM I y.val → φ y = F y.val
  sup : ∀ y : GC N, inM I y.val → φ y ≠ 0 → memExpEntryBall R y
def bx (r : ℝ) : Set (ComplexMatrixSpace N) := {X | ∀ a b, ‖X a b‖ ≤ r}
theorem isCompact_box₂ (r : ℝ) : IsCompact (bx (N := N) r) := by
  have h := isCompact_univ_pi fun _ : Fin N => isCompact_univ_pi fun _ : Fin N => isCompact_closedBall (0 : ℂ) r
  have e : (bx (N := N) r : Set (ComplexMatrixSpace N)) = (Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N => Metric.closedBall (0 : ℂ) r) := by
    ext X
    constructor
    · intro hX a _ b _
      simpa using hX a b
    · intro hX a b
      simpa using hX a (Set.mem_univ _) b (Set.mem_univ _)
  rw [e]
  exact h
def InvertibleMatrixBall (r : ℝ) : Set (ComplexMatrixSpace N) := Prod.fst '' ((bx r ×ˢ bx r) ∩ {p : ComplexMatrixSpace N × ComplexMatrixSpace N | p.1 * p.2 = 1})
theorem isCompact_Cb (r : ℝ) : IsCompact (InvertibleMatrixBall (N := N) r) := by
  refine (((isCompact_box₂ r).prod (isCompact_box₂ r)).inter_right ?_).image continuous_fst
  exact isClosed_eq (continuous_fst.matrix_mul continuous_snd) continuous_const
theorem mem_minorNorms_of_mem_ball {R : ℝ} {y : GC N} (h : memExpEntryBall R y) : y.val ∈ InvertibleMatrixBall (Real.exp R) :=
  ⟨(y.val, (y⁻¹).val), ⟨⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, Units.mul_inv y⟩, rfl⟩
def prL (I : Finset ℕ) : ComplexMatrixSpace N →L[ℝ] ComplexMatrixSpace N := LinearMap.toContinuousLinearMap
  { toFun := prM I
    map_add' := fun X Y => by
      ext a b
      by_cases e : bk I a = bk I b <;> simp [prM, e]
    map_smul' := fun c X => by
      ext a b
      by_cases e : bk I a = bk I b <;> simp [prM, e] }
theorem leviProjectionLinear_apply (X : ComplexMatrixSpace N) : prL I X = prM I X := rfl
theorem inLevi_leviProjection (X : ComplexMatrixSpace N) : inM I (prM I X) := fun a b e => by simp [prM, e]
theorem leviProjection_of_inLevi {X : ComplexMatrixSpace N} (h : inM I X) : prM I X = X := by
  ext a b
  by_cases e : bk I a = bk I b
  · simp [prM, e]
  · simp [prM, e, h a b e]
theorem exists_isComplexLevelData {R : ℝ} {φ : GC N → ℂ} (hsm : IsSmoothAlongLevi I φ) (hsup : ∀ y : GC N, inM I y.val → φ y ≠ 0 → memExpEntryBall R y) :
    ∃ F, IsComplexLevelData I R φ F := by
  refine ⟨fun X => fM φ (prM I X), ?_, fun y hy => ?_, hsup⟩
  · refine contDiff_iff_contDiffAt.2 fun X0 => ?_
    by_cases h : prM I X0 ∈ InvertibleMatrixBall (Real.exp R)
    · obtain ⟨⟨X, Y⟩, ⟨-, hXY⟩, e⟩ := h
      simp only at e hXY
      subst e
      have hXY' : prM I X0 * Y = 1 := hXY
      have hYX : Y * prM I X0 = 1 := mul_eq_one_comm.1 hXY'
      let y0 : GC N := ⟨prM I X0, Y, hXY', hYX⟩
      obtain ⟨F0, hF0, hev⟩ := hsm y0 (inLevi_leviProjection X0)
      have h0 : {X' : ComplexMatrixSpace N | ∃ y : GC N, y.val = X' ∧ (inM I y.val → φ y = F0 y.val)} ∈ map Units.val (𝓝 y0) :=
        mem_map.2 (hev.mono fun y hy => ⟨y, rfl, hy⟩)
      have h1 : ∀ᶠ X' in 𝓝 y0.val, ∃ y : GC N, y.val = X' ∧ (inM I y.val → φ y = F0 y.val) :=
        Units.isOpenEmbedding_val.map_nhds_eq y0 ▸ h0
      have h2 : Tendsto (prL (N := N) I) (𝓝 X0) (𝓝 y0.val) := (prL I).continuous.tendsto X0
      have h3 : (fun X => fM φ (prM I X)) =ᶠ[𝓝 X0] fun X => F0 (prL I X) := by
        refine (h2.eventually h1).mono fun X ⟨y, e, hy⟩ => ?_
        rw [leviProjectionLinear_apply] at e
        show fM φ (prM I X) = F0 (prM I X)
        rw [← e, matrixExtension_val, hy (by rw [e]; exact inLevi_leviProjection X)]
      exact ContDiffAt.congr_of_eventuallyEq ((hF0.comp (prL I).contDiff).contDiffAt) h3
    · have h1 : ∀ᶠ X in 𝓝 X0, prL I X ∉ InvertibleMatrixBall (N := N) (Real.exp R) :=
        ((prL I).continuous.tendsto X0).eventually ((isCompact_Cb _).isClosed.isOpen_compl.mem_nhds h)
      have h3 : (fun X => fM φ (prM I X)) =ᶠ[𝓝 X0] fun _ => 0 := by
        refine h1.mono fun X hX => ?_
        rw [leviProjectionLinear_apply] at hX
        show fM φ (prM I X) = 0
        rw [fM]
        split_ifs with hd
        · by_contra q
          exact hX (mem_minorNorms_of_mem_ball (hsup _ (inLevi_leviProjection X) q))
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq h3
  · show φ y = fM φ (prM I y.val)
    rw [leviProjection_of_inLevi hy, matrixExtension_val]
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem Lin_one : Lin I I' (1 : ComplexMatrixSpace N) 1 = LinearMap.id := by
  refine LinearMap.ext fun u => ?_
  rw [Lin_apply, one_mul, mul_one, unipotentCoords_coordMatrix]; rfl
theorem Lin_comp (hI : I ⊆ I') {X1 Y1 X2 Y2 : ComplexMatrixSpace N} (h1 : isBlockDiagonalFor I' X2) (h2 : isBlockDiagonalFor I' Y2) (u : RelativeUnipotentIndex N I I' → ℂ) :
    Lin I I' X1 Y1 (Lin I I' X2 Y2 u) = Lin I I' (X1 * X2) (Y2 * Y1) u := by
  rw [Lin_apply, sV_Lin_eq_mul_mul (sA_conj hI h1 h2 (relativeNilpotent_coordinateMatrix u)), Lin_apply]
  congr 1
  simp only [Matrix.mul_assoc]
def adE (hI : I ⊆ I') (g : GC N) (hg : isBlockDiagonalFor I' g.val) : (RelativeUnipotentIndex N I I' → ℂ) ≃ₗ[ℝ] (RelativeUnipotentIndex N I I' → ℂ) :=
  LinearEquiv.ofLinearMap (Lin I I' g.val (g⁻¹).val) (Lin I I' (g⁻¹).val g.val)
    (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, Lin_comp hI (FundamentalDomainFolding.blockDiagonal_inv₂ hg) hg, Units.mul_inv, Lin_one])
    (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, Lin_comp hI hg (FundamentalDomainFolding.blockDiagonal_inv₂ hg), Units.inv_mul, Lin_one])
theorem adE_apply (hI : I ⊆ I') (g : GC N) (hg : isBlockDiagonalFor I' g.val) (u : RelativeUnipotentIndex N I I' → ℂ) :
    adE hI g hg u = Lin I I' g.val (g⁻¹).val u := rfl
theorem mul_unipotentOfCoordinates (hI : I ⊆ I') (g : GC N) (hg : isBlockDiagonalFor I' g.val) (u : RelativeUnipotentIndex N I I' → ℂ) :
    g * unipotentOfCoordinates I I' u = unipotentOfCoordinates I I' (adE hI g hg u) * g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, unipotentOfCoordinates_val, unipotentOfCoordinates_val, adE_apply, sV_Lin_eq_mul_mul (sA_conj hI hg (FundamentalDomainFolding.blockDiagonal_inv₂ hg) (relativeNilpotent_coordinateMatrix u)),
    add_mul, one_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one]
def dA (I I' : Finset ℕ) (g : GC N) : ℝ := |LinearMap.det (Lin I I' g.val (g⁻¹).val)|
theorem int_adE (hI : I ⊆ I') (g : GC N) (hg : isBlockDiagonalFor I' g.val) (f : (RelativeUnipotentIndex N I I' → ℂ) → ℂ) :
    ∫ u, f (adE hI g hg u) = ((dA I I' g)⁻¹ : ℝ) • ∫ u, f u := by
  have hd : LinearMap.det (Lin I I' g.val (g⁻¹).val) ≠ 0 := (LinearEquiv.isUnit_det' (adE hI g hg)).ne_zero
  have e := map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (RelativeUnipotentIndex N I I' → ℂ)) hd
  have h := (adE hI g hg).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.integral_map (μ := volume) f
  have e' : Measure.map (⇑(adE hI g hg).toContinuousLinearEquiv.toHomeomorph) (volume : Measure (RelativeUnipotentIndex N I I' → ℂ)) =
      ENNReal.ofReal |(LinearMap.det (Lin I I' g.val (g⁻¹).val))⁻¹| • volume := e
  rw [e', integral_smul_measure] at h
  refine h.symm.trans ?_
  rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]; rfl
theorem ctl_eq_integral (φ : GC N → ℂ) (m : GC N) : complexRelativeConstantTerm I I' φ m = ∫ u, φ (m * unipotentOfCoordinates I I' u) := by
  refine integral_congr_ae (.of_forall fun u => ?_)
  show fM φ (m.val * nV I I' u) = φ (m * unipotentOfCoordinates I I' u)
  rw [← matrixExtension_val φ (m * unipotentOfCoordinates I I' u)]
  rfl
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
