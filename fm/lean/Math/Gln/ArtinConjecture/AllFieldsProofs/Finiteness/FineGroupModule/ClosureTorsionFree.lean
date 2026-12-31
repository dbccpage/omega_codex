import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TorsionFree
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModuleNaturality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh.Par Topology

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

def fineSub (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (S : Set (Pl K)) (fin : B.V.Finite) : Subgroup (GA K n) where
  carrier := {b | b ∈ 𝔫.fine X S ∧ part Sᶜ b ∈ cong p K n}
  one_mem' := ⟨mem_fine X 𝔫 (map_one _), by rw [map_one]; exact one_mem _⟩
  mul_mem' := by
    rintro b b' ⟨⟨x, ⟨hk, s, hs⟩, ht⟩, hc⟩ ⟨⟨y, ⟨hk', s', hs'⟩, ht'⟩, hc'⟩
    have c1 : (cut S B (x * y)).1 = (cut S B x).1 * (cut S B y).1 := by simp [cut, map_mul]
    have c2 : (cut S B (x * y)).2 = (cut S B x).2 * (cut S B y).2 := funext fun i => by simp [cut, map_mul]
    refine ⟨⟨x * y, ⟨?_, s * s', ?_⟩, by rw [map_mul]; exact tri_mul ht ht'⟩, by rw [map_mul]; exact mul_mem hc hc'⟩
    · rw [c1]; exact 𝔫.𝕂.mul_mem hk hk'
    · rw [c2, hs, hs', mul_pow]
  inv_mem' := by
    rintro b ⟨⟨x, ⟨hk, s, hs⟩, ht⟩, hc⟩
    obtain ⟨g, t, h'⟩ := exists_tri X fin (inv_mem (tri_mem ht) : (part S b)⁻¹ ∈ blockParabolicSubgroup₃ B)
    have u := tri_unique (tri_mul ht h') (by rw [mul_inv_cancel]; exact tri_one)
    have hg : g = x.1⁻¹ := eq_inv_of_mul_eq_one_right u.1
    have htt : t = x.2⁻¹ := eq_inv_of_mul_eq_one_right u.2
    have c1 : (cut S B x⁻¹).1 = ((cut S B x).1)⁻¹ := by simp [cut, map_inv]
    have c2 : (cut S B x⁻¹).2 = ((cut S B x).2)⁻¹ := funext fun i => by simp [cut, map_inv]
    refine ⟨⟨x⁻¹, ⟨?_, s⁻¹, ?_⟩, ?_⟩, by rw [map_inv]; exact inv_mem hc⟩
    · rw [c1]; exact inv_mem hk
    · rw [c2, hs, inv_pow]
    · rw [map_inv, Prod.fst_inv, Prod.snd_inv, ← hg, ← htt]; exact h'

def localUnitPowers (v : Pl K) (Q : ℕ) : Set (v.adicCompletion K) := {x | ∃ s : (Af K)ˣ, x = ev v s.val ^ Q}

theorem isClosed_vle (v : Pl K) (c : WithZero (Multiplicative ℤ)) : IsClosed {x : v.adicCompletion K | Valued.v x ≤ c} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  have h0 : Valued.v x ≠ 0 := fun e => hx (by simp [e])
  exact Filter.mem_of_superset (Valued.locally_const h0) fun z (hz : Valued.v z = Valued.v x) => by
    simpa [Set.mem_compl_iff, Set.mem_ofPred_eq, hz] using hx

theorem exists_eq_pow_of_mem_closure_localUnitPowers {v : Pl K} {Q : ℕ} (Q0 : Q ≠ 0) {y : v.adicCompletion K} (hy : y ∈ closure (localUnitPowers v Q))
    (h1 : Valued.v y = 1) : ∃ z : v.adicCompletion K, y = z ^ Q := by
  let f : Af K → v.adicCompletion K := fun z => ev v z ^ Q
  have cf : Continuous f := (ArtinSoluble.Z.K.Ad.continuous_ev v).pow Q
  have cpt : IsCompact (f '' (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K))) := ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.image cf
  have op : IsOpen {x : v.adicCompletion K | Valued.v x = 1} := isOpen_iff_mem_nhds.2 fun x hx => by
    have := Valued.locally_const (show Valued.v x ≠ 0 by rw [hx]; exact one_ne_zero)
    simp only [Set.mem_ofPred_eq] at hx
    simpa only [hx] using this
  have sub : {x | Valued.v x = 1} ∩ localUnitPowers v Q ⊆ f '' (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)) := by
    rintro x ⟨hx, s, rfl⟩
    have h1' : Valued.v (ev v s.val) = 1 := by
      simp only [Set.mem_ofPred_eq, map_pow] at hx
      exact (pow_eq_one_iff.1 hx).resolve_right Q0
    refine ⟨(part {v} s).val, fun w => ?_, by simp [f, ev_part]⟩
    rw [ArtinSoluble.Z.K.Ad.val_eq, ev_part]
    split_ifs with hw
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact h1'.le
    · simp
  have := closure_mono sub (op.inter_closure ⟨h1, hy⟩)
  rw [cpt.isClosed.closure_eq] at this
  obtain ⟨z, -, rfl⟩ := this
  exact ⟨ev v z, rfl⟩


variable (p) in
def FV (B : Blk n M K) (v : Pl K) (Q : ℕ) : Set (GL (Fin n) (v.adicCompletion K)) :=
  {A | A.val.BlockTriangular (lab B v) ∧ (v ∈ B.V → ∀ i j, Valued.v ((bl B v A.val - 1) i j) ≤ Valued.v (p : v.adicCompletion K)) ∧
    ∀ i : Fin n, ¬ B.Has v i → A.val i i ∈ closure (localUnitPowers v Q)}

omit [Fact p.Prime] in
theorem isClosed_fineLocalSet (B : Blk n M K) (v : Pl K) (Q : ℕ) : IsClosed (FV p B v Q) := by
  have ce (i j : Fin n) : Continuous fun A : GL (Fin n) (v.adicCompletion K) => A.val i j := Units.continuous_val.matrix_elem i j
  rw [FV, Set.ofPred_and, Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Matrix.BlockTriangular, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (ce i j) continuous_const
  · by_cases hv : v ∈ B.V
    · simp only [hv, forall_true_left, bl, if_pos hv, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => (isClosed_vle v _).preimage (by
        simp only [Matrix.sub_apply, Matrix.submatrix_apply]; exact (ce _ _).sub continuous_const)
    · simp [hv]
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_closure.preimage (ce i i)

theorem eq_one_of_mem_fineLocalSet_of_pow_eq_one (odd : p ≠ 2) {B : Blk n M K} {v : Pl K} (hv : v ∈ wild p K) {Q : ℕ} (Q0 : Q ≠ 0)
    (free : ∀ a : v.adicCompletion K, (a ^ Q) ^ p = 1 → a ^ Q = 1) {A : GL (Fin n) (v.adicCompletion K)} (hA : A ∈ FV p B v Q)
    {m : ℕ} (hm : A ^ p ^ m = 1) : A = 1 := by
  obtain ⟨tri, blk, dg⟩ := hA
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have pw (k : ℕ) : (A.val ^ k).BlockTriangular (lab B v) ∧ bl B v (A.val ^ k) = bl B v A.val ^ k ∧
      ∀ i, dl B v (A.val ^ k) i = dl B v A.val i ^ k := by
    induction k with
    | zero => exact ⟨by simpa using Matrix.blockTriangular_one, by simp, fun i => by simp⟩
    | succ k ih =>
      refine ⟨by rw [pow_succ]; exact ih.1.mul tri, by rw [pow_succ, pow_succ, blockPart_mul ih.1 tri, ih.2.1], fun i => ?_⟩
      rw [pow_succ, pow_succ, diagonalEntry_mul₂ ih.1 tri, ih.2.2]
  have e1 : A.val ^ p ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hm, Units.val_one]
  have k0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have bp : bl B v A.val ^ p ^ m = 1 := by rw [← (pw _).2.1, e1, blockPart_one]
  have dp (i) : dl B v A.val i ^ p ^ m = 1 := by rw [← (pw _).2.2, e1, diagonalEntry_one₂]
  have bl1 : bl B v A.val = 1 := by
    by_cases hB : v ∈ B.V
    · have p0 : (p : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      have pv : Valued.v (p : v.adicCompletion K) ≠ 0 := by simpa using p0
      let t : Matrix (Fin M) (Fin M) (v.adicCompletionIntegers K) := Matrix.of fun i j => ⟨(bl B v A.val - 1) i j / p, by
        rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀]
        exact div_le_one_of_le₀ (blk hB i j) zero_le⟩
      let f := (v.adicCompletionIntegers K).subtype.mapMatrix (m := Fin M)
      have e : bl B v A.val - 1 = p • f t := Matrix.ext fun i j => by
        simp only [f, t, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, nsmul_eq_mul]
        change _ = (p : v.adicCompletion K) * ((bl B v A.val - 1) i j / p)
        rw [mul_div_cancel₀ _ p0]
      have ht : f (1 + p * t) = bl B v A.val := by
        rw [map_add, map_one, map_mul, map_natCast, ← nsmul_eq_mul, ← e, add_sub_cancel]
      have nu : ¬ IsUnit (p : v.adicCompletionIntegers K) := fun u => (mem_wild.1 hv).ne (by
        rw [← ArtinSoluble.Z.K.Ad.v_alg, map_natCast]
        exact (Valuation.valuationSubring.integers Valued.v).one_of_isUnit u)
      have fx (x : Fin M → v.adicCompletion K) := EpsilonCharacter.fixed_of_pow odd nu f t k0 (x := x) (by rw [ht, bp, Matrix.one_mulVec])
      rw [ht] at fx
      exact Matrix.ext_of_mulVec_single fun i => by rw [fx, Matrix.one_mulVec]
    · simp [bl, hB]
  have d1 (i : Fin n) (hi : ¬ B.Has v i) : A.val i i = 1 := by
    have e := dp i
    rw [dl, if_neg hi] at e
    have v1 : Valued.v (A.val i i) = 1 := by
      have := congrArg Valued.v e
      rw [map_pow, map_one] at this
      exact (pow_eq_one_iff.1 this).resolve_right k0
    obtain ⟨z, hz⟩ := exists_eq_pow_of_mem_closure_localUnitPowers Q0 (dg i hi) v1
    rw [hz] at e ⊢
    exact free_pow free e
  have hBT : A.val.BlockTriangular id := fun i j (l : j < i) => by
    by_cases hl : lab B v j < lab B v i
    · exact tri hl
    · have hh : B.Has v i ∧ B.Has v j := by
        by_contra hn
        exact hl (lab_lt_lab_iff.2 ⟨l, hn⟩)
      obtain ⟨a, rfl⟩ := exists_idx hh.1
      obtain ⟨b, rfl⟩ := exists_idx hh.2
      have := congrFun₂ bl1 a b
      rw [bl, if_pos hh.1.1] at this
      simp only [Matrix.submatrix_apply] at this
      rw [this, Matrix.one_apply_ne]
      exact fun e => l.ne (by rw [e])
  have hd (i : Fin n) : A.val i i = 1 := by
    by_cases hi : B.Has v i
    · obtain ⟨a, rfl⟩ := exists_idx hi
      have := congrFun₂ bl1 a a
      rw [bl, if_pos hi.1] at this
      simpa using this
    · exact d1 i hi
  exact Units.ext ((eq_one_of_unitri hBT hd e1 k0).trans Units.val_one.symm)


theorem localComponent_mem_fineLocalSet (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {v : Pl K} (hvS : v ∈ S) {b : GA K n}
    (h : b ∈ 𝔫.fine X S) : evG v b ∈ FV p B v 𝔫.Q := by
  obtain ⟨x, ⟨hk, s, hs⟩, ht⟩ := h
  obtain ⟨tri, blk, dg⟩ := isTri_iff.1 ht v
  rw [evalGL_part, if_pos hvS] at tri blk dg
  refine ⟨tri, fun hB i j => ?_, fun i hi => subset_closure ?_⟩
  · have mk : x.1 ∈ 𝔫.𝕂 := by simpa [cut, ht.at_] using hk
    have mc : x.1 ∈ cong p K M := cong_anti (Dvd.intro _ rfl) (𝔫.le mk)
    rw [← blk]
    have := (mem_cong.1 mc).2 i j v
    rw [ArtinSoluble.Z.K.Ad.val_eq] at this
    convert this using 1
    · congr 1
      rw [val_evalGL, Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · rw [← map_natCast (algebraMap K (v.adicCompletion K))]
      exact (v.valuedAdicCompletion_eq_valuation' (p : K)).trans (by simp)
  · have e := dg i
    rw [dl, if_neg hi] at e
    rw [← e]
    have si := congrFun hs i
    simp only [cut, Pi.pow_apply] at si
    have hx := congrArg (fun y : (Af K)ˣ => ev v y.val) si
    simp only [ev_part, if_pos (show v ∈ {w | w ∈ S ∧ ¬ B.Has w i} from ⟨hvS, hi⟩), Units.val_pow_eq_pow_val, map_pow] at hx
    by_cases hP : v ∈ X.P
    · refine ⟨(s i)⁻¹, ?_⟩
      simp only [nv, evalUnits_mix, if_pos hP]
      rw [map_inv, Units.val_inv_eq_inv_val, val_evalUnits, hx, ← inv_pow]
      congr 1
      rw [← val_evalUnits, ← val_evalUnits, map_inv, Units.val_inv_eq_inv_val]
    · refine ⟨s i, ?_⟩
      simp only [nv, evalUnits_mix, if_neg hP]
      rw [val_evalUnits, hx]


theorem localComponent_mem_fineLocalSet_of_mem_closure (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (fin : B.V.Finite) {v : Pl K} (hvS : v ∈ S)
    {b : GA K n} (h : b ∈ (fineSub X 𝔫 S fin).topologicalClosure) : evG v b ∈ FV p B v 𝔫.Q := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at h
  have : evG v '' closure (fineSub X 𝔫 S fin : Set (GA K n)) ⊆ FV p B v 𝔫.Q :=
    (image_closure_subset_closure_image (continuous_evalGL v)).trans
      ((isClosed_fineLocalSet _ _ _).closure_subset_iff.2 (by rintro _ ⟨b, hb, rfl⟩; exact localComponent_mem_fineLocalSet X 𝔫 hvS hb.1))
  exact this ⟨b, h, rfl⟩

theorem part_eq_one_of_closure (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S Z : Set (Pl K)} (fin : B.V.Finite)
    (hZ : Z ⊆ S ∩ wild p K) {g a : GA K n} {m : ℕ} (hg : g ^ p ^ m = 1)
    (h : a⁻¹ * g * a ∈ (fineSub X 𝔫 S fin).topologicalClosure) : part Z g = 1 := ga_ext fun v => by
  rw [evalGL_part, map_one]
  split_ifs with hv
  · have hc : (a⁻¹ * g * a) ^ p ^ m = 1 := by simpa [hg] using conj_pow (a := a⁻¹) (b := g) (i := p ^ m)
    have Q0 : 𝔫.Q ≠ 0 := by
      obtain ⟨e, he⟩ := 𝔫.pow
      rw [he]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have := eq_one_of_mem_fineLocalSet_of_pow_eq_one X.odd (hZ hv).2 Q0 (𝔫.free v (hZ hv).2) (localComponent_mem_fineLocalSet_of_mem_closure X 𝔫 fin (hZ hv).1 h) (m := m)
      (by rw [← map_pow, hc, map_one])
    rw [map_mul, map_mul, map_inv] at this
    calc evG v g = evG v a * ((evG v a)⁻¹ * evG v g * evG v a) * (evG v a)⁻¹ := by group
      _ = 1 := by rw [this]; group
  · rfl

end ArtinAllFieldsProofs.FineGroupModule
