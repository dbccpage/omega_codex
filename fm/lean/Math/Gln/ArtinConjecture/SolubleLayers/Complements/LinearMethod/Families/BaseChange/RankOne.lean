import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.OneForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.Ascent
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.BaseChangeRoots
import Gln.ArtinConjecture.SolubleLayers.Complements.ZetaCocycles.InducedUnramified
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.LimitFormBaseChange
open Z (Form)
open Purity₂ (Reach)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {π π₁ : Form} {G : Subgroup GQ} {v : QPlace} {e : ℕ} {ω : GQ → ℂ_[p]}
  (hπ : IsBasic B W π)
include hπ

theorem exists_of_ram (o : IsOpen (G : Set GQ)) (r : Reach π.G G) (tot : ∀ g ∈ π.G, ∃ i ∈ v.I, i * g ∈ G) (t : ToralAt π v e)
    (most : W.N < 2 * (π.H B.ι v).natDegree) : ∃ π₁ : Form, π₁.G = G ∧ π.IsBC π₁ := by
  have := complex hπ
  obtain ⟨E, _, rfl⟩ := C.Zeta.exists_field o
  obtain ⟨V, h, N, d, -⟩ := t
  rw [Form.H, Polynomial.natDegree_map, DiagonalParameters.natDegree_diag h ⟨N, d⟩, ← hπ.rank] at most
  obtain ⟨U, rfl⟩ := DiagonalParameters.up_of_ram (DiagonalParameters.tower (E := E) r) tot h ⟨N, d⟩ most
  exact ⟨U.form, rfl, U.isBC⟩

variable (bc : π.IsBC π₁) (r : Reach π.G π₁.G)
include bc r

theorem exists_mid (le : π₁.G ≤ G) (r' : Reach π.G G) : ∃ π' : Form, π'.G = G ∧ π.IsBC π' := by
  obtain ⟨E, _, rfl⟩ := C.Zeta.exists_field (Subgroup.isOpen_mono le π₁.isOpen)
  have := complex hπ
  obtain ⟨U, rfl⟩ := DiagonalParameters.exists_up bc (DiagonalParameters.tower r)
  obtain ⟨T, rfl⟩ := U.mid (A := E) (DiagonalParameters.tower r') (DiagonalParameters.tower (DiagonalParameters.reach_inf r le r'.le))
  exact ⟨T.form, rfl, T.isBC⟩

theorem isBasic : IsBasic B W π₁ := by
  have := complex hπ
  obtain ⟨U, rfl⟩ := DiagonalParameters.exists_up bc (DiagonalParameters.tower r)
  exact ⟨bc.le.trans hπ.le_E, bc.le.trans hπ.le_E₀, hπ.rank, hπ.wt⟩
theorem toralAt (t : ToralAt π v e) : ToralAt π₁ v e := by
  have := complex hπ
  obtain ⟨U, rfl⟩ := DiagonalParameters.exists_up bc (DiagonalParameters.tower r)
  exact U.toralAt t
theorem unr (u : π.Unr v) : π₁.Unr v := by
  have := complex hπ
  obtain ⟨U, rfl⟩ := DiagonalParameters.exists_up bc (DiagonalParameters.tower r)
  exact U.unr u
theorem isCentralCharacter_baseChange₂ (cc : IsCC B π ω) : IsCC B π₁ ω := 
  let ⟨_, c, a⟩ := hπ.exists_cc
  Multivectors.Par.isCentralCharacter_baseChange cc (C.IsAlg.congr (B := B.toZ) a (LimitFieldTwists.cc_unique c cc)) bc ((isBasic hπ bc r).rank.trans hπ.rank.symm)

theorem rootsPow (t : ToralAt π v e) (h : π.Unr v ∨ (π.H B.ι v).natDegree = W.N ∨
      (π.H B.ι v).natDegree + 1 = W.N ∧ ∃ ω, IsCC B π ω ∧ ∃ i ∈ π₁.G, i ∈ v.I ∧ ω i ≠ 1) :
    Z.RootsPow (Z.resDeg π₁.G v / Z.resDeg π.G v) (π.H B.ι v) (π₁.H B.ι v) := by
  have := complex hπ
  obtain ⟨U, rfl⟩ := DiagonalParameters.exists_up bc (DiagonalParameters.tower r)
  obtain ⟨V, hV, N, d, -⟩ := t
  replace d : DiagonalParameters.Diag V := ⟨N, d⟩
  obtain ⟨T, hT, _, -, res⟩ := U.res hV d
  have same : DiagonalParameters.unramifiedIndices V = DiagonalParameters.unramifiedIndices T := Finset.eq_of_subset_of_card_le res.subset (by
    have le : (DiagonalParameters.unramifiedIndices T).card ≤ W.N := (card_finset_fin_le _).trans hπ.rank.le
    rw [Form.H, Polynomial.natDegree_map] at h
    rw [← DiagonalParameters.natDegree_diag hV d]
    obtain u | e | ⟨e, ω, cc, i, m, I, ne⟩ := h
    exacts [le.trans (hπ.rank.ge.trans (Z.Ind.le_natDegree hπ.le_E u)), le.trans e.ge, Nat.le_of_lt_succ ((le.lt_of_ne fun full => ne (by
      replace cc := isCentralCharacter_baseChange₂ hπ bc r cc
      obtain ⟨_, c, a⟩ := (isBasic hπ bc r).exists_cc
      have q : (U.form.H B.ι v).natDegree = U.form.N := (Polynomial.natDegree_map _).trans ((DiagonalParameters.natDegree_diag hT res.1).trans (full.trans hπ.rank.symm))
      refine (Form.CentralCharacterDeterminant.of_full (π := U.form) (v := v) (C.IsAlg.congr (B := B.toZ) a (LimitFieldTwists.cc_unique c cc)) cc.2
        (q ▸ Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt (π.f.pos.trans_eq q.symm)))
        ⟨i, WeilDeligneTheory.localInertiaGroup_le_weilGroup (k := U.K) (P := v.ideal) ⟨I, m⟩⟩).trans ?_
      exact (congrArg (_ ^ ·) (neg_eq_zero.2 (WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup (k := U.K) (P := v.ideal) ⟨I, m⟩))).trans (zpow_zero _))).trans_eq e.symm)])
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf (π.pl v))
  obtain ⟨Ψ, hΨ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf (U.form.pl v))
  obtain ⟨u, dg, e, -⟩ := res.2 Ψ
  rw [Form.H, Form.H, DiagonalParameters.euler_diag hV d hΦ, DiagonalParameters.euler_diag hT res.1 hΨ]
  refine DiagonalParameters.rootsPow _ (bc.deg_ne_zero v) ((Multiset.map_map _ _ _).trans (Multiset.map_congr (congrArg Finset.val same) fun i m => ?_))
  exact (mul_pow _ _ _).trans (congrArg₂ (· * ·) (DiagonalParameters.cq_pow_resDeg_div (π₁ := U.form) U.tw.le v)
    ((congrFun₂ e i i).trans (d.pow (same.ge m) (dg.trans (congrArg _ (hΨ.trans hΦ.symm))))).symm)

theorem isSumAt {n γ} (s : π.IsSumAt B.ι v (n := n) γ) : π₁.IsSumAt B.ι v γ := by
  have := complex hπ
  obtain ⟨U, rfl⟩ := DiagonalParameters.exists_up bc (DiagonalParameters.tower r)
  obtain ⟨c, V, i, σ, h, ov, N, s⟩ := s
  obtain ⟨T, k, e, o, d, r⟩ := U.res h ⟨N, fun u a b ne => (Z.Schmidt.exists_aut i (u.1.1.toAlgHom.toRingHom.comp i)).elim fun g m =>
    (mul_eq_zero.1 ((map_eq_zero B.ι).1 ((congrFun₂ (s u g m).2 a b).trans (Matrix.diagonal_apply_ne _ ne)))).resolve_left
      (Complex.cpow_ne_zero_iff.2 (.inl (Form.FC.q_ne _)))⟩
  obtain ⟨W⟩ : Nonempty (Z.Weil U.K v (U.form.pl v)) := Z.Weil.nonempty _ _
  obtain ⟨τ, q⟩ : ∃ τ : GQ, ∀ x, e.b (i (τ x)) = W.i x := Z.Schmidt.exists_aut (e.b.toRingHom.comp i) W.i
  have τG : τ ∈ π.G := fun x => i.injective (e.b.injective ((q x).trans ((W.isOver ⟨x, U.tw.le x.2⟩).trans
    (((congrArg e.b (ov x)).trans (e.comm _)).trans (congrArg _ (o x))).symm)))
  choose u dg eq im using r
  replace s := fun w => s (u w) (τ * W.θ w * τ⁻¹) (τ.surjective.forall.2 fun x => e.b.injective (by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply, q, im w, q]; exact W.img w x))
  have τD : τ ∈ v.D := QPlace.mem_D.2 (eq_inv_smul_iff.1 (Z.Schmidt.eq_of_le U.form.isOpen fun g m =>
    closure_minimal (Set.range_subset_iff.2 fun w => QPlace.mem_D.2 (eq_inv_smul_iff.2 (by simpa only [mul_smul] using QPlace.mem_D.1 (s w).1)))
      (QPlace.isClosed_D _) (W.dense g m)))
  have l := inf_le_inf_left v.D bc.le
  refine ⟨fun j => ⟨(c j).cont.mono l, (c j).one, fun a x b y => (c j).mul a (l x) b (l y), by simp⟩, T, W.i, σ, k, W.isOver, d.1, fun w g m => ?_⟩
  obtain rfl := W.eq_θ m
  have nr : LocalCorrespondence.LF.nrm U.form.x w = LocalCorrespondence.LF.nrm π.x (u w) := by
    rw [LocalCorrespondence.LF.nrm, LocalCorrespondence.LF.nrm, dg, Int.cast_mul, Int.cast_natCast, mul_assoc, Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow, ← DiagonalParameters.q_pow (π₁ := U.form) U.tw.le]
  rw [nr, eq]
  refine ⟨(W.mem w).1, (s w).2.trans (congrArg _ (funext fun j => ?_))⟩
  have a : τ ∈ v.D ⊓ π.G := ⟨τD, τG⟩
  rw [(c _).mul _ (mul_mem a (l (W.mem w))) _ (inv_mem a), (c _).mul _ a _ (l (W.mem w)), mul_right_comm, ← (c _).mul _ a _ (inv_mem a),
    mul_inv_cancel, (c _).one, one_mul]

end ArtinSoluble.L.Fam.LimitFormBaseChange
