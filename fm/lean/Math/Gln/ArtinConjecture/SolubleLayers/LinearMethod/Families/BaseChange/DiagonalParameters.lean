import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.ToralExactness
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters
open Polynomial Z Z.Form.FC ArtinGaloisProofs.F8T_tower
open IntermediateField (fixedField)
open LocalCorrespondence (WD)
open LocalCorrespondence.LF (deg)
variable {G H N : Subgroup GQ}

theorem reach_inf (r : Purity₂.Reach G N) (a : N ≤ H) (b : H ≤ G) : Purity₂.Reach H N := by
  have : Purity₂.Reach (G ⊓ H) (N ⊓ H) := by
    clear a
    induction r with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail ⟨inf_le_inf_right _ s.1,
        le_inf ((Subgroup.commutator_mono inf_le_left inf_le_left).trans s.2) ((Subgroup.commutator_le_self _).trans inf_le_right)⟩
  rwa [inf_eq_right.2 b, inf_eq_left.2 a] at this

theorem cycExt (o : IsOpen (H : Set GQ)) (le : H ≤ G) (n : ∀ g ∈ G, ∀ h ∈ H, g⁻¹ * h * g ∈ H) {σ} (m : σ ∈ G) (gen : ∀ g ∈ G, ∃ k : ℤ, ∃ h ∈ H, σ ^ k * h = g) :
    ∃ e, ArtinGalois.Data.CycExt e (fixedField G) (fixedField H) := by
  obtain ⟨N, N0, pw⟩ := Weil.exists_pow_mem ⟨H, o⟩
  obtain ⟨A, _, rfl⟩ := ArtinSoluble.C.Zeta.exists_field (Subgroup.isOpen_mono le o)
  obtain ⟨E, hE, rfl⟩ := ArtinSoluble.C.Zeta.exists_field o
  have ff : ∀ A : IntermediateField ℚ Qb, fixedField (ArtinSoluble.C.Zeta.grp A) = A := fun A => InfiniteGalois.fixedField_fixingSubgroup A
  have l := IntermediateField.fixedField_antitone le
  simp only [ff] at l ⊢
  obtain ⟨e, d⟩ := IntermediateField.finrank_dvd_of_le_right l
  refine ⟨e, l, hE.2, d.trans (mul_comm _ _), fun g a x b => (ff E).le fun h => g.symm_apply_eq.1 (n g a h h.2 ⟨x, b⟩), σ, m, fun g a => ?_⟩
  obtain ⟨k, h, b, rfl⟩ := gen g a
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (b := N) (by omega))
  rw [← Int.emod_add_mul_ediv k N, zpow_add, hj, zpow_mul, zpow_natCast, zpow_natCast, mul_assoc]
  exact ⟨j, fun x i => congrArg (σ ^ j) ((ArtinSoluble.C.Zeta.grp E).mul_mem ((ArtinSoluble.C.Zeta.grp E).zpow_mem (pw σ) _) b ⟨x, i⟩)⟩

theorem reach_step (o : IsOpen (H : Set GQ)) (le : H ≤ G) (c : ⁅G, G⁆ ≤ H) : ArtinGalois.Fam.Reach (fixedField G) (fixedField H) := by
  induction h : H.index using Nat.strong_induction_on generalizing H with | _ i ih
  obtain rfl | lt := le.eq_or_lt
  · exact .refl
  obtain ⟨σ, a, b⟩ := SetLike.exists_of_lt lt
  have := H.quotient_finite_of_isOpen o
  have := H.finiteIndex_of_finite_quotient
  have l : .zpowers σ ⊔ H ≤ G := sup_le (Subgroup.zpowers_le.2 a) le
  have n : ∀ g ∈ G, ∀ h ∈ H, g⁻¹ * h * g ∈ H := fun g a h b => by
    simpa [commutatorElement_def] using H.mul_mem (c (Subgroup.commutator_mem_commutator (inv_mem a) (le b))) b
  refine (ih _ (h ▸ Subgroup.index_strictAnti (right_lt_sup.2 (mt Subgroup.zpowers_le.1 b))) (Subgroup.isOpen_mono le_sup_right o) l (c.trans le_sup_right) rfl).tail
    (cycExt o le_sup_right (fun g m => n g (l m)) (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ)) fun g m => ?_)
  obtain ⟨_, ⟨k, rfl⟩, e⟩ := (Subgroup.coe_mul_of_left_le_normalizer_right (.zpowers σ) H (Subgroup.zpowers_le.2 (Subgroup.mem_normalizer_iff''.2 fun h =>
    ⟨n σ a h, fun k => by simpa [mul_assoc] using n _ (inv_mem a) _ k⟩))).le m
  exact ⟨k, e⟩

theorem tower {A E : IntermediateField ℚ Qb} [NumberField A] [NumberField E] (r : Purity₂.Reach A.fixingSubgroup E.fixingSubgroup) : PrimeDegreeTower A E := by
  have : ∀ {G H : Subgroup GQ}, Purity₂.Reach G H → IsOpen (H : Set GQ) → ArtinGalois.Fam.Reach (fixedField G) (fixedField H) := fun r o => by
    induction r with
    | refl => exact .refl
    | tail _ s ih => exact Relation.ReflTransGen.trans (ih (Subgroup.isOpen_mono s.1 o)) (reach_step o s.1 s.2)
  exact (reach_tower (by simpa only [InfiniteGalois.fixedField_fixingSubgroup] using this r E.fixingSubgroup_isOpen)).1

variable {x y : LocalCorrespondence.LF} {n f : ℕ} {V : WD x n}

theorem exists_im (e : LocalCorrespondence.Ext x y) (q : y.q = x.q ^ f) (f0 : 0 < f) (w : y.W) : ∃ u, e.Im w u ∧ deg u = f * deg w := by
  obtain ⟨_, _, _, ha, -⟩ := llc.2.2.1
  obtain ⟨w, m⟩ := w
  induction m using Subgroup.closure_induction with
  | one => exact ⟨1, fun _ => rfl, (mul_zero _).symm⟩
  | mul a b _ _ h k =>
    obtain ⟨u, h, d⟩ := h
    obtain ⟨v, k, d'⟩ := k
    exact ⟨u * v, fun z => (h _).trans (congrArg a.1 (k z)), (congrArg₂ (· + ·) d d').trans (mul_add _ _ _).symm⟩
  | inv a _ h =>
    obtain ⟨u, h, d⟩ := h
    exact ⟨u⁻¹, fun z => a.1.eq_symm_apply.2 ((h _).symm.trans (congrArg e.b (u.1.1.apply_symm_apply z))), (congrArg Neg.neg d).trans (mul_neg _ _).symm⟩
  | mem g m =>
    obtain ⟨u, h⟩ := im_ex ha e q f0 ⟨g, Subgroup.subset_closure m⟩
    obtain ⟨φ, -, hφ⟩ := exists_weil_arithmeticFrobenius ha x
    refine ⟨u, h, (neg_add_eq_zero.1 (deg_inj hφ (-f + deg u) fun k k0 ζ (z : ζ ^ x.q ^ k = ζ) => ?_)).symm.trans (by simp [deg, m.1])⟩
    have pw : ∀ j : ℕ, (φ ^ j) ζ = ζ ^ x.q ^ j := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hφ ζ k k0 z, ← pow_mul, ← pow_succ']
    rw [zpow_add, AlgEquiv.mul_apply, ← w_act hφ u k k0 ζ z, zpow_neg, zpow_natCast]
    refine (φ ^ f).symm_apply_eq.2 (e.b.injective ((h ζ).trans ((m.2 _ k k0 ?_).trans (by rw [pw, map_pow, q]))))
    rw [← map_pow, q, pow_right_comm, pow_iter z]

def Diag (V : WD x n) : Prop := V.N = 0 ∧ ∀ u, (V.ρ u).IsDiag

open Classical in
def unramifiedIndices (V : WD x n) : Finset (Fin n) := {i | ∀ u, deg u = 0 → V.ρ u i i = 1}
theorem mem_unrs_iff_diag_eq_one {i} : i ∈ unramifiedIndices V ↔ ∀ u, deg u = 0 → V.ρ u i i = 1 := by simp only [unramifiedIndices, Finset.mem_filter, Finset.mem_univ, true_and]

def Res (e : LocalCorrespondence.Ext x y) (f : ℕ) (V : WD x n) (U : WD y n) : Prop := Diag U ∧ ∀ w, ∃ u, deg u = f * deg w ∧ U.ρ w = V.ρ u ∧ e.Im w u

theorem Res.subset {e} {U : WD y n} (h : Res e f V U) : unramifiedIndices V ⊆ unramifiedIndices U := fun _ m => mem_unrs_iff_diag_eq_one.2 fun w z =>
  (h.2 w).elim fun u k => k.2.1 ▸ mem_unrs_iff_diag_eq_one.1 m u (by rw [k.1, z, mul_zero])

namespace Diag
variable (d : Diag V)
include d

theorem res {e : LocalCorrespondence.Ext x y} (q : y.q = x.q ^ f) (f0 : 0 < f) {U} (h : V.IsRes e U) : ∃ T, U.Iso T ∧ Res e f V T := by
  obtain ⟨X, N, h⟩ := h
  choose j im dg using exists_im e q f0
  have k : ∀ w, V.ρ (j w) = X⁻¹.val * (U.ρ w * X.val) := fun w => by rw [h _ _ (im w), Units.inv_mul_cancel_left]
  let ρ : y.W →* LocalCorrespondence.Mat n := ⟨⟨fun w => V.ρ (j w), by simp only [k, map_one, one_mul, Units.inv_mul]⟩,
    fun _ _ => by simp only [k, map_mul, mul_assoc, Units.mul_inv_cancel_left]⟩
  refine ⟨⟨ρ, 0, show IsOpen {w | V.ρ (j w) = 1} from ?_, .zero, by simp, fun _ => V.ss _⟩, iso_symm ⟨X, N.trans (congrArg _ d.1), fun w => h _ _ (im w)⟩,
    ⟨rfl, fun _ => d.2 _⟩, fun w => ⟨_, dg w, rfl, im w⟩⟩
  simpa only [k, Units.inv_mul_eq_iff_eq_mul, mul_one, X.isUnit.mul_eq_right] using U.smooth

theorem mulVec (u z i) : (V.ρ u).mulVec z i = V.ρ u i i * z i := by
  nth_rw 1 [← (d.2 u).diagonal_diag, Matrix.mulVec_diagonal]; rfl

def char (i : Fin n) : x.W →* ℂ := ⟨⟨(V.ρ · i i), by simp⟩, fun a b => by dsimp only; rw [map_mul]; exact d.mulVec a (V.ρ b · i) i⟩

theorem isSum {U} (h : V.Iso U) : ∃ T : Fin n → WD x 1, WD.IsSum T 0 U := by
  obtain ⟨X, N, h⟩ := h
  rw [d.1, mul_zero, Units.mul_left_eq_zero] at N
  let ρ (i) : x.W →* LocalCorrespondence.Mat 1 := (algebraMap ℂ _).toMonoidHom.comp (d.char i)
  have e : ∀ i u, ρ i u = V.ρ u i i • 1 := fun i u => by
    ext a b; obtain rfl := Subsingleton.elim a b
    simp [ρ, Matrix.algebraMap_matrix_apply]; rfl
  refine ⟨fun i => ⟨ρ i, 0, Subgroup.isOpen_mono (H₁ := V.ρ.ker) (H₂ := (ρ i).ker) (fun u (k : V.ρ u = 1) => by simp [e, k]) V.smooth, .zero, by simp,
    fun u => ?_⟩, by simp, fun i => .of fun a _ => X.val a i, top_unique fun z _ => ?_, fun i => ⟨by simp [N], fun u => ?_⟩⟩
  · rw [e, ← Matrix.toLin'_apply', map_smul, Matrix.toLin'_one]; exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id
  · obtain ⟨z, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit z
    rw [Matrix.mulVec_eq_sum]
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨fun _ => z i, by ext; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
  · ext a b
    refine (congrFun₂ (h u) a i).trans ?_
    rw [← (d.2 u).diagonal_diag]; simp [e, LocalCorrespondence.LF.nrm, mul_comm]

theorem det (Φ) (t : ℂ) : LinearMap.det (1 - t • frob V Φ) = ∏ i ∈ unramifiedIndices V, (1 - t * V.ρ Φ i i) := by
  have mem : ∀ z, z ∈ V.inertiaInvariantsKerMonodromy ↔ ∀ i ∉ unramifiedIndices V, z i = 0 := fun z => by
    rw [mem_inertiaInvariants_ker_monodromy₂, d.1, Matrix.zero_mulVec, and_iff_left rfl]
    simp only [funext_iff, d.mulVec, mem_unrs_iff_diag_eq_one, mul_left_eq_self₀]; grind
  let e : V.inertiaInvariantsKerMonodromy ≃ₗ[ℂ] (unramifiedIndices V → ℂ) := .ofBijective (LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ V.inertiaInvariantsKerMonodromy.subtype)
    ⟨(injective_iff_map_eq_zero _).2 fun z h => Subtype.ext (funext fun i => if m : i ∈ unramifiedIndices V then congrFun h ⟨i, m⟩ else (mem _).1 z.2 i m),
      fun z => ⟨⟨fun i => if m : i ∈ unramifiedIndices V then z ⟨i, m⟩ else 0, (mem _).2 fun _ m => dif_neg m⟩, funext fun i => dif_pos i.2⟩⟩
  rw [← LinearMap.det_conj _ e, ← Finset.prod_coe_sort, ← Matrix.det_diagonal, ← LinearMap.det_toLin']
  refine congrArg _ (LinearMap.ext (e.surjective.forall.2 fun z => funext fun i => ?_))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  change z.1 i - t * (V.ρ Φ).mulVec z.1 i = _ * z.1 i
  rw [d.mulVec]; ring

theorem pow {i} (m : i ∈ unramifiedIndices V) {u Φ} (h : deg u = f * deg Φ) : V.ρ u i i = V.ρ Φ i i ^ f := by
  have : d.char i (u * Φ ^ (-f : ℤ)) = 1 := mem_unrs_iff_diag_eq_one.1 m _ (by rw [Weil.deg_mul, Weil.deg_zpow, h]; ring)
  change d.char i u = d.char i Φ ^ f
  rw [← one_mul (_ ^ f), ← this, ← map_pow, ← map_mul]; congr 1; group

theorem twist (most : n < 2 * (unramifiedIndices V).card) {U u} {ζ : ℂ} (h : V.Iso U) (z : deg u = 0) (e : U.ρ u = ζ • V.ρ u) : ζ = 1 := by
  classical
  obtain ⟨X, -, h⟩ := h
  have : (ζ • V.ρ u - 1) * X.val = X.val * (V.ρ u - 1) := by simp only [sub_mul, mul_sub, ← e, h, one_mul, mul_one]
  apply_fun Matrix.rank at this
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units X), Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units X),
    ← (d.2 u).diagonal_diag, ← Matrix.diagonal_smul, ← Matrix.diagonal_one] at this
  simp only [Matrix.diagonal_sub, Matrix.rank_diagonal, Fintype.card_subtype] at this
  by_contra ne
  have : (unramifiedIndices V).card ≤ (unramifiedIndices V)ᶜ.card := (le_of_le_of_eq (Finset.card_le_card fun i m => by simp [mem_unrs_iff_diag_eq_one.1 m u z, sub_eq_zero, ne]) this).trans
    (Finset.card_le_card fun i k => Finset.mem_compl.2 fun m => ((@Finset.mem_filter _ _ (_) _ _).1 k).2 (sub_eq_zero.2 (mem_unrs_iff_diag_eq_one.1 m u z)))
  rw [Finset.card_compl, Fintype.card_fin] at this; omega

end Diag

theorem roots_ofRoots {a : Multiset ℂ} (h : 0 ∉ a) : (ofRoots a).roots.map (·⁻¹) = a := by
  induction a using Multiset.induction with
  | empty => simp [ofRoots]
  | cons z a ih =>
    rw [Multiset.mem_cons, not_or] at h
    rw [ofRoots_cons, roots_mul (ofRoots_cons z a ▸ ofRoots_ne_zero _), ← neg_sub, roots_neg, ← C_1, roots_C_mul_X_sub_C _ (Ne.symm h.1)]
    simp [ih h.2]

theorem scale_eq {q : ℕ} (l : 1 < q) {a b : Multiset ℂ} (ha : ‖a.prod‖ = 1) (hb : ‖b.prod‖ = 1) {s t : ℝ}
    (h : ofRoots (a.map ((q : ℂ) ^ (-s : ℂ) * ·)) = ofRoots (b.map ((q : ℂ) ^ (-t : ℂ) * ·))) (pos : a.card ≠ 0) : a.card = b.card ∧ s = t := by
  have q0 : 0 < q := by omega
  have nz : ∀ {a : Multiset ℂ} (s : ℂ), ‖a.prod‖ = 1 → 0 ∉ a.map ((q : ℂ) ^ s * ·) := fun s h m => by
    rw [Multiset.prod_eq_zero (by simpa [q0.ne'] using m)] at h; simp at h
  have e := roots_ofRoots (nz (-t) hb)
  rw [← h, roots_ofRoots (nz _ ha)] at e
  have c : a.card = b.card := by simpa using congrArg Multiset.card e
  apply_fun (‖·.prod‖) at e
  have k : ∀ (z : ℂ) (a : Multiset ℂ), (a.map (HMul.hMul z)).prod = z ^ a.card * a.prod := fun z a => (Multiset.prod_map_mul (g := id)).trans (by simp)
  simp only [k, norm_mul, ha, hb, mul_one, norm_pow, ← c] at e
  rw [pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) pos, Complex.norm_natCast_cpow_of_pos q0, Complex.norm_natCast_cpow_of_pos q0] at e
  exact ⟨c, neg_injective ((Real.strictMono_rpow_of_base_gt_one (Nat.one_lt_cast.2 l)).injective e)⟩

theorem rootsPow {k : Type} [Field k] (ι : ℂ →+* k) (f0 : f ≠ 0) {a b : Multiset ℂ} (h : a.map (· ^ f) = b) :
    RootsPow f ((ofRoots a).map ι) ((ofRoots b).map ι) := fun l _ j c e => by
  have m : ∀ a, ((ofRoots a).map ι).map j = ofRoots (a.map (j.comp ι)) := by simp [ofRoots, Polynomial.map_multiset_prod]
  rw [m] at e ⊢
  rw [← ofRoots_pow_congr e f0, ← h]; simp

end ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters
