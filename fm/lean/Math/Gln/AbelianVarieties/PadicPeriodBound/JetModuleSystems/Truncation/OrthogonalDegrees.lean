import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.ScaledForms
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.TriangularMorphisms

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gr PeriodBoundConeSystems.GB
namespace Ct
variable {A : Arith} {dg : Degree A} {C r h : ℝ} {ι κ κ' ν : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype ν] {X Y : Obj A κ}
def Ort (D : ι → ℕ) (Q : Form ι) : Prop := ∀ c x, Q x = Q (pv (D · = c) x) + Q (pv (D · ≠ c) x)
def IsDegreeCompatibleMatrix {R : Type} [_root_.Zero R] (e : κ → ℕ) (D : ι → ℕ) (a : Matrix κ ι R) : Prop := ∀ k i, a k i ≠ 0 → e k = D i
variable {e : κ → ℕ} {e' : κ' → ℕ}
omit [Fintype κ] in
theorem IsDegreeCompatibleMatrix.pv {D : ι → ℕ} {a : Matrix κ ι ℝ} (k : IsDegreeCompatibleMatrix e D a) (E : ℕ → Prop) (x) : a *ᵥ pv (fun i => E (D i)) x = pv (fun i => E (e i)) (a *ᵥ x) :=
  mulVec_coordProj (fun u v => by by_cases z : a u v = 0; exacts [by simp [z], by rw [k u v z]]) x
theorem IsDegreeCompatibleMatrix.ort {D : ι → ℕ} {a : Matrix κ ι ℝ} (k : IsDegreeCompatibleMatrix e D a) : Ort D (normSqForm a) := fun c x => by
  rw [normSqForm_apply, normSqForm_apply, normSqForm_apply, k.pv (· = c), k.pv (· ≠ c)]; exact euclidean_eq_proj_add_proj _ _
omit [Fintype ι] [Fintype κ'] in
theorem IsDegreeCompatibleMatrix.mul {D : ι → ℕ} {a : Matrix κ ι ℝ} {t : Matrix κ' κ ℝ} (k' : IsDegreeCompatibleMatrix e' e t) (k : IsDegreeCompatibleMatrix e D a) : IsDegreeCompatibleMatrix e' D (t * a) := fun u v n =>
  let ⟨w, _, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  (k' u w (left_ne_zero_of_mul z)).trans (k w v (right_ne_zero_of_mul z))
omit [Fintype ι] [Fintype κ] in
theorem IsDegreeCompatibleMatrix.real {P : Type} {D : ι → ℕ} {t : P → Matrix κ ι ℂ} (k : ∀ p, IsDegreeCompatibleMatrix e D (t p)) : IsDegreeCompatibleMatrix (fun x => e x.1) (fun x => D x.1) (realMatrixOfComplexFamily t) :=
  fun u v n => k u.2.1 _ _ fun z => n (by simp [realMatrixOfComplexFamily, z, realOrImaginaryPart])
omit [Fintype ι] in
theorem Ort.add {D : ι → ℕ} {Q q : Form ι} (o : Ort D Q) (o' : Ort D q) (z : ℝ) : Ort D (Q + z • q) := fun c x => by
  simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul]; rw [o c x, o' c x]; ring
def IsGradedObject (e : κ → ℕ) (X : Obj A κ) (D : X.ι → ℕ) : Prop := Ort D X.Q ∧ IsDegreeCompatibleMatrix e D X.a
abbrev twO (s : ℕ → GG Name) (X : Obj A κ) (D : X.ι → ℕ) : Obj A κ := X.on (grS (W := A.toLeveledPartitionPartyModel) D (fun a => s (D a)) X.S)
variable {D : X.ι → ℕ} {D' : Y.ι → ℕ} {s : ℕ → GG Name}
theorem len_tw (dg : Degree A) : ∃ C : ℝ, ∀ {κ : Type} [Fintype κ] {e : κ → ℕ} {X : Obj A κ} {D} (s r), X.IsAdmissibleObject → IsGradedObject e X D →
    |(twO s X D).len dg r - (twO 1 X D).len dg r| ≤ C * mu X.n := by
  obtain ⟨C, -, -, H⟩ := blkGoal dg
  refine ⟨2 * C, fun {κ _ e X D} s r o g => ?_⟩
  have a := H D (fun a => s (D a)) _ _ o.word o.pos (fun _ _ => congrArg s) g.1
  have c := H D (fun a => s (D a)) _ _ o.word (posDef_add_smul_normSqForm o.pos (Real.exp_pos (2 * r)).le X.a) (fun _ _ => congrArg s) (g.1.add g.2.ort _)
  have k : ∀ {x y u v m : ℝ}, |x - u| ≤ C * m → |y - v| ≤ C * m → |y - x - (v - u)| ≤ 2 * C * m := fun a c => by
    rw [abs_le] at *
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  exact k a c
theorem IsGradedObject.map (g : IsGradedObject e X D) {t : Matrix κ' κ ℝ} (k : IsDegreeCompatibleMatrix e' e t) : IsGradedObject e' (X.map t) D :=
  ⟨by have := g.1.add (k.mul g.2).ort 1; rwa [one_smul] at this, k.mul g.2⟩
omit [Fintype κ] in
theorem IsGradedObject.add (g : IsGradedObject e X D) (g' : IsGradedObject e Y D') : IsGradedObject e (X.add Y) (Sum.elim D D') := ⟨fun c (x : X.ι ⊕ Y.ι → ℝ) => by
  have a := g.1 c fun i => x (.inl i)
  have a' := g'.1 c fun i => x (.inr i)
  change 2 * (X.Q _ + Y.Q _) = 2 * (X.Q (pv (D · = c) fun i => x (.inl i)) + Y.Q (pv (D' · = c) fun i => x (.inr i))) +
    2 * (X.Q (pv (D · ≠ c) fun i => x (.inl i)) + Y.Q (pv (D' · ≠ c) fun i => x (.inr i)))
  exact (congrArg (2 * ·) (congrArg₂ (· + ·) a a')).trans (by ring), fun k i => by
    cases i with | inl i => exact g.2 k i | inr i => exact g'.2 k i⟩
theorem IsGradedObject.cut (g : IsGradedObject e X D) (K d) : IsGradedObject e (truncatedObject r K d X) fun p => D p.1 := ⟨fun c (x : X.ι × Fin K → ℝ) => by
  erw [cut_Q, cut_Q, cut_Q]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => g.1.add (IsDegreeCompatibleMatrix.ort (e := e) fun k i n => g.2 k i fun z => n (by simp [z])) _ c _,
  fun k i n => g.2 k i.1 fun z => n (by simp [truncatedObject, z])⟩
theorem isGradedObject_reduction {L P : Type} [Field L] [NumberField L] [Fintype P] (σ : P → L →+* ℂ) (S : A.M.Sub (ι × B L)) (d : ι → ℕ) :
    IsGradedObject (fun x => d x.1) (redL σ S) fun x => d x.1 :=
  have k : ∀ {P : Type} (σ : P → L →+* ℂ), IsDegreeCompatibleMatrix (fun x => d x.1) (fun x => d x.1) (embM σ ι) := fun σ u v n =>
    congrArg d (by_contra fun z => n (if_neg z))
  ⟨(k _).ort, k _⟩
theorem gr_oplus (d : ι → ℕ) (d' : κ → ℕ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    grS (W := A.toLeveledPartitionPartyModel) (Sum.elim d d') (fun a => s (Sum.elim d d' a)) (S.oplus S') =
      (grS (W := A.toLeveledPartitionPartyModel) d (fun a => s (d a)) S).oplus (grS (W := A.toLeveledPartitionPartyModel) d' (fun a => s (d' a)) S') := by
  refine ValLat.eq_of_le_of_val_le (L := A.M.Sub _) (fun x hx => ?_) (le_of_eq ?_)
  · have a := comp_mem_graded (S' := S) (fun _ _ => congrArg s) Sum.inl (fun _ h => (Sub.mem_oplus.1 h).1) hx
    have c := comp_mem_graded (S' := S') (fun _ _ => congrArg s) Sum.inr (fun _ h => (Sub.mem_oplus.1 h).2) hx
    exact Sub.mem_oplus.2 ⟨a, c⟩
  · exact (length_oplus _ _).trans ((congrArg₂ (· + ·) (length_gradedSubobject fun _ _ => congrArg s) (length_gradedSubobject fun _ _ => congrArg s)).trans
      ((length_gradedSubobject fun _ _ => congrArg s).trans (length_oplus _ _)).symm)
theorem gr_pi (d : ι → ℕ) (S : ν → A.M.Sub ι) : grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) (fun p => s (d p.1)) (Sub.pi S) =
    Sub.pi fun q => grS (W := A.toLeveledPartitionPartyModel) d (fun a => s (d a)) (S q) := by
  refine ValLat.eq_of_le_of_val_le (L := A.M.Sub _) (fun x hx => ?_) (le_of_eq ?_)
  · have a := fun q => comp_mem_graded (S' := S q) (fun _ _ => congrArg s) (fun a => (a, q)) (fun _ h => Sub.mem_pi.1 h q) hx
    exact Sub.mem_pi.2 a
  · exact (length_pi₂ _).trans ((Finset.sum_congr rfl fun _ _ => length_gradedSubobject fun _ _ => congrArg s).trans ((length_gradedSubobject fun _ _ => congrArg s).trans (length_pi₂ _)).symm)
omit [Fintype κ] in
theorem tw_add : (twO s X D).add (twO s Y D') = twO s (X.add Y) (Sum.elim D D') :=
  congrArg (Obj.mk (X.ι ⊕ Y.ι) · _ _) (gr_oplus D D' X.S Y.S).symm
theorem tw_cut (K d) : truncatedObject r K d (twO s X D) = twO s (truncatedObject r K d X) fun p => D p.1 :=
  congrArg (Obj.mk (X.ι × Fin K) · _ _) (gr_pi D fun _ : Fin K => X.S).symm
variable {K K' : ℕ} {d : κ → ℕ}
theorem truncatedObject_rename (g) : truncatedObject r K d (X.ren g) = (truncatedObject r K d X).ren g := congrArg (Obj.mk (X.ι × Fin K) · _ _) (Hom.app_pi _ _).symm
omit [Fintype ι] in
theorem Ort.sum {D : ι → ℕ} {Q : Form ι} (o : Ort D Q) (p : ∀ x, 0 ≤ Q x) (x) (K : ℕ) : ∑ q : Fin K, Q (pv (D · = q) x) ≤ Q x := by
  suffices ∀ K, ∑ q ∈ Finset.range K, Q (pv (D · = q) x) + Q (pv (K ≤ D ·) x) = Q x by
    rw [← this K, Finset.sum_range]; exact le_add_of_nonneg_right (p _)
  intro K
  induction K with
  | zero => rw [Finset.sum_range_zero, zero_add]; exact congrArg Q (funext fun a => if_pos (Nat.zero_le _))
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, o K (pv (K ≤ D ·) x), add_assoc]
    congr 3 <;> funext a <;> unfold pv <;> split_ifs <;> first | rfl | omega
theorem gr_mor (o : X.IsAdmissibleObject) (g : IsGradedObject d X D) (l : ∀ k, d k < K) (s : ∀ q, X.S.map (prj (D · = q)) ≤ X.S) : Obj.Mor r 0 X (truncatedObject r K d X) :=
  tri_mor (Q := X.Q) (a := X.a) (fun a c => ⟨fun l => by_contra fun n => l.ne (g.2 a c n),
    by split_ifs with e; exacts [rfl, by_contra fun n => e (g.2 a c n)]⟩) l s fun x => ⟨o.pos.nonneg x, g.1.sum o.pos.nonneg x K⟩
theorem cut_less (o : X.IsAdmissibleObject) (l : ∀ k, d k < K) (l' : K ≤ K') : Obj.Mor r 0 (truncatedObject r K' d X) (truncatedObject r K d X) := by
  let f : X.ι × Fin K → X.ι × Fin K' := fun p => (p.1, p.2.castLE l')
  refine mor_of (sel ℚ f) (fun y hy => ?_) (fun x => x ∘ f) (selectionMatrix_mulVec f) fun x : X.ι × Fin K' → ℝ => ?_
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selection_iff.1 hy
    exact Sub.mem_pi.2 fun q => Sub.mem_pi.1 hx (q.castLE l')
  have n := fun q : Fin K' => (augmentedForm_posDef (r := r) (d := d) o q).nonneg fun i => x (i, q)
  erw [cut_Q, cut_Q, cut_a, cut_a]
  rw [mul_zero, Real.exp_zero, one_mul]
  refine ⟨((Finset.sum_map Finset.univ (Fin.castLEEmb l') fun q => cQ r d X q fun i => x (i, q)).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => n q)), ?_⟩
  rw [sub_eq_zero.2 (funext fun k => ?_), map_zero, mul_zero]
  · exact Finset.sum_nonneg fun q _ => n q
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single ⟨_, (l k).trans_le l'⟩ (fun q _ n => by exact if_neg fun c => n (Fin.ext c.symm)) (by simp),
    Finset.sum_eq_single ⟨_, l k⟩ (fun q _ n => by exact if_neg fun c => n (Fin.ext c.symm)) (by simp)]
  rfl
omit [Fintype κ] in
theorem coordRestrict_apply_congr {E : κ → Prop} {u v : κ → ℝ} {a} (h : E a → u a = v a) : pv E u a = pv E v a := by
  by_cases z : E a <;> simp [pv, z, h]
theorem coordRestrict_mulVec_triangular {t t₀ : Matrix κ' κ ℝ} (k : Tri e' d t t₀) (q : ℕ) (v) : pv (e' · < q) (t *ᵥ v) = pv (e' · < q) (t *ᵥ pv (d · < q) v) ∧
    t₀ *ᵥ pv (d · = q) v = pv (e' · = q) (t *ᵥ pv (d · = q) v) ∧
    pv (e' · = q) (t *ᵥ v) - pv (e' · = q) (t *ᵥ pv (d · = q) v) = pv (e' · = q) (t *ᵥ pv (d · < q) v) := by
  refine ⟨funext fun a => ?_, funext fun a => ?_, funext fun a => ?_⟩
  · refine coordRestrict_apply_congr fun l => Finset.sum_congr rfl fun c _ => ?_
    by_cases z : d c < q
    · simp [pv, z]
    · simp [(k a c).1 (by omega)]
  · by_cases l : e' a = q
    · rw [pv, if_pos l]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases z : d c = q <;> simp [pv, z, (k a c).2, l]
    · rw [pv, if_neg l]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases z : d c = q <;> simp [pv, z, (k a c).2, l]
  · rw [coordRestrict_sub, ← mulVec_sub]
    refine coordRestrict_apply_congr fun l => Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (d c) q with z | z | z
    · simp [pv, z, z.ne]
    · simp [pv, z]
    · simp [(k a c).1 (by omega)]
theorem cut_map (o : X.IsAdmissibleObject) (h0 : 0 ≤ h) {t t₀ : Matrix κ' κ ℝ} (k : Tri e' d t t₀) (bd : HeightLimitLattices.Bd h t) :
    Obj.Mor r (h + 1) ((truncatedObject r K d X).map t₀) (truncatedObject r K e' (X.map t)) := by
  refine mor_of (sel ℚ id) (fun y hy => by obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selection_iff.1 hy; exact hx) id (selectionMatrix_mulVec id)
    fun x : X.ι × Fin K → ℝ => ?_
  have E := exp_succ h
  have E' := one_le_exp₂ h0
  have z := (Real.exp_pos (2 * r)).le
  have m : ∀ {y : ℝ}, y ≤ Real.exp (2 * (h + 1)) * (truncatedObject r K d X).Q x → y ≤ Real.exp (2 * (h + 1)) * ((truncatedObject r K d X).map t₀).Q x := fun a =>
    a.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (euclideanForm_nonneg _)) (Real.exp_pos _).le)
  refine ⟨m ?_, m ?_⟩
  · erw [cut_Q (X := X.map t), cut_Q]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    erw [augmentedForm_apply (X := X.map t), map_Q, map_a]
    rw [augmentedForm_apply, (coordRestrict_mulVec_triangular k q _).1]
    have a := (bd _).trans (mul_le_mul_of_nonneg_left (o.le fun i => x (i, q)) (Real.exp_pos _).le)
    have c := mul_le_mul_of_nonneg_left ((euclideanForm_coordProj_le (e' · < q) _).trans (bd (pv (d · < q) (X.a *ᵥ fun i => x (i, q))))) z
    have n := o.pos.nonneg fun i => x (i, q)
    have n' := mul_nonneg z (euclideanForm_nonneg (pv (d · < q) (X.a *ᵥ fun i => x (i, q))))
    refine (add_le_add (add_le_add le_rfl a) c).trans (show X.Q (fun i => x (i, q)) + _ + _ ≤ _ from ?_)
    nlinarith [mul_le_mul_of_nonneg_right E n, mul_le_mul_of_nonneg_right E n', mul_le_mul_of_nonneg_right E' n, mul_nonneg (zero_le_one.trans E') n']
  · erw [map_a, cut_a (X := X.map t), cut_a, cut_Q]
    rw [form_sub_comm, mulVec_sum, ← Finset.sum_sub_distrib, Finset.sum_congr (g := fun q : Fin K => pv (e' · = q) (t *ᵥ pv (d · < q)
      (X.a *ᵥ fun i => x (i, q)))) rfl fun q _ => ?_, euclidean_sum_coordRestrict_blocks, Finset.mul_sum, Finset.mul_sum]
    swap
    · erw [map_a]; rw [(coordRestrict_mulVec_triangular k q _).2.1]; exact (coordRestrict_mulVec_triangular k q _).2.2
    refine Finset.sum_le_sum fun q _ => ?_
    rw [augmentedForm_apply]
    have c := mul_le_mul_of_nonneg_left ((euclideanForm_coordProj_le (e' · = q) _).trans (bd (pv (d · < q) (X.a *ᵥ fun i => x (i, q))))) z
    have n := mul_nonneg (Real.exp_pos (2 * (h + 1))).le (o.pos.nonneg fun i => x (i, q))
    have n' := mul_nonneg z (euclideanForm_nonneg (pv (d · < q) (X.a *ᵥ fun i => x (i, q))))
    nlinarith [mul_le_mul_of_nonneg_right E n', mul_nonneg (zero_le_one.trans E') n']
end Ct

end JetModuleSystems
