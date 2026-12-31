import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.TranslationCohomology
noncomputable section
namespace ArtinAllFields.Cx.AffTr
open ArtinSoluble.Z.K
variable {Q D X I H : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [AddCommGroup D] [TopologicalSpace D]
  [IsTopologicalAddGroup D] [TopologicalSpace X] {n : ℕ} [Group H] [DistribMulAction H Q] [TopologicalSpace H]
  [IsTopologicalGroup H] [ContinuousSMul H Q]

def tot (B : List H → List Q → D) : List (Q × H) → D
  | [] => 0
  | v :: s => B [v.2] (v.1 :: s.map Prod.fst) - tot (fun a => B (v.2 :: a)) s

section
variable (B B' : List H → List Q → D) (s : List (Q × H))
theorem tot_sub : tot (fun a b => B a b - B' a b) s = tot B s - tot B' s := by
  induction s generalizing B B' <;> simp only [tot, *] <;> abel

theorem tot_zero (h : ∀ x a b, x :: a ⊆ s.map Prod.snd → a.length + b.length = s.length → B (x :: a) b = 0) : tot B s = 0 := by
  induction s generalizing B with
  | nil => rfl
  | cons v s ih => rw [tot, h _ _ _ (by simp) (by simp), ih (fun a => B (v.2 :: a)) fun x a b u l => h _ _ _ (List.cons_subset_cons _ u) (by simp; omega), sub_self]

theorem cob_tot : cob (tot B) s = B [] (s.map Prod.fst) - B (s.map Prod.snd) [] -
    tot (fun a b => cob (B · b) a + (-1 : ℤ) ^ a.length • cob (B a) b) s := by
  induction s generalizing B with
  | nil => simp [tot]
  | cons v s ih =>
    simp only [cob_cons, tot, cob_sub, ih, List.length_cons, pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg, sub_sub, tot_sub,
      List.length_nil, pow_zero, one_smul, cob_nil, List.map_cons, cob_map]
    abel

theorem tot_map (f : Q → Q) (g : H → H) (e : D →+ D) (h : ∀ a b, B' (a.map g) (b.map f) = e (B a b)) :
    tot B' (s.map (Prod.map f g)) = e (tot B s) := by
  induction s generalizing B B' with
  | nil => simp [tot]
  | cons v s ih => simp [tot, ← h, ih (fun a => B (v.2 :: a)) (fun a => B' (g v.2 :: a)) fun a => h (v.2 :: a), Function.comp_def]
end

theorem ct_tot_of_ct_map {B : X → List H → List Q → D} (h : ∀ l : List C(X, H), IsContinuousCochainFamily fun x => B x (l.map (· x))) : IsContinuousCochainFamily fun x => tot (B x) := fun l => by
  induction l generalizing B with
  | nil => exact continuous_const (y := (0 : D))
  | cons a l ih =>
    exact ((h [.comp .snd a]).map (fun _ => Prod.fst) (by fun_prop) (a :: l)).sub
      (ih (B := fun x s => B x ((a x).2 :: s)) fun l => h (.comp .snd a :: l))

variable (Q H D) in
structure AffAct extends Act Q D where
  ρ : H → D →+ D
  one : ∀ d, ρ 1 d = d
  mul : ∀ x y d, ρ x (ρ y d) = ρ (x * y) d
  comm : ∀ h x d, ρ h (τ x d) = τ (h • x) (ρ h d)
  contρ : Continuous fun z : H × D => ρ z.1 z.2

namespace AffAct
variable (A : AffAct Q D H)

def on (h : H) : (List Q → D) →+ List Q → D := .mk' (fun c s => A.ρ h (c (s.map (h⁻¹ • ·)))) fun _ _ => by ext; simp
theorem on_eq (h c) : A.on h c = fun s => A.ρ h (c (s.map (h⁻¹ • ·))) := rfl
theorem on_one (c) : A.on 1 c = c := by simp [on_eq, A.one]
theorem on_on (h k c) : A.on h (A.on k c) = A.on (h * k) c := by simp [on_eq, A.mul, Function.comp_def, mul_smul]
theorem cob_on (h c) : cob (A.on h c) = A.on h (cob c) := by ext; simp [on_eq, cob_map, map_cob]
theorem on_mem (h) {c} (e : c ∈ A.eqv) : A.on h c ∈ A.eqv := ⟨by simp [on_eq, e.1], fun x s => by
  simpa [on_eq, Function.comp_def, A.comm] using congrArg (A.ρ h) (e.2 (h⁻¹ • x) (s.map (h⁻¹ • ·)))⟩
theorem ct_on_continuousMap {c : X → List Q → D} (h : C(X, H)) (k : IsContinuousCochainFamily c) : IsContinuousCochainFamily fun x => A.on (h x) (c x) := fun l =>
  A.contρ.comp₂ h.2 (k.map (fun x y => (h x)⁻¹ • y) (by fun_prop) l)

variable (K : (List Q → D) → List Q → D) (c : List Q → D)

def B : ℕ → List H → List Q → D
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, h :: l => A.on h (if k = 0 then c else K (A.on h⁻¹ ((-1 : ℤ) ^ k • cob (B k) (h :: l))))

theorem B_one (h l) : A.B K c 1 (h :: l) = A.on h c := rfl

theorem B_map (h : H) (k) (l : List H) : A.B K c k (l.map (h * ·)) = A.on h (A.B K c k l) := by
  induction k generalizing l with
  | zero => simp [B]
  | succ k ih =>
    cases l with
    | nil => simp [B]
    | cons a l =>
      have := cob_map (h * ·) (A.B K c k) (a :: l)
      simp only [ih, ← map_cob, List.map_cons] at this
      simp only [List.map_cons, B, this, map_zsmul, on_on, mul_inv_rev, inv_mul_cancel_right]

variable {A K c}
theorem B_mem (op : A.IsOp K) (e : c ∈ A.eqv) : ∀ k l, A.B K c k l ∈ A.eqv
  | 0, _ => zero_mem _
  | _ + 1, [] => zero_mem _
  | k + 1, h :: l => A.on_mem h (by split_ifs; exacts [e, op.eqv (A.on_mem _ (zsmul_mem (cob_mem fun r _ _ => B_mem op e k r) _))])

theorem isContinuousCochainFamily_barTerm (op : A.IsOp K) (ct : IsContinuousCochainFamily fun _ : X => c) (k) (l : List C(X, H)) : IsContinuousCochainFamily fun x => A.B K c k (l.map (· x)) := by
  induction k generalizing l with
  | zero => exact fun _ => continuous_const (y := (0 : D))
  | succ k ih =>
    cases l with
    | nil => exact fun _ => continuous_const (y := (0 : D))
    | cons h l =>
      simp only [List.map_cons, B]
      refine A.ct_on_continuousMap h ?_
      split_ifs
      · exact ct
      refine op.ct (A.ct_on_continuousMap h⁻¹ fun b => ?_)
      simp only [Pi.smul_apply, cob_apply]
      exact (IsContinuousCochainFamily.cob (c := fun x a => A.B K c k a (b.map (· x))) (ih · b) (h :: l)).zsmul _

theorem B_const (op : A.IsOp K) (k) : A.B K c (k + 2) (.replicate (k + 2) 1) = 0 := by
  induction k with
  | zero => simp [B, cob_cons, op.zero]
  | succ k ih =>
    have : cob (A.B K c (k + 2)) (.replicate (k + 3) 1) = 0 := cob_mem (S := (⊥ : AddSubgroup (List Q → D))) fun r u l => by
      rw [(List.eq_replicate_iff (n := k + 2)).2 ⟨by simpa using l, fun _ m => List.eq_of_mem_replicate (u m)⟩]; exact ih
    rw [List.replicate_succ] at this ⊢
    rw [B, this]; simp [op.zero]

theorem extend {Z} {t : Fin n → Q} (r : A.Reg Z t ⊥) (e : c ∈ A.eqv) (ct : ∀ (X : Type) [TopologicalSpace X], IsContinuousCochainFamily fun _ : X => c)
    (cl : ∀ s, s.length = n + 2 → cob c s = 0) (inv : ∀ h, per t (A.on h c) - per t c ∈ Z) :
    ∃ C : List (Q × H) → D, (Continuous fun v : Fin (n + 1) → Q × H => C (.ofFn v)) ∧ (∀ s, s.length = n + 2 → cob C s = 0) ∧
      (∀ x h s, C (s.map fun v => (x + h • v.1, h * v.2)) = A.τ x (A.ρ h (C s))) ∧ ∀ s, C (s.map (·, 1)) = c s := by
  obtain ⟨K, op, ex⟩ := r.exact
  have key (k) (a : List H) (b : List Q) (la : a.length = k + 1) (lb : k + b.length = n + 2) :
      cob (A.B K c (k + 1) a) b = (-1 : ℤ) ^ k • cob (A.B K c k · b) a := by
    induction k generalizing a b with
    | zero =>
      obtain ⟨h, rfl⟩ := List.length_eq_one_iff.1 la
      rw [B_one, cob_on]; simp [on_eq, B, cl (b.map (h⁻¹ • ·)) (by simpa using lb)]
    | succ k ih =>
      obtain ⟨h, a, rfl⟩ := List.exists_cons_of_length_eq_add_one la
      have z := ex _ (A.on_mem h⁻¹ (zsmul_mem (cob_mem (s := h :: a) fun r _ _ => B_mem op e (k + 1) r) ((-1) ^ (k + 1))))
        (b.map (h⁻¹ • ·)) (by simp; omega) (fun l => ?_) (fun u l => ?_) (by simp)
      · rw [B, if_neg k.succ_ne_zero, cob_on]
        exact (congrArg (A.ρ h) (sub_eq_zero.1 z).symm).trans (by simp [on_eq, A.mul, A.one, Function.comp_def, cob_apply])
      · obtain rfl : k = 0 := by simp at l; omega
        obtain ⟨h', rfl⟩ := List.length_eq_one_iff.1 (Nat.succ.inj la)
        simpa [cob_cons, B_one, on_on, on_one] using neg_mem (inv (h⁻¹ * h'))
      · rw [cob_on]
        refine (congrArg (A.ρ _) ?_).trans (map_zero _)
        simp only [Pi.smul_def, cob_apply, cob_smul]
        rw [← cob_comm, cob_congr fun v _ lv => ih v _ (by omega) (by simp at l ⊢; omega), cob_smul, cob_cob]; simp
  refine ⟨tot fun a => A.B K c a.length a, ?_, fun s l => ?_, fun x h s => ?_, fun s => ?_⟩
  · have := ct_tot_of_ct_map (B := fun (_ : Fin (n + 1) → Q × H) a => A.B K c a.length a) (fun l => by simpa using isContinuousCochainFamily_barTerm op (ct _) l.length l)
      (.ofFn fun i => .eval i)
    simp only [List.map_ofFn] at this
    exact this
  · rw [cob_tot, (B_mem op e _ _).1, tot_zero]
    · simp [B]
    intro x a b _ lb
    rw [List.length_cons, key _ _ _ rfl (by omega), cob_congr (c' := (A.B K c a.length · b)) fun u _ l => by rw [Nat.succ.inj l]]
    simp [smul_smul, pow_succ, ← mul_pow]
  · refine tot_map _ _ s (x + h • ·) (h * ·) ((A.τ x).comp (A.ρ h)) fun a b => ?_
    simpa [B_map, on_eq, Function.comp_def] using (A.on_mem h (B_mem op e a.length a)).2 x (b.map (h • ·))
  · cases s with
    | nil => exact e.1.symm
    | cons x s =>
      rw [List.map_cons, tot, tot_zero]
      · simp [B_one, on_one, Function.comp_def]
      intro y a b u _
      have : y :: a = .replicate (a.length + 1) 1 := List.eq_replicate_iff.2 ⟨rfl, fun z m => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.map_map ▸ u m); rfl⟩
      rw [this, List.length_cons, List.length_replicate]
      exact congrFun (B_const op a.length) b

end AffAct
end ArtinAllFields.Cx.AffTr
