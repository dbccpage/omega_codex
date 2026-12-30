import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
noncomputable section
namespace ArtinAllFields.Cx.AffTr
open ArtinSoluble.Z.K Kron
variable {Q D X I J : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [AddCommGroup D] [TopologicalSpace D]
  [IsTopologicalAddGroup D] [TopologicalSpace X] [TopologicalSpace I] [TopologicalSpace J] {n : ℕ}

def IsContinuousCochainFamily (c : X → List I → D) : Prop := ∀ l : List C(X, I), Continuous fun x => c x (l.map (· x))

theorem IsContinuousCochainFamily.cons {c : X → List I → D} (h : IsContinuousCochainFamily c) (a : C(X, I)) : IsContinuousCochainFamily fun x s => c x (a x :: s) := fun l => h (a :: l)
theorem IsContinuousCochainFamily.map {c : X → List I → D} (h : IsContinuousCochainFamily c) (f : X → J → I) (hf : Continuous fun z : X × J => f z.1 z.2) :
    IsContinuousCochainFamily fun x s => c x (s.map (f x)) := fun l => by
  simpa [Function.comp_def] using h (l.map fun a : C(X, J) => ⟨fun x => f x (a x), hf.comp (continuous_id.prodMk a.2)⟩)
protected theorem IsContinuousCochainFamily.cob {c : X → List I → D} (h : IsContinuousCochainFamily c) : IsContinuousCochainFamily fun x => cob (c x) := fun l => by
  induction l generalizing c with
  | nil => exact continuous_const (y := (0 : D))
  | cons a l ih => exact (h l).sub (ih (h.cons a))

variable (Q D) in
structure Act where
  τ : Q → D →+ D
  zero : ∀ d, τ 0 d = d
  add : ∀ x y d, τ x (τ y d) = τ (x + y) d
  cont : Continuous fun z : Q × D => τ z.1 z.2

def per (t : Fin n → Q) : (List Q → D) →+ D := .mk' (fun c => kuhn c fun T => ∑ i ∈ T, t i) fun _ _ => kuhn_add ..
theorem per_eq (t : Fin n → Q) (c : List Q → D) : per t c = kuhn c fun T => ∑ i ∈ T, t i := rfl
theorem per_zero (t : Fin 0 → Q) (c : List Q → D) : per t c = c [0] := by rw [per_eq, kuhn_point]; rfl
theorem per_succ (t : Fin (n + 1) → Q) (c : List Q → D) : per t c = per (Fin.tail t) (prism id (t 0 + ·) c) := by
  rw [per_eq, per_eq]; apply kuhn_succ <;> simp [Fin.tail]

namespace Act
variable (A : Act Q D)
def T (t : Q) : D →+ D := A.τ t - .id D

def eqv : AddSubgroup (List Q → D) where
  carrier := {c | c [] = 0 ∧ ∀ x (s : List Q), c (s.map (x + ·)) = A.τ x (c s)}
  zero_mem' := by simp
  add_mem' a b := ⟨by simp [a.1, b.1], by simp [a.2, b.2]⟩
  neg_mem' a := ⟨by simp [a.1], by simp [a.2]⟩

structure IsOp (K : (List Q → D) → List Q → D) : Prop where
  zero : K 0 = 0
  eqv : ∀ {c}, c ∈ A.eqv → K c ∈ A.eqv
  ct : ∀ {X : Type} [TopologicalSpace X] {c : X → List Q → D}, IsContinuousCochainFamily c → IsContinuousCochainFamily fun x => K (c x)

structure Step (t : Q) (N N' : AddSubgroup D) : Prop where
  st : ∀ x, ∀ d ∈ N, A.τ x d ∈ N
  st' : ∀ x, ∀ d ∈ N', A.τ x d ∈ N'
  le : N ≤ N'
  mem : ∀ d, A.T t d ∈ N'
  inj : ∀ d, A.T t d ∈ N → d ∈ N
  div : ∃ S : D →+ D, Continuous S ∧ ∀ d ∈ N', A.T t (S d) - d ∈ N

inductive Reg (Z : AddSubgroup D) : ∀ {n}, (Fin n → Q) → AddSubgroup D → Prop
  | nil (t : Fin 0 → Q) : Reg Z t Z
  | cons {n : ℕ} (t : Fin (n + 1) → Q) (N N') : A.Step (t 0) N N' → Reg Z (Fin.tail t) N' → Reg Z t N

theorem isOp_cob : A.IsOp cob := ⟨funext fun _ => cob_zero, fun h => ⟨rfl, by simp [cob_map, h.2, map_cob]⟩, IsContinuousCochainFamily.cob⟩
theorem isOp_prism (t : Q) : A.IsOp (prism id (t + ·)) where
  zero := funext fun _ => prism_mem (S := (⊥ : AddSubgroup D)) fun _ _ _ => rfl
  eqv h := ⟨rfl, fun x s => by
    have k (c : List Q → D) : prism id (t + ·) c (s.map (x + ·)) = prism id (t + ·) (fun r => c (r.map (x + ·))) s := by
      induction s generalizing c <;> simp [prism, add_left_comm, add_comm, *]
    simp only [k, h.2, map_prism]⟩
  ct {X _ c} h l := by
    induction l generalizing c with
    | nil => exact continuous_const (y := (0 : D))
    | cons a l ih => exact (((h.cons a).cons (.const X t + a)).map (fun _ y => t + y) (by fun_prop) l).sub (ih (h.cons a))

variable {A} {K K' : (List Q → D) → List Q → D} {N N' Z : AddSubgroup D}
theorem IsOp.comp (h : A.IsOp K) (k : A.IsOp K') : A.IsOp fun c => K (K' c) :=
  ⟨by rw [k.zero, h.zero], fun a => h.eqv (k.eqv a), fun a => h.ct (k.ct a)⟩
theorem IsOp.sub (h : A.IsOp K) (k : A.IsOp K') : A.IsOp fun c s => K c s - K' c s :=
  ⟨by ext; simp [k.zero, h.zero], fun a => sub_mem (h.eqv a) (k.eqv a), fun a l => (h.ct a l).sub (k.ct a l)⟩

theorem coboundary_prism {c} (h : c ∈ A.eqv) (t s) : cob (prism id (t + ·) c) s = A.T t (c s) - prism id (t + ·) (cob c) s := by
  rw [cob_prism, h.2, List.map_id]; rfl

theorem Step.exists_div {t} (h : A.Step t N N') : ∃ V, A.IsOp V ∧ ∀ c s, c s ∈ N' → A.T t (V c s) - c s ∈ N := by
  obtain ⟨S, ct, H⟩ := h.div
  refine ⟨fun c s => A.τ (s.headD 0) (S (A.τ (-s.headD 0) (c s))), ⟨by ext; simp, fun e => ⟨by simp [e.1], fun x s => ?_⟩, fun k l => ?_⟩,
    fun c s m => ?_⟩
  · simp only [e.2]; cases s <;> simp [e.1, A.add]
  · have : Continuous fun x => (l.map (· x)).headD 0 := by
      cases l with
      | nil => exact continuous_const (y := (0 : Q))
      | cons a => exact a.2
    exact A.cont.comp₂ this (ct.comp (A.cont.comp₂ this.neg (k l)))
  · simpa [T, A.add, A.zero, add_comm] using h.st (s.headD 0) _ (H _ (h.st' (-s.headD 0) _ m))

variable {t : Fin n → Q}

theorem Reg.exact (h : A.Reg Z t N) : ∃ K, A.IsOp K ∧ ∀ c ∈ A.eqv, ∀ s : List Q, s.length ≤ n + 1 → (s.length = n + 1 → per t c ∈ Z) →
    (∀ r, r.length = s.length + 1 → cob c r ∈ N) → (∀ x, ∀ d ∈ N, A.τ x d ∈ N) → c s - cob (K c) s ∈ N := by
  induction h with
  | nil t =>
    refine ⟨fun _ _ => 0, ⟨rfl, fun _ => zero_mem _, fun _ _ => continuous_const⟩, fun c e s l z _ st => ?_⟩
    match s, l with
    | [], _ => simp [e.1]
    | [x], _ => simpa [per_zero, ← e.2] using st x _ (z rfl)
  | cons t N N' h _ ih =>
    obtain ⟨K, op, H⟩ := ih
    obtain ⟨V, ov, hV⟩ := h.exists_div
    have P := A.isOp_prism (t 0)
    refine ⟨_, ov.comp (P.sub (A.isOp_cob.comp (op.comp P))), fun c e s l z cl _ => h.inj _ ?_⟩
    have pm (r : List Q) (l : r.length = s.length) : prism id (t 0 + ·) (cob c) r ∈ N := prism_mem fun _ _ _ => cl _ (by omega)
    have k := cob_mem (s := s) fun r _ lr => hV (fun s => prism id (t 0 + ·) c s - cob (K (prism id (t 0 + ·) c)) s) r <|
      H _ (P.eqv e) r (by omega) (fun _ => by rw [← per_succ]; exact z (by omega))
        (fun u _ => by rw [coboundary_prism e]; exact sub_mem (h.mem _) (h.le (pm u (by omega)))) h.st'
    rw [cob_sub, cob_sub, ← map_cob, cob_cob, coboundary_prism e] at k
    convert sub_mem (pm s rfl) k using 1
    rw [map_sub]; abel

theorem Reg.per_mem (h : A.Reg Z t N) {c b} (e : b ∈ A.eqv) (H : ∀ s, s.length = n + 1 → (c : List Q → D) s - cob b s ∈ N) : per t c ∈ Z := by
  induction h generalizing c b with
  | nil t => simpa [per_zero, cob_cons, e.1] using H [0] rfl
  | cons t N N' h _ ih =>
    rw [per_succ]
    refine ih (neg_mem ((A.isOp_prism (t 0)).eqv e)) fun s l => ?_
    have k := prism_mem (f := id) (g := (t 0 + ·)) (s := s) fun r _ _ => H r (by omega)
    convert add_mem (h.le k) (h.mem (b s)) using 1
    rw [Pi.neg_def, cob_neg, coboundary_prism e, prism_sub]; abel

theorem Reg.exists_cocycle (h : A.Reg Z t N) {μ : D} (inv : ∀ x, A.τ x μ - μ ∈ Z) : ∃ c ∈ A.eqv,
    (∀ (X : Type) [TopologicalSpace X], IsContinuousCochainFamily fun _ : X => c) ∧ (∀ s, s.length = n + 2 → cob c s ∈ N) ∧ per t c - μ ∈ Z := by
  induction h with
  | nil t =>
    refine ⟨fun s => s.head?.elim 0 (A.τ · μ), ⟨rfl, fun x s => by cases s <;> simp [A.add]⟩, fun X _ l => ?_, fun s l => ?_, by simp [per_zero, A.zero]⟩
    · cases l with
      | nil => exact continuous_const (y := (0 : D))
      | cons a => exact A.cont.comp₂ a.2 continuous_const
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 l
      simpa [cob_cons] using sub_mem (inv y) (inv x)
  | @cons n t N N' h r ih =>
    obtain ⟨b, e, ct, cl, pe⟩ := ih
    obtain ⟨V, ov, hV⟩ := h.exists_div
    have e' := ov.eqv (A.isOp_cob.eqv e)
    have cl' (s : List Q) (l : s.length = n + 3) : cob (V (cob b)) s ∈ N := h.inj _ <| by
      have k := cob_mem (s := s) fun r _ _ => hV _ r (cl r (by omega))
      rwa [cob_sub, cob_cob, sub_zero, ← map_cob] at k
    refine ⟨_, e', fun X _ => ov.ct (ct X).cob, cl', ?_⟩
    obtain ⟨K, op, H⟩ := (Reg.cons t N N' h r).exact
    have d := sub_mem ((A.isOp_prism (t 0)).eqv e') e
    rw [per_succ, ← sub_add_sub_cancel _ (per (Fin.tail t) b), ← map_sub]
    refine add_mem (r.per_mem (op.eqv d) fun s l => h.le (H _ d s (by omega) (by omega) (fun u _ => ?_) h.st)) pe
    rw [Pi.sub_def, cob_sub, coboundary_prism e', sub_right_comm]
    exact sub_mem (hV _ _ (cl u (by omega))) (prism_mem fun _ _ _ => cl' _ (by omega))

end Act
end ArtinAllFields.Cx.AffTr
