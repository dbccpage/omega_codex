import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts
variable {F σ σ' P : Type} [Field F]

def InZariskiClosure (S : Set (σ → F)) (x : σ → F) : Prop := ∀ f : MvPolynomial σ F, (∀ y ∈ S, f.eval y = 0) → f.eval x = 0

def near (x : σ → F) : Filter (σ → F) where
  sets := {S | ∃ q : MvPolynomial σ F, q.eval x ≠ 0 ∧ ∀ y, q.eval y ≠ 0 → y ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨q, h, h'⟩ hs => ⟨q, h, fun y hy => hs (h' y hy)⟩
  inter_sets := fun ⟨q, h, h'⟩ ⟨q', k, k'⟩ => ⟨q * q', by simp [h, k], fun y hy => by
    rw [map_mul, mul_ne_zero_iff] at hy; exact ⟨h' y hy.1, k' y hy.2⟩⟩

variable {x : σ → F}

theorem self_of_near {Q : (σ → F) → Prop} (h : ∀ᶠ y in near x, Q y) : Q x := h.elim fun _ h => h.2 x h.1

theorem InZariskiClosure.exists {S : Set (σ → F)} (hS : InZariskiClosure S x) {Q : (σ → F) → Prop} (h : ∀ᶠ y in near x, Q y) : ∃ y ∈ S, Q y := by
  obtain ⟨q, h, h'⟩ := h
  by_contra! H
  exact h (hS q fun y hy => by_contra fun hq => H y hy (h' y hq))

def reg (x : σ → F) : Subalgebra F ((σ → F) → F) where
  carrier := {f | ∃ a q : MvPolynomial σ F, ∀ᶠ y in near x, q.eval y ≠ 0 ∧ f y = a.eval y / q.eval y}
  mul_mem' := fun ⟨a, q, h⟩ ⟨a', q', h'⟩ => ⟨a * a', q * q', by
    filter_upwards [h, h'] with y h h'; simp [h, h', div_mul_div_comm]⟩
  add_mem' := fun ⟨a, q, h⟩ ⟨a', q', h'⟩ => ⟨a * q' + q * a', q * q', by
    filter_upwards [h, h'] with y h h'; simp [h, h', div_add_div]⟩
  algebraMap_mem' := fun r => ⟨.C r, 1, by simp⟩

theorem reg_apply (s : σ) : (fun y : σ → F => y s) ∈ reg x := ⟨.X s, 1, by simp⟩

theorem reg_inv {f : (σ → F) → F} (h : f ∈ reg x) (h0 : f x ≠ 0) : f⁻¹ ∈ reg x ∧ ∀ᶠ y in near x, f y ≠ 0 := by
  obtain ⟨a, q, h⟩ := h
  have ha : ∀ᶠ y in near x, a.eval y ≠ 0 := ⟨a, fun e => h0 (by simp [(self_of_near h).2, e]), fun _ h => h⟩
  refine ⟨⟨q, a, ?_⟩, ?_⟩ <;> filter_upwards [h, ha] with y h ha <;> simp [h, ha]

theorem InZariskiClosure.map {S : Set (σ → F)} {S' : Set (σ' → F)} (hS : InZariskiClosure S x) (φ : (σ → F) → σ' → F) (hφ : ∀ s, (φ · s) ∈ reg x)
    (h : ∀ᶠ y in near x, y ∈ S → φ y ∈ S') : InZariskiClosure S' (φ x) := fun f hf => by
  have : (fun y => f.eval (φ y)) ∈ reg x := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact (reg x).algebraMap_mem a
    | add f g hf hg => simp only [map_add]; exact add_mem hf hg
    | mul_X f s hf => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem hf (hφ s)
  by_contra h0
  obtain ⟨y, h1, h2, h3⟩ := hS.exists (h.and (reg_inv this h0).2)
  exact h3 (hf _ (h2 h1))

theorem cl_line [Infinite F] {S : Set F} (h : S.Finite) (x : Unit → F) : InZariskiClosure {y : Unit → F | y () ∉ S} x := fun f hf => by
  rw [MvPolynomial.funext_set (p := f) (q := 0) (fun _ => Sᶜ) (fun _ => h.infinite_compl) fun y hy => by
    simpa using hf y (hy () trivial), map_zero]

def HasRegularEntries (x : σ → F) (M : (σ → F) → Matrix P P F) : Prop := ∀ a b, (M · a b) ∈ reg x

variable {M N : (σ → F) → Matrix P P F}

theorem HasRegularEntries.const (A : Matrix P P F) : HasRegularEntries x fun _ => A := fun a b => (reg x).algebraMap_mem (A a b)
theorem HasRegularEntries.add (h : HasRegularEntries x M) (h' : HasRegularEntries x N) : HasRegularEntries x fun y => M y + N y := fun a b => add_mem (h a b) (h' a b)
theorem HasRegularEntries.smul (h : HasRegularEntries x M) {f} (hf : f ∈ reg x) : HasRegularEntries x fun y => f y • M y := fun a b => mul_mem hf (h a b)

variable [Fintype P] [DecidableEq P]

theorem HasRegularEntries.mul (h : HasRegularEntries x M) (h' : HasRegularEntries x N) : HasRegularEntries x fun y => M y * N y := fun a b => by
  convert (reg x).sum_mem (t := .univ) fun k _ => mul_mem (h a k) (h' k b)
  simp [mul_apply]

theorem HasRegularEntries.det_adj (h : HasRegularEntries x M) : (fun y => (M y).det) ∈ reg x ∧ HasRegularEntries x fun y => (M y).adjugate := by
  let A : Matrix P P (reg x) := of fun a b => ⟨_, h a b⟩
  let j := fun y => (Pi.evalRingHom (fun _ => F) y).comp (reg x).val.toRingHom
  refine ⟨?_, fun a b => ?_⟩
  · convert A.det.2 using 1; exact funext fun y => ((j y).map_det A).symm
  · convert (A.adjugate a b).2 using 1; exact funext fun y => (congrFun₂ ((j y).map_adjugate A) a b).symm

theorem HasRegularEntries.inv (h : HasRegularEntries x M) (h0 : (M x).det ≠ 0) : (HasRegularEntries x fun y => (M y)⁻¹) ∧ ∀ᶠ y in near x, (M y).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := reg_inv h.det_adj.1 h0
  exact ⟨by simpa [Matrix.inv_def] using h.det_adj.2.smul h1, h2⟩

def SatisfiesResolventIdentity (G T G' : Matrix P P F) : Prop := G' + G' * T * G = G

variable {G T G' : Matrix P P F}

theorem SatisfiesResolventIdentity.mul (h : SatisfiesResolventIdentity G T G') : (1 - T * G') * (1 + T * G) = 1 := by
  unfold SatisfiesResolventIdentity at h; linear_combination (norm := noncomm_ring) -(T * h)

theorem sl_iff : SatisfiesResolventIdentity G T G' ↔ (1 + T * G).det ≠ 0 ∧ G * (1 + T * G)⁻¹ = G' := by
  have e : SatisfiesResolventIdentity G T G' ↔ G' * (1 + T * G) = G := by simp [SatisfiesResolventIdentity, mul_add, mul_assoc]
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => e.2 (h' ▸ nonsing_inv_mul_cancel_right _ _ h.isUnit)⟩
  have hu := isUnit_det_of_left_inverse h.mul
  exact ⟨hu.ne_zero, by rw [← mul_nonsing_inv_cancel_right _ G' hu, e.1 h]⟩

theorem SatisfiesResolventIdentity.trans {T' G'' : Matrix P P F} (h : SatisfiesResolventIdentity G T G') (h' : SatisfiesResolventIdentity G' T' G'') : SatisfiesResolventIdentity G (T + T') G'' := by
  unfold SatisfiesResolventIdentity at *; linear_combination (norm := noncomm_ring) h' * (1 + T * G) + (1 - G'' * T') * h

def pairOfEntryList (y : Bool × P × P → F) : Pair P F := fun e => of fun a b => y (e, a, b)

structure IsLim (c : P → P) (Lim : Set P → Pair P F → Prop) : Prop where
  congr : ∀ {X H H'}, Lim X H → (∀ e, ∀ a ∈ X, ∀ b ∈ X, H e a b = H' e a b) → Lim X H'
  closed : ∀ {X H}, InZariskiClosure {y | Lim X (pairOfEntryList y)} (ents H) → Lim X H
  slope : ∀ {X X' H H'} (t : P → F), Lim X H → X' ⊆ X → (∀ a, t (c a) = -t a) → (∀ a ∉ X, t a = 0) → (∀ a ∈ X', t a = 0) →
    (∀ e, SatisfiesResolventIdentity (H e) (diagonal t) (H' e)) → Lim X' H'

theorem IsLim.mono {c : P → P} {Lim : Set P → Pair P F → Prop} (S : IsLim c Lim) {X X' H} (h : Lim X H) (le : X' ⊆ X) : Lim X' H :=
  S.slope 0 h le (by simp) (by simp) (by simp) (by simp [SatisfiesResolventIdentity])

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem sl_diag {t : P → F} : SatisfiesResolventIdentity G (diagonal t) G' ↔ ∀ a b, G' a b + ∑ k, G' a k * t k * G k b = G a b := by
  simp only [SatisfiesResolventIdentity, ← Matrix.ext_iff, Matrix.add_apply, mul_apply (M := G' * diagonal t), mul_diagonal]

theorem SatisfiesResolventIdentity.submatrix {t : P → F} (h : SatisfiesResolventIdentity G (diagonal t) G') {f : Q → P} (hf : Function.Injective f) (ht : ∀ a ∉ Set.range f, t a = 0) :
    SatisfiesResolventIdentity (G.submatrix f f) (diagonal (t ∘ f)) (G'.submatrix f f) := sl_diag.2 fun a b =>
  .trans (congrArg (G' (f a) (f b) + ·) (Fintype.sum_of_injective f hf _ _ (fun k hk => by simp [ht k hk]) fun _ => rfl))
    (sl_diag.1 h (f a) (f b))

theorem SatisfiesResolventIdentity.extend {t : P → F} {f : Q → P} {H} (h : SatisfiesResolventIdentity (G.submatrix f f) (diagonal (t ∘ f)) H) (hf : Function.Injective f)
    (ht : ∀ a ∉ Set.range f, t a = 0) : ∃ G', SatisfiesResolventIdentity G (diagonal t) G' ∧ G'.submatrix f f = H := by
  obtain ⟨h1, h2⟩ := sl_iff.1 h
  rw [← ev_pminor, ← part_pminor_eq_pminor_submatrix hf, ev_part hf _ ht, ev_pminor] at h1
  have := sl_iff.2 ⟨h1, rfl⟩
  exact ⟨_, this, (sl_iff.1 (this.submatrix hf ht)).2.symm.trans h2⟩

def Limit (c : P → P) (cQ : Q → Q) (G : Pair (P ⊕ Q) F) (X : Set P) (H : Pair P F) : Prop :=
  InZariskiClosure {y | ∃ t : P ⊕ Q → F, (∀ a, t (Sum.map c cQ a) = -t a) ∧ (∀ a ∈ X, t (.inl a) = 0) ∧
    ∀ e, ∃ G', SatisfiesResolventIdentity (G e) (diagonal t) G' ∧ ∀ a ∈ X, ∀ b ∈ X, G' (.inl a) (.inl b) = y (e, a, b)} (ents H)

theorem isLim_limit (c : P → P) (cQ : Q → Q) (G : Pair (P ⊕ Q) F) : IsLim c (Limit c cQ G) where
  closed h f hf := h f fun _ hy => hy f hf
  congr {X H H'} h e := by
    classical
    let φ := fun (y : Bool × P × P → F) s => if s.2.1 ∈ X ∧ s.2.2 ∈ X then y s else ents H' s
    rw [Limit, show ents H' = φ (ents H) from funext fun s => by grind [ents]]
    refine InZariskiClosure.map h φ (fun s => ?_) (.of_forall fun y ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, fun e => (h3 e).imp fun G' h =>
      ⟨h.1, fun a ha b hb => by simp [φ, ha, hb, h.2]⟩⟩)
    by_cases hs : s.2.1 ∈ X ∧ s.2.2 ∈ X <;> simp only [φ, hs, if_true, if_false, and_self]
    exacts [reg_apply s, (reg _).algebraMap_mem _]
  slope {X X' H H'} t h le ha h0 h0' hs := by
    classical
    have r0 : ∀ e, HasRegularEntries (ents H) fun y => pairOfEntryList y e := fun e a b => reg_apply _
    have r1 := fun e => ((HasRegularEntries.const 1).add ((HasRegularEntries.const (diagonal t)).mul (r0 e))).inv (sl_iff.1 (hs e)).1
    obtain rfl : (fun e => H e * (1 + diagonal t * H e)⁻¹) = H' := funext fun e => (sl_iff.1 (hs e)).2
    refine InZariskiClosure.map h (fun y => ents fun e => pairOfEntryList y e * (1 + diagonal t * pairOfEntryList y e)⁻¹) (fun s => (r0 _).mul (r1 _).1 _ _) ?_
    filter_upwards [Filter.eventually_all.2 fun e => (r1 e).2] with y hy
    rintro ⟨u, h1, h2, h3⟩
    refine ⟨fun a => u a + Sum.elim t 0 a, fun a => ?_, fun a ha => by simp [h2 a (le ha), h0' a ha], fun e => ?_⟩
    · simp only [h1]; cases a <;> simp [ha, add_comm]
    obtain ⟨G', h4, h5⟩ := h3 e
    have := (sl_iff.2 ⟨hy e, rfl⟩).submatrix (f := ((↑) : X → P)) Subtype.val_injective (by simpa using h0)
    rw [show (pairOfEntryList y e).submatrix ((↑) : X → P) ((↑) : X → P) = G'.submatrix (fun a : X => .inl a.1) (fun a : X => .inl a.1) from
      Matrix.ext fun a b => (h5 _ a.2 _ b.2).symm] at this
    obtain ⟨G'', h6, h7⟩ := SatisfiesResolventIdentity.extend (t := Sum.elim t 0) (f := fun a : X => (.inl a.1 : P ⊕ Q)) this
      (Sum.inl_injective.comp Subtype.val_injective) (Sum.forall.2 ⟨fun a h => h0 a fun ha => h ⟨⟨a, ha⟩, rfl⟩, fun _ _ => rfl⟩)
    exact ⟨G'', by rw [← diagonal_add]; exact h4.trans h6, fun a ha b hb => congrFun₂ h7 ⟨a, le ha⟩ ⟨b, le hb⟩⟩

end ArtinSoluble.G.LayerInduction
