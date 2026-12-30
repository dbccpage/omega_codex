import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.EvenFormsSpan
import Mathlib.Topology.Instances.Matrix

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Filter Topology Submodule Matrix
open scoped ContDiff

variable {P : Type} {Y : Space P} {n m : ℕ} {x y : Point n} {w : Point n → ExteriorFockSpace (Idx n)}

theorem translate_translate (γ δ) (x : Point n) : translate δ (translate γ x) = translate (γ * δ) x := by simp [translate]

theorem eq_of_translate {γ : SpecialLinearGroup (Fin n) ℂ} (e : (translate γ.1 x).1 = y.1) (ne : detAt y ≠ 0) :
    γ.1 = (detAt y)⁻¹ • ((of x.1).adjugate * of y.1) := by
  have e : of y.1 = of x.1 * γ.1 := e ▸ rfl
  have d : detAt y = (of x.1).det := by simp [detAt, e]
  rw [e, ← mul_assoc, adjugate_mul, ← d]; simp [ne]

theorem monomial_congr {h h' : Fn n} {k k' : Fin m → Fn n} (p : h.1 =ᶠ[𝓝 x] h'.1) (q : ∀ i, (k i).1 =ᶠ[𝓝 x] (k' i).1) :
    monomial h k =ᶠ[𝓝 x] monomial h' k' := by
  have d {h h' : Point n → ℂ} (e : h =ᶠ[𝓝 x] h') (s a) : der s a h =ᶠ[𝓝 x] der s a h' := e.eventuallyEq_nhds.mono fun _ e => Newton.wirtingerDeriv_congr e ..
  refine (p.fun_comp Complex.ofReal).smul (?_ : hessProd k =ᶠ[𝓝 x] hessProd k')
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : cx (k 0) =ᶠ[𝓝 x] cx (k' 0) := (q 0).fun_comp Complex.ofReal
    filter_upwards [ih fun i => q i.succ, eventually_all.2 fun a => eventually_all.2 fun b => d (d e true b) false a] with y p q
    simp only [hessProd_succ, p, by₂, hessianMatrix, curl, q]

theorem exists_one {I : Fn n → Prop} (zero : I 0) (join : ∀ a b, I a → I b → I (a + (1 - a) * b)) {K} (c : IsCompact K)
    (h : ∀ x ∈ K, ∃ β, I β ∧ β.1 =ᶠ[𝓝 x] 1) : ∃ β, I β ∧ ∀ x ∈ K, β.1 x = 1 :=
  c.induction_on (p := fun K => ∃ β, I β ∧ ∀ x ∈ K, β.1 x = 1) ⟨0, zero, nofun⟩ (fun _ _ s ⟨β, i, e⟩ => ⟨β, i, fun x m => e x (s m)⟩)
    (fun _ _ ⟨a, i, e⟩ ⟨b, j, f⟩ => ⟨_, join a b i j, fun x m => m.elim (fun m => by simp [e x m]) fun m => by simp [f x m]⟩)
    fun x m => let ⟨β, i, e⟩ := h x m; ⟨_, nhdsWithin_le_nhds e, β, i, fun _ => id⟩

namespace Atlas

variable {F : Fibre Y} (A : Atlas n F)

def invariants : Subalgebra ℝ (Fn n) where
  carrier := {h | ∀ γ ∈ A.Γ, ∀ x, h.1 (translate γ.1 x) = h.1 x}
  mul_mem' a b γ m x := congrArg₂ (· * ·) (a γ m x) (b γ m x)
  add_mem' a b γ m x := congrArg₂ (· + ·) (a γ m x) (b γ m x)
  algebraMap_mem' _ _ _ _ := rfl

def Compact {E : Type} [Zero E] (h : Point n → E) : Prop := ∃ K ⊆ A.Ω, IsCompact K ∧ ∀ x, h x ≠ 0 → ∃ y ∈ K, Same A.Γ x y

def Good (h : Fn n) : Prop := h ∈ A.invariants ∧ A.Compact h.1

structure Piece (m : ℕ) (w : Point n → ExteriorFockSpace (Idx n)) : Prop where
  smooth : ContDiff ℝ ∞ w
  leaf : IsLeafForm w
  degree (x : Point n) : HasDegree (2 * m) (w x)
  fixed : ∀ γ ∈ A.Γ, FixedBy γ.1 w
  compact : A.Compact w

theorem finite {K L : Set (Point n)} (k : IsCompact K) (l : IsCompact L) (s : L ⊆ A.Ω) :
    {γ : A.Γ | ∃ x ∈ K, ∃ y ∈ L, (translate γ.1.1 x).1 = y.1}.Finite := by
  have c : Continuous fun x : Point n => of x.1 := continuous_fst
  have d : Continuous fun p : Point n × Point n => (of p.1.1).adjugate * of p.2.1 := c.fst'.matrix_adjugate.matrix_mul c.snd'
  obtain ⟨R, r⟩ := (k.prod l).exists_bound_of_continuousOn (E := Fin n → Fin n → ℂ)
    (f := fun p => of.symm ((detAt p.2)⁻¹ • ((of p.1.1).adjugate * of p.2.1)))
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (Newton.contDiff_detAt.continuous.snd'.continuousOn.inv₀ fun p m => (A.ne (s m.2)).2.2).mul (d.matrix_elem i j).continuousOn)
  refine ((A.discrete R).preimage Subtype.val_injective.injOn).subset fun γ ⟨x, a, y, b, e⟩ => ⟨γ.2, fun i j => ?_⟩
  rw [eq_of_translate e (A.ne (s b)).2.2]
  exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (r (x, y) ⟨a, b⟩))

theorem extend (m : x ∈ A.Ω) {N} (hN : N ∈ 𝓝 x) :
    ∃ O ∈ 𝓝 x, ∀ h : Fn n, ∃ f, A.Good f ∧ O.EqOn f.1 h.1 ∧ ∀ y, f.1 y ≠ 0 → ∃ z ∈ N, Same A.Γ y z := by
  obtain ⟨K, hK, sub, cpt⟩ := local_compact_nhds (inter_mem hN (A.isOpen.mem_nhds m))
  rw [Set.subset_inter_iff] at sub
  have sep (γ : A.Γ) : ∀ᶠ p in 𝓝 x ×ˢ 𝓝 x, (translate γ.1.1 p.1).1 = p.2.1 → γ = 1 := by
    by_cases e : (translate γ.1.1 x).1 = x.1
    · exact .of_forall fun _ _ => Subtype.ext (Subtype.ext ((eq_of_translate e (A.ne m).2.2).trans (eq_of_translate (γ := 1) (by simp) (A.ne m).2.2).symm))
    · rw [← nhds_prod_eq]
      exact ((isOpen_ne_fun (f := fun p : Point n × Point n => (translate γ.1.1 p.1).1) (by unfold translate; fun_prop)
        continuous_snd.fst).eventually_mem (x := (x, x)) e).mono fun _ ne e => (ne e).elim
  obtain ⟨V, hV, sep⟩ := (eventually_prod_self_iff').1 ((A.finite cpt cpt sub.2).eventually_all.2 fun γ _ => sep γ)
  obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (Function.ne_iff.1 (A.ne m).1) (Function.ne_iff.1 (A.ne m).2.1)
  obtain ⟨ν, -, -, ext⟩ := exists_slice hi hj
  obtain ⟨β, one, supp⟩ := ext _ (inter_mem hK hV) 1 fun _ _ => contDiffAt_const
  refine ⟨_, inter_mem (inter_mem hK hV) one, fun h => ?_⟩
  let f (y) := ∑ᶠ γ : A.Γ, (β * h).1 (translate γ.1.1 y)
  have meets {γ y} (ne : (β * h).1 (translate γ y) ≠ 0) : ∃ z ∈ K ∩ V, (translate γ y).1 = z.1 :=
    let ⟨_, _, _, m⟩ := supp _ (left_ne_zero_of_mul ne); ⟨_, m, rfl⟩
  have s (y) (ne : f y ≠ 0) : ∃ z ∈ K, Same A.Γ y z := by
    obtain ⟨γ, ne⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero ne)
    obtain ⟨c, d, e, m⟩ := supp _ (left_ne_zero_of_mul ne)
    exact ⟨_, m.1, γ, γ.2, c, d, e, rfl⟩
  refine ⟨⟨f, contDiff_iff_contDiffAt.2 fun y => ?_, fun c d e y => finsum_congr fun γ => ?_⟩, ⟨fun γ m y => ?_, K, sub.2, cpt, s⟩, fun y m => ?_,
    fun y ne => (s y ne).imp fun _ => .imp_left (sub.1 ·)⟩
  · obtain ⟨L, c, hL⟩ := exists_compact_mem_nhds y
    refine (ContDiff.sum (s := (A.finite c cpt sub.2).toFinset) (f := fun γ y => (β * h).1 (translate γ.1.1 y)) fun γ _ =>
      (β * h).2.1.comp (by unfold translate vecMul dotProduct; fun_prop)).contDiffAt.congr_of_eventuallyEq (mem_of_superset hL fun y m => ?_)
    exact finsum_eq_sum_of_support_subset _ fun γ ne => let ⟨z, k, e⟩ := meets ne; (Set.Finite.mem_toFinset _).2 ⟨y, m, z, k.1, e⟩
  · rw [← (β * h).2.2 c d e (translate _ y)]; simp only [translate, rescale, smul_vecMul]
  · simp only [f, translate_translate]
    exact finsum_comp_equiv (.mulLeft (⟨γ, m⟩ : A.Γ)) (f := fun γ : A.Γ => (β * h).1 (translate γ.1.1 y))
  · refine (finsum_eq_single _ 1 fun γ => not_imp_comm.1 fun ne => ?_).trans (by simp [show β.1 y = 1 from m.2])
    obtain ⟨z, k, e⟩ := meets ne
    exact sep y m.1.2 z k.2 γ ⟨y, m.1.1, z, k.1, e⟩ e

variable {A}

theorem apply_same {h} (i : h ∈ A.invariants) (s : Same A.Γ x y) : h.1 y = h.1 x := by
  obtain ⟨γ, m, c, d, e, rfl⟩ := s
  rw [h.2.2 c d e, i γ m]

theorem Good.mul {a b} (h : A.Good b) (i : a ∈ A.invariants) : A.Good (a * b) :=
  let ⟨K, s, c, k⟩ := h.2; ⟨mul_mem i h.1, K, s, c, fun x ne => k x (right_ne_zero_of_mul ne)⟩

theorem Good.add {a b} (h : A.Good a) (k : A.Good b) : A.Good (a + b) := by
  obtain ⟨⟨K, s, c, p⟩, L, t, d, q⟩ := And.intro h.2 k.2
  refine ⟨add_mem h.1 k.1, _, Set.union_subset s t, c.union d, fun x ne => ?_⟩
  by_cases z : a.1 x = 0
  · exact (q x (by simpa [z] using ne)).imp fun _ => .imp_left .inr
  · exact (p x z).imp fun _ => .imp_left .inl

theorem Good.exists_one {h} (g : A.Good h) : ∃ β, A.Good β ∧ ∀ x, h.1 x ≠ 0 → β.1 x = 1 := by
  obtain ⟨K, s, c, k⟩ := g.2
  obtain ⟨β, g, e⟩ := Norm.exists_one (I := A.Good) ⟨zero_mem _, ∅, by simp⟩ (fun a b p q => p.add (q.mul (sub_mem (one_mem _) p.1))) c fun x m =>
    let ⟨_, o, r⟩ := A.extend (s m) univ_mem; let ⟨f, g, e, _⟩ := r 1; ⟨f, g, e.eventuallyEq_of_mem o⟩
  exact ⟨β, g, fun x ne => let ⟨y, m, s⟩ := k x ne; (apply_same g.1 s).symm.trans (e y m)⟩

variable (A m) in
def greens : Submodule ℂ (Point n → ExteriorFockSpace (Idx n)) := span ℂ {w | ∃ (h : _) (k : Fin m → Fn n), A.Good h ∧ (∀ i, A.Good (k i)) ∧ monomial h k = w}

theorem smul_mem_greens {β} (i : β ∈ A.invariants) (h : w ∈ A.greens m) : cx β • w ∈ A.greens m := by
  induction h using span_induction with
  | mem _ h =>
    obtain ⟨h, k, p, q, rfl⟩ := h
    exact subset_span ⟨_, k, p.mul i, q, funext fun x => by simp [monomial, complexify_mul₃, mul_smul]⟩
  | zero => simp
  | add _ _ _ _ p q => rw [smul_add]; exact add_mem p q
  | smul c _ _ p => rw [smul_comm]; exact smul_mem _ c p

theorem Piece.mem_greens (p : A.Piece m w) : w ∈ A.greens m := by
  obtain ⟨K, s, c, k⟩ := p.compact
  let deg := m
  have z : cx (0 : Fn n) = 0 := rfl
  obtain ⟨β, ⟨i, g⟩, e⟩ := exists_one (I := fun β => β ∈ A.invariants ∧ cx β • w ∈ A.greens m) ⟨zero_mem _, by simp [z]⟩
    (fun a b p q => have i := sub_mem (one_mem _) p.1; ⟨add_mem p.1 (mul_mem i q.1), by
      convert add_mem p.2 (smul_mem_greens i q.2); ext1; simp [complexify_add₃, complexify_mul₃, add_smul, mul_smul]⟩) c fun x m => by
    obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (Function.ne_iff.1 (A.ne (s m)).1) (Function.ne_iff.1 (A.ne (s m)).2.1)
    obtain ⟨u, h, e⟩ := exists_local hi hj p.leaf p.smooth p.degree
    obtain ⟨v, g, f⟩ : ∃ v ∈ A.greens deg, v =ᶠ[𝓝 x] u := by
      clear e
      induction h using span_induction with
      | mem _ h =>
        obtain ⟨⟨h, k⟩, rfl⟩ := h
        obtain ⟨O, o, r⟩ := A.extend (s m) univ_mem
        choose f g e _ using r
        exact ⟨_, subset_span ⟨f h, f ∘ k, g _, fun _ => g _, rfl⟩, monomial_congr ((e _).eventuallyEq_of_mem o) fun _ => (e _).eventuallyEq_of_mem o⟩
      | zero => exact ⟨0, zero_mem _, .rfl⟩
      | add _ _ _ _ p q => obtain ⟨⟨_, a, b⟩, _, c, d⟩ := And.intro p q; exact ⟨_, add_mem a c, b.add d⟩
      | smul c _ _ p => obtain ⟨_, a, b⟩ := p; exact ⟨_, smul_mem _ c a, b.const_smul c⟩
    have leaf : v ∈ leafForms n := span_le.2 (by rintro _ ⟨h, k, -, -, rfl⟩; exact isLeafForm_monomial h k) g
    have fixed (γ) (m : γ ∈ A.Γ) : FixedBy γ.1 v := fun y => by
      clear f leaf
      induction g using span_induction with
      | mem _ h => obtain ⟨h, k, p, q, rfl⟩ := h; exact fixedBy_monomial (p.1 γ m) (fun i => (q i).1 γ m) y
      | zero => simp
      | add _ _ _ _ p q => simp [p, q]
      | smul _ _ _ p => simp [p]
    obtain ⟨O, o, r⟩ := A.extend (s m) (f.trans e)
    obtain ⟨β, good, one, supp⟩ := r 1
    refine ⟨β, ⟨good.1, ?_⟩, one.eventuallyEq_of_mem o⟩
    convert smul_mem_greens good.1 g using 1
    ext1 y
    by_cases z : β.1 y = 0
    · simp [cx, z]
    obtain ⟨_, e, γ, m, c, d, u, rfl⟩ := supp y z
    show cx β y • w y = cx β y • v y
    rw [← fixed γ m y, ← p.fixed γ m y, sub_eq_zero.1 (eq_zero_of_rescale (sub_mem leaf p.leaf) u (sub_eq_zero.2 e))]
  convert g
  ext1 x
  by_cases z : w x = 0
  · simp [z]
  obtain ⟨y, m, s⟩ := k x z
  simp [cx, ← apply_same i s, e y m]

end Atlas

end FormsAsCovers.Infinity.Norm
