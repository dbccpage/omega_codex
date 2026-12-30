import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicCochainMatrixUnits
open ArtinAllFields.EisensteinLadder

variable {n : ℕ} {Ω : Type} [Field Ω] {O : Type} [Ring O] [Algebra Ω O]

local notation "N" => Fin.last n

def rep (i : Fin (n+1)) : Fin (n+1) := if i = N then N else 0

theorem same_rep (i : Fin (n+1)) : Same i (rep i) := by
  unfold rep Same
  split_ifs with h
  · simp [h]
  · simp only [h, false_iff]
    intro h0
    apply h
    apply Fin.ext
    have := congrArg Fin.val h0
    have := i.isLt
    simp only [Fin.val_zero, Fin.val_last] at *
    omega

theorem same_rep' (i : Fin (n+1)) : Same (rep i) i := (same_rep i).symm

theorem rep_eq {i j : Fin (n+1)} (h : Same i j) : rep i = rep j := by
  unfold rep Same at *
  split_ifs <;> simp_all

structure Units (n : ℕ) (Ω O : Type) [Field Ω] [Ring O] [Algebra Ω O] where
  E : Fin (n+1) → Fin (n+1) → O
  ne : ∀ i j k l, j ≠ k → E i j * E k l = 0
  mul : ∀ i j l, Same i j ∨ Same j l → E i j * E j l = E i l
  zero : ∀ i j l, ¬ Same i j → ¬ Same j l → E i j * E j l = 0
  one : ∑ i, E i i = 1
  co : O →ₗ[Ω] Matrix (Fin (n+1)) (Fin (n+1)) Ω
  co_one : co 1 (Fin.last n) (Fin.last n) = 1
  sum_co : ∀ y, y = ∑ p : Full n, co y p.1 p.2 • E p.1 p.2

theorem Units.span (U : Units n Ω O) :
    Submodule.span Ω (Set.range fun p : Full n => U.E p.1 p.2) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  rw [U.sum_co y]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

def cob (G : O →ₗ[Ω] O →ₗ[Ω] Ω) : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω :=
  LinearMap.mk₂ Ω
    (fun a b => (G b).comp (LinearMap.mulRight Ω a) + (G a).comp (LinearMap.mulLeft Ω b) - G (a * b))
    (fun a a' b => by ext c; simp [mul_add, add_mul]; ring)
    (fun r a b => by ext c; simp; ring)
    (fun a b b' => by ext c; simp [mul_add, add_mul]; ring)
    (fun r a b => by ext c; simp; ring)

@[simp] theorem cob_apply (G : O →ₗ[Ω] O →ₗ[Ω] Ω) (a b c : O) :
    cob G a b c = G b (c * a) + G a (b * c) - G (a * b) c := rfl

def Coc (f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω) : Prop :=
  ∀ a b c y, f b c (y * a) - f (a * b) c y + f a (b * c) y - f a b (c * y) = 0

def Cyc (f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω) : Prop :=
  ∃ Q : O →ₗ[Ω] O →ₗ[Ω] Ω, (∀ a b, Q a b = Q b a) ∧
    ∀ a b c, f a b c + Q (a * b) c = f b c a + Q (b * c) a

theorem cocycle_coboundary_bilinear (G : O →ₗ[Ω] O →ₗ[Ω] Ω) : Coc (cob G) := by
  intro a b c y
  simp only [cob_apply, mul_assoc]
  ring

theorem Coc.sub {f f' : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω} (h : Coc f) (h' : Coc f') : Coc (f - f') := by
  intro a b c y
  simp only [LinearMap.sub_apply]
  linear_combination h a b c y - h' a b c y

theorem Coc.smul {f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω} (h : Coc f) (r : Ω) : Coc (r • f) := by
  intro a b c y
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linear_combination r * h a b c y

theorem Cyc.sub_cob {f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω} (h : Cyc f) (G : O →ₗ[Ω] O →ₗ[Ω] Ω) :
    Cyc (f - cob G) := by
  obtain ⟨Q, hs, hc⟩ := h
  refine ⟨Q - G - G.flip, fun a b => ?_, fun a b c => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.flip_apply]
    linear_combination hs a b
  · simp only [LinearMap.sub_apply, LinearMap.flip_apply, cob_apply]
    linear_combination hc a b c

variable (U : Units n Ω O)

def LeftNormal (f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω) : Prop :=
  ∀ k l, Same k l → ∀ c y, f (U.E k l) c y = 0

def Normal (f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω) : Prop :=
  ∀ k l, Same k l → ∀ c y, f (U.E k l) c y = 0 ∧ f c (U.E k l) y = 0

theorem exists_left {f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω} (hf : Coc f) :
    ∃ G, LeftNormal U (f - cob G) := by
  let G : O →ₗ[Ω] O →ₗ[Ω] Ω :=
    ∑ i, (f (U.E (rep i) i)).compl₂ (LinearMap.mulRight Ω (U.E i (rep i)))
  have hG : ∀ c y, G c y = ∑ i, f (U.E (rep i) i) c (y * U.E i (rep i)) := by
    intro c y; simp [G]
  refine ⟨G, fun k l hkl c y => ?_⟩
  have hr := rep_eq hkl
  have e : ∀ i, f (U.E k l) c (y * U.E i (rep i) * U.E (rep i) i)
      - f (U.E (rep i) i * U.E k l) c (y * U.E i (rep i))
      + f (U.E (rep i) i) (U.E k l * c) (y * U.E i (rep i))
      - f (U.E (rep i) i) (U.E k l) (c * (y * U.E i (rep i))) = 0 := fun i => hf _ _ _ _
  have e1 : ∑ i, f (U.E k l) c (y * U.E i (rep i) * U.E (rep i) i) = f (U.E k l) c y := by
    rw [← map_sum]
    congr 1
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => U.mul i (rep i) i (Or.inl (same_rep i)), U.one, mul_one]
  have e2 : ∑ i, f (U.E (rep i) i * U.E k l) c (y * U.E i (rep i)) = G c (y * U.E k l) := by
    rw [hG, Finset.sum_eq_single k, Finset.sum_eq_single l, U.mul _ _ _ (Or.inr hkl), mul_assoc,
      U.mul _ _ _ (Or.inl hkl), hr]
    all_goals first
      | (intro i _ hi; simp [mul_assoc, U.ne _ _ _ _ hi, U.ne _ _ _ _ (Ne.symm hi)])
      | simp
  have e3 : ∑ i, f (U.E (rep i) i) (U.E k l * c) (y * U.E i (rep i)) = G (U.E k l * c) y := (hG _ _).symm
  have e4 : ∑ i, f (U.E (rep i) i) (U.E k l) (c * (y * U.E i (rep i))) = G (U.E k l) (c * y) := by
    simp only [hG, mul_assoc]
  have := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n+1)))) rfl fun i _ => e i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2, e3, e4, Finset.sum_const_zero] at this
  simp only [LinearMap.sub_apply, cob_apply]
  linear_combination this

theorem exists_normal {f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω} (hf : Coc f) (hl : LeftNormal U f) :
    ∃ G, Normal U (f - cob G) := by
  let G : O →ₗ[Ω] O →ₗ[Ω] Ω :=
    ∑ i, (f.flip (U.E i (rep i))).compl₂ (LinearMap.mulLeft Ω (U.E (rep i) i))
  have hG : ∀ a y, G a y = ∑ i, f a (U.E i (rep i)) (U.E (rep i) i * y) := by
    intro a y; simp [G]
  refine ⟨G, fun k l hkl c y => ?_⟩
  have hr := rep_eq hkl
  have z : ∀ y, G (U.E k l) y = 0 := fun y => by simp [hG, hl k l hkl]
  constructor
  · have h : G (U.E k l * c) y = G c (y * U.E k l) := by
      rw [hG, hG]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hf (U.E k l) c (U.E i (rep i)) (U.E (rep i) i * y)
      rw [hl k l hkl, hl k l hkl, mul_assoc] at this
      linear_combination -this
    simp only [LinearMap.sub_apply, cob_apply, hl k l hkl, z, h]
    ring
  · have e : ∀ i, f (U.E k l) (U.E i (rep i)) (U.E (rep i) i * y * c)
        - f (c * U.E k l) (U.E i (rep i)) (U.E (rep i) i * y)
        + f c (U.E k l * U.E i (rep i)) (U.E (rep i) i * y)
        - f c (U.E k l) (U.E i (rep i) * (U.E (rep i) i * y)) = 0 := fun i => hf _ _ _ _
    have e1 : ∑ i, f (U.E k l) (U.E i (rep i)) (U.E (rep i) i * y * c) = 0 := by simp [hl k l hkl]
    have e2 : ∑ i, f (c * U.E k l) (U.E i (rep i)) (U.E (rep i) i * y) = G (c * U.E k l) y := (hG _ _).symm
    have e3 : ∑ i, f c (U.E k l * U.E i (rep i)) (U.E (rep i) i * y) = G c (U.E k l * y) := by
      rw [hG, Finset.sum_eq_single l, Finset.sum_eq_single k, U.mul _ _ _ (Or.inl hkl), ← mul_assoc,
        U.mul _ _ _ (Or.inr hkl), hr]
      all_goals first
        | (intro i _ hi; simp [← mul_assoc, U.ne _ _ _ _ hi, U.ne _ _ _ _ (Ne.symm hi)])
        | simp
    have e4 : ∑ i, f c (U.E k l) (U.E i (rep i) * (U.E (rep i) i * y)) = f c (U.E k l) y := by
      rw [← map_sum]
      congr 1
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i _ => U.mul i (rep i) i (Or.inl (same_rep i)), U.one, one_mul]
    have := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n+1)))) rfl fun i _ => e i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2, e3, e4, Finset.sum_const_zero] at this
    simp only [LinearMap.sub_apply, cob_apply, z]
    linear_combination -this

theorem eq_zero {f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω} (hf : Coc f) (hn : Normal U f)
    (h1 : (0 : Fin (n+1)) ≠ N → f (U.E 0 N) (U.E N 0) (U.E 0 0) = 0)
    (h2 : (0 : Fin (n+1)) ≠ N → f (U.E N 0) (U.E 0 N) (U.E N N) = 0) : f = 0 := by
  have R1 : ∀ k l, Same k l → ∀ a b y, f (U.E k l * a) b y = f a b (y * U.E k l) := by
    intro k l h a b y
    have := hf (U.E k l) a b y
    rw [(hn k l h _ _).1, (hn k l h _ _).1] at this
    linear_combination -this
  have R2 : ∀ k l, Same k l → ∀ a b y, f (a * U.E k l) b y = f a (U.E k l * b) y := by
    intro k l h a b y
    have := hf a (U.E k l) b y
    rw [(hn k l h _ _).1, (hn k l h _ _).2] at this
    linear_combination -this
  have R3 : ∀ k l, Same k l → ∀ a b y, f a (b * U.E k l) y = f a b (U.E k l * y) := by
    intro k l h a b y
    have := hf a b (U.E k l) y
    rw [(hn k l h _ _).2, (hn k l h _ _).2] at this
    linear_combination this
  refine LinearMap.ext_on U.span ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine LinearMap.ext_on U.span ?_
  rintro _ ⟨⟨k, l⟩, rfl⟩
  refine LinearMap.ext_on U.span ?_
  rintro _ ⟨⟨u, v⟩, rfl⟩
  simp only [LinearMap.zero_apply]
  by_cases hij : Same i j
  · exact (hn i j hij _ _).1
  by_cases hkl : Same k l
  · exact (hn k l hkl _ _).2
  have d : U.E i j = U.E i (rep i) * (U.E (rep i) (rep j) * U.E (rep j) j) := by
    rw [U.mul _ _ _ (Or.inr (same_rep' j)), U.mul _ _ _ (Or.inl (same_rep i))]
  rw [d, R1 _ _ (same_rep i), R2 _ _ (same_rep' j)]
  by_cases hjk : j = k
  · subst hjk
    have hil : Same i l := by unfold Same at *; tauto
    have d2 : U.E (rep j) j * U.E j l = U.E (rep j) (rep l) * U.E (rep l) l := by
      rw [U.mul _ _ _ (Or.inl (same_rep' j)), U.mul _ _ _ (Or.inr (same_rep' l))]
    rw [d2, R3 _ _ (same_rep' l)]
    by_cases hlu : l = u
    · subst hlu
      by_cases hvi : v = i
      · subst hvi
        rw [← mul_assoc, U.mul _ _ _ (Or.inl (same_rep' l)), U.mul _ _ _ (Or.inr (same_rep v)), ← rep_eq hil]
        by_cases hv : v = N
        · have hj : j ≠ N := fun h => hij (by simp [Same, hv, h])
          have h0 : (0 : Fin (n+1)) ≠ N := fun h => by
            have := (same_rep j)
            simp [rep, hj, Same, h] at this
          simp only [rep, hv, hj, if_true, if_false]
          exact h2 h0
        · have hj : j = N := by
            by_contra h; exact hij (by simp [Same, hv, h])
          have h0 : (0 : Fin (n+1)) ≠ N := fun h => by
            have := (same_rep v)
            simp [rep, hv, Same, h] at this
          simp only [rep, hv, hj, if_true, if_false]
          exact h1 h0
      · simp [U.ne _ _ _ _ hvi]
    · simp [← mul_assoc, U.ne _ _ _ _ hlu]
  · simp [U.ne _ _ _ _ hjk]

def Closes : Prop :=
  ((0 : Fin (n+1)) ≠ N → U.E 0 N = 0) ∨
  ∃ G, Normal U (cob G) ∧ ((0 : Fin (n+1)) ≠ N →
    cob G (U.E 0 N) (U.E N 0) (U.E 0 0) = 1 ∧ cob G (U.E N 0) (U.E 0 N) (U.E N N) = 1)

theorem exists_cob (hU : Closes U) {f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω} (hf : Coc f) (hc : Cyc f) :
    ∃ G, f = cob G := by
  obtain ⟨G₁, hG₁⟩ := exists_left U hf
  obtain ⟨G₂, hG₂⟩ := exists_normal U (hf.sub (cocycle_coboundary_bilinear G₁)) hG₁
  have hf2 := (hf.sub (cocycle_coboundary_bilinear G₁)).sub (cocycle_coboundary_bilinear G₂)
  obtain ⟨Q, hs, hq⟩ := (hc.sub_cob G₁).sub_cob G₂
  generalize hF : f - cob G₁ - cob G₂ = F at hG₂ hf2 hq
  have key : ∃ G, F = cob G := by
    have s0 : Same (0 : Fin (n+1)) 0 := Iff.rfl
    have sN : Same (N : Fin (n+1)) N := Iff.rfl
    rcases hU with hz | ⟨G, hn, hv⟩
    · refine ⟨0, ?_⟩
      rw [eq_zero U hf2 hG₂ (fun h => by simp [hz h]) (fun h => by simp [hz h])]
      ext; simp
    · let β : Ω := Q (U.E 0 N) (U.E N 0)
      have hb : (0 : Fin (n+1)) ≠ N →
          F (U.E 0 N) (U.E N 0) (U.E 0 0) = β ∧ F (U.E N 0) (U.E 0 N) (U.E N N) = β := by
        intro h
        have t1 : ¬ Same (0 : Fin (n+1)) N := by simp [Same, h]
        have t2 : ¬ Same (N : Fin (n+1)) 0 := by simp [Same, h]
        constructor
        · have := hq (U.E 0 N) (U.E N 0) (U.E 0 0)
          rw [U.zero _ _ _ t1 t2, U.mul _ _ _ (Or.inr s0), (hG₂ _ _ s0 _ _).2] at this
          simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at this
          rw [this, hs]
        · have := hq (U.E N 0) (U.E 0 N) (U.E N N)
          rw [U.zero _ _ _ t2 t1, U.mul _ _ _ (Or.inr sN), (hG₂ _ _ sN _ _).2] at this
          simpa [β] using this
      have := eq_zero U (hf2.sub ((cocycle_coboundary_bilinear G).smul β))
        (fun k l h c y => ⟨by simp [(hG₂ k l h c y).1, (hn k l h c y).1, -cob_apply],
          by simp [(hG₂ k l h c y).2, (hn k l h c y).2, -cob_apply]⟩)
        (fun h => by simp [(hb h).1, (hv h).1, -cob_apply]) (fun h => by simp [(hb h).2, (hv h).2, -cob_apply])
      refine ⟨β • G, ?_⟩
      rw [sub_eq_zero.1 this]
      ext; simp; ring
  obtain ⟨G, hG⟩ := key
  refine ⟨G₁ + G₂ + G, ?_⟩
  rw [← hF] at hG
  ext a b c
  have := congrArg (fun φ => φ a b c) hG
  simp at this ⊢
  linear_combination this

theorem trace_form (τ : O →ₗ[Ω] Ω) (h : ∀ a b, τ (a * b) = τ (b * a)) :
    ∃ a b : Ω, ∀ y, τ y = a * (U.co y).trace + b * U.co y N N := by
  refine ⟨τ (U.E 0 0), τ (U.E N N) - τ (U.E 0 0), fun y => ?_⟩
  have off : ∀ i j, i ≠ j → τ (U.E i j) = 0 := by
    intro i j hij
    rw [← U.mul i i j (Or.inl Iff.rfl), h, U.ne _ _ _ _ (Ne.symm hij), map_zero]
  have dia : ∀ i, i ≠ N → τ (U.E i i) = τ (U.E 0 0) := by
    intro i hi
    have := same_rep i
    simp only [rep, hi, if_false] at this
    rw [← U.mul i 0 i (Or.inl this), h, U.mul 0 i 0 (Or.inr this)]
  conv_lhs => rw [U.sum_co y]
  rw [map_sum, Fintype.sum_prod_type]
  calc (∑ i, ∑ j, τ (U.co y i j • U.E i j))
      = ∑ i, U.co y i i * τ (U.E i i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [off i j (Ne.symm hj)]) (by simp)]
        simp
    _ = ∑ i, (τ (U.E 0 0) * U.co y i i + (if i = N then (τ (U.E N N) - τ (U.E 0 0)) * U.co y i i else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = N
        · subst hi; simp; ring
        · simp [hi, dia i hi]; ring
    _ = _ := by simp [Finset.sum_add_distrib, Matrix.trace, Finset.mul_sum]

section Word
variable {Λ ι : Type} [Fintype ι] [DecidableEq ι]

theorem kills_sq {Γ : Type} [Monoid Γ] (X : Γ →* O) (κ : O ≃ₗ[Ω] (ι → Ω))
    (hspan : Submodule.span Ω (Set.range X) = ⊤) (c : Γ → ι → Ω) (hc : ∀ g, c g = κ (X g))
    (e : Γ → Ω) (h : ∀ g g', pairing c e g g' = 0) :
    ∃ σ : O →ₗ[Ω] MonoidAlgebra Ω Γ, (∀ a, MonoidAlgebra.lift Ω O Γ X (σ a) = a) ∧
      ∀ u v, MonoidAlgebra.lift Ω O Γ X u = 0 → MonoidAlgebra.lift Ω O Γ X v = 0 →
        (MonoidAlgebra.basis Γ Ω).constr Ω e (u * v) = 0 := by
  obtain ⟨s, p, -, hsp, hli⟩ := exists_linearIndependent' Ω (X : Γ → O)
  let b0 : Module.Basis s Ω O := Module.Basis.mk hli (by rw [hsp, hspan])
  let eq : s ≃ ι := b0.indexEquiv ((Pi.basisFun Ω ι).map κ.symm)
  let f : ι → Γ := fun a => p (eq.symm a)
  let bO : Module.Basis ι Ω O := b0.reindex eq
  have hbO : ∀ a, bO a = X (f a) := fun a => by simp [bO, b0, f]
  let π := MonoidAlgebra.lift Ω O Γ X
  let of' := MonoidAlgebra.of Ω Γ
  let σ : O →ₗ[Ω] MonoidAlgebra Ω Γ := bO.constr Ω fun a => of' (f a)
  have hπ : ∀ g, π (of' g) = X g := fun g => MonoidAlgebra.lift_of X g
  have hσ : ∀ a, π (σ a) = a := by
    have : π.toLinearMap.comp σ = LinearMap.id :=
      bO.ext fun a => by
        show π (σ (bO a)) = bO a
        rw [show σ (bO a) = of' (f a) from Module.Basis.constr_basis _ _ _ _, hπ, hbO]
    exact fun a => LinearMap.congr_fun this a
  refine ⟨σ, hσ, ?_⟩
  let el := (MonoidAlgebra.basis Γ Ω).constr Ω e
  have hel : ∀ g, el (of' g) = e g := fun g => by
    have : of' g = MonoidAlgebra.basis Γ Ω g := by simp [of']
    rw [this]; exact Module.Basis.constr_basis _ _ _ _
  let P : MonoidAlgebra Ω Γ →ₗ[Ω] MonoidAlgebra Ω Γ := LinearMap.id - σ.comp π.toLinearMap
  have hC : IsUnit (Matrix.of fun a => c (f a)) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    have := bO.linearIndependent.map' κ.toLinearMap (LinearMap.ker_eq_bot.2 κ.injective)
    have e0 : (Matrix.of fun a => c (f a)).row = κ.toLinearMap ∘ bO := funext fun a => by
      show c (f a) = κ (bO a)
      rw [hc, hbO]
    rw [e0]; exact this
  let tup : Γ → Option ι → Γ := fun g i => i.elim g f
  let d : Γ → Ω := fun g => rel c (tup g) none
  let z : Γ → MonoidAlgebra Ω Γ := fun g => ∑ i, rel c (tup g) i • of' (tup g i)
  have hd : ∀ g, d g ≠ 0 := by
    intro g hg
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hg
    have hs : (fun k => v (some k)) = 0 := by
      refine Matrix.mulVec_injective_iff_isUnit.2 hC ?_
      funext a
      have := congrFun hv0 (some a)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, tup] using this
    have hn : v none = 0 := by
      have := congrFun hv0 none
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, tup, congrFun hs] using this
    exact hv (funext fun i => by cases i with
      | none => exact hn
      | some a => exact congrFun hs a)
  have hrel : ∀ g k, ∑ i, rel c (tup g) i * c (tup g i) k = 0 := by
    intro g k
    let A : Matrix (Option ι) (Option ι) Ω := Matrix.of fun j a => a.elim 0 (c (tup g j))
    have e1 : ∀ i, rel c (tup g) i = A.cramer (Pi.single i 1) none := by
      intro i
      rw [Matrix.cramer_apply]
      unfold rel
      congr 1
      ext j a
      cases a <;> simp [A, Pi.single_apply]
    have e2 : A.cramer (fun i => c (tup g i) k) none = 0 := by
      rw [Matrix.cramer_apply]
      refine Matrix.det_zero_of_column_eq (i := none) (j := some k) (by simp) fun j => ?_
      simp [A]
    rw [← e2]
    conv_rhs => rw [pi_eq_sum_univ' (fun i => c (tup g i) k), map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hz : ∀ g, z g = d g • P (of' g) := by
    intro g
    have h0 : π (z g) = 0 := by
      apply κ.injective
      funext k
      simpa [z, map_sum, hπ, ← hc] using hrel g k
    have hPf : ∀ a, P (of' (f a)) = 0 := fun a => by
      simp [P, hπ, ← hbO, σ]
    have : P (z g) = z g := by simp [P, h0]
    rw [← this]
    simp [z, d, Fintype.sum_option, tup, hPf]
  have key : ∀ g g', el (P (of' g) * P (of' g')) = 0 := by
    intro g g'
    have : el (z g * z g') = 0 := by
      rw [← h (tup g) (tup g')]
      simp only [z, pairing, onRel, Finset.sum_mul, Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm, ← map_mul, map_smul, hel, smul_eq_mul]
    rw [hz, hz, smul_mul_smul_comm, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (hd g) (hd g'))
  intro u v hu hv
  have B : ((LinearMap.mul Ω (MonoidAlgebra Ω Γ)).compl₁₂ P P).compr₂ el = 0 := by
    refine (MonoidAlgebra.basis Γ Ω).ext fun g => (MonoidAlgebra.basis Γ Ω).ext fun g' => ?_
    simpa [of'] using key g g'
  have := LinearMap.congr_fun (LinearMap.congr_fun B u) v
  simpa [P, π, hu, hv] using this

variable (X : FreeMonoid Λ →* O) (κ : O ≃ₗ[Ω] (ι → Ω))

theorem inner (hU : Closes U) (hspan : Submodule.span Ω (Set.range X) = ⊤)
    (c : FreeMonoid Λ → ι → Ω) (hc : ∀ g, c g = κ (X g))
    (e : FreeMonoid Λ → Ω) (he : IsTrace e) (h : ∀ g g', pairing c e g g' = 0) :
    ∃ (a b : Ω) (D : Λ → ι → Ω), ∀ w : List Λ,
      e (.ofList w) = a * (U.co (X (.ofList w))).trace + b * U.co (X (.ofList w)) N N +
        ∑ i : Fin w.length, ∑ j, D w[i] j * c (.ofList (w.drop (i + 1) ++ w.take i)) j := by
  obtain ⟨σ₀, hσ₀, hI⟩ := kills_sq X κ hspan c hc e h
  set π := MonoidAlgebra.lift Ω O (FreeMonoid Λ) X with hπdef
  set el := (MonoidAlgebra.basis (FreeMonoid Λ) Ω).constr Ω e with heldef
  let of' := MonoidAlgebra.of Ω (FreeMonoid Λ)
  have hπ : ∀ g, π (of' g) = X g := fun g => MonoidAlgebra.lift_of X g
  have hel : ∀ g, el (of' g) = e g := fun g => by
    have : of' g = MonoidAlgebra.basis (FreeMonoid Λ) Ω g := by simp [of']
    rw [this]; exact Module.Basis.constr_basis _ _ _ _
  have tr : ∀ u v, el (u * v) = el (v * u) := by
    have : (LinearMap.mul Ω (MonoidAlgebra Ω (FreeMonoid Λ))).compr₂ el
        = ((LinearMap.mul Ω (MonoidAlgebra Ω (FreeMonoid Λ))).flip).compr₂ el := by
      refine (MonoidAlgebra.basis _ Ω).ext fun g => (MonoidAlgebra.basis _ Ω).ext fun g' => ?_
      have e1 := hel (g * g')
      have e2 := hel (g' * g)
      rw [map_mul] at e1 e2
      simpa [of'] using e1.trans ((he g g').trans e2.symm)
    exact fun u v => LinearMap.congr_fun (LinearMap.congr_fun this u) v
  let σ : O →ₗ[Ω] MonoidAlgebra Ω (FreeMonoid Λ) :=
    { toFun := fun y => σ₀ y + U.co y N N • (1 - σ₀ 1)
      map_add' := fun y y' => by simp [add_smul]; abel
      map_smul' := fun r y => by simp [mul_smul, smul_add] }
  have hσ : ∀ y, π (σ y) = y := fun y => by simp [σ, hσ₀]
  have hσ1 : σ 1 = 1 := by simp [σ, U.co_one]
  have kill2 : ∀ u v w, π u = 0 → π v = 0 → el (u * v * w) = 0 := fun u v w hu hv => by
    rw [mul_assoc]; exact hI u (v * w) hu (by simp [hv])
  let f : O →ₗ[Ω] O →ₗ[Ω] O →ₗ[Ω] Ω :=
    LinearMap.mk₂ Ω (fun a b => el.comp ((LinearMap.mulLeft Ω (σ a * σ b - σ (a * b))).comp σ))
      (fun a a' b => by ext c; simp [add_mul, sub_mul]; ring)
      (fun r a b => by ext c; simp [sub_mul]; ring)
      (fun a b b' => by ext c; simp [add_mul, mul_add, sub_mul]; ring)
      (fun r a b => by ext c; simp [sub_mul]; ring)
  have hf : ∀ a b c, f a b c = el ((σ a * σ b - σ (a * b)) * σ c) := fun a b c => rfl
  have hmul : ∀ u a b, π u = 0 → el (u * σ (a * b)) = el (u * (σ a * σ b)) := by
    intro u a b hu
    rw [← sub_eq_zero, ← map_sub, ← mul_sub]
    exact hI _ _ hu (by simp [hσ])
  have hK : ∀ a b, π (σ a * σ b - σ (a * b)) = 0 := fun a b => by simp [hσ]
  have coc : Coc f := by
    intro a b c y
    simp only [hf]
    rw [hmul _ y a (hK b c), ← mul_assoc, tr (_ * σ y) (σ a), hmul _ c y (hK a b),
      ← map_sub el, ← map_add el, ← map_sub el, mul_assoc a b c]
    rw [← map_zero el]
    congr 1
    noncomm_ring
  let Q : O →ₗ[Ω] O →ₗ[Ω] Ω := ((LinearMap.mul Ω (MonoidAlgebra Ω (FreeMonoid Λ))).compl₁₂ σ σ).compr₂ el
  have hQ : ∀ a b, Q a b = el (σ a * σ b) := fun a b => rfl
  have cyc : Cyc f := by
    refine ⟨Q, fun a b => by rw [hQ, hQ, tr], fun a b c => ?_⟩
    simp only [hf, hQ, sub_mul, map_sub, sub_add_cancel]
    rw [mul_assoc, tr]
  obtain ⟨G, hG⟩ := exists_cob U hU coc cyc
  have hfG : ∀ a b c, f a b c = G b (c * a) + G a (b * c) - G (a * b) c := fun a b c => by rw [hG, cob_apply]
  have hG1 : ∀ y, G 1 y = 0 := fun y => by
    have := hfG 1 1 y
    rw [hf, hσ1] at this
    simp [hσ1] at this
    linear_combination -this
  let τ : O →ₗ[Ω] Ω := el.comp σ - G.flip 1
  have hτ : ∀ a b, τ (a * b) = τ (b * a) := by
    intro a b
    have e1 := hfG a b 1
    have e2 := hfG b a 1
    simp only [hf, hσ1, mul_one, one_mul, map_sub] at e1 e2
    simp only [τ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    linear_combination -e1 + e2 + tr (σ a) (σ b)
  obtain ⟨a₀, b₀, hab⟩ := trace_form U τ hτ
  let Φ : FreeMonoid Λ → O → Ω := fun g y => el ((of' g - σ (X g)) * σ y) + G (X g) y
  have hK' : ∀ g, π (of' g - σ (X g)) = 0 := fun g => by simp [hπ, hσ]
  have hΦ : ∀ g g' y, Φ (g * g') y = Φ g (X g' * y) + Φ g' (y * X g) := by
    intro g g' y
    have e0 := hfG (X g) (X g') y
    rw [hf] at e0
    have e2 := hmul _ (X g') y (hK' g)
    have e3 := hmul _ y (X g) (hK' g')
    have e4 := kill2 _ _ (σ y) (hK' g) (hK' g')
    have e5 := tr (σ (X g)) ((of' g' - σ (X g')) * σ y)
    have e : of' (g * g') - σ (X (g * g')) =
        (of' g - σ (X g)) * (of' g' - σ (X g')) + (of' g - σ (X g)) * σ (X g')
        + σ (X g) * (of' g' - σ (X g')) + (σ (X g) * σ (X g') - σ (X g * X g')) := by
      rw [map_mul, map_mul]; noncomm_ring
    simp only [Φ]
    rw [e, map_mul X]
    simp only [add_mul, map_add, mul_assoc] at e2 e3 e4 e5 e0 ⊢
    linear_combination e0 + e4 - e2 - e3 + e5
  have hΦ1 : ∀ y, Φ 1 y = 0 := fun y => by simp [Φ, hσ1, hG1, map_one]
  have hword : ∀ w : List Λ, ∀ y, Φ (.ofList w) y = ∑ i : Fin w.length,
      Φ (.of w[i]) (X (.ofList (w.drop (i + 1))) * y * X (.ofList (w.take i))) := by
    intro w
    induction w with
    | nil => intro y; simpa using hΦ1 y
    | cons l w ih =>
      intro y
      rw [FreeMonoid.ofList_cons, hΦ, ih]
      simp only [List.length_cons, Fin.sum_univ_succ]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [FreeMonoid.ofList_cons, mul_assoc]
  refine ⟨a₀, b₀, fun lt j => Φ (.of lt) (κ.symm (Pi.single j 1)), fun w => ?_⟩
  have e0 : Φ (.ofList w) 1 = e (.ofList w) - τ (X (.ofList w)) := by
    simp only [Φ, τ, hσ1, mul_one, map_sub, hel, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    ring
  rw [← hab, ← sub_eq_iff_eq_add', ← e0, hword]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_one, ← map_mul, ← FreeMonoid.ofList_append]
  simp only [hc]
  generalize X (.ofList (w.drop (↑i + 1) ++ w.take ↑i)) = q
  conv_lhs => rw [← κ.symm_apply_apply q, pi_eq_sum_univ' (κ q)]
  let L : O →ₗ[Ω] Ω := el.comp ((LinearMap.mulLeft Ω (of' (.of w[i]) - σ (X (.of w[i])))).comp σ) + G (X (.of w[i]))
  change L _ = _
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Word

section Inst
open Cone

def unit (i j : Fin (n+1)) : Cone n (0 : Ω) := ⟨Matrix.single i j 1⟩

theorem unit_mul (i j : Fin (n+1)) (a : Cone n (0 : Ω)) (p q : Fin (n+1)) :
    (unit i j * a).m p q = if p = i then coneStructureConst (0 : Ω) i j q * a.m j q else 0 := by
  simp only [mul_m, unit, Matrix.single_apply]
  by_cases h : p = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem mul_unit (i j : Fin (n+1)) (a : Cone n (0 : Ω)) (p q : Fin (n+1)) :
    (a * unit i j).m p q = if q = j then coneStructureConst (0 : Ω) p i j * a.m p i else 0 := by
  simp only [mul_m, unit, Matrix.single_apply]
  by_cases h : q = j
  · subst h; simp
  · simp [h, Ne.symm h]

def fullUnits (n : ℕ) (Ω : Type) [Field Ω] : Units n Ω (Cone n (0 : Ω)) where
  E := unit
  ne i j k l h := by ext p q; rw [unit_mul]; simp [unit, Ne.symm h]
  mul i j l h := by
    ext p q
    rw [unit_mul]
    have hw : coneStructureConst (0 : Ω) i j l = 1 := by
      unfold coneStructureConst; rw [if_neg]; unfold Same at *; tauto
    by_cases hp : p = i <;> by_cases hq : q = l <;>
      simp [unit, hp, hq, Ne.symm, hw, eq_comm]
  zero i j l h h' := by
    ext p q
    rw [unit_mul]
    have hw : coneStructureConst (0 : Ω) i j l = 0 := by
      unfold coneStructureConst; rw [if_pos]; unfold Same at *; tauto
    by_cases hp : p = i
    · by_cases hq : q = l
      · simp [hp, hq, hw]
      · simp [unit, hp, Matrix.single_apply, Ne.symm hq]
    · simp [hp]
  one := by
    apply m_injective
    ext p q
    let mh : Cone n (0 : Ω) →+ Matrix (Fin (n+1)) (Fin (n+1)) Ω :=
      AddMonoidHom.mk' Cone.m fun _ _ => rfl
    show mh (∑ i, unit i i) p q = _
    rw [map_sum, Matrix.sum_apply]
    rw [Finset.sum_eq_single p (fun i _ hi => by simp [mh, unit, Matrix.single_apply, hi]) (by simp)]
    simp [mh, unit, Matrix.single_apply, Matrix.one_apply]
  co := { toFun := Cone.m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  co_one := by simp
  sum_co y := by
    apply m_injective
    let mh : Cone n (0 : Ω) →+ Matrix (Fin (n+1)) (Fin (n+1)) Ω :=
      AddMonoidHom.mk' Cone.m fun _ _ => rfl
    show _ = mh (∑ p : Full n, y.m p.1 p.2 • unit p.1 p.2)
    rw [map_sum, Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single y.m]
    simp [mh, unit, Matrix.smul_single]

def bc (n : ℕ) (Ω : Type) [Field Ω] : Cone n (0 : Ω) →ₗ[Ω] Cone n (0 : Ω) →ₗ[Ω] Ω :=
  LinearMap.mk₂ Ω (fun a y => ∑ p, if p = Fin.last n then 0 else a.m p (Fin.last n) * y.m (Fin.last n) p)
    (fun a a' y => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp [add_mul])
    (fun r a y => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp [mul_assoc])
    (fun a y y' => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp [mul_add])
    (fun r a y => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp [mul_left_comm])

theorem lastColumnRowForm_apply (a y : Cone n (0 : Ω)) :
    bc n Ω a y = ∑ p, if p = Fin.last n then 0 else a.m p (Fin.last n) * y.m (Fin.last n) p := rfl

theorem full_closes : Closes (fullUnits n Ω) := by
  refine Or.inr ⟨bc n Ω, fun i j h c y => ?_, fun h => ?_⟩
  · have z : ∀ w, bc n Ω (unit i j) w = 0 := by
      intro w
      rw [lastColumnRowForm_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hp
      · rfl
      · simp only [unit, Matrix.single_apply]
        rw [if_neg, zero_mul]
        rintro ⟨rfl, hj⟩
        exact hp (h.2 hj)
    constructor
    · simp only [cob_apply, fullUnits, z, lastColumnRowForm_apply, unit_mul, mul_unit, add_zero]
      by_cases hi : i = Fin.last n
      · have hj := h.1 hi
        subst hi; subst hj
        simp [ite_and]
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero] <;>
          (intro p _; by_cases hp : p = Fin.last n <;> simp [hp])
      · have hj : j ≠ Fin.last n := fun e => hi (h.2 e)
        simp [coneStructureConst, Same, hi, hj, Ne.symm hi, Ne.symm hj, ite_and]
        rw [Finset.sum_eq_single j, Finset.sum_eq_single i] <;> simp_all
    · simp only [cob_apply, fullUnits, z, lastColumnRowForm_apply, unit_mul, mul_unit, zero_add]
      by_cases hi : i = Fin.last n
      · have hj := h.1 hi
        subst hi; subst hj
        refine sub_eq_zero.2 (Finset.sum_congr rfl fun p _ => ?_)
        by_cases hp : p = Fin.last n <;> simp [coneStructureConst, Same, hp]
      · have hj : j ≠ Fin.last n := fun e => hi (h.2 e)
        simp [coneStructureConst, Same, hi, hj, Ne.symm hi, Ne.symm hj]
  · simp only [cob_apply, fullUnits, lastColumnRowForm_apply, unit_mul, mul_unit]
    constructor <;>
      simp [unit, coneStructureConst, Same, h, Ne.symm h, Matrix.single_apply, ite_and]
    · rw [Finset.sum_eq_single 0] <;> simp_all
    · rw [Finset.sum_eq_single 0, Finset.sum_eq_zero] <;> simp_all [eq_comm]

def mm (n : ℕ) (Ω : Type) [Field Ω] : Subalgebra Ω (Cone n (0 : Ω)) where
  carrier := {a | ∀ i k, ¬ Same i k → a.m i k = 0}
  mul_mem' := fun {a b} ha hb i k h => by
    rw [mul_m]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : Same i j
    · have hjk : ¬ Same j k := fun hjk => h (hij.trans hjk)
      simp [hb j k hjk]
    · simp [ha i j hij]
  add_mem' := fun {a b} ha hb i k h => by simp [ha i k h, hb i k h]
  algebraMap_mem' r := fun i k h => by
    rw [Algebra.algebraMap_eq_smul_one]
    have : i ≠ k := by rintro rfl; exact h Iff.rfl
    simp [this]

def proj (n : ℕ) (Ω : Type) [Field Ω] : Cone n (0 : Ω) →ₐ[Ω] mm n Ω where
  toFun a := ⟨⟨Matrix.of fun i k => if Same i k then a.m i k else 0⟩, fun i k h => by simp [h]⟩
  map_one' := by
    refine Subtype.ext (m_injective ?_); ext i k
    by_cases h : i = k
    · subst h; simp [Same]
    · simp [h]
  map_mul' a b := by
    refine Subtype.ext (m_injective ?_); ext i k
    simp only [MulMemClass.coe_mul, mul_m, Matrix.of_apply]
    by_cases h : Same i k
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : Same i j
      · simp [hij, show Same j k from hij.symm.trans h]
      · simp [coneStructureConst, h, hij]
    · rw [if_neg h, Finset.sum_eq_zero]
      intro j _
      by_cases hij : Same i j
      · simp [show ¬ Same j k from fun hjk => h (hij.trans hjk)]
      · simp [hij]
  map_zero' := by refine Subtype.ext (m_injective ?_); ext i k; simp
  map_add' a b := by
    refine Subtype.ext (m_injective ?_); ext i k
    by_cases h : Same i k <;> simp [h]
  commutes' r := by
    refine Subtype.ext (m_injective ?_); ext i k
    simp only [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.of_apply]
    by_cases h : i = k
    · subst h; simp [Same]
    · simp [h]

theorem proj_m (a : Cone n (0 : Ω)) (i k : Fin (n+1)) :
    (proj n Ω a).1.m i k = if Same i k then a.m i k else 0 := rfl

theorem proj_fix (a : mm n Ω) : proj n Ω a.1 = a := by
  refine Subtype.ext (m_injective ?_); ext i k
  rw [proj_m]; split_ifs with h
  · rfl
  · exact (a.2 i k h).symm

def leviUnits (n : ℕ) (Ω : Type) [Field Ω] : Units n Ω (mm n Ω) where
  E i j := proj n Ω (unit i j)
  ne i j k l h := by rw [← map_mul, show unit i j * unit k l = (0 : Cone n (0:Ω)) from (fullUnits n Ω).ne i j k l h, map_zero]
  mul i j l h := by rw [← map_mul, show unit i j * unit j l = (unit i l : Cone n (0:Ω)) from (fullUnits n Ω).mul i j l h]
  zero i j l h h' := by rw [← map_mul, show unit i j * unit j l = (0 : Cone n (0:Ω)) from (fullUnits n Ω).zero i j l h h', map_zero]
  one := by rw [← map_sum, show ∑ i, unit i i = (1 : Cone n (0:Ω)) from (fullUnits n Ω).one, map_one]
  co := (fullUnits n Ω).co.comp (mm n Ω).val.toLinearMap
  co_one := by simp [fullUnits]
  sum_co y := by
    conv_lhs => rw [← proj_fix y, (fullUnits n Ω).sum_co y.1, map_sum]
    simp [fullUnits]

theorem levi_closes : Closes (leviUnits n Ω) := by
  refine Or.inl fun h => ?_
  refine Subtype.ext (m_injective ?_); ext i k
  show (proj n Ω (unit 0 (Fin.last n))).1.m i k = _
  rw [proj_m]
  split_ifs with hs
  · simp only [unit, ZeroMemClass.coe_zero, zero_m, Matrix.zero_apply, Matrix.single_apply]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h (hs.2 rfl)
  · simp

variable {Λ : Type}

def fullCoord (n : ℕ) (Ω : Type) [Field Ω] : Cone n (0 : Ω) ≃ₗ[Ω] (Full n → Ω) where
  toFun a p := a.m p.1 p.2
  invFun v := ⟨Matrix.of fun i k => v (i, k)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def leviCoord (n : ℕ) (Ω : Type) [Field Ω] : mm n Ω ≃ₗ[Ω] (Levi n → Ω) where
  toFun a p := a.1.m p.1.1 p.1.2
  invFun v := ⟨⟨Matrix.of fun i k => if h : Same i k then v ⟨(i, k), h⟩ else 0⟩, fun i k h => by simp [h]⟩
  left_inv a := by
    refine Subtype.ext (m_injective ?_); ext i k
    by_cases h : Same i k
    · simp [h]
    · simp [h, a.2 i k h]
  right_inv v := by funext p; simp [p.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem span_top (x : ConeRepresentation n (FreeMonoid Λ) Ω) (hx : ∃ f, frameDet (ArtinAllFields.EisensteinLadder.full x) f ≠ 0) :
    Submodule.span Ω (Set.range x) = ⊤ := by
  obtain ⟨f, hf⟩ := hx
  have h : LinearIndependent Ω (fun a => x (f a)) := by
    refine LinearIndependent.of_comp (fullCoord n Ω).toLinearMap ?_
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hf))
  have hd : Fintype.card (Full n) = Module.finrank Ω (Cone n (0 : Ω)) := by
    rw [(fullCoord n Ω).finrank_eq, Module.finrank_fintype_fun_eq_card]
  refine eq_top_iff.2 ((h.span_eq_top_of_card_eq_finrank hd).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨a, rfl⟩; exact ⟨f a, rfl⟩

theorem inner_full (x : ConeRepresentation n (FreeMonoid Λ) Ω) (hx : ∃ f, frameDet (ArtinAllFields.EisensteinLadder.full x) f ≠ 0)
    {e : FreeMonoid Λ → Ω} (he : IsTrace e) (h : ∀ g g', pairing (ArtinAllFields.EisensteinLadder.full x) e g g' = 0) :
    ∃ (a b : Ω) (D : Λ → Full n → Ω), ∀ w : List Λ,
      e (.ofList w) = a * (x (.ofList w)).m.trace + b * (x (.ofList w)).m (Fin.last n) (Fin.last n) +
        ∑ i : Fin w.length, ∑ j, D w[i] j * ArtinAllFields.EisensteinLadder.full x (.ofList (w.drop (i + 1) ++ w.take i)) j :=
  inner (fullUnits n Ω) x (fullCoord n Ω) full_closes (span_top x hx) (ArtinAllFields.EisensteinLadder.full x) (fun _ => rfl) e he h

theorem inner_levi (x : ConeRepresentation n (FreeMonoid Λ) Ω) (hx : ∃ f, frameDet (ArtinAllFields.EisensteinLadder.full x) f ≠ 0)
    {e : FreeMonoid Λ → Ω} (he : IsTrace e) (h : ∀ g g', pairing (levi x) e g g' = 0) :
    ∃ (a b : Ω) (D : Λ → Levi n → Ω), ∀ w : List Λ,
      e (.ofList w) = a * (x (.ofList w)).m.trace + b * (x (.ofList w)).m (Fin.last n) (Fin.last n) +
        ∑ i : Fin w.length, ∑ j, D w[i] j * levi x (.ofList (w.drop (i + 1) ++ w.take i)) j := by
  let X : FreeMonoid Λ →* mm n Ω := (proj n Ω).toMonoidHom.comp x
  have hX : ∀ g i k, Same i k → (X g).1.m i k = (x g).m i k := fun g i k h => if_pos h
  have hs : Submodule.span Ω (Set.range X) = ⊤ := by
    have : Set.range X = (proj n Ω).toLinearMap '' Set.range x := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, span_top x hx, Submodule.map_top, LinearMap.range_eq_top]
    exact fun a => ⟨a.1, proj_fix a⟩
  obtain ⟨a, b, D, hD⟩ := inner (leviUnits n Ω) X (leviCoord n Ω) levi_closes hs (levi x)
    (fun g => funext fun p => (hX g _ _ p.2).symm) e he h
  refine ⟨a, b, D, fun w => ?_⟩
  rw [hD w]
  congr 2
  · congr 1
    exact Finset.sum_congr rfl fun i _ => hX _ i i Iff.rfl
  · congr 1
    exact hX _ _ _ Iff.rfl

end Inst
end ArtinAllFieldsProofs.CyclicCochainMatrixUnits
