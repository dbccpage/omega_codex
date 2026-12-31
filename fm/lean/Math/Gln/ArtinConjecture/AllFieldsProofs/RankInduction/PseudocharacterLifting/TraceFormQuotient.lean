import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PseudocharacterLifting.PartialFrobeniusSum
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.NyssenRouquierDualNumbers
open ArtinAllFields.EF.RankInduction₂

section Map
variable {R : Type} [CommRing R]

theorem fs_map {M N : Type} [Mul M] [Mul N] (T : N → R) (φ : M → N) (hφ : ∀ a b, φ (a * b) = φ a * φ b) :
    ∀ (m : ℕ) (g : Fin m → M), frobSum T m (fun i => φ (g i)) = frobSum (fun x => T (φ x)) m g := by
  intro m
  induction m with
  | zero => intro g; simp [frobSum]
  | succ m ih =>
    intro g
    simp only [frobSum]
    have ht : Fin.tail (fun i => φ (g i)) = fun i => φ (Fin.tail g i) := rfl
    rw [ht, ih]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : Function.update (fun j => φ (Fin.tail g j)) i (φ (g 0) * φ (g i.succ)) =
        fun j => φ (Function.update (Fin.tail g) i (g 0 * g i.succ) j) := by
      funext j
      by_cases h : j = i
      · subst h; simp [hφ]
      · simp [Function.update_of_ne h]
    rw [hu, ih]
end Map

section GA
variable {G R : Type} [Group G] [CommRing R] (Dg : G → R)

noncomputable def GroupAlgebraLinearForm : MonoidAlgebra R G →ₗ[R] R :=
  (Finsupp.linearCombination R Dg) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem Dh_single_eq_mul (g : G) (r : R) : GroupAlgebraLinearForm Dg (MonoidAlgebra.single g r) = r * Dg g := by
  simp [GroupAlgebraLinearForm, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

theorem Dh_mul_comm (hc : ∀ g h, Dg (g * h) = Dg (h * g)) (x y : MonoidAlgebra R G) :
    GroupAlgebraLinearForm Dg (x * y) = GroupAlgebraLinearForm Dg (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, mul_add, map_add, map_add, hx, hx']
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [add_mul, mul_add, map_add, map_add, hy, hy']
    | single h s =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, Dh_single_eq_mul, Dh_single_eq_mul, hc, mul_comm r]

theorem fs_single (m : ℕ) (g : Fin m → G) :
    frobSum (GroupAlgebraLinearForm Dg) m (fun i => MonoidAlgebra.single (g i) (1 : R)) = frobSum Dg m g := by
  rw [fs_map (GroupAlgebraLinearForm Dg) (fun x => MonoidAlgebra.single x (1 : R))
    (fun a b => by rw [MonoidAlgebra.single_mul_single, one_mul])]
  simp only [Dh_single_eq_mul, one_mul]

theorem fs_vanish (hc : ∀ g h, Dg (g * h) = Dg (h * g)) (n : ℕ)
    (H : ∀ g : Fin (n + 1) → G, frobSum Dg (n + 1) g = 0) :
    ∀ a : Fin (n + 1) → MonoidAlgebra R G, frobSum (GroupAlgebraLinearForm Dg) (n + 1) a = 0 := by
  have key : ∀ j : ℕ, ∀ a : Fin (n + 1) → MonoidAlgebra R G,
      (∀ i : Fin (n + 1), j ≤ i.val → ∃ x, a i = MonoidAlgebra.single x 1) → frobSum (GroupAlgebraLinearForm Dg) (n + 1) a = 0 := by
    intro j
    induction j with
    | zero =>
      intro a ha
      choose g hg using fun i => ha i (Nat.zero_le _)
      have : a = fun i => MonoidAlgebra.single (g i) (1 : R) := funext hg
      rw [this, fs_single, H]
    | succ j ih =>
      intro a ha
      by_cases hj : j < n + 1
      · set J : Fin (n + 1) := ⟨j, hj⟩
        have e : frobSum (GroupAlgebraLinearForm Dg) (n + 1) a = GroupAlgebraLinearForm Dg (a J * W (GroupAlgebraLinearForm Dg) n (Fin.removeNth J a)) := by
          conv_lhs => rw [← Function.update_eq_self J a]
          rw [fs_update _ (Dh_mul_comm Dg hc), hole _ (Dh_mul_comm Dg hc)]
        rw [e]
        have hs : ∀ x : G, ∀ r : R, GroupAlgebraLinearForm Dg (MonoidAlgebra.single x r * W (GroupAlgebraLinearForm Dg) n (Fin.removeNth J a)) = 0 := by
          intro x r
          have : MonoidAlgebra.single x r = r • MonoidAlgebra.single x (1 : R) := by
            rw [MonoidAlgebra.smul_single', mul_one]
          rw [this, smul_mul_assoc, map_smul, ← hole _ (Dh_mul_comm Dg hc), ← Fin.removeNth_update J (MonoidAlgebra.single x (1 : R)) a,
            ← fs_update _ (Dh_mul_comm Dg hc)]
          rw [ih]
          · simp
          · intro i hi
            by_cases h : i = J
            · subst h; exact ⟨x, by simp⟩
            · simp only [Function.update_of_ne h]
              refine ha i ?_
              have : i.val ≠ j := fun e => h (Fin.ext e)
              omega
        generalize a J = z
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add z z' hz hz' => rw [add_mul, map_add, hz, hz', add_zero]
        | single x r => exact hs x r
      · exact ih a fun i hi => ha i (by omega)
  exact fun a => key (n + 1) a fun i hi => absurd i.isLt (by omega)
end GA

section Quot
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] (D : A →ₗ[R] R) (hD : ∀ x y, D (x * y) = D (y * x))

def con : RingCon A where
  r a b := ∀ x, D (x * a) = D (x * b)
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h1 h2 x => (h1 x).trans (h2 x)⟩
  add' h1 h2 x := by rw [mul_add, mul_add, map_add, map_add, h1, h2]
  mul' {a b c d} h1 h2 x := by
    calc D (x * (a * c)) = D (x * a * c) := by rw [mul_assoc]
      _ = D (x * a * d) := h2 (x * a)
      _ = D (d * (x * a)) := hD _ _
      _ = D (d * x * a) := by rw [mul_assoc]
      _ = D (d * x * b) := h1 (d * x)
      _ = D (b * (d * x)) := hD _ _
      _ = D (b * d * x) := by rw [mul_assoc]
      _ = D (x * (b * d)) := hD _ _

theorem con_apply (a b : A) : con D hD a b ↔ ∀ x, D (x * a) = D (x * b) := Iff.rfl

theorem mk_eq_iff (a b : A) : (con D hD).mkₐ R a = (con D hD).mkₐ R b ↔ ∀ x, D (x * a) = D (x * b) := by
  rw [RingCon.mkₐ_apply, RingCon.mkₐ_apply, RingCon.eq]; rfl

noncomputable def QuotientTraceForm : (con D hD).Quotient →ₗ[R] R where
  toFun b := D (Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD)) b)
  map_add' b b' := by
    have s := Function.surjInv_eq (RingCon.mkₐ_surjective (α := R) (con D hD))
    have e : (con D hD).mkₐ R (Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD)) (b + b')) =
        (con D hD).mkₐ R (Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD)) b +
          Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD)) b') := by rw [s, map_add, s, s]
    have := (mk_eq_iff D hD _ _).1 e 1
    simpa only [one_mul, map_add] using this
  map_smul' r b := by
    have s := Function.surjInv_eq (RingCon.mkₐ_surjective (α := R) (con D hD))
    have e : (con D hD).mkₐ R (Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD)) (r • b)) =
        (con D hD).mkₐ R (r • Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD)) b) := by rw [s, map_smul, s]
    have := (mk_eq_iff D hD _ _).1 e 1
    simpa only [one_mul, map_smul, RingHom.id_apply] using this

theorem quotientTraceForm_apply (b : (con D hD).Quotient) :
    QuotientTraceForm D hD b = D (Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD)) b) := rfl

theorem quotientTraceForm_mk (a : A) : QuotientTraceForm D hD ((con D hD).mkₐ R a) = D a := by
  rw [quotientTraceForm_apply]
  have s := Function.surjInv_eq (RingCon.mkₐ_surjective (α := R) (con D hD)) ((con D hD).mkₐ R a)
  have := (mk_eq_iff D hD _ _).1 s 1
  simpa only [one_mul] using this

theorem Dq_mul_comm (x y : (con D hD).Quotient) : QuotientTraceForm D hD (x * y) = QuotientTraceForm D hD (y * x) := by
  obtain ⟨a, rfl⟩ := RingCon.mkₐ_surjective (α := R) (con D hD) x
  obtain ⟨b, rfl⟩ := RingCon.mkₐ_surjective (α := R) (con D hD) y
  rw [← map_mul, ← map_mul, quotientTraceForm_mk, quotientTraceForm_mk, hD]

theorem eq_zero_of_Dq_mul_eq_zero (w : (con D hD).Quotient) (h : ∀ x, QuotientTraceForm D hD (x * w) = 0) : w = 0 := by
  obtain ⟨a, rfl⟩ := RingCon.mkₐ_surjective (α := R) (con D hD) w
  rw [← map_zero ((con D hD).mkₐ R), mk_eq_iff]
  intro x
  have := h ((con D hD).mkₐ R x)
  rw [← map_mul, quotientTraceForm_mk] at this
  simp [this]

theorem fs_quot (m : ℕ) (a : Fin m → A) :
    frobSum (QuotientTraceForm D hD) m (fun i => (con D hD).mkₐ R (a i)) = frobSum D m a := by
  rw [fs_map (QuotientTraceForm D hD) ((con D hD).mkₐ R) (fun x y => map_mul _ x y)]
  simp only [quotientTraceForm_mk]

theorem frobSum_Dq_eq_zero (n : ℕ) (hF : ∀ a : Fin (n + 1) → A, frobSum D (n + 1) a = 0) (v : Fin (n + 1) → (con D hD).Quotient) :
    frobSum (QuotientTraceForm D hD) (n + 1) v = 0 := by
  choose a ha using fun i => RingCon.mkₐ_surjective (α := R) (con D hD) (v i)
  have : v = fun i => (con D hD).mkₐ R (a i) := funext fun i => (ha i).symm
  rw [this, fs_quot, hF]

noncomputable def ρq {M : Type} [Ring M] (ρ : A →+* M) (hρ : ∀ a, (∀ x, D (x * a) = 0) → ρ a = 0) :
    (con D hD).Quotient →+* M := by
  have wd : ∀ a b : A, (con D hD).mkₐ R a = (con D hD).mkₐ R b → ρ a = ρ b := by
    intro a b e
    rw [mk_eq_iff] at e
    have := hρ (a - b) fun x => by rw [mul_sub, map_sub, e, sub_self]
    rwa [map_sub, sub_eq_zero] at this
  have s := Function.surjInv_eq (RingCon.mkₐ_surjective (α := R) (con D hD))
  set σ := Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD))
  exact
  { toFun := fun b => ρ (σ b)
    map_one' := by rw [← map_one ρ]; exact wd _ _ (by rw [s, map_one])
    map_mul' := fun x y => by rw [← map_mul]; exact wd _ _ (by rw [s, map_mul, s, s])
    map_zero' := by rw [← map_zero ρ]; exact wd _ _ (by rw [s, map_zero])
    map_add' := fun x y => by rw [← map_add]; exact wd _ _ (by rw [s, map_add, s, s]) }

theorem ρq_mk {M : Type} [Ring M] (ρ : A →+* M) (hρ : ∀ a, (∀ x, D (x * a) = 0) → ρ a = 0) (a : A) :
    ρq D hD ρ hρ ((con D hD).mkₐ R a) = ρ a := by
  have s := Function.surjInv_eq (RingCon.mkₐ_surjective (α := R) (con D hD)) ((con D hD).mkₐ R a)
  rw [mk_eq_iff] at s
  have := hρ (Function.surjInv (RingCon.mkₐ_surjective (α := R) (con D hD)) ((con D hD).mkₐ R a) - a)
    fun x => by rw [mul_sub, map_sub, s, sub_self]
  rw [map_sub, sub_eq_zero] at this
  exact this
end Quot

end ArtinAllFieldsProofs.NyssenRouquierDualNumbers
