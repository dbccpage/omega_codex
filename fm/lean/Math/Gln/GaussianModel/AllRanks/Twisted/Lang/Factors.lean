import Gln.GaussianModel.AllRanks.Twisted.Lang.Action
import Gln.GaussianModel.AllRanks.Twisted.Lang.Matrices

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Polynomial Matrix Mirror Lin.Sub
open Finset hiding mem_pow mem_inf
noncomputable section
set_option linter.unusedSectionVars false

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} (Q : Width (deepScale τ p)) {Q' : Width (deepScale τ p)} [Q.Linear] [Q'.Linear]
  {𝕜 : Residue W p} {β β' : Type} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β'] {o : β → ℝ} {z c : ZMod p × ZMod p → ℝ} {γ ψ S : ZMod p → ℝ} {t μ ρ θ κ : ℝ}

abbrev lens (o : β → ℝ) (i) (b) := Q.len (o b) i

abbrev into (o : β → ℝ) (i) := place (Digits i)[X] (Jet (Q i) (lens Q o i)) (ZMod p × Fin (Q i))

def jetsSq (c : ZMod p × ZMod p → ℝ) : Square Q := fun i => into Q c i * jetsOf (A := Digits i) (depth i) (Q i) (lens Q c i) id

def lowSq (c : ZMod p × ZMod p → ℝ) (ρ : ℝ) : Square Q := fun i =>
  into Q c i * jetsOf (A := Digits i) (depth i) (Q i) (lens Q c i) (low (Q.len ρ i)) * (into Q (fun _ : ZMod p => ρ) i)ᵀ

def mulSq (o : β → ℝ) (h : ∀ i : deepScale τ p, β → (Digits i)[X][X]) : Square Q := fun i => into Q o i * mulSeries (Q i) (lens Q o i) (h i) * (into Q o i)ᵀ

def projSq (o : β → ℝ) (S : Finset β) : Square Q := mulSq Q o fun _ b => C (if b ∈ S then 1 else 0)

def flatSq (ψ : ZMod p → ℝ) : Square Q := fun i =>
  mulFlat (R := (Digits i)[X]) p (Q i) (Q.len (1 - ∑ j, ψ j) i) (equation Q ψ i) * (into Q (fun _ : ZMod p => 1 - ∑ j, ψ j) i)ᵀ

def flatSeries (ψ : ZMod p → ℝ) (i : deepScale τ p) (b : ZMod p × ZMod p) : (Digits i)[X][X] := ((equation Q ψ i).comp (C (b.1.val : ℤ) + X)).map (Int.castRingHom _)

def scalarSq (S : ZMod p → ℝ) : Square Q := fun i => scalar (Digits i) (depth i) (lens Q S i) • 1

def zeroOrder (z : ZMod p × ZMod p → ℝ) (S : ZMod p → ℝ) (μ : ℝ) (b : ZMod p × ZMod p) (a : ZMod p) (i : deepScale τ p) : ℕ :=
  lens Q S i a + ∑ j, lens Q z i (j, b.2 + a * (j - b.1)) - (Q.len μ i - p)

def zeroSeries (z : ZMod p × ZMod p → ℝ) (S : ZMod p → ℝ) (μ : ℝ) (i : deepScale τ p) (b : ZMod p × ZMod p) :
    (Digits i)[X][X] := C (scalar _ (depth i) (zeroOrder Q z S μ b · i))

variable {Q} {g h : ∀ i : deepScale τ p, β → (Digits i)[X][X]}

theorem ratio_sum {α : Type} (s : Finset α) {n : α → _} {t : α → ℝ} (h : ∀ a, Q.Ratio (n a) (t a)) : Q.Ratio (fun i => ∑ a ∈ s, n a i) (∑ a ∈ s, t a) := by
  simpa [Width.Ratio, sum_div] using tendsto_finsetSum s fun a _ => h a

theorem ratio_tsub {m n} (h : Q.Ratio m t) (k : Q.Ratio n μ) (l : μ ≤ t) : Q.Ratio (fun i => m i - n i) (t - μ) := by
  refine (max_eq_left (sub_nonneg.2 l) ▸ (Tendsto.sub h k).max tendsto_const_nhds :).congr fun i => ?_
  obtain l | l := le_total (m i) (n i) <;> simp [l, ← sub_div, div_nonneg, div_nonpos_of_nonpos_of_nonneg]

theorem natDegree_scalar_le {A : Type} [CommRing A] {D} (S : ZMod p → ℕ) : (scalar A D S).natDegree ≤ ∑ c, S c := by
  nontriviality A; exact (natDegree_scalar S).le

theorem sum_lens_le (n : 0 ≤ o) (i) : ((∑ b, lens Q o i b : ℕ) : ℝ) ≤ (∑ b, o b) * Q i := by
  rw [Nat.cast_sum, sum_mul]; exact sum_le_sum fun b _ => Nat.floor_le (mul_nonneg (n b) (by simp))

variable (p) in
structure Light (o : β → ℝ) : Prop where
  nonneg : 0 ≤ o
  le_one : o ≤ 1
  sum_le : ∑ b, o b ≤ (p : ℕ)

namespace Light
variable (l : Light p o)
include l

theorem card_eq (S : Finset β) (i) : #{r : Jet (Q i) (lens Q o i) | r.1.1 ∈ S} = ∑ b ∈ S, lens Q o i b := (card_jet _ _ (· ∈ S)).trans <|
  sum_congr (by simp) fun b _ => min_eq_left ((Q.len_mono (l.le_one b) i).trans (by simp [Width.len]))

theorem card_le (i) : Fintype.card (Jet (Q i) (lens Q o i)) ≤ Fintype.card (ZMod p × Fin (Q i)) := by
  simpa using (l.card_eq univ i).trans_le (sum_len_le (Q := Q) l.nonneg l.sum_le i)

theorem cancel {ι : Type} (i) (a : Matrix (Jet (Q i) (lens Q o i)) ι (Digits i)[X]) : (into Q o i)ᵀ * (into Q o i * a) = a := by
  rw [← Matrix.mul_assoc, place_cancel (l.card_le i), Matrix.one_mul]

theorem mul_mul (g h) : mulSq Q o g * mulSq Q o h = mulSq Q o (g * h) := funext fun i => by simp only [Pi.mul_apply, mulSq, map_mul, Matrix.mul_assoc, l.cancel]

end Light

theorem projSq_univ : projSq Q o univ = mulSq Q o 1 := by simp only [projSq, mem_univ, ite_true, C_1]; rfl

theorem sum_projSq {I : Type} [Fintype I] [DecidableEq I] (f : β → I) : ∑ a, projSq Q o {b | f b = a} = mulSq Q o 1 := funext fun i => by
  simp only [Finset.sum_apply, projSq, mulSq, ← Matrix.sum_mul, ← Matrix.mul_sum, ← map_sum]
  congr; funext b; simp

theorem Light.mul_jets (l : Light p c) : mulSq Q c 1 * jetsSq Q c = jetsSq Q c := funext fun i => by simp [mulSq, jetsSq, Matrix.mul_assoc, l.cancel]
theorem Light.mul_low (l : Light p c) : mulSq Q c 1 * lowSq Q c ρ = lowSq Q c ρ := funext fun i => by simp [mulSq, lowSq, Matrix.mul_assoc, l.cancel]
theorem commute_scalarSq (a) : Commute (scalarSq Q S) a := funext fun i => by simp [scalarSq]

theorem mulSq_mem {i} (M : AddSubmonoid _) (k : ∀ b, ∀ j < lens Q o i b, (h i b).coeff j ∈ M) (u v) : mulSq Q o h i u v ∈ M :=
  mul_place_mem M (place_mul_mem M (mulSeries_mem _ _ (· ∈ M) M.zero_mem fun b j l _ => k b j l)) u v

def degrees (A : Type) [CommRing A] (n : ℕ) : AddSubmonoid A[X] := ⟨⟨{f | f.natDegree ≤ n}, natDegree_add_le_of_degree_le⟩, by simp⟩

@[simp] theorem mem_degrees {A : Type} [CommRing A] {n f} : f ∈ degrees A n ↔ f.natDegree ≤ n := Iff.rfl

theorem const_projSq (S : Finset β) (i u v) : (projSq Q o S i u v).natDegree ≤ 0 :=
  mulSq_mem (degrees _ 0) (fun b j _ => by rw [coeff_C]; split_ifs <;> simp) u v

theorem const_flatSeries (i u v) : (mulSq Q c (flatSeries Q ψ) i u v).natDegree ≤ 0 := mulSq_mem (degrees _ 0) (fun b j _ => by rw [flatSeries, coeff_map]; simp) u v

theorem const_flatSq (i u v) : (flatSq Q ψ i u v).natDegree ≤ 0 := mul_place_mem (degrees _ 0) (fun _ _ => by rw [mulFlat, of_apply]; split <;> simp) u v

theorem equation_fits (n : 0 ≤ ψ) (l : ∑ j, ψ j ≤ 1) (i) : (equation Q ψ i).natDegree + Q.len (1 - ∑ j, ψ j) i ≤ Q i := by
  grw [equation, natDegree_prod_le]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
  exact (add_le_add (sum_lens_le n i) (Nat.floor_le (mul_nonneg (sub_nonneg.2 l) (by simp)))).trans_eq (by ring)

theorem Light.jets_flat (l : Light p c) (n : 0 ≤ ψ) (k : ∑ j, ψ j ≤ 1) : jetsSq Q c * flatSq Q ψ = mulSq Q c (flatSeries Q ψ) * lowSq Q c (1 - ∑ j, ψ j) :=
  funext fun i => by
    rw [Pi.mul_apply, jetsSq, flatSq, ← Matrix.mul_assoc, Matrix.mul_assoc (into Q c i), jetsOf_mulFlat _ _ _ (equation_fits n k i)]
    simp only [Pi.mul_apply, mulSq, lowSq, Matrix.mul_assoc, l.cancel]; rfl

theorem mulSq_flat : mulSq Q (ψ ·.1) (flatSeries Q ψ) = 0 := funext fun i => Matrix.ext <| mulSq_mem ⊥ fun b => X_pow_dvd_iff.1 <| by
  rw [flatSeries, equation, Polynomial.prod_comp, Polynomial.map_prod]
  exact dvd_trans (by rw [pow_comp]; simp [-ZMod.natCast_val]) (dvd_prod_of_mem _ (mem_univ b.1))

variable (Q Q') in
structure Balanced (z : ZMod p × ZMod p → ℝ) (S : ZMod p → ℝ) (μ t : ℝ) : Prop where
  nonneg : 0 ≤ z
  pos : 0 ≤ S
  sum_eq : ∑ b, z b = (p : ℕ) * μ
  le (a k) : μ ≤ S a + ∑ j, z (j, k + a * j)
  lt : (∑ a, S a) * Q.scale < t * Q'.scale

theorem Balanced.len_le (B : Balanced Q Q' z S μ t) (i a k) : Q.len μ i - p ≤ lens Q S i a + ∑ j, lens Q z i (j, k + a * j) := by
  rw [tsub_le_iff_right, ← Nat.lt_succ_iff, Width.len, Nat.floor_lt' (Nat.succ_ne_zero _)]
  have := add_lt_add_of_lt_of_le (Nat.lt_floor_add_one (S a * Q i)) (sum_le_sum (s := univ) fun j _ => (Nat.lt_floor_add_one (z (j, k + a * j) * Q i)).le)
  grw [B.le a k, add_mul, sum_mul]
  exact this.trans_eq (by simp [Width.len, sum_add_distrib]; ring)

namespace Board
variable (P : Board Q Q' 𝕜)
include P

theorem le_len {n} (r : Q.Ratio n κ) (l : κ * Q.scale < t * Q'.scale) : ∀ᶠ i in (deepScale τ p).𝒰, n i ≤ Q'.len t i :=
  Q'.le_len (ratio_of_N P.pos' (Q.ratio_N r)) ((div_lt_iff₀ P.pos').2 l)

theorem ratio_depth : Q.Ratio depth 0 := zero_div Q.scale ▸ ratio_of_N P.pos Mirror.ratio_depth

theorem low_jets (le : ∀ b, c b ≤ κ) (n : 0 ≤ κ) (l : (p : ℕ) * κ * Q.scale < t * Q'.scale) : (jetsSq Q c).Low Q' t ∧ (∀ ρ, (lowSq Q c ρ).Low Q' t) ∧
    ∀ g : ∀ i, _ → (Digits i)[X][X], (∀ i b, g i b ∈ tame p (C X : (Digits i)[X][X]) X 0) → (mulSq Q c g).Low Q' t := by
  have d := (P.le_len (t := t) (Q.ratio_add (Q.ratio_const p) (Q.ratio_mul p (Q.ratio_add P.ratio_depth (Q.ratio_len n)))) (by simpa)).mono
    fun i d (f : (Digits i)[X][X]) (h : f ∈ tame p (C X : (Digits i)[X][X]) X p) b j (l : j < lens Q c i b) =>
      (natDegree_coeff_of_tame (digits_killed i) h j).trans (le_trans (by gcongr; exact l.le.trans (Q.len_mono (le b) i)) d)
  have m (i) (b : ZMod p × ZMod p) (u : ZMod p × Fin (Q i)) := tame_mono (e' := p) (tame_mul
    (tame_pow (branch_mem_tame (n := depth i + Q i) (a := b.1.val) (k := b.2.val) (c := (C X : (Digits i)[X][X])) (δ := X) p.2) u.1.val)
    (tame_pow (add_mem (intCast_mem_tame (e := 0) b.1.val) var_mem_tame) u.2)) (by simpa using u.1.val_le)
  exact ⟨d.mono fun i d => place_mul_mem (degrees _ _) fun r u => d _ (m i r.1.1 u) _ _ r.2,
    fun _ => d.mono fun i d => mul_place_mem (degrees _ _) (place_mul_mem (degrees _ _) fun r u => d _ (m i r.1.1 u.1) _ _ r.2),
    fun g h => d.mono fun i d => mulSq_mem (degrees _ _) fun b => d _ (tame_mono (h i b) (Nat.zero_le _)) b⟩

theorem ratio_projSq (l : Light p o) (S : Finset β) : rk (P.op (projSq Q o S)).range = (∑ b ∈ S, o b) / (p : ℕ) := by
  choose T c e using fun i => place_diagonal (R := (Digits i)[X]) (l.card_le (Q := Q) i) {r | r.1.1 ∈ S}
  have := P.ratio_diagonal T
  simp only [c, l.card_eq, ← e, mem_filter_univ] at this
  rw [← tendsto_nhds_unique this (ratio_sum S fun b => Q.ratio_len (l.nonneg b)), mul_div_cancel_left₀ _ (NeZero.ne _)]
  unfold projSq mulSq; simp only [mulSeries_C]

theorem range_total (l : Light p o) {o' : β' → ℝ} (l' : Light p o') :
    (P.op (mulSq Q o 1)).range ≤ (P.op (mulSq Q o' 1)).range ∨ (P.op (mulSq Q o' 1)).range ≤ (P.op (mulSq Q o 1)).range := by
  have key {β β' : Type} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β'] {o : β → ℝ} {o' : β' → ℝ} (l : Light p o')
      (h : ∀ᶠ i in (deepScale τ p).𝒰, Fintype.card (Jet (Q i) (lens Q o i)) ≤ Fintype.card (Jet (Q i) (lens Q o' i))) :
      (P.op (mulSq Q o 1)).range ≤ (P.op (mulSq Q o' 1)).range := by
    rw [P.op_congr (b := mulSq Q o' 1 * mulSq Q o 1) (h.mono fun i h => ?_), map_mul]
    · exact (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top)
    simp [mulSq, into.eq_1 Q o, ← place_trans (I := ZMod p × Fin (Q i)) h, Matrix.mul_assoc, l.cancel]
  exact (Ultrafilter.eventually_or.1 (.of_forall fun _ => le_total ..)).imp (key l') (key l)

theorem exists_inv (l : Light p o) (s : ∀ i b, IsSlopes p ((h i b).coeff 0)) : ∃ a, P.op (a * mulSq Q o h) = P.op (mulSq Q o 1) := by
  choose g k e using fun i => exists_mulSeries_inv (Q i) (lens Q o i) (s i) (X ^ (Q' i - p))
  refine ⟨mulSq Q o g, P.op_mod (.of_forall fun i u v => ⟨mulSq Q o k i u v, ?_⟩)⟩
  rw [l.mul_mul, mulSq, Pi.mul_apply, e]
  simp [mulSq, Matrix.mul_add, Matrix.add_mul, modulus, reduce]

theorem exists_scalar_inv (S : ZMod p → ℝ) : ∃ a, P.op (a * scalarSq Q S) = P.op 1 := by
  choose g e using fun i => exists_inv_mod (S := {reduce i (modulus Q' i)}) fun B _ φ z => isSlopes_scalar (digits_killed i) (lens Q S i) B φ
    (.of_mul_eq_one (-φ (X ^ (Q' i - p))) (by have := z rfl; simp [modulus, reduce] at this ⊢; linear_combination -this))
  refine ⟨fun i => g i • 1, P.op_mod (.of_forall fun i u v => ?_)⟩
  obtain rfl | h := eq_or_ne u v <;> simp [scalarSq, *, mul_comm _ (g i), Ideal.mem_span_singleton.1 (e i)]

omit P in
theorem _root_.Grand.Twisted.exists_flat_inv (n : 0 ≤ ψ) (l : ∑ j, ψ j ≤ 1) : ∃ a, a * flatSq Q ψ = mulSq Q (fun _ : ZMod p => 1 - ∑ j, ψ j) 1 := by
  choose a e using fun i => exists_mulFlat_inv (R := (Digits i)[X]) (p := p) (n := Q.len (1 - ∑ j, ψ j) i) (Q i) (monic_equation (Q := Q) (o := ψ) i)
  refine ⟨fun i => into Q (fun _ : ZMod p => 1 - ∑ j, ψ j) i * a i, funext fun i => ?_⟩
  rw [Pi.mul_apply, flatSq, ← Matrix.mul_assoc, Matrix.mul_assoc _ (a i), e i (equation_fits n l i), mulSq, Pi.one_apply, _root_.map_one]

section
variable (B : Balanced Q Q' z S μ t)
include B

theorem low_scalar : (scalarSq Q S).Low Q' t := (P.le_len (ratio_sum _ fun a => Q.ratio_len (B.pos a)) B.lt).mono fun i l u v => by
  by_cases h : u = v <;> simp [scalarSq, h, (natDegree_scalar_le _).trans l]

theorem degree_le : ∀ᶠ i in (deepScale τ p).𝒰, ∑ a, lens Q S i a + (∑ b, lens Q z i b + p + p * depth i) - p * (Q.len μ i - p) ≤ Q'.len t i := by
  filter_upwards [P.le_len (t := t) (Q.ratio_add (ratio_sum univ fun a => Q.ratio_len (B.pos a)) (Q.ratio_mul p (Q.ratio_add (Q.ratio_const (p + 2)) P.ratio_depth)))
    (by simpa using B.lt)] with i l
  have : ∑ b, lens Q z i b ≤ p * (Q.len μ i + 1) := by
    rw [← Nat.cast_le (α := ℝ)]; grw [sum_lens_le B.nonneg, B.sum_eq, mul_assoc, (Nat.lt_floor_add_one (μ * _)).le]; simp [Width.len]
  grw [← l, tsub_le_iff_right, this]
  linarith [Nat.mul_le_mul_left p (le_tsub_add (b := Q.len μ i) (a := (p : ℕ)))]

theorem low_zeros (d : ∀ b, c b ≠ 0 → ∀ k, z (b.1, k) = 0) : (mulSq Q c (zeroSeries Q z S μ)).Low Q' t := (P.degree_le B).mono fun i l =>
  mulSq_mem (degrees _ _) fun b j n => by
    rw [zeroSeries, coeff_C]; split; swap; simp
    refine (natDegree_scalar_le _).trans (le_trans ?_ l)
    unfold zeroOrder
    rw [sum_tsub_distrib _ fun a _ => by convert B.len_le i a (b.2 - a * b.1) using 5; ring, sum_add_distrib, sum_comm, Fintype.sum_prod_type]
    refine tsub_le_tsub (Nat.add_le_add_left (le_add_right (le_add_right (sum_le_sum fun j _ => le_of_eq ?_))) _) (by simp)
    obtain rfl | ne := eq_or_ne j b.1
    exacts [by simp [lens, d b fun e => by simp [lens, e] at n, -Prod.mk.eta], ((Equiv.mulRight₀ _ (sub_ne_zero.2 ne)).trans (.addLeft b.2)).sum_comp fun k => lens Q z i (j, k)]

theorem exists_factors (l : μ ≤ 1) : ∃ (f : Square Q) (g : ∀ i : deepScale τ p, _ → (Digits i)[X][X]), f.Low Q' t ∧ jetsSq Q z * f = 0 ∧
    (∀ i b, g i b ∈ tame p (C X : (Digits i)[X][X]) X 0 ∧ IsSlopes p ((g i b).coeff 0)) ∧ ∀ c, Light p c → (∀ b, c b ≠ 0 → ∀ k, z (b.1, k) = 0) →
      jetsSq Q c * f = mulSq Q c (zeroSeries Q z S μ) * mulSq Q c g * lowSq Q c (1 - μ) := by
  choose f d e g t k using fun i => exists_matrix (n := Q.len (1 - μ) i) _ _ _ (digits_killed i) (Q.pos i) (B.len_le i) (by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    grw [sum_lens_le B.nonneg, B.sum_eq, Width.len, Nat.floor_le (mul_nonneg (sub_nonneg.2 l) (by simp))]; linarith)
  refine ⟨fun i => f i * (into Q (fun _ : ZMod p => 1 - μ) i)ᵀ, g, (P.degree_le B).mono fun i l => mul_place_mem (degrees _ _) fun _ _ => (d ..).trans l,
    funext fun i => ?_, t, fun c l d => funext fun i => ?_⟩ <;> rw [Pi.mul_apply, jetsSq, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (f i)]
  · simp [e]
  rw [k i _ fun b n k => by simp [lens, d b fun e => n (by simp [lens, e])], l.mul_mul]
  simp only [Pi.mul_apply _ _ i, mulSq, lowSq, Matrix.mul_assoc, l.cancel]; rfl

variable (n : 0 ≤ t) (l : t ≤ 1) {x : Unit → 𝕜.k.M} (m : x ∈ P.line.polys Unit (1 - t))
include n l m

theorem scalar_mem : P.op (scalarSq Q S) x ∈ P.line.residueOrderPolys 1 (S · * Q.scale / Q'.scale) :=
  P.op_mem_of_dvd (P.low_scalar B) n m (fun a => ratio_of_N P.pos' (Q.ratio_N (Q.ratio_len (B.pos a))))
    (by rw [← sum_div, ← sum_mul]; exact ((div_lt_iff₀ P.pos').2 B.lt).trans_le l) (.of_forall fun _ _ _ => Dvd.intro _ rfl)

omit l in
theorem zeros_mem (k : Light p c) (d : ∀ b, c b ≠ 0 → ∀ k, z (b.1, k) = 0) {T : Finset _} (g : 0 ≤ γ) (lt : ∑ a, γ a < 1)
    (le : ∀ b ∈ T, c b ≠ 0 → ∀ a, γ a ≤ (S a + ∑ j, z (j, b.2 + a * (j - b.1)) - μ) * Q.scale / Q'.scale) :
    P.op (mulSq Q c (zeroSeries Q z S μ) * projSq Q c T) x ∈ P.line.residueOrderPolys 1 γ := by
  have r b a : Q.Ratio (zeroOrder Q z S μ b a) (S a + ∑ j, z (j, b.2 + a * (j - b.1)) - μ) := by
    have u : 0 ≤ μ := nonneg_of_mul_nonneg_right (B.sum_eq ▸ Fintype.sum_nonneg B.nonneg) (mod_cast p.2.pos)
    exact ratio_tsub (Q.ratio_add (Q.ratio_len (B.pos a)) (ratio_sum _ fun _ => Q.ratio_len (B.nonneg _)))
      (by simpa using ratio_tsub (Q.ratio_len u) (Q.ratio_const p) u) (by convert B.le a (b.2 - a * b.1) using 5; ring)
  have this a : ∃ e, Q'.Ratio e (γ a) ∧ ∀ b ∈ T, c b ≠ 0 → e ≤ zeroOrder Q z S μ b a := by
    induction T using cons_induction with
    | empty => exact ⟨_, Q'.ratio_len (g a), by simp⟩
    | cons b T _ ih =>
      rw [forall_mem_cons] at le
      obtain ⟨e, h, k⟩ := ih le.2
      obtain v | v := eq_or_ne (c b) 0
      · exact ⟨e, h, (forall_mem_cons ..).2 ⟨absurd v, k⟩⟩
      exact ⟨e ⊓ zeroOrder Q z S μ b a, by simpa [Width.Ratio, le.1 v a, min_div_div_right] using Tendsto.min h (ratio_of_N P.pos' (Q.ratio_N (r b a))),
        (forall_mem_cons ..).2 ⟨fun _ => inf_le_right, fun b m v => inf_le_left.trans (k b m v)⟩⟩
  choose e r s using this
  rw [projSq, k.mul_mul]
  refine P.op_mem_of_dvd ?_ n m r lt (.of_forall fun i u v => Ideal.mem_span_singleton.1 (mulSq_mem (Ideal.span _).toAddSubmonoid (fun b j l => ?_) u v))
  · rw [← k.mul_mul]
    exact (P.low_zeros B d).mono fun i h u v => natDegree_sum_le_of_forall_le _ _ fun w _ => natDegree_mul_le_of_le (h u w) (const_projSq T i w v)
  simp only [Pi.mul_apply, zeroSeries, ← C_mul, coeff_C]
  split_ifs with _ m
  exacts [Ideal.mem_span_singleton.2 ((prod_dvd_prod_of_dvd _ _ fun a _ => pow_dvd_pow _ (s a b m (fun e => by simp [lens, e] at l) i)).mul_right _), by simp, by simp]

end

theorem exists_split (g : 0 ≤ γ) (n : 0 ≤ t) (l : ∑ c, γ c + t ≤ 1) (thin : ∀ c, γ c * Q'.scale < θ * Q.scale) (b : ZMod p → ZMod p) :
    ∃ Φ : 𝕜.k.Map Unit Unit, On (P.sites ∪ P.new) Φ.graph ∧ Φ.range ≤ P.line.polys Unit (∑ c, γ c) ∧ P.line.polys Unit (∑ c, γ c) ⊓ P.fibre.polys Unit (1 - θ) ⊓ Φ.ker ≤ ⊥ ∧
      ∀ c ψ, Light p c → (jetsSq Q c).Low Q' t → ψ ≤ 1 → Follows γ b c ψ →
        P.line.polys Unit (∑ c, γ c) ⊓ P.fibre.polys Unit (1 - θ) ⊓ (P.op (jetsSq Q c)).preimage (P.line.residueOrderPolys 1 γ) ≤ Φ.preimage (P.fibre.residueOrderPolys 1 ψ) := by
  have one : ∑ c, γ c ≤ 1 := by linarith
  obtain ⟨Φ, o, r, inj, h⟩ := P.toProduct.exists_split P.pos g one thin b
  obtain ⟨Φ', o, e⟩ := P.exists_pack o le_rfl
  have sp {x} := (P.mem_iff (x := x) (Class.inf _ (On.inl (P.line.on_polys_unit (w := ∑ c, γ c))) (On.inr (P.fibre.on_polys_unit (w := 1 - θ))))).2
  refine ⟨Φ', o, Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ((P.mem_iff (On.inl P.line.on_polys_unit)).1 (e x ▸ r _)), fun x m =>
    (map_eq_zero_iff _ P.injective).1 (inj _ (sp m.1) (by rw [← e, show Φ' x = 0 from Lin.Map.mem_preimage.1 m.2, map_zero])), fun c ψ k d u f x m =>
    Lin.Map.mem_preimage.2 ((P.mem_iff (On.inr P.fibre.on_residueOrderPolys)).1 (e x ▸ h c ψ 1 u f _ ⟨(min_self (1 : ℝ)).symm ▸ sp m.1, Lin.Map.mem_preimage.2 ?_⟩))⟩
  have := congr(P.cell (.whole _ Q) (jetSpace Q c) (equation Q' γ) (fun i => (place _ _ _)ᵀ)
    $((P.act_eq d n l m.1.1 (Mirror.fits g one)).1.trans ((P.mem_residueOrderPolys _).1 (Lin.Map.mem_preimage.1 m.2))))
  rwa [map_zero, act, P.cell_cell _ _ _ (Mirror.fits g one), P.cell_congr monic_equation (b := jets Q c) (.of_forall fun i u v => ?_)] at this
  refine (sub_eq_zero.2 (Eq.trans ?_ (congr($(k.cancel (Q := Q) i (jetsOf (depth i) (Q i) (lens Q c i) id)) u v).trans ?_))).symm ▸ dvd_zero _
  · simp only [Matrix.mul_apply (i := u), map_sum, map_mul, reduce_lift, transpose_apply, jetsSq]
    exact sum_congr rfl fun _ _ => congrArg (· * _) (by simp [place])
  refine Eq.trans (congrArg (coeff · _) ?_) (coeff_map (reduce i) _)
  rw [← coe_mapRingHom]
  simp only [map_mul, map_pow, map_branch, map_add, map_intCast]
  simp [reduce, series]

end Board
end
end Grand.Twisted
