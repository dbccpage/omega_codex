import Gln.GaussianModel.TensorProducts.IntersectionNumbers.Main

noncomputable section
namespace UnramifiedPlaces
open GaussianTensorProducts Grand Grand.Limit Real Theory Finset Filter Asymptotics ComplexConjugate Number

variable {I P ι K : Type} {n N : I → ℕ} [Fintype I] [Setting I n P]

theorem re_deg_pair (x y : Cls P) (a b : ℂ) : (deg (star (a • x + b • y) * (a • x + b • y))).re =
    ‖a‖ ^ 2 * (deg (star x * x)).re + ‖b‖ ^ 2 * (deg (star y * y)).re + 2 * (conj a * b * deg (star x * y)).re := by
  have k : conj (deg (star x * y)) = deg (star y * x) := by simpa [mul_comm] using (deg_star (star x * y)).symm
  have e : deg (star (a • x + b • y) * (a • x + b • y)) = (‖a‖ ^ 2 : ℝ) * deg (star x * x) + (‖b‖ ^ 2 : ℝ) * deg (star y * y) +
      (conj a * b * deg (star x * y) + conj (conj a * b * deg (star x * y))) := by
    simp only [star_smul, star_add, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, map_smul, map_add, map_mul, k, smul_eq_mul, Complex.star_def,
      Complex.conj_conj]
    push_cast
    linear_combination deg (star x * x) * Complex.conj_mul' a + deg (star y * y) * Complex.conj_mul' b
  rw [e]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re]
  ring

variable [DecidableEq I] [Nonempty I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ v : ℝ} {q : ℕ}
  {R c L Q : ι → ℝ} {𝒯 : Theory R P} {S : ι → Finset ℕ} {t : Bool → ι → ℝ} {φ : Bool → ι → ℝ → ℝ}
  {B : Bool → Slot n → ι → P → ℝ} {y x : Bool → Slot n → ι → Cls P}

theorem numbers (h : Sides F ρ q 𝒯 t φ B y) (f : Forms N 𝒯 F A ρ v) (s : Primes 𝒯 {q | ∀ k, ¬q ∣ N k} S) (pr : q.Prime) (mem : ∀ i, q ∈ S i)
    (bQ : Bounded R Q) (one : ∀ i, 1 ≤ Q i) (bc : Bounded R c)
    {α : ι → K → ℝ} (pick : Bool → Slot n → K) (eq : ∀ i σ j, α i (pick σ j) = t σ i + j * log q) (big : ∀ σ j i, exp (|α i (pick σ j)| + 1) ≤ c i)
    (hx : ∀ σ (j : Slot n), letI α i := t σ i + j * log q
      Applies 𝒯 F ρ α (fun i s => -2 * c i * (1 + exp (-s)) * φ σ i (s - α i)) (fun i => zs (S i)) (fun i => trunkStump q (c i)) (x σ j)) :
    ∀ᶠ ω in wide R, ∀ (st : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)) (o e : Bool → Slot n → ι → Cls P),
      (∀ σ (j : Slot n), letI β i := t σ i + j * log q; letI Z := Applies 𝒯 F ρ β (fun i s => φ σ i (s - β i)) fun i => zs (S i)
        Normed R (fun i => whole (st i) q (c i) (pick σ j)) ∧ Z (fun i => own (S i) (ω i) (strip ρ (β i))) (o σ j) ∧ Z (fun i => whole (st i) q (c i) (pick σ j)) (e σ j)) →
      ∀ (σ σ' : Bool) (j k : Slot n), (∀ i, t σ' i + k * log q ≤ t σ i + j * log q) → ∃ M, ∀ i,
        ‖deg (star (y σ j i - o σ j i + e σ j i + x σ j i) * (y σ' k i - o σ' k i + e σ' k i + x σ' k i)) - deg (star (y σ j i) * y σ' k i) -
          (-2 * (c i)⁻¹ * ((-1) ^ (half n - 1) * v) * log q : ℝ) * polar q (eigen A q) (fun s => -2 * c i * (1 + exp (-s)) * φ σ i (s - (t σ i + j * log q)))
            (fun s => -2 * c i * (1 + exp (-s)) * φ σ' i (s - (t σ' i + k * log q)))‖ ≤ M := by
  have z (i) : 1 ≤ c i := (one_le_exp (by positivity)).trans (big true ⟨0, Nat.succ_pos _⟩ i)
  choose X hX ev using h.applies
  have pl (σ j) := f.placed (h.shape ..).bounded (hX σ j)
  have each (σ σ' j k) := eventually_stumps (L := L) (α := α) (a := pick σ j) (a' := pick σ' k) s mem bQ one z pr
    (by simpa only [eq] using (pl σ j).shaped (h.shape ..)) (by simpa only [eq] using (pl σ' k).shaped (h.shape ..))
    ((ev σ j).bdd.add (hx σ j).bdd) ((ev σ' k).bdd.add (hx σ' k).bdd)
  simp only [eq] at each big
  simp only [← eventually_all] at each
  filter_upwards [each, wide_bounded] with ω each w st o e H σ σ' j k le
  have cuts (σ j) := And.intro (H σ j).1 (And.intro ((H σ j).2.1.evals f (h.shape ..) (s.good_own_of_bounded w (pl σ j).good) (hX σ j))
    ((H σ j).2.2.evals f (h.shape ..) ((H σ j).1.actual 𝒯).good (hX σ j)))
  simp only [mul_one_add] at hx ⊢
  have b := (Bounded.const (-2)).mul bc
  have sp (σ r) := (h.shape σ r).polar (by linarith [f.short]) b b
  have kill (σ σ' j k) : IsNegligibleClass R fun i => y σ j i * star (x σ' k i) :=
    let ⟨_, a, e⟩ := hx σ' k
    negligible_mul_star_trunkStump (pl σ j) (f.placed (h.shape ..).bounded a) (h.shape ..) (sp ..) pr z s.isOver (ev σ j) e
  have poles := f.poles_of_le s mem bc (big σ j) (sp ..) (sp ..) le (hx σ j) (hx σ' k)
  have all := ((each σ σ' j k st (cuts σ j) (cuts σ' k)).add (isBigO_of_negligible ((kill σ σ' j k).star.add (kill σ' σ k j)).deg)).add
    (isBigO_of_negligible poles)
  refine (isBigO_top.1 all).imp fun M le i => le_of_eq_of_le (congrArg _ ?_) ((le i).trans (by simp))
  simp only [star_add, star_sub, star_mul', star_star, mul_add (_ : Cls P), add_mul (_ : Cls P), mul_sub (_ : Cls P), sub_mul (_ : Cls P), map_add, map_sub,
    mul_comm (y σ' k i)]
  ring

end UnramifiedPlaces
