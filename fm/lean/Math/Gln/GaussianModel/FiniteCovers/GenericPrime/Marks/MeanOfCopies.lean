import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.CommonPart
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.CellwiseApproximation
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.InductionStep
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.CarriesRareEvents

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Cost Real Set Plane.Band
open Cost.Marks (dim DigitLevel value amount Move lift Tame Below Pair adds adds_apply get_adds controlledGate controlled_perm_apply Ready Linked d2_gap)
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} {T : Target P} {G : Gauss P.c.C}
  [Fact (G.sites ⊆ P.sitesᶜ)] {Ω : Type} {a n n₀ d t t' k : ℕ} {S : Finset Nat.Primes} {x c b ε δ K : ℝ} {X X' : T.B.BandFlag}

abbrev States (Ω : Type) (a n n₀ d : ℕ) := (Ω × (Unit → DigitLevel a n)) × ((Fin d → Bool) → Spare a n₀)

variable (m : Lens Ω (Unit → DigitLevel a n₀))

variable (n d) in
def rungs : Pair (States Ω a n n₀ d) Unit a n n₀ := ⟨Lens.fst.trans .snd, adds ((Lens.fst.trans .fst).trans m), fun _ _ _ => rfl⟩

variable (n) in
def carried (v : Move a) : Equiv.Perm (Ω × (Unit → DigitLevel a n)) := (adds m fun _ => -v).prodCongr (.addRight fun _ => Vec.of (lift n n₀ v))

theorem link_symm (v s) : ((rungs n d m).link v).symm s = (carried n m (-v ()) s.1, s.2) := by
  rw [← Equiv.Perm.inv_def, ← AddChar.map_neg_eq_inv, Pair.link_apply, ← AddChar.map_neg_eq_inv]; rfl

theorem follows_midTree {Y : (Fin d → Bool) → T.B.BandFlag} {F : _ → Z → PrimePlace L → L.SubspaceFlag} (h : ∀ i, Follows S ε (Y i) (F i)) :
    Follows S (5 ^ d * ε) (midTree Y) fun z ω => midTree (F · z ω) := by
  induction d with
  | zero => exact (h default).mono (by simp)
  | succ d ih => exact (((ih fun i => h (Fin.cons false i)).add (ih fun i => h (Fin.cons true i))).smul (c := 2⁻¹) (by norm_num)).mono (le_of_eq (by ring))

variable (T) in
def goal {Ω' : Type} (M : Model G Ω') (t t' : ℕ) (x : Ω' → DigitLevel a n₀) (x' : Ω' → DigitLevel a n) (z : Z) (ω : PrimePlace L) : L.SubspaceFlag :=
  (√t')⁻¹ • M.flag fun s => word (2 ^ t) ((ω.1 : ℝ) ^ a * total (T.χ z) (x s) (x' s))

variable [Fintype Ω] {m} {M : Model G (States Ω a n n₀ d)}

theorem exists_mean (sc : T.Scale x) (h : Ready T M (rungs n d m) x c b X) (lc : c ≤ x) (lb : b + d ≤ x)
    (f : Follows S ε X fun z ω => (√t')⁻¹ • M.flag fun s => both t' (T.χ z) (T.χ (P.θ ω)) (m.get s.1.1 ()) (s.1.2 ()))
    (tame : ∀ z, T.B.ψ z ≠ 0 → Tame a k (T.χ z)) (up : n₀ ≤ n) (lk : k + 2 ≤ n₀) (lt : t' ≤ n₀) (one : 1 ≤ K)
    (gauss : ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, ∃ g : GaussianInt, g.norm = q.1 ∧ T.χ (P.θ (q, v)) = g)
    (size : ∀ q ∈ S, Below (100 * n₀) ((q : ℝ) ^ a) ∧ 2 ^ t * (q : ℝ) ^ a ≤ K * 2 ^ t' ∧ 2 ^ t' ≤ K * (2 ^ t * (q : ℝ) ^ a))
    (p : 0 ≤ δ) (long : 2 * linkLoss a K ≤ δ ^ 2 * t') (many : (dim a + 1) / 2 ^ d ≤ δ ^ 2) :
    ∃ X', Ready T M (rungs n d m) x c (b + d) X' ∧ ‖X'‖ ≤ ‖X‖ ∧ Follows S (5 ^ d * ε + 2 * δ) X' (goal T M t t' (m.get ·.1.1 ()) (·.1.2 ())) := by
  let γ (i) : Equiv.Perm (States Ω a n n₀ d) := (controlledGate fun e => carried n m (Spare.move (e i)))⁻¹
  let g (i) : P.Gates := M.gates ⟨fun _ => γ i, .const _⟩
  refine ⟨midTree fun i => g i • X, ?_, midTree_induction (Q := (‖·‖ ≤ ‖X‖)) (fun p q => (norm_mid_le ..).trans (by linarith)) (by simp),
    (follows_midTree fun i => f.gate (g i)).congr (by positivity) (fun _ _ => M.constW_flag _ _) fun z o q mem => ?_⟩
  · refine midTree_rel (R := fun j Y _ => j ≤ d → Ready T M (rungs n d m) x c (b + j) Y) (z := fun _ => X) (fun {j _ _ _ _} p q l => ?_) (fun i _ => ?_) le_rfl
    · have : b + j ≤ x := le_trans (by gcongr; omega) lb
      exact (((p (by omega)).add sc (q (by omega)) ⟨lc, this, lc, this⟩).smul (t := 2⁻¹) (by norm_num)).mono sc (by linarith) (by push_cast; linarith)
    · refine (h.gate (fun v => .inv_right (Equiv.ext fun s => ?_)) fun v => .inv_right (Equiv.ext fun s => ?_)).mono sc le_rfl (by simp)
      · exact Prod.ext (Prod.ext rfl (funext fun i => add_right_comm (s.1.2 i) _ _)) rfl
      · exact Prod.ext (Prod.ext (Equiv.congr_fun (Cost.Marks.commute_char (adds m) v fun _ => -(s.2 i).move) s.1.1) rfl) rfl
  · filter_upwards [gauss q mem] with v ⟨ϖ, nq, e⟩
    obtain ⟨l₁, l₂, l₃⟩ := size q mem
    have key := d2_common M (tame z o) up lk lt nq q.2.pos l₁ one l₂ l₃ (m.get ·.1 ()) (·.2 ())
    have eq (i) : ((g i).1 z • (√t')⁻¹ • M.flag fun s => both t' (T.χ z) (T.χ (P.θ (q, v))) (m.get s.1.1 ()) (s.1.2 ())) = (√t')⁻¹ •
        M.flag fun s => both t' (T.χ z) ϖ (m.get s.1.1 () + Vec.of (-(s.2 i).move)) (s.1.2 () + Vec.of (lift n n₀ (s.2 i).move)) := by
      rw [aut_smul, e]; congr 1
      exact (M.gate_smul_flag_eq_flag_comp_symm _ (γ i)).trans (congrArg _ (funext fun s => congrArg₂ _ (get_adds m _ _ _) rfl))
    simp only [eq, goal]
    rw [← map_midTree ((√t')⁻¹ • ·) fun _ _ => smul_mid _ _ (by positivity), d2_smul (h := by positivity)]
    refine inv_mul_le_of_le_mul₀ (by positivity) (by positivity) (key.trans ?_)
    grw [long, mul_div_right_comm, many, sqrt_mul (by positivity), sqrt_sq p]; linarith

theorem of_linked (f : Follows S ε X (goal T M t t' (m.get ·.1.1 ()) (·.1.2 ()))) (h : Linked M (rungs n d m) X X') (up : n₀ ≤ n) (p : 0 ≤ δ)
    (long : 8 * (carryEntropy a 0 + carryEntropy a 2) ≤ δ ^ 2 * t') : ‖X'‖ ≤ ‖X‖ ∧ dist X' X ≤ δ + 8 * ε := by
  refine h (fun Y => ‖Y‖ ≤ ‖X‖ ∧ dist Y X ≤ δ + 8 * ε) (fun Y Y' p q => ⟨(norm_mid_le ..).trans (by linarith), ?_⟩) ?_
  · have := dist_mid_mid_le (a := Y) (a' := Y') (b := X) (b' := X); rw [mid_self] at this; linarith
  rintro A _ _ N rfl v small
  refine ⟨by simp, f.moves_le fun z _ ω => ?_⟩
  rw [Cost.Marks.shift_apply, goal, aut_smul, N.flag_restrict, N.gate_smul_flag_eq_flag_comp_symm]
  have key := gap_word a (Nat.two_pow_pos t) (ent_total up (T.χ z) (fun s : States Ω a n n₀ d × A => m.get s.1.1.1 ()) (·.1.1.2 ())
    (m := fun s => -v s.2 ()) (fun s => (small s.2 ()).neg.congr (map_neg ..)) (ω.1 ^ a) (2 ^ t))
  rw [Nat.cast_pow] at key
  refine d2_gap N (le_of_eq_of_le (congrArg₂ gap (funext fun s => ?_) rfl) key) p (by linarith)
  rw [show Lens.fst.get ((controlledGate fun s => (rungs n d m).link (v s)).symm s) = _ from link_symm m (v s.2) s.1]
  congr 3; exact get_adds m _ _ _

end FiniteCoverTheory.Generic.Marks
