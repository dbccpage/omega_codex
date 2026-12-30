import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.LimitDivisors
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.PowersInRiemannRoch

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

set_option synthInstance.maxHeartbeats 400000 in
theorem bounded_of_eventualGenus {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) (hpole : BoundedDegreeMemRiemannRochSpace)
    {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (h4 : A4 S pl) (Pt : ∀ i, B.HPlace (k i) (L i)) (x : S) :
    ∃ (N : ℕ) (Q : Fin N → ∀ i, B.HPlace (k i) (L i)), x ∈ LSp (divLim pl Q (fun _ => (1 : ℤ))) := by
  classical
  have hx : (x : UP U L) ∈ BoundedDegreeClasses (k := k) U := hS ▸ x.2
  obtain ⟨f, hf, N, hN⟩ := hx
  let Qc : ∀ i, Fin N → B.HPlace (k i) (L i) := fun i =>
    if h : ∃ Q : Fin N → B.HPlace (k i) (L i), f i ∈ LSp (∑ j, Finsupp.single (Q j) (1 : ℤ)) then
      h.choose else fun _ => Pt i
  refine ⟨N, fun q i => Qc i q, ((h4 N _ _).1 x).2 ⟨f, hf, ?_⟩⟩
  filter_upwards [hN] with i hi
  have h := hpole _ _ (hs.1 i).1 (hs.1 i).2 (f i) N hi
  unfold divAt
  simp only [Qc, dif_pos h]
  exact h.choose_spec

set_option synthInstance.maxHeartbeats 400000 in
theorem linearDependent_of_eventualGenus {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) (h1 : PlaceDegreeOne)
    (h2 : RiemannRochUpperBound)
    {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (h4 : A4 S pl) {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ)
    {ι : Type} [Fintype ι] (y : ι → S) (hy : ∀ a, y a ∈ LSp (divLim pl P n))
    (hc : max 0 (∑ j, n j + 1) < (Fintype.card ι : ℤ)) :
    ¬ LinearIndependent (UP U k) y := by
  obtain ⟨hfin, d, hd, -, hdb⟩ := finrank_divLim_of_eventualGenus hs h1 h2 h4 P n
  intro hli
  let yR : ι → LSp (divLim pl P n) := fun a => ⟨y a, hy a⟩
  have hliR : LinearIndependent (UP U k) yR :=
    LinearIndependent.of_comp (LSp (divLim pl P n)).subtype hli
  have := hliR.fintype_card_le_finrank
  omega

set_option synthInstance.maxHeartbeats 400000 in
theorem dependent_over_constant_powers_ae {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) (h1 : PlaceDegreeOne)
    (h2 : RiemannRochUpperBound) (hpole : BoundedDegreeMemRiemannRochSpace) {S : IntermediateField (UP U k) (UP U L)}
    {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (h4 : A4 S pl) (Pt : ∀ i, B.HPlace (k i) (L i))
    (m : ℕ) (hm : 1 ≤ m) (t : S) (ht : t ∈ LSp (divLim pl (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ))))
    {ι : Type} [Fintype ι] (x : ι → S) (hcard : m < Fintype.card ι) :
    ∃ M : ℕ, ¬ LinearIndependent (UP U k) (fun p : ι × Fin (M + 1) => x p.1 * t ^ (p.2 : ℕ)) := by
  classical
  choose N Q hQ using fun j => bounded_of_eventualGenus hs hpole hS h4 Pt (x j)
  let M : ℕ := ∑ j, N j
  let Pb : ((Σ j, Fin (N j)) ⊕ Fin 1) → ∀ i, B.HPlace (k i) (L i) :=
    Sum.elim (fun p => Q p.1 p.2) (fun _ => Pt)
  let nb : ((Σ j, Fin (N j)) ⊕ Fin 1) → ℤ := Sum.elim (fun _ => 1) (fun _ => (M : ℤ) * m)
  obtain ⟨r, P', n', hP'1, -, hP'3⟩ := exists_divLim_divAt_reindex pl Pb nb
  have norms_le_uniformBound : (∑ a, Finsupp.single (pl (Pb a)) (nb a)) =
      (∑ j, divLim pl (Q j) (fun _ => (1 : ℤ))) + Finsupp.single (pl Pt) ((M : ℤ) * m) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [divLim, Pb, nb]
  have hsum : ∑ a, nb a = (M : ℤ) + M * m := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [nb, M]
  have hy : ∀ p : ι × Fin (M + 1), x p.1 * t ^ (p.2 : ℕ) ∈ LSp (divLim pl P' n') := by
    rintro ⟨j, b⟩
    rw [hP'1, norms_le_uniformBound]
    refine riemannRochSpace_mono₄ ?_ (RiemannRochSpaceMul.riemannRochSpace_mul_mem (hQ j) (pow_mem_lSp_single pl Pt m t ht b))
    apply add_le_add
    · exact Finset.single_le_sum (f := fun j => divLim pl (Q j) (fun _ => (1 : ℤ)))
        (fun j _ => divLim_one_nonneg pl (Q j)) (Finset.mem_univ j)
    · apply divisor_single_le_single₂
      have hb : (b : ℕ) ≤ M := Nat.lt_succ_iff.1 b.2
      have : ((b : ℕ) : ℤ) ≤ M := by exact_mod_cast hb
      nlinarith
  refine ⟨M, linearDependent_of_eventualGenus hs h1 h2 h4 P' n' _ hy ?_⟩
  rw [hP'3, hsum, Fintype.card_prod, Fintype.card_fin]
  have hc : ((m : ℤ) + 1) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  push_cast
  have hM0 : (0 : ℤ) ≤ M := by positivity
  rw [max_lt_iff]
  constructor <;> nlinarith

end UltralimitFunctionField
end G
end PadicSections
