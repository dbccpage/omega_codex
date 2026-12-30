import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.PieriInterlacing
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.PieriRule

noncomputable section
namespace GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Change GeneralLinearForms.Arcs GeneralLinearForms.Arcs.PieriHermiteIntegrals
open scoped Classical
variable {E : Type} [Field E] [NumberField E] {M : ℕ} {v : Place E} {ψ : AddChar (Loc v) ℂ}

lemma hasSum_K (hh : St_haar E) (s : SelfDual ψ) {f : GL (Fin (M + 1)) (Loc v) → ℂ} (w : IntegralSphericalWhittaker ψ f) (c : ℂ) (ν : Fin (M + 1) → ℤ) :
    HasSum (fun μ => K (fun j => (pnorm v : ℂ) ^ j.1 * c) ν μ * f (tt v μ)) (step c f (tt v ν)) := by
  convert (Equiv.subLeft ν).hasSum_iff.2 (hasSum_step hh s w c ν) using 2 with μ
  simp only [K, Function.comp, Equiv.subLeft_apply, sub_sub_cancel, Pi.sub_apply, sub_nonneg, adj_iff, ite_mul, zero_mul]

variable (hh : St_haar E) (s : SelfDual ψ) {c : ℕ → ℂ} {p : ℕ → GL (Fin (M + 1)) (Loc v) → ℂ}
  (h : ∀ y, ∀ κ ∈ maximalCompact (M + 1) v, p 0 (upper y * κ) = ψ (simple y))
  (h' : ∀ g, p 0 g ≠ 0 → ∃ y, ∃ κ ∈ maximalCompact (M + 1) v, g = upper y * κ) (hp : ∀ i, p (i + 1) = step (c i) (p i))
include hh h h' hp s

lemma anti (i : ℕ) (ν : Fin (M + 1) → ℤ) (e : p i (tt v ν) ≠ 0) : Antitone ν := by
  cases i with
  | zero =>
    have := (shape hh s h h' hp 0 ν e).2
    intro a b _
    rw [this a (by omega), this b (by omega)]
  | succ i =>
    rw [hp, ← (hasSum_K hh s (wh hh h h' hp i) (c i) ν).tsum_eq] at e
    obtain ⟨μ, e⟩ := not_forall.1 (mt (fun z => (tsum_congr z).trans tsum_zero) e)
    obtain ⟨⟨a, b⟩, -⟩ := ite_ne_right_iff.1 (left_ne_zero_of_mul e)
    exact Fin.antitone_iff_succ_le.2 fun j => (b j).trans (a _)

lemma at_one (i : ℕ) (hi : i ≤ M + 1) : p i 1 = 1 := by
  have := value hh s h h' hp i hi 0
  simp only [Nat.cast_zero, ite_self, pow_zero] at this
  exact (congrArg (p i) tt_zero).symm.trans this

variable {u : Fin (M + 1) → ℂ} {a : ℕ → ℂ} (hu : ∀ i j, u j * ((pnorm v : ℂ) ^ j.1 * c i) = a i)
include hu

lemma rule (z : ℂ) (n : ℕ) (hn : n ≤ M + 1) (hz : ∀ i < n, 1 + z * a i ≠ 0) :
    Rule (fun j => z * u j) (∏ i ∈ Finset.range n, (1 + z * a i)) fun ν => p n (tt v ν) := by
  induction n with
  | zero =>
    intro ν n0 _
    rw [Finset.sum_eq_single ∅]
    · simp [show one (∅ : Finset (Fin (M + 1))) = 0 from funext fun _ => by simp [one]]
    · intro I _ e
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 e
      refine mul_eq_zero_of_right _ (by_contra fun e => ?_)
      have := (shape hh s h h' hp 0 _ e).2 j (by omega)
      have _ : 0 ≤ ν j := n0 j
      simp only [Pi.add_apply, one, hj, ite_true] at this
      omega
    · simp
  | succ n ih =>
    rw [Finset.prod_range_succ, hp]
    exact (ih (by omega) fun i hi => hz i (by omega)).step (fun j => by rw [mul_assoc, hu]) (hz n (by omega))
      (hasSum_K hh s (wh hh h h' hp n) (c n)) fun μ e => ⟨(shape hh s h h' hp n μ e).2 _ (by simp; omega), anti hh s h h' hp n μ e⟩

theorem pieri (n : ℕ) (hn : n ≤ M + 1) {ν : Fin (M + 1) → ℤ} (n0 : 0 ≤ ν) (na : Antitone ν) (j : ℕ) :
    ∑ I ∈ Finset.powersetCard j Finset.univ, (∏ b ∈ I, u b) * p n (tt v (ν + one I)) = ((Multiset.range n).map a).esymm j * p n (tt v ν) :=
  coeff a _ _ (fun z hz => by
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc] using rule hh s h h' hp hu z n hn hz ν n0 na) j

def appendZeros (m : ℕ) {r : ℕ} (l : Fin r → ℤ) : Fin m → ℤ := fun j => if h : j.1 < r then l ⟨j, h⟩ else 0

theorem pieri_pad (n r : ℕ) (hn : n ≤ r) (hr : r ≤ M + 1) {l : Fin r → ℤ} (n0 : 0 ≤ l) (na : Antitone l) (j : ℕ) :
    ∑ I ∈ Finset.powersetCard j Finset.univ, (∏ b ∈ I, u (b.castLE hr)) * p n (tt v (appendZeros _ (l + one I))) =
      ((Multiset.range n).map a).esymm j * p n (tt v (appendZeros _ l)) := by
  rw [← pieri hh s h h' hp hu n (hn.trans hr)]
  · refine Finset.sum_of_injOn (Finset.map (Fin.castLEEmb hr)) (Finset.map_injective _).injOn (fun I hI => by simpa using hI) (fun I hI e => ?_) fun I _ => ?_
    · refine mul_eq_zero_of_right _ (by_contra fun z => e ?_)
      have : ∀ b ∈ I, b.1 < r := fun b hb => by
        by_contra lt
        have := (shape hh s h h' hp n _ z).2 b (by omega)
        simp [appendZeros, one, hb, lt] at this
      have e : Finset.map (Fin.castLEEmb hr) (Finset.univ.filter fun b => b.castLE hr ∈ I) = I := by
        ext b
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, m, e⟩ => e ▸ m, fun m => ⟨⟨b, this b m⟩, m, rfl⟩⟩
      refine ⟨_, ?_, e⟩
      rw [← e] at hI
      simpa only [Finset.mem_coe, Finset.mem_powersetCard_univ, Finset.card_map] using hI
    · rw [Finset.prod_map]
      congr 3
      ext b
      by_cases lt : b.1 < r
      · have : b ∈ I.map (Fin.castLEEmb hr) ↔ ⟨b, lt⟩ ∈ I := Finset.mem_map' (a := (⟨b, lt⟩ : Fin r)) _
        simp only [appendZeros, one, lt, dite_true, Pi.add_apply, this]
      · have : b ∉ I.map (Fin.castLEEmb hr) := fun m => by
          obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 m
          exact lt x.2
        simp [appendZeros, one, lt, this]
  · intro b
    simp only [appendZeros]
    split_ifs
    · exact n0 _
    · rfl
  · intro x y e
    have : x.1 ≤ y.1 := e
    simp only [appendZeros]
    split_ifs
    · exact na e
    · omega
    · exact n0 _
    · rfl

end GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow
