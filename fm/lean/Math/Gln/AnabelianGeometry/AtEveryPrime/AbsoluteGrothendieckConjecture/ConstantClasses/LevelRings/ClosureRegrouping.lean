import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ClosureRegrouping
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.GroupLikeElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Representatives

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
open Classical

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

def lpP (n : ℕ) (F' : Subfield D.K) (f : IteratedPowerSeries D.K) : Prop := T2 (D.r n) (D.ρ n) f ∧ InF F' f

theorem lp_rn_iff {n : ℕ} {F' : Subfield D.K} {f : IteratedPowerSeries D.K} {T : Finset (Fin h → ℤ_[p])}
    {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} : D.IsLevelDecomposition₂ n F' f T g ↔ f = ∑ a ∈ T, D.br a * g a ∧ ∀ a ∈ T, D.lpP n F' (g a) :=
  Iff.rfl

theorem lp_Psub (n : ℕ) (F' : Subfield D.K) : ∃ S : Subring (IteratedPowerSeries D.K), ∀ f, f ∈ S ↔ D.lpP n F' f := by
  obtain ⟨S1, h1⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
  obtain ⟨S2, h2⟩ := exists_subring_coeffs_mem_subfield F'
  exact ⟨S1 ⊓ S2, fun f => by rw [Subring.mem_inf, h1, h2]; rfl⟩
variable {n : ℕ} {F' : Subfield D.K}

theorem lp_P_mul {f g : IteratedPowerSeries D.K} (hf : D.lpP n F' f) (hg : D.lpP n F' g) : D.lpP n F' (f * g) := by
  obtain ⟨S, hS⟩ := D.lp_Psub n F'; exact (hS _).1 (S.mul_mem ((hS _).2 hf) ((hS _).2 hg))

theorem lp_P_add {f g : IteratedPowerSeries D.K} (hf : D.lpP n F' f) (hg : D.lpP n F' g) : D.lpP n F' (f + g) := by
  obtain ⟨S, hS⟩ := D.lp_Psub n F'; exact (hS _).1 (S.add_mem ((hS _).2 hf) ((hS _).2 hg))

theorem lp_P_neg {f : IteratedPowerSeries D.K} (hf : D.lpP n F' f) : D.lpP n F' (-f) := by
  obtain ⟨S, hS⟩ := D.lp_Psub n F'; exact (hS _).1 (S.neg_mem ((hS _).2 hf))

theorem lp_P_sub {f g : IteratedPowerSeries D.K} (hf : D.lpP n F' f) (hg : D.lpP n F' g) : D.lpP n F' (f - g) := by
  obtain ⟨S, hS⟩ := D.lp_Psub n F'; exact (hS _).1 (S.sub_mem ((hS _).2 hf) ((hS _).2 hg))

theorem lp_P_zero : D.lpP n F' 0 := by
  obtain ⟨S, hS⟩ := D.lp_Psub n F'; exact (hS _).1 S.zero_mem

theorem lp_P_one : D.lpP n F' 1 := by
  obtain ⟨S, hS⟩ := D.lp_Psub n F'; exact (hS _).1 S.one_mem

theorem lp_P_sum {ι : Type} (I : Finset ι) (u : ι → IteratedPowerSeries D.K) (hu : ∀ i ∈ I, D.lpP n F' (u i)) :
    D.lpP n F' (∑ i ∈ I, u i) := by
  obtain ⟨S, hS⟩ := D.lp_Psub n F'; exact (hS _).1 (sum_mem fun i hi => (hS _).2 (hu i hi))

theorem levelComponent_bracket (hF : D.F ≤ F') {t : Fin h → ℤ_[p]} (ht : D.InLevelSublattice n t) : D.lpP n F' (D.br t) :=
  ⟨(D.br_OP_and_ga_eq_one n ht).1.1, fun i j => hF ((D.br_OP_and_ga_eq_one n ht).1.2 i j)⟩

theorem lp_P_top {f : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) : D.lpP n ⊤ f := ⟨hf, fun _ _ => Subfield.mem_top _⟩

theorem levelGaussNorm_zero : D.ga n 0 = 0 := by simp [PBAtEveryPrime.ga, g2, co]

theorem twoVarTate_sum_and_levelGaussNorm_le {ι : Type} (I : Finset ι) (u : ι → IteratedPowerSeries D.K) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i ∈ I, T2 (D.r n) (D.ρ n) (u i) ∧ D.ga n (u i) ≤ C) :
    T2 (D.r n) (D.ρ n) (∑ i ∈ I, u i) ∧ D.ga n (∑ i ∈ I, u i) ≤ C := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨(D.lp_P_zero (F' := ⊤)).1, by rw [D.levelGaussNorm_zero]; exact hC⟩
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hu a (Finset.mem_insert_self a I)
    have h2 := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
    refine ⟨(D.lp_P_add (D.lp_P_top h1.1) (D.lp_P_top h2.1)).1, ?_⟩
    exact (g2_add (D.r_pos n) (D.ρ_pos n) h1.1 h2.1).trans (max_le h1.2 h2.2)

theorem ga_br_mul {t : Fin h → ℤ_[p]} (ht : D.InLevelSublattice n t) {u : IteratedPowerSeries D.K} (hu : T2 (D.r n) (D.ρ n) u) :
    D.ga n (D.br t * u) = D.ga n u := by
  unfold PBAtEveryPrime.ga; rw [g2_mul (D.r_pos n) (D.ρ_pos n) (D.br_OP_and_ga_eq_one n ht).1.1 hu]
  change D.ga n (D.br t) * _ = _; rw [(D.br_OP_and_ga_eq_one n ht).2.1, one_mul]

theorem lp_regroup {ι : Type} (I : Finset ι) (e : ι → Fin h → ℤ_[p]) (u : ι → IteratedPowerSeries D.K)
    (S : Finset (Fin h → ℤ_[p])) (φ : ι → Fin h → ℤ_[p]) (hφ : ∀ i ∈ I, φ i ∈ S) :
    ∑ i ∈ I, D.br (e i) * u i =
      ∑ c ∈ S, D.br c * ∑ i ∈ I.filter (fun i => φ i = c), D.br (e i - c) * u i := by
  rw [← Finset.sum_fiberwise_of_maps_to hφ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← D.bracket_add₃, add_sub_cancel]

theorem lp_regroup_to (hF : D.F ≤ F') {ι : Type} (I : Finset ι) (e : ι → Fin h → ℤ_[p]) (u : ι → IteratedPowerSeries D.K)
    (hu : ∀ i ∈ I, D.lpP n F' (u i)) (S : Finset (Fin h → ℤ_[p])) (φ : ι → Fin h → ℤ_[p])
    (hφ : ∀ i ∈ I, φ i ∈ S) (ht : ∀ i ∈ I, D.InLevelSublattice n (e i - φ i)) :
    ∃ G, D.IsLevelDecomposition₂ n F' (∑ i ∈ I, D.br (e i) * u i) S G ∧
      ∀ C : ℝ, 0 ≤ C → (∀ i ∈ I, D.ga n (u i) ≤ C) → ∀ c ∈ S, D.ga n (G c) ≤ C := by
  refine ⟨fun c => ∑ i ∈ I.filter (fun i => φ i = c), D.br (e i - c) * u i, ?_, ?_⟩
  · refine ⟨D.lp_regroup I e u S φ hφ, fun c _ => D.lp_P_sum _ _ fun i hi => ?_⟩
    obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
    exact D.lp_P_mul (D.levelComponent_bracket hF (ht i hi')) (hu i hi')
  · intro C hC hb c _
    refine (D.twoVarTate_sum_and_levelGaussNorm_le _ _ hC fun i hi => ?_).2
    obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
    refine ⟨(D.lp_P_mul (D.levelComponent_bracket le_top (ht i hi')) (D.lp_P_top (hu i hi').1)).1, ?_⟩
    rw [D.ga_br_mul (ht i hi') (hu i hi').1]; exact hb i hi'

theorem lp_family (hF : D.F ≤ F') {ι : Type} (I : Finset ι) (e : ι → Fin h → ℤ_[p]) (u : ι → IteratedPowerSeries D.K)
    (hu : ∀ i ∈ I, D.lpP n F' (u i)) :
    ∃ S G, D.IsLevelDecomposition₂ n F' (∑ i ∈ I, D.br (e i) * u i) S G ∧
      ∀ C : ℝ, 0 ≤ C → (∀ i ∈ I, D.ga n (u i) ≤ C) → ∀ c ∈ S, D.ga n (G c) ≤ C := by
  obtain ⟨G, h1, h2⟩ := D.lp_regroup_to hF I e u hu (I.image e) e (fun i hi => Finset.mem_image_of_mem e hi)
    (fun i _ => D.inLevelSublattice_sub_self n (e i))
  exact ⟨_, G, h1, h2⟩

theorem lp_to_Xi (hF : D.F ≤ F') {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ) {ι : Type} (I : Finset ι)
    (e : ι → Fin h → ℤ_[p]) (u : ι → IteratedPowerSeries D.K) (hu : ∀ i ∈ I, D.lpP n F' (u i)) :
    ∃ G, D.IsLevelDecomposition₂ n F' (∑ i ∈ I, D.br (e i) * u i) Ξ G ∧
      ∀ C : ℝ, 0 ≤ C → (∀ i ∈ I, D.ga n (u i) ≤ C) → ∀ c ∈ Ξ, D.ga n (G c) ≤ C := by
  choose φ hφ using fun a => (hΞ.2 a).exists
  exact D.lp_regroup_to hF I e u hu Ξ (fun i => φ (e i)) (fun i _ => (hφ (e i)).1) (fun i _ => (hφ (e i)).2)

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
