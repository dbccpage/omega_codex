import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part04

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y Y₀ : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {A₀ : Cu X Y₀.Q} {l : Y.Q → ℂ_[p]} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
theorem conjugate_of_isParallelPair (tg : A.IsProPGroupOfCurve₂) (nh : A.NonhyperellipticSeparation) {u} {z : A₀.P} {V W : A.P} (a : IsParallelPair A₀ A u z V) (b : IsParallelPair A₀ A u z W) : A.AreConjugatePlaces₂ ⊤ V W := nh _ _ fun G g o => by
  obtain ⟨c, zc, hc⟩ := (cocycle_forms_eq_eigenforms Y.odd tg ⊤ (ζ := 1) (d1_zero _) (M := 0) (by simp) (η := 1) (by simp)).2.1 G (fun s m => by simpa using g.1 s m) g.2
  simpa using (hc W).symm.trans ((b c zc).1 ((a c zc).2 ((hc V).trans (by simp [o]))))
theorem h1c_three {I J : Type} {n : ℕ} (n3 : 3 ≤ n) {P : I → J → Prop} {S : I → Prop} {z : Fin n → I} {V : Fin n → J} (un : ∀ a j k, P a (V j) → P a (V k) → j = k)
    (rl : ∀ j k, j ≠ k → S (z j) ∧ P (z j) (V j) ∨ P (z k) (V j)) (j : Fin n) : S (z j) ∧ P (z j) (V j) := by
  by_contra o
  obtain ⟨a, a1⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) j
  obtain ⟨b, b1, b2⟩ := Fin.exists_ne_and_ne_of_two_lt j a (by omega)
  exact a1 ((rl a b b2.symm).elim (fun q => un _ _ _ q.2 ((rl j a a1.symm).resolve_left o)) fun q => un _ _ _ q ((rl j b b1.symm).resolve_left o))
theorem liftsToCocyclesOverFiniteSet_comp {ψ : Y₀.Q →* Y.Q} {τ : X.Au} (c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (cψ : Continuous ψ) (k : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₀.π s)) (t0 : A₀.IsProPGroupOfCurve₂) : LiftsToCocyclesOverFiniteSet A₀ A (· ∘ ψ) := by
  obtain ⟨S, f, j⟩ := near_mul_inv_conj_mem_geometric (A := A) c
  refine ⟨S, f, fun l z => ⟨LinearMap.funLeft _ _ ψ, fun c o => ⟨⟨fun n => (o.1 n).comp cψ, fun a b => (congrArg c (map_mul ψ a b)).trans (o.2 _ _)⟩, rfl⟩, rfl,
    fun s m μ κ g₀ g t => ⟨l (A.π (s * (τ⁻¹ * s * τ)⁻¹)), fun c o => ⟨-c (A.π (s * (τ⁻¹ * s * τ)⁻¹)), funext fun a => ?_⟩⟩⟩⟩
  have q : κ (ψ a) * A.π (s * (τ⁻¹ * s * τ)⁻¹) = A.π (s * (τ⁻¹ * s * τ)⁻¹) * ψ (μ a) := by
    obtain ⟨b, n, rfl⟩ := (galoisActionAndLayers_holds p X Y.odd _ A₀ t0).1 a
    rw [← (g₀.2 b n).2.2, ← (k b n).2, ← (g.2 _ (k b n).1).2.2, ← (k _ (g₀.2 b n).1).2, ← A.mp.mul _ (g.2 _ (k b n).1).1 _ (j s m), ← A.mp.mul _ (j s m) _ (k _ (g₀.2 b n).1).1]
    congr 1; group
  have q1 := congrArg l q
  have q2 := congrArg c q
  rw [map_mul_of_trivial_cocycle z, map_mul_of_trivial_cocycle z, add_comm, add_right_inj, show l (ψ (μ a)) = l (ψ a) from t.2 (l ∘ ψ) ⟨continuousOn_const, z.2.1.comp cψ.continuousOn fun _ _ => trivial, rfl, fun a _ b _ => by simp [trivial_cocycle_map_mul z]⟩ a trivial] at q1
  rw [o.2, o.2, q1] at q2
  change c (κ (ψ a)) = _ * c (ψ (μ a)) + _ * (ex (l (ψ a)) - 1)
  linear_combination q2
variable (U : cocyclesDeterminedByValues₂ p ⊤ x) (x0 : l (x i) ≠ 0) {F : Ix h → Y.Q → ℂ_[p]⟦X⟧} (hF : ∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = kv i k (ex ∘ l ∘ x - 1))
include U x0 hF
theorem h1c_vc (hs : Y.IsSurfaceSystemOf ⊤ x) (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (en : EnumeratesComplementOfPair₂ i e) {d} (o : IsFormalCocycle l d) : HasCocycleCoordinates x i e l d ((ex (l (x i)) - 1) ^ 2) (formalClassCoordinates l x i e d) :=
  ⟨o, pow_ne_zero _ (coeff_zero_exp_sub_one_and_ne_zero x0).2, (ex (l (x i)) - 1) * d (x i), funext fun j => by
    have := congrFun (smul_formalCocycle_eq_sum_formalClassCoordinates hs U hl en hF o) (x j)
    simp only [← (hF _).2, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Function.comp_apply, smul_eq_mul] at this ⊢
    linear_combination this⟩
theorem h1c_lift {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c) (o : sy (l ∘ x) (c ∘ x) = 0) : ∃ d, IsFormalCocycle l d ∧ (fun a => coeff 0 (d a)) = c := by
  have : ∀ k, ∃ d ∈ formalCocycleModule l, ∀ j, coeff 0 (d (x j)) = kv i k (l ∘ x) j := fun k => by
    have f := fun j => congrFun (hF k).2 j
    simp only [Function.comp_apply, kv, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul] at f
    have z := cocycle_lowest_coeff_of_mem_formalCocycleModule (hF k).1 0 (by simp)
    let c := fun u => mk fun n => coeff (n + 1) (F k u)
    have q : ∀ u, F k u = PowerSeries.X * c u := fun u => by
      have := U.ex z (dp_z0 z) (fun j => by simp only [f, map_sub, (coeff_exp_sub_one_mul _ _).1, sub_zero, Pi.zero_apply]) (show u ∈ ⊤ from trivial)
      rw [eq_X_mul_shift_add_const (F k u), ← coeff_zero_eq_constantCoeff_apply, show coeff 0 (F k u) = 0 from this, map_zero, add_zero]
    have : ∀ a b : Ix h, coeff 0 (standardSymplecticMatrix₃ a b : ℂ_[p]⟦X⟧) = standardSymplecticMatrix₃ a b := fun a b => by rcases a with k | k <;> simp [standardSymplecticMatrix₃, Pi.single_apply, apply_ite]
    exact ⟨c, ⟨fun n => by simpa [c] using (hF k).1.1 (n + 1), fun u v => mul_left_cancel₀ X_ne_zero (by rw [← q, (hF _).1.2, q, q]; ring)⟩, fun j => by
      simp [c, f, kv, (coeff_exp_sub_one_mul _ _).2, this, -coeff_zero_eq_constantCoeff]⟩
  choose d d1 d2 using this
  have m := sum_mem (t := Finset.univ) fun k _ => (formalCocycleModule l).smul_mem (C ((l (x i))⁻¹ * (symplecticIndexSign k * c (x k.swap)))) (d1 k)
  refine ⟨_, m, funext fun a => U.ex (cocycle_lowest_coeff_of_mem_formalCocycleModule m 0 (by simp)) z (fun j => ?_) (show a ∈ ⊤ from trivial)⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, coeff_C_mul, d2, mul_assoc _⁻¹, ← Finset.mul_sum]
  exact (inv_mul_eq_iff_eq_mul₀ x0).2 (mul_eq_sum_koszulVector_of_symplectic_eq_zero i j o).symm
omit U x0 hF
theorem h1c_ser {a ρ ρ' D D' B B' : ℂ_[p]⟦X⟧} (n : a ≠ 0) (m : ρ' ≠ 0) (q : ρ' * (a * D) = ρ * (a * D')) (q' : ρ' * (a * B) = ρ * (a * B')) (d : coeff 0 D = 0) (d' : coeff 0 D' = 0) (b : coeff 0 B = 0)
    (b' : coeff 0 B' ≠ 0) : coeff 1 D = 0 := by
  have := congrArg (coeff 1) (mul_left_cancel₀ (mul_ne_zero n m) (b := D * B') (c := D' * B) (by linear_combination B' * q - D' * q'))
  simpa [coeff_mul, Finset.Nat.antidiagonal_succ, d, d', b, b', -coeff_zero_eq_constantCoeff] using this
end ProPGrothendieck.HyperbolicCurves
