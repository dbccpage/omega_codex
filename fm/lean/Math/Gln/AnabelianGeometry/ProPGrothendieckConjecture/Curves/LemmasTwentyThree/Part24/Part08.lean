import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open Finset Module ProPGrothendieck.CurveTowers.S
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver)
open scoped Pointwise
variable {p : ℕ} {X : CharPTower p} {V : OpenSubgroup X.F}
abbrev placesWithParameter (X : CharPTower p) : Type := {z : ValuationSubring X.E × X.E // X.IsParameterAtPlace z.1 z.2}
def placeOrbitSetoid (X : CharPTower p) (V : OpenSubgroup X.F) : Setoid (placesWithParameter X) := ⟨fun z z' => ∃ γ ∈ V, z.1.1 = γ • z'.1.1, fun _ => ⟨1, one_mem _, (one_smul _ _).symm⟩,
  fun ⟨γ, m, e⟩ => ⟨γ⁻¹, inv_mem m, by rw [e, inv_smul_smul]⟩, fun ⟨γ, m, e⟩ ⟨δ, m', e'⟩ => ⟨γ * δ, mul_mem m m', by rw [e, e', mul_smul]⟩⟩
theorem x2_sec {ι : Type} (ζ : ι → placesWithParameter X) (hi : ∀ i j, Quotient.mk (placeOrbitSetoid X V) (ζ i) = Quotient.mk (placeOrbitSetoid X V) (ζ j) → i = j) : ∃ t : Quotient (placeOrbitSetoid X V) → placesWithParameter X, (∀ q, Quotient.mk (placeOrbitSetoid X V) (t q) = q) ∧
    (∀ i, t (Quotient.mk (placeOrbitSetoid X V) (ζ i)) = ζ i) ∧ ∀ q, (∀ i, q ≠ Quotient.mk (placeOrbitSetoid X V) (ζ i)) → t q = q.out := by
  classical
  refine ⟨fun q => if h : ∃ i, Quotient.mk (placeOrbitSetoid X V) (ζ i) = q then ζ h.choose else q.out, fun q => ?_, fun i => ?_, fun q o => dif_neg fun ⟨i, e⟩ => o i e.symm⟩
  · by_cases h : ∃ i, Quotient.mk (placeOrbitSetoid X V) (ζ i) = q
    · simp only [dif_pos h]
      exact h.choose_spec
    · simp only [dif_neg h]
      exact q.out_eq
  · have h : ∃ j, Quotient.mk (placeOrbitSetoid X V) (ζ j) = Quotient.mk (placeOrbitSetoid X V) (ζ i) := ⟨i, rfl⟩
    simp only [dif_pos h]
    exact congrArg ζ (hi _ _ h.choose_spec)
theorem ev_smul_place_iff_inv_smul {W : ValuationSubring X.E} {u : X.E} {a : X.k} (γ : X.F) : X.HasValueAtPlace₈ (γ • W) u a ↔ X.HasValueAtPlace₈ W (γ⁻¹ • u) a := by
  unfold CharPTower.HasValueAtPlace₈
  rw [← smul_inv_smul γ (u - algebraMap X.k X.E a), valuation_smul_lt_one_iff₂, smul_sub, smul_algebraMap]
theorem ev_unique_of_place {W : ValuationSubring X.E} {u : X.E} {a a' : X.k} (w : IsPlaceTrivialOnConstants X.k W) (h : X.HasValueAtPlace₈ W u a) (h' : X.HasValueAtPlace₈ W u a') : a = a' := by
  have := algebraMap_eq_zero_of_valuation_lt_one w (c := a - a') (by
    rw [map_sub, show algebraMap X.k X.E a - algebraMap X.k X.E a' = (u - algebraMap X.k X.E a') - (u - algebraMap X.k X.E a) by ring]
    exact Valuation.map_sub_lt _ h' h)
  exact sub_eq_zero.1 ((map_eq_zero _).1 this)
theorem Of_of_eq_smul {I I' : Type} {U : Subgroup X.F} {S : I → ValuationSubring X.E} {S' : I' → ValuationSubring X.E} (h : ∀ i, ∃ j, ∃ γ ∈ U, S i = γ • S' j) {W : ValuationSubring X.E} (o : PlaceCondition X U S' W) : PlaceCondition X U S W :=
  ⟨o.1, fun i γ m e => by
    obtain ⟨j, δ, m', e'⟩ := h i
    exact o.2 j (γ * δ) (mul_mem m m') (by rw [mul_smul, ← e', e])⟩
variable (p1 : P1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary)
include ok in
theorem fixed_logDeriv_div_derivation {f s : X.E} (h : X.IsFixedBySubgroup₆ V f) (h' : X.IsFixedBySubgroup₆ ⊤ s) : X.IsFixedBySubgroup₆ V (X.d f / f / X.d s) := fun γ u => by
  have dg := ok.2.2.2.2.2.1
  rw [div_eq_mul_inv, div_eq_mul_inv, smul_mul', smul_mul', smul_inv'', smul_inv'', ← dg, ← dg, h γ u, h' γ trivial]
include p1 hp ok
theorem div_derivation_mem_of_other_parameter (V : OpenSubgroup X.F) {W : ValuationSubring X.E} {s s' m : X.E} (h : X.IsParameterAtPlace W s) (h' : X.IsParameterAtPlace W s') (g : m / X.d s ∈ W) : m / X.d s' ∈ W := by
  have sW : s ∈ W := (W.valuation_le_one_iff s).1 h.2.2.1.le
  have fs : X.IsFixedBySubgroup₆ V s := fun γ _ => h.2.1 γ trivial
  obtain ⟨d0, -⟩ := x2_reg p1 hp ok h fs sW
  obtain ⟨d1, e⟩ := x2_reg p1 hp ok h' fs sW
  rw [show m / X.d s' = m / X.d s * (X.d s / X.d s') by field_simp]
  exact mul_mem g e
theorem x2_inf (V : OpenSubgroup X.F) {ι : Type} [Finite ι] (A : ι → ValuationSubring X.E) (pl : ∀ i, IsPlaceTrivialOnConstants X.k (A i)) : ∃ z : placesWithParameter X, ∀ i (γ : X.F), γ • A i ≠ z.1.1 := by
  obtain ⟨h1, h2, -⟩ := p1 p X V hp ok
  have fx := ok.2.2.2.1
  have dx := ok.2.2.2.2.1
  have uqv : ∀ i, ∃ c₀ : X.k, ∀ c, X.HasValueAtPlace₈ (A i) X.x c → c = c₀ := fun i => by
    by_cases e : ∃ c, X.HasValueAtPlace₈ (A i) X.x c
    · obtain ⟨c₀, h⟩ := e
      exact ⟨c₀, fun c hc => ev_unique_of_place (pl i) hc h⟩
    · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ e⟩
  choose c₀ hc₀ using uqv
  obtain ⟨c, hc⟩ := (Set.finite_range c₀).infinite_compl.nonempty
  have d1 : X.d (X.x - algebraMap X.k X.E c) = 1 := by rw [map_sub, dx, X.d.map_algebraMap, sub_zero]
  have n0 : X.x - algebraMap X.k X.E c ≠ 0 := fun e => by simp [e] at d1
  obtain ⟨z, hz⟩ : ∃ z : placesWithParameter X, (X.x - algebraMap X.k X.E c)⁻¹ ∉ z.1.1 := by
    by_contra! o
    obtain ⟨c', e⟩ := h2 _ fun W w => by
      obtain ⟨s, hs⟩ := (h1 W w).1
      exact o ⟨(W, s), hs⟩
    have := congrArg X.d e
    rw [X.d.map_algebraMap, X.d.leibniz_inv, d1] at this
    simp [n0] at this
  refine ⟨z, fun i γ e => hc ⟨i, (hc₀ i c ?_).symm⟩⟩
  have ev : X.HasValueAtPlace₈ z.1.1 X.x c := z.1.1.mem_nonunits_iff.1 (z.1.1.mem_nonunits_iff_or.2 (.inr hz))
  rw [← e, ev_smul_place_iff_inv_smul, fx _ trivial] at ev
  exact ev
theorem x2_pt [Fact p.Prime] [Algebra (ZMod p) X.k] (r : placesWithParameter X → X.E →ₗ[X.k] X.k) (hr : ∀ z : placesWithParameter X, p2L z.1.1 z.1.2 (r z)) {J : Type} [Fintype J] (P : Option J → ValuationSubring X.E) (ds : PlacesInDistinctOrbits X V P)
    (G : ∀ j, ∃ m ∈ LogFormsWithPolesInOrbits X V ![P (some j), P none] V, ¬ IsRegularFormAt X (P (some j)) m) :
    ∃ M : AddSubmonoid X.E, (M : Set X.E) = LogFormsWithPolesInOrbits X V P V ∧ (M : Set X.E).Finite ∧
      (∃ μ : V.toSubgroup × (J → ZMod p) → X.E, Set.range μ = M ∧ ∀ g (z : placesWithParameter X), PlaceCondition X V P z.1.1 → ∀ n φ c (a : Option J → X.k), X.HasPolarPartOnOrbit V z.1.1 (z.1.2⁻¹ ^ (n + 1)) φ c → (∀ j, X.HasValueAtPlace₈ (P j) φ (a j)) →
        c g.1.1 + ∑ j, algebraMap (ZMod p) X.k (g.2 j) * (a (some j) - a none) = r z (z.1.2⁻¹ ^ (n + 1) * (μ g / X.d z.1.2))) ∧
      ∀ z : placesWithParameter X, PlaceCondition X V P z.1.1 → ∀ m ∈ M, ∀ m' ∈ M, (∀ n, r z (z.1.2⁻¹ ^ (n + 1) * ((m - m') / X.d z.1.2)) = 0) → m = m' := by
  classical
  obtain ⟨h1, h2, -⟩ := p1 p X V hp ok
  choose sP hsP using fun i => (h1 (P i) (ds i).1).1
  let ζ : Option J → placesWithParameter X := fun i => ⟨(P i, sP i), hsP i⟩
  have ζi : ∀ i j, Quotient.mk (placeOrbitSetoid X V) (ζ i) = Quotient.mk (placeOrbitSetoid X V) (ζ j) → i = j := fun i j e => by
    obtain ⟨γ, m, e⟩ := Quotient.exact e
    exact ((ds j).2 i γ m e.symm).symm
  have main : ∀ t : Quotient (placeOrbitSetoid X V) → placesWithParameter X, (∀ q, Quotient.mk (placeOrbitSetoid X V) (t q) = q) → (∀ i, t (Quotient.mk (placeOrbitSetoid X V) (ζ i)) = ζ i) →
      ∃ M : AddSubmonoid X.E, (M : Set X.E) = LogFormsWithPolesInOrbits X V P V ∧ (M : Set X.E).Finite ∧
      (∃ μ : V.toSubgroup × (J → ZMod p) → X.E, Set.range μ = M ∧ ∀ g q, PlaceCondition X V P (t q).1.1 → ∀ n φ c (a : Option J → X.k), X.HasPolarPartOnOrbit V (t q).1.1 ((t q).1.2⁻¹ ^ (n + 1)) φ c → (∀ j, X.HasValueAtPlace₈ (P j) φ (a j)) →
        c g.1.1 + ∑ j, algebraMap (ZMod p) X.k (g.2 j) * (a (some j) - a none) = r (t q) ((t q).1.2⁻¹ ^ (n + 1) * (μ g / X.d (t q).1.2))) ∧
      ∀ q, PlaceCondition X V P (t q).1.1 → ∀ m ∈ M, ∀ m' ∈ M, (∀ n, r (t q) ((t q).1.2⁻¹ ^ (n + 1) * ((m - m') / X.d (t q).1.2)) = 0) → m = m' := by
    intro t ht hζ
    have cov : ∀ W', IsPlaceTrivialOnConstants X.k W' → ∃ q, ∃ γ ∈ V, W' = γ • (t q).1.1 := fun W' w => by
      obtain ⟨s, hs⟩ := (h1 W' w).1
      exact ⟨Quotient.mk (placeOrbitSetoid X V) ⟨(W', s), hs⟩, Quotient.exact (ht (Quotient.mk (placeOrbitSetoid X V) ⟨(W', s), hs⟩)).symm⟩
    have uq : ∀ q q', ∀ γ ∈ V, (t q').1.1 = γ • (t q).1.1 → q' = q := fun q q' γ m e => by
      rw [← ht q, ← ht q']
      exact Quotient.sound ⟨γ, m, e⟩
    have key : ∀ q i, ∀ γ ∈ V, γ • P i = (t q).1.1 → q = Quotient.mk (placeOrbitSetoid X V) (ζ i) := fun q i γ m e => by
      rw [← ht q]
      exact Quotient.sound ⟨γ, m, e.symm⟩
    have off : ∀ q, (q ≠ Quotient.mk (placeOrbitSetoid X V) (ζ none) ∧ ∀ j, q ≠ Quotient.mk (placeOrbitSetoid X V) (ζ (some j))) ↔ PlaceCondition X V P (t q).1.1 := fun q =>
      ⟨fun o => ⟨(t q).2.1, fun i γ m e => by
        rcases i with _ | j
        exacts [o.1 (key q _ γ m e), o.2 j (key q _ γ m e)]⟩, fun o => by
        have : ∀ i, q ≠ Quotient.mk (placeOrbitSetoid X V) (ζ i) := fun i e => o.2 i 1 (one_mem _) (by rw [one_smul, e, hζ])
        exact ⟨this _, fun j => this _⟩⟩
    obtain ⟨z₀, hz₀⟩ := x2_inf p1 hp ok V P fun i => (ds i).1
    have o₀ : PlaceCondition X V P (t (Quotient.mk (placeOrbitSetoid X V) z₀)).1.1 := ⟨(t _).2.1, fun i γ m e => by
      obtain ⟨δ, -, e'⟩ := Quotient.exact (ht (Quotient.mk (placeOrbitSetoid X V) z₀))
      exact hz₀ i (δ⁻¹ * γ) (by rw [mul_smul, e, e', inv_smul_smul])⟩
    obtain ⟨M, hM, fin, ⟨μ, μ1, μ2⟩, μ3⟩ := x2_main p1 hp ok (W := fun q => (t q).1.1) (s := fun q => (t q).1.2) (r := fun q => r (t q)) (fun q => (t q).2) (fun q => hr (t q)) cov uq
      (fun j => Quotient.mk (placeOrbitSetoid X V) (ζ (some j))) (Quotient.mk (placeOrbitSetoid X V) (ζ none)) (fun j j' e => Option.some_injective _ (ζi _ _ e)) (fun j e => Option.some_ne_none j (ζi _ _ e))
      (Quotient.mk (placeOrbitSetoid X V) z₀) ((off _).2 o₀) fun j => by
        obtain ⟨_, ⟨⟨f, f1, rfl⟩, f2⟩, f3⟩ := G j
        refine ⟨f, f1, fun q a b => f2 _ ⟨(t q).2.1, Fin.forall_fin_two.2 ⟨fun γ m e => a (key q _ γ m e), fun γ m e => b (key q _ γ m e)⟩⟩ _ (t q).2, fun w => f3 fun s' hs' => ?_⟩
        simp only [hζ] at w
        exact div_derivation_mem_of_other_parameter p1 hp ok V (hsP _) hs' w
    refine ⟨M, Set.ext fun m => (hM m).trans (and_congr_right fun ⟨f, f1, e⟩ => ⟨fun g W' w s' hs' => ?_, fun g q o => g _ ((off q).1 o) _ (t q).2⟩), fin,
      ⟨μ, μ1, fun g q o n φ c a po ea => μ2 g q ((off q).2 o) n φ c (fun j => a (some j)) (a none) po (fun j => by simpa only [hζ] using ea (some j)) (by simpa only [hζ] using ea none)⟩,
      fun q o => μ3 q ((off q).2 o)⟩
    obtain ⟨q, γ, mγ, rfl⟩ := cov W' w.1
    have oq : PlaceCondition X V P (t q).1.1 := ⟨(t q).2.1, fun i δ m e => w.2 i (γ * δ) (mul_mem mγ m) (by rw [mul_smul, e])⟩
    refine div_derivation_mem_of_other_parameter p1 hp ok V (extendsImageOnConstants_smul γ (t q).2) hs' ((p2_mem ?_ mγ).2 (g q ((off q).2 oq)))
    rw [e]
    exact fixed_logDeriv_div_derivation ok f1 (t q).2.2.1
  obtain ⟨t₀, a₀, b₀, c₀⟩ := x2_sec ζ ζi
  obtain ⟨M, hM, fin, ⟨μ, μ1, μ2⟩, -⟩ := main t₀ a₀ b₀
  have two : ∀ z : placesWithParameter X, PlaceCondition X V P z.1.1 → (∀ m ∈ M, ∀ m' ∈ M, (∀ n, r z (z.1.2⁻¹ ^ (n + 1) * ((m - m') / X.d z.1.2)) = 0) → m = m') ∧
      ∀ g n φ c (a : Option J → X.k), X.HasPolarPartOnOrbit V z.1.1 (z.1.2⁻¹ ^ (n + 1)) φ c → (∀ j, X.HasValueAtPlace₈ (P j) φ (a j)) →
        c g.1.1 + ∑ j, algebraMap (ZMod p) X.k (g.2 j) * (a (some j) - a none) = r z (z.1.2⁻¹ ^ (n + 1) * (μ g / X.d z.1.2)) := by
    intro z oz
    let ζ' : Option (Option J) → placesWithParameter X := fun o => o.elim z ζ
    have zn : ∀ i, Quotient.mk (placeOrbitSetoid X V) z ≠ Quotient.mk (placeOrbitSetoid X V) (ζ i) := fun i e => by
      obtain ⟨γ, m, e⟩ := Quotient.exact e
      exact oz.2 i γ m e.symm
    obtain ⟨t₁, a₁, b₁, c₁⟩ := x2_sec ζ' (by
      rintro (_ | i) (_ | j) e
      exacts [rfl, absurd e (zn j), absurd e.symm (zn i), congrArg some (ζi i j e)])
    obtain ⟨M', hM', -, ⟨μ', μ1', μ2'⟩, μ3'⟩ := main t₁ a₁ fun i => b₁ (some i)
    have MM : ∀ m, m ∈ M ↔ m ∈ M' := fun m => by rw [← SetLike.mem_coe, hM, ← hM', SetLike.mem_coe]
    have bz : t₁ (Quotient.mk (placeOrbitSetoid X V) z) = z := b₁ none
    have u3 := μ3' (Quotient.mk (placeOrbitSetoid X V) z)
    rw [bz] at u3
    refine ⟨fun m u m' u' => u3 oz m ((MM m).1 u) m' ((MM m').1 u'), fun g n φ c a po ea => ?_⟩
    obtain ⟨z₁, hz₁⟩ := x2_inf p1 hp ok V (fun o : Option (Option J) => (ζ' o).1.1) fun o => (ζ' o).2.1
    have q1 : ∀ o, Quotient.mk (placeOrbitSetoid X V) z₁ ≠ Quotient.mk (placeOrbitSetoid X V) (ζ' o) := fun o e => by
      obtain ⟨γ, -, e⟩ := Quotient.exact e
      exact hz₁ o γ e.symm
    have e01 : t₀ (Quotient.mk (placeOrbitSetoid X V) z₁) = t₁ (Quotient.mk (placeOrbitSetoid X V) z₁) := (c₀ _ fun i => q1 (some i)).trans (c₁ _ q1).symm
    have o1 : PlaceCondition X V P (t₁ (Quotient.mk (placeOrbitSetoid X V) z₁)).1.1 := ⟨(t₁ _).2.1, fun i γ m e => by
      obtain ⟨δ, -, e'⟩ := Quotient.exact (a₁ (Quotient.mk (placeOrbitSetoid X V) z₁))
      exact hz₁ (some i) (δ⁻¹ * γ) (by rw [mul_smul]; exact (congrArg (δ⁻¹ • ·) (e.trans e')).trans (inv_smul_smul _ _))⟩
    have eq : μ g = μ' g := μ3' _ o1 _ ((MM _).1 (μ1.le ⟨g, rfl⟩)) _ (μ1'.le ⟨g, rfl⟩) fun n => by
      obtain ⟨φ, c, po⟩ := exists_pole_cocycle_of_fixed (V := V) (a := (t₁ (Quotient.mk (placeOrbitSetoid X V) z₁)).1.2⁻¹ ^ (n + 1)) (t₁ (Quotient.mk (placeOrbitSetoid X V) z₁)).1.1 p1 hp ok fun γ _ => by
        rw [smul_pow', smul_inv'', (t₁ _).2.2.1 γ trivial]
      choose a ha using fun i => (h1 (P i) (ds i).1).2.1 φ ((po.1 _ (ds i).1).2 fun γ m e => o1.2 i γ⁻¹ (inv_mem m) (by rw [e, inv_smul_smul]))
      have x := μ2' g _ o1 n φ c a po ha
      have y := μ2 g (Quotient.mk (placeOrbitSetoid X V) z₁)
      rw [e01] at y
      rw [sub_div, mul_sub, map_sub, ← x, ← y o1 n φ c a po ha, sub_self]
    have x := μ2' g (Quotient.mk (placeOrbitSetoid X V) z)
    rw [bz] at x
    rw [eq]
    exact x oz n φ c a po ea
  exact ⟨M, hM, fin, ⟨μ, μ1, fun g z oz => (two z oz).2 g⟩, fun z oz => (two z oz).1⟩
end ProPGrothendieck.CurveTowers.W.X
