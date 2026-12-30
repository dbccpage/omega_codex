import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Global

open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} (o : Fin d ≃ n × X.Φ) {y : n → k} {c : Cx X n N}

include o in
theorem loc_exact (hr : r + 1 < d) (hc : c ∈ loc X N y (r + 1)) (h : dC c = 0) : ∃ b ∈ loc X N y r, dC b = c := by
  induction c using Germ.inductionOn
  exact CechLocalCohomology.exists_dC_eq_of_chart_exactness univ_mem hc h fun S hS _ ch => (CechLocalCohomology.exact_stalk o hS ch hr).1.bd

theorem loc_inj (hc : c ∈ loc X N y 0) (h : dC c = 0) (hn : Nonempty n) : c = 0 := by
  obtain ⟨f, m, rfl⟩ := hc
  obtain ⟨S, hS, e⟩ := CechLocalCohomology.ev_far.1 (Germ.coe_eq.1 ((cechDifferential_coe f).symm.trans h))
  obtain ⟨U, hU⟩ := Filter.nonempty_of_mem hS
  refine Germ.coe_eq.2 (.of_forall fun s => ?_)
  cases s with
  | nil => simpa [cob_cons] using e [U] (List.forall_mem_singleton.2 hU)
  | cons V s => simpa using m (V :: s) trivial

theorem glob_zero (hy : ¬ Dvd X N y) : glob X N y 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨f, m, rfl⟩
  refine Germ.coe_eq.2 (.of_forall fun s => ?_)
  cases s with
  | nil => exact CechLocalCohomology.sec_nil hy (by simpa using m [] trivial)
  | cons V s => simpa using m (V :: s) trivial

variable (N) in
theorem glob_exact : ∃ C : ℕ, C ≠ 0 ∧ ∀ y : n → k, Dvd X 0 y → ¬ Dvd X N y → ∀ r < d, ∀ c ∈ glob X N y (r + 1), dC c = 0 →
    (r + 1 = d → HasPoles o c 0) → ∃ b ∈ glob X N y r, dC b = C • c := by
  refine ⟨p ^ N, NeZero.ne _, fun y y0 y1 r hr c hc z h => ?_⟩
  obtain ⟨f, rfl, S₀, h₀, hp⟩ : ∃ f : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ), ↑f = c ∧ ∃ S ∈ chartsAvoidingLatticeFilter X n N,
      r + 1 = d → ∀ x, PoleAt o S f (Z.K.emb X.Φ x) 0 := by
    by_cases e : r + 1 = d
    · obtain ⟨f, a, S, b, c⟩ := h e; exact ⟨f, a, S, b, fun _ => c⟩
    · exact ⟨Quotient.out c, Quotient.out_eq c, _, univ_mem, fun h => absurd h e⟩
  obtain ⟨g, m, e⟩ := id hc
  rw [cechDifferential_coe] at z
  obtain ⟨S₁, h₁, ev⟩ := CechLocalCohomology.ev_far.1 ((Germ.coe_eq.1 e).and (Germ.coe_eq.1 z))
  refine CechLocalCohomology.exists_dC_eq_of_chart_exactness (c := p ^ N • f) (inter_mem h₀ h₁) (nsmul_mem hc _)
    ((cechDifferential_coe _).trans (Germ.coe_eq.2 ((Germ.coe_eq.1 z).mono fun s e => (cob_smul (c := f) (p ^ N)).trans (by rw [e, smul_zero])))) fun S hS le ch _ _ => ?_
  obtain ⟨a, -, T, lt, hT⟩ := CechLocalCohomology.wide_of_far hS
  exact hT.global o lt ch y0 y1 hr (fun s h => by simpa [h.1, (ev s fun U m => (le (h.2 U m)).2).1] using m s trivial)
    (fun s h => (ev s fun U m => (le (h.2 U m)).2).2) fun e x => by subst e; exact CechLocalCohomology.noPole o (hp rfl x) fun U m => (le (lt m)).1

theorem loc_top (hr : r + 1 = d) (hc : c ∈ glob X N y d) (h : dC c = 0) {φ} (hφ : HasPoles o c φ) (z : Vanishes X φ) :
    ∃ b ∈ loc X N y r, dC b = c := by
  subst hr
  obtain ⟨f, rfl, S₀, h₀, hp⟩ := hφ
  refine CechLocalCohomology.exists_dC_eq_of_chart_exactness h₀ (glob_le hc) h fun S hS le ch m cy => ?_
  obtain ⟨a, a0, T, lt, hT⟩ := CechLocalCohomology.wide_of_far hS
  obtain ⟨U, hU, cl⟩ := CechLocalCohomology.exists_clear (N := N) z a0
  exact .extend' (fun s t h => CechFormalProperties.stalk_mono fun U m => ch U (h U m)) lt (fun i s h j => hT.exact_stalk o (h.ch ch)) m cy
    (hT.bd_stalk (w := []) o (by simp) hU le_rfl (fun s h => m s (h.mono lt)) (cy.mono lt) fun _ =>
      CechLocalCohomology.all_lat hT.lev.tors fun x a b => CechLocalCohomology.noPole o (cl x a b ▸ hp x) (lt.trans le))

variable (N) in
theorem exists_poles : ∃ C : ℕ, C ≠ 0 ∧ ∀ y : n → k, Dvd X 0 y → ¬ Dvd X N y → ∀ φ ∈ ball X N y,
    ∃ c ∈ glob X N y d, dC c = 0 ∧ HasPoles o c (C • φ) := by
  obtain ⟨C, C0, h⟩ := CechLocalCohomology.exists_pole (N := N) o
  let δ : Cx X n N →+ Cx X n N := .mk' dC fun _ _ => cechDifferential_add
  refine ⟨C, C0, fun y y0 y1 => (AddSubgroup.closure_le (.ofSub {φ | ∃ c ∈ glob X N y d, δ c = 0 ∧ HasPoles o c (C • φ)}
    ⟨0, 0, zero_mem _, map_zero _, by rw [smul_zero]; exact hasPoles_zero⟩ fun _ ⟨c, m, z, h⟩ _ ⟨c', m', z', h'⟩ =>
      ⟨c - c', sub_mem m m', by rw [map_sub, z, z', sub_zero], by rw [← sub_eq_add_neg, smul_sub]; exact h.sub h'⟩)).2 ?_⟩
  rintro _ ⟨a, x, y', b, hy, ha, hb, rfl⟩
  obtain ⟨f, m, z, hp⟩ := h y y' x a b y0 y1 hy ha hb
  have hS := CechLocalCohomology.van_mem (X := X) (N := N) (CechLocalCohomology.ne_of_le ha) x
  refine ⟨_, CechLocalCohomology.coe_mem_cochains m d, (cechDifferential_coe _).trans (Germ.coe_eq.2 (CechLocalCohomology.ev_far.2 ⟨_, hS, fun s h => ?_⟩)), _, rfl, _, hS,
    fun l => CechFormalProperties.Pole.poleAt ?_ fun U h => CechFormalProperties.ok_of_isChart h.1⟩
  · by_cases l : s.length = d + 1
    · exact (cob_congr fun t _ e => if_pos (by omega)).trans (z s ⟨l, h⟩)
    · exact (cob_congr fun t _ e => if_neg (by omega)).trans cob_zero
  rw [Pi.smul_apply, Pi.smul_def b, Set.indicator_const_smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  simpa only [CechFormalProperties.Pole, List.length_ofFn, if_true] using hp l

end ArtinSoluble.C.Zeta.EisensteinKronecker
