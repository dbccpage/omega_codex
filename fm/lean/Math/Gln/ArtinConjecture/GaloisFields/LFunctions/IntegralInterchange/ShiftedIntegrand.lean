import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegralInterchange.IntegrandBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.SumOverSubsets
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Swap
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.GroupExpansionBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {legs : List (B.P → ℂ)} {A₀ : B.P → ℂ}
  {L M₀ Λ Mb Cl : ℝ} {nmax : ℕ}

def HS (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (A₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (gs : List (Grp B)) : ℂ :=
  if ∀ g ∈ gs, g.2.length ≤ c.R then
    (match gs with
     | [] => 0
     | g₀ :: rest => integrandP W i (sh A₀ (g₀.1 / 2)) (la.map (sh · (g₀.1 / 2))) (lo.map (sh · (g₀.1 / 2))) rest)
  else 0

theorem admissibleGroups_tail {Y : Type} {P : (Y → ℂ) → Prop} {V : Set Y} {g : ParametricGroupFunctions B Y} {L' : List (ParametricGroupFunctions B Y)}
    (h : IsAdmissibleGroupList W c i P V (g :: L')) : IsAdmissibleGroupList W c i P V L' :=
  ⟨fun g' hg' => h.1 g' (List.mem_cons_of_mem _ hg'), h.2.of_cons⟩

theorem HS_HC (Dt : Dat W c i legs A₀ L M₀ Λ Mb Cl nmax) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hmb : ∀ (ℓ Cf : ℝ), 1 ≤ ℓ → 0 ≤ Cf → ∀ f ∈ W.LenK i ℓ, (∀ g, ‖f g‖ ≤ Cf) → ∀ Θ : B.P → ℂ,
      (∀ p, ‖Θ p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i f Θ‖ ≤ K₁ * Cf * ℓ)
    {la lo : List (B.P → ℂ)} (hla : ∀ a ∈ la, a ∈ legs) (hlo : ∀ a ∈ lo, a ∈ legs) (n : ℕ) (hn : n * c.R ≤ nmax) :
    RegularOnAdmissibleGroupLists W c i (HS W c i A₀ la lo) n
      (L ^ (nmax * nmax) * Real.exp (nmax * L) * (K₁ * Cl ^ lo.length * Λ ^ lo.length) * (c.R * L) ^ la.length) := by
  have hL := Dt.X.L1
  have hb0 : 0 ≤ L ^ (nmax * nmax) * Real.exp (nmax * L) * (K₁ * Cl ^ lo.length * Λ ^ lo.length) *
      (c.R * L) ^ la.length := by
    have := Dt.Cl0
    have := Dt.Λ1
    have : (0 : ℝ) ≤ Λ := by linarith
    have : (0 : ℝ) ≤ L := by linarith
    positivity
  intro Y _ _ V L0 hlen hG
  cases L0 with
  | nil =>
    simp only [List.map_nil, HS, List.not_mem_nil, false_imp_iff, imp_true_iff, if_true]
    exact ⟨continuousOn_const, fun _ _ => by simpa using hb0⟩
  | cons g₀ L' =>
    by_cases h : ∀ g ∈ g₀ :: L', g.2.length ≤ c.R
    · have e : ∀ y, HS W c i A₀ la lo ((g₀ :: L').map (evalParametricGroup y)) = integrandP W i (sh A₀ (g₀.1 y / 2))
          (la.map (sh · (g₀.1 y / 2))) (lo.map (sh · (g₀.1 y / 2))) (L'.map (evalParametricGroup y)) := by
        intro y
        simp only [HS, List.map_cons]
        rw [if_pos]
        · rfl
        · intro g hg
          simp only [List.mem_cons, List.mem_map] at hg
          rcases hg with rfl | ⟨g', hg', rfl⟩
          · simpa [evalParametricGroup, GroupExpansionBounds.ev] using h g₀ (by simp)
          · simpa [evalParametricGroup, GroupExpansionBounds.ev] using h g' (by simp [hg'])
      simp only [e]
      have hg0 := hG.1 g₀ (by simp)
      refine integrand_norm_bound Dt hK₁ hmb hla hlo (u := fun y => g₀.1 y / 2) (hg0.1.div_const 2) (fun y hy => ?_) (admissibleGroups_tail hG)
        (fun g hg => h g (by simp [hg])) ?_
      · have := hg0.2.1 y hy
        simp only [div_ofNat_re]
        linarith
      · simp only [List.length_cons] at hlen
        rw [← hlen] at hn
        nlinarith
    · have e : ∀ y, HS W c i A₀ la lo ((g₀ :: L').map (evalParametricGroup y)) = 0 := by
        intro y
        simp only [HS]
        rw [if_neg]
        intro hall
        apply h
        intro g hg
        have := hall (evalParametricGroup y g) (List.mem_map_of_mem hg)
        simpa [evalParametricGroup, GroupExpansionBounds.ev] using this
      simp only [e]
      exact ⟨continuousOn_const, fun _ _ => by simpa using hb0⟩

theorem continuous_congr₂ (hrk : ∀ π, W.Pool c i π → 1 ≤ B.rank π) : ∀ (k : ℕ) {Z : Type} [TopologicalSpace Z] {U : Set Z}
    {G G' : Z → List (Grp B) → ℂ} {b : ℝ}, (∀ z gs, (∀ g ∈ gs, g.2.length ≤ c.R) → G z gs = G' z gs) →
    IteratedDifferenceContinuity W c i k U G b → IteratedDifferenceContinuity W c i k U G' b := by
  intro k
  induction k with
  | zero =>
    intro Z _ U G G' b h hC
    have e : ∀ z, G z [] = G' z [] := fun z => h z [] (by simp)
    simp only [IteratedDifferenceContinuity] at hC ⊢
    simp only [← e]
    exact hC
  | succ k ih =>
    intro Z _ U G G' b h hC Y _ _ V p θ L hp hm hθ hL
    refine ih (fun y gs hgs => h _ _ fun g hg => ?_) (hC Y V p θ L hp hm hθ hL)
    rcases List.mem_cons.1 hg with rfl | hg
    · simp only [GroupExpansionBounds.ev, List.length_map]
      have h1 := List.length_le_sum_of_one_le (L.map fun a => B.rank a.1) fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact hrk _ (hL.1 a ha).1
      simp only [List.length_map] at h1
      exact h1.trans hL.2
    · exact hgs g hg

set_option maxHeartbeats 800000 in
theorem continuous_aux_integrandP_shift (Dt : Dat W c i legs A₀ L M₀ Λ Mb Cl nmax) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hmb : ∀ (ℓ Cf : ℝ), 1 ≤ ℓ → 0 ≤ Cf → ∀ f ∈ W.LenK i ℓ, (∀ g, ‖f g‖ ≤ Cf) → ∀ Θ : B.P → ℂ,
      (∀ p, ‖Θ p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i f Θ‖ ≤ K₁ * Cf * ℓ)
    {la lo : List (B.P → ℂ)} (hla : ∀ a ∈ la, a ∈ legs) (hlo : ∀ a ∈ lo, a ∈ legs)
    {M N e₂ : ℝ} (hO : IsOp W c i (W.nu c i (W.ι i)) M) (hw : Integrable (wA W i e₂))
    (hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖wA W i e₂ θ‖) * M ≤ N) (hN0 : 0 ≤ N)
    (hrk : ∀ π, W.Pool c i π → 1 ≤ B.rank π) (k : ℕ) (hnk : (k + 2) * c.R ≤ nmax)
    {m : ℕ} (π : Fin m → B.Form) (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R) :
    ContinuousOn (fun x : ℝ × (Fin m → ℝ) => aux W c i e₂ k fun gs =>
      integrandP W i (sh A₀ (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)) (la.map (sh · (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)))
        (lo.map (sh · (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)))
        ((0, List.ofFn fun a => (π a, ((W.ι i : ℝ) : ℂ) + x.2 a * I)) :: gs)) Set.univ ∧
    ∀ x : ℝ × (Fin m → ℝ), ‖aux W c i e₂ k fun gs =>
      integrandP W i (sh A₀ (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)) (la.map (sh · (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)))
        (lo.map (sh · (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)))
        ((0, List.ofFn fun a => (π a, ((W.ι i : ℝ) : ℂ) + x.2 a * I)) :: gs)‖ ≤
      N ^ k * (L ^ (nmax * nmax) * Real.exp (nmax * L) * (K₁ * Cl ^ lo.length * Λ ^ lo.length) *
        (c.R * L) ^ la.length) := by
  have hι := Dt.X.ι0
  have hL := Dt.X.L1
  have hb0 : 0 ≤ L ^ (nmax * nmax) * Real.exp (nmax * L) * (K₁ * Cl ^ lo.length * Λ ^ lo.length) *
      (c.R * L) ^ la.length := by
    have := Dt.Cl0
    have := Dt.Λ1
    have : (0 : ℝ) ≤ Λ := by linarith
    have : (0 : ℝ) ≤ L := by linarith
    positivity
  have hC := HS_HC Dt hK₁ hmb hla hlo (k + 2) hnk
  set pre : List (ParametricGroupFunctions B (ℝ × (Fin m → ℝ))) :=
    [(fun x => 2 * (((3 * W.ι i : ℝ) : ℂ) + x.1 * I), []),
     (fun _ => 0, List.ofFn fun a => (π a, fun x : ℝ × (Fin m → ℝ) => ((W.ι i : ℝ) : ℂ) + x.2 a * I))] with hpre
  have hG : IsAdmissibleGroupList W c i (fun f => ContinuousOn f Set.univ) Set.univ pre := by
    refine ⟨fun g hg => ?_, ?_⟩
    · simp only [hpre, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · refine ⟨(by fun_prop : Continuous fun x : ℝ × (Fin m → ℝ) => 2 * (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)).continuousOn,
          fun y _ => ?_, fun a ha => by simp at ha⟩
        simp; positivity
      · refine ⟨continuousOn_const, fun y _ => by simp, fun a ha => ?_⟩
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
        exact ⟨hπ j, (by fun_prop : Continuous fun x : ℝ × (Fin m → ℝ) => ((W.ι i : ℝ) : ℂ) + x.2 j * I).continuousOn,
          fun y _ => ⟨by simp; linarith, by simp; linarith⟩⟩
    · simp only [hpre]
      refine List.Pairwise.cons (fun g' hg' => ?_) (List.pairwise_singleton _ _)
      simp only [List.mem_singleton] at hg'
      subst hg'
      refine ⟨Or.inl (by intro a ha; simp at ha), fun y _ => ?_⟩
      simp
      linarith
  have hCts := iteratedDifferenceContinuity_of_admissible hι hC k (V := Set.univ) (pre := pre) (by simp [hpre]; omega) hG
  have hCts' := continuous_congr₂ hrk k (G' := fun x gs => integrandP W i (sh A₀ (((3 * W.ι i : ℝ) : ℂ) + x.1 * I))
      (la.map (sh · (((3 * W.ι i : ℝ) : ℂ) + x.1 * I))) (lo.map (sh · (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)))
      ((0, List.ofFn fun a => (π a, ((W.ι i : ℝ) : ℂ) + x.2 a * I)) :: gs)) (fun x gs hgs => ?_) hCts
  · have := continuousOn_it_and_norm_le hO hw hN hN0 k hb0 hCts'
    simp only [aux_eq_it]
    exact ⟨this.1, fun x => this.2 x trivial⟩
  · have e2 : (2 * (((3 * W.ι i : ℝ) : ℂ) + x.1 * I)) / 2 = ((3 * W.ι i : ℝ) : ℂ) + x.1 * I := by ring
    simp only [hpre, HS, List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalParametricGroup, GroupExpansionBounds.ev,
      List.map_ofFn, Function.comp_def, e2]
    rw [if_pos]
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · simp
    · simpa using hm
    · exact hgs g hg

end ArtinGaloisProofs.A6Swap
