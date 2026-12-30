import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Stabilisation

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def classChain (S : W4Base p Cp G) (μ : ℕ → ℝ) (X : ℕ → Finset Cp) (j0 : ℕ) (x : Cp) : ℕ → Cp
  | 0 => x
  | t + 1 => refiningClass S μ X (j0 + t) (classChain S μ X j0 x t)

def classChainStep (S : W4Base p Cp G) (μ : ℕ → ℝ) (X : ℕ → Finset Cp) (j0 : ℕ) (x : Cp) (t : ℕ) : Cp :=
  if h : congrModDisc S (μ (j0 + t)) (classChain S μ X j0 x (t + 1)) (classChain S μ X j0 x t)
  then h.choose else 0

def classChainOffset (S : W4Base p Cp G) (μ : ℕ → ℝ) (X : ℕ → Finset Cp) (j0 : ℕ) (x : Cp) : ℕ → Cp
  | 0 => 0
  | t + 1 => classChainOffset S μ X j0 x t + classChainStep S μ X j0 x t

def classChainRep (S : W4Base p Cp G) (μ : ℕ → ℝ) (X : ℕ → Finset Cp) (j0 : ℕ) (x : Cp) (t : ℕ) : Cp :=
  classChain S μ X j0 x t - classChainOffset S μ X j0 x t

def classChainLimit (S : W4Base p Cp G) (μ : ℕ → ℝ) (X : ℕ → Finset Cp) (j0 : ℕ) (x : Cp) : Cp :=
  Filter.limUnder Filter.atTop (classChainRep S μ X j0 x)

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
  {N : leafBundle S L Y} {μ : ℕ → ℝ} {X : ℕ → Finset Cp}
  {F : ℕ → Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}

section chain

variable (h0 : (0 : Cp) ∈ leafClassLattice S)
  (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
  (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
  (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
  {j0 : ℕ} (hstab : ∀ j, j0 ≤ j → (X j).card = (X j0).card)

include hLvl hRef in
theorem classChain_mem {x : Cp} (hx : x ∈ X j0) : ∀ t, classChain S μ X j0 x t ∈ X (j0 + t)
  | 0 => hx
  | t + 1 => (refiningClass_mem' hLvl hRef (classChain_mem hx t)).1

include hLvl hRef in
theorem classChain_near {x : Cp} (hx : x ∈ X j0) (t : ℕ) :
    congrModDisc S (μ (j0 + t)) (classChain S μ X j0 x (t + 1)) (classChain S μ X j0 x t) :=
  (refiningClass_mem' hLvl hRef (classChain_mem hLvl hRef hx t)).2

include hLvl hRef in
theorem classChainStep_spec {x : Cp} (hx : x ∈ X j0) (t : ℕ) :
    classChainStep S μ X j0 x t ∈ leafClassLattice S ∧
      ‖classChain S μ X j0 x (t + 1) - classChain S μ X j0 x t - classChainStep S μ X j0 x t‖ ≤
        μ (j0 + t) := by
  have h := classChain_near hLvl hRef hx t
  unfold classChainStep
  rw [dif_pos h]
  exact h.choose_spec

include h0 hsub hLvl hRef in
theorem classChainOffset_mem {x : Cp} (hx : x ∈ X j0) : ∀ t, classChainOffset S μ X j0 x t ∈ leafClassLattice S
  | 0 => h0
  | t + 1 => by
    have h1 := classChainOffset_mem hx t
    have h2 := (classChainStep_spec hLvl hRef hx t).1
    have : classChainOffset S μ X j0 x t + classChainStep S μ X j0 x t =
        classChainOffset S μ X j0 x t - (0 - classChainStep S μ X j0 x t) := by ring
    show classChainOffset S μ X j0 x t + classChainStep S μ X j0 x t ∈ leafClassLattice S
    rw [this]
    exact hsub _ h1 _ (hsub 0 h0 _ h2)

include hLvl hRef in
theorem classChainRep_succ {x : Cp} (hx : x ∈ X j0) (t : ℕ) :
    ‖classChainRep S μ X j0 x (t + 1) - classChainRep S μ X j0 x t‖ ≤ μ (j0 + t) := by
  have h := (classChainStep_spec hLvl hRef hx t).2
  have : classChainRep S μ X j0 x (t + 1) - classChainRep S μ X j0 x t =
      classChain S μ X j0 x (t + 1) - classChain S μ X j0 x t - classChainStep S μ X j0 x t := by
    simp only [classChainRep, classChainOffset]
    ring
  rw [this]
  exact h

include hLvl hRef in
theorem classChainRep_bound (hpos : ∀ j, 0 < μ j) (hanti : Antitone μ) {x : Cp} (hx : x ∈ X j0) (t : ℕ) :
    ∀ m, t ≤ m → ‖classChainRep S μ X j0 x m - classChainRep S μ X j0 x t‖ ≤ μ (j0 + t) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp only [sub_self, norm_zero]; exact (hpos _).le
  | succ m hm ih =>
    have h1 := classChainRep_succ hLvl hRef hx m
    have h2 : μ (j0 + m) ≤ μ (j0 + t) := hanti (by omega)
    have : classChainRep S μ X j0 x (m + 1) - classChainRep S μ X j0 x t =
        (classChainRep S μ X j0 x (m + 1) - classChainRep S μ X j0 x m) +
          (classChainRep S μ X j0 x m - classChainRep S μ X j0 x t) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans h2) ih)

include hLvl hRef in
theorem classChainRep_cauchy (hpos : ∀ j, 0 < μ j) (hanti : Antitone μ)
    (hlim : Filter.Tendsto μ Filter.atTop (nhds 0)) {x : Cp} (hx : x ∈ X j0) :
    CauchySeq (classChainRep S μ X j0 x) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨T, fun n hn => ?_⟩
  rw [dist_eq_norm]
  calc ‖classChainRep S μ X j0 x n - classChainRep S μ X j0 x T‖ ≤ μ (j0 + T) :=
        classChainRep_bound hLvl hRef hpos hanti hx T n hn
    _ ≤ μ T := hanti (by omega)
    _ < ε := hT T le_rfl

include hLvl hRef in
theorem classChainLimit_bound (hpos : ∀ j, 0 < μ j) (hanti : Antitone μ)
    (hlim : Filter.Tendsto μ Filter.atTop (nhds 0)) {x : Cp} (hx : x ∈ X j0) (t : ℕ) :
    ‖classChainLimit S μ X j0 x - classChainRep S μ X j0 x t‖ ≤ μ (j0 + t) := by
  have hc := (classChainRep_cauchy hLvl hRef hpos hanti hlim hx).tendsto_limUnder
  have h2 : Filter.Tendsto (fun m => ‖classChainRep S μ X j0 x m - classChainRep S μ X j0 x t‖)
      Filter.atTop (nhds ‖classChainLimit S μ X j0 x - classChainRep S μ X j0 x t‖) :=
    (hc.sub_const _).norm
  exact le_of_tendsto h2 (Filter.eventually_atTop.2
    ⟨t, fun m hm => classChainRep_bound hLvl hRef hpos hanti hx t m hm⟩)

include h0 hsub hLvl hRef hstab in
theorem classChain_F {x : Cp} (hx : x ∈ X j0) :
    ∀ t, ∀ r ∈ admissibleNormRadii Cp p, F (j0 + t) (classChain S μ X j0 x t) r = F j0 x r
  | 0, r, _ => rfl
  | t + 1, r, hr => by
    have hc : (X (j0 + t)).card = (X (j0 + t + 1)).card := by
      rw [hstab (j0 + t) (by omega), hstab (j0 + t + 1) (by omega)]
    have := idempotent_eq_refiningClass h0 hsub hLvl hRef hc (classChain_mem hLvl hRef hx t) hr
    show F (j0 + t + 1) (refiningClass S μ X (j0 + t) (classChain S μ X j0 x t)) r = F j0 x r
    rw [← this, classChain_F hx t r hr]

include h0 hsub hLvl hRef hstab in
theorem classChain_surj : ∀ t, ∀ x' ∈ X (j0 + t), ∃ x ∈ X j0, classChain S μ X j0 x t = x'
  | 0, x', hx' => ⟨x', hx', rfl⟩
  | t + 1, x', hx' => by
    have hc : (X (j0 + t)).card = (X (j0 + t + 1)).card := by
      rw [hstab (j0 + t) (by omega), hstab (j0 + t + 1) (by omega)]
    obtain ⟨z, hz, rfl⟩ := refiningClass_surj h0 hsub hLvl hRef hc x' hx'
    obtain ⟨x, hx, rfl⟩ := classChain_surj t z hz
    exact ⟨x, hx, rfl⟩

include h0 hsub hLvl hRef in
theorem classChain_inj {x₁ x₂ : Cp} (h₁ : x₁ ∈ X j0) (h₂ : x₂ ∈ X j0) :
    ∀ t, classChain S μ X j0 x₁ t = classChain S μ X j0 x₂ t → x₁ = x₂
  | 0, h => h
  | t + 1, h => classChain_inj h₁ h₂ t
      (refiningClass_injOn h0 hsub hLvl hRef (j0 + t) (classChain_mem hLvl hRef h₁ t)
        (classChain_mem hLvl hRef h₂ t) h)

end chain

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
