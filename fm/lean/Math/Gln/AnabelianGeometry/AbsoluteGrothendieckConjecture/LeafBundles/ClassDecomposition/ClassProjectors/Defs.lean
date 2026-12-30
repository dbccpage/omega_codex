import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.Pieces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.Lattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem congrModDisc_refl (S : W4Base p Cp G) {μ : ℝ} (hμ : 0 ≤ μ) (x : Cp) : congrModDisc S μ x x :=
  ⟨0, zero_mem_leafClassLattice S, by simpa using hμ⟩

theorem congrModDisc_symm (S : W4Base p Cp G) {μ : ℝ} {x y : Cp} (h : congrModDisc S μ x y) :
    congrModDisc S μ y x := by
  obtain ⟨a, ha, hle⟩ := h
  refine ⟨0 - a, sub_mem_leafClassLattice S 0 (zero_mem_leafClassLattice S) a ha, ?_⟩
  rw [show y - x - (0 - a) = -(x - y - a) by ring, norm_neg]
  exact hle

theorem congrModDisc_trans (S : W4Base p Cp G) {μ : ℝ} {x y z : Cp} (h1 : congrModDisc S μ x y)
    (h2 : congrModDisc S μ y z) : congrModDisc S μ x z := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  have hnb : 0 - b ∈ leafClassLattice S := sub_mem_leafClassLattice S 0 (zero_mem_leafClassLattice S) b hb
  refine ⟨a - (0 - b), sub_mem_leafClassLattice S a ha _ hnb, ?_⟩
  rw [show x - z - (a - (0 - b)) = (x - y - a) + (y - z - b) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

def latticeDiscSetoid (S : W4Base p Cp G) (μ : ℝ) (hμ : 0 ≤ μ) : Setoid Cp where
  r := congrModDisc S μ
  iseqv := ⟨congrModDisc_refl S hμ, congrModDisc_symm S, congrModDisc_trans S⟩

def latticeDiscClassReps (S : W4Base p Cp G) (μ : ℝ) (hμ : 0 ≤ μ) (Z : Finset Cp) : Finset Cp := by
  classical
  exact Z.image fun z => (Quotient.mk (latticeDiscSetoid S μ hμ) z).out

theorem latticeDiscClassReps_sep (S : W4Base p Cp G) {μ : ℝ} (hμ : 0 ≤ μ) (Z : Finset Cp) :
    ∀ x ∈ latticeDiscClassReps S μ hμ Z, ∀ y ∈ latticeDiscClassReps S μ hμ Z, x ≠ y → ¬ congrModDisc S μ x y := by
  classical
  intro x hx y hy hxy hn
  simp only [latticeDiscClassReps, Finset.mem_image] at hx hy
  obtain ⟨z, -, rfl⟩ := hx
  obtain ⟨z', -, rfl⟩ := hy
  apply hxy
  have h : (Quotient.mk (latticeDiscSetoid S μ hμ) (Quotient.mk (latticeDiscSetoid S μ hμ) z).out) =
      Quotient.mk (latticeDiscSetoid S μ hμ) (Quotient.mk (latticeDiscSetoid S μ hμ) z').out :=
    Quotient.sound hn
  rw [Quotient.out_eq, Quotient.out_eq] at h
  rw [h]

theorem latticeDiscClassReps_cover (S : W4Base p Cp G) {μ : ℝ} (hμ : 0 ≤ μ) (Z : Finset Cp) :
    ∀ z ∈ Z, ∃ x ∈ latticeDiscClassReps S μ hμ Z, congrModDisc S μ z x ∧
      ∀ y ∈ latticeDiscClassReps S μ hμ Z, congrModDisc S μ z y → y = x := by
  classical
  intro z hz
  have hzx : congrModDisc S μ z (Quotient.mk (latticeDiscSetoid S μ hμ) z).out :=
    congrModDisc_symm S (Quotient.mk_out (s := latticeDiscSetoid S μ hμ) z)
  refine ⟨_, Finset.mem_image_of_mem _ hz, hzx, fun y hy hzy => ?_⟩
  by_contra hne
  exact latticeDiscClassReps_sep S hμ Z y hy _ (Finset.mem_image_of_mem _ hz) hne
    (congrModDisc_trans S (congrModDisc_symm S hzy) hzx)

variable {S : W4Base p Cp G} {L : LeafData S}

theorem rk_le_rho (Y : leafFunctionData S L) (n : ℕ) (hn : L.n0 ≤ n) : Y.rk n ≤ Y.rho n := by
  have hp := (Fact.out : p.Prime).pos
  have hX : (MvPowerSeries.X 0 : MvPowerSeries (Fin S.g) Cp) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := by
    show MvPowerSeries.IsRestricted _ _
    rw [MvPowerSeries.X_def]
    exact MvPowerSeries.isRestricted_monomial _ _ _
  have h1 := Y.k_norm n hn _ (Y.levelRestriction_mem₂ n hn _ hX)
  rw [Y.k_levelRestriction n hn _ hX] at h1
  have h2 := Y.levelRestriction_norm n hn _ hX
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (fun _ => AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pos_of_mem_admissibleNormRadii hp (Y.rk_mem n)) 0] at h1
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (fun _ => AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pos_of_mem_admissibleNormRadii hp (Y.rho_mem n)) 0] at h2
  linarith

theorem leastLevelForRadius_exists (Y : leafFunctionData S L) (j : ℕ) {r : ℝ} (hr : r < 1) :
    ∃ n : ℕ, L.n0 + j ≤ n ∧ Y.rho L.n0 ≤ Y.rk (n - j) ∧ r ≤ Y.rk (n - j) ∧ r ≤ Y.rk n := by
  have h1 : max r (Y.rho L.n0) < 1 := max_lt hr (Y.rho_mem L.n0).2.1
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (Y.rk_tend.eventually (lt_mem_nhds h1))
  refine ⟨m + L.n0 + j, by omega, ?_⟩
  have h := (hm (m + L.n0) (by omega)).le
  have h' := (hm (m + L.n0 + j) (by omega)).le
  rw [show m + L.n0 + j - j = m + L.n0 by omega]
  exact ⟨(le_max_right _ _).trans h, (le_max_left _ _).trans h, (le_max_left _ _).trans h'⟩

open Classical in
def leastLevelForRadius (Y : leafFunctionData S L) (j : ℕ) (r : ℝ) : ℕ :=
  if h : ∃ n : ℕ, L.n0 + j ≤ n ∧ Y.rho L.n0 ≤ Y.rk (n - j) ∧ r ≤ Y.rk (n - j) ∧ r ≤ Y.rk n
  then Nat.find h else 0

theorem leastLevelForRadius_spec (Y : leafFunctionData S L) (j : ℕ) {r : ℝ} (hr : r < 1) :
    L.n0 + j ≤ leastLevelForRadius Y j r ∧ Y.rho L.n0 ≤ Y.rk (leastLevelForRadius Y j r - j) ∧
      r ≤ Y.rk (leastLevelForRadius Y j r - j) ∧ r ≤ Y.rho (leastLevelForRadius Y j r) := by
  classical
  have h := leastLevelForRadius_exists Y j hr
  have hs : L.n0 + j ≤ leastLevelForRadius Y j r ∧ Y.rho L.n0 ≤ Y.rk (leastLevelForRadius Y j r - j) ∧
      r ≤ Y.rk (leastLevelForRadius Y j r - j) ∧ r ≤ Y.rk (leastLevelForRadius Y j r) := by
    unfold leastLevelForRadius
    rw [dif_pos h]
    exact Nat.find_spec h
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans (rk_le_rho Y _ (by omega))⟩

variable {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) (j : ℕ) {k : ℕ}
    (eqv : Fin k ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))
    (XP : Finset Cp) (EP : Cp → ℝ → Matrix (Fin k) (Fin k) (MvPowerSeries (Fin S.g) Cp))

def projectedPiece (r' : ℝ) (x : Cp) (v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp) :
    Fin N.B.n → MvPowerSeries (Fin S.g) Cp :=
  sectionFromDirectImage Y j ((EP x r').mulVec (componentsInCoordinates Y j eqv v) ∘ eqv.symm)

open Classical in
def classSumVector (μ : ℝ) (r' : ℝ) (c : Cp) (v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp) :
    Fin N.B.n → MvPowerSeries (Fin S.g) Cp :=
  ∑ x ∈ XP.filter (fun x => congrModDisc S μ ((p : Cp) ^ j * Y.cs * x) c),
    projectedPiece N j eqv EP r' x v

def classSumMatrix (μ : ℝ) (n : ℕ) (c : Cp) : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp) :=
  fun i l => classSumVector N j eqv XP EP μ (Y.rk (n - j)) c (fun i' => N.B.e (Y.rho n) i' l) i

def levelClassProjector (μ : ℝ) (c : Cp) (r : ℝ) : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp) :=
  classSumMatrix N j eqv XP EP μ (leastLevelForRadius Y j r) c * N.B.e r

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
