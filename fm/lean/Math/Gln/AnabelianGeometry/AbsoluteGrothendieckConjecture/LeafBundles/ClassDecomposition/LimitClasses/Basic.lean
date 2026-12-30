import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.IdempotentTrace

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section near

variable {S : W4Base p Cp G}

theorem congrModDisc_mono {μ μ' : ℝ} (h : μ ≤ μ') {x y : Cp} (hn : congrModDisc S μ x y) :
    congrModDisc S μ' x y := by
  obtain ⟨a, ha, hle⟩ := hn
  exact ⟨a, ha, hle.trans h⟩

theorem congrModDisc_refl₂ (h0 : (0 : Cp) ∈ leafClassLattice S) {μ : ℝ} (hμ : 0 ≤ μ) (x : Cp) :
    congrModDisc S μ x x := ⟨0, h0, by simpa using hμ⟩

theorem congrModDisc_symm₂ (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S) {μ : ℝ} {x y : Cp}
    (hn : congrModDisc S μ x y) : congrModDisc S μ y x := by
  obtain ⟨a, ha, hle⟩ := hn
  refine ⟨0 - a, hsub 0 h0 a ha, ?_⟩
  have : y - x - (0 - a) = -(x - y - a) := by ring
  rw [this, norm_neg]
  exact hle

theorem congrModDisc_trans₂ (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S) {μ : ℝ} {x y z : Cp}
    (h1 : congrModDisc S μ x y) (h2 : congrModDisc S μ y z) : congrModDisc S μ x z := by
  obtain ⟨a, ha, hla⟩ := h1
  obtain ⟨b, hb, hlb⟩ := h2
  refine ⟨a - (0 - b), hsub a ha _ (hsub 0 h0 b hb), ?_⟩
  have : x - z - (a - (0 - b)) = (x - y - a) + (y - z - b) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hla hlb)

end near

theorem trace_eq_of_compatible_idempotents {R : Type*} [CommRing R] {n : ℕ} (F : ℝ → Matrix (Fin n) (Fin n) R) {A : Set ℝ}
    (hc : ∀ r ∈ A, ∀ r' ∈ A, r' ≤ r → F r * F r' = F r' ∧ F r' * F r = F r) :
    ∀ r ∈ A, ∀ r' ∈ A, (F r).trace = (F r').trace := by
  intro r hr r' hr'
  rcases le_total r' r with h | h
  · have h1 := (hc r hr r' hr' h).1
    have h2 := (hc r hr r' hr' h).2
    conv_rhs => rw [← h1]
    rw [Matrix.trace_mul_comm, h2]
  · have h1 := (hc r' hr' r hr h).1
    have h2 := (hc r' hr' r hr h).2
    conv_lhs => rw [← h1]
    rw [Matrix.trace_mul_comm, h2]

theorem mvPowerSeries_natCast_inj {g : ℕ} {k l : ℕ}
    (h : (k : MvPowerSeries (Fin g) Cp) = (l : MvPowerSeries (Fin g) Cp)) : k = l := by
  have h' := congrArg (fun f : MvPowerSeries (Fin g) Cp => MvPowerSeries.constantCoeff f) h
  simp only [map_natCast] at h'
  exact_mod_cast h'

open scoped Classical in
def traceRank {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) Cp)) : ℕ :=
  if h : ∃ k : ℕ, M.trace = (k : MvPowerSeries (Fin g) Cp) then Classical.choose h else 0

theorem traceRank_eq {n g : ℕ} {M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) Cp)} {k : ℕ}
    (h : M.trace = (k : MvPowerSeries (Fin g) Cp)) : traceRank M = k := by
  have hex : ∃ k : ℕ, M.trace = (k : MvPowerSeries (Fin g) Cp) := ⟨k, h⟩
  unfold traceRank
  rw [dif_pos hex]
  exact mvPowerSeries_natCast_inj ((Classical.choose_spec hex).symm.trans h)

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem sectionGrowthLe_mono {N : leafBundle S L Y} {r : ℝ} {y : Cp} {t t' : ℝ} (h : t ≤ t')
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : sectionGrowthLe N r y t w) :
    sectionGrowthLe N r y t' w :=
  fun s hs => hw s (lt_of_le_of_lt h hs)

theorem imageGeneratedBy_mono {N : leafBundle S L Y}
    {Ex : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)} {r : ℝ}
    {P P' : (Fin N.B.n → MvPowerSeries (Fin S.g) Cp) → Prop} (h : ∀ w, P w → P' w)
    (hg : imageGeneratedBy N Ex r P) : imageGeneratedBy N Ex r P' := by
  obtain ⟨k, ws, hws, hgen⟩ := hg
  exact ⟨k, ws, fun j => ⟨(hws j).1, h _ (hws j).2⟩, hgen⟩

section lvl

variable {N : leafBundle S L Y} {μ : ℝ} {X : Finset Cp}
  {F : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}

theorem lvl_rank (hL : isLevelDecomposition N μ X F) {x : Cp} (hx : x ∈ X) :
    0 < traceRank (F x (Y.rho 0)) ∧ ∀ r ∈ admissibleNormRadii Cp p,
      (F x r).trace = (traceRank (F x (Y.rho 0)) : MvPowerSeries (Fin S.g) Cp) := by
  obtain ⟨-, hblk, hcomp, -, -, -⟩ := hL
  have h0 := Y.rho_mem 0
  obtain ⟨-, hidem, -, -, -, hne, -⟩ := hblk _ h0 x hx
  obtain ⟨k, hk, hk0⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.idem_trace_nat (F x (Y.rho 0)) hidem
  have hr := traceRank_eq hk
  have htr := trace_eq_of_compatible_idempotents (F x) (fun r hr r' hr' h => hcomp r hr r' hr' h x hx)
  refine ⟨?_, fun r hr' => ?_⟩
  · rw [hr]
    exact Nat.pos_of_ne_zero (fun h => hne (hk0 h))
  · rw [htr r hr' _ h0, hk, hr]

theorem sum_traceRank_of_isLevelDecomposition (hL : isLevelDecomposition N μ X F) :
    ∑ x ∈ X, traceRank (F x (Y.rho 0)) = N.B.m := by
  have h0 := Y.rho_mem 0
  apply mvPowerSeries_natCast_inj (g := S.g) (Cp := Cp)
  push_cast
  rw [← N.B.e_rank _ h0, ← hL.2.2.2.1 _ h0, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  exact ((lvl_rank hL hx).2 _ h0).symm

theorem lvl_card (hL : isLevelDecomposition N μ X F) : X.card ≤ N.B.m := by
  rw [← sum_traceRank_of_isLevelDecomposition hL, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun x hx => (lvl_rank hL hx).1

theorem lvl_near_unique (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S) (hL : isLevelDecomposition N μ X F)
    {z x₁ x₂ : Cp} (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X) (hz₁ : congrModDisc S μ z x₁)
    (hz₂ : congrModDisc S μ z x₂) : x₁ = x₂ := by
  by_contra hne
  exact hL.1 x₁ h₁ x₂ h₂ hne
    (congrModDisc_trans₂ h0 hsub (congrModDisc_symm₂ h0 hsub hz₁) hz₂)

end lvl

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
