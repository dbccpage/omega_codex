import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.RowConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalLattice.DependentRows

namespace AbsoluteGrothendieck.HolonomyTower.LocalLattice
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f b : ℕ}

structure la_Env (L : LeafModule₂ p CC 1 h R f) (r : Fin 2 → ℝ) (Q : Rg L.β r b) (O O' : Subring (LeafSeriesFractionField 1 CC))
    (red : LeafSeriesFractionField 1 CC →ₗ[Q.k] Q.k) : Prop where
  hO : (O : Set (LeafSeriesFractionField 1 CC)) = MeromorphicLocalRing L.β r
  D : constantTermDecomposition Q.k O (sK 1 CC)
  hr : ∀ x ∈ O, ∃ y ∈ O, x = algebraMap Q.k (LeafSeriesFractionField 1 CC) (red x) + sK 1 CC * y
  OO : ∀ x ∈ O, x ∈ O'
  s0 : sK 1 CC ≠ 0
  val : ∀ x : LeafSeriesFractionField 1 CC, x ≠ 0 → ∃ (e : ℤ) (y : LeafSeriesFractionField 1 CC), y ∈ O' ∧ x = sK 1 CC ^ e * y
  zero : ∀ x : LeafSeriesFractionField 1 CC, (∀ N : ℕ, ∃ y ∈ O', x = sK 1 CC ^ N * y) → x = 0
  hl : ∀ g ∈ HolomorphicFunctions L.β r, (ik g : LeafSeriesFractionField 1 CC) ∈ O
  ek : ∀ x ∈ O, EulerDerivationFractionField L.w x ∈ O ∧ red (EulerDerivationFractionField L.w x) = Q.E (red x)
  hlred : ∀ g ∈ HolomorphicFunctions L.β r, algebraMap Q.k (LeafSeriesFractionField 1 CC) (red (ik g)) = ik (res g)
  iso : ∀ (j : L.Iso) (x : LeafSeriesFractionField 1 CC), j.γK x ∈ O ↔ x ∈ O
  localLatticeField1 : ∀ (j : L.Iso) (i l : Fin R), (ik (j.J i l) : LeafSeriesFractionField 1 CC) ∈ O ∧ (ik (j.J' i l) : LeafSeriesFractionField 1 CC) ∈ O

theorem localLattice_lemma1 (g : PS 1 CC) : res (res g) = res g := by
  funext I
  simp only [res]
  split_ifs with hI
  · change res g I = _
    simp only [res, if_pos hI]
  · rfl

theorem localLattice_lemma2 : sK 1 CC ≠ 0 := by
  apply toFraction_ne_zero
  intro h0
  have := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h0
  simp [MvPowerSeries.coeff_X] at this

theorem la_env [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] (hOC : LocalRingsAtZero p)
    (io : ℂ_[p] →+* CC) (L : LeafModule₂ p CC 1 h R f) (r : Fin 2 → ℝ) (Q : Rg L.β r b)
    (hLin : Lin io L.β r) (hw : L.w = ![1, -(b : ℤ)]) :
    ∃ (O O' : Subring (LeafSeriesFractionField 1 CC)) (red : LeafSeriesFractionField 1 CC →ₗ[Q.k] Q.k), la_Env L r Q O O' red := by
  obtain ⟨⟨H, hH⟩, hres, hC, hX, ⟨ρ, hρ⟩, hdiv, ⟨O, hO⟩, ⟨O', hO'⟩, hOcOt, hkO, hdec, hdivO, huniq, hEK,
    hzero, hval, -, hiso⟩ := hOC CC io h L.β r b Q hLin
  have mO : ∀ x, x ∈ O ↔ x ∈ MeromorphicLocalRing L.β r := fun x => by rw [← hO]; rfl
  have mO' : ∀ x, x ∈ O' ↔ x ∈ FormalLocalRing CC := fun x => by rw [← hO']; rfl
  have mH : ∀ g, g ∈ H ↔ g ∈ HolomorphicFunctions L.β r := fun g => by rw [← hH]; rfl
  have h1 : (1 : PS 1 CC) ∈ HolomorphicFunctions L.β r := (mH 1).1 H.one_mem
  have hr1 : res (1 : PS 1 CC) = 1 := by rw [← hρ, map_one]
  have hr1' : res (1 : PS 1 CC) ≠ 0 := by rw [hr1]; exact one_ne_zero
  have hl : ∀ g ∈ HolomorphicFunctions L.β r, (ik g : LeafSeriesFractionField 1 CC) ∈ O := fun g hg =>
    (mO _).2 ⟨g, hg, 1, h1, hr1', by simp⟩
  have hOt : ∀ q : PS 1 CC, (ik q : LeafSeriesFractionField 1 CC) ∈ O' := fun q => (mO' _).2 ⟨q, 1, hr1', by simp⟩
  have OO : ∀ x ∈ O, x ∈ O' := fun x hx => (mO' _).2 (hOcOt ((mO _).1 hx))
  have D : constantTermDecomposition Q.k O (sK 1 CC) :=
    { alg := fun a => (mO _).2 (hkO a)
      sm := hl _ (hX 0)
      dec := fun x hx => by
        obtain ⟨a, y, hy, e⟩ := hdec x ((mO _).1 hx)
        exact ⟨a, y, (mO _).2 hy, e⟩
      uni := fun a y hy e => huniq a y ((mO' _).1 (OO y hy)) e }
  obtain ⟨red, hr⟩ := exists_linear_reduction_mod_uniformizer D
  have hpos : ∀ i, 0 < r i := fun i => (hLin.2.2 i).1
  refine ⟨O, O', red, ⟨hO, D, hr, OO, localLattice_lemma2, ?_, ?_, hl, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨e, y, hy, -, hxy⟩ := hval x hx
    exact ⟨e, y, (mO' _).2 hy, hxy⟩
  · intro x hx
    exact hzero x fun N => by
      obtain ⟨y, hy, e⟩ := hx N
      exact ⟨y, (mO' _).1 hy, e⟩
  · intro x hx
    obtain ⟨y, hy, e⟩ := hr x hx
    obtain ⟨h2, h3⟩ := hEK x ((mO _).1 hx)
    obtain ⟨y', hy', e'⟩ := h3 (red x) y ((mO _).1 hy) e
    rw [hw]
    exact ⟨(mO _).2 h2, red_eq_of_eq_algebraMap_add_mul D hr ((mO _).2 h2) ((mO _).2 hy') e'⟩
  · intro g hg
    have hrg := hres g hg
    obtain ⟨a, ha⟩ := (Q.mem (ik (res g))).2 ⟨res g, hrg, 1, h1, localLattice_lemma1 g, hr1, one_ne_zero, by simp⟩
    have hd : res (g - res g) = 0 := by rw [← hρ, map_sub, hρ, hρ, localLattice_lemma1, sub_self]
    obtain ⟨q, hq⟩ := (hdiv _).1 hd
    have hsub : (ik (g - res g) : LeafSeriesFractionField 1 CC) ∈ O :=
      hl _ ((mH _).1 (H.sub_mem ((mH _).2 hg) ((mH _).2 hrg)))
    have hqs : (ik (g - res g) : LeafSeriesFractionField 1 CC) = sK 1 CC * ik q := by rw [hq, map_mul]; rfl
    have hqO : (ik q : LeafSeriesFractionField 1 CC) ∈ O := (mO _).2 (hdivO _ ((mO _).1 hsub) _ ((mO' _).1 (hOt q)) hqs)
    have : (ik g : LeafSeriesFractionField 1 CC) = algebraMap Q.k (LeafSeriesFractionField 1 CC) a + sK 1 CC * ik q := by
      rw [ha, ← hqs, map_sub]; ring
    rw [red_eq_of_eq_algebraMap_add_mul D hr (hl g hg) hqO this, ha]
  · intro j x
    rw [mO, mO]
    exact (hiso R f L j rfl).2.1 x
  · intro j i l
    exact ⟨hl _ ((j.hol r hpos i l).1), hl _ ((j.hol r hpos i l).2)⟩

end
end AbsoluteGrothendieck.HolonomyTower.LocalLattice
