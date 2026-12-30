import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PieceAdditivity

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (Y) in
def isDecomposableSeries (j : ℕ) (g : MvPowerSeries (Fin S.g) Cp) : Prop :=
  ∃ h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp,
    (∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) ∧ g = isogenyRecombine Y j h

theorem isDec_zero (j : ℕ) : isDecomposableSeries Y j 0 :=
  ⟨fun _ => 0, fun _ => (tateAlgebraEqualRadius Cp S.g _).zero_mem, (isogenyRecombine_zero (Y := Y) j).symm⟩

theorem isDec_add {j : ℕ} {g g' : MvPowerSeries (Fin S.g) Cp} (hg : isDecomposableSeries Y j g)
    (hg' : isDecomposableSeries Y j g') : isDecomposableSeries Y j (g + g') := by
  obtain ⟨h, hh, rfl⟩ := hg
  obtain ⟨h', hh', rfl⟩ := hg'
  exact ⟨h + h', fun κ => add_mem (hh κ) (hh' κ), isogenyRecombine_add j h h'⟩

theorem isDec_of_tate (hW : W4Norm S) (j m : ℕ) (hjm : L.n0 + j ≤ m) (hrm : Y.rho L.n0 ≤ Y.rk (m - j))
    {g : MvPowerSeries (Fin S.g) Cp} (hg : g ∈ tateAlgebraEqualRadius Cp S.g (Y.rho m)) : isDecomposableSeries Y j g := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j m hjm hrm
  exact ⟨_, fun κ => mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' (Y.rho_mem _)).1 hrm ((hC g hg).1 κ), (hC g hg).2.2⟩

theorem isDecomposableSeries_subst_mul_ua_mul {j : ℕ} {c : MvPowerSeries (Fin S.g) Cp} (hc : c ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0))
    (ν : Fin S.h → Fin (p ^ j)) {g : MvPowerSeries (Fin S.g) Cp} (hg : isDecomposableSeries Y j g) :
    isDecomposableSeries Y j (subst (S.powerSeriesFamilyIterate L.pp j) c * (Y.ua (latticeModPowRep S.h j ν) * g)) := by
  obtain ⟨h, hh, rfl⟩ := hg
  refine ⟨fun κ => c * (Y.ua (representativeCarry S.h j (κ - ν) ν) * h (κ - ν)), fun κ => ?_, ?_⟩
  · exact (tateAlgebraEqualRadius Cp S.g _).mul_mem hc ((tateAlgebraEqualRadius Cp S.g _).mul_mem
      (ua_mem_tateAlgebraEqualRadius (Y.rho_mem _) (show representativeCarry S.h j (κ - ν) ν ∈ S.lat 0 from natCast_vector_mem_lat_zero (S := S) _))
      (hh _))
  · rw [mul_comm (Y.ua _), isogenyRecombine_mul_ua, subst_iterate_mul_isogenyRecombine]

theorem componentsInCoordinates_add_dec (hW : W4Norm S) (j : ℕ) {m k : ℕ} (eqv : Fin m ≃ Fin k × (Fin S.h → Fin (p ^ j)))
    {v v' : Fin k → MvPowerSeries (Fin S.g) Cp} (hv : ∀ i, isDecomposableSeries Y j (v i))
    (hv' : ∀ i, isDecomposableSeries Y j (v' i)) :
    componentsInCoordinates Y j eqv (v + v') = componentsInCoordinates Y j eqv v + componentsInCoordinates Y j eqv v' := by
  funext q
  obtain ⟨h, hh, he⟩ := hv (eqv q).1
  obtain ⟨h', hh', he'⟩ := hv' (eqv q).1
  show isogenyComponents Y j (v (eqv q).1 + v' (eqv q).1) (eqv q).2 =
    isogenyComponents Y j (v (eqv q).1) (eqv q).2 + isogenyComponents Y j (v' (eqv q).1) (eqv q).2
  rw [he, he', isogenyRecombine_add, isogenyComponents_dec hW j (h + h') fun κ => add_mem (hh κ) (hh' κ), isogenyComponents_dec hW j _ hh,
    isogenyComponents_dec hW j _ hh']
  rfl

variable (N : leafBundle S L Y) (j : ℕ) {k : ℕ}
    (eqv : Fin k ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))
    (XP : Finset Cp) (EP : Cp → ℝ → Matrix (Fin k) (Fin k) (MvPowerSeries (Fin S.g) Cp))

theorem classSumVector_add_dec (hW : W4Norm S) {v v' : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hv : ∀ i, isDecomposableSeries Y j (v i)) (hv' : ∀ i, isDecomposableSeries Y j (v' i)) (μ r' : ℝ) (c : Cp) :
    classSumVector N j eqv XP EP μ r' c (v + v') =
      classSumVector N j eqv XP EP μ r' c v + classSumVector N j eqv XP EP μ r' c v' := by
  unfold classSumVector
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold projectedPiece
  rw [componentsInCoordinates_add_dec hW j eqv hv hv', Matrix.mulVec_add]
  exact directImageSection_add j _ _

theorem classSumVector_sum_dec (hW : W4Norm S) {ι : Type*} (s : Finset ι)
    (v : ι → Fin N.B.n → MvPowerSeries (Fin S.g) Cp) (hv : ∀ l ∈ s, ∀ i, isDecomposableSeries Y j (v l i))
    (μ r' : ℝ) (c : Cp) :
    classSumVector N j eqv XP EP μ r' c (∑ l ∈ s, v l) =
      ∑ l ∈ s, classSumVector N j eqv XP EP μ r' c (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ∀ i, isDecomposableSeries Y j ((0 : Fin N.B.n → MvPowerSeries (Fin S.g) Cp) i) :=
      fun _ => isDec_zero j
    have h := classSumVector_add_dec N j eqv XP EP hW h0 h0 μ r' c
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | insert a s ha ih =>
    have hs : ∀ i, isDecomposableSeries Y j ((∑ l ∈ s, v l) i) := by
      intro i
      rw [Finset.sum_apply]
      exact Finset.sum_induction _ (isDecomposableSeries Y j) (fun a b ha hb => isDec_add ha hb)
        (isDec_zero j) (fun l hl => hv l (Finset.mem_insert_of_mem hl) i)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      classSumVector_add_dec N j eqv XP EP hW (hv a (Finset.mem_insert_self a s)) hs,
      ih fun l hl => hv l (Finset.mem_insert_of_mem hl)]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
