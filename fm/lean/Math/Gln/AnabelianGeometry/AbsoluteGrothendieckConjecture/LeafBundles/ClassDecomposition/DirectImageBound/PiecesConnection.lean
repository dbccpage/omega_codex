import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PartitionOfIdempotent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.GrowthBasic

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

section abs

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {V : Type*} [AddCommGroup V] [Module K V] {ν : V → ℝ}

theorem slow_T (hν : isUltrametricNormFun (K := K) ν) (T : Module.End K V) {c : K} {μ : ℝ} (hμ : 0 ≤ μ)
    {w : V} (hw : vectorGrowthLe ν T c μ w) : vectorGrowthLe ν T c μ (T w) := by
  intro s hs
  obtain ⟨M, h⟩ := hw s hs
  have hs0 : 0 ≤ s := hμ.trans hs.le
  have hM : 0 ≤ M := by
    have h0 := h 0
    rw [pow_zero, pow_zero, mul_one, Module.End.one_apply] at h0
    exact (hν.1 w).trans h0
  have hMs : ∀ k : ℕ, 0 ≤ M * s ^ k := fun k => mul_nonneg hM (pow_nonneg hs0 k)
  have hc := norm_nonneg c
  refine ⟨M * (s + ‖c‖), fun k => ?_⟩
  have hT : T w = (T - algebraMap K (Module.End K V) c) w + c • w := by
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_add_cancel]
  have e : ((T - algebraMap K (Module.End K V) c) ^ k) (T w) =
      ((T - algebraMap K (Module.End K V) c) ^ (k + 1)) w + c • ((T - algebraMap K (Module.End K V) c) ^ k) w := by
    rw [hT, map_add, map_smul, pow_succ, Module.End.mul_apply]
  rw [e]
  refine (hν.2.1 _ _).trans (max_le ?_ ?_)
  · calc ν (((T - algebraMap K (Module.End K V) c) ^ (k + 1)) w) ≤ M * s ^ (k + 1) := h (k + 1)
      _ = (M * s ^ k) * s := by ring
      _ ≤ (M * s ^ k) * (s + ‖c‖) := mul_le_mul_of_nonneg_left (by linarith) (hMs k)
      _ = M * (s + ‖c‖) * s ^ k := by ring
  · calc ν (c • ((T - algebraMap K (Module.End K V) c) ^ k) w)
        ≤ ‖c‖ * ν (((T - algebraMap K (Module.End K V) c) ^ k) w) := hν.2.2.1 c _
      _ ≤ ‖c‖ * (M * s ^ k) := mul_le_mul_of_nonneg_left (h k) hc
      _ ≤ (s + ‖c‖) * (M * s ^ k) := mul_le_mul_of_nonneg_right (by linarith) (hMs k)
      _ = M * (s + ‖c‖) * s ^ k := by ring

end abs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem sectionGrowthLe_connection (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p) {c : Cp} {μ : ℝ}
    (hμ : 0 ≤ μ) {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r)
    (hs : sectionGrowthLe N r c μ w) : sectionGrowthLe N r c μ (N.B.na w) := by
  have hr := pos_of_mem_admissibleNormRadii (Fact.out : p.Prime).pos hrad
  have hw' := N.B.connectionMem r hrad w hw
  rw [← vectorGrowthLe_sec_iff N hr hrad c μ hw] at hs
  rw [← vectorGrowthLe_sec_iff N hr hrad c μ hw']
  have e : normedSections.mk hr (N.B.na w) hw' = connectionLinearMap N.B hr hrad (normedSections.mk hr w hw) :=
    normedSections.ext (by rw [normedSections.vec_mk]; rfl)
  rw [e]
  exact slow_T (isUltrametricNormFun_sectionNorm N.B hr) (connectionLinearMap N.B hr hrad) hμ hs

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

theorem projectedPiece_connection (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP)
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) :
    ∀ x ∈ XP, projectedPiece N j eqv EP (Y.rk (n - j)) x (N.B.na v) =
      N.B.na (projectedPiece N j eqv EP (Y.rk (n - j)) x v) := by
  classical
  have hr' := Y.rk_mem (n - j)
  have hnav := N.B.connectionMem _ (Y.rho_mem n) v hv
  obtain ⟨hv1, hv2⟩ := section_eq_sum_directImageSection_pieces N P eqv hW hsec hna n hjn hr0 XP EP
    (fun x hx => (hB.2.1 _ hr' x hx).1) (fun x hx => (hB.2.1 _ hr' x hx).2.1)
    (fun x hx => (hB.2.1 _ hr' x hx).2.2.1) (fun x hx w hw => ((hB.2.1 _ hr' x hx).2.2.2.2.2.1 w).1 hw)
    (hB.2.2.2.1 _ hr') hv
  obtain ⟨hw1, hw2⟩ := section_eq_sum_directImageSection_pieces N P eqv hW hsec hna n hjn hr0 XP EP
    (fun x hx => (hB.2.1 _ hr' x hx).1) (fun x hx => (hB.2.1 _ hr' x hx).2.1)
    (fun x hx => (hB.2.1 _ hr' x hx).2.2.1) (fun x hx w hw => ((hB.2.1 _ hr' x hx).2.2.2.2.2.1 w).1 hw)
    (hB.2.2.2.1 _ hr') hnav
  have hv1' : v = ∑ x ∈ XP, projectedPiece N j eqv EP (Y.rk (n - j)) x v := hv1
  have hw1' : N.B.na v = ∑ x ∈ XP, projectedPiece N j eqv EP (Y.rk (n - j)) x (N.B.na v) := hw1
  have hv2' : ∀ x ∈ XP, projectedPiece N j eqv EP (Y.rk (n - j)) x v ∈
      idempotentBundleSections (N.B.e (Y.rk (n - j))) (Y.rk (n - j)) ∧
      sectionGrowthLe N (Y.rk (n - j)) ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
        (projectedPiece N j eqv EP (Y.rk (n - j)) x v) := hv2
  have hw2' : ∀ x ∈ XP, projectedPiece N j eqv EP (Y.rk (n - j)) x (N.B.na v) ∈
      idempotentBundleSections (N.B.e (Y.rk (n - j))) (Y.rk (n - j)) ∧
      sectionGrowthLe N (Y.rk (n - j)) ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
        (projectedPiece N j eqv EP (Y.rk (n - j)) x (N.B.na v)) := hw2
  have hlam : 0 < ‖(p : Cp) ^ j * Y.cs‖ :=
    norm_pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) Y.cs_ne)
  have hμ : 0 ≤ (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖ := mul_nonneg (Nat.cast_nonneg p) (norm_nonneg _)
  have hnaP : ∀ x ∈ XP, N.B.na (projectedPiece N j eqv EP (Y.rk (n - j)) x v) ∈
      idempotentBundleSections (N.B.e (Y.rk (n - j))) (Y.rk (n - j)) := fun x hx => N.B.connectionMem _ hr' _ (hv2' x hx).1
  have hsecD : ∀ x ∈ XP, projectedPiece N j eqv EP (Y.rk (n - j)) x (N.B.na v) -
      N.B.na (projectedPiece N j eqv EP (Y.rk (n - j)) x v) ∈ idempotentBundleSections (N.B.e (Y.rk (n - j))) (Y.rk (n - j)) :=
    fun x hx => sec_sub_mem (hw2' x hx).1 (hnaP x hx)
  have hslowD : ∀ x ∈ XP, sectionGrowthLe N (Y.rk (n - j)) ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
      (projectedPiece N j eqv EP (Y.rk (n - j)) x (N.B.na v) -
        N.B.na (projectedPiece N j eqv EP (Y.rk (n - j)) x v)) := by
    intro x hx
    rw [sub_eq_add_neg]
    exact sectionGrowthLe_add N hr' hμ (hw2' x hx).1 (sec_neg_mem (hnaP x hx)) (hw2' x hx).2
      (sectionGrowthLe_neg N hr' (hnaP x hx) (sectionGrowthLe_connection N hr' hμ (hv2' x hx).1 (hv2' x hx).2))
  have hsum : ∑ x ∈ XP, (projectedPiece N j eqv EP (Y.rk (n - j)) x (N.B.na v) -
      N.B.na (projectedPiece N j eqv EP (Y.rk (n - j)) x v)) = 0 := by
    rw [Finset.sum_sub_distrib, ← map_sum N.B.na, ← hv1', ← hw1', sub_self]
  have hsep : ∀ x ∈ XP, ∀ y ∈ XP, x ≠ y →
      (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖ < ‖(p : Cp) ^ j * Y.cs * x - (p : Cp) ^ j * Y.cs * y‖ := by
    intro x hx y hy hxy
    rw [← mul_sub, norm_mul ((p : Cp) ^ j * Y.cs) (x - y)]
    calc (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖ = ‖(p : Cp) ^ j * Y.cs‖ * p := mul_comm _ _
      _ < ‖(p : Cp) ^ j * Y.cs‖ * ‖x - y‖ := mul_lt_mul_of_pos_left (hB.1 x hx y hy hxy) hlam
  have h0 := uniq_slow N hr' XP (fun x => (p : Cp) ^ j * Y.cs * x) hμ hsep _ hsecD hslowD hsum
  intro x hx
  exact sub_eq_zero.1 (h0 x hx)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
