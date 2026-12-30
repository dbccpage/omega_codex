import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.ProjectorEquivariance

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem eq_zero_of_rho_eq_zero (N : leafBundle S L Y) (σ : N.H) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {u : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hu : u ∈ idempotentBundleSections (N.B.e r) r)
    (h0 : N.B.ρ σ u = 0) : u = 0 := by
  rw [← N.B.ρ_one r hr u hu, ← inv_mul_cancel σ, N.B.ρ_mul r hr σ⁻¹ σ u hu, h0, map_zero]

open Classical in
theorem lvl_rho (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j))) (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP)
    (hL : classSumsLinear N P eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖))
    (hμ : (0 : ℝ) ≤ (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)
    (hidemX : ∀ r ∈ admissibleNormRadii Cp p, ∀ c ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ
        (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
      levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
        levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r =
        levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r) :
    ∀ σ : N.H, ∀ x ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ
        (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
      (∃ r ∈ admissibleNormRadii Cp p, levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x r ≠ 0) →
      ∃ x' ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ
          (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
        congrModDisc S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) (chiTwistedAction S σ x) x' ∧
        ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N
            (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x r) r,
          N.B.ρ σ w ∈ subbundleSections N
            (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x' r) r := by
  classical
  intro σ x _ ⟨r0, hyp475, hF0⟩
  set μ : ℝ := (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖ with hμdef
  obtain ⟨hjn, hr0, _, _⟩ := leastLevelForRadius_spec Y j hyp475.2.1
  set n := leastLevelForRadius Y j r0 with hn
  set r' := Y.rk (n - j) with hr'def
  have hr' : r' ∈ admissibleNormRadii Cp p := Y.rk_mem (n - j)
  have hcolsec : ∀ l, (fun i => N.B.e (Y.rho n) i l) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) :=
    fun l => col_mem_idempotentBundleSections N n l
  have hpc := fun {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
      (hv : v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) =>
    section_eq_sum_directImageSection_pieces N P eqv hW hsec hna n hjn hr0 XP EP
      (fun x hx => (hB.2.1 _ hr' x hx).1) (fun x hx => (hB.2.1 _ hr' x hx).2.1)
      (fun x hx => (hB.2.1 _ hr' x hx).2.2.1)
      (fun x hx w hw => ((hB.2.1 _ hr' x hx).2.2.2.2.2.1 w).1 hw) (hB.2.2.2.1 _ hr') hv
  obtain ⟨l, hl⟩ : ∃ l, classSumVector N j eqv XP EP μ r' x (fun i => N.B.e (Y.rho n) i l) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hF0
    unfold levelClassProjector
    have hM : classSumMatrix N j eqv XP EP μ n x = 0 := by
      funext i l
      exact congrFun (hall l) i
    rw [hM, zero_mul]
  have hnear0 : congrModDisc S μ (chiTwistedAction S σ x) (chiTwistedAction S σ x) :=
    ⟨0, zero_mem_leafClassLattice S, by simpa using hμ⟩
  have hcls : N.B.ρ σ (classSumVector N j eqv XP EP μ r' x (fun i => N.B.e (Y.rho n) i l)) =
      classSumVector N j eqv XP EP μ r' (chiTwistedAction S σ x)
        (N.B.ρ σ (fun i => N.B.e (Y.rho n) i l)) := by
    have h1 := hpc (hcolsec l)
    have h2 := hpc (N.B.ρ_mem _ (Y.rho_mem n) σ _ (hcolsec l))
    unfold classSumVector projectedPiece
    symm
    convert class_rhoI N σ hr' hμ XP (fun x => (p : Cp) ^ j * Y.cs * x)
      (centre_sep hB.1) _ _ h2.2 h1.2 (by rw [← h2.1, ← h1.1]) hnear0 using 2
  have hsecu : classSumVector N j eqv XP EP μ r' x (fun i => N.B.e (Y.rho n) i l) ∈
      idempotentBundleSections (N.B.e r') r' := by
    unfold classSumVector
    exact sec_sum_mem _ _ fun y hy => ((hpc (hcolsec l)).2 y (Finset.mem_filter.1 hy).1).1
  have hne : classSumVector N j eqv XP EP μ r' (chiTwistedAction S σ x)
      (N.B.ρ σ (fun i => N.B.e (Y.rho n) i l)) ≠ 0 := by
    rw [← hcls]
    exact fun h => hl (eq_zero_of_rho_eq_zero N σ hr' hsecu h)
  obtain ⟨x'', hx''⟩ : ∃ x'' ∈ XP, congrModDisc S μ ((p : Cp) ^ j * Y.cs * x'') (chiTwistedAction S σ x) := by
    by_contra hno
    push Not at hno
    apply hne
    unfold classSumVector
    rw [Finset.filter_false_of_mem fun y hy => hno y hy, Finset.sum_empty]
  obtain ⟨x', hx', hnear', -⟩ := latticeDiscClassReps_cover S hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x)
    _ (Finset.mem_image_of_mem _ hx''.1)
  have hxx' : congrModDisc S μ (chiTwistedAction S σ x) x' :=
    congrModDisc_trans_of (congrModDisc_comm_of hx''.2) hnear'
  exact ⟨x', hx', hxx', fun r hr w hw =>
    F_rho N P eqv hW hsec hna hB hL σ hxx' hr (hidemX r hr x' hx') hw⟩

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
