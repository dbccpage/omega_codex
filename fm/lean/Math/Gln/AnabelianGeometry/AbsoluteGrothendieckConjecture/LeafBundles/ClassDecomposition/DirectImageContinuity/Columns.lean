import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageContinuity.ColumnExpansion

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ)

include hW in
theorem eventually_norm_directImageAction_column_sub_le {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (x : Fin N.B.n × (Fin S.h → Fin (p ^ j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ : N.H in 𝓝 1, pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) -
      (fun y => directImageIdempotent Y N j r y x)) ≤ ε := by
  obtain ⟨h1, h2, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j (directImageLevel Y j r) h1 h4
  have hr0 := (radii_pos' hr).1
  have hv := phi_col_sec N hW j (directImageLevel Y j r) h1 h4 x (Y.rho_mem _) le_rfl
  have hM : 0 < max C 0 + 1 := by positivity
  filter_upwards [N.B.ρ_cont _ (Y.rho_mem _) _ hv (ε / (max C 0 + 1)) (div_pos hε hM)] with σ hσ
  set c : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp :=
    fun y => directImageIdempotent Y N j r y x with hcdef
  set v := sectionFromDirectImage Y j c with hvdef
  have hcn0 : ∀ y, c y ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) := fun y =>
    mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' (Y.rho_mem _)).1 h4 (regMat_e_mem N hW j _ h1 h4 y x)
  have hρv := (N.B.ρ_mem _ (Y.rho_mem _) σ v hv).1
  have hadec : ∀ i, N.B.ρ σ v i - v i ∈ decomposableSubring Y j := fun i =>
    tate_mem hW j _ h1 h4 ((tateAlgebraEqualRadius Cp S.g _).sub_mem (hρv i) (hv.1 i))
  have hvdec : ∀ i, v i ∈ decomposableSubring Y j := fun i => tate_mem hW j _ h1 h4 (hv.1 i)
  have heq : directImageAction N j σ c - c = vectorComponents Y j (N.B.ρ σ v - v) := by
    rw [(rho_col N hW j hr σ x).1]
    have hpc : vectorComponents Y j v = c := vectorComponents_phi hW j hcn0
    have hadd := vectorComponents_add hW j (g := N.B.ρ σ v - v) (g' := v) hadec hvdec
    rw [sub_add_cancel] at hadd
    show vectorComponents Y j (N.B.ρ σ v) - c = _
    rw [hadd, hpc, add_sub_cancel_right]
  rw [heq]
  refine pairVectorNorm_le_of_forall_le N j hε.le fun y => ?_
  have hd : N.B.ρ σ v y.1 - v y.1 ∈ tateAlgebraEqualRadius Cp S.g (Y.rho (directImageLevel Y j r)) :=
    (tateAlgebraEqualRadius Cp S.g _).sub_mem (hρv y.1) (hv.1 y.1)
  have hcomp := hC _ hd
  have hres := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := Cp) (g := S.g) (fun _ => Y.rk (directImageLevel Y j r - j))
    (fun _ => r) (fun _ => hr0) (fun _ => h2)).2 _ (hcomp.1 y.2)
  have hg := gauss_le_vnorm (Y.rho (directImageLevel Y j r)) (N.B.ρ σ v - v) y.1
  have hg0 := polyradiusGaussNorm_const_nonneg (Y.rho (directImageLevel Y j r)) (N.B.ρ σ v y.1 - v y.1)
  show polyradiusGaussNorm (fun _ : Fin S.g => r) (isogenyComponents Y j ((N.B.ρ σ v - v) y.1) y.2) ≤ ε
  calc polyradiusGaussNorm (fun _ : Fin S.g => r) (isogenyComponents Y j ((N.B.ρ σ v - v) y.1) y.2)
      ≤ C * polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (directImageLevel Y j r)) (N.B.ρ σ v y.1 - v y.1) :=
        hres.trans (hcomp.2.1 y.2)
    _ ≤ (max C 0 + 1) * polyradiusGaussNorm (fun _ : Fin S.g => Y.rho (directImageLevel Y j r)) (N.B.ρ σ v y.1 - v y.1) :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) hg0
    _ ≤ (max C 0 + 1) * (ε / (max C 0 + 1)) :=
        mul_le_mul_of_nonneg_left (hg.trans hσ) hM.le
    _ = ε := mul_div_cancel₀ ε hM.ne'

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
