import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
set_option autoImplicit false
open Matrix Filter
open scoped Topology
noncomputable section
namespace ArtinAllFieldsLemmas.TriangularLevelData
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {N : ℕ}

def scale₃ (x : A) (c : Matrix (Fin N) (Fin N) A) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j => if i = j then 1 else x ^ Nat.dist i j * c i j

theorem offDiagScaling_zero (c : Matrix (Fin N) (Fin N) A) : scale₃ 0 c = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · simp [scale₃, h, one_apply]
  · have : Nat.dist i j ≠ 0 := fun h' => h (Fin.ext (Nat.eq_of_dist_eq_zero h'))
    simp [scale₃, h, this, one_apply]

theorem continuous_offDiagScaling : Continuous fun z : A × Matrix (Fin N) (Fin N) A => scale₃ z.1 z.2 := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i = j
  · simpa [scale₃, h] using continuous_const
  · simp only [scale₃, Matrix.of_apply, if_neg h]
    exact (continuous_fst.pow _).mul (continuous_snd.matrix_elem i j)

theorem contract (x : A) (hx : Tendsto (fun l : ℕ => x ^ l) atTop (𝓝 0))
    (Φ : ℕ → GL (Fin N) A →* GL (Fin N) A) (H : Subgroup (GL (Fin N) A))
    (hΦ : ∀ l, ∀ c ∈ H, (Φ l c).val = scale₃ (x ^ l) c.val) (C : Set (GL (Fin N) A)) (hC : IsCompact C)
    (U : Set (GL (Fin N) A)) (hU : U ∈ 𝓝 1) : ∀ᶠ l in atTop, ∀ c ∈ C, c ∈ H → Φ l c ∈ U := by
  rw [(SymplecticTransfer.gl_closedEmb (ι := Fin N) (A := A)).isInducing.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  simp only [inv_one, Units.val_one] at hV
  let F : A × GL (Fin N) A → Matrix (Fin N) (Fin N) A × Matrix (Fin N) (Fin N) A :=
    fun z => (scale₃ z.1 z.2.val, scale₃ z.1 (z.2⁻¹).val)
  have hF : Continuous F :=
    (continuous_offDiagScaling.comp (continuous_fst.prodMk (Units.continuous_val.comp continuous_snd))).prodMk
      (continuous_offDiagScaling.comp (continuous_fst.prodMk
        ((Units.continuous_iff.1 continuous_id).2.comp continuous_snd)))
  have h : ∀ᶠ a in 𝓝 (0 : A), ∀ c ∈ C, F (a, c) ∈ V :=
    hC.eventually_forall_of_forall_eventually fun c _ =>
      hF.continuousAt.preimage_mem_nhds (by simpa [F, offDiagScaling_zero] using hV)
  filter_upwards [hx.eventually h] with l hl c hc hH
  refine hVU ?_
  show ((Φ l c).val, ((Φ l c)⁻¹).val) ∈ V
  rw [← map_inv, hΦ l c hH, hΦ l _ (H.inv_mem hH)]
  exact hl c hc

end ArtinAllFieldsLemmas.TriangularLevelData
