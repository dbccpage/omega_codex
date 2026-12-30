import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessSpecialWhittaker
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.CongruenceNeighbourhood
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open ArtinGalois.LocalZetaUnfolding ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem continuous_upperLeftBlock (Q : QL G) (n r : ℕ) : Continuous (Q.ul n (r := r)) := by
  refine continuous_matrix fun i j => ?_
  simp only [QL.ul, Matrix.of_apply]
  split_ifs
  · exact (continuous_id.matrix_elem _ _)
  · exact continuous_const
  · exact continuous_const

theorem upperLeftBlock_one₆ (Q : QL G) (n r : ℕ) : Q.ul n (1 : Matrix (Fin r) (Fin r) Q.x.K) = 1 := by
  ext i j
  simp only [QL.ul, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]

theorem exI (hSp : ArtinGalois.AutomorphicHeckeAnalysis.SpecialWhittakerExistence.SpecEx) : ExI := by
  intro F k _ _ _ _ _ G Q m r' hr σ' hg ω ω' Φ E E' hT hT'
  obtain ⟨VΦ, hVΦ, hΦinv⟩ := hT.2.1
  obtain ⟨VE, hVE, hEinv⟩ := E.level
  obtain ⟨VE', hVE', hE'inv⟩ := E'.level
  have hN : Q.ul (m + 1) ⁻¹' (VΦ ∩ VE ∩ VE') ∈ 𝓝 (1 : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) := by
    refine (continuous_upperLeftBlock Q (m + 1) (r' + 1)).continuousAt.preimage_mem_nhds ?_
    rw [upperLeftBlock_one₆]
    exact inter_mem (inter_mem hVΦ hVE) hVE'
  obtain ⟨l₁, hl₁⟩ := V_small hN
  obtain ⟨l₂, hl₂⟩ := hSp Q.x Q.Dx r' σ' hg Q.Dx.ψ⁻¹ (Or.inr rfl)
  obtain ⟨W', hW', hsp⟩ := hl₂ (max (max l₁ l₂) 1) (by omega)
  have hl1 : l₁ ≤ max (max l₁ l₂) 1 := by omega
  refine ⟨{p | ∀ i j, ‖(p - 1) i j‖ ≤ (Q.x.q : ℝ) ^ (-((max (max l₁ l₂) 1 : ℕ) : ℤ))},
    V_nhds _, ArtinGaloisProofs.z6int2.isCompact_setOf_inK _ _, fun p hp q hq => ArtinGaloisProofs.z6int2.inK_mul_of_norm_sub_one_le hp hq, ?_, ?_, ?_, W', hW', hsp⟩
  · intro a₁ p hp hlast
    exact HH_mul_right_of_act_invariant Q hr Φ p (V_det (by omega) hp) hlast
      (fun s => hΦinv s _ (hl₁ _ hl1 p.val hp).1.1) a₁
  · rintro o g p ⟨p', hp', -, hpp⟩
    have : p.val ∈ VE := by rw [hpp]; exact (hl₁ _ hl1 p'.val hp').1.2
    exact hEinv o g p this
  · rintro o g p ⟨p', hp', -, hpp⟩
    have : p.val ∈ VE' := by rw [hpp]; exact (hl₁ _ hl1 p'.val hp').2
    exact hE'inv o g p this

end ArtinGaloisProofs.LocalDataUniqueness
