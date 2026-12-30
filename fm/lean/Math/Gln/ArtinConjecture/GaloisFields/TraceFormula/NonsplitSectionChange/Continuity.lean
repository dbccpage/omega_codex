import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.Triangularity
set_option autoImplicit false
set_option maxHeartbeats 1600000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem cont_e : Continuous Q.e.f := Q.e.cont

theorem L1_cont : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => L1 Q q.1 := by
  have he := cont_e Q
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [L1, QL.uJ, of_apply]
  split_ifs <;> fun_prop

theorem continuous_zz₂ (t : Fin r) (c : Fin n) :
    Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => concatenatedUnipotentEntry Q (n := n) (j := j) q.2 q.1.2.2.2 t c := by
  simp only [concatenatedUnipotentEntry]
  split_ifs <;> fun_prop

theorem continuous_vv₂ (x : Fin r → Q.x.K) (c : Fin n) : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => vv Q x q c := by
  simp only [vv]
  exact continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_zz₂ Q t c)

theorem continuous_Dm (hrj : r < j) : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => SectionRealPartRows Q q.1 := by
  refine continuous_pi fun s => continuous_pi fun c => ?_
  simp only [SectionRealPartRows, of_apply]
  split_ifs
  · exact (re_cont Q).comp ((continuous_apply c).comp ((continuous_apply s).comp (L1_cont Q)))
  · exact continuous_const
  · exact continuous_const

theorem Dm_inv_eq_adjugate (hrj : r < j) (p : Q.SectionCoordinates n r j) : (SectionRealPartRows Q p)⁻¹ = (SectionRealPartRows Q p).adjugate := by
  rw [Matrix.inv_def, det_sectionBlock_eq_one Q p hrj, Ring.inverse_one, one_smul]

theorem w2_cont (hrj : r < j) (x : Fin r → Q.x.K) : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => w2 Q x q := by
  simp only [w2, Dm_inv_eq_adjugate Q hrj]
  exact Continuous.matrix_vecMul (continuous_pi fun s => (im_cont Q).comp (continuous_vv₂ Q x s)) (continuous_Dm Q hrj).matrix_adjugate

theorem f3_cont (hrj : r < j) (x : Fin r → Q.x.K) (i a0 c : Fin n) :
    Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => -(d2 Q * im Q (L1 Q q.1 i a0) * w2 Q x q c) := by
  have h1 : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => im Q (L1 Q q.1 i a0) :=
    (im_cont Q).comp ((continuous_apply a0).comp ((continuous_apply i).comp (L1_cont Q)))
  have h2 : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => w2 Q x q c := (continuous_apply c).comp (w2_cont Q hrj x)
  exact ((continuous_const.mul h1).mul h2).neg

theorem continuous_sectionChangeEntry (hrj : r < j) (x : Fin r → Q.x.K) (i c : Fin n) :
    Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => qq Q x q i c := by
  by_cases h0 : c.val < j
  · simp only [qq, if_pos h0]; exact continuous_const
  · by_cases h1 : i.val + 1 = j ∧ r ≤ i.val
    · by_cases h2 : c.val < n - r
      · simp only [qq, if_neg h0, dif_pos h1, dif_pos h2]; exact ((re_cont Q).comp (continuous_vv₂ Q x c)).neg
      · simp only [qq, if_neg h0, dif_pos h1, dif_neg h2]; fun_prop
    · by_cases h3 : r ≤ i.val ∧ i.val + 1 < j ∧ j ≤ n
      · simp only [qq, if_neg h0, dif_neg h1, dif_pos h3]
        exact f3_cont Q hrj x i _ c
      · simp only [qq, if_neg h0, dif_neg h1, dif_neg h3]; exact continuous_const

theorem continuous_V0 (hrj : r < j) (x : Fin r → Q.x.K) : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => V0 Q x q := by
  have he := cont_e Q
  have hQm : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => SectionChangeMatrix Q x q :=
    continuous_pi fun i => continuous_pi fun c => he.comp (continuous_sectionChangeEntry Q hrj x i c)
  have hBg : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => SectionChangeLowerBlock Q x q := by
    refine continuous_pi fun i => continuous_pi fun c => ?_
    simp only [SectionChangeLowerBlock, of_apply]
    split_ifs
    · exact he.comp ((re_cont Q).comp (((continuous_apply _).comp ((continuous_apply i).comp (L1_cont Q))).mul continuous_const))
    · exact continuous_const
  have hgS : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => gS Q x q := (continuous_const.add hQm).add hBg
  have hSm : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => SectionChangeMatrix₂ Q x q :=
    hgS.add (((continuous_const.matrix_mul hgS).sub (hgS.matrix_mul continuous_const)).const_smul Q.δv)
  have hLr : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => ConjugateRowRemainder Q x q := by
    refine continuous_pi fun i => continuous_pi fun c => ?_
    simp only [ConjugateRowRemainder, of_apply]
    split_ifs
    · exact continuous_const
    · exact continuous_const
    · exact continuous_vv₂ Q x c
    · exact continuous_const
  exact (hSm.matrix_mul (L1_cont Q)).matrix_mul (continuous_const.add hLr)

theorem Psi_cont (hrj : r < j) (x : Fin r → Q.x.K) : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => Psi Q x q := by
  have hV := continuous_V0 Q (n := n) hrj x
  have hVe : ∀ i c : Fin n, Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => V0 Q x q i c :=
    fun i c => (continuous_apply c).comp ((continuous_apply i).comp hV)
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · refine continuous_pi fun a => ?_
    split_ifs
    · exact (im_cont Q).comp (hVe _ _)
    · exact continuous_const
  · exact continuous_pi fun p => (im_cont Q).comp (hVe _ _)
  · exact continuous_pi fun p => hVe _ _
  · refine continuous_pi fun z => ?_
    simp only [z0]
    split_ifs
    · exact continuous_zz₂ Q _ _
    · exact continuous_const

end ArtinGaloisProofs.QuadraticExtensionCoordinates
