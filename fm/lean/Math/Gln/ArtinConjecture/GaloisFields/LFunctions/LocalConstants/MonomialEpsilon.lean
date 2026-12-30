import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part02
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.e_loc

theorem qne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := LocalCorrespondence.LocalFieldBasicFacts.q_ne x

theorem epsPsi_of (hS : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ArtinGalois.DeligneLocalConstants.EpsPsi := by
  intro a ε r hL x D D'
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have hMOD := LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists hS a ε r hL x M
  have g := LocalCorrespondence.LocalFieldBasicFacts.good M D.ψ D.cont D.ne
  have g' := LocalCorrespondence.LocalFieldBasicFacts.good M D'.ψ D'.cont D'.ne
  obtain ⟨α, hα⟩ := ClassFieldsTheory.X.dual g g'
  refine ⟨Units.map M.c.toMonoidHom α, fun y => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := M.c.surjective y
    have := hα u
    simp only [AutomorphicRepresentationsGL.Ld.pψ, AddChar.compAddMonoidHom_apply] at this
    have e1 : M.c.toAddMonoidHom u = M.c u := rfl
    have e2 : M.c.toAddMonoidHom (↑α * u) = M.c ↑α * M.c u := by rw [← map_mul]; rfl
    rw [e1, e2] at this
    simpa using this
  · intro w n V Φ s hw hΦ
    set U := LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V s with hU
    have hw' : WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w) = α := by
      have h1 := hMOD.1 w
      rw [hw] at h1
      apply Units.ext
      exact M.c.injective (by simpa using h1.symm)
    have hfl := (((WeilDeligneDictionary.flat x M).2 n).1 U).2.2.2
    have hθ : WeilDeligneTheory.IsCh M.pt.k M.pt.P n (M.ch U.tr) := ⟨(M.fl U).ρ, (M.fl U).smooth, hfl.symm⟩
    have hD := LocalCoefficients.Stab.eigenvalues_character_pow_det (M.fl U).ρ (M.θ w)
    rw [hfl] at hD
    have E := LocalLanglandsCorrespondence.psi.eps_psi g g' hα (M.θ w) hw' hθ hD (WeilDeligneTheory.psi'.sd M.pt _ g).1 (WeilDeligneTheory.psi'.sd M.pt _ g').1
    have hT := LocalLanglandsCorrespondence.psi.tateRatio M.pt _ _ α g g' hα 0
    rw [AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow, Complex.cpow_zero, one_mul, zero_sub] at hT
    have hR : (‖(α : M.pt.K)‖ : ℂ) ^ (-(1 / 2 : ℂ)) = LocalCorrespondence.LF.nrm (-(1 / 2)) w := by
      rw [← AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow, ← hw', ClassFieldsTheory.X.om_recL_eq_nrm ClassFieldsTheory.classFieldTheory_of_reciprocity, (WeilDeligneDictionary.flat x M).1]
    have hdet : Matrix.det ((M.fl U).ρ (M.θ w)) = LocalCorrespondence.LF.nrm s w ^ n * (V.ρ w).det := by
      show Matrix.det (U.ρ (M.θ.symm (M.θ w))) = _
      rw [MulEquiv.symm_apply_apply]
      show Matrix.det (LocalCorrespondence.LF.nrm s w • V.ρ w) = _
      rw [Matrix.det_smul, Fintype.card_fin]
    unfold LocalCorrespondence.WD.eps
    rw [← LocalCorrespondence.LocalFieldBasicFacts.tr_tw V s, ← hU, hMOD.2.1 D' n U, hMOD.2.1 D n U, E, hT, hR, hdet]
    have key : LocalCorrespondence.LF.nrm s w ^ n * LocalCorrespondence.LF.nrm (-(1 / 2)) w ^ n =
        (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (s - 1 / 2)) := by
      unfold LocalCorrespondence.LF.nrm
      rw [← mul_pow, ← Complex.cpow_add _ _ (qne x), ← Complex.cpow_nat_mul]
      congr 1; ring
    rw [← key]; ring

theorem one_lt_q (x : LocalCorrespondence.LF) : 1 < x.q := by
  unfold LocalCorrespondence.LF.q
  exact NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem vle (pt : WeilDeligneTheory.Pt) (hq : (1 : ℝ) < pt.q) (y : pt.K) (k : ℤ) :
    Valued.v y ≤ WithZero.exp k ↔ ‖y‖ ≤ (pt.q : ℝ) ^ k := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, zero_le, norm_zero, true_iff]
    positivity
  · have h0 : Valued.v y ≠ 0 := by simpa using hy
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v y = WithZero.exp m := ⟨WithZero.log (Valued.v y), (WithZero.exp_log h0).symm⟩
    rw [hm, SymplecticTransfer.norm_of_val pt.v hm, AutomorphicRepresentationsGL.Lc.q_eq, WithZero.exp_le_exp, zpow_le_zpow_iff_right₀ hq]

theorem inv_top_rho {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (h : V.inv = ⊤) (w : x.W) (hw : LocalCorrespondence.LF.deg w = 0) :
    V.ρ w = 1 := by
  have h2 : ∀ a, (V.ρ w - 1) *ᵥ a = 0 := fun a => by
    have ha : a ∈ V.inv := by rw [h]; exact Submodule.mem_top
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at ha
    simpa [Matrix.sub_mulVec] using ha w hw
  have h3 : V.ρ w - 1 = 0 := by
    ext i j
    have := congrFun (h2 (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  exact sub_eq_zero.1 h3

theorem epsMono_of (hS : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hC : WeilDeligneDictionary.Conductors) : ArtinGalois.DeligneLocalConstants.EpsMono := by
  intro a ε r hL x D n V Φ hΦ
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hd⟩ := hC.2.1 x D
    obtain ⟨f, c, -, hc, he⟩ := (hC.2.2 a ε r hL).1 x D n V Φ d hΦ hd
    refine ⟨c, (f : ℤ) + n * d, hc, fun s => ?_⟩
    rw [he s]
    push_cast
    ring_nf
  · intro hV h1 h2 s
    obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
    have hMOD := LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists hS a ε r hL x M
    have g := LocalCorrespondence.LocalFieldBasicFacts.good M D.ψ D.cont D.ne
    have hq1 : (1 : ℝ) < M.pt.q := by rw [M.q]; exact_mod_cast one_lt_q x
    rw [LocalCorrespondence.LocalFieldBasicFacts.eps WeilDeligneDictionary.flat WeilDeligneDictionary.Fin1.pEps M ε D n V Φ s hMOD.2.1 hΦ]
    refine (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).1.unr _ _ _ s g ?_ ?_
    · apply le_antisymm
      · by_contra hlt
        push Not at hlt
        have H := (WeilDeligneTheory.F.trivial_iff_le_conductor _ g 1).2 (by omega)
        obtain ⟨y0, hy0, hne⟩ := h2
        apply hne
        have := H (M.c.symm y0) ((vle _ hq1 _ 1).2 (by
          rw [M.tp.symm.nrm, zpow_one, M.q]; exact hy0))
        simpa [AutomorphicRepresentationsGL.Ld.pψ] using this
      · refine (WeilDeligneTheory.F.trivial_iff_le_conductor _ g 0).1 fun y hy => ?_
        have hy' := (vle _ hq1 _ 0).1 hy
        show D.ψ (M.c y) = 1
        apply h1
        rw [M.tp.nrm]
        simpa using hy'
    · refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of (M.fl V) hV.1 fun g hg => ?_).1
      have h0 := (WeilDeligneTheory.mem_localInertiaGroup_iff_deg_eq_zero WeilDeligneTheory.weil g.2).1 hg
      have hd := M.deg (M.θ.symm g)
      rw [MulEquiv.apply_symm_apply] at hd
      show V.ρ (M.θ.symm g) = 1
      exact inv_top_rho V hV.2 _ (hd.symm.trans h0)

end ArtinGaloisProofs.e_loc
