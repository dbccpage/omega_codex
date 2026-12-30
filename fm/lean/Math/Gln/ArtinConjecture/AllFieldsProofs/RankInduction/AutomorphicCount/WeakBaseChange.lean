import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.WeakBaseChange.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem e4b {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (ι : PadicAlgCl p ≃+* ℂ) (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) (r r₂ : DworkFamily.St.Rep p C.N)
    (hM : Tw.Member e t f) (hL : Linked C k w ι f r) (hT : Twisted C k w r r₂) (K : DworkFamily.St.Fld) [NumberField K] (h : k ≤ K) (hK : Matched ι K r₂) : ArtinGalois.FieldTowers.WeakBCDat h t := by
  letI := ArtinGalois.alg h
  obtain ⟨χ, A, m, hm, hfin, htw⟩ := hT.tw
  obtain ⟨n, pos, φ, hφ⟩ := f
  have hrank := hL.rank
  have hbel := hL.bel
  dsimp only at hrank
  subst hrank
  change ArtinGalois.Aut.Belongs ι (⟨C.N, pos, φ, hφ⟩ : RamanujanSelberg.Form k) r at hbel
  obtain ⟨hsph, ⟨hrmul, hrcont⟩, hirr, hloc⟩ := id hbel
  obtain ⟨hyp479, hyp478⟩ := hT.rep
  let i0 : Fin C.N := ⟨0, pos⟩
  have hgal : DworkFamily.St.Gal K ≤ DworkFamily.St.Gal k := ArtinGaloisProofs.BaseChangeSatake.gal_le h
  have hsc : ∀ g ∈ DworkFamily.St.Gal k, (χ g : DworkFamily.St.Ql p) • (1 : Matrix (Fin C.N) (Fin C.N) (DworkFamily.St.Ql p))
      = A⁻¹.val * (r₂ g).val * A.val * (r g)⁻¹.val := fun g hg => by
    rw [htw g hg]
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left, smul_mul_assoc, Units.mul_inv]
  have hmulχ : ∀ a ∈ DworkFamily.St.Gal k, ∀ b ∈ DworkFamily.St.Gal k, χ (a * b) = χ a * χ b := fun a ha b hb => Units.ext <| by
    have h1 := htw _ (mul_mem ha hb)
    have e1 : (r₂ (a * b)).val = (r₂ a).val * (r₂ b).val := by rw [hyp479 a ha b hb]; rfl
    have e2 : (r (a * b)).val = (r a).val * (r b).val := by
      rw [show r (a * b) = r a * r b from hrmul a ha b hb]; rfl
    rw [e1, htw a ha, htw b hb, e2] at h1
    have h3 : ((χ b : DworkFamily.St.Ql p) * χ a) • ((r a).val * (r b).val) = (χ (a * b) : DworkFamily.St.Ql p) • ((r a).val * (r b).val) := by
      have h2 := congrArg (fun M => A⁻¹.val * M * A.val) h1
      simp only [mul_assoc, Units.inv_mul_cancel_left, smul_mul_assoc, mul_smul_comm, smul_smul, Units.inv_mul, mul_one] at h2
      exact h2
    rw [← Units.val_mul (r a) (r b)] at h3
    have h4 := ArtinAllFieldsProofs.FiniteOrderTwistMatching.scal_inj i0 (r a * r b) _ _ h3
    rw [← h4, Units.val_mul, mul_comm]
  have hcont : ContinuousOn (fun g => (χ g : DworkFamily.St.Ql p)) (DworkFamily.St.Gal k) := by
    have h1 : ContinuousOn (fun g => A⁻¹.val * (r₂ g).val * A.val * (r g)⁻¹.val) (DworkFamily.St.Gal k) := by
      refine ((continuousOn_const.mul hyp478).mul continuousOn_const).mul ?_
      have h2 : Set.MapsTo (fun g => g⁻¹) (DworkFamily.St.Gal k : Set DworkFamily.St.AbsGaloisRat) (DworkFamily.St.Gal k) := fun g hg => inv_mem hg
      refine (hrcont.comp continuous_inv.continuousOn h2).congr fun g hg => ?_
      have h5 : r g⁻¹ * r g = 1 := by
        rw [← hrmul _ (inv_mem hg) _ hg, inv_mul_cancel]
        have h6 := hrmul 1 (one_mem _) 1 (one_mem _)
        rw [one_mul] at h6
        exact mul_eq_left.1 h6.symm
      rw [show (r g)⁻¹ = r g⁻¹ from inv_eq_of_mul_eq_one_left h5]
      rfl
    refine ((continuous_apply i0).comp_continuousOn ((continuous_apply i0).comp_continuousOn h1)).congr fun g hg => ?_
    have h5 := congrFun (congrFun (hsc g hg) i0) i0
    show _ = (A⁻¹.val * (r₂ g).val * A.val * (r g)⁻¹.val) i0 i0
    simpa using h5
  obtain ⟨S, hS⟩ := hK
  have hex : ∀ (P : Ideal DworkFamily.St.Zb) (w : RamanujanSelberg.Pl K), P.IsMaximal → (p : DworkFamily.St.Zb) ∉ P → w.asIdeal = P.under (𝓞 K) →
      ArtinGalois.Aut.Matches ι S r₂ P w := fun P w hP hp hw => hS P w hP hp hw
  obtain ⟨w₀, hw₀⟩ := (ArtinAllFieldsProofs.FiniteOrderTwistMatching.away K (Fact.out : p.Prime).ne_zero).exists
  obtain ⟨P₀, hP₀, hPw₀⟩ := ArtinGaloisProofs.BaseChangeSatake.exists_max_over K w₀
  have hU : S.Unitary := (hex P₀ w₀ hP₀ (fun h' => hw₀ (by
    rw [← hPw₀, Ideal.under, Ideal.mem_comap, map_natCast]; exact h')) hPw₀.symm).1
  obtain ⟨B, hBU, hB⟩ := ArtinAllFieldsProofs.FiniteOrderTwistMatching.wbc h ι hbel χ
    (fun a ha b hb => hmulχ a (hgal ha) b (hgal hb))
    (hcont.mono hgal) hm (fun g hg => hfin g (hgal hg))
    r₂ (fun g hg => by
      rw [htw g (hgal hg), Matrix.coe_units_inv, Matrix.charpoly_units_conj]
      exact ArtinAllFieldsProofs.FiniteOrderTwistMatching.roots_smul _ _) S hU hex
  refine ⟨B, ?_⟩
  filter_upwards [hB] with w hw v hv
  exact hw v.1 hv _ (hM.2.2.1 v)

end ArtinAllFieldsProofs.EligibleFormCount
