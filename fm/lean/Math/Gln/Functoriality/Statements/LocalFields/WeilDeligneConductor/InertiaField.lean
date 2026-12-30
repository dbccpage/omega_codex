import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.TateZetaIntegrals
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions Topology
noncomputable section
namespace WeilDeligneDictionary.EpsilonDeterminantLevel
variable {x : LF} {n : ℕ}

theorem q_ne (x : LF) : (x.q : ℂ) ≠ 0 := by
  have h : x.q ≠ 0 := by
    intro e
    exact x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  exact_mod_cast h

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := by
  simp [deg]

theorem deg_inv (a : x.W) : deg a⁻¹ = -deg a := by
  simp [deg]

theorem inv_fix (V : WD x n) {a : Fin n → ℂ} (ha : a ∈ V.inv) {w : x.W} (hw : deg w = 0) : V.ρ w *ᵥ a = a := by
  have hk : ((V.ρ w - 1).mulVecLin) a = 0 := by
    simp only [WD.inv, Submodule.mem_iInf] at ha
    exact ha w hw
  simpa [Matrix.sub_mulVec, sub_eq_zero] using hk

theorem mem_inv (V : WD x n) {a : Fin n → ℂ} (h : ∀ w, deg w = 0 → V.ρ w *ᵥ a = a) : a ∈ V.inv := by
  simp only [WD.inv, Submodule.mem_iInf]
  intro w hw
  simp [h w hw]

theorem inv_stable (V : WD x n) (Φ : x.W) : ∀ a ∈ V.inv, (V.ρ Φ).mulVecLin a ∈ V.inv := by
  intro a ha
  refine mem_inv V fun w hw => ?_
  have hd : deg (Φ⁻¹ * w * Φ) = 0 := by
    rw [deg_mul, deg_mul, deg_inv, hw]; ring
  have e : w * Φ = Φ * (Φ⁻¹ * w * Φ) := by group
  have h := inv_fix V ha hd
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_mulVec, ← map_mul, e, map_mul, ← Matrix.mulVec_mulVec, h]

theorem N_rho (V : WD x n) (Φ : x.W) {a : Fin n → ℂ} (ha : V.N *ᵥ a = 0) : V.N *ᵥ (V.ρ Φ *ᵥ a) = 0 := by
  have h := congrArg (· *ᵥ a) (V.rel Φ)
  simp only [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero, Matrix.smul_mulVec] at h
  have hc : nrm 1 Φ ≠ 0 := fun e => q_ne x ((Complex.cpow_eq_zero_iff _ _).1 e).1
  exact (smul_eq_zero.1 h.symm).resolve_left hc

theorem mulVecLin_mem_inertiaInvariants_ker_monodromy (V : WD x n) (Φ : x.W) : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := by
  intro a ha
  refine ⟨inv_stable V Φ a ha.1, ?_⟩
  have hN : V.N *ᵥ a = 0 := by simpa using ha.2
  simpa using N_rho V Φ hN

theorem rho_inj (V : WD x n) (Φ : x.W) : Function.Injective (V.ρ Φ).mulVecLin := by
  intro a b h
  have h' := congrArg (V.ρ Φ⁻¹ *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, ← map_mul] using h'

theorem detOn_smul (t : ℂ) (A : Mat n) (S : Submodule ℂ (Fin n → ℂ)) (h : ∀ a ∈ S, A.mulVecLin a ∈ S) :
    LocalCorrespondence.detOn (t • A) S = t ^ Module.finrank ℂ S * LocalCorrespondence.detOn A S := by
  have h' : ∀ a ∈ S, (t • A).mulVecLin a ∈ S := fun a ha => by
    simpa [Matrix.smul_mulVec] using S.smul_mem t (h a ha)
  unfold LocalCorrespondence.detOn
  rw [dif_pos h, dif_pos h', ← LinearMap.det_smul]
  congr 1
  refine LinearMap.ext fun a => Subtype.ext ?_
  simp [LinearMap.restrict_apply]

theorem detOn_ne (V : WD x n) (Φ : x.W) (S : Submodule ℂ (Fin n → ℂ)) (h : ∀ a ∈ S, (V.ρ Φ).mulVecLin a ∈ S) :
    LocalCorrespondence.detOn (V.ρ Φ) S ≠ 0 := by
  unfold LocalCorrespondence.detOn
  rw [dif_pos h]
  have hi : Function.Injective ((V.ρ Φ).mulVecLin.restrict h) := fun a b e =>
    Subtype.ext (rho_inj V Φ (congrArg Subtype.val e))
  have := LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ hi)
  exact this.ne_zero

end WeilDeligneDictionary.EpsilonDeterminantLevel
namespace WeilDeligneDictionary
open WeilDeligneDictionary.EpsilonDeterminantLevel

theorem kDet : InertiaInvariantsDeterminant := by
  intro x n V Φ _
  have hle : V.inertiaInvariantsKerMonodromy ≤ V.inv := inf_le_left
  have hd : Module.finrank ℂ V.inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ V.inv := Submodule.finrank_mono hle
  refine ⟨hd, ?_, ?_⟩
  · intro ht he
    have h1 : V.inertiaInvariantsKerMonodromy = V.inv := Submodule.eq_of_le_of_finrank_eq hle he
    have h2 : LinearMap.ker V.N.mulVecLin = ⊤ := by
      have : V.inertiaInvariantsKerMonodromy = LinearMap.ker V.N.mulVecLin := by simp [WD.inertiaInvariantsKerMonodromy, ht]
      rw [← this, h1, ht]
    have h3 : V.N.mulVecLin = 0 := LinearMap.ker_eq_top.1 h2
    exact Matrix.toLin'.map_eq_zero_iff.1 (by rw [Matrix.toLin'_apply']; exact h3)
  · set d₁ := Module.finrank ℂ V.inv with hd₁
    set d₂ := Module.finrank ℂ V.inertiaInvariantsKerMonodromy with hd₂
    have h1 := detOn_ne V Φ _ (inv_stable V Φ)
    have h2 := detOn_ne V Φ _ (mulVecLin_mem_inertiaInvariants_ker_monodromy V Φ)
    have q0 := q_ne x
    refine ⟨(-1) ^ (d₁ - d₂) * (LocalCorrespondence.detOn (V.ρ Φ) V.inv / LocalCorrespondence.detOn (V.ρ Φ) V.inertiaInvariantsKerMonodromy), ?_, fun s => ?_⟩
    · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (div_ne_zero h1 h2)
    rw [detOn_smul _ _ _ (inv_stable V Φ), detOn_smul _ _ _ (mulVecLin_mem_inertiaInvariants_ker_monodromy V Φ)]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
    rw [← hd₁, ← hd₂, he]
    have hq : (x.q : ℂ) ^ (-s) ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, q0]
    have ht : (x.q : ℂ) ^ (-(((d₂ + e : ℕ) - d₂ : ℂ) * s)) = ((x.q : ℂ) ^ (-s)) ^ e := by
      rw [← Complex.cpow_nat_mul]
      congr 1
      push_cast
      ring
    rw [ht, Nat.add_sub_cancel_left, pow_add, neg_pow ((x.q : ℂ) ^ (-s)) e, neg_pow ((x.q : ℂ) ^ (-s)) d₂]
    have hm : ((-1 : ℂ)) ^ d₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp

theorem inertiaThroughFiniteExtension_holds : InertiaThroughFiniteExtension := by
  intro x n V
  have hn : {w | V.ρ w = 1} ∈ 𝓝 (1 : x.W) := V.smooth.mem_nhds (by simp)
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hn
  obtain ⟨t, ht, hsub⟩ := hn
  have ht' : t ∈ 𝓝 ((1 : x.Kb ≃ₐ[x.K] x.Kb), (1 : Multiplicative ℤ)) := ht
  rw [nhds_prod_eq] at ht'
  obtain ⟨t1, h1, t2, h2, hs⟩ := Filter.mem_prod_iff.1 ht'
  obtain ⟨E, hE, hf⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h1
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  have : Normal x.K (IntermediateField.normalClosure x.K E x.Kb) := normalClosure.normal x.K E x.Kb
  refine ⟨IntermediateField.normalClosure x.K E x.Kb, normalClosure.is_finiteDimensional x.K E x.Kb,
    IsGalois.mk, fun w hw hz => ?_⟩
  refine hsub (hs ⟨hf ?_, ?_⟩)
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz' => hz z (E.le_normalClosure hz')
  · have : w.1.2 = 1 := hw
    rw [this]
    exact mem_of_mem_nhds h2

theorem kLev : AdditiveCharacterLevelComparison := by
  intro x M ψ hc h1
  have G : WeilDeligneTheory.GoodPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) := by
    refine ⟨?_, fun e => h1 (AddChar.ext _ _ fun a => ?_)⟩
    · exact hc.comp M.tp.cont
    · have := DFunLike.congr_fun e (M.c.symm a)
      simpa [AutomorphicRepresentationsGL.Ld.pψ] using this
  have hq : ∀ (y : M.pt.K) (d : ℤ), ‖y‖ ≤ (x.q : ℝ) ^ d ↔ Valued.v y ≤ WithZero.exp d := fun y d => by
    have := LocalCoefficients.Loc.k y d
    rw [M.tp.q] at this
    exact this
  have key : ∀ d : ℤ, (∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → ψ a = 1) ↔ d ≤ WeilDeligneTheory.nPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) := by
    intro d
    rw [← WeilDeligneTheory.psi'.additiveCharacterLevel M.pt _ G d]
    constructor
    · intro h y hy
      exact h (M.c y) (by rw [M.tp.nrm]; exact (hq y d).2 hy)
    · intro h a ha
      have := h (M.c.symm a) ((hq _ d).1 (by rw [M.tp.symm.nrm]; exact ha))
      simpa [AutomorphicRepresentationsGL.Ld.pψ] using this
  have hg : IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → ψ a = 1} (WeilDeligneTheory.nPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ)) :=
    ⟨(key _).2 le_rfl, fun d hd => (key d).1 hd⟩
  have hl : level ψ = WeilDeligneTheory.nPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) := hg.csSup_eq
  rw [hl]
  exact ⟨hg, rfl⟩
end WeilDeligneDictionary
