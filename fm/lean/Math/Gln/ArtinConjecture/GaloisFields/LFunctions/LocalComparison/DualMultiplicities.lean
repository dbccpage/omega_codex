import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Conductors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e22
variable {x : LF} {n : ℕ}

theorem nrm_add (z z' : ℂ) (w : x.W) : nrm z w * nrm z' w = nrm (z + z') w := by
  unfold nrm
  rw [← Complex.cpow_add _ _ (LocalFieldBasicFacts.q_ne x), mul_add]

def HasInvariantComplements (ρ : x.W →* Mat n) : Prop := ∀ U : Submodule ℂ (Fin n → ℂ), (∀ w, ∀ u ∈ U, ρ w *ᵥ u ∈ U) →
  ∃ U', (∀ w, ∀ u ∈ U', ρ w *ᵥ u ∈ U') ∧ IsCompl U U'

theorem cp (V : WD x n) : HasInvariantComplements V.ρ := by
  intro U hU
  obtain ⟨M⟩ := Fin0.modelNonempty_holds x
  have hf := (((WeilDeligneDictionary.flat x M).2 n).1 V).1
  obtain ⟨U', h1, h2⟩ := WeilDeligneTheory.P.complemented_of_frobeniusSemisimple hf U (fun g u hu => hU (M.θ.symm g) u hu)
  refine ⟨U', fun w u hu => ?_, h2⟩
  have := h1 (M.θ w) u hu
  simpa [LocalCorrespondence.LocalFieldModel.fl] using this

def E (ρ : x.W →* Mat n) (μ : x.W → ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, LinearMap.ker (ρ w - μ w • (1 : Mat n)).mulVecLin
def TransposeEigenspace (ρ : x.W →* Mat n) (μ : x.W → ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, LinearMap.ker ((ρ w)ᵀ - μ w • (1 : Mat n)).mulVecLin

theorem mem_E {ρ : x.W →* Mat n} {μ : x.W → ℂ} {v : Fin n → ℂ} : v ∈ E ρ μ ↔ ∀ w, ρ w *ᵥ v = μ w • v := by
  simp [E, Submodule.mem_iInf, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]

theorem mem_transposeEigenspace_iff {ρ : x.W →* Mat n} {μ : x.W → ℂ} {v : Fin n → ℂ} : v ∈ TransposeEigenspace ρ μ ↔ ∀ w, (ρ w)ᵀ *ᵥ v = μ w • v := by
  simp [TransposeEigenspace, Submodule.mem_iInf, sub_eq_zero, Matrix.mulVec_transpose]

theorem dot_tr (A : Mat n) (f u : Fin n → ℂ) : (Aᵀ *ᵥ f) ⬝ᵥ u = f ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

theorem mem_transposeEigenspace_of_dotProduct {ρ : x.W →* Mat n} {μ : x.W → ℂ} {f : Fin n → ℂ}
    (h : ∀ w u, f ⬝ᵥ (ρ w *ᵥ u) = μ w * (f ⬝ᵥ u)) : f ∈ TransposeEigenspace ρ μ :=
  mem_transposeEigenspace_iff.2 fun w => dotProduct_eq _ _ fun u => by rw [dot_tr, h, smul_dotProduct, smul_eq_mul]

theorem dotProduct_mulVec_of_mem_transposeEigenspace {ρ : x.W →* Mat n} {μ : x.W → ℂ} {f : Fin n → ℂ} (hf : f ∈ TransposeEigenspace ρ μ) (w : x.W) (u : Fin n → ℂ) :
    f ⬝ᵥ (ρ w *ᵥ u) = μ w * (f ⬝ᵥ u) := by
  rw [← dot_tr, mem_transposeEigenspace_iff.1 hf w, smul_dotProduct, smul_eq_mul]

theorem eq_zero_of_dotProduct_eigenspace {ρ : x.W →* Mat n} {μ : x.W → ℂ} (hc : HasInvariantComplements ρ) {f : Fin n → ℂ} (hf : f ∈ TransposeEigenspace ρ μ)
    (h : ∀ v ∈ E ρ μ, f ⬝ᵥ v = 0) : f = 0 := by
  let K : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {u | f ⬝ᵥ u = 0}
      add_mem' := fun {a b} ha hb => by simp_all [dotProduct_add]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by simp_all [dotProduct_smul] }
  obtain ⟨C, hC, hK⟩ := hc K (fun w u hu => by
    show f ⬝ᵥ _ = 0
    rw [dotProduct_mulVec_of_mem_transposeEigenspace hf, show f ⬝ᵥ u = 0 from hu, mul_zero])
  refine dotProduct_eq_zero _ fun u => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hK.sup_eq_top.ge (Submodule.mem_top (x := u)))
  rw [dotProduct_add, show f ⬝ᵥ a = 0 from ha, zero_add]
  refine h b (mem_E.2 fun w => sub_eq_zero.1 ?_)
  refine Submodule.disjoint_def.1 hK.disjoint _ ?_ (C.sub_mem (hC w b hb) (C.smul_mem _ hb))
  show f ⬝ᵥ _ = 0
  rw [dotProduct_sub, dotProduct_mulVec_of_mem_transposeEigenspace hf, dotProduct_smul, smul_eq_mul, sub_self]

theorem eq_zero_of_transposeEigenspace_dotProduct {ρ : x.W →* Mat n} {μ : x.W → ℂ} (hc : HasInvariantComplements ρ) {v : Fin n → ℂ} (hv : v ∈ E ρ μ)
    (h : ∀ f ∈ TransposeEigenspace ρ μ, f ⬝ᵥ v = 0) : v = 0 := by
  by_contra h0
  obtain ⟨C, hC, hK⟩ := hc (ℂ ∙ v) (fun w u hu => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [Matrix.mulVec_smul, mem_E.1 hv w]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
  let e := (LinearEquiv.toSpanNonzeroSingleton ℂ (Fin n → ℂ) v h0).symm
  let φ : (Fin n → ℂ) →ₗ[ℂ] ℂ := e.toLinearMap ∘ₗ Submodule.linearProjOfIsCompl _ _ hK
  let f : Fin n → ℂ := fun i => φ (Pi.single i 1)
  have hφ : ∀ u, f ⬝ᵥ u = φ u := fun u => by
    conv_rhs => rw [pi_eq_sum_univ' u, map_sum]
    simp [dotProduct, f, mul_comm]
  have hv1 : φ v = 1 := by
    have : Submodule.linearProjOfIsCompl _ _ hK v = ⟨v, Submodule.mem_span_singleton_self v⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hK ⟨v, Submodule.mem_span_singleton_self v⟩
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, this]
    exact (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (by simp))
  have hb : ∀ b ∈ C, φ b = 0 := fun b hb => by
    simp only [φ, LinearMap.coe_comp, Function.comp_apply]
    rw [show Submodule.linearProjOfIsCompl _ _ hK b = 0 from (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hK).2 hb, map_zero]
  have hf : f ∈ TransposeEigenspace ρ μ := mem_transposeEigenspace_of_dotProduct fun w u => by
    rw [hφ, hφ]
    obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 (hK.sup_eq_top.ge (Submodule.mem_top (x := u)))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, mem_E.1 hv w, map_add, map_add, hb _ hb', hb _ (hC w b hb'),
      map_smul, map_smul, map_smul, hv1]
    simp [mul_comm]
  have := h f hf
  rw [hφ, hv1] at this
  exact one_ne_zero this

def dd {n : ℕ} (A B : Submodule ℂ (Fin n → ℂ)) : A →ₗ[ℂ] Module.Dual ℂ B :=
  LinearMap.mk₂ ℂ (fun a b => (a : Fin n → ℂ) ⬝ᵥ (b : Fin n → ℂ)) (fun _ _ _ => by simp [add_dotProduct])
    (fun _ _ _ => by simp [smul_dotProduct]) (fun _ _ _ => by simp [dotProduct_add])
    (fun _ _ _ => by simp [dotProduct_smul])

theorem dotProduct_eigenspace_injective {ρ : x.W →* Mat n} {μ : x.W → ℂ} (hc : HasInvariantComplements ρ) : Function.Injective (dd (TransposeEigenspace ρ μ) (E ρ μ)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext ?_
  exact eq_zero_of_dotProduct_eigenspace hc f.2 fun v hv => LinearMap.congr_fun hf ⟨v, hv⟩

theorem surjective_dd {ρ : x.W →* Mat n} {μ : x.W → ℂ} (hc : HasInvariantComplements ρ) : Function.Surjective (dd (TransposeEigenspace ρ μ) (E ρ μ)) := by
  have h1 : Function.Injective (dd (E ρ μ) (TransposeEigenspace ρ μ)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    exact eq_zero_of_transposeEigenspace_dotProduct hc v.2 fun f hf => (dotProduct_comm _ _).trans (LinearMap.congr_fun hv ⟨f, hf⟩)
  have a := LinearMap.finrank_le_finrank_of_injective h1
  have b := LinearMap.finrank_le_finrank_of_injective (dotProduct_eigenspace_injective (μ := μ) hc)
  rw [Subspace.dual_finrank_eq] at a b
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 (dotProduct_eigenspace_injective hc)
  rw [Subspace.dual_finrank_eq]
  omega

def kN (V : WD x n) (μ : x.W → ℂ) : ℕ := finrank ℂ ↥(E V.ρ μ ⊓ LinearMap.ker V.N.mulVecLin)
def mu (V : WD x n) (μ : x.W → ℂ) : ℕ := finrank ℂ ↥(E V.ρ μ)

theorem rel_v (V : WD x n) (w : x.W) (u : Fin n → ℂ) : V.ρ w *ᵥ (V.N *ᵥ u) = nrm 1 w • (V.N *ᵥ (V.ρ w *ᵥ u)) := by
  rw [Matrix.mulVec_mulVec, V.rel, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]

theorem dual_k {V U : WD x n} (h : V.IsDual U) (μ ν μ' : x.W → ℂ) (hμ : ∀ w, ν w * μ w = 1)
    (hm : ∀ w, μ' w * nrm 1 w = μ w) : kN U ν + mu V μ' = mu V μ + kN V μ' := by
  obtain ⟨B, hN, hB⟩ := h
  have hc := cp V
  let Im : Submodule ℂ (Fin n → ℂ) := (E V.ρ μ').map V.N.mulVecLin
  have hI : Im ≤ E V.ρ μ := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_E.2 fun w => ?_
    rw [Matrix.mulVecLin_apply, rel_v, mem_E.1 hu w, Matrix.mulVec_smul, smul_smul, mul_comm, hm]
  let R := dd (TransposeEigenspace V.ρ μ) Im
  have hRs : Function.Surjective R := fun g => by
    obtain ⟨g', hg'⟩ := LinearMap.exists_extend (g.comp (Submodule.inclusion le_rfl : Im →ₗ[ℂ] Im))
    obtain ⟨f, hf⟩ := surjective_dd hc (g'.domRestrict (E V.ρ μ))
    refine ⟨f, LinearMap.ext fun b => ?_⟩
    exact (LinearMap.congr_fun hf ⟨b, hI b.2⟩).trans (LinearMap.congr_fun hg' b)
  have hk : (LinearMap.ker R).map (TransposeEigenspace V.ρ μ).subtype = TransposeEigenspace V.ρ μ ⊓ LinearMap.ker V.Nᵀ.mulVecLin := by
    ext f
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f.2, eq_zero_of_dotProduct_eigenspace (μ := μ') hc (mem_transposeEigenspace_of_dotProduct fun w u => ?_) fun v hv => ?_⟩
      · rw [Matrix.mulVecLin_apply, dot_tr, dot_tr]
        have e := dotProduct_mulVec_of_mem_transposeEigenspace f.2 w (V.N *ᵥ u)
        rw [rel_v, dotProduct_smul, smul_eq_mul, ← hm w] at e
        refine mul_left_cancel₀ (LocalFieldBasicFacts.nrm_ne (1 : ℂ) w) (e.trans ?_)
        simp only [Submodule.subtype_apply]
        ring
      · rw [Matrix.mulVecLin_apply, dot_tr]
        exact LinearMap.congr_fun (LinearMap.mem_ker.1 hf) ⟨_, v, hv, rfl⟩
    · rintro ⟨hf, hf'⟩
      refine ⟨⟨f, hf⟩, LinearMap.mem_ker.2 (LinearMap.ext fun b => ?_), rfl⟩
      obtain ⟨u, -, hu⟩ := b.2
      show f ⬝ᵥ (b : Fin n → ℂ) = 0
      rw [← hu, Matrix.mulVecLin_apply, ← dot_tr, ← Matrix.mulVecLin_apply, LinearMap.mem_ker.1 hf', zero_dotProduct]
  have hBi : Function.Injective B.val.mulVecLin := Matrix.mulVec_injective_of_isUnit B.isUnit
  have hBU : (E U.ρ ν ⊓ LinearMap.ker U.N.mulVecLin).map B.val.mulVecLin =
      TransposeEigenspace V.ρ μ ⊓ LinearMap.ker V.Nᵀ.mulVecLin := by
    ext f
    constructor
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
      refine ⟨mem_transposeEigenspace_iff.2 fun w => ?_, ?_⟩
      · have e := congrArg (fun A => A *ᵥ v) (hB w)
        simp only [← Matrix.mulVec_mulVec, mem_E.1 hv w, Matrix.mulVec_smul] at e
        simp only [Matrix.mulVecLin_apply]
        calc _ = (μ w * ν w) • ((V.ρ w)ᵀ *ᵥ (B.val *ᵥ v)) := by rw [mul_comm, hμ, one_smul]
          _ = _ := by rw [← smul_smul, e]
      · show V.Nᵀ *ᵥ (B.val *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, hN, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, show U.N *ᵥ v = 0 from hv',
          Matrix.mulVec_zero, neg_zero]
    · rintro ⟨hf, hf'⟩
      obtain ⟨v, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 B.isUnit f
      refine ⟨v, ⟨mem_E.2 fun w => hBi ?_, hBi ?_⟩, rfl⟩
      · have a : (V.ρ w)ᵀ *ᵥ (B.val *ᵥ (U.ρ w *ᵥ v)) = B.val *ᵥ v := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB]
        have b : (V.ρ w)ᵀ *ᵥ (B.val *ᵥ (ν w • v)) = B.val *ᵥ v := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, mem_transposeEigenspace_iff.1 hf w, smul_smul, hμ, one_smul]
        have hi : Function.Injective (V.ρ w)ᵀ.mulVec := Matrix.mulVec_injective_of_isUnit
          ((Matrix.isUnit_transpose _).2 ((Group.isUnit w).map V.ρ))
        exact hi (a.trans b.symm)
      · show B.val *ᵥ (U.N *ᵥ v) = B.val *ᵥ 0
        have e := congrArg (fun A => A *ᵥ v) hN
        simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec] at e
        rw [show V.Nᵀ *ᵥ (B.val *ᵥ v) = 0 from hf'] at e
        rw [Matrix.mulVec_zero]
        exact neg_eq_zero.1 e.symm
  have e1 : kN U ν = finrank ℂ (LinearMap.ker R) := by
    rw [(Submodule.equivMapOfInjective (TransposeEigenspace V.ρ μ).subtype Subtype.val_injective _).finrank_eq, hk, ← hBU,
      ← (Submodule.equivMapOfInjective _ hBi _).finrank_eq]
    rfl
  have e2 := LinearMap.finrank_range_add_finrank_ker R
  rw [LinearMap.range_eq_top.2 hRs, finrank_top, Subspace.dual_finrank_eq] at e2
  have e3 : finrank ℂ (TransposeEigenspace V.ρ μ) = mu V μ := by
    rw [(LinearEquiv.ofBijective _ ⟨dotProduct_eigenspace_injective hc, surjective_dd hc⟩).finrank_eq, Subspace.dual_finrank_eq]; rfl
  have e4 := LinearMap.finrank_range_add_finrank_ker (V.N.mulVecLin.domRestrict (E V.ρ μ'))
  have e5 : finrank ℂ (LinearMap.ker (V.N.mulVecLin.domRestrict (E V.ρ μ'))) = kN V μ' := by
    rw [(Submodule.equivMapOfInjective (E V.ρ μ').subtype Subtype.val_injective _).finrank_eq]
    unfold kN
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  rw [LinearMap.range_domRestrict, e5] at e4
  have e6 : finrank ℂ Im = finrank ℂ ((E V.ρ μ').map V.N.mulVecLin) := rfl
  unfold mu at *
  omega

end ArtinGaloisProofs.e_e22
end
