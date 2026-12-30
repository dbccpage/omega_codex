import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_s3
open LocalCorrespondence LocalCorrespondence.LF

section LinearAlgebra₂
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem finrank_biSup_of_indep {ι : Type*} (N : ι → Submodule ℂ V) (hN : iSupIndep N) (s : Finset ι) :
    Module.finrank ℂ (⨆ i ∈ s, N i : Submodule ℂ V) = ∑ i ∈ s, Module.finrank ℂ (N i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, Finset.iSup_insert]
    have hd : Disjoint (N a) (⨆ i ∈ s, N i) :=
      (hN a).mono_right (iSup₂_le fun i hi => le_iSup₂_of_le (f := fun j (_ : j ≠ a) => N j) i
        (fun h : i = a => ha (h ▸ hi)) le_rfl)
    have := Submodule.finrank_sup_add_finrank_inf_eq (N a) (⨆ i ∈ s, N i)
    rw [hd.eq_bot, finrank_bot, add_zero] at this
    exact this

theorem trace_scalar {ι : Type*} [DecidableEq ι] (N : ι → Submodule ℂ V) (h : DirectSum.IsInternal N)
    (hN : {i | N i ≠ ⊥}.Finite) (f : V →ₗ[ℂ] V) (a : ι → ℂ) (hf : ∀ i, ∀ v ∈ N i, f v = a i • v) :
    LinearMap.trace ℂ V f = ∑ i ∈ hN.toFinset, a i * Module.finrank ℂ (N i) := by
  have hm : ∀ i, Set.MapsTo f (N i) (N i) := fun i v hv => by rw [hf i v hv]; exact (N i).smul_mem _ hv
  rw [LinearMap.trace_eq_sum_trace_restrict' h hN hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : f.restrict (hm i) = a i • LinearMap.id := by
    ext v; exact hf i v.1 v.2
  rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]

end LinearAlgebra₂

theorem rho_zpow_eig {G : Type*} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (g : G)
    (v : Fin n → ℂ) (c : ℂˣ) (hv : ρ g *ᵥ v = (c : ℂ) • v) (d : ℤ) : ρ (g ^ d) *ᵥ v = ((c ^ d : ℂˣ) : ℂ) • v := by
  have hpos : ∀ k : ℕ, ρ (g ^ k) *ᵥ v = ((c : ℂ) ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  rcases d with k | k
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hpos k
  · have hk := hpos (k + 1)
    have hi : ρ (g ^ (k + 1))⁻¹ * ρ (g ^ (k + 1)) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have e : ρ (g ^ (k + 1))⁻¹ *ᵥ v = ((c : ℂ) ^ (k + 1))⁻¹ • v := by
      have h1 := congrArg (fun M => M *ᵥ v) hi
      simp only [← Matrix.mulVec_mulVec, hk, Matrix.mulVec_smul, Matrix.one_mulVec] at h1
      have hc : ((c : ℂ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ c.ne_zero
      calc ρ (g ^ (k + 1))⁻¹ *ᵥ v = ((c : ℂ) ^ (k + 1))⁻¹ • (((c : ℂ) ^ (k + 1)) • ρ (g ^ (k + 1))⁻¹ *ᵥ v) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = ((c : ℂ) ^ (k + 1))⁻¹ • v := by rw [h1]
    rw [zpow_negSucc, e]
    simp [zpow_negSucc]

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

def muL (c : ℂˣ) : x.W →* ℂˣ where
  toFun w := c ^ deg w
  map_one' := by simp [deg]
  map_mul' a b := by simp [deg, zpow_add]

theorem isOpen_unramified_character_kernel (c : ℂˣ) : IsOpen {w : x.W | muL c w = 1} := by
  have hc : Continuous (fun w : x.W => deg w) := by unfold deg; fun_prop
  exact (isOpen_discrete {d : ℤ | c ^ d = 1}).preimage hc

theorem deg_mul' (a b : x.W) : deg (a * b) = deg a + deg b := by simp [deg]
theorem deg_inv' (a : x.W) : deg a⁻¹ = -deg a := by simp [deg]
theorem deg_zpow (a : x.W) (d : ℤ) : deg (a ^ d) = d * deg a := by simp [deg]

theorem rho_fix_of_inv (T : WD x n) (hT : T.inv = ⊤) (u : x.W) (hu : deg u = 0) (v : Fin n → ℂ) :
    T.ρ u *ᵥ v = v := by
  have hv : v ∈ T.inv := by rw [hT]; trivial
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at hv
  have := hv u hu
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
  exact this

theorem rho_eig_all (T : WD x n) (hT : T.inv = ⊤) (Φ : x.W) (hΦ : deg Φ = 1) (c : ℂˣ) (v : Fin n → ℂ)
    (hv : T.ρ Φ *ᵥ v = (c : ℂ) • v) (w : x.W) : T.ρ w *ᵥ v = ((muL c w : ℂˣ) : ℂ) • v := by
  set d := deg w
  have hw : w = Φ ^ d * ((Φ ^ d)⁻¹ * w) := by group
  have hu : deg ((Φ ^ d)⁻¹ * w) = 0 := by rw [deg_mul', deg_inv', deg_zpow, hΦ]; simp [d]
  have hρ : T.ρ w = T.ρ (Φ ^ d) * T.ρ ((Φ ^ d)⁻¹ * w) := by rw [← map_mul, ← hw]
  rw [hρ, ← Matrix.mulVec_mulVec, rho_fix_of_inv T hT _ hu, rho_zpow_eig T.ρ Φ v c hv d]
  rfl

def CommonEigenspace₂ (S : WD x n) (μ : x.W →* ℂˣ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, LinearMap.ker (S.ρ w - ((μ w : ℂˣ) : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin

theorem mem_commonEigenspace₂ {S : WD x n} {μ : x.W →* ℂˣ} {v : Fin n → ℂ} : v ∈ CommonEigenspace₂ S μ ↔ ∀ w, S.ρ w *ᵥ v = ((μ w : ℂˣ) : ℂ) • v := by
  simp only [CommonEigenspace₂, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    sub_eq_zero]
  simp [Matrix.smul_mulVec]

theorem mult_eq (S : WD x n) (μ : x.W →* ℂˣ) : ArtinGalois.Par.mult S μ = Module.finrank ℂ (CommonEigenspace₂ S μ) := rfl

theorem VV_eq_frobenius_eigenspace (T : WD x n) (hT : T.inv = ⊤) (Φ : x.W) (hΦ : deg Φ = 1) (c : ℂˣ) :
    CommonEigenspace₂ T (muL c) = Module.End.eigenspace (T.ρ Φ).mulVecLin (c : ℂ) := by
  ext v
  rw [mem_commonEigenspace₂, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  constructor
  · intro h
    have := h Φ
    rw [this]; show ((c ^ deg Φ : ℂˣ) : ℂ) • v = _; rw [hΦ, zpow_one]
  · intro h w
    exact rho_eig_all T hT Φ hΦ c v h w

theorem commonEigenspace_le_eigenspace (S : WD x n) (Φ : x.W) (hΦ : deg Φ = 1) (c : ℂˣ) :
    CommonEigenspace₂ S (muL c) ≤ Module.End.eigenspace (S.ρ Φ).mulVecLin (c : ℂ) := by
  intro v hv
  rw [mem_commonEigenspace₂] at hv
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, hv Φ]
  show ((c ^ deg Φ : ℂˣ) : ℂ) • v = _; rw [hΦ, zpow_one]

theorem eig_units_top (T : WD x n) (Φ : x.W) :
    ⨆ c : ℂˣ, Module.End.eigenspace (T.ρ Φ).mulVecLin (c : ℂ) = ⊤ := by
  have h := (T.ss Φ).iSup_eigenspace_eq_top
  have h0 : Module.End.eigenspace (T.ρ Φ).mulVecLin 0 = ⊥ := by
    rw [Module.End.eigenspace_zero, LinearMap.ker_eq_bot']
    intro v hv
    have hi : T.ρ Φ⁻¹ * T.ρ Φ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have := congrArg (fun M => M *ᵥ v) hi
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at this
    rw [Matrix.mulVecLin_apply] at hv
    rw [hv, Matrix.mulVec_zero] at this
    exact this.symm
  refine eq_top_iff.2 (h ▸ iSup_le fun μ => ?_)
  by_cases hμ : μ = 0
  · rw [hμ, h0]; exact bot_le
  · exact le_iSup_of_le (Units.mk0 μ hμ) le_rfl

theorem indep_units (f : Module.End ℂ (Fin n → ℂ)) :
    iSupIndep (fun c : ℂˣ => Module.End.eigenspace f (c : ℂ)) :=
  iSupIndep.comp (Module.End.eigenspaces_iSupIndep f) Units.val_injective

theorem unr_of_mult (h21 : ArtinGalois.E.SmallIsoOfTraceEq) (S T : WD x n) (hT : T.Unr) (Φ : x.W) (hΦ : deg Φ = 1)
    (hSs : ArtinGalois.Par.SmallF S) (hTs : ArtinGalois.Par.SmallF T)
    (hm : ∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1} → ArtinGalois.Par.mult T μ = ArtinGalois.Par.mult S μ) : S.Unr := by
  set E : ℂˣ → Submodule ℂ (Fin n → ℂ) := fun c => Module.End.eigenspace (T.ρ Φ).mulVecLin (c : ℂ)
  set VS : ℂˣ → Submodule ℂ (Fin n → ℂ) := fun c => CommonEigenspace₂ S (muL c)
  have hVT : ∀ c, CommonEigenspace₂ T (muL c) = E c := fun c => VV_eq_frobenius_eigenspace T hT.2 Φ hΦ c
  have hfr : ∀ c, Module.finrank ℂ (VS c) = Module.finrank ℂ (E c) := fun c => by
    have := hm (muL c) (isOpen_unramified_character_kernel c)
    rw [mult_eq, mult_eq, hVT] at this
    exact this.symm
  have indE : iSupIndep E := indep_units _
  have indS : iSupIndep VS := (indep_units (S.ρ Φ).mulVecLin).mono fun c => commonEigenspace_le_eigenspace S Φ hΦ c
  have hfinE := Submodule.finite_ne_bot_of_iSupIndep indE
  have hsupp : {c | VS c ≠ ⊥} = {c | E c ≠ ⊥} := by
    ext c
    simp only [Set.mem_ofPred_eq, Ne, ← Submodule.finrank_eq_zero, hfr]
  have hfinS : {c | VS c ≠ ⊥}.Finite := hsupp ▸ hfinE
  set s := hfinE.toFinset
  have hEtop : ⨆ c ∈ s, E c = ⊤ := by
    refine eq_top_iff.2 ((eig_units_top T Φ).symm.le.trans (iSup_le fun c => ?_))
    show E c ≤ _
    by_cases hc : E c = ⊥
    · rw [hc]; exact bot_le
    · exact le_biSup E (hfinE.mem_toFinset.2 hc)
  have hn : ∑ c ∈ s, Module.finrank ℂ (E c) = n := by
    rw [← finrank_biSup_of_indep E indE s, hEtop, finrank_top, Module.finrank_fin_fun]
  have hStop : ⨆ c ∈ s, VS c = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_biSup_of_indep VS indS s, Module.finrank_fin_fun]
    exact (Finset.sum_congr rfl fun c _ => hfr c).trans hn
  have hStop' : ⨆ c, VS c = ⊤ := eq_top_iff.2 (hStop ▸ iSup₂_le fun c _ => le_iSup VS c)
  have hEtop' : ⨆ c, E c = ⊤ := eig_units_top T Φ
  have hinv : S.inv = ⊤ := by
    refine eq_top_iff.2 ?_
    intro v _
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    have hker : ⨆ c ∈ s, VS c ≤ LinearMap.ker (S.ρ u - 1).mulVecLin := by
      refine iSup₂_le fun c _ y hy => ?_
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
        (mem_commonEigenspace₂.1 hy) u]
      show ((c ^ deg u : ℂˣ) : ℂ) • y = y
      rw [hu, zpow_zero, Units.val_one, one_smul]
    have := hker (hStop ▸ Submodule.mem_top : v ∈ ⨆ c ∈ s, VS c)
    exact this
  have hintS : DirectSum.IsInternal VS := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top indS hStop'
  have hintE : DirectSum.IsInternal E := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top indE hEtop'
  have htr : S.tr = T.tr := by
    funext w
    have e1 : S.tr w = LinearMap.trace ℂ _ (S.ρ w).mulVecLin := (Matrix.trace_toLin'_eq (S.ρ w)).symm
    have e2 : T.tr w = LinearMap.trace ℂ _ (T.ρ w).mulVecLin := (Matrix.trace_toLin'_eq (T.ρ w)).symm
    rw [e1, e2, trace_scalar VS hintS hfinS _ (fun c => ((muL c w : ℂˣ) : ℂ))
        (fun c v hv => by rw [Matrix.mulVecLin_apply]; exact (mem_commonEigenspace₂.1 hv) w),
      trace_scalar E hintE hfinE _ (fun c => ((muL c w : ℂˣ) : ℂ))
        (fun c v hv => by
          rw [Matrix.mulVecLin_apply]
          exact (mem_commonEigenspace₂.1 ((hVT c).symm ▸ hv : v ∈ CommonEigenspace₂ T (muL c))) w)]
    have hset : hfinS.toFinset = hfinE.toFinset := by
      ext c; simp only [Set.Finite.mem_toFinset]; rw [hsupp]
    rw [hset]
    exact Finset.sum_congr rfl fun c _ => by rw [hfr c]
  obtain ⟨X, hX, -⟩ := h21 x n S T hSs hTs htr
  have hN : S.N = 0 := by
    rw [hT.1, Matrix.zero_mul] at hX
    have := congrArg (fun M => X⁻¹.val * M) hX
    simp only [Matrix.mul_zero, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
    exact this.symm
  exact ⟨hN, hinv⟩

end wd
end ArtinGaloisProofs.e_s3
