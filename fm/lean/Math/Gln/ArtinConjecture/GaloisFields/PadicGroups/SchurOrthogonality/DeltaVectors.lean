import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.KirillovFunctions
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

def IsKirillovDeltaVector {σ : LocalCorrespondence.Irr x (m + 1)} (ψ : AddChar x.K Circle) (Λ : σ.V →ₗ[ℂ] ℂ) (l : ℕ) (e : σ.V) : Prop :=
  (∀ v k, UniT v → k ∈ CongruenceSubgroupFamily x m l → kf Λ e (v * k) = (ψ (supA v.val) : ℂ)) ∧
  ∀ h, kf Λ e h ≠ 0 → ∃ v k, UniT v ∧ k ∈ CongruenceSubgroupFamily x m l ∧ h = v * k

theorem psi_ne (ψ : AddChar x.K Circle) (a : x.K) : (ψ a : ℂ) ≠ 0 := Circle.coe_ne_zero _

theorem psi_wd {ψ : AddChar x.K Circle} {l : ℕ} (hl : ∀ j ∈ CongruenceSubgroupFamily x m l, UniT j → ψ (supA j.val) = 1)
    {v v' h : x.G m} (hv : UniT v) (hv' : UniT v') (h1 : v⁻¹ * h ∈ CongruenceSubgroupFamily x m l) (h2 : v'⁻¹ * h ∈ CongruenceSubgroupFamily x m l) :
    ψ (supA v.val) = ψ (supA v'.val) := by
  have hj : v'⁻¹ * v ∈ CongruenceSubgroupFamily x m l := by
    have e : v'⁻¹ * v = (v'⁻¹ * h) * (v⁻¹ * h)⁻¹ := by group
    rw [e]; exact mul_mem h2 (inv_mem h1)
  have := hl _ hj (hv'.inv.mul hv)
  rw [superdiagonalSum_mul hv'.inv hv, superdiagonalSum_inv hv', AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv] at this
  exact (inv_mul_eq_one.1 this).symm

theorem exists_isKirillovDeltaVector (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} (hg : σ.Generic) {Λ : σ.V →ₗ[ℂ] ℂ}
    (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ Λ) (h0 : Λ ≠ 0) {l : ℕ}
    (hl : ∀ j ∈ CongruenceSubgroupFamily x m l, UniT j → D.ψ (supA j.val) = 1) : ∃ e, IsKirillovDeltaVector D.ψ Λ l e := by
  classical
  let P : x.G m → Prop := fun h => ∃ v, UniT v ∧ v⁻¹ * h ∈ CongruenceSubgroupFamily x m l
  let f : x.G m → ℂ := fun h => if hh : P h then (D.ψ (supA hh.choose.val) : ℂ) else 0
  have fv : ∀ v k, UniT v → k ∈ CongruenceSubgroupFamily x m l → f (v * k) = D.ψ (supA v.val) := by
    intro v k hv hk
    have hk' : v⁻¹ * (v * k) ∈ CongruenceSubgroupFamily x m l := by rwa [inv_mul_cancel_left]
    have hP : P (v * k) := ⟨v, hv, hk'⟩
    simp only [f, dif_pos hP]
    have := hP.choose_spec
    exact congrArg _ (psi_wd hl this.1 hv this.2 hk')
  have f0 : ∀ h, ¬ P h → f h = 0 := fun h hh => by simp only [f, dif_neg hh]
  have fh : ∀ v h, UniT v → v⁻¹ * h ∈ CongruenceSubgroupFamily x m l → f h = D.ψ (supA v.val) := fun v h hv hk => by
    have := fv v _ hv hk
    rwa [mul_inv_cancel_left] at this
  obtain ⟨e, he⟩ := kf_surj D hg hΛ h0 f
    (fun u h hu => by
      by_cases hP : P h
      · obtain ⟨v, hv, hk⟩ := hP
        have hk' : (u * v)⁻¹ * (u * h) ∈ CongruenceSubgroupFamily x m l := by
          rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        rw [fh _ _ (hu.mul hv) hk', fh _ _ hv hk, superdiagonalSum_mul hu hv, AddChar.map_add_eq_mul, Circle.coe_mul]
      · have hP' : ¬ P (u * h) := fun ⟨w, hw, hk⟩ => hP ⟨u⁻¹ * w, hu.inv.mul hw, by
          have e : (u⁻¹ * w)⁻¹ * h = w⁻¹ * (u * h) := by group
          rw [e]; exact hk⟩
        rw [f0 _ hP, f0 _ hP', mul_zero])
    l (fun h k hk => by
      by_cases hP : P h
      · obtain ⟨v, hv, hh⟩ := hP
        have hk' : v⁻¹ * (h * k) ∈ CongruenceSubgroupFamily x m l := by rw [← mul_assoc]; exact mul_mem hh hk
        rw [fh _ _ hv hk', fh _ _ hv hh]
      · have hP' : ¬ P (h * k) := fun ⟨w, hw, hk'⟩ => hP ⟨w, hw, by
          have := mul_mem hk' (inv_mem hk)
          rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at this⟩
        rw [f0 _ hP, f0 _ hP'])
    {1} (CongruenceSubgroupFamily x m l) (principalCongruenceSubgroupGL_compact l) (fun h hh => by
      have hP : P h := by
        by_contra c
        exact hh (f0 h c)
      obtain ⟨v, hv, hk⟩ := hP
      exact ⟨1, Finset.mem_singleton_self _, v, v⁻¹ * h, hv, hk, by group⟩)
  refine ⟨e, fun v k hv hk => (he _).trans (fv v k hv hk), fun h hh => ?_⟩
  rw [he] at hh
  have hP : P h := by
    by_contra c
    exact hh (f0 h c)
  obtain ⟨v, hv, hk⟩ := hP
  exact ⟨v, v⁻¹ * h, hv, hk, by group⟩

theorem unipotent_apply_deltaVector_eq_smul (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ Λ) (h0 : Λ ≠ 0)
    {l : ℕ} {e : σ.V} (he : IsKirillovDeltaVector D.ψ Λ l e) {w : x.G m} (hw : UniT w) (hw0 : w ∈ CongruenceSubgroupFamily x m 0) :
    σ.π (dG w⁻¹) e = (D.ψ (supA w.val) : ℂ)⁻¹ • e := by
  have hK : w ∈ IntegralGLSubgroup x.v (Fin m) := by rwa [← principalCongruenceSubgroupGL_zero]
  refine vec_eq D hΛ h0 fun h => ?_
  rw [kf_pi, kf_smul]
  by_cases hz : kf Λ e h = 0
  · rw [hz, mul_zero]
    by_contra c
    obtain ⟨v, k, hv, hk, e1⟩ := he.2 _ c
    have hc := principalCongruenceSubgroupGL_conj (inv_mem hK) hk
    rw [inv_inv] at hc
    have e2 : h = (v * w) * (w⁻¹ * k * w) := by
      have : h = h * w⁻¹ * w := by group
      rw [this, e1]; group
    have : kf Λ e h ≠ 0 := by
      rw [e2, he.1 _ _ (hv.mul hw) hc]; exact psi_ne _ _
    exact this hz
  · obtain ⟨v, k, hv, hk, rfl⟩ := he.2 _ hz
    have hc := principalCongruenceSubgroupGL_conj hK hk
    have e2 : v * k * w⁻¹ = (v * w⁻¹) * (w * k * w⁻¹) := by group
    rw [e2, he.1 _ _ (hv.mul hw.inv) hc, he.1 _ _ hv hk, superdiagonalSum_mul hv hw.inv, superdiagonalSum_inv hw,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv]
    ring

theorem ueN {n : ℕ} (u : x.G n) (hu : UniT u) : eA n x.K ᵥ* u.val = eA n x.K := by
  cases n with
  | zero => funext i; exact i.elim0
  | succ n => exact ue u hu

theorem exists_lc (ψ : AddChar x.K Circle) (hc : Continuous ψ) (hψ : ψ ≠ 1) (c : Fin m → x.K) :
    ∃ l, ∀ k ∈ CongruenceSubgroupFamily x m l, ψ ((eA m x.K ᵥ* k.val - eA m x.K) ⬝ᵥ c) = 1 := by
  have h := SymplecticTransfer.LB.psi_nhds hc hψ
  have hf : Continuous fun k : x.G m => (eA m x.K ᵥ* k.val - eA m x.K) ⬝ᵥ c := by
    have h1 : Continuous fun k : x.G m => k.val :=
      Units.continuous_val (M := Matrix (Fin m) (Fin m) (Fv x.F x.v))
    fun_prop
  have h1 : (eA m x.K ᵥ* (1 : x.G m).val - eA m x.K) ⬝ᵥ c = 0 := by simp
  have hn : {k : x.G m | ψ ((eA m x.K ᵥ* k.val - eA m x.K) ⬝ᵥ c) = 1} ∈ 𝓝 1 :=
    hf.tendsto 1 (by rw [h1]; exact h)
  exact exists_principalCongruenceSubgroupGL hn

theorem xk_inv_apply_deltaVector (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ Λ) (h0 : Λ ≠ 0)
    {l : ℕ} {e : σ.V} (he : IsKirillovDeltaVector D.ψ Λ l e) (c : Fin m → x.K)
    (hlc : ∀ k ∈ CongruenceSubgroupFamily x m l, D.ψ ((eA m x.K ᵥ* k.val - eA m x.K) ⬝ᵥ c) = 1) :
    σ.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c)⁻¹ e = (D.ψ (c ⬝ᵥ eA m x.K) : ℂ)⁻¹ • e := by
  refine vec_eq D hΛ h0 fun h => ?_
  rw [kf_smul]
  have key : kf Λ (σ.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c)⁻¹ e) h =
      (D.ψ ((h.val *ᵥ (-c)) ⬝ᵥ eA m x.K) : ℂ) * kf Λ e h := by
    simp only [kf]
    rw [← Module.End.mul_apply, ← map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.columnUnipotent_inv, blockDiagOne_eq_embedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.embed_mul_columnUnipotent, ← blockDiagOne_eq_embedding, map_mul,
      Module.End.mul_apply]
    have hu := (ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff _).1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk (Nat.lt_succ_self m) (h.val *ᵥ (-c)))
    rw [hΛ _ hu.1 hu.2, ← sup_eq, LocalHarmonicAnalysis.MirabolicRankinSelberg.supA_xk_eq_dotProduct]
  rw [key]
  by_cases hz : kf Λ e h = 0
  · rw [hz]; ring
  obtain ⟨v, k, hv, hk, rfl⟩ := he.2 _ hz
  have d : ((v * k).val *ᵥ (-c)) ⬝ᵥ eA m x.K = -((eA m x.K ᵥ* k.val) ⬝ᵥ c) := by
    rw [Units.val_mul, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ueN v hv, dotProduct_mulVec,
      dotProduct_neg]
  have h2 := hlc k hk
  rw [sub_dotProduct, AddChar.map_sub_eq_div, div_eq_one] at h2
  rw [d, AddChar.map_neg_eq_inv, h2, dotProduct_comm, Circle.coe_inv]

end ArtinGaloisProofs.SplitSchurOrthogonality
