import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentationCount.Conjugation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1f
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem has_fix_vec {L : Lam x n} {e : ℕ} {ϖ ϖ' : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ}
    {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {a : L.V}
    (he : 2 ≤ e) (hϖ : RamanujanSelberg.Unif x.v ϖ) (hϖ' : RamanujanSelberg.Unif x.v ϖ')
    (ha : ∀ (X : IntegralLocalMatrix x n) (g : x.G n), InCongruenceSubgroup₂ ϖ' (e - 1) X g → L.ρ g a = thetaV ψ₀ β X • a) :
    ∀ (X : IntegralLocalMatrix x n) (u : x.G n), InCongruenceSubgroup₂ ϖ e X u → L.ρ u a = a := by
  obtain ⟨w, hw⟩ := unif_ratio hϖ hϖ'
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  let p' : x.v.adicCompletionIntegers x.F := ⟨ϖ', unif_mem ϖ' hϖ'⟩
  intro X u hu
  have hu' : InCongruenceSubgroup₂ ϖ' (d + 1 - 1) ((p' * w ^ (d + 1)) • X) u := by
    unfold InCongruenceSubgroup₂ at *
    rw [hu, hw, Nat.add_sub_cancel]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    push_cast [p']
    ring_nf
  rw [ha _ u hu']
  have h0 : ((p' * w ^ (d + 1)) • X).map (IsLocalRing.residue _) = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.zero_apply]
    rw [show IsLocalRing.residue _ p' = 0 from unif_res ϖ' hϖ', zero_mul, zero_mul]
  unfold thetaV
  rw [h0, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one, one_smul]

theorem has_fix {L : Lam x n} {e : ℕ} {ϖ ϖ' : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ}
    {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    (he : 2 ≤ e) (hϖ : RamanujanSelberg.Unif x.v ϖ) (hϖ' : RamanujanSelberg.Unif x.v ϖ') (hL : L.Has e ϖ' ψ₀ β) :
    ∀ (X : IntegralLocalMatrix x n) (u : x.G n), u ∈ IntegralPointsGL x n → InCongruenceSubgroup₂ ϖ e X u → L.ρ u = LinearMap.id := by
  obtain ⟨a, ha0, ha⟩ := hL
  have hfa := has_fix_vec he hϖ hϖ' ha
  let Fix : Submodule ℂ L.V :=
    { carrier := {v | ∀ (X : IntegralLocalMatrix x n) (u : x.G n), u ∈ IntegralPointsGL x n → InCongruenceSubgroup₂ ϖ e X u → L.ρ u v = v}
      add_mem' := by intro v v' hv hv' X u hu hX; rw [map_add, hv X u hu hX, hv' X u hu hX]
      zero_mem' := by intro X u _ _; rw [map_zero]
      smul_mem' := by intro c v hv X u hu hX; rw [map_smul, hv X u hu hX] }
  have hinv : ∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ Fix, L.ρ g v ∈ Fix := by
    intro g hg v hv X u hu hX
    obtain ⟨k, hk, hck⟩ := exists_maximalCompact_conj_eq (u := u) hg
    obtain ⟨hk1, X', hX'⟩ := conj_mem_maximalCompact_and_levelCongruence hk hu hX
    have e1 : u * g = g * (g⁻¹ * u * g) := by group
    have h1 : L.ρ (u * g) = L.ρ u ∘ₗ L.ρ g := L.mul u (mem_centreCompact_of_mem_maximalCompact hu) g hg
    have h2 : L.ρ (g * (g⁻¹ * u * g)) = L.ρ g ∘ₗ L.ρ (g⁻¹ * u * g) :=
      L.mul g hg _ (by rw [hck]; exact mem_centreCompact_of_mem_maximalCompact hk1)
    have h3 : L.ρ (g⁻¹ * u * g) v = v := by rw [hck]; exact hv X' _ hk1 hX'
    have := congrArg (fun F : L.V →ₗ[ℂ] L.V => F v) (h1.symm.trans (e1 ▸ h2))
    simp only [LinearMap.comp_apply] at this
    rw [this, h3]
  rcases L.irr Fix hinv with h | h
  · exfalso; apply ha0
    have : a ∈ Fix := fun X u _ hX => hfa X u hX
    rw [h, Submodule.mem_bot] at this; exact this
  · intro X u hu hX
    ext v
    have : v ∈ Fix := h ▸ Submodule.mem_top
    exact this X u hu hX

theorem rho_dia_eq_centralCharacter_smul_id {σ : LocalCorrespondence.Irr x n} {L : Lam x n} (hT : IsCInd σ L) {ω : x.Kˣ →* ℂˣ} (hcc : σ.IsCentralCharacter ω)
    (ϖ : x.Kˣ) {a : σ.V} (ha : a ≠ 0) : L.ρ (RamanujanSelberg.blockScalarDiagonal n ϖ) = ((ω ϖ : ℂˣ) : ℂ) • LinearMap.id := by
  obtain ⟨T, hinj, hran, hTg⟩ := hT
  have hf : T a ∈ cIndSet L := hran ▸ ⟨a, rfl⟩
  have hne : T a ≠ 0 := fun h => ha (hinj (h.trans (map_zero T).symm))
  obtain ⟨h, hh⟩ : ∃ h, T a h ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have key : L.ρ (RamanujanSelberg.blockScalarDiagonal n ϖ) (T a h) = ((ω ϖ : ℂˣ) : ℂ) • T a h := by
    rw [← hf.1 _ (scalarMatrix_mem_centreCompact ϖ) h, centralElement_commute₂, ← hTg, hcc, map_smul]; rfl
  let U : Submodule ℂ L.V := LinearMap.ker (L.ρ (RamanujanSelberg.blockScalarDiagonal n ϖ) - ((ω ϖ : ℂˣ) : ℂ) • LinearMap.id)
  have hU : ∀ v, v ∈ U ↔ L.ρ (RamanujanSelberg.blockScalarDiagonal n ϖ) v = ((ω ϖ : ℂˣ) : ℂ) • v := by
    intro v; simp [U, sub_eq_zero]
  have hinv : ∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ U, L.ρ g v ∈ U := by
    intro g hg v hv
    rw [hU] at hv ⊢
    have h1 := L.mul _ (scalarMatrix_mem_centreCompact ϖ) g hg
    have h2 := L.mul g hg _ (scalarMatrix_mem_centreCompact ϖ)
    rw [centralElement_commute₂] at h1
    have := congrArg (fun F : L.V →ₗ[ℂ] L.V => F v) (h1.symm.trans h2)
    simp only [LinearMap.comp_apply] at this
    rw [this, hv, map_smul]
  rcases L.irr U hinv with hb | ht
  · exfalso; apply hh
    have : T a h ∈ U := (hU _).2 key
    rw [hb, Submodule.mem_bot] at this; exact this
  · ext v
    have : v ∈ U := ht ▸ Submodule.mem_top
    rw [hU] at this; rw [this]; rfl

theorem lam_zpow {L : Lam x n} (ϖ : x.Kˣ) (z : ℂˣ) (hd : L.ρ (RamanujanSelberg.blockScalarDiagonal n ϖ) = (z : ℂ) • LinearMap.id) (j : ℤ) :
    L.ρ (RamanujanSelberg.blockScalarDiagonal n (ϖ ^ j)) = ((z : ℂ) ^ j) • LinearMap.id := by
  have step : ∀ j : ℤ, L.ρ (RamanujanSelberg.blockScalarDiagonal n (ϖ ^ (j + 1))) = (z : ℂ) • L.ρ (RamanujanSelberg.blockScalarDiagonal n (ϖ ^ j)) := by
    intro j
    rw [_root_.zpow_add_one, centralElement_mul₂, L.mul _ (scalarMatrix_mem_centreCompact _) _ (scalarMatrix_mem_centreCompact _), hd]
    ext v; simp
  induction j using Int.induction_on with
  | zero => rw [zpow_zero, centralElement_one, L.one, zpow_zero, one_smul]
  | succ i ih =>
    rw [step, ih, smul_smul, zpow_add_one₀ (Units.ne_zero z), mul_comm]
  | pred i ih =>
    have h1 := step (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    have hz : (z : ℂ) ≠ 0 := Units.ne_zero z
    calc L.ρ (RamanujanSelberg.blockScalarDiagonal n (ϖ ^ (-(i : ℤ) - 1))) = (z : ℂ)⁻¹ • ((z : ℂ) • L.ρ (RamanujanSelberg.blockScalarDiagonal n (ϖ ^ (-(i : ℤ) - 1)))) := by
          rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
      _ = ((z : ℂ) ^ (-(i : ℤ) - 1)) • LinearMap.id := by
          rw [← h1, smul_smul, zpow_sub_one₀ hz, mul_comm]

theorem comp_mem_cIndSet_of_equivariant {L L' : Lam x n} (φ : L.V →ₗ[ℂ] L'.V) (hφ : ∀ g ∈ CenterMulIntegralPoints x n, ∀ a, φ (L.ρ g a) = L'.ρ g (φ a))
    (f : x.G n → L.V) (hf : f ∈ cIndSet L) : (fun h => φ (f h)) ∈ cIndSet L' := by
  obtain ⟨h1, ⟨C, hC⟩, ⟨ϖ, m, hϖ, hs⟩⟩ := hf
  refine ⟨fun k hk g => ?_, ⟨C, fun g hg => hC g (fun h0 => hg (by simp only; rw [h0, map_zero]))⟩,
    ⟨ϖ, m, hϖ, fun X h g hX => ?_⟩⟩
  · simp only; rw [h1 k hk g, hφ k hk]
  · simp only; rw [hs X h g hX]

theorem iso_of_lam {σ τ : LocalCorrespondence.Irr x n} {L L' : Lam x n} (hσ : IsCInd σ L) (hτ : IsCInd τ L')
    (φ : L.V ≃ₗ[ℂ] L'.V) (hφ : ∀ g ∈ CenterMulIntegralPoints x n, ∀ a, φ (L.ρ g a) = L'.ρ g (φ a)) : σ.Iso τ := by
  obtain ⟨T, hinj, hran, hTg⟩ := hσ
  obtain ⟨T', hinj', hran', hTg'⟩ := hτ
  have hφ' : ∀ g ∈ CenterMulIntegralPoints x n, ∀ b, φ.symm (L'.ρ g b) = L.ρ g (φ.symm b) := by
    intro g hg b
    rw [LinearEquiv.symm_apply_eq, hφ g hg, LinearEquiv.apply_symm_apply]
  have memR : ∀ f, f ∈ LinearMap.range T ↔ f ∈ cIndSet L := by
    intro f; rw [← hran, LinearMap.mem_range]; rfl
  have memR' : ∀ f, f ∈ LinearMap.range T' ↔ f ∈ cIndSet L' := by
    intro f; rw [← hran', LinearMap.mem_range]; rfl
  let mid : LinearMap.range T ≃ₗ[ℂ] LinearMap.range T' :=
    { toFun := fun f => ⟨fun h => φ (f.1 h), (memR' _).2 (comp_mem_cIndSet_of_equivariant φ.toLinearMap hφ _ ((memR _).1 f.2))⟩
      invFun := fun f => ⟨fun h => φ.symm (f.1 h), (memR _).2 (comp_mem_cIndSet_of_equivariant φ.symm.toLinearMap hφ' _ ((memR' _).1 f.2))⟩
      map_add' := by intro f f'; ext h; simp
      map_smul' := by intro c f; ext h; simp
      left_inv := by intro f; ext h; simp
      right_inv := by intro f; ext h; simp }
  let eT := LinearEquiv.ofInjective T hinj
  let eT' := LinearEquiv.ofInjective T' hinj'
  let e := eT.trans (mid.trans eT'.symm)
  have he : ∀ a, T' (e a) = fun h => φ (T a h) := by
    intro a
    have h1 : ((eT' (e a) : LinearMap.range T') : x.G n → L'.V) = T' (e a) := rfl
    rw [← h1]
    simp [e]
    rfl
  refine ⟨e, fun g a => ?_⟩
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  apply hinj'
  funext h
  rw [hTg', he, he]
  simp only
  rw [hTg]

end ArtinGaloisProofs.a5_e1f
