import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericityAndGamma
set_option autoImplicit false
open NumberField
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.ParameterIsomorphism
open LocalCorrespondence (lf WD)

section wd
variable {x : LocalCorrespondence.LF}

theorem wd_iso_symm {n : ℕ} {U U' : WD x n} (hi : U.Iso U') : U'.Iso U := by
  obtain ⟨X, hXN, hXρ⟩ := hi
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) hXN
    simp only [Matrix.mul_assoc] at this
    simpa [← Matrix.mul_assoc, Units.inv_mul, Units.mul_inv] using this.symm
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) (hXρ w)
    simp only [Matrix.mul_assoc] at this
    simpa [← Matrix.mul_assoc, Units.inv_mul, Units.mul_inv] using this.symm

theorem wd_iso_trans {n : ℕ} {U V T : WD x n} (h : U.Iso V) (g : V.Iso T) : U.Iso T := by
  obtain ⟨X, hXN, hXρ⟩ := h
  obtain ⟨Y, hYN, hYρ⟩ := g
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hYN, Matrix.mul_assoc, hXN, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hYρ w, Matrix.mul_assoc, hXρ w, Matrix.mul_assoc]

theorem isSum_iso {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {n : ℕ} {U U' : WD x n}
    (h : WD.IsSum V s U) (hi : U.Iso U') : WD.IsSum V s U' := by
  obtain ⟨hn, j, hj, hjj⟩ := h
  obtain ⟨X, hXN, hXρ⟩ := hi
  refine ⟨hn, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have : ∀ i, LinearMap.range (X.val * j i).mulVecLin =
        (LinearMap.range (j i).mulVecLin).map X.val.mulVecLin := by
      intro i
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    simp_rw [this, ← Submodule.map_iSup, hj, Submodule.map_top]
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(X⁻¹ : GL (Fin n) ℂ).val *ᵥ y, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · rw [← Matrix.mul_assoc, hXN, Matrix.mul_assoc, (hjj i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hXρ w, Matrix.mul_assoc, (hjj i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

end wd

section irr
variable {x : LocalCorrespondence.LF}

theorem irr_iso_iff {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} :
    σ.Iso τ ↔ ∃ e : σ.V ≃ₗ[ℂ] τ.V, ∀ g a, τ.π g (e a) = e (σ.π g a) := by
  unfold LocalCorrespondence.Irr.Iso LocalCorrespondence.Irr.IsDetCharacterTwist
  simp

theorem irr_iso_symm {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) : τ.Iso σ := by
  obtain ⟨e, he⟩ := irr_iso_iff.1 h
  refine irr_iso_iff.2 ⟨e.symm, fun g b => e.injective ?_⟩
  rw [LinearEquiv.apply_symm_apply, ← he, LinearEquiv.apply_symm_apply]

theorem irr_iso_trans {n : ℕ} {σ τ ρ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (h' : τ.Iso ρ) : σ.Iso ρ := by
  obtain ⟨e, he⟩ := irr_iso_iff.1 h
  obtain ⟨e', he'⟩ := irr_iso_iff.1 h'
  refine irr_iso_iff.2 ⟨e.trans e', fun g a => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [he', he]

theorem generalLinearGroup_fin_zero_eq_one (g : GL (Fin 0) x.K) : g = 1 := Subsingleton.elim g 1

theorem finrank_zero (σ : LocalCorrespondence.Irr x 0) : Module.finrank ℂ σ.V = 1 := by
  have ht : ∀ g, σ.π g = 1 := fun g => by rw [generalLinearGroup_fin_zero_eq_one g, map_one]
  let e : Subrepresentation σ.π ≃o Submodule ℂ σ.V :=
    { toFun := fun p => p.toSubmodule
      invFun := fun p => ⟨p, fun g v hv => by simpa [ht g] using hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have : IsSimpleOrder (Subrepresentation σ.π) := σ.irr
  have : IsSimpleOrder (Submodule ℂ σ.V) := e.symm.isSimpleOrder
  have : IsSimpleModule ℂ σ.V := {}
  exact isSimpleModule_iff_finrank_eq_one.1 inferInstance

theorem iso_zero (σ τ : LocalCorrespondence.Irr x 0) : σ.Iso τ := by
  have h1 := finrank_zero σ
  have h2 := finrank_zero τ
  have : Module.Finite ℂ σ.V := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℂ τ.V := Module.finite_of_finrank_pos (by omega)
  refine irr_iso_iff.2 ⟨LinearEquiv.ofFinrankEq _ _ (h1.trans h2.symm), fun g a => ?_⟩
  rw [generalLinearGroup_fin_zero_eq_one g, map_one, map_one]
  rfl

end irr

theorem finiteParameter_of_reciprocity {F : Type} [Field F] [NumberField F] {rr rr' : LocalCorrespondence.Rec}
    (hu : ∀ x n σ, (rr x n σ).Iso (rr' x n σ)) {v : RamanujanSelberg.Pl F} {S : RamanujanSelberg.RealIsobaricSum F} {m : ℕ} {σ : LocalCorrespondence.Irr (lf v) m}
    (h : ArtinGalois.Aut.IsobaricHasFiniteParameter rr' v S (rr' _ m σ)) : ArtinGalois.Aut.IsobaricHasFiniteParameter rr v S (rr _ m σ) := by
  obtain ⟨U, hU, hs⟩ := h
  refine ⟨U, fun i => ?_, isSum_iso hs (wd_iso_symm (hu _ _ σ))⟩
  obtain ⟨τ, hl, hi⟩ := hU i
  exact ⟨τ, hl, wd_iso_trans (hu _ _ τ) hi⟩

theorem ps_zero (a : Multiset ℂ) : ArtinGalois.Pair.ps a 0 = a.card := by
  simp [ArtinGalois.Pair.ps]

theorem card_satakeParameter_eq_rank {k : Type} [Field k] [NumberField k] {S : RamanujanSelberg.RealIsobaricSum k} {v : RamanujanSelberg.Pl k} {a : Multiset ℂ}
    (h : ArtinGalois.Aut.IsobaricHasSatakeParameter S v a) : a.card = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [Multiset.card_sum]
  unfold RamanujanSelberg.RealIsobaricSum.rank
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.card_map]
  obtain ⟨ψ, -, -, hs⟩ := hb i
  exact hs.1

theorem exists_X {k : Type} [Field k] [NumberField k] {r : ℕ} {S S' : RamanujanSelberg.RealIsobaricSum k}
    {P P' : RamanujanSelberg.Pl k → Prop} {R : RamanujanSelberg.Pl k → ℕ → ℂ}
    (hs : ArtinGalois.Pair.IsSum S) (hr : S.rank = r) (hs' : ArtinGalois.Pair.IsSum S') (hr' : S'.rank = r)
    (h : ∀ᶠ v in Filter.cofinite, P v ∧ ∃ b, ArtinGalois.Aut.IsobaricHasSatakeParameter S v b ∧ ∀ j : ℕ, 0 < j → ArtinGalois.Pair.ps b j = R v j)
    (h' : ∀ᶠ v in Filter.cofinite, P' v ∧ ∃ b, ArtinGalois.Aut.IsobaricHasSatakeParameter S' v b ∧ ∀ j : ℕ, 0 < j → ArtinGalois.Pair.ps b j = R v j)
    (w : RamanujanSelberg.Pl k) :
    ∃ (Sg : Finset (RamanujanSelberg.Pl k)) (x : ArtinGalois.Pair.Dat k), w ∈ Sg ∧ ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg r S x ∧ ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg r S' x := by
  classical
  have hf := Filter.eventually_cofinite.1 (h.and h')
  set Sg : Finset (RamanujanSelberg.Pl k) := insert w hf.toFinset with hSg
  have hv : ∀ v, v ∉ Sg → (P v ∧ ∃ b, ArtinGalois.Aut.IsobaricHasSatakeParameter S v b ∧ ∀ j : ℕ, 0 < j → ArtinGalois.Pair.ps b j = R v j) ∧
      (P' v ∧ ∃ b, ArtinGalois.Aut.IsobaricHasSatakeParameter S' v b ∧ ∀ j : ℕ, 0 < j → ArtinGalois.Pair.ps b j = R v j) := by
    intro v hv
    by_contra hc
    exact hv (Finset.mem_insert_of_mem (hf.mem_toFinset.2 hc))
  have hb : ∀ v, v ∉ Sg → ∃ b, ArtinGalois.Aut.IsobaricHasSatakeParameter S v b ∧ ∀ j : ℕ, 0 < j → ArtinGalois.Pair.ps b j = R v j :=
    fun v hv' => (hv v hv').1.2
  have key : ∀ v (hv' : v ∉ Sg) (T : RamanujanSelberg.RealIsobaricSum k) (b' : Multiset ℂ), T.rank = r → ArtinGalois.Aut.IsobaricHasSatakeParameter T v b' →
      (∀ j : ℕ, 0 < j → ArtinGalois.Pair.ps b' j = R v j) → ∀ m, ArtinGalois.Pair.ps (hb v hv').choose m = ArtinGalois.Pair.ps b' m := by
    intro v hv' T b' hT hb' hR m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [ps_zero, ps_zero, card_satakeParameter_eq_rank (hb v hv').choose_spec.1, card_satakeParameter_eq_rank hb', hr, hT]
    · rw [(hb v hv').choose_spec.2 m hm, hR m hm]
  refine ⟨Sg, fun v m => if hv' : v ∈ Sg then 0 else ArtinGalois.Pair.ps (hb v hv').choose m, Finset.mem_insert_self _ _,
    ⟨hs, hr, ?_, ?_⟩, ⟨hs', hr', ?_, ?_⟩⟩
  · intro v hv'
    funext m
    simp [hv']
  · intro v hv'
    refine ⟨_, (hb v hv').choose_spec.1, fun m => ?_⟩
    dsimp only
    rw [dif_neg hv']
  · intro v hv'
    funext m
    simp [hv']
  · intro v hv'
    obtain ⟨b', hb', hR⟩ := (hv v hv').2.2
    refine ⟨b', hb', fun m => ?_⟩
    dsimp only
    rw [dif_neg hv']
    exact key v hv' S' b' hr' hb' hR m

end ArtinGaloisProofs.ParameterIsomorphism
