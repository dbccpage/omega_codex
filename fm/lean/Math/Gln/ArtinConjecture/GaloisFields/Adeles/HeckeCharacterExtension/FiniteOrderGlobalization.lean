import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.LocalIdele
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace ArtinGaloisProofs.WeilCharacterGlobalExtension

theorem ker_open (y : LocalCorrespondence.LF) (ω : y.Kˣ →* ℂˣ) (f : ℕ)
    (h : ∀ z : y.Kˣ, ‖(z : y.K)‖ = 1 → ‖(z : y.K) - 1‖ ≤ (y.q : ℝ) ^ (-(f : ℤ)) → ω z = 1) :
    IsOpen (ω.ker : Set y.Kˣ) := by
  have hq : (1 : ℝ) < y.q := ArtinGaloisProofs.RankOneCharacterFiniteness.q_gt y
  have hρ0 : (0 : ℝ) < (y.q : ℝ) ^ (-(f : ℤ)) := zpow_pos (by linarith) _
  have hρ1 : (y.q : ℝ) ^ (-(f : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hq.le (by simp)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have ho : IsOpen {z : y.Kˣ | ‖(z : y.K) - 1‖ < (y.q : ℝ) ^ (-(f : ℤ))} :=
    isOpen_lt (continuous_norm.comp ((Units.continuous_val).sub continuous_const)) continuous_const
  refine Filter.mem_of_superset (ho.mem_nhds (by
    simp only [Set.mem_ofPred_eq, Units.val_one, sub_self, norm_zero]; exact hρ0)) fun z hz => ?_
  have hz' : ‖(z : y.K) - 1‖ < 1 := lt_of_lt_of_le hz hρ1
  have hn : ‖(z : y.K)‖ = 1 := by
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : y.K)) (y := (z : y.K) - 1)
      (by rw [norm_one]; exact hz'.ne')
    rw [add_sub_cancel, norm_one, max_eq_left hz'.le] at e
    exact e
  exact h z hn hz.le

theorem glob {K : Type} [Field K] [NumberField K] (u : RamanujanSelberg.Pl K) (ω : (u.adicCompletion K)ˣ →* ℂˣ)
    (hω : IsOpen (ω.ker : Set (u.adicCompletion K)ˣ)) (m : ℕ) (hm : 0 < m) (hfin : ∀ z, ω z ^ m = 1) :
    ∃ χ : (RamanujanSelberg.Ad K)ˣ →* Circle, ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ ∧ (∃ N : ℕ, 0 < N ∧ ∀ g, χ g ^ N = 1) ∧
      ∀ t : (u.adicCompletion K)ˣ,
        (χ (Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding u (RamanujanSelberg.blockScalarDiagonal 1 t : GL (Fin 1) (u.adicCompletion K)))) : ℂ) = ω t := by
  let l : WeilDeligneTheory.IdeleGroup₄ K →* ℂˣ := ω.comp (WeilDeligneTheory.evI u)
  have hlo : IsOpen (l.ker : Set (WeilDeligneTheory.IdeleGroup₄ K)) := hω.preimage (WeilDeligneTheory.continuous_ideleComponent₄ u)
  obtain ⟨μ, ho, hp, ⟨N, N0, hN⟩, hμ⟩ := RankinSelbergTheory.clozel_harris_taylor K {u} (A := ℂˣ) (fun k hk x => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Nat.pos_of_ne_zero hk)
      exact ⟨Units.mk0 z (by rintro rfl; exact x.ne_zero (by rw [← hz, zero_pow hk])), Units.ext (by simpa using hz)⟩)
    l hlo hm (fun x => hfin _)
  have hc : Continuous μ := by
    refine continuous_of_continuousAt_one μ (tendsto_const_nhds.congr' ?_)
    filter_upwards [ho.mem_nhds (one_mem _)] with x hx
    rw [map_one]; exact (MonoidHom.mem_ker.1 hx).symm
  have hn : ∀ x, ‖((μ x : ℂˣ) : ℂ)‖ = 1 := fun x => by
    have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (hN x)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0.ne').1 h
  let χ : (RamanujanSelberg.Ad K)ˣ →* Circle :=
    SolubleTowers.Xc.toC (μ.comp (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (F := K)).toMulEquiv.toMonoidHom) fun g => hn _
  have χv : ∀ g, (χ g : ℂ) = μ (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ g) := fun _ => rfl
  refine ⟨χ, ⟨SolubleTowers.Xc.continuous_toCircle_character _ _ (hc.comp (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (F := K)).toHomeomorph.continuous), fun y => Circle.ext ?_⟩,
    ⟨N, N0, fun g => Circle.ext ?_⟩, fun t => ?_⟩
  · rw [χv, ArtinGaloisProofs.HeckeCharacterExtension₂.Φ_rat, show μ (AutomorphicRepresentationsGL.principalIdele₂ K y) = 1 from hp y]
    simp
  · rw [Circle.coe_pow, χv, ← Units.val_pow_eq_pow_val, hN]
    simp
  · rw [χv]
    show ((μ (jU u t) : ℂˣ) : ℂ) = _
    rw [hμ _ (fun v hv => eval_localIdele_of_ne₆ (by simpa using hv) t)]
    show ((ω (WeilDeligneTheory.evI u (jU u t)) : ℂˣ) : ℂ) = _
    rw [evI_jU_eq_self]

end ArtinGaloisProofs.WeilCharacterGlobalExtension
