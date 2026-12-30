import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.Homomorphism
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterTotallyReal
open ArtinGaloisProofs.F8B_cen ArtinGalois.PW

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

omit [IsCMField k] in
theorem val_eq {v w : RamanujanSelberg.Pl k} (hn : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal) (x : v.adicCompletion k)
    (y : w.adicCompletion k) (h : ‖y‖ = ‖x‖) : Valued.v y = Valued.v x := by
  rw [NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def] at h
  have h' := NNReal.coe_injective h
  rw [ArtinGaloisProofs.a12_conj.toNNReal_congr (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (by rw [hn])] at h'
  exact (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).injective h'

theorem cenfNorm : ArtinGalois.AutomorphicHeckeAnalysis.CentralCharConjNormTrivial := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CentralCharConjNormTrivial
  intro _ k _ _ c hc f hp y g
  obtain ⟨-, -, hcsd⟩ := hp
  obtain ⟨g0, h0⟩ : ∃ g0, f.φ g0 ≠ 0 := Function.ne_iff.1 f.cusp.ne
  set ω := om f.cusp h0 with hω
  let cU : (RamanujanSelberg.Ad k)ˣ →* (RamanujanSelberg.Ad k)ˣ := Units.map c.toMonoidHom
  have hcU : Continuous cU :=
    Units.continuous_iff.2 ⟨hc.1.comp Units.continuous_val, hc.1.comp Units.continuous_coe_inv⟩
  have hωc : Continuous ω := (f.cusp.cont.comp (continuous_scalarGL.mul continuous_const)).div_const _
  let N : (RamanujanSelberg.Ad k)ˣ →* (RamanujanSelberg.Ad k)ˣ := MonoidHom.id _ * cU
  let H := (ω.comp N).ker
  have hH : IsClosed (H : Set (RamanujanSelberg.Ad k)ˣ) := by
    have : (H : Set (RamanujanSelberg.Ad k)ˣ) = {z | ω (z * cU z) = 1} := by
      ext z
      rfl
    rw [this]
    exact isClosed_eq (hωc.comp (continuous_id.mul hcU)) continuous_const
  have hpr : ∀ γ, principalIdeleHom γ ∈ H := fun γ => by
    show ω (principalIdeleHom γ * cU (principalIdeleHom γ)) = 1
    have e : cU (principalIdeleHom γ) = principalIdeleHom (Units.map (IsCMField.complexConj k).toMonoidHom γ) :=
      Units.ext (hc.2 (γ : k))
    rw [e, ← map_mul]
    exact centralCharacter_principal_eq_one f.cusp h0 _
  let P : RamanujanSelberg.Pl k → Prop := fun v => ∃ a, RamanujanSelberg.Sat v f.φ a ∧ ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → RamanujanSelberg.Sat v' f.φ (a.map (·⁻¹))
  have hfin : {v | ¬ P v}.Finite := Filter.eventually_cofinite.1 hcsd
  have hl : ∀ v, v ∉ hfin.toFinset → ∀ x, loc v x ∈ H := by
    intro v hv x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
    obtain ⟨a, ha, hb⟩ := hv
    have ha' := hb (conjOf v) (by rw [ArtinGaloisProofs.g1true.conjOf_eq]; exact ArtinGaloisProofs.g1true.isConjugatePlace_cv v)
    obtain ⟨y', hy, hny⟩ := ArtinGaloisProofs.CentralCharacterTotallyReal.c_loc c hc v x
    have hx : Valued.v (x : v.adicCompletion k) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (x : v.adicCompletion k) = WithZero.exp m :=
      ⟨_, (WithZero.exp_log hx).symm⟩
    have hm' : Valued.v (y' : (conjOf v).adicCompletion k) = WithZero.exp m :=
      (val_eq (ArtinGaloisProofs.g1true.absNorm_conjOf v).symm _ _ hny).trans hm
    show ω (loc v x * cU (loc v x)) = 1
    rw [map_mul, show cU (loc v x) = loc (conjOf v) y' from hy, centralCharacter_loc_eq_satake_prod_zpow f.cusp h0 ha x m hm,
      centralCharacter_loc_eq_satake_prod_zpow f.cusp h0 ha' y' m hm', Multiset.prod_map_inv', ← mul_zpow, mul_inv_cancel₀ (prod_ne f.cusp h0 ha),
      one_zpow]
  have hy : y ∈ H := rigid H hH hpr hfin.toFinset hl y
  rw [cc_spec f.cusp h0, show cc f.φ g0 (y * Units.map c.toMonoidHom y) = 1 from hy, one_mul]

end ArtinGaloisProofs.CentralCharacterTotallyReal
