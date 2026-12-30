import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.AdicHeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.AlgebraicHeckeCharacter
open AutomorphicRepresentationsGL (Hecke)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
variable {k : Fld} [NumberField k]

def tS (σ : Qb →+* ℂ) (Φ : Finset (k →+* Qb)) : Finset (k →+* ℂ) := Φ.image fun φ => σ.comp φ

theorem prod_tS_eq_prod_comp {M : Type} [CommMonoid M] (σ : Qb →+* ℂ) (Φ : Finset (k →+* Qb)) (f : (k →+* ℂ) → M) :
    ∏ τ ∈ tS σ Φ, f τ = ∏ φ ∈ Φ, f (σ.comp φ) :=
  Finset.prod_image fun _ _ _ _ h => RingHom.ext fun x => σ.injective (RingHom.congr_fun h x)

theorem cont_mu (σ : Qb →+* ℂ) {μ : IdeleGroup₄ k →* Qbˣ}
    (h : ∃ U : Subgroup (IdeleGroup₄ k), IsOpen (U : Set (IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1) :
    Continuous ((Units.map σ.toMonoidHom).comp μ) := by
  obtain ⟨U, hU, h1⟩ := h
  refine continuous_of_continuousAt_one _ ?_
  have e : ∀ᶠ x in 𝓝 (1 : IdeleGroup₄ k), ((Units.map σ.toMonoidHom).comp μ) x = 1 :=
    Filter.eventually_of_mem (hU.mem_nhds U.one_mem) fun x hx => by simp [h1 x hx]
  rw [ContinuousAt, map_one]
  exact tendsto_const_nhds.congr' (e.mono fun x hx => hx.symm)

instance complex_units_connectedSpace : ConnectedSpace ℂˣ := by
  let e : ℂ → ℂˣ := fun z => Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)
  have hc : Continuous e := Units.continuous_iff.2 ⟨Complex.continuous_exp, by
    simpa [e] using (show Continuous fun x => (Complex.exp x)⁻¹ from Complex.continuous_exp.inv₀ Complex.exp_ne_zero)⟩
  have hs : Function.Surjective e := fun u => ⟨Complex.log u, Units.ext (Complex.exp_log u.ne_zero)⟩
  exact hs.connectedSpace hc

def gC : ({w : InfinitePlace k // w.IsComplex} → ℂˣ) →* IdeleGroup₄ k :=
  (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)

theorem inf_one [IsCMField k] {μ : IdeleGroup₄ k →* Qbˣ}
    (h : ∃ U : Subgroup (IdeleGroup₄ k), IsOpen (U : Set (IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1) (x : IdeleGroup₄ k) (hx : x.2 = 1) :
    μ x = 1 := by
  obtain ⟨U, hU, h1⟩ := h
  have hc : Continuous (gC (k := k)) := (continuous_const.prodMk continuous_id).prodMk continuous_const
  let H : Subgroup ({w : InfinitePlace k // w.IsComplex} → ℂˣ) := U.comap gC
  have ho : IsOpen (H : Set ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) := hU.preimage hc
  have e : (H : Set ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) = Set.univ := IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen H ho, ho⟩ ⟨1, H.one_mem⟩
  have r : x.1.1 = 1 := funext fun w => absurd w.2
    (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
  have xe : x = gC x.1.2 := Prod.ext (Prod.ext r rfl) hx
  rw [xe]
  have m : x.1.2 ∈ (H : Set ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) := by rw [e]; trivial
  exact h1 _ m

def ideleCharacterTimesInfinityType (σ : Qb →+* ℂ) (Φ : Finset (k →+* Qb)) (μ : IdeleGroup₄ k →* Qbˣ) : IdeleGroup₄ k →* ℂˣ :=
  (Units.map σ.toMonoidHom).comp μ * ∏ τ ∈ tS σ Φ, WeilDeligneTheory.R.archimedeanComponentAt τ

theorem ideleCharacterTimesInfinityType_val (σ : Qb →+* ℂ) (Φ : Finset (k →+* Qb)) (μ : IdeleGroup₄ k →* Qbˣ) (x : IdeleGroup₄ k) :
    (ideleCharacterTimesInfinityType σ Φ μ x : ℂ) = σ (μ x) * ∏ φ ∈ Φ, (WeilDeligneTheory.R.archimedeanComponentAt (σ.comp φ) x : ℂ) := by
  simp [ideleCharacterTimesInfinityType, prod_tS_eq_prod_comp]

theorem continuous_ideleCharacterTimesInfinityType (σ : Qb →+* ℂ) (Φ : Finset (k →+* Qb)) {μ : IdeleGroup₄ k →* Qbˣ}
    (h : ∃ U : Subgroup (IdeleGroup₄ k), IsOpen (U : Set (IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1) : Continuous (ideleCharacterTimesInfinityType σ Φ μ) := by
  have e : ⇑(ideleCharacterTimesInfinityType σ Φ μ) = fun x => (Units.map σ.toMonoidHom).comp μ x * ∏ τ ∈ tS σ Φ, WeilDeligneTheory.R.archimedeanComponentAt τ x :=
    funext fun x => by simp [ideleCharacterTimesInfinityType]
  rw [e]
  exact (cont_mu σ h).mul (continuous_finsetProd _ fun τ _ => WeilDeligneTheory.R.iAt_cont τ)

theorem chi0_principal_eq_one (σ : Qb →+* ℂ) {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}
    (hp : ∀ x : kˣ, (μ (principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) (x : kˣ) : ideleCharacterTimesInfinityType σ Φ μ (principalIdele₄ k x) = 1 := by
  apply Units.ext
  rw [ideleCharacterTimesInfinityType_val, hp, map_prod, Units.val_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun φ _ => ?_
  rw [WeilDeligneTheory.R.archimedeanComponentAt_principal, RingHom.comp_apply, map_inv₀]
  exact inv_mul_cancel₀ ((map_ne_zero _).2 ((map_ne_zero _).2 x.ne_zero))

end ModularityOverCMFields.AlgebraicHeckeCharacter
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.AlgebraicHeckeCharacter
open AutomorphicRepresentationsGL (Hecke)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
variable {k : Fld} [NumberField k] {W : WeierstrassCurve Qb} {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}

def heckeCharacterOfAlgebraic (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) : Hecke k := ⟨ideleCharacterTimesInfinityType σ Φ μ, continuous_ideleCharacterTimesInfinityType σ Φ h.opn, chi0_principal_eq_one σ h.valueOnPrincipal⟩

def etaA (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) : Hecke k :=
  ⟨(ideleCharacterTimesInfinityType σ Φ μ)⁻¹, (continuous_ideleCharacterTimesInfinityType σ Φ h.opn).inv, fun a => by
    show (ideleCharacterTimesInfinityType σ Φ μ (principalIdele₄ k a))⁻¹ = 1
    rw [chi0_principal_eq_one σ h.valueOnPrincipal, inv_one]⟩

def heckeCharacterOfAlgebraicMulAbsInv (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) : Hecke k := (heckeCharacterOfAlgebraic σ h).mul (Hecke.abs k ((-1 : ℤ) : ℂ))

def wt (σ : Qb →+* ℂ) (Φ : Finset (k →+* Qb)) : (k →+* ℂ) → ℤ := fun τ => if τ ∈ tS σ Φ then 1 else 0

theorem alg_A [IsCMField k] (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) : LocalCoefficients.Alg (etaA σ h) (wt σ Φ) := by
  intro x hx _
  show (ideleCharacterTimesInfinityType σ Φ μ x)⁻¹ = _
  have m : μ x = 1 := inf_one h.opn x hx
  have e1 : ideleCharacterTimesInfinityType σ Φ μ x = ∏ τ ∈ tS σ Φ, WeilDeligneTheory.R.archimedeanComponentAt τ x := by simp [ideleCharacterTimesInfinityType, m]
  rw [e1, ← Finset.prod_inv_distrib]
  symm
  calc ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ x ^ (-wt σ Φ τ) = ∏ τ, (if τ ∈ tS σ Φ then (WeilDeligneTheory.R.archimedeanComponentAt τ x)⁻¹ else 1) :=
        Finset.prod_congr rfl fun τ _ => by unfold wt; split_ifs <;> simp
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem alg_B [IsCMField k] (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) : LocalCoefficients.Alg (heckeCharacterOfAlgebraicMulAbsInv σ h) fun τ => 1 - wt σ Φ τ := by
  intro x hx hp
  show ideleCharacterTimesInfinityType σ Φ μ x * (Hecke.abs k ((-1 : ℤ) : ℂ)).χ x = _
  have a1 : (ideleCharacterTimesInfinityType σ Φ μ x)⁻¹ = _ := alg_A σ h x hx hp
  rw [LocalCoefficients.Gal.alg_norm k (-1) x hx hp, ← inv_inv (ideleCharacterTimesInfinityType σ Φ μ x), a1, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← zpow_neg, ← zpow_add]
  congr 1
  ring

end ModularityOverCMFields.AlgebraicHeckeCharacter
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.AlgebraicHeckeCharacter
open AutomorphicRepresentationsGL (Hecke)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
open EllipticTateModule (GoodAt normOfPlaceUnder)
variable {k : Fld} [NumberField k] {W : WeierstrassCurve Qb} {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}

theorem valued_eq_one_of_norm_eq_one {v : HeightOneSpectrum (𝓞 k)} (x : v.adicCompletion k) (h : ‖x‖ = 1) : Valued.v x = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.1 h.le)
    (not_lt.1 fun e => (Valued.toNormedField.norm_lt_one_iff.2 e).ne h)

theorem prod_archimedeanComponentAt_finite (σ : Qb →+* ℂ) (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) :
    ∏ φ ∈ Φ, (WeilDeligneTheory.R.archimedeanComponentAt (σ.comp φ) (WeilDeligneTheory.R.atF v b) : ℂ) = 1 :=
  Finset.prod_eq_one fun φ _ => by rw [WeilDeligneTheory.R.iAt_fin _ (WeilDeligneTheory.R.localIdele_fst₃ v b)]; rfl

theorem loc_firstHeckeCharacter (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) :
    ((etaA σ h).loc v b : ℂ) = (σ (μ (WeilDeligneTheory.R.atF v b)))⁻¹ := by
  rw [Hecke.loc_apply, LocalCoefficients.Gal.ideleEmbedding_eq]
  show ((ideleCharacterTimesInfinityType σ Φ μ (WeilDeligneTheory.R.atF v b))⁻¹ : ℂˣ).val = _
  rw [Units.val_inv_eq_inv_val, ideleCharacterTimesInfinityType_val, prod_archimedeanComponentAt_finite, mul_one]

theorem loc_heckeCharacterOfAlgebraicMulAbsInv (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) :
    ((heckeCharacterOfAlgebraicMulAbsInv σ h).loc v b : ℂ) = σ (μ (WeilDeligneTheory.R.atF v b)) * ((‖(b : v.adicCompletion k)‖ : ℝ) : ℂ)⁻¹ := by
  rw [Hecke.loc_apply]
  show ((ideleCharacterTimesInfinityType σ Φ μ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v b)) : ℂ) * ((Hecke.abs k ((-1 : ℤ) : ℂ)).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v b) : ℂ) = _
  have e2 : ((Hecke.abs k ((-1 : ℤ) : ℂ)).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v b) : ℂ) = ((‖(b : v.adicCompletion k)‖ : ℝ) : ℂ)⁻¹ := by
    simp [Hecke.abs, Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, Complex.cpow_neg_one]
  rw [e2, ideleCharacterTimesInfinityType_val, LocalCoefficients.Gal.ideleEmbedding_eq, prod_archimedeanComponentAt_finite, mul_one]

theorem valued_unif_eq_exp_neg_one (w : HeightOneSpectrum (𝓞 k)) : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (-1 : ℤ) := by
  have h0 : (SymplecticTransfer.unif w).val ≠ 0 := (SymplecticTransfer.unif w).ne_zero
  have e : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (WithZero.log (Valued.v (SymplecticTransfer.unif w).val)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
  have n1 := SymplecticTransfer.norm_of_val w e
  have n2 := SymplecticTransfer.norm_unif_zpow w (1 : ℤ)
  rw [zpow_one] at n2
  rw [n2] at n1
  have h1 : WithZero.log (Valued.v (SymplecticTransfer.unif w).val) = -1 :=
    (_root_.zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' n1).symm
  rw [e, h1]

theorem good_vals (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) {P : Ideal Zb} (hP : P.IsMaximal) {a : ℤ}
    (hg : GoodAt k W P a) :
    (etaA σ h).Unr (PolarisedDeformation.pt k P hP).v ∧ (heckeCharacterOfAlgebraicMulAbsInv σ h).Unr (PolarisedDeformation.pt k P hP).v ∧
    ((etaA σ h).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂ) * (heckeCharacterOfAlgebraicMulAbsInv σ h).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) = normOfPlaceUnder k P ∧
    ((etaA σ h).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂ) + (heckeCharacterOfAlgebraicMulAbsInv σ h).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) = a := by
  have G := h.good P (PolarisedDeformation.pt k P hP).v a hP (PolarisedDeformation.pt k P hP).ov hg
  refine ⟨fun u hu => Units.ext ?_, fun u hu => Units.ext ?_, ?_⟩
  · rw [loc_firstHeckeCharacter, (G u).1 (valued_eq_one_of_norm_eq_one _ hu)]; simp
  · rw [loc_heckeCharacterOfAlgebraicMulAbsInv, (G u).1 (valued_eq_one_of_norm_eq_one _ hu), hu]; simp
  · have q := (G (SymplecticTransfer.unif _)).2 (valued_unif_eq_exp_neg_one _)
    have qv : (SymplecticTransfer.qv (PolarisedDeformation.pt k P hP).v : ℝ) = (normOfPlaceUnder k P : ℝ) := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP P hP
    have hQ : ((‖(SymplecticTransfer.unif (PolarisedDeformation.pt k P hP).v).val‖ : ℝ) : ℂ)⁻¹ =
        (normOfPlaceUnder k P : ℂ) := by
      rw [SymplecticTransfer.norm_unif, Complex.ofReal_inv, inv_inv, qv]; push_cast; rfl
    rw [loc_firstHeckeCharacter, loc_heckeCharacterOfAlgebraicMulAbsInv, hQ]
    have e := congrArg σ q
    simp only [map_add, map_sub, map_mul, map_pow, map_inv₀, map_intCast, map_natCast, map_zero] at e
    generalize σ (μ (WeilDeligneTheory.R.atF (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _)) : Qb) = x at e ⊢
    have i : x * x⁻¹ = 1 := mul_inv_cancel₀ fun z => by
      simp [z] at e; have := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.q_pos k P hP; omega
    constructor
    · linear_combination (normOfPlaceUnder k P : ℂ) * i
    · linear_combination x * e + ((a : ℂ) - x⁻¹) * i


end ModularityOverCMFields.AlgebraicHeckeCharacter
end
end
