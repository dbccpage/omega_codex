import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.Capelli.Newton
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralLocalisation
open Finset TwistedTraceFormula.S TwistedTraceFormula.S.UnipotentInvariantGelfandOperators
open Complex (I)

set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.X.A12.CapelliOperator
section gen
variable {n : ℕ} {H : Type}
def capOp (Op : Fin n → Fin n → (H → ℂ) → H → ℂ) (u : ℂ) (φ : H → ℂ) : H → ℂ := ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) •
  (List.finRange n).foldr (fun b f => Op (σ b) b f + (if σ b = b then u + ((n : ℂ) - 1) / 2 - b.val else 0) • f) φ
theorem capelli_eq [Group H] (j : GL (Fin n) ℂ →* H) (u : ℂ) (φ : H → ℂ) : RamanujanSelberg.capelli j u φ = capOp (RamanujanSelberg.elementaryLieDerivative j) u φ := by
  funext g
  simp only [RamanujanSelberg.capelli, capOp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  refine congrArg (fun F => List.foldr F φ (List.finRange n) g) ?_
  funext b f x
  split_ifs <;> simp
theorem dE_eq_eH_neg_I [Group H] (j : GL (Fin n) ℂ →* H) : RamanujanSelberg.elementaryLieDerivative j = eH (-I) j := by
  funext a b f x
  change (AutomorphicRepresentationsGL.lieDerivativeAlong j _ f x - I * AutomorphicRepresentationsGL.lieDerivativeAlong j _ f x) / _ = _
  simp [eH]; ring
theorem dE_conj_eq_eH_I [Group H] (j : GL (Fin n) ℂ →* H) :
    RamanujanSelberg.elementaryLieDerivative (j.comp (Matrix.GeneralLinearGroup.map (starRingEnd ℂ))) = eH I j := by
  have h (Y : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
      Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (AutomorphicRepresentationsGL.matrixExpGL Y t) = AutomorphicRepresentationsGL.matrixExpGL Y.conjTranspose.transpose t := by
    refine Units.ext ?_
    change (NormedSpace.exp ((t : ℂ) • Y)).conjTranspose.transpose = NormedSpace.exp ((t : ℂ) • Y.conjTranspose.transpose)
    rw [← Matrix.exp_conjTranspose, ← Matrix.exp_transpose]
    congr 1; ext a b; simp
  have h1 Y f x : AutomorphicRepresentationsGL.lieDerivativeAlong (j.comp (Matrix.GeneralLinearGroup.map (starRingEnd ℂ))) Y f x =
      AutomorphicRepresentationsGL.lieDerivativeAlong j Y.conjTranspose.transpose f x := by simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, MonoidHom.comp_apply, h]
  have h2 (Y : Matrix (Fin n) (Fin n) ℂ) f x : AutomorphicRepresentationsGL.lieDerivativeAlong j (-Y) f x = -AutomorphicRepresentationsGL.lieDerivativeAlong j Y f x := by
    have e (t : ℝ) : AutomorphicRepresentationsGL.matrixExpGL (-Y) t = AutomorphicRepresentationsGL.matrixExpGL Y (-t) := Units.ext (by simp [AutomorphicRepresentationsGL.matrixExpGL])
    simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, e]
    rw [deriv_comp_neg (fun t : ℝ => f (x * j (AutomorphicRepresentationsGL.matrixExpGL Y t))), neg_zero]
  funext a b f x
  change (AutomorphicRepresentationsGL.lieDerivativeAlong _ _ f x - I * AutomorphicRepresentationsGL.lieDerivativeAlong _ _ f x) / _ = _
  simp only [h1, Matrix.conjTranspose_single, Matrix.transpose_single]
  have : Matrix.single a b (star (RCLike.I : ℂ)) = -Matrix.single a b I := by
    ext c d; simp only [Matrix.neg_apply, Matrix.single_apply]; split_ifs <;> simp
  rw [this, h2]
  simp [eH]; ring
theorem capOp_comp {H' : Type} [Group H] [Group H'] (e : H' →* H) (j : GL (Fin n) ℂ →* H') (s u : ℂ) (φ : H → ℂ) :
    capOp (eH s j) u (φ ∘ e) = capOp (eH s (e.comp j)) u φ ∘ e := by
  funext g
  simp only [capOp, Finset.sum_apply, Pi.smul_apply, Function.comp_apply]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  induction List.finRange n generalizing g with
  | nil => rfl
  | cons b L ih =>
    rw [List.foldr_cons, List.foldr_cons, funext ih]
    generalize List.foldr _ φ L = ψ
    simp only [Pi.add_apply, Pi.smul_apply, eH, AutomorphicRepresentationsGL.lieDerivativeAlong, map_mul, MonoidHom.comp_apply]
theorem generatingFunction_shifted_parameter (lam : Fin n → ℂ) : PerelomovPopovGeneratingIdentity (UnitaryWhittaker.pp lam) ((univ.val.map lam).map (· + ((n : ℂ) - 1) / 2)) := by
  have p1 : 1 - PowerSeries.X * PowerSeries.mk (UnitaryWhittaker.pp lam) =
      ∏ i, (1 - PowerSeries.C (lam i + ((n : ℂ) + 1) / 2) * PowerSeries.X) *
        PowerSeries.mk fun j => (lam i + ((n : ℂ) - 1) / 2) ^ j := by
    ext j
    rcases j with _ | j
    · simp [map_prod]
    · simp [PowerSeries.coeff_succ_X_mul, UnitaryWhittaker.pp, PowerSeries.coeff_one]
  have g : ∀ a : ℂ, (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun j => a ^ j) = 1 := by
    intro a; ext j
    rcases j with _ | j
    · simp
    · simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, pow_succ']
  simp only [PerelomovPopovGeneratingIdentity, p1, ppP, Multiset.map_map, Function.comp_def, prod_map_val, ← prod_mul_distrib, add_zero]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_right_comm, mul_assoc, g, mul_one]
  congr 3; ring
theorem capelliOperator_eq_prod_smul {Op : Fin n → Fin n → (H → ℂ) → H → ℂ} {S} (G : IsGeneralLinearLieAction Op S) (hn : 0 < n) (lam : Fin n → ℂ) {f : H → ℂ}
    (hf : S f) (h : ∀ m, gelfandInvariantTrace Op m f = UnitaryWhittaker.pp lam m • f) (u : ℂ) : capOp Op u f = (∏ i, (u + lam i)) • f := by
  let v : G.V := ⟨f, hf⟩
  have hp (m : ℕ) : ∀ a b, (Matrix.of G.E ^ m) a b = MatrixPowerCommutators.pwL G.E m a b := by
    induction m with
    | zero => intro a b; simp [MatrixPowerCommutators.pwL, Matrix.one_apply]
    | succ m ih => intro a b; simp [MatrixPowerCommutators.pwL, pow_succ', Matrix.mul_apply, ih]
  have := congrArg Subtype.val (GelfandCapelliNewton.capelliDet_apply_of_gelfand (E := G.E) G.comm' hn lam v (fun m => Subtype.ext (by
    simp only [Matrix.trace, Matrix.diag, hp, LinearMap.sum_apply, Submodule.coe_sum, G.coe_pwL_eq_pw]; exact h m)) u)
  refine Eq.trans ?_ this
  simp only [capOp, RamanujanSelberg.capelliColumnDet, LinearMap.sum_apply, Submodule.coe_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  refine congrArg ((σ.sign : ℤ) • ·) (?_ : _ = ((List.prod _ : Module.End ℂ G.V) v).1)
  induction List.finRange n with
  | nil => rfl
  | cons b L ih =>
    rw [List.foldr_cons, ih, List.map_cons, List.prod_cons, Module.End.mul_apply]
    generalize (List.prod _ : Module.End ℂ G.V) v = w
    split_ifs
    · rfl
    · rw [zero_smul]; rfl
end gen
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))}
  {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ} {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E} (hI : IsInducedRepresentationElement l z R Φ) (hB : BlockCoefficientsGelfandEigenvalues l R)
  (smR : ∀ (w : AutomorphicRepresentationsGL.RP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g)))
  (smC : ∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g)))
  {τ : K →+* ℂ} (h : ¬ (NumberField.InfinitePlace.mk τ).IsReal) (ℓ : R.B.E →L[ℂ] ℂ)
include hI hB smR smC
theorem gtr_induced_eq_smul (γ : ℕ → ℂ) (hγ : PerelomovPopovGeneratingIdentity γ ((univ.val.bind fun i => ((ρ i).inf τ).map (· + z i)).map (· + ((n : ℂ) - 1) / 2)))
    (m : ℕ) : gelfandInvariantTrace (eH (sg τ) (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h))) m (fun a => ℓ (Φ a)) = γ m • fun a => ℓ (Φ a) := by
  funext a
  choose γb hγb using fun i => exists_generatingIdentity (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2))
  set J : GL (Fin n) ℂ →* AutomorphicRepresentationsGL.GA K (Fin n) := AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h) with hJ
  set k : GL (Fin n) ℂ := a.1.2 (complexPlaceOfEmbedding₃ h) with hk
  set o := a * J k⁻¹ with ho
  have ow : o.1.2 (complexPlaceOfEmbedding₃ h) = 1 := by
    simp [ho, hJ, AutomorphicRepresentationsGL.jC, hk]
  have oJ : o * J k = a := by rw [ho, mul_assoc, ← map_mul]; simp
  have hoΛ : o ∈ BlockDiagonalCommutingPoints l.β J := ⟨o, 1, fun a b hab => by
    have : a ≠ b := fun e => hab (by rw [e])
    simp [Matrix.one_apply, this], by simp, fun g => mul_complexPlaceInclusion_comm (complexPlaceOfEmbedding₃ h) o ow g⟩
  have hs := sign_eq_I_or_neg_I τ
  have hS : SmJ J (fun x => ℓ (Φ (x * J k))) := fun b => by
    have := smoothG_mul_left_right (smC (complexPlaceOfEmbedding₃ h) b ℓ) 1 k
    simpa [hJ, mul_assoc, map_mul] using this
  have hP : ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := ℂ) l.β, ∀ x, (fun x => ℓ (Φ (x * J k))) (J u * x) = (fun x => ℓ (Φ (x * J k))) x := by
    intro u hu x
    simp only [mul_assoc]
    rw [(indLev _ n l ρ z R Φ hI).2.1 (complexPlaceOfEmbedding₃ h) u _ hu]
  obtain ⟨γ', hγ', hm⟩ := hcF (opsInv l.β hs J) l.β.blk (BlockDiagonalCommutingPoints l.β J)
    (fun a b hab f _ hz x hx => (raiseVan n l.β _).2.2.2 (sg τ) J f hz a b hab x hx)
    (fun a b hab f hf x hx => (raiseVan n l.β _).2.1 (sg τ) J f hf.2 a b hab x hx)
    (fun x => ℓ (Φ (x * J k))) ⟨hS, hP⟩
    (fun i t => ∑ j ∈ range (t + 1), (t.choose j : ℂ) * ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i)) ^ (t - j) * γb i j)
    (fun i t x hx => blockInvariant_complex_eq_sum_choose hI hB smR smC h k ℓ i (γb i) (hγb i) t x hx)
  have e : γ' = γ := by
    refine generatingIdentity_unique ?_ hγ
    rw [PerelomovPopovGeneratingIdentity, Multiset.map_bind, multisetProduct_bind, multisetProduct_bind, hγ', ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have : (((ρ i).inf τ).map (· + z i)).map (· + ((n : ℂ) - 1) / 2) =
        (((ρ i).inf τ).map (· + ((l.m i : ℂ) - 1) / 2)).map (· + ((MatrixPowerCommutators.IndicesBeforeBlock l.β.blk i : ℂ) + (z i + halfModulusExponent₃ l i))) := by
      simp only [Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp]
      linear_combination -shiftEq l z i
    rw [this]
    exact genShift (γb i) _ _ (hγb i)
  have h1 := hm m o hoΛ
  have h2 := congrFun ((gtrRt n _ m fun a => ℓ (Φ a)).2 (sg τ) J k hs fun b => smC (complexPlaceOfEmbedding₃ h) b ℓ) o
  rw [h2, oJ, e] at h1
  exact h1
theorem capOp_ind (hn : 0 < n) (u : ℂ) : capOp (eH (sg τ) (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h))) u (fun a => ℓ (Φ a)) =
    ((univ.val.bind fun i => ((ρ i).inf τ).map (· + z i)).map (u + ·)).prod • fun a => ℓ (Φ a) := by
  have hs := indSm K n l ρ z R Φ hI smR smC
  have hc i := card_eq_of_hasGelfandEigenvalues _ τ _ (hB i τ (Φ 1) (hs i 1).1 (hs i 1).2 0)
  have ex (M : Multiset ℂ) (N : ℕ) (hM : M.card = N) : ∃ lam : Fin N → ℂ, univ.val.map lam = M := by
    induction M using Quotient.inductionOn with | _ L => ?_
    obtain rfl : L.length = N := hM
    exact ⟨L.get, by simp⟩
  obtain ⟨lam, hl⟩ := ex (univ.val.bind fun i => ((ρ i).inf τ).map (· + z i)) n (by
    simp only [Multiset.card_bind, Function.comp_def, Multiset.card_map, hc]
    exact ProjectionCommutation.sum_m l)
  rw [capelliOperator_eq_prod_smul ((opsRC n _).2 _ (AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ h)) (sign_eq_I_or_neg_I τ)) hn lam (f := fun a => ℓ (Φ a)) (fun a => smC _ a ℓ)
    (gtr_induced_eq_smul hI hB smR smC h ℓ _ (hl ▸ generatingFunction_shifted_parameter lam)), ← hl, Multiset.map_map]
  rfl
end ArtinSoluble.X.A12.CapelliOperator
