import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.Main
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
section kl
open ArtinAllFields.Ch
variable {R R' M M' N N' : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
  [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N']

theorem rho_kMap {σ : R →+* R'} (ρ : M →ₛₗ[σ] M') (ρ₂ : N →ₛₗ[σ] N') (g : N →ₗ[R] R) (g' : N' →ₗ[R'] R') (h : ∀ w, σ (g w) = g' (ρ₂ w))
    (z : M ⊗[R] N) : ρ (kMap g z) = kMap g' (TensorProduct.map ρ ρ₂ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y w => rw [kMap_tmul, TensorProduct.map_tmul, kMap_tmul, LinearMap.map_smulₛₗ, h]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem kMap_add (g₁ g₂ : N' →ₗ[R'] R') (z : M' ⊗[R'] N') : kMap (g₁ + g₂) z = kMap g₁ z + kMap g₂ z := by
  simp [kMap, LinearMap.lTensor_add]

theorem kMap_smul (a : R') (g : N' →ₗ[R'] R') (z : M' ⊗[R'] N') : kMap (a • g) z = a • kMap g z := by
  simp [kMap, LinearMap.lTensor_smul]

theorem kMap_comp (g : N' →ₗ[R'] R') (P : Module.End R' N') (z : M' ⊗[R'] N') : kMap (g ∘ₗ P) z = kMap g (P.lTensor M' z) := by
  simp [kMap, LinearMap.lTensor_comp]

theorem prod_lTensor {ι : Type} (l : List ι) (g : ι → Module.End R' N') :
    (l.map fun a => (g a).lTensor M').prod = ((l.map g).prod).lTensor M' := by
  induction l with
  | nil => ext; simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, LinearMap.lTensor_mul]

variable [DifferentialGrading M'] [DifferentialGrading N']

theorem sim_kMap_d (hM : IsDifferentialGraded R' M') (hN : IsDifferentialGraded R' N') (h : N' →ₗ[R'] R') :
    ArtinAllFields.Zeta.FrameConstruction.Sim R' (fun z : M' ⊗[R'] N' => kMap (h ∘ₗ hN.dLin) z) fun _ => 0 := by
  obtain ⟨s, hs⟩ := ArtinAllFields.Zeta.FrameConstruction.exists_sign hM
  refine ⟨kMap h ∘ₗ s.rTensor N', fun z => ?_⟩
  induction z using KunnethModels.ind₂ hM hN with
  | of i j y a w _ =>
    have e1 := hs a
    simp only [sub_zero, LinearMap.comp_apply, LinearMap.rTensor_tmul, kMap_tmul, d_tmul hM hN a, map_add, map_zsmul, IsDifferentialGraded.dLin]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e1.1, e1.2, hM.d_smul, map_zsmul]
    rcases neg_one_pow_eq_or ℤ i with k | k <;> simp [k]
  | add x y a b => simp only [map_add, sub_zero] at a b ⊢; rw [a, b]; abel
end kl
open ArtinAllFields.Ch CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta

variable {p n M q r : ℕ} [Fact p.Prime] [NeZero q] {K : Type} [Field K] [NumberField K] (X : Side p K) {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  {B : Blk n M K}

theorem kos_of [NeZero n] {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} {χ : (Af K)ˣ →* Rˣ}
    {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} {𝔟 : Ideal R}
    (hδ : IsChar p S δ) (le : B.V ⊆ S) (cl : IsClassFn S χ)
    (k : Finset (Fin r) → (X.one S (δ (.last n) * χ⁻¹)).Ch →ₗ[R] R) (hk : IsKosFam k (fun a => (δ (.last n) (part S (princ (u a.succ))) : R) - 1))
    (k3 : ∀ cap : Fin r → Module.End (R ⧸ 𝔟) (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch, (∀ a, RankOneChains.IsCap X S 1 (τ a.succ) 1 (cap a)) →
      ∀ J, ∃ (c : ℤˣ) (h : (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch →ₗ[R ⧸ 𝔟] R ⧸ 𝔟), ∀ x,
        Ideal.Quotient.mk 𝔟 (k J x) = c • mass (R ⧸ 𝔟) X S (((J.sort (· ≤ ·)).map cap).prod (RankOneChains.chg X S (δ (.last n) * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1 x)) +
          h (d (RankOneChains.chg X S (δ (.last n) * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1 x)))
    (V : Rep.{0} R (GroupTimesTorus n M K)) (H : Hyp n (R ⧸ 𝔟) X S) (modp : FrameConstruction.Modp H u 0 τ ψ)
    (E : FrameConstruction.Red H.low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).E) (Bf : FrameConstruction.Red (H.edge 1 false).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).B)
    (ρL : (Face.low X S (π0 X S B δ V)).Ch →ₛₗ[Ideal.Quotient.mk 𝔟] H.low.Ch)
    (ρB : (ends X S (πH X S B δ V) {false}).Ch →ₛₗ[Ideal.Quotient.mk 𝔟] (H.edge 1 false).Ch)
    (sE sB : ℤ → ℤˣ)
    (hsign : ∀ J : Finset (Fin r), ∃ s : ℤˣ, ∀ i : ℤ, sE (i + ((deg K * n : ℕ) + J.card)) * ((((deg K * n : ℕ) : ℤ) + J.card) * i + J.card).negOnePow = s * sB i)
    (hE : ∀ i x, E.ρ i x = sE i • ρL ((X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.val i x))
    (hBf : ∀ i x, Bf.ρ i x = sB i • ρB (pre (isStepH X S B δ hδ le V) i x).1)
    (A : (H.edge 1 false).Ch →ₗ[R ⧸ 𝔟] H.low.Ch ⊗[R ⧸ 𝔟] (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch) (hA : IsHom (-(deg K * n : ℕ)) A)
    (hface : ∀ y, TensorProduct.map ρL ((RankOneChains.chg X S (δ (.last n) * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1).comp (twTwo X S δ χ (δ (.last n) * χ⁻¹)))
      (face X S B δ V y) = A (ρB y))
    (c₀ : (R ⧸ 𝔟)ˣ) (hc : FrameConstruction.Sim (R ⧸ 𝔟) A fun x => c₀.val • H.endMap 1 false x) :
    ∀ cB : ArtinAllFields.CyclicPatchedModules.Cap r → Module.End (R ⧸ 𝔟) (H.edge 1 false).Ch, FrameConstruction.EdgeCaps 0 τ cB → ∀ J : Finset (Fin r),
      ∃ (c : (R ⧸ 𝔟)ˣ) (f : (H.edge 1 false).Ch → H.low.Ch), FrameConstruction.Rep Bf E ((deg K * n : ℕ) + J.card) (phi X S B δ hδ le χ _ k V J) f ∧
        FrameConstruction.Sim (R ⧸ 𝔟) f fun x => c.val • H.aug false (((J.sort (· ≤ ·)).map (fun a => cB (some a.succ))).prod x) := by
  intro cB hcB J
  have cyc := modp.cyc
  have hL := RankOneChains.isDifferentialGraded_low_chains H
  have hO : IsDifferentialGraded (R ⧸ 𝔟) (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch := X.valid_sys.isDifferentialGraded₂
  have capE : ∀ a : Fin r, ∃ c₁ : Module.End (R ⧸ 𝔟) (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch,
      IsIteratedBockstein (R ⧸ 𝔟) q (RankOneChains.chg X S (univ (R ⧸ 𝔟) (τ a.succ)) (Cyc.aug (R ⧸ 𝔟) q).toRingHom 1) 1 c₁ := fun a =>
    (RankOneChains.isRed X (modp.quo a.succ).src.1 fun x => ((modp.quo a.succ).chr x).symm).exists_isIteratedBockstein cyc 1
  choose cap₁ hcap₁ using capE
  have isCap : ∀ a, RankOneChains.IsCap X S 1 (τ a.succ) 1 (cap₁ a) := fun a => ⟨_, fun _ => rfl, hcap₁ a⟩
  obtain ⟨c, h, hch⟩ := k3 cap₁ isCap J
  obtain ⟨s, hs⟩ := hsign J
  set P := ((J.sort (· ≤ ·)).map cap₁).prod with hP
  set K' : (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch →ₗ[R ⧸ 𝔟] R ⧸ 𝔟 :=
    (((c : ℤ) : R ⧸ 𝔟) • (mass (R ⧸ 𝔟) X S ∘ₗ P)) + h ∘ₗ hO.dLin with hK'
  have hK : ∀ w, Ideal.Quotient.mk 𝔟 (k J w) = K' (RankOneChains.chg X S (δ (.last n) * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1 w) := fun w => by
    rw [hch w, hK', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, Units.smul_def,
      ← Int.cast_smul_eq_zsmul (R ⧸ 𝔟)]
    rfl
  have e' : δ (.last n) * χ⁻¹ * χ = δ (.last n) := inv_mul_cancel_right _ _
  have core : ∀ (i j : ℤ), j = i + ((deg K * n : ℕ) + J.card) → ∀ y,
      sE j • ρL (((((deg K * n : ℕ) : ℤ) + J.card) * i + J.card).negOnePow • TwistedKoszulComposite X S B δ V χ (δ (.last n) * χ⁻¹) (k J) y) =
        s • kMap K' (A (sB i • ρB y)) := by
    intro i j hj y
    simp only [Units.smul_def]
    rw [map_zsmul, koszulMap_apply₂, rho_kMap ρL ((RankOneChains.chg X S (δ (.last n) * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1).comp (twTwo X S δ χ (δ (.last n) * χ⁻¹)))
        (k J ∘ₗ twTwo X S δ χ (δ (.last n) * χ⁻¹)) K' (fun w => hK _), hface, map_zsmul, map_zsmul, smul_smul, smul_smul]
    congr 1
    rw [hj]
    exact_mod_cast congrArg (fun u : ℤˣ => (u : ℤ)) (hs i)
  refine ⟨Units.map (Int.castRingHom (R ⧸ 𝔟)).toMonoidHom (s * c) * c₀, fun x => s • kMap K' (A x), ?_, ?_⟩
  · intro i j hij x
    have hj : j = i + ((deg K * n : ℕ) + J.card) := by omega
    rw [hE, val_phi hδ le cl e' hk V J hj x, hBf]
    exact core i j hj _
  · have hend := FrameConstruction.hom_end modp.ok false
    have hcapE : ∀ a : Fin r, IsHom (-(1 : ℤ)) (cB (some a.succ)) := fun a => by
      simpa [ArtinAllFields.CyclicPatchedModules.capDeg] using modp.hom_edgeCap hcB (some a.succ)
    have hcap₁H : ∀ a : Fin r, IsHom (-(1 : ℤ)) (cap₁ a) := fun a => by
      simpa using (RankOneChains.isRed X (modp.quo a.succ).src.1 fun x => ((modp.quo a.succ).chr x).symm).isHom_of_isIteratedBockstein cyc (hcap₁ a)
    have endc : ∀ a : Fin r, FrameConstruction.Sim (R ⧸ 𝔟) (fun x => H.endMap 1 false (cB (some a.succ) x))
        fun x => (cap₁ a).lTensor _ (H.endMap 1 false x) :=
      fun a => FrameConstruction.Quo.cap_end (modp.quo a.succ) cyc (by simpa using hcB (some a.succ)) (hcap₁ a)
    have hprod := FrameConstruction.Sim.prod (f := fun x => H.endMap 1 false x) hcapE (fun a => FrameConstruction.hom_lTensor hL hO (hcap₁H a)) endc (J.sort (· ≤ ·))
    have hPH : IsHom (-((J.sort (· ≤ ·)).map fun _ => (1 : ℤ)).sum) P := FrameConstruction.hom_prod fun a _ => hcap₁H a
    have hT : IsHom (-((J.sort (· ≤ ·)).map fun _ => (1 : ℤ)).sum) (FrameConstruction.tot H ∘ₗ P.lTensor _) :=
      FrameConstruction.hom_comp (FrameConstruction.hom_tot modp.ok) (FrameConstruction.hom_lTensor hL hO hPH)
    have s1 : FrameConstruction.Sim (R ⧸ 𝔟) (fun x => FrameConstruction.tot H (P.lTensor _ (A x))) fun x => c₀.val • FrameConstruction.tot H (P.lTensor _ (H.endMap 1 false x)) :=
      (hc.left hT).congr (fun _ => rfl) fun x => by simp only [LinearMap.comp_apply, map_smul]
    have s2 : FrameConstruction.Sim (R ⧸ 𝔟) (fun x => c₀.val • FrameConstruction.tot H (P.lTensor _ (H.endMap 1 false x)))
        fun x => c₀.val • H.aug false (((J.sort (· ≤ ·)).map (fun a => cB (some a.succ))).prod x) :=
      ((hprod.symm.left (FrameConstruction.hom_tot modp.ok)).smul hL c₀.val).congr
        (fun x => by rw [hP, ← prod_lTensor]) fun x => by rw [FrameConstruction.aug_apply]
    have s3 := ((sim_kMap_d hL hO h).right hA).smul hL ((s : ℤ) : R ⧸ 𝔟)
    refine (((s1.trans s2).smul hL (((s * c : ℤˣ) : ℤ) : R ⧸ 𝔟)).add s3).congr (fun x => ?_) fun x => ?_
    · rw [hK', kMap_add, kMap_smul, kMap_comp, smul_add]
      simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul (R ⧸ 𝔟), smul_smul, Units.val_mul, Int.cast_mul]
      rfl
    · simp only [smul_zero, add_zero, Units.coe_map, MonoidHom.coe_coe, Units.val_mul, RingHom.toMonoidHom_eq_coe, eq_intCast,
        mul_smul]
end ArtinAllFieldsProofs.StageKoszulMapReduction
