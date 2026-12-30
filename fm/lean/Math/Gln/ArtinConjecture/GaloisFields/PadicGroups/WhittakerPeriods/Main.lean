import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.WhittakerPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.PeriodFunctional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SmoothIrreducible
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerPeriodBounds
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G) {m : ℕ}

def WhittakerFunctionOfVector₂ {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) : x.G n → ℂ := fun g => Λ (σ.π g a)

theorem Wf_mem {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {Λ : σ.V →ₗ[ℂ] ℂ}
    (h : IsWhittakerFunctional ψ σ Λ) (a : σ.V) : WhittakerFunctionOfVector₂ σ Λ a ∈ σ.Wh ψ := ⟨Λ, a, h, rfl⟩

theorem Wf_tr {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (g : x.G n) :
    (fun z => WhittakerFunctionOfVector₂ σ Λ a (z * g)) = WhittakerFunctionOfVector₂ σ Λ (σ.π g a) := funext fun z => by simp [WhittakerFunctionOfVector₂, map_mul]

theorem per_eq (W₁ W₂ : Q.x.G (m + 1) → ℂ) :
    Q.per W₁ W₂ = LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h : Q.y.G m => W₁ (D1 Q (Q.up h)) * W₂ (D1 Q (Q.up h))) := by
  simp only [QS.per, ev_D1]

theorem per_smul_left (c : ℂ) (W₁ W₂ : Q.x.G (m + 1) → ℂ) :
    Q.per (fun g => c * W₁ g) W₂ = c * Q.per W₁ W₂ := by
  rw [per_eq, per_eq, ← ArtinGaloisProofs.SplitInversionFormula.unipotentQuotientIntegral_const_mul₅]; simp only [mul_assoc]

theorem per_smul_right (c : ℂ) (W₁ W₂ : Q.x.G (m + 1) → ℂ) :
    Q.per W₁ (fun g => c * W₂ g) = c * Q.per W₁ W₂ := by
  rw [per_eq, per_eq, ← ArtinGaloisProofs.SplitInversionFormula.unipotentQuotientIntegral_const_mul₅]; simp only [mul_left_comm]

theorem phi_zero (W₁ W₂ : Q.x.G (m + 1) → ℂ) {s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K} (hs : s.det = 0) :
    Q.SplitTestFunctionOfWhittaker W₁ W₂ s = 0 := by
  have h : (fun a : Q.x.G (m + 1) => LocalCorrespondence.ev W₂ (a.val * s)) = fun _ => (0 : ℂ) * 0 := by
    funext a
    rw [LocalCorrespondence.ev, dif_neg (by simp [Matrix.det_mul, hs]), zero_mul]
  rw [QS.SplitTestFunctionOfWhittaker, h, per_smul_right, zero_mul]

theorem phi_eq (σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (W₁ : Q.x.G (m + 1) → ℂ) (Λ : σ₂.V →ₗ[ℂ] ℂ) (b : σ₂.V) (g : Q.x.G (m + 1)) :
    Q.SplitTestFunctionOfWhittaker W₁ (WhittakerFunctionOfVector₂ σ₂ Λ b) g.val = Q.per W₁ (WhittakerFunctionOfVector₂ σ₂ Λ (σ₂.π g b)) := by
  have h : (fun a : Q.x.G (m + 1) => LocalCorrespondence.ev (WhittakerFunctionOfVector₂ σ₂ Λ b) (a.val * g.val)) = WhittakerFunctionOfVector₂ σ₂ Λ (σ₂.π g b) := by
    funext a
    rw [← Units.val_mul, LocalCorrespondence.LocalFunctionalEquation.ev_val]
    simp [WhittakerFunctionOfVector₂, map_mul]
  rw [QS.SplitTestFunctionOfWhittaker, h]

def periodBilinForm (hS : SupercuspidalWhittakerMirabolicSupport) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} (hs : σ₁.SC) {ψ : AddChar Q.x.K Circle}
    {Λ₁ : σ₁.V →ₗ[ℂ] ℂ} {Λ₂ : σ₂.V →ₗ[ℂ] ℂ} (h₁ : IsWhittakerFunctional Q.D.ψ σ₁ Λ₁) (h₂ : IsWhittakerFunctional ψ σ₂ Λ₂) :
    σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ := by
  have hn : ∀ a b, Nice Q.Dy (fun g : Q.y.G m => WhittakerFunctionOfVector₂ σ₁ Λ₁ a (D1 Q (Q.up g)) * WhittakerFunctionOfVector₂ σ₂ Λ₂ b (D1 Q (Q.up g))) := fun a b => by
    simpa only [ev_D1] using nice Q hS hs (Wf_mem h₁ a) (Wf_mem h₂ b)
  refine LinearMap.mk₂ ℂ (fun a b => Q.per (WhittakerFunctionOfVector₂ σ₁ Λ₁ a) (WhittakerFunctionOfVector₂ σ₂ Λ₂ b)) (fun a a' b => ?_) (fun c a b => ?_)
    (fun a b b' => ?_) (fun c a b => ?_)
  · simp only [per_eq]
    rw [← unipotentQuotientIntegral_add₂ (hn a b) (hn a' b)]
    simp [WhittakerFunctionOfVector₂, add_mul]
  · show _ = c * _
    rw [← per_smul_left]
    unfold WhittakerFunctionOfVector₂; simp
  · simp only [per_eq]
    rw [← unipotentQuotientIntegral_add₂ (hn a b) (hn a b')]
    simp [WhittakerFunctionOfVector₂, mul_add]
  · show _ = c * _
    rw [← per_smul_right]
    unfold WhittakerFunctionOfVector₂; simp

theorem periodBilinForm_apply (hS : SupercuspidalWhittakerMirabolicSupport) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} (hs : σ₁.SC) {ψ : AddChar Q.x.K Circle}
    {Λ₁ : σ₁.V →ₗ[ℂ] ℂ} {Λ₂ : σ₂.V →ₗ[ℂ] ℂ} (h₁ : IsWhittakerFunctional Q.D.ψ σ₁ Λ₁) (h₂ : IsWhittakerFunctional ψ σ₂ Λ₂) (a : σ₁.V) (b : σ₂.V) :
    periodBilinForm Q hS hs h₁ h₂ a b = Q.per (WhittakerFunctionOfVector₂ σ₁ Λ₁ a) (WhittakerFunctionOfVector₂ σ₂ Λ₂ b) := rfl

theorem periodBilinForm_invariant (hS : SupercuspidalWhittakerMirabolicSupport) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} (hs : σ₁.SC) (hD : Q.Dist σ₁ σ₂)
    {Λ₁ : σ₁.V →ₗ[ℂ] ℂ} {Λ₂ : σ₂.V →ₗ[ℂ] ℂ} (h₁ : IsWhittakerFunctional Q.D.ψ σ₁ Λ₁) (h₂ : IsWhittakerFunctional Q.D.ψ⁻¹ σ₂ Λ₂)
    (g : Q.x.G (m + 1)) (a : σ₁.V) (b : σ₂.V) :
    periodBilinForm Q hS hs h₁ h₂ (σ₁.π g a) (σ₂.π g b) = periodBilinForm Q hS hs h₁ h₂ a b := by
  obtain ⟨h, rfl⟩ := up_surj Q g
  simp only [periodBilinForm_apply, ← Wf_tr]
  exact hD _ (Wf_mem h₁ a) _ (Wf_mem h₂ b) h

theorem ell_of_isCInd_of_irreducible_charpoly {x : LocalCorrespondence.LF} {n e : ℕ} {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ}
    {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {L : Lam x n} {σ : LocalCorrespondence.Irr x n} (he : 2 ≤ e) (hu : RamanujanSelberg.Unif x.v ϖ)
    (hψ : ψ₀ ≠ 1) (hβ : Irreducible β.charpoly) (hL : L.Has e ϖ ψ₀ β) (hc : IsCInd σ L) : ArtinGalois.EllipticPrimeRank.Ell e σ := by
  obtain ⟨a, ha, hθ⟩ := hL
  obtain ⟨T, hT, hr, hp⟩ := hc
  obtain ⟨v, hv⟩ : ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L a ∈ Set.range T := by rw [hr]; exact ArtinGaloisProofs.a5_e1b.Fa_mem_cIndSet L a
  refine ⟨he, ϖ, ψ₀, β, v, hu, hψ, hβ, fun h0 => ?_, fun X g hg => hT (funext fun y => ?_)⟩
  · have h3 := congrFun hv 1
    simp only [h0, map_zero, Pi.zero_apply, ArtinGaloisProofs.a5_e1b.CosetSupportedFunction] at h3
    rw [if_pos (ArtinGaloisProofs.a5_e1b.mem_centreCompact_of_mem_integralGL (one_mem _)), L.one, LinearMap.id_apply] at h3
    exact ha h3.symm
  · have hg' : InCongruenceSubgroup₂ ϖ (e - 1) X g := hg
    have hz : g ∈ CenterMulIntegralPoints x n := ArtinGaloisProofs.a5_e1b.mem_ZK_of_inKm hu (by omega) hg'
    rw [hp, map_smul, Pi.smul_apply, hv]
    show ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L a (y * g) = thetaV ψ₀ β X • ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L a y
    unfold ArtinGaloisProofs.a5_e1b.CosetSupportedFunction
    by_cases hy : y ∈ CenterMulIntegralPoints x n
    · rw [if_pos (ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem hy hz), if_pos hy, ArtinGaloisProofs.a5_e1b.rho_mul L hy hz, hθ X g hg', map_smul]
    · have : y * g ∉ CenterMulIntegralPoints x n := fun h2 => hy (by
        have := ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem h2 (ArtinGaloisProofs.a5_e1b.centreCompact_inv_mem hz)
        rwa [mul_assoc, mul_inv_cancel, mul_one] at this)
      rw [if_neg this, if_neg hy, smul_zero]

theorem conj_unit {x : LocalCorrespondence.LF} {n e : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (he : 1 ≤ e) (t : x.G n)
    (X : Matrix (Fin n) (Fin n) x.K) (hX : ∀ i j, ‖X i j‖ ≤ 1) :
    ∃ g : x.G n, g.val = t.val * (1 + ((ϖ : x.K) ^ e) • X) * (t⁻¹).val := by
  let X' : IntegralLocalMatrix x n := fun i j => ⟨X i j, Valued.toNormedField.norm_le_one_iff.1 (hX i j)⟩
  let M : Matrix (Fin n) (Fin n) (ArtinGaloisProofs.a5_e1b.O x) := 1 + (ArtinGaloisProofs.a5_e1b.pO hu) ^ e • X'
  have hres : (IsLocalRing.residue (ArtinGaloisProofs.a5_e1b.O x)).mapMatrix M = 1 := by
    ext i j
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, map_pow, ArtinGaloisProofs.a5_e1b.residue_uniformizer_eq_zero hu, zero_pow (by omega : e ≠ 0), zero_mul, add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hdet : IsLocalRing.residue (ArtinGaloisProofs.a5_e1b.O x) M.det ≠ 0 := by
    rw [RingHom.map_det, hres, Matrix.det_one]; exact one_ne_zero
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hdet)
  have hv : (GeneralLinearGroup.map (ArtinGaloisProofs.a5_e1b.ιO x) hM.unit).val = 1 + ((ϖ : x.K) ^ e) • X := by
    rw [ArtinGaloisProofs.a5_e1b.map_val]
    show M.map _ = _
    rw [ArtinGaloisProofs.a5_e1b.map_one_add, ArtinGaloisProofs.a5_e1b.coe_pO_eq_uniformizer]
    rfl
  exact ⟨t * GeneralLinearGroup.map (ArtinGaloisProofs.a5_e1b.ιO x) hM.unit * t⁻¹, by rw [Units.val_mul, Units.val_mul, hv]⟩

theorem main (hW : CompactInductionWhittakerVector) (hDu : DualCompactInductionWhittakerVector) (hP : PairCIndSt) (hU : WhittakerFunctionalUnique) (hS : SupercuspidalWhittakerMirabolicSupport) (hE : EllipticLevelIsSupercuspidal) : DeepMatrixCoefficient := by
  intro F k _ _ _ _ _ G Q m e ϖ ψ₀ β L σ₁ σ₂ he hu hψ hβ hL hc hg hD hun _ _
  have hs : σ₁.SC := hE _ _ e σ₁ (by omega) (ell_of_isCInd_of_irreducible_charpoly he hu hψ hβ hL hc)
  have hu0 : PsiUnr Q.D.ψ := hun.1
  obtain ⟨T, hT, hr, hp⟩ := hc
  obtain ⟨t, Λ₁, v₁, a, P, ⟨d, hd, hrat⟩, hΛ₁, hone, hsupp, hval, hPa, hψu, hfix⟩ :=
    hW _ Q.D (m + 1) e ϖ ψ₀ β L σ₁ T (by omega) he hu hψ hβ hL hu0 hT hr hp
  have hdi : (t⁻¹).val = Matrix.diagonal (fun i => ((d i)⁻¹ : Q.x.K)) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hd, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    exact mul_inv_cancel₀ (d i).ne_zero
  have hc' : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := by rw [← Q.hDm.1]; exact Q.Dm.cont
  have hne' : (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) ≠ 1 := by rw [← Q.hDm.1]; exact Q.Dm.ne
  obtain ⟨W0, ⟨Λ₀, b₀, hΛ₀, rfl⟩, hW0⟩ := hg _ hc' hne'
  have h0 : Λ₀ ≠ 0 := fun h => hW0 (funext fun g => by simp [h])
  let B := periodBilinForm Q hS hs hΛ₁ (show IsWhittakerFunctional Q.D.ψ⁻¹ σ₂ Λ₀ from hΛ₀)
  have hinv : ∀ g a b, B (σ₁.π g a) (σ₂.π g b) = B a b := fun g a b => periodBilinForm_invariant Q hS hs hD hΛ₁ hΛ₀ g a b
  have key : ∀ (Λ : σ₂.V →ₗ[ℂ] ℂ) (c : ℂ), Λ = c • Λ₀ → ∀ (b : σ₂.V) (g : Q.x.G (m + 1)),
      Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁) (WhittakerFunctionOfVector₂ σ₂ Λ b) g.val = c * B v₁ (σ₂.π g b) := by
    intro Λ c hc b g
    rw [phi_eq, hc]
    show _ = c * Q.per _ _
    rw [← per_smul_right]
    rfl
  have hW1 : WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁ 1 = 1 := by simp [WhittakerFunctionOfVector₂, hone]
  by_cases hB : B = 0
  · obtain ⟨g, hg0⟩ : ∃ g, Λ₀ (σ₂.π g b₀) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hW0 (funext fun g => by simpa using hn g)
    let b := (Λ₀ (σ₂.π g b₀))⁻¹ • σ₂.π g b₀
    have hz : ∀ s, Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁) (WhittakerFunctionOfVector₂ σ₂ Λ₀ b) s = 0 := fun s => by
      by_cases hs0 : s.det = 0
      · exact phi_zero Q _ _ hs0
      · have := key Λ₀ 1 (one_smul ℂ Λ₀).symm b (GeneralLinearGroup.mkOfDetNeZero s hs0)
        rw [hB] at this
        simpa using this
    refine ⟨_, Wf_mem hΛ₁ v₁, _, Wf_mem hΛ₀ b, hW1, by simp [WhittakerFunctionOfVector₂, b, hg0], d, hrat, fun s h => absurd (hz s) h,
      fun s X _ => ?_⟩
    simp only [hz, and_self]
  · obtain ⟨T₂, hT₂, hr₂, hp₂, hpair⟩ :=
      hP _ (m + 1) e ϖ ψ₀ β L σ₁ σ₂ T B (by omega) he hu hψ hβ hL hT hr hp hB hinv
    obtain ⟨Λ₂, v₂, c₂, hc₂, hΛ₂, hone₂, hsupp₂, hval₂, hfix₂⟩ :=
      hDu _ Q.D (m + 1) e ϖ ψ₀ β L σ₂ T₂ t a P (by omega) he hu hψ hβ hL hu0 hT₂ hr₂ hp₂ hPa hψu
    obtain ⟨c, hc⟩ := hU _ _ hc' hne' _ σ₂ Λ₀ Λ₂ hΛ₀ hΛ₂ h0
    refine ⟨_, Wf_mem hΛ₁ v₁, _, Wf_mem hΛ₂ v₂, hW1, by simp [WhittakerFunctionOfVector₂, hone₂], d, hrat, fun s hne => ?_, fun s X hX => ?_⟩
    · have hs0 : s.det ≠ 0 := fun h => hne (phi_zero Q _ _ h)
      obtain ⟨gs, rfl⟩ : ∃ gs : Q.x.G (m + 1), gs.val = s := ⟨GeneralLinearGroup.mkOfDetNeZero s hs0, rfl⟩
      rw [key Λ₂ c hc, hpair v₁ _ {t⁻¹} (by simp) (fun g h => ⟨t⁻¹, Finset.mem_singleton_self _, hsupp g h⟩),
        Finset.sum_singleton, hp₂, hval] at hne
      have hne2 : T₂ v₂ (t⁻¹ * gs) ≠ 0 := fun h => hne (by simp [h])
      obtain ⟨k, ⟨z, k₀, hk₀, rfl⟩, hk⟩ := hsupp₂ _ hne2
      refine ⟨z, k₀.val, hk₀.1, ?_⟩
      have : gs = t * (RamanujanSelberg.blockScalarDiagonal (m + 1) z * k₀ * t⁻¹) := by rw [← hk]; group
      rw [this, Units.val_mul, Units.val_mul, Units.val_mul, ArtinGaloisProofs.a5_e1b.scalarMatrix_val_eq_smul, hdi, hd, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    · obtain ⟨g, hgv⟩ := conj_unit hu (by omega : 1 ≤ e) t X hX
      rw [← hdi, ← hd, ← hgv]
      by_cases hs0 : s.det = 0
      · simp [phi_zero Q _ _ hs0, phi_zero Q, Matrix.det_mul, hs0]
      · obtain ⟨gs, rfl⟩ : ∃ gs : Q.x.G (m + 1), gs.val = s := ⟨GeneralLinearGroup.mkOfDetNeZero s hs0, rfl⟩
        dsimp only
        rw [← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul, key Λ₂ c hc, key Λ₂ c hc, key Λ₂ c hc]
        refine ⟨?_, ?_⟩
        · congr 1
          conv_rhs => rw [← hinv g⁻¹]
          rw [show σ₁.π g⁻¹ v₁ = v₁ from ?_, map_mul]
          · rfl
          · conv_lhs => rw [← hfix X g hX hgv]
            rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        · rw [map_mul, Module.End.mul_apply, hfix₂ X g hX hgv]

end ArtinGaloisProofs.WhittakerPeriodBounds

theorem ArtinGalois.EllipticWhittakerLocal.deepMatrixCoefficientOfPairing_holds : ArtinGalois.EllipticWhittakerLocal.DeepMatrixCoefficientOfPairing := by
  unfold ArtinGalois.EllipticWhittakerLocal.DeepMatrixCoefficientOfPairing
  exact ArtinGaloisProofs.WhittakerPeriodBounds.main
