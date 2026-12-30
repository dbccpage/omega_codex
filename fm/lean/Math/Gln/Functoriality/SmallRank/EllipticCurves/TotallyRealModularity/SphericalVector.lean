import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CasimirEigenvalue
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.JacquetShalikaExponents
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
section
open scoped Classical
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity
open AutomorphicRepresentationsGL (Cusp Hecke)
namespace Up
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃ mem_integralGL_iff_norm_det)
open AdelicSymplecticBasics (Pl Fv)

theorem orbit_sum {H : Type} [Group H] {U : Subgroup H} {t : H} {ι : Type} [Fintype ι] (a : ι → H) (f : H → ℂ)
    (hf : ∀ x, ∀ k ∈ U, f (x * k) = f x) (hc : ∀ k ∈ U, ∃ i, (a i)⁻¹ * (k * t) ∈ U)
    (hi : ∀ i, ∃ k ∈ U, (a i)⁻¹ * (k * t) ∈ U) (hj : ∀ i i', (a i)⁻¹ * a i' ∈ U → i = i') :
    ∑ᶠ h ∈ MulAction.orbit U (t : H ⧸ U), f h.out = ∑ i, f (a i) := by
  have e : MulAction.orbit U (t : H ⧸ U) = ↑(Finset.univ.image fun i => ((a i : H) : H ⧸ U)) := by
    ext c
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨i, h⟩ := hc k.1 k.2
      exact ⟨i, QuotientGroup.eq.2 h⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk, h⟩ := hi i
      exact ⟨⟨k, hk⟩, (QuotientGroup.eq.2 h).symm⟩
  rw [e, finsum_mem_coe_finset, Finset.sum_image fun i _ i' _ h => hj i i' (QuotientGroup.eq.1 h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m : (a i)⁻¹ * ((a i : H) : H ⧸ U).out ∈ U := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have e2 : ((a i : H) : H ⧸ U).out = a i * ((a i)⁻¹ * ((a i : H) : H ⧸ U).out) := by group
  rw [e2, hf _ _ m]

variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem diagonal_one_eq_diag (ϖ : (Fv F v)ˣ) : (RamanujanSelberg.blockScalarDiagonal 1 ϖ : GL (Fin 2) (Fv F v)) = GT.diag ϖ 1 := Units.ext (by
  ext a b; fin_cases a <;> fin_cases b <;> simp [RamanujanSelberg.blockScalarDiagonal, GT.diag])

def wm : GL (Fin 2) (Fv F v) := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩

theorem weylElement_mem_integralGL₂ : (wm : GL (Fin 2) (Fv F v)) ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨GT.HeckeCosetMatrices.int2 (by simp) (by simp) (by simp) (by simp), by simp [wm, det_fin_two]⟩

section
variable {ι : Type} [Fintype ι] {b : ι → Fv F v} {ϖ : (Fv F v)ˣ}
theorem cov (hr : GT.Reps b) (hϖ : GT.Unif ϖ) {k : GL (Fin 2) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) :
    ∃ o, (GT.HeckeCosetMatrices.al ϖ b o)⁻¹ * (k * GT.diag ϖ 1) ∈ IntegralGLSubgroup v (Fin 2) := by
  have ht : IsIntegralMatrix₃ v (GT.diag ϖ 1 : GL (Fin 2) (Fv F v)).val := by
    show IsIntegralMatrix₃ v !![(ϖ : Fv F v), 0; 0, ((1 : (Fv F v)ˣ) : Fv F v)]
    exact GT.HeckeCosetMatrices.int2 hϖ.1.le (by simp) (by simp) (by simp)
  have hd : ‖(GT.diag ϖ 1 : GL (Fin 2) (Fv F v)).val.det‖ = ‖(ϖ : Fv F v)‖ := by
    show ‖(!![(ϖ : Fv F v), 0; 0, ((1 : (Fv F v)ˣ) : Fv F v)]).det‖ = _
    simp [det_fin_two]
  refine GT.HeckeCosetMatrices.cex hr hϖ _ ?_ ?_
  · rw [Units.val_mul]; exact (mem_integralGL_iff_norm_det.1 hk).1.mul ht
  · rw [Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 hk).2, hd, one_mul]
theorem ins (hr : GT.Reps b) (o : Option ι) :
    ∃ k ∈ IntegralGLSubgroup v (Fin 2), (GT.HeckeCosetMatrices.al ϖ b o)⁻¹ * (k * GT.diag ϖ 1) ∈ IntegralGLSubgroup v (Fin 2) := by
  cases o with
  | none =>
    refine ⟨wm, weylElement_mem_integralGL₂, ?_⟩
    have : (GT.HeckeCosetMatrices.al ϖ b none)⁻¹ * (wm * GT.diag ϖ 1) = wm := by
      refine Units.ext ?_
      rw [GT.HeckeCosetMatrices.al_none_inv_mul_val]
      ext i j; fin_cases i <;> fin_cases j <;> simp [wm, GT.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; exact weylElement_mem_integralGL₂
  | some i =>
    refine ⟨GT.n (b i), GT.Loc.n_mem_K (hr.1 i), ?_⟩
    have : GT.HeckeCosetMatrices.al ϖ b (some i) = GT.n (b i) * GT.diag ϖ 1 := rfl
    rw [this, inv_mul_cancel]
    exact one_mem _
end

theorem jFin_eq : (RamanujanSelberg.finitePlaceEmbedding v : GL (Fin 2) (Fv F v) →* RamanujanSelberg.G F 2) = GT.jFin v := rfl

theorem hecke_sum {ι : Type} [Fintype ι] {b : ι → Fv F v} (hr : GT.Reps b) {ϖ : (Fv F v)ˣ} (hϖ : GT.Unif ϖ) {φ : GT.G F → ℂ}
    (hf : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ∀ g, φ (g * GT.jFin v k) = φ g) (g : GT.G F) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal 1 ϖ) φ g = ∑ o, φ (g * GT.jFin v (GT.HeckeCosetMatrices.al ϖ b o)) := by
  have hK : RamanujanSelberg.KO v 2 = IntegralGLSubgroup v (Fin 2) := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  rw [RamanujanSelberg.hecke, diagonal_one_eq_diag, jFin_eq]
  refine orbit_sum (U := RamanujanSelberg.KO v 2) (t := GT.diag ϖ 1) (GT.HeckeCosetMatrices.al ϖ b) (fun x => φ (g * GT.jFin v x)) ?_ ?_ ?_ ?_
  · intro x k hk
    show φ (g * GT.jFin v (x * k)) = _
    rw [map_mul, ← mul_assoc]
    exact hf k (hK ▸ hk) _
  · intro k hk
    rw [hK] at hk ⊢
    exact cov hr hϖ hk
  · intro o
    rw [hK]
    exact ins hr o
  · intro i i' h
    rw [hK] at h
    exact GT.HeckeCosetMatrices.eq_of_heckeMatrix_coset_eq hr hϖ h

theorem hecke_eq {ϖ : (Fv F v)ˣ} (hϖ : GT.Unif ϖ) {φ : GT.G F → ℂ}
    (hf : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ∀ g, φ (g * GT.jFin v k) = φ g) (g : GT.G F) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal 1 ϖ) φ g = GT.heckeT v ϖ φ g := by
  obtain ⟨-, -, -, ⟨hfin, hr⟩, -⟩ := GT.locF F v
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hr' := hr
  rw [hecke_sum hr' hϖ hf, Fintype.sum_option]
  simp only [GT.heckeT, GT.heckeU, finsum_eq_sum_of_fintype]
  rw [add_comm]
  rfl

theorem inf_wt (π : Cusp F (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (τ : F →+* ℂ) (h : (InfinitePlace.mk τ).IsReal) :
    π.inf τ = {1 / 2, -1 / 2} := by
  rw [AutomorphicRepresentationsGL.Cusp.inf, dif_pos h, hW.2 ⟨_, h⟩]
  simp [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.restrictRealParameterToComplex]

theorem esymm_one (s : Multiset ℂ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]

theorem lev_open {e : GT.G F ≃ₜ* GT.AdelicGLTwo₄ F} (hE : GT.IsE e) {π : Cusp F (Fin 2)} {ψ : GT.AdelicGLTwo₄ F → ℂ} (h : ψ ∈ π.fin) :
    IsOpen {k | ∀ g, (fun g => ψ (e g)) (g * GT.jAf k) = (fun g => ψ (e g)) g} := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨U, hU, hf⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, h.1⟩) h
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := GT.ModerateCuspFormSmoothing.lv fun g => ψ (e g)) (fun u hu g => by
    show ψ (e (g * GT.jAf u)) = ψ (e g)
    rw [map_mul, GT.ModerateCuspFormSmoothing.e_jAf hE]
    exact hf u hu _) hU
end Up

theorem upC : ExistsSphericalFixedVector := by
  intro F _ _ _ π hW hC
  have hU := hW.1
  obtain ⟨e, hE⟩ := GT.isoA F
  have hE' : RamanujanSelberg.IsAdelicModelComparison (n := 2) e := hE
  obtain ⟨ψ, hψ, h0, hk⟩ := RamanujanSelberg.upV F 2 π
  have hcb := GT.bdd F π hU ψ hψ h0
  obtain ⟨-, hjF, -, -, -⟩ := GT.isoB F e hE
  obtain ⟨-, -, -, -, -, hz⟩ := RamanujanSelberg.isoB F 2 e hE'
  refine ⟨fun g => ψ (e g), ⟨GT.isoD GT.isoB GT.sanDom F e ψ hE hcb, ?_, ?_⟩, Up.lev_open hE hψ, ?_⟩
  · intro z g
    obtain ⟨z', hz'⟩ := hz z
    have d : (RamanujanSelberg.blockScalarDiagonal 2 z : GL (Fin 2) (GT.Ad F)) = GT.diag z z := Units.ext (by
      ext a b; fin_cases a <;> fin_cases b <;> simp [RamanujanSelberg.blockScalarDiagonal, GT.diag])
    show ψ (e (GT.diag z z * g)) = ψ (e g)
    rw [map_mul, ← d, hz', hC ψ hψ.1 z' (e g)]
    simp [Hecke.one]
  · intro w hw
    obtain ⟨τ, rfl⟩ : ∃ τ, w = InfinitePlace.mk τ := ⟨w.embedding, (InfinitePlace.mk_embedding w).symm⟩
    have hI := (RamanujanSelberg.infE RamanujanSelberg.isoB F 2 e ψ τ _ hE').2 (RamanujanSelberg.fin_inf F 2 π ψ hψ τ)
    rw [Up.inf_wt π hW τ hw] at hI
    have h1 := hI.1 (ringEquivRealOfIsReal hw)
    exact ⟨h1.2.1, Up.casimir_eq_zero_of_infinitesimalCharacter _ h1⟩
  · intro v hs
    obtain ⟨-, hu, -, -, hK⟩ := GT.locF F v
    have hfix : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, (fun g => ψ (e g)) (g * GT.jFin v k) = ψ (e g) := fun k hk' g => by
      show ψ (e (g * GT.jFin v k)) = ψ (e g)
      rw [map_mul, hjF]
      exact congrFun (hk v hs k hk') (e g)
    refine ⟨fun k g => hfix _ ((hK _).2 ⟨k, rfl⟩) g, fun ϖ hϖ g => ?_⟩
    rw [← Up.hecke_eq ((hu ϖ).2.2 hϖ) hfix g]
    obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v
    obtain ⟨α, hα⟩ := hsph.1 hs
    have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v α hα ψ hψ (hk v hs) ϖ hϖ 1 (by norm_num) (e g)
    rw [hsat α hα, ← Up.esymm_one]
    have e1 : ∀ k, e (g * RamanujanSelberg.finitePlaceEmbedding v k) = e g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k := fun k => by
      rw [map_mul]; exact congrArg _ (hjF v k)
    simp only [RamanujanSelberg.hecke, e1]
    rw [h]
    have q1 : RamanujanSelberg.q v = (TotallyRealModularity.q v : ℝ) := rfl
    rw [q1]
    simp
end TotallyRealModularity
end
end
section
open NumberField Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CentralCharacterSatake
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {K : Type} [Field K] [NumberField K]
theorem dim_pos (c : SymmetricPowerDeduction.RI) : 1 ≤ SymmetricPowerDeduction.RI.dim c := by
  rcases c with c | c <;> simp [SymmetricPowerDeduction.RI.dim]
theorem dim_sum_zero {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 0) : φ = 0 := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ _ =>
    have := dim_pos a.1
    simp only [Multiset.map_cons, Multiset.sum_cons] at h
    omega
theorem dim_sum_one {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 1) :
    ∃ c x, φ = {(.inl c, x)} := by
  induction φ using Multiset.induction_on with
  | empty => simp at h
  | cons a φ _ =>
    simp only [Multiset.map_cons, Multiset.sum_cons] at h
    obtain ⟨c | c, x⟩ := a
    · have h' : 1 + (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 1 := h
      have e : φ = 0 := dim_sum_zero (by omega)
      exact ⟨c, x, by simp [e]⟩
    · have h' : 2 + (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 1 := h
      omega
theorem dim_sum_two {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 2) :
    (∃ c x, φ = {(.inr c, x)}) ∨ ∃ c c' x x', φ = (.inl c, x) ::ₘ {(.inl c', x')} := by
  induction φ using Multiset.induction_on with
  | empty => simp at h
  | cons a φ _ =>
    simp only [Multiset.map_cons, Multiset.sum_cons] at h
    obtain ⟨c | c, x⟩ := a
    · have h' : 1 + (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 2 := h
      obtain ⟨c', x', e⟩ := dim_sum_one (φ := φ) (by omega)
      exact Or.inr ⟨c, c', x, x', by rw [e]⟩
    · have h' : 2 + (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 2 := h
      have e : φ = 0 := dim_sum_zero (by omega)
      exact Or.inl ⟨c, x, by simp [e]⟩
theorem parR_dim (π : Cusp K (Fin 2)) (w) : ((π.parR w).map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 2 := by
  obtain ⟨β, a, ε, h1, -, h2, -⟩ := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
  rw [h2, Multiset.map_map]
  show ∑ i, SymmetricPowerDeduction.RI.dim (a i).1 = 2
  simp_rw [← h1]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk)]
  simp
theorem inf_real (π : Cusp K (Fin 2)) (w : RP K) :
    π.inf w.1.embedding = pz (restrictRealParameterToComplex (π.parR w)) := by
  have hr : (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [InfinitePlace.mk_embedding]; exact w.2
  have e : (⟨_, hr⟩ : RP K) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  rw [Cusp.inf, dif_pos hr, e]
theorem pz_resRC_inr (c : ℕ+ × ℝ) (x : ℝ) : pz (restrictRealParameterToComplex {((.inr c : SymmetricPowerDeduction.RI), x)}) =
    ((x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) ::ₘ {(x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2} := by
  simp [pz, restrictRealParameterToComplex, sub_eq_add_neg, neg_div]
theorem pz_resRC_inl_pair (c c' : Bool × ℝ) (x x' : ℝ) : pz (restrictRealParameterToComplex (((.inl c : SymmetricPowerDeduction.RI), x) ::ₘ {((.inl c' : SymmetricPowerDeduction.RI), x')})) =
    ((x : ℂ) + c.2 * I) ::ₘ {(x' : ℂ) + c'.2 * I} := by
  simp [pz, restrictRealParameterToComplex]
theorem pz_resRC_weightTwo_eq : pz (restrictRealParameterToComplex {((.inr (1, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))}) = ({1 / 2, -1 / 2} : Multiset ℂ) := by
  rw [pz_resRC_inr]
  norm_num [neg_div]
theorem weightTwo_iff_infinitesimalCharacter [IsTotallyReal K] (π : Cusp K (Fin 2)) (hu : π.Unitary) :
    QuaternionJacquetLanglands.IsWeightTwo π ↔ ∀ τ, π.inf τ = {1 / 2, -1 / 2} := by
  constructor
  · rintro ⟨-, h⟩ τ
    have hr : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
    rw [Cusp.inf, dif_pos hr, h, pz_resRC_weightTwo_eq]
  · intro h
    refine ⟨hu, fun w => ?_⟩
    have hz := RamanujanSelberg.JacquetShalikaExponentZero.expR (K := K) ⟨⟨2, π⟩, two_pos, hu⟩ (fun τ z hz => by
      have : z ∈ ({1 / 2, -1 / 2} : Multiset ℂ) := h τ ▸ hz
      simp at this
      rcases this with rfl | rfl
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩) w
    have hw := h w.1.embedding
    rw [inf_real] at hw
    rcases dim_sum_two (parR_dim π w) with ⟨c, x, e⟩ | ⟨c, c', x, x', e⟩
    · obtain rfl : x = 0 := hz (.inr c, x) (by rw [e]; simp)
      rw [e, pz_resRC_inr] at hw
      have s := congrArg Multiset.sum hw
      have m : ((0 : ℝ) : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2 ∈ ({1 / 2, -1 / 2} : Multiset ℂ) := hw ▸ by simp
      have t0 : c.2 = 0 := by
        have := congrArg Complex.im s
        simp at this
        linarith
      have k1 : (c.1 : ℕ) = 1 := by
        have p := c.1.pos
        have p' : (0 : ℝ) < (c.1 : ℕ) := by exact_mod_cast p
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
        rcases m with m | m
        · have := congrArg Complex.re m
          simp at this
          have e2 : ((c.1 : ℕ) : ℝ) = 1 := by linarith
          exact_mod_cast e2
        · have := congrArg Complex.re m
          simp at this
          linarith
      have ec : c = (1, 0) := Prod.ext (PNat.eq k1) t0
      rw [e, ec]
    · have m : (1 / 2 : ℂ) ∈ pz (restrictRealParameterToComplex (π.parR w)) := hw ▸ by simp
      rw [e, pz_resRC_inl_pair] at m
      have x0 := hz (.inl c, x) (by rw [e]; simp)
      have x1 := hz (.inl c', x') (by rw [e]; simp)
      simp only at x0 x1
      subst x0 x1
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at m
      rcases m with m | m <;> simpa using congrArg Complex.re m
end TotallyRealModularity.CentralCharacterSatake
end
end
section
namespace TotallyRealModularity
theorem cc : CentralCharacterFromSatake := fun _ _ _ _ π _ _ h => CentralCharacterSatake.cc0 π h
theorem weightTwoIffInfinitesimalCharacter_holds : WeightTwoIffInfinitesimalCharacter := fun _ _ _ _ π hu => CentralCharacterSatake.weightTwo_iff_infinitesimalCharacter π hu
end TotallyRealModularity
end
