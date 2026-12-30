import Gln.ArtinConjecture.GaloisFields.LFunctions.BrauerInduction.Core
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.EpsilonFromTrace
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedExtensions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.IndexBijection
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Induction
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.FinitePlaces
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.brauerCoreM
open LocalCorrespondence (lf WD)
open ArtinGalois.Par

variable {x y : LocalCorrespondence.LF}

theorem im_inv {e : LocalCorrespondence.Ext x y} {g' : y.W} {g : x.W} (h : e.Im g' g) : e.Im g'⁻¹ g⁻¹ := by
  intro z
  have h1 := h ((g⁻¹ : x.W).1.1 z)
  have h2 : (g : x.W).1.1 ((g⁻¹ : x.W).1.1 z) = z := by
    rw [← AlgEquiv.mul_apply, ← Prod.fst_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
  have h3 : (g' : y.W).1.1 ((g'⁻¹ : y.W).1.1 (e.b z)) = e.b z := by
    rw [← AlgEquiv.mul_apply, ← Prod.fst_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
  rw [h2] at h1
  apply (g' : y.W).1.1.injective
  rw [h3, ← h1]

theorem mult_tr (hW : ArtinGalois.EL.WDa) (hB : ArtinGalois.EL.WDb) {n m : ℕ} (V : WD x n) (V' : WD x m) (h : V.tr = V'.tr)
    (μ : x.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) : mult V μ = mult V' μ := by
  obtain ⟨C, -, hC⟩ := (hB x).1 μ (ArtinGaloisProofs.TensorDualHomDimension.open_deg μ hμ)
  rw [(hB x).2.1 _ V C μ hC, (hB x).2.1 _ V' C μ hC]
  have := ArtinGaloisProofs.brauerCore.hom_sum_eq hW (fun _ : Unit => V) (fun _ : Unit => V') C (by simp [h])
  simpa using this

theorem hom_tr (hW : ArtinGalois.EL.WDa) (hB : ArtinGalois.EL.WDb) {a b a' b' : ℕ} (A : WD x a) (B : WD x b) (A' : WD x a')
    (B' : WD x b') (h : ∀ g, A.tr g * B.tr g⁻¹ = A'.tr g * B'.tr g⁻¹) : ArtinGalois.EL.hom A B = ArtinGalois.EL.hom A' B' := by
  obtain ⟨Bd, hBd⟩ := ArtinGaloisProofs.WeilDeligneLocalComparison.dual_ex B
  obtain ⟨Bd', hBd'⟩ := ArtinGaloisProofs.WeilDeligneLocalComparison.dual_ex B'
  obtain ⟨T, hT⟩ := ArtinGaloisProofs.WeilDeligneLocalComparison.exists_isTensor₂ A Bd
  obtain ⟨T', hT'⟩ := ArtinGaloisProofs.WeilDeligneLocalComparison.exists_isTensor₂ A' Bd'
  rw [← (hB x).2.2.1 _ _ _ A B Bd T hBd hT, ← (hB x).2.2.1 _ _ _ A' B' Bd' T' hBd' hT']
  refine mult_tr hW hB T T' ?_ 1 (by simp)
  funext g
  rw [ArtinGaloisProofs.FunctionalEquationGammaDivision.trace_tensor_apply hT, ArtinGaloisProofs.FunctionalEquationGammaDivision.trace_tensor_apply hT', ArtinGaloisProofs.FunctionalEquationGammaDivision.tr_dual hBd, ArtinGaloisProofs.FunctionalEquationGammaDivision.tr_dual hBd', h]

def chr (Q : WD y 1) : y.W →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => Q.ρ g 0 0
      map_one' := by simp [map_one]
      map_mul' := by intro a b; simp [map_mul, Matrix.mul_apply] }

theorem chr_tr (Q : WD y 1) : Q.tr = fun g => ((chr Q g : ℂˣ) : ℂ) := by
  funext g
  simp [chr, LocalCorrespondence.WD.tr, Matrix.trace_fin_one]

theorem open_mul_inv (μ χ : x.W →* ℂˣ) (hμ : IsOpen {g | μ g = 1}) (hχ : IsOpen {g | χ g = 1}) :
    IsOpen {g | (μ * χ⁻¹) g = 1} := by
  have h1 : IsOpen ((μ.ker ⊓ χ.ker : Subgroup x.W) : Set x.W) := by
    have : ((μ.ker ⊓ χ.ker : Subgroup x.W) : Set x.W) = {g | μ g = 1} ∩ {g | χ g = 1} := by
      ext g; simp [MonoidHom.mem_ker]
    rw [this]; exact hμ.inter hχ
  have h2 : (μ.ker ⊓ χ.ker : Subgroup x.W) ≤ (μ * χ⁻¹).ker := fun g hg => by
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg ⊢
    simp [hg.1, hg.2]
  have := Subgroup.isOpen_mono h2 h1
  convert this using 1
  ext g
  simp [MonoidHom.mem_ker]

theorem hom_twisted_eq_at_place_over (hW : ArtinGalois.EL.WDa) (hB : ArtinGalois.EL.WDb) (hSan : LocalCorrespondence.LocalDataNonempty) (e : LocalCorrespondence.Ext x y) {n l q m r : ℕ}
    {p : ℕ} (ψw : WD y n) (cw : WD y p) (ηw : WD y l) (hη : ψw.IsTensorProductWD cw ηw) (X : WD x m) (U : WD y m)
    (hU : WD.IsRes e X U) (μ χ : x.W →* ℂˣ) (hμ : IsOpen {g | μ g = 1}) (hχ : IsOpen {g | χ g = 1})
    (hc : ∀ g' g, e.Im g' g → cw.tr g' = (χ g : ℂ))
    (hM : ∀ (ν : x.W →* ℂˣ) (ν' : y.W →* ℂˣ), IsOpen {g | ν g = 1} → (∀ g' g, e.Im g' g → ν' g' = ν g) →
      mult ψw ν' = mult U ν')
    (Y : WD y q) (hY : ∀ g' g, e.Im g' g → Y.tr g' = (μ g : ℂ)) (Z : WD x r)
    (hZ : ∀ g, Z.tr g = X.tr g⁻¹ * (μ g : ℂ)) (Zw : WD y r) (hZw : WD.IsRes e Z Zw) :
    ArtinGalois.EL.hom ηw Y = ArtinGalois.EL.hom cw Zw := by
  have hν := open_mul_inv μ χ hμ hχ
  obtain ⟨C, -, hC⟩ := (hB x).1 (μ * χ⁻¹) (ArtinGaloisProofs.TensorDualHomDimension.open_deg _ hν)
  obtain ⟨Q, hQ⟩ := ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex e C
  have hQt : ∀ g' g, e.Im g' g → Q.tr g' = ((μ * χ⁻¹) g : ℂ) := fun g' g h => by
    rw [ArtinGaloisProofs.MackeyFormulaFamilies.tr_res hQ h, hC]
  have hrel : ∀ g' g, e.Im g' g → chr Q g' = (μ * χ⁻¹) g := fun g' g h => by
    apply Units.ext
    rw [← hQt g' g h, chr_tr Q]
  have key : ∀ g' g, e.Im g' g → ((μ * χ⁻¹) g⁻¹ : ℂ) = (μ g⁻¹ : ℂ) * (χ g : ℂ) := fun g' g _ => by
    simp [MonoidHom.mul_apply, map_inv]
    ring
  have s1 : ArtinGalois.EL.hom ηw Y = ArtinGalois.EL.hom ψw Q := hom_tr hW hB ηw Y ψw Q fun g' => by
    obtain ⟨g, hg, -⟩ := hSan.2.1 x y e g'
    rw [ArtinGaloisProofs.FunctionalEquationGammaDivision.trace_tensor_apply hη, hc g' g hg, hY _ _ (im_inv hg), hQt _ _ (im_inv hg), key g' g hg]
    ring
  have s2 : ArtinGalois.EL.hom U Q = ArtinGalois.EL.hom cw Zw := hom_tr hW hB U Q cw Zw fun g' => by
    obtain ⟨g, hg, -⟩ := hSan.2.1 x y e g'
    rw [ArtinGaloisProofs.MackeyFormulaFamilies.tr_res hU hg, hQt _ _ (im_inv hg), key g' g hg, hc g' g hg,
      ArtinGaloisProofs.MackeyFormulaFamilies.tr_res hZw (im_inv hg), hZ, inv_inv]
    ring
  rw [s1, ← s2, ← (hB y).2.1 _ ψw Q (chr Q) (chr_tr Q), ← (hB y).2.1 _ U Q (chr Q) (chr_tr Q)]
  exact hM _ _ hν hrel

theorem places {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (hSan : LocalCorrespondence.LocalDataNonempty)
    (u : RamanujanSelberg.Pl F) : ∃ (k : ℕ) (w : Fin k ≃ {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = u})
      (e : ∀ j, LocalCorrespondence.Ext (lf u) (lf (w j).1)), ∀ j, (e j).Over := by
  have _ : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = u} := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) u).fintype
  have h : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = u}, ∃ e : LocalCorrespondence.Ext (lf u) (lf w.1), e.Over := by
    rintro ⟨w, rfl⟩
    exact hSan.2.2 F K w
  choose e he using h
  exact ⟨_, (Fintype.equivFin _).symm, fun j => e _, fun j => he _⟩

theorem mult_induced_twist_eq_mult_tensor (hW : ArtinGalois.EL.WDa) (hB : ArtinGalois.EL.WDb) (hC : ArtinGalois.EL.WDc) (hSan : LocalCorrespondence.LocalDataNonempty) {F K : Type} [Field F]
    [NumberField F] [Field K] [NumberField K] [Algebra F K] (u : RamanujanSelberg.Pl F) {ψ c η : Fam K} {Θ ζ : Fam F}
    (hη : IsTensorFamily₃ ψ c η) (hΘ : Ind η Θ) (hζ : Ind c ζ) {m l : ℕ} (X : WD (lf u) m)
    (hχ : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = u → ∀ e : LocalCorrespondence.Ext (lf u) (lf w), e.Over →
      ∃ χ : (lf u).W →* ℂˣ, IsOpen {g | χ g = 1} ∧ ∀ g' g, e.Im g' g → (c.fin w).tr g' = (χ g : ℂ))
    (hM : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = u → ∀ e : LocalCorrespondence.Ext (lf u) (lf w), e.Over → ∀ U : WD (lf w) m,
      WD.IsRes e X U → ∀ (ν : (lf u).W →* ℂˣ) (ν' : (lf w).W →* ℂˣ), IsOpen {g | ν g = 1} →
        (∀ g' g, e.Im g' g → ν' g' = ν g) → mult (ψ.fin w) ν' = mult U ν')
    (XZ : WD (lf u) l) (hXZ : X.IsTensorProductWD (ζ.fin u) XZ) (μ : (lf u).W →* ℂˣ) (hμ : IsOpen {g | μ g = 1}) :
    mult (Θ.fin u) μ = mult XZ μ := by
  obtain ⟨C, -, hCt⟩ := (hB (lf u)).1 μ (ArtinGaloisProofs.TensorDualHomDimension.open_deg μ hμ)
  obtain ⟨Xd, hXd⟩ := ArtinGaloisProofs.WeilDeligneLocalComparison.dual_ex X
  obtain ⟨Z, hZ⟩ := ArtinGaloisProofs.WeilDeligneLocalComparison.exists_isTensor₂ Xd C
  have hZt : ∀ g, Z.tr g = X.tr g⁻¹ * (μ g : ℂ) := fun g => by
    rw [ArtinGaloisProofs.FunctionalEquationGammaDivision.trace_tensor_apply hZ, ArtinGaloisProofs.FunctionalEquationGammaDivision.tr_dual hXd, hCt]
  obtain ⟨k, w, e, he⟩ := places (K := K) hSan u
  have hY : ∀ j, ∃ Y : WD (lf (w j).1) 1, WD.IsRes (e j) C Y := fun j => ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex (e j) C
  choose Y hY using hY
  have hZw : ∀ j, ∃ Zw : WD (lf (w j).1) _, WD.IsRes (e j) Z Zw := fun j => ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex (e j) Z
  choose Zw hZw using hZw
  have hU : ∀ j, ∃ U : WD (lf (w j).1) m, WD.IsRes (e j) X U := fun j => ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex (e j) X
  choose U hU using hU
  have L1 := (hC (lf u) k _ (fun j => lf (w j).1) e η.n (fun j => η.fin (w j).1) (Θ.fin u) (hΘ.1 u (Fin k) w e he)).1
    1 C Y hY
  have L2 := (hC (lf u) k _ (fun j => lf (w j).1) e c.n (fun j => c.fin (w j).1) (ζ.fin u) (hζ.1 u (Fin k) w e he)).1
    _ Z Zw hZw
  rw [(hB (lf u)).2.1 _ _ C μ hCt, (hB (lf u)).2.1 _ _ C μ hCt, L1,
    hom_tr hW hB XZ C (ζ.fin u) Z fun g => by
      rw [ArtinGaloisProofs.FunctionalEquationGammaDivision.trace_tensor_apply hXZ, hCt, hZt, inv_inv]; ring, L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨χ, hχo, hχt⟩ := hχ (w j).1 (w j).2 (e j) (he j)
  exact hom_twisted_eq_at_place_over hW hB hSan (e j) (ψ.fin (w j).1) (c.fin (w j).1) (η.fin (w j).1) (hη.1 _) X (U j) (hU j) μ χ hμ hχo hχt
    (hM (w j).1 (w j).2 (e j) (he j) (U j) (hU j)) (Y j)
    (fun g' g h => by rw [ArtinGaloisProofs.MackeyFormulaFamilies.tr_res (hY j) h, hCt]) Z hZt (Zw j) (hZw j)

end ArtinGaloisProofs.brauerCoreM
