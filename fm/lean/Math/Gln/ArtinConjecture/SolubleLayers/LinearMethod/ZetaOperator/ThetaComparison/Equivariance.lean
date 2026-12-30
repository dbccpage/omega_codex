import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Polynomiality
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AutomorphicDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ModelCoordinates
noncomputable section
open Matrix
namespace ArtinSoluble.L.Op.ThetaComparison
set_option linter.unusedSectionVars false
open Loc
open Z.K (herm Frac push)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK)
open LocalModelProperties (blk blk_apply)
open scoped ComplexOrder
variable {K E : Type} [Field K] [NumberField K] {N : ℕ} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : Weight N) (w : E → ℤ)

def rho : GL (Fin N) K × GL (Fin N) K →* GL (Φ × Fin N × Fin N) ℂ := MonoidHom.toHomUnits
  { toFun γ := blk (fun σ : Φ => γ.1.val.map (e σ)) fun σ => γ.2⁻¹.val.map (e σ)
    map_one' := by simp [blk, ← Pi.one_def, -Equiv.coe_prodComm]
    map_mul' _ _ := by
      simp only [blk, submatrix_mul_equiv, ← blockDiagonal_mul, ← mul_kronecker_mul, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev,
        Units.val_mul, Matrix.map_mul, transpose_mul] }

variable (γ : GL (Fin N) K × GL (Fin N) K)

theorem rho_val : (rho e Φ γ).val = blk (fun σ : Φ => γ.1.val.map (e σ)) fun σ => γ.2⁻¹.val.map (e σ) := rfl

def zof (l : Matrix (Fin N) (Fin N) K) (i : Φ × Fin N × Fin N) : ℂ := e i.1 (l i.2.1 i.2.2)

theorem rho_mulVec_zof (l) : (rho e Φ γ).val *ᵥ zof e Φ l = zof e Φ (γ.1.val * l * γ.2⁻¹.val) := funext fun i =>
  (LocalModelProperties.sum_blk (fun σ : Φ => γ.1.val.map (e σ)) (fun σ => γ.2⁻¹.val.map (e σ)) (fun σ => l.map (e σ)) i).trans
    (by rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl)

theorem metric_eq : metric e Φ γ = (rho e Φ γ⁻¹).valᵀ * (rho e Φ γ⁻¹).valᵀᴴ := by
  ext i j
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i.1 fun σ h => by simp [rho_val, blk_apply, h, -map_inv]]
  simp only [metric, of_apply, conjTranspose_apply, transpose_apply, rho_val, blk_apply, Prod.fst_inv, Prod.snd_inv, inv_inv, if_true]
  split_ifs
  · simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type_right, Finset.sum_mul_sum, star_mul']
    congr! 2; ring
  · simp

theorem isMetric : Z.K.IsMetric (rho (N := N) e Φ) (metric e Φ) := by
  have h (γ : GL (Fin N) K × GL (Fin N) K) (z y) : herm (metric e Φ γ) z y = (rho e Φ γ⁻¹).val *ᵥ z ⬝ᵥ star ((rho e Φ γ⁻¹).val *ᵥ y) := by
    rw [herm, metric_eq, ← mulVec_mulVec, dotProduct_mulVec, ← star_vecMul, vecMul_transpose, vecMul_transpose]
  refine ⟨fun γ => ?_, fun γ i z y => ?_⟩
  · rw [metric_eq]
    exact .mul_conjTranspose_self _ (vecMul_injective_of_isUnit ((isUnit_transpose _).2 (Units.isUnit _)))
  · simp only [h, mulVec_mulVec, ← Units.val_mul, ← map_mul, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

theorem tens_smul {R : Type} [CommRing R] (c : E → R) (A : E → Matrix 𝒱.d 𝒱.d R) : 𝒱.tens (fun σ => c σ • A σ) = (∏ σ, c σ) • 𝒱.tens A :=
  Matrix.ext fun _ _ => Finset.prod_mul_distrib

theorem det_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin N) (Fin N) R) : (A.map f).det = f A.det :=
  (f.map_det A).symm

theorem rep_map (f : K →+* ℂ) (g : GL (Fin N) K) : 𝒱.rep (g.map f) = (g.val.map f).det ^ 𝒱.shift • 𝒱.ρ (g.val.map f) :=
  congrArg (· • 𝒱.ρ (g.val.map f)) (Units.val_zpow_eq_zpow_val (g.map f).det _)

theorem det_ne (f : K →+* ℂ) (g : GL (Fin N) K) : (g.val.map f).det ≠ 0 := (g.map f).det_ne_zero
theorem inv_map (f : K →+* ℂ) (g : GL (Fin N) K) : g⁻¹.val.map f = (g.val.map f)⁻¹ := coe_units_inv (g.map f)

theorem complexTwistedRep_eq (g : GL (Fin N) K) :
    complexTwistedRep e 𝒱 w g = 𝒱.tens fun σ => (g.val.map (e σ)).det ^ (w σ + 𝒱.shift) • 𝒱.ρ (g.val.map (e σ)) := by
  simp only [zpow_add₀ (det_ne _ g), mul_smul, ← rep_map, tens_smul]
  simp [complexTwistedRep, Weight.twist, det_map']

def SymbolMatrix (l : Matrix (Fin N) (Fin N) K) (u : Φ × Fin N × Fin N → ℂ) : Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ := 𝒱.tens fun σ =>
  if h : σ ∈ Φ then fin 𝒱 (w σ) (.of fun i j => u (⟨σ, h⟩, j, i)) else offTypeSymbol 𝒱 (w σ) (l.map (e σ))

variable {e Φ 𝒱 w}

theorem symbol_zero (ϕ x y) {z} (h : ∀ l : GL (Fin N) K, z ≠ zof e Φ l.val) (u) : symbol e Φ 𝒱 w ϕ x y z u = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun l => by rw [finsum_eq_if]; exact if_neg fun k => h l (funext k)

theorem operatorSummands_mul_complexTwistedRep (hw : ∀ σ ∈ Φ, ∀ i, 1 ≤ 𝒱.wt i + w σ) (l u) : SymbolMatrix e Φ 𝒱 w (γ.1.val * l * γ.2⁻¹.val) u * complexTwistedRep e 𝒱 w γ.1 =
    (rho e Φ γ).val.det • (complexTwistedRep e 𝒱 w γ.2 * SymbolMatrix e Φ 𝒱 w l (u ᵥ* (rho e Φ γ).val)) := by
  have U (G H : Φ → Matrix (Fin N) (Fin N) ℂ) (σ) : (of fun i j => (u ᵥ* blk G H) (σ, j, i)) = H σ * of (fun i j => u (σ, j, i)) * G σ := by
    ext i j
    simp [vecMul, dotProduct, blk_apply, Fintype.sum_prod_type, mul_apply, Finset.sum_mul]
    congr! 2; ring
  rw [rho_val, LocalModelProperties.det_blk, Φ.prod_coe_sort fun σ => ((γ.1.val.map (e σ)).det * (γ.2⁻¹.val.map (e σ)).det) ^ N, ← Fintype.prod_ite_mem,
    SymbolMatrix, SymbolMatrix, complexTwistedRep_eq, complexTwistedRep_eq, ← map_mul, ← map_mul, ← tens_smul]
  refine congrArg _ (funext fun σ => ?_)
  simp only [Pi.mul_apply, U, Matrix.map_mul, inv_map]
  have g0 := det_ne (e σ) γ.1
  have h0 := det_ne (e σ) γ.2
  generalize γ.1.val.map (e σ) = G at *
  generalize γ.2.val.map (e σ) = H at *
  split_ifs with m <;> simp only [fin, offTypeSymbol, smul_mul_smul_comm, smul_smul, ← map_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv] <;>
    refine congrArg₂ (fun (c : ℂ) (A : Matrix _ _ ℂ) => c • 𝒱.ρ A) ?_ (by simp [Matrix.mul_inv_rev, mul_assoc, g0, h0])
  · obtain ⟨n, hn⟩ := Int.le.dest (le_shift 𝒱 (hw σ m))
    simp only [← hn, add_sub_cancel_left, Int.toNat_natCast, zpow_add₀ g0, zpow_add₀ h0, zpow_natCast, mul_pow, inv_pow]
    field_simp
  · simp only [mul_zpow, _root_.inv_zpow, _root_.zpow_neg]
    field_simp

variable [Nonempty Φ]

theorem rationalCoord_injective : Function.Injective (zof (N := N) e Φ) := fun _ _ h =>
  Matrix.ext fun i j => (e _).injective (congrFun h (Classical.arbitrary Φ, i, j))

theorem symbol_apply (ϕ x y) (l : GL (Fin N) K) (u) : symbol e Φ 𝒱 w ϕ x y (zof e Φ l.val) u = ϕ l * SymbolMatrix e Φ 𝒱 w l.val u x y := by
  have h (g : GL (Fin N) K) : (∀ i, zof e Φ l.val i = e i.1 (g.val i.2.1 i.2.2)) ↔ l = g :=
    funext_iff.symm.trans ((rationalCoord_injective (e := e) (Φ := Φ)).comp Units.val_injective).eq_iff
  have k (σ) : e σ l.val.det ^ (-w σ) • 𝒱.rep (l⁻¹.map (e σ)) = offTypeSymbol 𝒱 (w σ) (l.val.map (e σ)) := by
    rw [rep_map, inv_map, offTypeSymbol, neg_add, zpow_add₀ (det_ne _ l), mul_smul]
    simp [det_map']
  simp only [symbol, h, finsum_cond_eq_right, k, SymbolMatrix, fin]

theorem symbol_mul (hw : ∀ σ ∈ Φ, ∀ i, 1 ≤ 𝒱.wt i + w σ) {ϕ ϕ' : GL (Fin N) K → ℂ} (h : ∀ l, ϕ' (γ.1 * l * γ.2⁻¹) = ϕ l) (x y) :
    ∑ c, complexTwistedRep e 𝒱 w γ.1 c y • symbol e Φ 𝒱 w ϕ' x c = push (rho e Φ γ) (∑ c, complexTwistedRep e 𝒱 w γ.2 x c • symbol e Φ 𝒱 w ϕ c y) := by
  ext z u
  obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 (rho e Φ γ).isUnit z
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, mulVec_mulVec, Units.inv_mul, one_mulVec, Finset.sum_apply, Pi.smul_apply]
  by_cases! n : ∃ l : GL (Fin N) K, z = zof e Φ l.val
  · obtain ⟨l, rfl⟩ := n
    have := congrArg (fun A : Matrix _ _ ℂ => ϕ l * A x y) (operatorSummands_mul_complexTwistedRep (e := e) γ hw l.val u)
    simp only [rho_mulVec_zof, ← Units.val_mul, symbol_apply, h, Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum] at this ⊢
    exact ((Fintype.sum_congr _ _ fun _ => by ring).trans this).trans (Fintype.sum_congr _ _ fun _ => by ring)
  · have this (l : GL (Fin N) K) : (rho e Φ γ).val *ᵥ z ≠ zof e Φ l.val := fun k => n (γ⁻¹.1 * l * γ⁻¹.2⁻¹) (by
      rw [Units.val_mul, Units.val_mul, ← rho_mulVec_zof, ← k]; simp)
    simp [symbol_zero _ _ _ n, symbol_zero _ _ _ this]

theorem isKx_symbol (hw : ∀ σ ∈ Φ, ∀ i, 1 ≤ 𝒱.wt i + w σ) {F : Type} [Field F] {ι : ℂ →+* F}
    {β : List (GL (Fin N) K × GL (Fin N) K) → Frac (Φ × Fin N × Fin N) →ₛₗ[ι] F} (hβ : Z.K.IsCochain (rho e Φ) β)
    {Ψ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (hU : ∀ u ∈ U, ∀ x, Ψ (x * u.val) = Ψ x ∧ Ψ (u.val * x) = Ψ x)
    {ℓ : F →+ ℂ} (hℓ : ∀ c x, ℓ (ι c * x) = c * ℓ x) (r : ℕ) : IsAbsoluteCochain (complexTwistedRep e 𝒱 w) U r fun t a a' =>
      if t.length = r then .of fun x y => ℓ (β t (symbol e Φ 𝒱 w (fun l => Ψ (a⁻¹ * iK K N l * a').val) x y)) else 0 := by
  refine ⟨fun t h => funext₂ fun _ _ => if_neg h, fun γ γ' t a a' => ?_, fun u hu u' hu' t a a' => ?_⟩
  · rw [List.length_map]
    split_ifs
    swap; simp
    ext x y
    have := symbol_mul (e := e) (γ, γ') hw (ϕ := fun l => Ψ (a⁻¹ * iK K N l * a').val)
      (ϕ' := fun l => Ψ ((iK K N γ * a)⁻¹ * iK K N l * (iK K N γ' * a')).val)
      (fun l => congrArg (fun g : FiniteAdelicGeneralLinear₂ K N => Ψ g.val) (by simp [mul_assoc])) x y
    have := congrArg ℓ ((congrArg _ this).trans (hβ.smul (γ, γ') t _))
    simpa only [map_sum, map_smulₛₗ, smul_eq_mul, hℓ, mul_apply, of_apply, mul_comm (complexTwistedRep e 𝒱 w γ _ _)] using this
  · have this (g : FiniteAdelicGeneralLinear₂ K N) : Ψ ((a * u)⁻¹ * g * (a' * u')).val = Ψ (a⁻¹ * g * a').val := by
      rw [show (a * u)⁻¹ * g * (a' * u') = u⁻¹ * (a⁻¹ * g * a') * u' by group]
      exact (hU _ hu' _).1.trans (hU _ (inv_mem hu) _).2
    simp only [this]

end ArtinSoluble.L.Op.ThetaComparison
