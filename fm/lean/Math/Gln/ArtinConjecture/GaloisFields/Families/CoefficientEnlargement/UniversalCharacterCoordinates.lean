import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CompleteNormalBases
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.AlgebraicIsConstant
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.rk_coord
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base}

theorem O_finite (c : Coef B) : letI := ArtinGaloisProofs.f6_64.O_alg c; Module.Finite ℤ_[B.p] c.O := by
  let := ArtinGaloisProofs.f6_64.O_alg c
  have := c.fin
  let W : Submodule ℚ_[B.p] (Ql B.p) := Subalgebra.toSubmodule c.Ep.toSubalgebra
  have : FiniteDimensional ℚ_[B.p] W := c.fin
  obtain ⟨n, φ, hi, hb⟩ := ArtinGaloisProofs.f6_64.bdd_coords (p := B.p) W
  let g : c.O → W := fun x => ⟨x.1, ((ArtinGaloisProofs.f6_64.Oof_mem c).1 x.2).1⟩
  have hadd : ∀ x y, φ (g (x + y)) = φ (g x) + φ (g y) := fun x y => by rw [← map_add]; rfl
  have hsm : ∀ (a : ℤ_[B.p]) x, φ (g (a • x)) = (a : ℚ_[B.p]) • φ (g x) := fun a x => by
    rw [← map_smul]; exact congrArg φ (Subtype.ext (ArtinGaloisProofs.f6_64.O_smul c a x))
  let ψ : c.O →ₗ[ℤ_[B.p]] (Fin n → ℤ_[B.p]) :=
    { toFun := fun x j => ⟨φ (g x) j, hb (g x) ((ArtinGaloisProofs.f6_64.Oof_mem c).1 x.2).2 j⟩
      map_add' := fun x y => funext fun j => Subtype.ext (congrFun (hadd x y) j)
      map_smul' := fun a x => funext fun j => Subtype.ext (congrFun (hsm a x) j) }
  have hψ : Function.Injective ψ := fun x y h => by
    have : g x = g y := hi (funext fun j => congrArg Subtype.val (congrFun h j))
    exact Subtype.ext (congrArg (fun z : W => (z : Ql B.p)) this)
  exact Module.Finite.of_injective ψ hψ

theorem exists_coefficientRing_eq_integers (hO : CoefficientRingProperties) (c : Coef B) : ∃ k : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ B.p, k.O = Oof B c.Ep := by
  let := ArtinGaloisProofs.f6_64.O_alg c
  obtain ⟨⟨hd, hv, -⟩, -⟩ := hO B c
  have hcz : CharZero c.O :=
    ⟨fun a b h => Nat.cast_injective (R := Ql B.p) (by simpa using congrArg Subtype.val h)⟩
  let hi : ArtinGalois.ReciprocityTheoremAssembly.IsO B.p c.O :=
    @ArtinGalois.ReciprocityTheoremAssembly.IsO.mk B.p _ c.O _ (ArtinGaloisProofs.f6_64.O_alg c) hd hv hcz (O_finite c)
  exact ⟨@ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂.mk B.p _ (Oof B c.Ep) hi, rfl⟩

section univ
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {m : ℕ}

theorem univ_unique [IsLocalRing (MvPowerSeries (Fin m) O)] [IsNoetherianRing (MvPowerSeries (Fin m) O)]
    {θ θ' : Multiplicative (Fin m → ℤ_[p]) →* (MvPowerSeries (Fin m) O)ˣ}
    (h : ArtinGalois.ReciprocityTheoremAssembly.IsUniv θ) (h' : ArtinGalois.ReciprocityTheoremAssembly.IsUniv θ') : θ = θ' := by
  refine MonoidHom.ext fun x => Units.ext (sub_eq_zero.1 ?_)
  have key : ∀ n : ℕ, (θ x : MvPowerSeries (Fin m) O) - θ' x ∈ Ring.jacobson _ ^ n := by
    intro n
    let N : Fin m → ℕ := fun i => (x.toAdd i).appr n
    have hz : ∀ i, ∃ z : ℤ_[p], x.toAdd i - (N i : ℤ_[p]) = (p : ℤ_[p]) ^ n * z := fun i =>
      Ideal.mem_span_singleton.1 ((x.toAdd i).appr_spec n)
    choose z hz using hz
    have ex : x = (∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p]))) ^ N i) * (Multiplicative.ofAdd z) ^ p ^ n := by
      apply Multiplicative.toAdd.injective
      funext j
      rw [toAdd_mul, toAdd_prod, toAdd_pow, toAdd_ofAdd]
      simp only [toAdd_pow, toAdd_ofAdd, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, nsmul_eq_mul, Pi.natCast_apply]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne' hb]) (by simp)]
      have := hz j
      simp only [Nat.cast_pow, Pi.natCast_apply, Pi.pow_apply, Pi.single_eq_same, mul_one]
      linear_combination this
    have hb : θ (∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p]))) ^ N i)
        = θ' (∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p]))) ^ N i) := by
      simp only [map_prod, map_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [Units.ext ((h.1 i).trans (h'.1 i).symm)]
    obtain ⟨y, hy, hy'⟩ := h.2 (Multiplicative.ofAdd z) n
    obtain ⟨w, hw, hw'⟩ := h'.2 (Multiplicative.ofAdd z) n
    rw [ex, map_mul, map_mul, hb, Units.val_mul, Units.val_mul, ← mul_sub]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← sub_sub_sub_cancel_right _ _ 1, hy, hw]
    exact sub_mem hy' hw'
  have e := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ring.jacobson (MvPowerSeries (Fin m) O))
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact (maximalIdeal.isMaximal _).ne_top)
  exact Submodule.mem_bot _ |>.1 (e ▸ Ideal.mem_iInf.2 key)

theorem coord_univ [IsLocalRing O] [IsNoetherianRing O] [ArtinSoluble.PComplete p O] (hp : ¬ IsUnit (p : O))
    (G : Type) [CommGroup G] [TopologicalSpace G] (b : Multiplicative (Fin m → ℤ_[p]) ≃ₜ* G) :
    ∃ θ : Multiplicative (Fin m → ℤ_[p]) →* (MvPowerSeries (Fin m) O)ˣ, ArtinGalois.ReciprocityTheoremAssembly.IsUniv θ ∧
      (∀ θ', ArtinGalois.ReciprocityTheoremAssembly.IsUniv θ' → θ' = θ) ∧
      ∀ y, (θ y : MvPowerSeries (Fin m) O) = ArtinSoluble.Iwasawa.coords O b.symm (ArtinSoluble.Iwasawa.of O (b y)) := by
  classical
  have := ArtinSoluble.IsFiniteZpModule.of_equiv b.symm
  let Φ := ArtinSoluble.Iwasawa.coords O b.symm
  let θ := (((Φ : ArtinSoluble.Iwasawa O G →* MvPowerSeries (Fin m) O)).comp ((ArtinSoluble.Iwasawa.of O).comp b.toMonoidHom)).toHomUnits
  have hθ : ∀ y, (θ y : MvPowerSeries (Fin m) O) = Φ (ArtinSoluble.Iwasawa.of O (b y)) := fun _ => rfl
  have : IsNoetherianRing (MvPowerSeries (Fin m) O) := isNoetherianRing_of_ringEquiv _ Φ.toRingEquiv
  have hu : ArtinGalois.ReciprocityTheoremAssembly.IsUniv θ := by
    refine ⟨fun i => ?_, fun x n => ⟨_, rfl, ?_⟩⟩
    · rw [hθ]; exact ArtinSoluble.Iwasawa.coords_of_basis b.symm i
    · rw [map_pow, Units.val_pow_eq_pow_val]
      have hj : ∀ f : MvPowerSeries (Fin m) O, ¬ IsUnit (MvPowerSeries.constantCoeff f) → f ∈ Ring.jacobson _ := by
        intro f hf
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
        exact fun h => hf (MvPowerSeries.isUnit_iff_constantCoeff.1 h)
      refine ArtinSoluble.Iwasawa.pow_pow_sub_one_mem (hj _ ?_) (hj _ ?_) n
      · rw [map_natCast]; exact hp
      · rw [map_sub, map_one, hθ, ArtinSoluble.Iwasawa.constantCoeff_coords, ArtinSoluble.Iwasawa.aug_of, sub_self]
        exact not_isUnit_zero
  exact ⟨θ, hu, fun θ' h' => univ_unique h' hu, hθ⟩

end univ

theorem coord_holds (c : Coef B) (k : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ B.p) (hk : k.O = Oof B c.Ep) (G : Type) [CommGroup G]
    [TopologicalSpace G] (m : ℕ) (b : ArtinGalois.ReciprocityTheoremAssembly.PadicIntPower B.p m ≃ₜ* G) :
    (∃! θ : ArtinGalois.ReciprocityTheoremAssembly.PadicIntPower B.p m →* (ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k m)ˣ, ArtinGalois.ReciprocityTheoremAssembly.IsUniv θ) ∧ ∃ e, ArtinGalois.ReciprocityTheoremAssembly.IsCoord c k b e := by
  classical
  obtain ⟨O, hi⟩ := k
  obtain rfl : O = Oof B c.Ep := hk
  have hpc : ArtinSoluble.PComplete B.p (Oof B c.Ep) := ArtinGaloisProofs.f6_64.CoefficientRing_pComplete c
  obtain ⟨θ, hu, hun, hθ⟩ := coord_univ (O := Oof B c.Ep) (ArtinGaloisProofs.PadicCharacterResidue.p_nonunit B.p _) G b
  refine ⟨⟨θ, hu, hun⟩, (ArtinSoluble.Iwasawa.coords (Oof B c.Ep) b.symm).symm.toRingEquiv, ?_, ?_⟩
  · intro o o' h
    obtain rfl : o = o' := Subtype.ext h
    exact (ArtinSoluble.Iwasawa.coords (Oof B c.Ep) b.symm).symm.commutes o
  · intro θ' h' y
    rw [hun θ' h', hθ]
    exact (ArtinSoluble.Iwasawa.coords (Oof B c.Ep) b.symm).symm_apply_apply _

end ArtinGaloisProofs.rk_coord
