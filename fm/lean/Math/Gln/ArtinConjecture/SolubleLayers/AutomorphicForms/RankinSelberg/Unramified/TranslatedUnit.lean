import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Unramified.SphericalKirillovNorm
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.SatakeBound
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
noncomputable section
set_option maxHeartbeats 1000000
namespace ArtinSoluble.X.SphericalKirillovNorm
open ComplexConjugate ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis Kir
variable {x : LocalCorrespondence.LF} {m : ℕ}

open SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg in
theorem kirillovProduct_diagonal_translate {K : Type} [Field K] [NumberField K] {n : ℕ} {v : AdelicSymplecticBasics.Pl K} (t : GG (n + 1) v) (ht : t.val.IsDiag) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ M, Ok M → ∀ W ∈ M, Kir.ip (fun g => W (t * g)) (fun g => W (t * g)) = c * Kir.ip W W := by
  obtain ⟨d, rfl⟩ : ∃ d, dg d = t :=
    ⟨fun i => Units.mk0 _ (ArtinGaloisProofs.HeckeTranslateConjugate.diag_ne t ht i), Units.ext (by rw [diagonalGL_val]; exact ht.diagonal_diag)⟩
  obtain ⟨d', r, e⟩ : ∃ d' r, ∀ g : GG n v, dg d * emb n.le_succ g = emb n.le_succ (dg d' * g) * r := by
    refine ⟨fun i => d i.castSucc, dg fun i => if i.1 < n then 1 else d i, fun g => ?_⟩
    refine Units.ext (Matrix.ext fun i j => ?_)
    simp only [Units.val_mul, diagonalGL_val, Matrix.diagonal_mul, Matrix.mul_diagonal, emb_val, upperLeftEmbedMatrix_apply]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).ne']
  obtain ⟨c, hc, c0⟩ : ∃ c : ℂ, (∀ f : GG n v → ℂ, AutomorphicRepresentationsGL.intN (fun h => f (dg d' * h)) = c * AutomorphicRepresentationsGL.intN f) ∧ c ≠ 0 :=
    ⟨_, LocalLanglandsCorrespondence.psi.intN_dg_mul d', Complex.ofReal_ne_zero.2 (pow_pos (LocalLanglandsCorrespondence.psi.δnh_pos _) 2).ne'⟩
  refine ⟨c, c0, fun M o W h => ?_⟩
  rw [← o.inv W h W h r, Kir.ip, Kir.ip, ← hc]; simp only [e]

theorem tensor_eq {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (zero : ∀ y, B y y = 0 → y = 0)
    (Λ : V →ₗ[ℂ] ℂ) {a b a' b' : V} (h : ∀ y z, B a y * B z b = B a' y * B z b') : Λ a * conj (Λ b) = Λ a' * conj (Λ b') := by
  have h1 (z y) : B (B z b • a - B z b' • a') y = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; linear_combination h y z
  have h2 (z) : B z (conj (Λ a) • b - conj (Λ a') • b') = 0 := by
    have := congrArg Λ (zero _ (h1 z _))
    simp only [map_sub, map_smulₛₗ, map_zero, smul_eq_mul, Complex.conj_conj, RingHom.id_apply] at this ⊢
    linear_combination this
  simpa [sub_eq_zero] using congrArg (fun z => conj (Λ z)) (zero _ (h2 _))

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem localValue_unique {σ σ' : LocalCorrespondence.Irr Q.x (m + 1)} (o : Ok (v := Q.x.v) (σ.Wh Q.D.ψ)) (gen : σ.Generic) (du : σ.IsDual σ') {Φ b b'}
    (h : Q.Bv Φ σ σ' b) (h' : Q.Bv Φ σ σ' b') : b = b' := by
  obtain ⟨κ, κ0, hκ⟩ := kirillovProduct_eq_mul_innerProduct Q.D m
  obtain ⟨Λ, B, -, rg, hB, -, zero⟩ := o.form gen
  have st (X Y : Q.x.G (m + 1) → ℂ) : ip (v := Q.x.v) (star X) (star Y) = ip (v := Q.x.v) Y X := by simp [ip, mul_comm]
  have key {b} (h : Q.Bv Φ σ σ' b) : ∃ p q, b = Λ p * conj (Λ q) ∧ ∀ y z, κ * B p y * (κ * B z q) =
      Q.haarIntegralModCenter fun s => Φ s * conj (Q.SplitTestFunctionOfWhittaker (fun g => Λ (σ.π g y)) (star fun g => Λ (σ.π g z)) s) := by
    obtain ⟨W₁, h₁, W₂, h₂, e, rfl⟩ := h
    obtain ⟨W₂, rfl⟩ := star_involutive.surjective W₂
    obtain ⟨p, rfl⟩ := rg.le h₁
    obtain ⟨q, rfl⟩ := rg.le ((o.dual gen du _).1 h₂)
    refine ⟨p, q, by simp, fun y z => ?_⟩
    have := e _ (rg.ge ⟨y, rfl⟩) _ ((o.dual gen du _).2 (rg.ge ⟨z, rfl⟩))
    rwa [hκ, hκ, st, hB, hB] at this
  obtain ⟨p, q, rfl, e⟩ := key h
  obtain ⟨p', q', rfl, e'⟩ := key h'
  exact tensor_eq B zero Λ fun y z => mul_left_cancel₀ (mul_ne_zero κ0 κ0) (by linear_combination (e y z).trans (e' y z).symm)

theorem sat_lt {w : RamanujanSelberg.Pl k} {φ : RamanujanSelberg.G k (m + 1) → ℂ} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (m + 1)} {v : σ.V} {α} (loc : ArtinGalois.Aut.Loc w φ σ)
    (v0 : v ≠ 0) (h : UnramifiedSplitDistribution.HasLocalSatakeParameters σ v α) : ∀ a ∈ α, ‖a‖ < √((LocalCorrespondence.lf w).q : ℝ) := fun a ha => by
  obtain ⟨-, T, T0, hT, cusp⟩ := loc
  have cu := (cusp v fun z => v0 (ArtinGaloisProofs.SatakeParameterBound.T_ker σ T T0 hT v z)).1
  have sat : RamanujanSelberg.Sat w (T v) α := by
    refine ⟨h.1, fun κ hκ g => by rw [← hT, h.2.1 κ hκ], fun ϖ hϖ i hi g => ?_⟩
    rw [ArtinGaloisProofs.SatakeParameterBound.hecke_T σ T hT, h.2.2 ϖ hϖ i hi, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  exact Real.lt_sqrt_of_sq_lt (CyclicBaseChange.PartialLFunctionPoleOrder.sat_lt ⟨m + 1, m.succ_pos, _, cu⟩ sat a ha)

theorem _root_.ArtinSoluble.X.heckeUnitDistributionFormula_holds : SplitDistributionPieces.HeckeUnitDistributionFormula := by
  intro m F k _ _ _ _ _ G Q t ht cond
  obtain ⟨a, ha⟩ := Kir.bv Q t
  obtain ⟨c, -, hc⟩ := kirillovProduct_diagonal_translate (v := Q.x.v) t ht
  obtain ⟨κ, κ0, hκ⟩ := kirillovProduct_eq_mul_innerProduct Q.D m
  refine ⟨a * c / cst Q.D m, fun φ σ σ' v α v0 loc du sat => ?_⟩
  have gen := (generic_and_ok_of_loc loc).1
  have o : Ok (v := Q.x.v) (σ.Wh Q.D.ψ) := (generic_and_ok_of_loc loc).2 Q.D
  refine (fun h => ⟨h, fun b hb => localValue_unique Q o gen du hb h⟩) ?_
  obtain ⟨W, mem, line, hW⟩ := ha σ o gen
  obtain ⟨Λ, B, -, rg, hB, inv, zero⟩ := o.form gen
  have B0 := mt (zero v) v0
  have one : α.prod * conj α.prod = 1 := mul_right_cancel₀ B0 (by
    have := inv (RamanujanSelberg.blockScalarDiagonal (m + 1) Q.D.ϖ) v v
    simp only [centre Q.D sat, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at this
    linear_combination this)
  have val := kirillovNorm_spherical_translate Q.D sat one (sat_lt loc v0 sat) Λ (rg.ge ⟨v, rfl⟩) t ht cond
  have e := hc _ o _ (rg.ge ⟨v, rfl⟩)
  replace e : ip (v := Q.x.v) (fun g => Λ (σ.π (t * g) v)) (fun g => Λ (σ.π (t * g) v)) = c * B v v := e.trans (congrArg _ (hB v v))
  rw [hκ, e] at val
  obtain ⟨l, hl⟩ := line _ (rg.ge ⟨σ.π t v, rfl⟩) fun j h g => by
    have : σ.π j (σ.π t v) = σ.π t v := by simpa using congrArg (σ.π t) (sat.2.1 _ h)
    simp only [map_mul, Module.End.mul_apply, this]
  have l1 : Λ (σ.π t v) = l * W 1 := by simpa using congrFun hl 1
  have l2 : κ * B v v = l * conj l * kirD Q.D W W := by rw [← kirillovProduct_smul, ← hl, hκ, hB, inv]
  obtain ⟨l0, W0⟩ := mul_ne_zero_iff.1 (l2 ▸ mul_ne_zero κ0 B0)
  have fin : c * kirD Q.D W W * SplitDistributionPieces.rhoP Q.x.q α = W 1 * conj (W 1) * cst Q.D m := mul_left_cancel₀ l0 (by
    rw [l1, map_mul] at val
    linear_combination val - c * SplitDistributionPieces.rhoP Q.x.q α * l2)
  convert hW (SplitWeightDensity.splitCentreMaximalCompactIndicator Q t) 1 (fun _ _ _ => (one_mul _).symm) σ' du using 1
  have := cst_ne Q.D m
  field_simp
  linear_combination a * fin

end ArtinSoluble.X.SphericalKirillovNorm
