import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Purity
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AdelicSimilitudeCharacter
def kLevel (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) : Subgroup (GUa F) := (i.K).map c.eG.toMonoidHom
theorem swap_iff {A : Type} [CommRing A] [StarRing A] (g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A) :
    g * UnitaryLift.EvenFormMatrix 2 A * gᴴ = UnitaryLift.EvenFormMatrix 2 A ↔ gᴴ * UnitaryLift.EvenFormMatrix 2 A * g = UnitaryLift.EvenFormMatrix 2 A := by
  have hS : UnitaryLift.EvenFormMatrix 2 A * UnitaryLift.EvenFormMatrix 2 A = 1 := UnitaryLift.evenFormMatrix_mul_self
  constructor
  · intro h
    have h1 : g * (UnitaryLift.EvenFormMatrix 2 A * gᴴ * UnitaryLift.EvenFormMatrix 2 A) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS]
    have h2 := mul_eq_one_comm.1 h1
    calc gᴴ * UnitaryLift.EvenFormMatrix 2 A * g = (UnitaryLift.EvenFormMatrix 2 A * UnitaryLift.EvenFormMatrix 2 A) * (gᴴ * UnitaryLift.EvenFormMatrix 2 A * g) := by rw [hS, Matrix.one_mul]
      _ = UnitaryLift.EvenFormMatrix 2 A * ((UnitaryLift.EvenFormMatrix 2 A * gᴴ * UnitaryLift.EvenFormMatrix 2 A) * g) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.mul_one]
  · intro h
    have h1 : (UnitaryLift.EvenFormMatrix 2 A * gᴴ * UnitaryLift.EvenFormMatrix 2 A) * g = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, h, hS]
    have h2 := mul_eq_one_comm.1 h1
    calc g * UnitaryLift.EvenFormMatrix 2 A * gᴴ = (g * (UnitaryLift.EvenFormMatrix 2 A * gᴴ * UnitaryLift.EvenFormMatrix 2 A)) * UnitaryLift.EvenFormMatrix 2 A := by
          simp only [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = _ := by rw [h2, Matrix.one_mul]
def eMap : ArithmeticGroupCohomology.UUq F →* GUq F :=
  (UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 F)).subtype.codRestrict (GUq F) fun g => ⟨1, one_pos, by
    have h : g.1.val * UnitaryLift.EvenFormMatrix 2 F * g.1.valᴴ = UnitaryLift.EvenFormMatrix 2 F := g.2
    have := (swap_iff _).1 h
    simpa using this⟩
def epsMap : ArithmeticGroupCohomology.UUa F →* GUa F :=
  (UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).subtype.codRestrict (GUa F) fun g => ⟨1, by
    have h : g.1.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * g.1.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := g.2
    have := (swap_iff _).1 h
    simpa using this⟩
theorem eMap_inj : Function.Injective (eMap (F := F)) := fun a b h =>
  Subtype.ext (congrArg (fun x : GUq F => x.1) h)
theorem epsMap_inj : Function.Injective (epsMap (F := F)) := fun a b h =>
  Subtype.ext (congrArg (fun x : GUa F => x.1) h)
def qCoe (c : ℚ) : UnitarySimilitudeShimura.RationalFiniteAdeles F := ⟨algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F),
  Subring.le_topologicalClosure _ ⟨c, by simp⟩⟩
def qUnit (c : ℚ) (hc : c ≠ 0) : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ where
  val := qCoe c
  inv := qCoe c⁻¹
  val_inv := Subtype.ext (by
    have h : (c : F) * ((c⁻¹ : ℚ) : F) = 1 := by
      have : (c : F) ≠ 0 := by exact_mod_cast hc
      push_cast; exact mul_inv_cancel₀ this
    show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) = 1
    rw [← map_mul, h, map_one])
  inv_val := Subtype.ext (by
    have h : ((c⁻¹ : ℚ) : F) * (c : F) = 1 := by
      have : (c : F) ≠ 0 := by exact_mod_cast hc
      push_cast; exact inv_mul_cancel₀ this
    show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) = 1
    rw [← map_mul, h, map_one])
theorem rat_sim (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) (c : ℚ) (h : γ.valᴴ * UnitaryLift.EvenFormMatrix 2 F * γ.val = (c : F) • UnitaryLift.EvenFormMatrix 2 F) :
    (rationalToAdelicGL₆ γ).valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (rationalToAdelicGL₆ γ).val =
      algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  have e : (rationalToAdelicGL₆ γ).val = γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := rfl
  have s : (UnitaryLift.EvenFormMatrix 2 F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := UnitaryLift.evenFormMatrix_map _
  rw [e, ← conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F), ← s, ← Matrix.map_mul, ← Matrix.map_mul, h]
  ext i j; simp
theorem rat_mem (γ : GUq F) : rationalToAdelicGL₆ γ.1 ∈ GUa F := by
  obtain ⟨c, h0, h⟩ := γ.2
  exact ⟨qUnit c h0.ne', rat_sim γ.1 c h⟩
def iotaMap : GUq F →* GUa F :=
  ((Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).comp (GUq F).subtype).codRestrict (GUa F) rat_mem
theorem nu_unique {ν ν' : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ} (h : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) =
    ((ν' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : ν = ν' := by
  have := congrFun (congrFun h (.inl 0)) (.inr 0)
  simp only [Matrix.smul_apply, UnitaryLift.EvenFormMatrix, fromBlocks_apply₁₂, one_apply_eq, smul_eq_mul, mul_one] at this
  exact Units.ext (Subtype.ext this)
def similitudeFactor₂ (x : GUa F) : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ := x.2.choose
theorem similitudeFactor_spec₂ (x : GUa F) :
    x.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x.1.val = ((similitudeFactor₂ x : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  x.2.choose_spec
def adelicSimilitude : GUa F →* (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ where
  toFun x := similitudeFactor₂ x
  map_one' := nu_unique ((similitudeFactor_spec₂ 1).symm.trans (by simp))
  map_mul' a b := nu_unique ((similitudeFactor_spec₂ (a * b)).symm.trans (by
    have ha := similitudeFactor_spec₂ a
    have hb := similitudeFactor_spec₂ b
    rw [Subgroup.coe_mul, Units.val_mul, conjTranspose_mul, show b.1.valᴴ * a.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (a.1.val * b.1.val) =
      b.1.valᴴ * (a.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * a.1.val) * b.1.val by simp only [Matrix.mul_assoc], ha, Matrix.mul_smul,
      Matrix.smul_mul, hb, smul_smul]
    simp))
theorem adelicSimilitude_spec (x : GUa F) :
    x.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x.1.val = ((adelicSimilitude x : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  similitudeFactor_spec₂ x
theorem adelicSimilitude_eq (x : GUa F) (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ)
    (h : x.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x.1.val = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : adelicSimilitude x = ν :=
  nu_unique ((adelicSimilitude_spec x).symm.trans h)
theorem adelicSimilitude_eps (u : ArithmeticGroupCohomology.UUa F) : adelicSimilitude (epsMap u) = 1 := adelicSimilitude_eq _ _ (by
  have h : u.1.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.1.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := u.2
  have := (swap_iff _).1 h
  show u.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.1.val = _
  simpa using this)
theorem range_eq : (epsMap (F := F)).range = (adelicSimilitude (F := F)).ker := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩; exact adelicSimilitude_eps u
  · intro h
    have h1 : x.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x.1.val = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      rw [adelicSimilitude_spec, MonoidHom.mem_ker.1 h]; simp
    exact ⟨⟨x.1, (swap_iff _).2 h1⟩, rfl⟩
theorem range_normal : (epsMap (F := F)).range.Normal := by
  rw [range_eq]; exact MonoidHom.normal_ker _
theorem sq_eq (γ : ArithmeticGroupCohomology.UUq F) : iotaMap (eMap γ) = epsMap (ArithmeticGroupCohomology.unitaryRationalToAdelic F γ) := rfl
end AdelicSimilitudeCharacter
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace RationalLevelSimilitude
open AdelicSimilitudeCharacter
section dat
variable {k : Type} [Field k] [NumberField k] (D : MiddleDegreeVanishing.SG.Dat k)
theorem no_prime (δ : D.G) (hΛ : ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) (p q : ℕ) (hc : Nat.Coprime p q)
    (h : ∀ y y', q • D.ψ (δ • y) (δ • y') = p • D.ψ y y') (l : ℕ) (hl : l.Prime) (hq : l ∣ q) : False := by
  have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
  let j₀ : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  let y : D.V := (l : ℚ)⁻¹ • D.e j₀
  have hy : l • y = D.e j₀ := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  have hny : y ∉ D.Λ := by
    intro hm
    have := D.e_ind l (Pi.single j₀ 1) y hm (by simpa [Pi.single_apply] using hy.symm) j₀
    simp only [Pi.single_eq_same] at this
    exact hl.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  apply hny
  refine (D.perf y).2 fun y' hy' => ?_
  obtain ⟨q', rfl⟩ := hq
  have h1 : l • D.ψ y y' = 0 := by
    rw [← AddMonoidHom.smul_apply, ← map_nsmul, hy]
    exact (D.perf _).1 (D.e_mem j₀) y' hy'
  have h2 : p • D.ψ y y' = 0 := by
    have e2 : l • δ • y = δ • D.e j₀ := by
      rw [← hy]; exact (map_nsmul (DistribSMul.toAddMonoidHom D.V δ) l y).symm
    have e3 : l • D.ψ (δ • y) (δ • y') = 0 := by
      rw [← AddMonoidHom.smul_apply, ← map_nsmul, e2]
      exact (D.perf _).1 ((hΛ _).2 (D.e_mem j₀)) _ ((hΛ _).2 hy')
    rw [← h y y', mul_comm, mul_smul, e3, smul_zero]
  have h4 : Nat.gcd l p = 1 := Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) hc.symm
  have h3 : addOrderOf (D.ψ y y') ∣ 1 := h4 ▸
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.2 h1) (addOrderOf_dvd_iff_nsmul_eq_zero.2 h2)
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.1 h3
theorem ratio_one (δ : D.G) (hΛ : ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) (r : ℚ) (hr : 0 < r)
    (h : ∀ y y', r.den • D.ψ (δ • y) (δ • y') = r.num.natAbs • D.ψ y y') : r = 1 := by
  have hc : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h1 : r.den = 1 := by
    by_contra hne
    obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd hne
    exact no_prime D δ hΛ _ _ hc h l hl hd
  have h2 : r.num.natAbs = 1 := by
    by_contra hne
    obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd hne
    refine no_prime D δ⁻¹ (fun y => ?_) _ _ hc.symm (fun y y' => ?_) l hl hd
    · rw [← hΛ (δ⁻¹ • y), smul_inv_smul]
    · have := h (δ⁻¹ • y) (δ⁻¹ • y')
      rw [smul_inv_smul, smul_inv_smul] at this
      exact this.symm
  have h3 : r.num = 1 := by
    have := Rat.num_pos.2 hr
    omega
  rw [← Rat.num_div_den r, h1, h3]; simp
end dat
theorem psi_sim (c : UnitarySimilitudeSetting F) (δ : c.D.G) (y y' : c.D.V) : c.D.ψ (δ • y) (δ • y') =
    c.χ (((adelicSimilitude (c.eG δ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ *
      (star (c.eV y) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ c.eV y')))) := by
  rw [c.ψ_eq, c.groupEquiv_smul, c.groupEquiv_smul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    adelicSimilitude_spec, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_left_comm]
theorem level_rat (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (x : GUa F) (hx : x ∈ kLevel c i) (r : ℚ) (hr : 0 < r)
    (h : adelicSimilitude x = qUnit r hr.ne') : r = 1 := by
  obtain ⟨δ, hδ, rfl⟩ := hx
  refine ratio_one c.D δ hδ.1 r hr fun y y' => ?_
  have hν : ((adelicSimilitude (c.eG δ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (r : F) := by
    have h' : adelicSimilitude (c.eG δ) = qUnit r hr.ne' := h
    rw [h']; rfl
  rw [psi_sim, hν, c.ψ_eq y y', ← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  congr 2
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, r.num.natAbs = N ∧ (N : ℤ) = r.num :=
    ⟨_, rfl, Int.natAbs_of_nonneg (Rat.num_pos.2 hr).le⟩
  have e : (r.den : ℚ) * r = (N : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num, ← hN', Int.cast_natCast]
  rw [hN]
  calc (r.den : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (r : F) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((r.den : F) * (r : F)) := by
        rw [map_mul, map_natCast]
    _ = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F) := by
        congr 1; exact_mod_cast e
    _ = _ := map_natCast _ _
theorem rat_level (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (γ : GUq F) (k : GUa F) (hk : k ∈ kLevel c i)
    (h : iotaMap γ * k ∈ (epsMap (F := F)).range) : γ ∈ (eMap (F := F)).range := by
  obtain ⟨r, h0, hr⟩ := γ.2
  have e1 : adelicSimilitude (iotaMap γ) = qUnit r h0.ne' := adelicSimilitude_eq _ _ (AdelicSimilitudeCharacter.rat_sim γ.1 r hr)
  have e2 : adelicSimilitude (iotaMap γ * k) = 1 := by rw [range_eq] at h; exact h
  have e3 : adelicSimilitude k = qUnit r⁻¹ (inv_pos.2 h0).ne' := by
    rw [map_mul, e1] at e2
    exact (eq_inv_of_mul_eq_one_right e2).trans (Units.ext rfl)
  have e4 := level_rat c i k hk r⁻¹ (inv_pos.2 h0) e3
  have e5 : r = 1 := by simpa using e4
  subst e5
  exact ⟨⟨γ.1, (swap_iff _).2 (by simpa using hr)⟩, Subtype.ext rfl⟩
end RationalLevelSimilitude
end MiddleDegreeVanishing
end
end
section
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckeMapsEtale
open MiddleDegreeVanishing.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem fix_tors (i : Lev D) (M : ℕ) (hM : 0 < M) {a : D.G} (ha : a ∈ (i.full M hM).K) {y : D.V}
    (hy : M • y ∈ D.Λ) : a • y - y ∈ D.Λ := by
  obtain ⟨c, z, hz, e⟩ := D.e_span M (M • y) hM hy
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinv : ∀ v : D.V, (M : ℚ)⁻¹ • (M • v) = v := fun v => by
    rw [← Nat.cast_smul_eq_nsmul ℚ M, smul_smul, inv_mul_cancel₀ hM', one_smul]
  have e' : y = ∑ j, c j • ((M : ℚ)⁻¹ • D.e j) + z := by
    have := congrArg (fun v => (M : ℚ)⁻¹ • v) e
    simp only [hinv, smul_add, Finset.smul_sum] at this
    rw [this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hfix : ∀ j, a • ((M : ℚ)⁻¹ • D.e j) - (M : ℚ)⁻¹ • D.e j ∈ D.Λ := fun j => by
    have := ha.2.2 (Fin.natAdd i.r j)
    simpa [Lev.full, Fin.append_right] using this
  have hz' : a • z - z ∈ D.Λ := D.Λ.sub_mem ((ha.1 z).2 hz) hz
  have e2 : a • y - y = ∑ j, c j • (a • ((M : ℚ)⁻¹ • D.e j) - (M : ℚ)⁻¹ • D.e j) + (a • z - z) := by
    conv_lhs => rw [e']
    rw [smul_add, Finset.smul_sum]
    simp only [smul_comm a (c _), smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e2]
  exact D.Λ.add_mem (D.Λ.sum_mem fun j _ => zsmul_mem (hfix j) (c j)) hz'

theorem conj_lvl (i : Lev D) (δ : D.G) : ∃ (M : ℕ) (hM : 0 < M), ∀ a ∈ (i.full M hM).K,
    a ∈ i.K ∧ δ⁻¹ * a * δ ∈ i.K := by
  obtain ⟨n₁, h₁, H₁⟩ := D.G_commensurable δ
  obtain ⟨n₂, h₂, H₂⟩ := D.G_commensurable δ⁻¹
  have hn : 0 < i.n := by have := i.hn; omega
  have hR : 0 < i.n * i.m := Nat.mul_pos hn i.hm
  have hM : 0 < i.n * i.m * n₁ * n₂ := Nat.mul_pos (Nat.mul_pos hR h₁) h₂
  refine ⟨_, hM, fun a ha => ⟨⟨ha.1, ha.2.1, fun s => ?_⟩, ?_⟩⟩
  · have := ha.2.2 (Fin.castAdd _ s)
    simpa [Lev.full] using this
  have hn₂ : (n₂ : ℚ) ≠ 0 := by exact_mod_cast h₂.ne'
  have key : ∀ a ∈ (i.full _ hM).K, ∀ y : D.V, (i.n * i.m) • y ∈ D.Λ → (δ⁻¹ * a * δ) • y - y ∈ D.Λ := by
    intro a ha y hy
    let w : D.V := (n₂ : ℚ)⁻¹ • (δ • y)
    have hw : n₂ • w = δ • y := by
      rw [← Nat.cast_smul_eq_nsmul ℚ n₂, smul_smul, mul_inv_cancel₀ hn₂, one_smul]
    have hMw : (i.n * i.m * n₁ * n₂) • w ∈ D.Λ := by
      rw [mul_smul, hw, mul_comm (i.n * i.m) n₁, mul_smul, smul_comm (i.n * i.m) δ y]
      exact H₁ _ hy
    have h1 := fix_tors i _ hM ha hMw
    have e1 : n₂ • δ⁻¹ • (a • w - w) = δ⁻¹ • (a • (n₂ • w) - n₂ • w) := by
      rw [smul_comm n₂ δ⁻¹, smul_sub n₂, smul_comm n₂ a]
    have e2 : (δ⁻¹ * a * δ) • y - y = n₂ • δ⁻¹ • (a • w - w) := by
      rw [e1, hw, smul_sub, inv_smul_smul, mul_smul, mul_smul]
    rw [e2]
    exact H₂ _ h1
  have sub : ∀ a ∈ (i.full _ hM).K, ∀ y ∈ D.Λ, (δ⁻¹ * a * δ) • y ∈ D.Λ := fun a ha y hy => by
    have := D.Λ.add_mem (key a ha y (nsmul_mem hy _)) hy
    rwa [sub_add_cancel] at this
  refine ⟨fun y => ⟨fun h => ?_, sub a ha y⟩, fun j => key a ha _ ?_, fun s => key a ha _ ?_⟩
  · have h2 := sub a⁻¹ ((i.full _ hM).K.inv_mem ha) _ h
    have e : (δ⁻¹ * a⁻¹ * δ) • (δ⁻¹ * a * δ) • y = y := by
      simp [mul_smul]
    rwa [e] at h2
  · have hn' : (i.n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : i.n • (i.n : ℚ)⁻¹ • D.e j = D.e j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ i.n, smul_smul, mul_inv_cancel₀ hn', one_smul]
    rw [mul_comm, mul_smul, e]
    exact nsmul_mem (D.e_mem j) _
  · rw [mul_comm, mul_smul, smul_comm]
    exact nsmul_mem (i.hx s) _

def HeckeMapEtale : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (s₀ : 𝓞 k →+* ℂ)
  (S : Sh i s₀) (S' : Sh i' s₀), Function.Injective s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : ℂ) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ Etale a ∧
    ∀ (p p' : InfiniteLevelPoint₃ D s₀) (u : NaiveModuliObject₃ i' ℂ) (u' : NaiveModuliObject₃ i ℂ) (x : Sp ℂ ⟶ S'.X), Rel δ p p' → IsImageAtLevel₃ i' p u → IsImageAtLevel₃ i p' u' →
      x ≫ S'.c = S'.pt (RingHom.id ℂ) u → x ≫ a ≫ S.c = S.pt (RingHom.id ℂ) u'

theorem bound (δ : D.G) : ∃ M : ℕ, 0 < M ∧ IsUnit (M : ℂ) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ := by
  obtain ⟨n₁, h₁, H₁⟩ := D.G_commensurable δ
  obtain ⟨n₂, h₂, H₂⟩ := D.G_commensurable δ⁻¹
  refine ⟨n₂ * n₁, Nat.mul_pos h₂ h₁, isUnit_iff_ne_zero.2 (by exact_mod_cast (Nat.mul_pos h₂ h₁).ne'),
    fun y hy => ⟨?_, ?_⟩⟩
  · rw [mul_smul]; exact nsmul_mem (H₁ y hy) _
  · rw [mul_comm, mul_smul]; exact nsmul_mem (H₂ y hy) _

theorem step (se : ShEx) (hm : HeckeMapEtale) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) {s₀ : 𝓞 k →+* ℂ}
    (hs : Function.Injective s₀) {i : Lev D} (S : Sh i s₀) {p p' : InfiniteLevelPoint₃ D s₀} {o o' : NaiveModuliObject₃ i ℂ} {δ : D.G}
    (hr : Rel δ p p') (hL : IsImageAtLevel₃ i p o) (hL' : IsImageAtLevel₃ i p' o') {x x' : Sp ℂ ⟶ S.X}
    (hx : x ≫ S.c = S.pt (RingHom.id ℂ) o) (hx' : x' ≫ S.c = S.pt (RingHom.id ℂ) o') (d : ℕ)
    (hd : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d x) : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d x' := by
  obtain ⟨M, hM, hK⟩ := conj_lvl i δ
  obtain ⟨S₂⟩ := Hk.nonempty_shimuraIntegralModel se hs (i.full M hM)
  obtain ⟨a₁, ha₁, ea₁, pa₁⟩ := hm k D i (i.full M hM) 1 s₀ S S₂ hs (fun a ha => by simpa using (hK a ha).1)
    (bound 1)
  obtain ⟨a₂, ha₂, ea₂, pa₂⟩ := hm k D i (i.full M hM) δ s₀ S S₂ hs (fun a ha => (hK a ha).2) (bound δ)
  obtain ⟨o₂, y, hL₂, hy⟩ := Hk.lift S₂ hs lc en (RingHom.id ℂ) p
  have c1 : y ≫ a₁ ≫ S.c = S.pt (RingHom.id ℂ) o :=
    pa₁ p p o₂ o y ((rc k D ℂ _).1 p) hL₂ hL hy
  have c2 : y ≫ a₂ ≫ S.c = S.pt (RingHom.id ℂ) o' := pa₂ p p' o₂ o' y hr hL₂ hL' hy
  have := Hk.mono_c S
  have e1 : x = y ≫ a₁ := (cancel_mono S.c).1 (by rw [hx, Category.assoc, c1])
  have e2 : x' = y ≫ a₂ := (cancel_mono S.c).1 (by rw [hx', Category.assoc, c2])
  have := (Hk.shimuraIntegralModel_finiteType_separated S).2
  rw [e1] at hd
  rw [e2]
  exact _root_.UnitaryShimuraModels.LevelGroupFixedPoints.isSmoothOfDimAt_transfer a₁ a₂ ha₁ ha₂ y d hd

end HeckeMapsEtale
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing
structure SmoothnessInputs : Prop where
  se : MiddleDegreeVanishing.SG.ShEx
  hm : HeckeMapsEtale.HeckeMapEtale
  lc : MiddleDegreeVanishing.SG.LevelStructureCalculus
  en : MiddleDegreeVanishing.SG.Entry
  rc : MiddleDegreeVanishing.SG.RelCalc
  ue : UniformisationExists₃
  us : UniformisationSurjective₄
  ui : UnIff
  uh : UniformisationHolomorphicLifts
namespace SmoothnessAlongAction
open MiddleDegreeVanishing.SG
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (H : SmoothnessInputs) {c : UnitarySimilitudeSetting F} {i : Lev c.D}
  (S : Sh i c.sC)
include H

omit H in
theorem specMap_id_complex₂ : EtaleCohomologyTheory.specMapOfRingHom₂ (RingHom.id ℂ) = 𝟙 (EtaleCohomologyTheory.Sp ℂ) := by simp [EtaleCohomologyTheory.specMapOfRingHom₂]

theorem ex {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (x : GUa F) : ∃ y, PtOf c i S Z x y := by
  obtain ⟨p, hp⟩ := H.us F c Z x hZ
  obtain ⟨o, y, hL, hy⟩ := Hk.lift S c.sC_inj H.lc H.en (RingHom.id ℂ) p
  exact ⟨y, (Hk.ovr S (RingHom.id ℂ) o y hy).trans specMap_id_complex₂, p, o, hL, hp, hy⟩

theorem surj (hU : UnitaryLift.Unr F) (y : EtaleCohomologyTheory.Sp ℂ ⟶ S.X) (hy : y ≫ S.f = 𝟙 _) :
    ∃ Z x, UniformisedCompactification.IsNeg Z ∧ PtOf c i S Z x y := by
  obtain ⟨o, p, e, hL⟩ := Hk.pts S c.sC_inj H.lc (RingHom.id ℂ) y (hy.trans specMap_id_complex₂.symm)
  obtain ⟨Z, x, hZ, hu⟩ := H.ue F c p hU
  exact ⟨Z, x, hZ, hy, p, o, hL, hu, e.symm⟩

theorem same_iff {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F} {y y' : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hZ : UniformisedCompactification.IsNeg Z)
    (hZ' : UniformisedCompactification.IsNeg Z') (h : PtOf c i S Z x y) (h' : PtOf c i S Z' x' y') :
    y = y' ↔ ∃ a ∈ i.K, ∃ γ ∈ GUq F, (∃ g : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd g ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) g) ∧
      x'.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG a).1 := by
  obtain ⟨-, p, o, hL, hu, hy⟩ := h
  obtain ⟨-, p', o', hL', hu', hy'⟩ := h'
  have hc := (H.lc c.k c.D ℂ _ i (Hk.isUnit_discriminant₅ c.sC_inj (RingHom.id ℂ))).2.2 p p' o o' hL hL'
  have := Hk.mono_c S
  constructor
  · rintro rfl
    obtain ⟨a, ha, hr⟩ := hc.1 ((S.pt_iff (RingHom.id ℂ) o o').1 (hy.symm.trans hy'))
    exact ⟨a, ha, (H.ui F c p p' Z Z' x x' a hZ hZ' hu hu').1 hr⟩
  · rintro ⟨a, ha, hr⟩
    have hi := hc.2 ⟨a, ha, (H.ui F c p p' Z Z' x x' a hZ hZ' hu hu').2 hr⟩
    exact (cancel_mono S.c).1 (by rw [hy, hy', (S.pt_iff (RingHom.id ℂ) o o').2 hi])

theorem sm {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F} {y y' : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hZ : UniformisedCompactification.IsNeg Z)
    (hZ' : UniformisedCompactification.IsNeg Z') (h : PtOf c i S Z x y) (h' : PtOf c i S Z' x' y') (δ : c.D.G) (γ : GUq F)
    (g : UniformisedCompactification.PlacewiseMatrixTwo F) (hg : UniformisedCompactification.detProd g ≠ 0) (e : Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.1.val Z) g)
    (ex : x'.1 = rationalToAdelicGL₆ γ.1 * x.1 * (c.eG δ).1) (d : ℕ) (hd : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y) :
    _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y' := by
  obtain ⟨-, p, o, hL, hu, hy⟩ := h
  obtain ⟨-, p', o', hL', hu', hy'⟩ := h'
  have hr := (H.ui F c p p' Z Z' x x' δ hZ hZ' hu hu').2 ⟨γ.1, γ.2, ⟨g, hg, e⟩, ex⟩
  exact HeckeMapsEtale.step H.se H.hm H.lc H.en H.rc c.sC_inj S hr hL hL' hy hy' d hd

theorem smoothAt_iff_of_rational_translate₂ {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F} {y y' : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hZ : UniformisedCompactification.IsNeg Z)
    (hZ' : UniformisedCompactification.IsNeg Z') (h : PtOf c i S Z x y) (h' : PtOf c i S Z' x' y') (δ : c.D.G) (γ : GUq F)
    (g : UniformisedCompactification.PlacewiseMatrixTwo F) (hg : UniformisedCompactification.detProd g ≠ 0) (e : Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.1.val Z) g)
    (ex : x'.1 = rationalToAdelicGL₆ γ.1 * x.1 * (c.eG δ).1) (d : ℕ) :
    _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y ↔ _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y' := by
  obtain ⟨-, p, o, hL, hu, hy⟩ := h
  obtain ⟨-, p', o', hL', hu', hy'⟩ := h'
  have hr := (H.ui F c p p' Z Z' x x' δ hZ hZ' hu hu').2 ⟨γ.1, γ.2, ⟨g, hg, e⟩, ex⟩
  have hr' := (H.rc c.k c.D ℂ c.sC).2.2.1 δ p p' hr
  exact ⟨HeckeMapsEtale.step H.se H.hm H.lc H.en H.rc c.sC_inj S hr hL hL' hy hy' d,
    HeckeMapsEtale.step H.se H.hm H.lc H.en H.rc c.sC_inj S hr' hL' hL hy' hy d⟩

end SmoothnessAlongAction
end MiddleDegreeVanishing
end
end
end
section
section
open NumberField Set Metric Module Topology
noncomputable section
namespace MiddleDegreeVanishing
namespace LowRankChartMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable (F) in
abbrev FrameNormedSpace₂ : Type := InfinitePlace F → UniformisedCompactification.RankFourIndex → Fin 2 → ℂ
variable (F) in
abbrev FrameChangeNormedSpace₂ : Type := InfinitePlace F → Fin 2 → Fin 2 → ℂ
def toE (Z : UniformisedCompactification.Frame₃ F) : FrameNormedSpace₂ F := Z
def toM (g : FrameChangeNormedSpace₂ F) : UniformisedCompactification.PlacewiseMatrixTwo F := g
def toH (g : UniformisedCompactification.PlacewiseMatrixTwo F) : FrameChangeNormedSpace₂ F := g
def phi {e : ℕ} (γ : Matrix UniformisedCompactification.RankFourIndex UniformisedCompactification.RankFourIndex F) (v : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F) (p : (Fin e → ℂ) × FrameChangeNormedSpace₂ F) : FrameNormedSpace₂ F :=
  toE (UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ (v p.1)) (toM p.2))

theorem phi_apply {e : ℕ} (γ : Matrix UniformisedCompactification.RankFourIndex UniformisedCompactification.RankFourIndex F) (v : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F) (p : (Fin e → ℂ) × FrameChangeNormedSpace₂ F)
    (w : InfinitePlace F) (a : UniformisedCompactification.RankFourIndex) (b : Fin 2) :
    phi γ v p w a b = ∑ k, (∑ l, w.embedding (γ a l) * toE (v p.1) w l k) * p.2 w k b := by
  show (γ.map w.embedding * v p.1 w * toM p.2 w) a b = _
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rfl

theorem phi_diff {e : ℕ} (γ : Matrix UniformisedCompactification.RankFourIndex UniformisedCompactification.RankFourIndex F) (v : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F) {s : Set (Fin e → ℂ)}
    (hv : DifferentiableOn ℂ v s) : DifferentiableOn ℂ (phi γ v) (s ×ˢ univ) := by
  have h : DifferentiableOn ℂ (fun z => toE (v z)) s := hv
  have hc : ∀ w l k, DifferentiableOn ℂ (fun p : (Fin e → ℂ) × FrameChangeNormedSpace₂ F => toE (v p.1) w l k) (s ×ˢ univ) :=
    fun w l k => (differentiableOn_pi.1 (differentiableOn_pi.1 (differentiableOn_pi.1 h w) l) k).comp
      differentiableOn_fst fun p hp => hp.1
  refine differentiableOn_pi.2 fun w => differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => ?_
  simp only [phi_apply]
  refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul ?_ ?_
  · exact DifferentiableOn.fun_sum fun l _ => (hc w l k).const_mul _
  · exact Differentiable.differentiableOn (by fun_prop)

omit [IsCMField F] in
theorem rank_lt {e : ℕ} (h : e < 4 * Fintype.card (InfinitePlace F)) :
    finrank ℝ ((Fin e → ℂ) × FrameChangeNormedSpace₂ F) < finrank ℝ (FrameNormedSpace₂ F) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  omega

theorem chart_meagre {e : ℕ} {r : ℝ} (hr : 0 < r) (v : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F) (hv : DifferentiableOn ℂ v (ball 0 r))
    (G : Set (Matrix UniformisedCompactification.RankFourIndex UniformisedCompactification.RankFourIndex F)) (hG : G.Countable) (W : Set (FrameNormedSpace₂ F))
    (h : e < 4 * Fintype.card (InfinitePlace F) ∨ ∃ D : Set (FrameNormedSpace₂ F), W ⊆ closure D ∧
      ∀ u ∈ D, ∀ γ ∈ G, ∀ z ∈ ball (0 : Fin e → ℂ) r, ∀ g : UniformisedCompactification.PlacewiseMatrixTwo F, u ≠ toE (UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ (v z)) g)) :
    IsMeagre {u | u ∈ W ∧ ∃ γ ∈ G, ∃ z ∈ ball (0 : Fin e → ℂ) (r / 2), ∃ g : UniformisedCompactification.PlacewiseMatrixTwo F,
      u = toE (UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ (v z)) g)} := by
  have hsub : closedBall (0 : Fin e → ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  let K : Matrix UniformisedCompactification.RankFourIndex UniformisedCompactification.RankFourIndex F → ℕ → Set (FrameNormedSpace₂ F) := fun γ m =>
    phi γ v '' (closedBall 0 (r / 2) ×ˢ closedBall 0 m)
  have hss : ∀ m : ℕ, closedBall (0 : Fin e → ℂ) (r / 2) ×ˢ closedBall (0 : FrameChangeNormedSpace₂ F) m ⊆ ball 0 r ×ˢ univ :=
    fun m => prod_mono hsub (subset_univ _)
  have hK : ∀ γ m, IsClosed (K γ m) := fun γ m =>
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((phi_diff γ v hv).continuousOn.mono (hss m))).isClosed
  have hM : ∀ γ ∈ G, IsMeagre (⋃ m : ℕ, K γ m ∩ W) := fun γ hγ => by
    refine isMeagre_iUnion fun m => UnitarySimilitudeShimura.UniformisationPurity.meagre_of (hK γ m) ?_
    rcases h with h | ⟨D, hD, h⟩
    · rw [UnitarySimilitudeShimura.UniformisationPurity.int_empty (rank_lt h) (phi γ v) _ (((phi_diff γ v hv).mono (hss m)).restrictScalars ℝ),
        empty_inter]
    · rw [eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨u, hu1, huD⟩ := mem_closure_iff.1 (hD hw.2) _ isOpen_interior hw.1
      obtain ⟨⟨z, g⟩, ⟨hz, -⟩, rfl⟩ := interior_subset hu1
      exact h _ huD γ hγ z (hsub hz) (toM g) rfl
  refine (isMeagre_biUnion hG hM).mono ?_
  rintro u ⟨hu, γ, hγ, z, hz, g, rfl⟩
  obtain ⟨m, hm⟩ := exists_nat_ge ‖toH g‖
  exact mem_biUnion hγ (mem_iUnion.2 ⟨m, ⟨(z, toH g), ⟨ball_subset_closedBall hz, by simpa using hm⟩, rfl⟩, hu⟩)

end LowRankChartMeagre
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace AffineSubvarietyMeagre
open MiddleDegreeVanishing.SG MiddleDegreeVanishing.LowRankChartMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (H : SmoothnessInputs) {c : UnitarySimilitudeSetting F} {i : Lev c.D}
  (S : Sh i c.sC) (x₀ : GUa F)
def toF (u : FrameNormedSpace₂ F) : UniformisedCompactification.Frame₃ F := u
def FramesOverSet (Sx : Set S.X) : Set (FrameNormedSpace₂ F) :=
  {u | UniformisedCompactification.IsNeg (toF u) ∧ ∃ y, PtOf c i S (toF u) x₀ y ∧ UnitarySimilitudeShimura.UniformisationPurity.pt y ∈ Sx}

omit [IsCMField F] in
theorem neg_det {Z : UniformisedCompactification.Frame₃ F} {g : UniformisedCompactification.PlacewiseMatrixTwo F} (h : UniformisedCompactification.IsNeg (UniformisedCompactification.changeFrame₃ Z g)) : UniformisedCompactification.detProd g ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun w _ h0 => ?_
  obtain ⟨x, hx, hgx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hw : (-((Z w * g w)ᴴ * UniformisedCompactification.Sfm ℂ * (Z w * g w))).PosDef := h w
  have e : (-((Z w * g w)ᴴ * UniformisedCompactification.Sfm ℂ * (Z w * g w))) *ᵥ x = 0 := by
    rw [← Matrix.mul_assoc, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hgx, Matrix.mulVec_zero, neg_zero]
  have := hw.dotProduct_mulVec_pos hx
  rw [e, dotProduct_zero] at this
  exact lt_irrefl _ this

theorem isMeagre_framesOverSet_of_locally [IsNoetherian S.X] (Sx : Set S.X)
    (h : ∀ p ∈ Sx, ∃ O : Set S.X, IsOpen O ∧ p ∈ O ∧ IsMeagre (FramesOverSet S x₀ (O ∩ Sx))) : IsMeagre (FramesOverSet S x₀ Sx) := by
  refine (TopologicalSpace.NoetherianSpace.isCompact Sx).induction_on (p := fun s => IsMeagre (FramesOverSet S x₀ s))
    ?_ ?_ ?_ ?_
  · exact IsMeagre.empty.mono fun u hu => (hu.2.choose_spec.2 : _ ∈ (∅ : Set S.X)).elim
  · intro s t hst ht
    refine ht.mono fun u hu => ?_
    obtain ⟨h1, y, h2, h3⟩ := hu
    exact ⟨h1, y, h2, hst h3⟩
  · intro s t hs ht
    refine (hs.union ht).mono fun u hu => ?_
    obtain ⟨h1, y, h2, h3⟩ := hu
    exact h3.imp (fun h => ⟨h1, y, h2, h⟩) fun h => ⟨h1, y, h2, h⟩
  · intro p hp
    obtain ⟨O, h1, h2, h3⟩ := h p hp
    exact ⟨_, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2)) self_mem_nhdsWithin, h3⟩

include H in
theorem aff_meagre (hU' : UnitaryLift.Unr F) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (a : EtaleCohomologyTheory.Sp T ⟶ S.X) (ha : a ≫ S.f = EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap ℂ T))
    (h : n < 4 * Fintype.card (InfinitePlace F) ∨ ∃ D : Set (FrameNormedSpace₂ F), {u | UniformisedCompactification.IsNeg (toF u)} ⊆ closure D ∧
      ∀ u ∈ D, UniformisedCompactification.IsNeg (toF u) ∧ ∀ y, PtOf c i S (toF u) x₀ y → ∀ σ : T →ₐ[ℂ] ℂ, EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ a ≠ y) :
    IsMeagre {u | UniformisedCompactification.IsNeg (toF u) ∧ ∃ y, PtOf c i S (toF u) x₀ y ∧ ∃ σ : T →ₐ[ℂ] ℂ, EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ a = y} := by
  choose ch xx v hv hzz using fun σ₀ => H.uh F c i S T n a σ₀ ha hU'
  obtain ⟨C, hC, hU⟩ := UnitarySimilitudeShimura.UniformisationPurity.cov T (fun σ₀ => (ch σ₀).σ '' ball 0 ((ch σ₀).r / 2)) fun σ₀ => by
    obtain ⟨s, ε, hε, hn⟩ := (ch σ₀).nhd ((ch σ₀).r / 2) (half_pos (ch σ₀).pos)
    refine ⟨s, ε, hε, fun σ hσ => ?_⟩
    obtain ⟨z, hz, e⟩ := hn σ hσ
    exact ⟨z, ball_subset_ball (min_le_right _ _) hz, e⟩
  let G : (T →ₐ[ℂ] ℂ) → Set (Matrix UniformisedCompactification.RankFourIndex UniformisedCompactification.RankFourIndex F) := fun σ₀ =>
    {M | ∃ γ ∈ GUq F, M = γ.val ∧ ∃ a' ∈ i.K, x₀.1 = rationalToAdelicGL₆ γ * (xx σ₀).1 * (c.eG a').1}
  have hG : ∀ σ₀, (G σ₀).Countable := fun σ₀ => by
    have : Countable (Matrix UniformisedCompactification.RankFourIndex UniformisedCompactification.RankFourIndex F) := inferInstanceAs (Countable (UniformisedCompactification.RankFourIndex → UniformisedCompactification.RankFourIndex → F))
    exact Set.to_countable _
  refine (isMeagre_biUnion hC fun σ₀ _ => chart_meagre (ch σ₀).pos (v σ₀) (hv σ₀) (G σ₀) (hG σ₀)
    {u | UniformisedCompactification.IsNeg (toF u)} ?_).mono ?_
  · refine h.imp id ?_
    rintro ⟨D, hD, h⟩
    refine ⟨D, hD, fun u hu M hM z hz g e => ?_⟩
    obtain ⟨hun, hav⟩ := h u hu
    obtain ⟨γ, hγ, rfl, a', ha', hx⟩ := hM
    obtain ⟨y, hy⟩ := SmoothnessAlongAction.ex H S hun x₀
    have e' : toF u = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val (v σ₀ z)) g := e
    have hg : UniformisedCompactification.detProd g ≠ 0 := neg_det (e' ▸ hun)
    exact hav y hy _ ((SmoothnessAlongAction.same_iff H S (hzz σ₀ z hz).1 hun (hzz σ₀ z hz).2 hy).2
      ⟨a', ha', γ, hγ, ⟨g, hg, e'⟩, hx⟩)
  · rintro u ⟨hun, y, hy, σ, rfl⟩
    obtain ⟨σ₀, h0, z, hz', rfl⟩ := mem_iUnion₂.1 (hU ▸ mem_univ σ : σ ∈ ⋃ x ∈ C, _)
    have hzb : z ∈ ball 0 (ch σ₀).r := ball_subset_ball (half_le_self (ch σ₀).pos.le) hz'
    obtain ⟨a', ha', γ, hγ, ⟨g, -, e⟩, hx⟩ :=
      (SmoothnessAlongAction.same_iff H S (hzz σ₀ z hzb).1 hun (hzz σ₀ z hzb).2 hy).1 rfl
    exact mem_biUnion h0 ⟨hun, γ.val, ⟨γ, hγ, rfl, a', ha', hx⟩, z, hz', g, e⟩

end AffineSubvarietyMeagre
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology
noncomputable section
namespace MiddleDegreeVanishing
namespace ClosedSubvarietyMeagre
open MiddleDegreeVanishing.SG MiddleDegreeVanishing.LowRankChartMeagre MiddleDegreeVanishing.AffineSubvarietyMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (H : SmoothnessInputs) {c : UnitarySimilitudeSetting F} {i : Lev c.D}
  (S : Sh i c.sC) (x₀ : GUa F)
include H

theorem isMeagre_smoothLocus_of_dense_notMem (hU' : UnitaryLift.Unr F) [IsNoetherian S.X] [LocallyOfFiniteType S.f] (d : ℕ)
    (h : d < 4 * Fintype.card (InfinitePlace F) ∨ ∃ D : Set (FrameNormedSpace₂ F), {u | UniformisedCompactification.IsNeg (toF u)} ⊆ closure D ∧
      ∀ u ∈ D, UniformisedCompactification.IsNeg (toF u) ∧ ∀ y, PtOf c i S (toF u) x₀ y → UnitarySimilitudeShimura.UniformisationPurity.pt y ∉ UnitarySimilitudeShimura.UniformisationPurity.SmoothLocusOfDim S.f d) :
    IsMeagre (FramesOverSet S x₀ (UnitarySimilitudeShimura.UniformisationPurity.SmoothLocusOfDim S.f d)) := by
  refine isMeagre_framesOverSet_of_locally S x₀ _ ?_
  rintro p ⟨U, hp, hU⟩
  obtain ⟨A, _, _, a, _, ⟨q, hq⟩, ha, hs⟩ := UnitarySimilitudeShimura.UniformisationPurity.std_rel (U.ι ≫ S.f) d ⟨p, hp⟩
  rw [← Category.assoc] at ha
  have := UnitarySimilitudeShimura.UniformisationPurity.finiteType_of_isOpenImmersion (a ≫ U.ι) ha
  refine ⟨range (a ≫ U.ι), (a ≫ U.ι).isOpenEmbedding.isOpen_range, ⟨q, ?_⟩, ?_⟩
  · change U.ι (a q) = p
    rw [hq]; rfl
  · refine (aff_meagre H S x₀ hU' A d _ ha (h.imp id ?_)).mono ?_
    · rintro ⟨D, hD, h⟩
      refine ⟨D, hD, fun u hu => ⟨(h u hu).1, fun y hy σ e => (h u hu).2 y hy ?_⟩⟩
      rw [← e, UnitarySimilitudeShimura.UniformisationPurity.pt_comp]
      refine ⟨U, ?_, hU⟩
      have hm : (a ≫ U.ι) (UnitarySimilitudeShimura.UniformisationPurity.pt (EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom)) ∈ Set.range U.ι := ⟨a _, rfl⟩
      rwa [Scheme.Opens.range_ι] at hm
    · intro u hu
      obtain ⟨hun, y, hy, hyS⟩ := hu
      obtain ⟨σ, hσ⟩ := UnitarySimilitudeShimura.UniformisationPurity.factor (a ≫ U.ι) ha y hy.1 hyS.1
      exact ⟨hun, y, hy, σ, hσ⟩

theorem isMeagre_closed_of_dense_notMem (hU' : UnitaryLift.Unr F) [IsNoetherian S.X] [LocallyOfFiniteType S.f] (Sx : Set S.X) (hS : IsClosed Sx)
    (D : Set (FrameNormedSpace₂ F)) (hD : {u | UniformisedCompactification.IsNeg (toF u)} ⊆ closure D)
    (h : ∀ u ∈ D, UniformisedCompactification.IsNeg (toF u) ∧ ∀ y, PtOf c i S (toF u) x₀ y → UnitarySimilitudeShimura.UniformisationPurity.pt y ∉ Sx) :
    IsMeagre (FramesOverSet S x₀ Sx) := by
  refine isMeagre_framesOverSet_of_locally S x₀ _ fun p _ => ?_
  obtain ⟨A, _, _, a, _, hp, ha⟩ := UnitarySimilitudeShimura.UniformisationPurity.aff_ex S.f p
  have := UnitarySimilitudeShimura.UniformisationPurity.finiteType_of_isOpenImmersion a ha
  refine ⟨range a, a.isOpenEmbedding.isOpen_range, hp, ?_⟩
  have hc : IsClosed (X := PrimeSpectrum A) (a ⁻¹' Sx) := hS.preimage a.continuous
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hc
  have key : ∀ σ : A →ₐ[ℂ] ℂ, UnitarySimilitudeShimura.UniformisationPurity.pt (EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ a) ∈ Sx ↔ ∀ b ∈ I, σ b = 0 := fun σ => by
    rw [UnitarySimilitudeShimura.UniformisationPurity.pt_comp]
    refine Iff.trans (Set.ext_iff.1 hI (UnitarySimilitudeShimura.UniformisationPurity.pt (EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom))) ?_
    refine forall₂_congr fun b _ => ?_
    change σ b ∈ IsLocalRing.maximalIdeal ℂ ↔ _
    simp
  let M : Set (A →ₐ[ℂ] ℂ) → Prop := fun s => IsMeagre {u | UniformisedCompactification.IsNeg (toF u) ∧
    ∃ y, PtOf c i S (toF u) x₀ y ∧ ∃ σ ∈ s, EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ a = y}
  have := UnitarySimilitudeShimura.UniformisationPurity.strat A M (IsMeagre.empty.mono fun u hu => by
      obtain ⟨-, -, -, σ, hσ, -⟩ := hu
      exact hσ.elim)
    (fun s t hst ht => ht.mono fun u hu => by
      obtain ⟨h1, y, h2, σ, h3, h4⟩ := hu
      exact ⟨h1, y, h2, σ, hst h3, h4⟩)
    (fun s t hs ht => (hs.union ht).mono fun u hu => by
      obtain ⟨h1, y, h2, σ, h3, h4⟩ := hu
      exact h3.imp (fun h => ⟨h1, y, h2, σ, h, h4⟩) fun h => ⟨h1, y, h2, σ, h, h4⟩) I
    (fun T _ _ _ n _ φ hφ => by
      have e : ∀ σ : T →ₐ[ℂ] ℂ, EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ EtaleCohomologyTheory.specMapOfRingHom₂ φ.toRingHom ≫ a =
          EtaleCohomologyTheory.specMapOfRingHom₂ (σ.comp φ).toRingHom ≫ a := fun σ => by
        rw [← Category.assoc, ← Spec.map_comp]; rfl
      refine (aff_meagre H S x₀ hU' T n (EtaleCohomologyTheory.specMapOfRingHom₂ φ.toRingHom ≫ a) (by rw [Category.assoc, ha, UnitarySimilitudeShimura.UniformisationPurity.spm_algHom_comp_spm_algebraMap])
        (Or.inr ⟨D, hD, fun u hu => ⟨(h u hu).1, fun y hy σ hσ => (h u hu).2 y hy ?_⟩⟩)).mono ?_
      · rw [← hσ, e, key]
        intro b hb
        simp [hφ b hb]
      · intro u hu
        obtain ⟨h1, y, h2, _, ⟨σ, rfl⟩, h3⟩ := hu
        exact ⟨h1, y, h2, σ, (e σ).trans h3⟩) I le_rfl
  refine this.mono fun u hu => ?_
  obtain ⟨hw, y, hy, hyS⟩ := hu
  obtain ⟨σ, hσ⟩ := UnitarySimilitudeShimura.UniformisationPurity.factor a ha y hy.1 hyS.1
  refine ⟨hw, y, hy, σ, ?_, hσ⟩
  exact (key σ).1 (hσ ▸ hyS.2)

end ClosedSubvarietyMeagre
end MiddleDegreeVanishing
end
end
end
section
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology Matrix
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
def OrbDense : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (Z₀ : UniformisedCompactification.Frame₃ F), UniformisedCompactification.IsNeg Z₀ →
  {Z : UniformisedCompactification.Frame₃ F | UniformisedCompactification.IsNeg Z} ⊆ closure {Z | UniformisedCompactification.IsNeg Z ∧ ∃ γ ∈ GUq F, ∃ g : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd g ≠ 0 ∧
    Z = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z₀) g}
namespace PositiveDefiniteOrbitOpen
open MiddleDegreeVanishing.SG MiddleDegreeVanishing.LowRankChartMeagre MiddleDegreeVanishing.AffineSubvarietyMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem pos_of_re {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (x : Fin 2 → ℂ)
    (h : 0 < (star x ⬝ᵥ M *ᵥ x).re) : 0 < star x ⬝ᵥ M *ᵥ x := by
  have := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.pos_iff]
  exact ⟨h, by simpa using this.symm⟩

theorem isOpen_setOf_posDef₃ {X : Type} [TopologicalSpace X] (f : X → Matrix (Fin 2) (Fin 2) ℂ) (hf : Continuous f)
    (hh : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  rw [isOpen_iff_eventually]
  intro A₀ hA
  have hc : Continuous fun p : X × (Fin 2 → ℂ) => (star p.2 ⬝ᵥ (f p.1) *ᵥ p.2).re :=
    Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd)
      ((hf.comp continuous_fst).matrix_mulVec continuous_snd))
  have hK : IsCompact (Metric.sphere (0 : Fin 2 → ℂ) 1) := isCompact_sphere 0 1
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := A₀)
    (P := fun A x => 0 < (star x ⬝ᵥ (f A) *ᵥ x).re) fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < (star x ⬝ᵥ (f A₀) *ᵥ x).re := (Complex.pos_iff.1 (hA.dotProduct_mulVec_pos hx0)).1
    exact (hc.tendsto (A₀, x)).eventually (lt_mem_nhds h0)
  filter_upwards [h1] with A hA'
  refine PosDef.of_dotProduct_mulVec_pos (hh A) fun x hx => pos_of_re (hh A) x ?_
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h2 := hA' (((‖x‖ : ℂ)⁻¹) • x) (by
    simp [norm_smul, hr])
  have e : star (((‖x‖ : ℂ)⁻¹) • x) ⬝ᵥ (f A) *ᵥ (((‖x‖ : ℂ)⁻¹) • x) =
      (((‖x‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ (f A) *ᵥ x) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp [smul_eq_mul, ← mul_assoc]
    left
    field_simp
  rw [e, Complex.re_ofReal_mul] at h2
  exact (pos_iff_pos_of_mul_pos h2).1 (by positivity)

theorem formMatrix_isHermitian : (UniformisedCompactification.Sfm ℂ).IsHermitian := by
  simp [IsHermitian, UniformisedCompactification.Sfm, fromBlocks_conjTranspose]

omit [IsCMField F] in
theorem neg_open : IsOpen {u : FrameNormedSpace₂ F | UniformisedCompactification.IsNeg (toF u)} := by
  have e : {u : FrameNormedSpace₂ F | UniformisedCompactification.IsNeg (toF u)} = ⋂ w, {u : FrameNormedSpace₂ F | (-((toF u w)ᴴ * UniformisedCompactification.Sfm ℂ * toF u w)).PosDef} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
    rfl
  rw [e]
  refine isOpen_iInter_of_finite fun w => isOpen_setOf_posDef₃ _ ?_ fun u => ?_
  · have h1 : Continuous fun u : FrameNormedSpace₂ F => (toF u w : Matrix UniformisedCompactification.RankFourIndex (Fin 2) ℂ) := continuous_apply w
    exact ((h1.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h1).neg
  · exact (isHermitian_conjTranspose_mul_mul _ formMatrix_isHermitian).neg

omit [IsCMField F] in
theorem neg_ex : ∃ Z : UniformisedCompactification.Frame₃ F, UniformisedCompactification.IsNeg Z := by
  let M : Matrix UniformisedCompactification.RankFourIndex (Fin 2) ℂ := fromRows (-1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have e : -(Mᴴ * UniformisedCompactification.Sfm ℂ * M) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.mul_apply, Fintype.sum_sum_type, UniformisedCompactification.Sfm, fromBlocks, fromRows_apply_inl, fromRows_apply_inr,
        Matrix.one_apply, Matrix.neg_apply] <;> norm_num
  refine ⟨fun _ => M, fun w => ?_⟩
  show (-(Mᴴ * UniformisedCompactification.Sfm ℂ * M)).PosDef
  rw [e]
  exact PosDef.one.smul (by norm_num)

variable (H : SmoothnessInputs) {c : UnitarySimilitudeSetting F} {i : Lev c.D} (S : Sh i c.sC)
def rationalFrameOrbit₂ (Z₀ : UniformisedCompactification.Frame₃ F) : Set (FrameNormedSpace₂ F) :=
  {u | UniformisedCompactification.IsNeg (toF u) ∧ ∃ γ ∈ GUq F, ∃ g : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd g ≠ 0 ∧ toF u = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z₀) g}

include H in
theorem smoothAt_iff_of_mem_rationalFrameOrbit₂ {Z₀ : UniformisedCompactification.Frame₃ F} (hZ₀ : UniformisedCompactification.IsNeg Z₀) {y₀ : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (h₀ : PtOf c i S Z₀ 1 y₀) {u : FrameNormedSpace₂ F}
    (hu : u ∈ rationalFrameOrbit₂ Z₀) {y : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hy : PtOf c i S (toF u) 1 y) (d : ℕ) :
    _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y₀ ↔ _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y := by
  obtain ⟨hun, γ, hγ, g, hg, e⟩ := hu
  refine SmoothnessAlongAction.smoothAt_iff_of_rational_translate₂ H S hZ₀ hun h₀ hy (c.eG.symm (⟨rationalToAdelicGL₆ γ, AdelicSimilitudeCharacter.rat_mem ⟨γ, hγ⟩⟩ : GUa F)⁻¹) ⟨γ, hγ⟩ g hg e
    ?_ d
  rw [MulEquiv.apply_symm_apply]
  simp

end PositiveDefiniteOrbitOpen
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformizationDimLowerBound
open MiddleDegreeVanishing.SG MiddleDegreeVanishing.LowRankChartMeagre MiddleDegreeVanishing.AffineSubvarietyMeagre MiddleDegreeVanishing.PositiveDefiniteOrbitOpen
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (H : SmoothnessInputs) (hO : OrbDense) {c : UnitarySimilitudeSetting F}
  {i : Lev c.D} (S : Sh i c.sC)

theorem dense_of (hO : OrbDense) {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) : {u : FrameNormedSpace₂ F | UniformisedCompactification.IsNeg (toF u)} ⊆ closure (rationalFrameOrbit₂ Z) :=
  hO F Z hZ

include H hO in
theorem smoothAt_of_smoothAt_of_isNeg (hU' : UnitaryLift.Unr F) [IsNoetherian S.X] [LocallyOfFiniteType S.f] {Z₀ : UniformisedCompactification.Frame₃ F} (hZ₀ : UniformisedCompactification.IsNeg Z₀)
    {y₀ : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (h₀ : PtOf c i S Z₀ 1 y₀) (d : ℕ) (hd : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y₀) {Z₁ : UniformisedCompactification.Frame₃ F}
    (hZ₁ : UniformisedCompactification.IsNeg Z₁) {y₁ : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (h₁ : PtOf c i S Z₁ 1 y₁) : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y₁ := by
  by_contra hn
  have hA := ClosedSubvarietyMeagre.isMeagre_smoothLocus_of_dense_notMem H S 1 hU' d (Or.inr ⟨rationalFrameOrbit₂ Z₁, dense_of hO hZ₁, fun u hu => ⟨hu.1, fun y hy hm =>
    hn ((smoothAt_iff_of_mem_rationalFrameOrbit₂ H S hZ₁ h₁ hu hy d).2 ((UnitarySimilitudeShimura.UniformisationPurity.smAt_iff_pt_mem_Sm d y).2 hm))⟩⟩)
  have hB := ClosedSubvarietyMeagre.isMeagre_closed_of_dense_notMem H S 1 hU' _ (UnitarySimilitudeShimura.UniformisationPurity.isOpen_smoothLocus₂ d).isClosed_compl (rationalFrameOrbit₂ Z₀) (dense_of hO hZ₀)
    fun u hu => ⟨hu.1, fun y hy hm => hm ((UnitarySimilitudeShimura.UniformisationPurity.smAt_iff_pt_mem_Sm d y).1 ((smoothAt_iff_of_mem_rationalFrameOrbit₂ H S hZ₀ h₀ hu hy d).1 hd))⟩
  refine not_isMeagre_of_isOpen neg_open ⟨toE Z₀, hZ₀⟩ ((hA.union hB).mono fun u hu => ?_)
  obtain ⟨y, hy⟩ := SmoothnessAlongAction.ex H S hu 1
  by_cases hm : UnitarySimilitudeShimura.UniformisationPurity.pt y ∈ UnitarySimilitudeShimura.UniformisationPurity.SmoothLocusOfDim S.f d
  · exact Or.inl ⟨hu, y, hy, hm⟩
  · exact Or.inr ⟨hu, y, hy, hm⟩

include H in
theorem ge_dim (hU' : UnitaryLift.Unr F) [IsNoetherian S.X] [LocallyOfFiniteType S.f] (d : ℕ)
    (hall : ∀ Z y, UniformisedCompactification.IsNeg Z → PtOf c i S Z 1 y → _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y) :
    4 * Fintype.card (InfinitePlace F) ≤ d := by
  by_contra hlt
  obtain ⟨Z₀, hZ₀⟩ := neg_ex (F := F)
  refine not_isMeagre_of_isOpen neg_open ⟨toE Z₀, hZ₀⟩
    ((ClosedSubvarietyMeagre.isMeagre_smoothLocus_of_dense_notMem H S 1 hU' d (Or.inl (not_le.1 hlt))).mono fun u hu => ?_)
  obtain ⟨y, hy⟩ := SmoothnessAlongAction.ex H S hu 1
  exact ⟨hu, y, hy, (UnitarySimilitudeShimura.UniformisationPurity.smAt_iff_pt_mem_Sm d y).1 (hall _ _ hu hy)⟩

end UniformizationDimLowerBound
end MiddleDegreeVanishing
end
end
section
open NumberField Set Topology Matrix
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace FrameBlockCoordinateContinuity
open MiddleDegreeVanishing.LowRankChartMeagre MiddleDegreeVanishing.AffineSubvarietyMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def frameUpperBlock₃ (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) : Matrix (Fin 2) (Fin 2) ℂ := toRows₁ (Z w)
def frameLowerBlock₃ (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) : Matrix (Fin 2) (Fin 2) ℂ := toRows₂ (Z w)
def psi (Z : UniformisedCompactification.Frame₃ F) : FrameChangeNormedSpace₂ F := toH fun w => frameUpperBlock₃ Z w * (frameLowerBlock₃ Z w)⁻¹

theorem form_eq (M : Matrix UniformisedCompactification.RankFourIndex (Fin 2) ℂ) :
    Mᴴ * UniformisedCompactification.Sfm ℂ * M = (toRows₁ M)ᴴ * toRows₂ M + (toRows₂ M)ᴴ * toRows₁ M := by
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_sum_type, UniformisedCompactification.Sfm, fromBlocks, toRows₁, toRows₂, Matrix.one_apply,
    Fin.sum_univ_two]
  ring

omit [IsCMField F] in
theorem det_bot {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (w : InfinitePlace F) : (frameLowerBlock₃ Z w).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hB⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := (hZ w).dotProduct_mulVec_pos hx
  have hB' : toRows₂ (Z w) *ᵥ x = 0 := hB
  rw [form_eq, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    hB', Matrix.mulVec_zero, dotProduct_zero, zero_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, hB', star_zero, zero_dotProduct, neg_zero] at h1
  exact lt_irrefl _ h1

omit [IsCMField F] in
theorem psi_eq {Z Z' : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z') (h : psi Z = psi Z') :
    ∃ g : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd g ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ Z g := by
  have key : Z' = UniformisedCompactification.changeFrame₃ Z fun w => (frameLowerBlock₃ Z w)⁻¹ * frameLowerBlock₃ Z' w := by
    funext w
    have hw : frameUpperBlock₃ Z w * (frameLowerBlock₃ Z w)⁻¹ = frameUpperBlock₃ Z' w * (frameLowerBlock₃ Z' w)⁻¹ := congrFun h w
    have u : IsUnit (frameLowerBlock₃ Z w).det := isUnit_iff_ne_zero.2 (det_bot hZ w)
    have u' : IsUnit (frameLowerBlock₃ Z' w).det := isUnit_iff_ne_zero.2 (det_bot hZ' w)
    have e1 : frameUpperBlock₃ Z w * ((frameLowerBlock₃ Z w)⁻¹ * frameLowerBlock₃ Z' w) = frameUpperBlock₃ Z' w := by
      rw [← Matrix.mul_assoc, hw, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u', Matrix.mul_one]
    have e2 : frameLowerBlock₃ Z w * ((frameLowerBlock₃ Z w)⁻¹ * frameLowerBlock₃ Z' w) = frameLowerBlock₃ Z' w := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u, Matrix.one_mul]
    show Z' w = Z w * ((frameLowerBlock₃ Z w)⁻¹ * frameLowerBlock₃ Z' w)
    rw [← fromRows_toRows (Z' w), ← fromRows_toRows (Z w), fromRows_mul]
    exact congrArg₂ fromRows e1.symm e2.symm
  exact ⟨_, neg_det (key ▸ hZ'), key⟩

omit [IsCMField F] in
theorem psi_cont {E : Type} [TopologicalSpace E] {v : E → UniformisedCompactification.Frame₃ F} {s : Set E}
    (hv : ContinuousOn (fun z => toE (v z)) s) (hn : ∀ z ∈ s, UniformisedCompactification.IsNeg (v z)) :
    ContinuousOn (fun z => psi (v z)) s := by
  refine continuousOn_pi.2 fun w => ?_
  have hc : ∀ a b, ContinuousOn (fun z => toE (v z) w a b) s := fun a b =>
    continuousOn_pi.1 (continuousOn_pi.1 (continuousOn_pi.1 hv w) a) b
  have hA : ContinuousOn (fun z => frameUpperBlock₃ (v z) w) s :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => hc (Sum.inl a) b
  have hB : ContinuousOn (fun z => frameLowerBlock₃ (v z) w) s :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => hc (Sum.inr a) b
  have hdet : ContinuousOn (fun z => (frameLowerBlock₃ (v z) w).det) s :=
    (Continuous.matrix_det continuous_id).comp_continuousOn hB
  have hadj : ContinuousOn (fun z => (frameLowerBlock₃ (v z) w).adjugate) s :=
    (Continuous.matrix_adjugate continuous_id).comp_continuousOn hB
  have hI : ContinuousOn (fun z => (frameLowerBlock₃ (v z) w)⁻¹) s := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hdet.inv₀ fun z hz => det_bot (hn z hz) w).smul hadj
  exact (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hI)

end FrameBlockCoordinateContinuity
end MiddleDegreeVanishing
end
end
end
