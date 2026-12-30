import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Nonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.CoverSigns
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.IntegralLemmas
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.CosetRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover
theorem uni_ind {A : Type} [CommRing A] {n : ℕ} (t : Aˣ) (ht : t.val = 2) (P : GL (Fin n) A → Prop)
    (mul : ∀ a b, UniT a → UniT b → P a → P b → P (a * b))
    (col : ∀ r d, UniT r → d * r * d⁻¹ = r * r → P (r * r)) (ν) (hν : UniT ν) : P ν := by
  have key : ∀ k : ℕ, ∀ ν : GL (Fin n) A, UniT ν →
      (∀ i j : Fin n, k ≤ (j : ℕ) → ν.val i j = (1 : Matrix _ _ A) i j) → P ν := by
    intro k
    induction k with
    | zero =>
      intro ν _ h
      have : ν = 1 * 1 := Units.ext (by ext i j; simpa using h i j (Nat.zero_le _))
      rw [this]; exact col 1 1 UniT.one (by simp)
    | succ k ih =>
      intro ν hν h
      by_cases hk : k < n
      swap
      · exact ih ν hν fun i j hj => absurd (lt_of_le_of_lt hj j.2) hk
      set K : Fin n := ⟨k, hk⟩
      let X : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => if j = K ∧ i < K then ν.val i j else 0
      have hX : ∀ (Y : Matrix (Fin n) (Fin n) A) i j, (X * Y) i j = X i K * Y K j := fun Y i j => by
        rw [Matrix.mul_apply, Finset.sum_eq_single K] <;> simp +contextual [X]
      have XX : X * X = 0 := by ext i j; rw [hX]; simp [X]
      have h2 : (t⁻¹).val + (t⁻¹).val = 1 := by rw [← two_mul, ← ht]; simp
      let r : GL (Fin n) A := ⟨1 + (t⁻¹).val • X, 1 - (t⁻¹).val • X,
        by simp [add_mul, mul_sub, XX], by simp [sub_mul, mul_add, XX]⟩
      have hr : UniT r := fun i j hij => by
        have : X i j = 0 := by
          simp only [X, Matrix.of_apply]; rw [if_neg]; rintro ⟨rfl, h⟩; exact absurd h (not_lt.2 hij)
        simp [r, this]
      have rr : (r * r).val = 1 + X := by
        simp only [r, Units.val_mul, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, XX, smul_zero, add_zero]
        rw [add_assoc, ← add_smul, h2, one_smul]
      have hc := col r (dg fun i => if i < K then t else 1) hr (Units.ext (by
        ext i j
        rw [diagonalGL_conj_val, rr]
        by_cases e : j = K ∧ i < K
        · obtain ⟨rfl, e⟩ := e
          simp [r, X, e, Matrix.one_apply_ne e.ne]
        · have : X i j = 0 := by simp only [X, Matrix.of_apply]; rw [if_neg e]
          by_cases e' : i = j
          · subst e'; simp [r, this]
          · simp [r, this, Matrix.one_apply_ne e']))
      have hi : ((r * r)⁻¹).val = 1 - X := by
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [rr]; simp [add_mul, mul_sub, XX]
      have := mul _ _ (hr.mul hr) ((hr.mul hr).inv.mul hν) hc (ih _ ((hr.mul hr).inv.mul hν) fun i j hj => by
        rw [Units.val_mul, hi, sub_mul, one_mul, Matrix.sub_apply, hX]
        rcases hj.eq_or_lt with e | e
        · have : j = K := Fin.ext e.symm
          subst this
          rw [hν K K le_rfl]
          by_cases e : i < K
          · simp [X, e, Matrix.one_apply_ne e.ne]
          · simp [X, e, hν i K (not_lt.1 e)]
        · rw [h i j e, h K j e, Matrix.one_apply_ne (fun e' : K = j => by simp [← e', K] at e)]; simp)
      rwa [mul_inv_cancel_left] at this
  exact key n ν hν fun i j hj => absurd j.2 (not_lt.2 hj)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem leviUnipotentRadical_mem_iff {a : AdelicGL F S0 (Fin n)} : a ∈ LeviUnipotentRadical F S0 n ↔ UniT a.1 ∧ UniT a.2 := by
  have hw : StrictAnti fun i : Fin n => -(i : ℤ) := fun i j h => by simpa using h
  rw [mem_adelicRadicalGL_iff, isUnitriangular_iff_radical hw, isUnitriangular_iff_radical hw]
theorem leviUnipotentRadical_induction (P : AdelicGL F S0 (Fin n) → Prop) (mul : ∀ a ∈ LeviUnipotentRadical F S0 n, ∀ b ∈ LeviUnipotentRadical F S0 n, P a → P b → P (a * b))
    (col : ∀ r ∈ LeviUnipotentRadical F S0 n, ∀ d, d * r * d⁻¹ = r * r → P (r * r)) (ν) (hν : ν ∈ LeviUnipotentRadical F S0 n) : P ν := by
  obtain ⟨h1, h2⟩ := leviUnipotentRadical_mem_iff.1 hν
  have e : ν = (ν.1, 1) * (1, ν.2) := by simp
  have two : ∀ {A : Type} [CommRing A] (f : F →+* A),
    (Units.map f.toMonoidHom (Units.mk0 2 two_ne_zero)).val = 2 := fun f => by simp [map_ofNat]
  suffices h : P ((ν.1, 1) * (1, ν.2)) by rwa [← e] at h
  refine mul (ν.1, 1) (leviUnipotentRadical_mem_iff.2 ⟨h1, .one⟩) (1, ν.2) (leviUnipotentRadical_mem_iff.2 ⟨.one, h2⟩) ?_ ?_
  · refine uni_ind _ (two (toSemilocalRing F S0)) (fun a => P (a, 1)) (fun a b ha hb pa pb => ?_) (fun r d hr e => ?_) _ h1
    · simpa using mul _ (leviUnipotentRadical_mem_iff.2 ⟨ha, .one⟩) _ (leviUnipotentRadical_mem_iff.2 ⟨hb, .one⟩) pa pb
    · simpa using col (r, 1) (leviUnipotentRadical_mem_iff.2 ⟨hr, .one⟩) (d, 1) (by simp [e])
  · refine uni_ind _ (two (toFiniteAdelesAway F S0)) (fun a => P (1, a)) (fun a b ha hb pa pb => ?_) (fun r d hr e => ?_) _ h2
    · simpa using mul _ (leviUnipotentRadical_mem_iff.2 ⟨.one, ha⟩) _ (leviUnipotentRadical_mem_iff.2 ⟨.one, hb⟩) pa pb
    · simpa using col (1, r) (leviUnipotentRadical_mem_iff.2 ⟨.one, hr⟩) (1, d) (by simp [e])
theorem ker_comm {z : AdelicMetaplecticGroup C M} (hz : prH C M z = 1) (x : AdelicMetaplecticGroup C M) : z * x = x * z ∧ z * z = 1 := by
  have h1 : ∀ w, z.1.1 w = 1 ∨ z.1.1 w = (C.re w).zz := fun w => ((C.re w).ker _).1 (by rw [proj_real_component_eq, hz]; rfl)
  have h2 : ∀ v, z.1.2 v = 1 ∨ z.1.2 v = (C.fin v).zz := fun v => ((C.fin v).ker _).1 (by rw [pr_fin_eq_prH_component, hz]; rfl)
  have h3 : ∀ v, z.2.1.2 v = 1 ∨ z.2.1.2 v = (M v).zz := fun v => ((M v).ker _).1 (by rw [proj_finite_component_eq, hz]; simp)
  have h4 : z.2.1.1 = 1 := congrArg Prod.snd hz
  have zR : ∀ w, (C.re w).zz * (C.re w).zz = 1 := fun w => by
    rcases ((C.re w).ker ((C.re w).zz * (C.re w).zz)).1 (by simp [realMetaplectic_proj_center_eq_one]) with e | e
    · exact e
    · rw [mul_eq_left.1 e, mul_one]
  constructor
  · refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_))
      (Subtype.ext (Prod.ext ?_ (funext fun v => ?_)))
    · rcases h1 w with e | e <;> simp [e, (C.re w).central]
    · rcases h2 v with e | e <;> simp [e, (C.fin v).central]
    · simp [h4]
    · rcases h3 v with e | e <;> simp [e, (M v).central]
  · refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_))
      (Subtype.ext (Prod.ext ?_ (funext fun v => ?_)))
    · rcases h1 w with e | e <;> simp [e, zR]
    · rcases h2 v with e | e <;> simp [e, Mp.central_mul_self]
    · simp [h4]
    · rcases h3 v with e | e <;> simp [e, Mp.central_mul_self]
theorem sq_eq {x y : AdelicMetaplecticGroup C M} (h : prH C M x = prH C M y) : x * x = y * y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x * y⁻¹, by simp⟩
  have hz : prH C M z = 1 := by simpa [metaplecticProjection_mul] using h
  rw [mul_assoc, ← mul_assoc y, ← (ker_comm hz y).1, ← mul_assoc, ← mul_assoc, (ker_comm hz y).2, one_mul]
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
theorem exists_Φ (t : AdelicMetaplecticGroup C M) : ∃ ΦR Φ, IsPureSchwartzTensor Φ ∧ ωA C M ΦR Φ t 0 0 = 1 := by
  obtain ⟨Φ0, h0⟩ := E4.exists_S1 n
  refine ⟨(fun w => (C.re w).ω (t.1.1 w)⁻¹ Φ0, fun v => (C.fin v).ω (t.1.2 v)⁻¹ (integralIndicatorSchwartz n _)),
    fun v => (M v).ω (t⁻¹.2.1.2 v) (integralIndicatorSchwartz n _), ?_, ?_⟩
  · filter_upwards [ω_pure (Φ := fun v => integralIndicatorSchwartz n v.1) (.of_forall fun _ => rfl) t⁻¹] with v h
    rw [h]; rfl
  · have e : ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) g x,
      ρ g (ρ g⁻¹ x) = x := fun ρ g x => by rw [← Module.End.mul_apply, ← map_mul]; simp
    simp only [ωA, Prod.snd_inv, Subgroup.coe_inv, Pi.inv_apply, e]
    simp [integralIndicatorSchwartz, integralVectorIndicator, h0, ← Pi.zero_def]

variable (C M) in
def R (x y : AdelicMetaplecticGroup C M) : Prop := prH C M x = prH C M y ∧
  ∀ ΦR Φ, IsPureSchwartzTensor Φ → ∀ t, ωA C M ΦR Φ (x * t) 0 0 = ωA C M ΦR Φ (y * t) 0 0
theorem R.refl (x : AdelicMetaplecticGroup C M) : R M C x x := ⟨rfl, fun _ _ _ _ => rfl⟩
theorem R.symm {x y : AdelicMetaplecticGroup C M} (h : R M C x y) : R M C y x := ⟨h.1.symm, fun a b c d => (h.2 a b c d).symm⟩
theorem R.trans {x y z : AdelicMetaplecticGroup C M} (h : R M C x y) (h' : R M C y z) : R M C x z :=
  ⟨h.1.trans h'.1, fun a b c d => (h.2 a b c d).trans (h'.2 a b c d)⟩
theorem R.ex {x y : AdelicMetaplecticGroup C M} (h : R M C x y) : ∃ z, IsKernelSign C M z 1 ∧ x = z * y := by
  obtain ⟨z, e, hz, rfl⟩ := lift_eq h.1
  obtain ⟨a, b, c, d⟩ := exists_Φ y
  have := h.2 a b c 1
  rw [mul_one, mul_one, ωA_Z c hz, d, mul_one] at this
  exact ⟨z, this ▸ hz, rfl⟩
theorem R.mul {x y : AdelicMetaplecticGroup C M} (h : R M C x y) (a b) : R M C (a * x * b) (a * y * b) := by
  obtain ⟨z, hz, rfl⟩ := h.ex
  refine ⟨by simp [metaplecticProjection_mul, hz.1], fun _ _ c t => ?_⟩
  rw [← mul_assoc a, ← (ker_comm hz.1 a).1, mul_assoc z, mul_assoc z, mul_assoc z, ωA_Z c hz, one_mul]
theorem R.coverRelation_mul {x y x' y' : AdelicMetaplecticGroup C M} (h : R M C x y) (h' : R M C x' y') : R M C (x * x') (y * y') := by
  have a := h.mul 1 x'
  have b := h'.mul y 1
  simp only [one_mul, mul_one] at a b
  exact a.trans b
theorem R.ev {x y : AdelicMetaplecticGroup C M} (h : R M C x y) {f : AdelicMetaplecticGroup C M → ℂ} (hf : ∀ z e x, IsKernelSign C M z e → f (z * x) = e * f x)
    (a b) : f (a * x * b) = f (a * y * b) := by
  obtain ⟨z, hz, e⟩ := (h.mul a b).ex
  rw [e, hf _ _ _ hz, one_mul]
theorem γH_N {a : AdelicGL F S0 (Fin n)} (h : a ∈ LeviUnipotentRadical F S0 n) : γH C M a = γH C M 1 := by
  simp [γH, (leviUnipotentRadical_mem_iff.1 h).1.det, (leviUnipotentRadical_mem_iff.1 h).2.det]
theorem abDet_N {a : AdelicGL F S0 (Fin n)} (h : a ∈ LeviUnipotentRadical F S0 n) : abDet a = 1 := mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ h)
theorem prH_mH_one : prH C M (mH C M 1) = 1 := by rw [metaplecticProjection_leviLift, adelicSiegelLevi_one]
theorem γ1_sq : (γH C M 1)⁻¹ * (γH C M 1)⁻¹ = 1 := by
  obtain ⟨a, b, c, d⟩ := exists_Φ (1 : AdelicMetaplecticGroup C M)
  have : ωA C M a b (mH C M 1 * (mH C M 1 * 1)) 0 0 = 1 := by
    rw [mul_one, (ker_comm prH_mH_one 1).2, d]
  simp only [ωA_m c, abDet_one, d, zero_vecMul, Real.one_rpow, Complex.ofReal_one] at this
  simpa only [mul_one] using this
theorem coverRelation_leviLift_mul {a b : AdelicGL F S0 (Fin n)} (ha : a ∈ LeviUnipotentRadical F S0 n) (hb : b ∈ LeviUnipotentRadical F S0 n) :
    R M C (mH C M (a * b)) (mH C M a * mH C M b * mH C M 1) := by
  refine ⟨by simp [metaplecticProjection_mul, metaplecticProjection_leviLift, adelicSiegelLevi_mul, adelicSiegelLevi_one], fun _ _ c t => ?_⟩
  simp only [mul_assoc, ωA_m c, zero_vecMul, γH_N ha, γH_N hb, γH_N (mul_mem ha hb), abDet_N ha, abDet_N hb,
    abDet_N (mul_mem ha hb), abDet_one, Real.one_rpow, Complex.ofReal_one, one_mul]
  rw [← mul_assoc _ _ (_ * _), γ1_sq, one_mul]
theorem ωA_n0 {ΦR Φ} (c : IsPureSchwartzTensor Φ) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (t : AdelicMetaplecticGroup C M) :
    ωA C M ΦR Φ (nH C M u * t) 0 0 = ωA C M ΦR Φ t 0 0 := by
  obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu
  have h1 : ψ.rr 0 = 1 := by simp [GlobalAddCharacter.rr, GlobalAddCharacter.re]
  have h2 : ψ.af 0 = 1 := by simp [GlobalAddCharacter.af]
  simp [ωA_n c, h1, h2]
theorem R_nn {u u'} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (hu' : u' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) :
    R M C (nH C M (u * u')) (nH C M u * nH C M u') :=
  ⟨by simp [metaplecticProjection_mul, metaplecticProjection_unipotentLift, hu, hu', mul_mem], fun _ _ c t => by
    rw [mul_assoc, ωA_n0 c hu, ωA_n0 c hu', ωA_n0 c (mul_mem hu hu')]⟩
theorem coverRelation_leviLift_unipotentLift (a) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) :
    R M C (mH C M a * nH C M u) (nH C M (mA a * u * (mA a)⁻¹) * mH C M a) :=
  ⟨by simp [metaplecticProjection_mul, metaplecticProjection_unipotentLift, metaplecticProjection_leviLift, hu, mA_conj_mem_siegelRadical a hu], fun _ _ c t => by
    simp only [mul_assoc _ _ t, ωA_m c, ωA_n0 c hu, ωA_n0 c (mA_conj_mem_siegelRadical a hu), zero_vecMul]⟩
theorem R_conj (y : AdelicMetaplecticGroup C M) (α : AdelicGL F S0 (Fin n) → AdelicGL F S0 (Fin n)) (hα : ∀ a b, α (a * b) = α a * α b)
    (hN : ∀ a ∈ LeviUnipotentRadical F S0 n, α a ∈ LeviUnipotentRadical F S0 n) (h : ∀ a, prH C M y * mA a = mA (α a) * prH C M y) (a)
    (ha : a ∈ LeviUnipotentRadical F S0 n) : R M C (y * mH C M a) (mH C M (α a) * y) := by
  have z := fun x => (ker_comm (C := C) (M := M) prH_mH_one x).1
  have key : ∀ a ∈ LeviUnipotentRadical F S0 n, ∀ b ∈ LeviUnipotentRadical F S0 n,
      R M C (y * mH C M a * y⁻¹ * (y * mH C M b * y⁻¹)) (mH C M (α a) * mH C M (α b)) →
      R M C (y * mH C M (a * b) * y⁻¹) (mH C M (α (a * b))) := fun a ha b hb H => by
    refine ((coverRelation_leviLift_mul ha hb).mul y y⁻¹).trans ?_
    rw [hα]
    refine .trans ?_ (coverRelation_leviLift_mul (hN a ha) (hN b hb)).symm
    have := H.coverRelation_mul (R.refl (mH C M 1))
    convert this using 1
    simp only [mul_assoc, inv_mul_cancel_left, z y⁻¹]
  have := leviUnipotentRadical_induction (fun a => R M C (y * mH C M a * y⁻¹) (mH C M (α a)))
    (fun a ha b hb pa pb => key a ha b hb (pa.coverRelation_mul pb)) (fun r hr d _ => key r hr r hr (by
      rw [sq_eq (y := mH C M (α r)) (by simp [metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_leviLift, h])]; exact R.refl _)) a ha
  simpa using this.mul 1 y
def cU (a : AdelicGL F S0 (Fin n)) : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) ≃ₜ* adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) :=
  conjSubgroupEquiv₂ (mA a) fun u => ⟨mA_conj_mem_siegelRadical a, fun h => by simpa [adelicSiegelLevi_inv, mul_assoc] using mA_conj_mem_siegelRadical a⁻¹ h⟩
theorem leviConjugation_val (a : AdelicGL F S0 (Fin n)) (u) : (cU a u).1 = mA a * u.1 * (mA a)⁻¹ := rfl
theorem integral_leviConjugation (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n))) [ν.IsHaarMeasure] {a} (ha : a ∈ LeviUnipotentRadical F S0 n)
    (g : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) → ℂ) : ∫ u, g (cU a u) ∂ν = ∫ u, g u ∂ν := by
  have mul : ∀ a b : AdelicGL F S0 (Fin n), mulEquivHaarChar (cU (a * b)) =
      mulEquivHaarChar (cU a) * mulEquivHaarChar (cU b) := fun a b => by
    rw [mul_comm, ← mulEquivHaarChar_trans]; congr 1
    ext1 u; exact Subtype.ext (by simp [leviConjugation_val, adelicSiegelLevi_mul, mul_assoc])
  have h1 := leviUnipotentRadical_induction (fun a => mulEquivHaarChar (cU a) = 1) (fun a _ b _ pa pb => by simp only [mul, pa, pb, one_mul])
    (fun r hr d e => by
      have h := congrArg (fun a => mulEquivHaarChar (cU a)) (mul_inv_eq_iff_eq_mul.1 e)
      simp only [mul] at h
      have : mulEquivHaarChar (cU r) = 1 := by
        rw [mul_comm, mul_left_inj' (mulEquivHaarChar_pos _).ne'] at h
        exact (mul_eq_left₀ (mulEquivHaarChar_pos _).ne').1 h.symm
      simp only [mul, this, one_mul]) a ha
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n))
  have := Measure.regular_of_isMulLeftInvariant (μ := ν) hK ⟨1, mem_interior_iff_mem_nhds.2 hK1⟩ hK.measure_lt_top.ne
  have h2 := mulEquivHaarChar_smul_map ν (cU a)
  rw [h1, one_smul] at h2
  conv_rhs => rw [← h2]
  exact ((cU a).toHomeomorph.measurableEmbedding.integral_map g).symm
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem desc_cont {f1 f2 : AdelicMetaplecticGroup C M → ℂ} (h1 : GenFn C M f1) (h2 : GenFn C M f2) :
    Continuous fun g => f1 (liftH C M g) * f2 (liftH C M g) := E4.continuous_mul_lift_of_genuine h1 h2
theorem sec_bd (hn : 1 ≤ n) (I : InputsEis ψ m σ0 ℒ M C l ε) {ρ} (hρ : l.Cusp ρ) {du f} (hf : Sec C M ρ du f) :
    ∃ B, ∀ x, ‖f x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (((n : ℝ) + 1) / 2) := by
  obtain ⟨ρ', h1, h2⟩ := E6.sec_false hn hρ hf
  exact E4.sec_bd I.bdd h1 h2
theorem gen_left {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) (y) : GenFn C M fun x => f (y * x) := by
  obtain ⟨h1, h2, J0, J, a, b, c, d⟩ := h
  refine ⟨fun z e x hz => ?_, fun x => ?_, J0, J, a, b, c, fun k p q r => funext fun x => ?_⟩
  · dsimp only
    rw [← mul_assoc, ← (ker_comm hz.1 y).1, mul_assoc, h1 _ _ _ hz]
  · simpa only [mul_assoc] using h2 (y * x)
  · simpa only [rt, mul_assoc] using congrFun (d k p q r) (y * x)
theorem cont_n (hθ : StTheta ψ M C) {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) (y x) :
    Continuous fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) => f (y * nH C M u.1 * x) := by
  obtain ⟨a, b, c, d⟩ := exists_Φ x
  have e : ∀ t, ωH C M a b t 0 = ωA C M a b t 0 0 := fun t => by simp [ωH_eq, ← Pi.zero_def]
  have h2 := (hθ a b c).2.1 0
  refine ((desc_cont (gen_left h y) h2).comp (continuous_subtype_val.mul
    (continuous_const (y := prH C M x)))).congr fun u => ?_
  simp only [Function.comp]
  rw [E4.Gen.mul_eq (E4.GenFn.gen (gen_left h y)) (E4.GenFn.gen h2) (y := nH C M u.1 * x)
    (by rw [metaplecticProjection_lift, metaplecticProjection_mul, metaplecticProjection_unipotentLift u.2]; rfl), e, ωA_n0 c u.2, d, mul_one, mul_assoc]
theorem low_triv {β : Sym n F} {a b a'} (h : (wSp n F)⁻¹ * nS β * wSp n F = mS a * nS b * mS a') : nS β = 1 := by
  have := congrArg (fun g : Sp n F => g.val.toBlocks₂₁) h
  simp [wSp_inv_val, wSp_val, siegelUnipotent_val, siegelLevi_val, fromBlocks_multiply] at this
  simp [this]
theorem integrable_height_siegelUnipotent (hn : 1 ≤ n) (I : GodementModerateGrowth (F := F) S0 n) {ν E} (hq : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E)
    {γ0 : Sp n F} (h0 : ∀ β a b, γ0 * nS β * γ0⁻¹ = mS a * nS b → nS β = 1) {σ : ℝ} (hσ : (n : ℝ) + 1 < σ) (g) :
    Integrable (fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) => AdelicIwasawaHeight (ιG S0 γ0 * u.1 * g) ^ σ) ν := by
  have : NeZero n := ⟨by omega⟩
  let Pg : Subgroup (Sp n F) := {
    carrier := {g | ∃ a b, g = mS a * nS b}
    one_mem' := ⟨1, 0, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
      exact ⟨a * a', _, by rw [mul_assoc, ← mul_assoc (nS b), siegelUnipotent_mul_siegelLevi, mul_assoc, ← siegelUnipotent_add₂, siegelLevi_mul, mul_assoc]⟩
    inv_mem' := by
      rintro _ ⟨a, b, rfl⟩
      exact ⟨a⁻¹, _, by rw [_root_.mul_inv_rev, ← siegelUnipotent_neg₂, ← siegelLevi_inv, siegelUnipotent_mul_siegelLevi]⟩ }
  obtain ⟨Rp, hR⟩ := exists_reps_left Pg
  have hR' : IsRepsP Rp := fun γ => by
    refine (existsUnique_congr fun r => and_congr_right fun _ => ?_).1 (hR γ)
    exact ⟨fun ⟨_, ⟨a, b, e⟩, h⟩ => ⟨a, b, e ▸ h⟩, fun ⟨a, b, h⟩ => ⟨_, ⟨a, b, rfl⟩, h⟩⟩
  obtain ⟨B, r, hB⟩ := E6.godement_enorm_bound I hR' hσ fun g => (adelicHeight_pos g).le
  have hc : Continuous fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) => AdelicIwasawaHeight (ιG S0 γ0 * u.1 * g) ^ σ :=
    (continuous_adelicHeight.comp (by fun_prop)).rpow_const fun _ => .inl (adelicHeight_pos _).ne'
  have := hq.1
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => Real.rpow_nonneg (adelicHeight_pos _).le _),
    hq.2.1.lintegral_eq_tsum'', ← lintegral_tsum fun δ => by
      exact (hc.comp (continuous_const_mul δ.1)).measurable.ennreal_ofReal.aemeasurable]
  have hb : Continuous fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) => B * (1 + htA (u.1 * g)) ^ r :=
    continuous_const.mul ((continuous_const.add (htA_cont.comp (by fun_prop))).rpow_const
      fun _ => .inl (by have := htA_pos (F := F) (S0 := S0) (n := n); exact (add_pos one_pos (this _)).ne'))
  refine lt_of_le_of_lt (lintegral_mono fun e => le_trans ?_ (hB (e.1 * g))) (hq.integrableOn hb).lintegral_lt_top
  have ex : ∀ δ : (ΓG S0 n).subgroupOf (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n)), ∃ β, δ.1.1 = ιG S0 (nS β) := fun δ => by
    obtain ⟨γ, h⟩ := mem_ΓG.1 δ.2
    have h' : δ.1.1 = ιG S0 γ := h.symm
    obtain ⟨β, rfl⟩ := mem_siegelRadical_iff.1 (rationalEmbedding_mem_adelicUnipotentRadicalSp.1 (h' ▸ δ.1.2))
    exact ⟨β, h'⟩
  choose β hβ using ex
  choose ρ hρ a b hab using fun δ => (hR' (γ0 * nS (β δ))).exists
  refine le_trans (le_of_eq (tsum_congr fun δ => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun δ => (⟨ρ δ, hρ δ⟩ : Rp)) (fun δ δ' h => ?_) _)
  · change ENNReal.ofReal (AdelicIwasawaHeight (ιG S0 γ0 * (δ.1.1 * e.1) * g) ^ σ) = _
    rw [hβ, ← mul_assoc, ← ιG_mul, hab, ιG_mul, ιG_mul, ← mA_ratGL_eq_siegelLevi, mul_assoc, mul_assoc,
      adelicHeight_siegelParabolic_mul _ (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨_, rfl⟩)), adelicAbsDet_rationalGL, one_mul]
  · have h' : ρ δ = ρ δ' := congrArg Subtype.val h
    obtain ⟨a', b', e⟩ := Pg.mul_mem (x := mS (a δ) * nS (b δ)) ⟨_, _, rfl⟩ (Pg.inv_mem (x := mS (a δ') * nS (b δ')) ⟨_, _, rfl⟩)
    have := h0 (β δ + -β δ') a' b' (by
      rw [← e, eq_mul_inv_of_mul_eq (hab δ).symm, eq_mul_inv_of_mul_eq (hab δ').symm, h', siegelUnipotent_add₂, siegelUnipotent_neg₂]; group)
    rw [siegelUnipotent_add₂, siegelUnipotent_neg₂, mul_inv_eq_one] at this
    exact Subtype.ext (Subtype.ext (by rw [hβ, hβ, this]))
end SymplecticTransfer.GlobalIntertwining
end
end
