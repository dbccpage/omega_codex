import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.KoszulComplex
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.PoincareLemma
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
abbrev Frm (G Gf ι : Type) : Type := G × Gf → Finset ι → ℂ
section defs
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
abbrev complexify₂ (M : Matrix (Finset ι) (Finset ι) ℝ) : Matrix (Finset ι) (Finset ι) ℂ := M.map Complex.ofReal
def contr (v : ι → ℝ) : Matrix (Finset ι) (Finset ι) ℂ := ∑ i, (v i : ℂ) • (eps ℂ i)ᵀ
def dRight (Z : S.g) (c : Frm G Gf ι) : Frm G Gf ι := fun x => deriv (fun t => c (x.1 * S.ex Z t, x.2)) 0
def dExt (c : Frm G Gf ι) : Frm G Gf ι := fun x => ∑ i, eps ℂ i *ᵥ dRight S (S.Y i) c x
def dCod (c : Frm G Gf ι) : Frm G Gf ι := fun x => -∑ i, (eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) c x
def IsSmoothForm₂ (c : Frm G Gf ι) : Prop := ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => c (x, y)
def HasDegree₂ (k : ℕ) (c : Frm G Gf ι) : Prop := ∀ x P, P.card ≠ k → c x P = 0
variable (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf)
structure IsEquivariantForm₃ (c : Frm G Gf ι) : Prop where
  eqK : ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ c (x.1 * k, x.2) = c x
  inv : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x
  lev : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x
def IsContinuousForm (c : Frm G Gf ι) : Prop := IsEquivariantForm₃ S Γ L c ∧ ∀ y, Continuous fun x => c (x, y)
def Form (c : Frm G Gf ι) : Prop := IsEquivariantForm₃ S Γ L c ∧ IsSmoothForm₂ S c
def IsExactForm₂ (c : Frm G Gf ι) : Prop := ∃ β, Form S Γ L β ∧ dExt S β = c
def HasCompactSupportMod (c : Frm G Gf ι) : Prop := ∃ Q, IsCompact Q ∧ ∀ x, c x ≠ 0 → ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q
def IsBoundedForm₂ (c : Frm G Gf ι) : Prop := ∃ C, ∀ x, ‖c x‖ ≤ C
def heckeAction₂ (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : Frm G Gf ι := fun x => ArithmeticGroupCohomology.transl _ t (fun y => c (x.1, y)) x.2
def OpenLev : Prop := (∀ u, ‖(L.χ u : ℂ)‖ = 1) ∧ ∃ J : Subgroup Gf, IsOpen (J : Set Gf) ∧ IsCompact (J : Set Gf) ∧
  ∃ h : J ≤ L.K, ∀ u (hu : u ∈ J), L.χ ⟨u, h hu⟩ = 1
def Disc : Prop := ∀ Q : Set (G × Gf), IsCompact Q → (Q ∩ Γ).Finite
def IsStarShapedChart : Prop := ∀ y ∈ S.U, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • y ∈ S.U
def smoothingOperator (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (c : Frm G Gf ι) : Frm G Gf ι :=
  fun x => ∫ z, complexify₂ (Φ z) *ᵥ c (x.1 * z, x.2) ∂μ
abbrev noncompactCombination (y : ι → ℝ) : A := ∑ i, y i • (S.Y i).1
def InCompactLieAlgebra₂ (Z : A) : Prop := ∃ x : κ → ℝ, Z = ∑ a, x a • (S.X a).1
structure ParabolicData where
  P : Subgroup G
  a : ι → ℝ
  A0 : S.g
  hA : A0.1 = noncompactCombination S a
  mem : ∀ t, S.ex A0 t ∈ P
  iw : ∀ x, ∃ p ∈ P, ∃ k ∈ S.K, x = p * k
  cen : ∀ k ∈ P, k ∈ S.K → ∀ t, k * S.ex A0 t = S.ex A0 t * k
  lp : Submodule ℝ A
  lp_ex : ∀ Z : S.g, Z.1 ∈ lp → ∀ t, S.ex Z t ∈ P
  lie : ∀ y, ∃ Z : S.g, Z.1 ∈ lp ∧ InCompactLieAlgebra₂ S (Z.1 - noncompactCombination S y)
  ad : ∀ Z : S.g, Z.1 ∈ lp → ∀ t, S.r (S.ex A0 (-t)) * Z.1 * S.r (S.ex A0 t) ∈ lp
  kc : ∀ Z : S.g, Z.1 ∈ lp → InCompactLieAlgebra₂ S Z.1 → Z.1 * A0.1 = A0.1 * Z.1
  adK : ∀ m ∈ P, m ∈ S.K → ∀ Z : S.g, Z.1 ∈ lp → S.r m * Z.1 * S.r m⁻¹ ∈ lp
variable {S}
def ParabolicData.kk (p : ParabolicData S) (x : G) : G := (p.iw x).choose_spec.2.choose
def ParabolicData.flow (p : ParabolicData S) (t : ℝ) (x : G × Gf) : G × Gf := (x.1 * (p.kk x.1)⁻¹ * S.ex p.A0 t * p.kk x.1, x.2)
def ParabolicData.xi (p : ParabolicData S) (x : G) : ι → ℝ := (S.adp (p.kk x))ᵀ *ᵥ p.a
def ParabolicData.IsAdjointFlowMatrix (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) : Prop := ∀ t y (Z : S.g), Z.1 ∈ p.lp → InCompactLieAlgebra₂ S (Z.1 - noncompactCombination S y) →
  InCompactLieAlgebra₂ S (S.r (S.ex p.A0 (-t)) * Z.1 * S.r (S.ex p.A0 t) - noncompactCombination S (D t *ᵥ y))
def ParabolicData.IsContracting (p : ParabolicData S) : Prop := ∀ t, 0 ≤ t → ∀ y y' (Z : S.g), Z.1 ∈ p.lp → InCompactLieAlgebra₂ S (Z.1 - noncompactCombination S y) →
  InCompactLieAlgebra₂ S (S.r (S.ex p.A0 (-t)) * Z.1 * S.r (S.ex p.A0 t) - noncompactCombination S y') → y' ⬝ᵥ y' ≤ y ⬝ᵥ y
def ParabolicData.pull (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (t : ℝ) (c : Frm G Gf ι) : Frm G Gf ι := fun x =>
  complexify₂ (Lam ((S.adp (p.kk x.1))ᵀ * (D t)ᵀ * S.adp (p.kk x.1))) *ᵥ c (p.flow t x)
def ParabolicData.htpy (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (R : ℝ) (c : Frm G Gf ι) : Frm G Gf ι := fun x =>
  ∫ t in (0 : ℝ)..R, p.pull D t (fun z => contr (p.xi z.1) *ᵥ c z) x
variable (S) in
structure Cusps (Kf : Subgroup Gf) (m : ℕ) where
  par : Fin m → ParabolicData S
  b : Fin m → G × Gf → ℝ
  ctr : ∀ j, (par j).IsContracting
  inv : ∀ j, ∀ γ ∈ Γ, γ.1 ∈ (par j).P → ∀ x, b j (γ * x) = b j x
  uniq : ∀ j, ∀ γ ∈ Γ, ∀ x, 0 < b j x → 0 < b j (γ * x) → γ.1 ∈ (par j).P
  right : ∀ j, ∀ k ∈ S.K, ∀ u ∈ Kf, ∀ x : G × Gf, b j (x.1 * k, x.2 * u) = b j x
  meas : ∀ j y, Measurable fun x => b j (x, y)
  lip : ∀ Q : Set (G × Gf), IsCompact Q → ∃ C, ∀ j x, ∀ q ∈ Q, |b j (x * q) - b j x| ≤ C
  up : ∀ j x t, 0 ≤ t → b j x + t ≤ b j ((par j).flow t x)
  cmp : ∀ j j', j ≠ j' → ∀ γ ∈ Γ, ∀ x t, 0 ≤ t → 0 < b j x → 0 < b j' (γ * x) → b j' (γ * x) ≤ b j' (γ * (par j).flow t x)
  cpt : ∀ T, ∃ Q, IsCompact Q ∧ ∀ x, (∀ j, ∀ γ ∈ Γ, b j (γ * x) ≤ T) → ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q
variable {Γ}
def Cusps.Dec {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S Γ Kf m) (c : Frm G Gf ι) : Prop :=
  ∃ B ε : ℝ, 0 < ε ∧ ∀ x, ‖c x‖ ≤ B ∧ ∀ j, ‖c x‖ ≤ B * Real.exp (-ε * C.b j x)
variable (S) in
structure CentralDirections (r : ℕ) where
  z : Fin r → ι → ℝ
  orth : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0
  Z : Fin r → S.g
  hZ : ∀ j, (Z j).1 = noncompactCombination S (z j)
  comm : ∀ j t x, S.ex (Z j) t * x = x * S.ex (Z j) t
  l : G → Fin r → ℝ
  l_mul : ∀ x y, l (x * y) = l x + l y
  l_smooth : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG l
  l_K : ∀ k ∈ S.K, l k = 0
  l_Y : ∀ i t j, l (S.ex (S.Y i) t) j = t * z j i
def CentralDirections.Bas {r : ℕ} (z : CentralDirections S r) (c : Frm G Gf ι) : Prop :=
  ∀ j (x : G × Gf), contr (z.z j) *ᵥ c x = 0 ∧ ∀ t, c (x.1 * S.ex (z.Z j) t, x.2) = c x
def CentralDirections.CentralFlowSubgroup {r : ℕ} (z : CentralDirections S r) : Subgroup G := Subgroup.closure {x | ∃ j t, x = S.ex (z.Z j) t}
def pullLev {𝒢 : Type} [Group 𝒢] (p : Gf →* 𝒢) (L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢) : ArithmeticGroupCohomology.Level ℂ Gf :=
  ⟨L₀.K.comap p, L₀.χ.comp (p.subgroupComap L₀.K)⟩
variable (Γ) in
structure Quot {r : ℕ} (z : CentralDirections S r) {Γ₀ 𝒢 : Type} [Group Γ₀] [Group 𝒢] (i : Γ₀ →* 𝒢) (p : Gf →* 𝒢) (π : Γ →* Γ₀)
    (L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢) : Prop where
  ps : Function.Surjective p
  πs : Function.Surjective π
  cmp : ∀ γ, i (π γ) = p γ.1.2
  kerLeCenter : p.ker ≤ Subgroup.center Gf
  ker : ∀ γ, π γ = 1 → ∃ s ∈ z.CentralFlowSubgroup, ∃ k ∈ S.K, γ.1.1 = s * k ∧ k ∈ Subgroup.center G
  opn : OpenLev (pullLev p L₀)
  cpt : ∃ Q : Set Gf, IsCompact Q ∧ ∀ u, p u ∈ L₀.K → ∃ q ∈ Q, p u = p q
  prop : ∀ Q : Set (G × Gf), IsCompact Q →
    {γ₀ | ∃ γ, π γ = γ₀ ∧ ∃ q ∈ Q, ∃ q' ∈ Q, ∃ s ∈ z.CentralFlowSubgroup, γ.1.1 * q.1 = q'.1 * s ∧ p (γ.1.2 * q.2) = p q'.2}.Finite
variable (Γ) in
structure ClMap {r : ℕ} (z : CentralDirections S r) {Γ₀ 𝒢 T : Type} [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] (i : Γ₀ →* 𝒢)
    (p : Gf →* 𝒢) {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L₀.Act T) (k : ℕ) (cl : Frm G Gf ι → ArithmeticGroupCohomology.coh a ℂ i k) : Prop where
  lin : ∀ c c' (s : ℂ), Form S Γ (pullLev p L₀) c → z.Bas c → HasDegree₂ k c → dExt S c = 0 → Form S Γ (pullLev p L₀) c' → z.Bas c' →
    HasDegree₂ k c' → dExt S c' = 0 → cl (s • c + c') = algebraMap ℂ T s • cl c + cl c'
  surj : ∀ x, ∃ c, Form S Γ (pullLev p L₀) c ∧ z.Bas c ∧ HasDegree₂ k c ∧ dExt S c = 0 ∧ cl c = x
  ker : ∀ c, Form S Γ (pullLev p L₀) c → z.Bas c → HasDegree₂ k c → dExt S c = 0 →
    (cl c = 0 ↔ ∃ β, Form S Γ (pullLev p L₀) β ∧ z.Bas β ∧ dExt S β = c)
  hk : ∀ c t t', Form S Γ (pullLev p L₀) c → z.Bas c → HasDegree₂ k c → dExt S c = 0 →
    MonoidAlgebra.mapDomain p t' = a.op t → cl (heckeAction₂ t' c) = t • cl c
variable (g : Glob G Gf)
def latticeImage : Subgroup (G × Gf) := g.Γ.map g.e.toMulEquiv.toMonoidHom
def formInnerProduct₂ (c c' : Frm G Gf ι) : ℂ := ∫ x in g.D, ∑ P, c (g.e x) P * conj (c' (g.e x) P) ∂g.μ
def Repr (v : g.π.E) (f : G × Gf → ℂ) : Prop := ∃ φ : C2S g.Γ g.μ g.D g.𝒩, EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ = v ∧ ∀ x, φ.1 x = f (g.e x)
def SmoothedCuspFormDecay {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m) : Prop := ∀ (a : G → ℂ) (f : Gf → ℂ), HasCompactSupport a →
  UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → IsLocallyConstantCompactSupport₂ f → ∃ B ε : ℝ, 0 < ε ∧ ∀ φ : C2S g.Γ g.μ g.D g.𝒩, ∀ y,
    ‖∫ x, g.tensorTestFunction₂ a f x * φ.1 (y * x) ∂g.μ‖ ≤ B * ‖EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ‖ ∧
    ∀ j, ‖∫ x, g.tensorTestFunction₂ a f x * φ.1 (y * x) ∂g.μ‖ ≤ B * ‖EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ‖ * Real.exp (-ε * C.b j (g.e y))
def CuspLev : Prop := ∀ f : G × Gf → ℂ, Continuous f → (∀ γ ∈ latticeImage g, ∀ x, f (γ * x) = f x) →
  (∀ (u : L.K) (x : G × Gf), f (x.1, x.2 * u) = (L.χ u : ℂ) * f x) → SymplecticTransfer.Cuspidal g.Γ g.𝒩 fun x => f (g.e x)
def IsIsotypicVector (M : AutomorphicComparison.Rp Gf) (y : M.Y) : Prop := ∀ u : L.K, M.π u y = (L.χ u : ℂ) • y
variable {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ]
structure HarmonicRepresentative {M : AutomorphicComparison.Rp Gf} (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (h : M.Y →ₗ[ℂ] Frm G Gf ι) : Prop where
  rep : ∀ y P, Repr g (i y (P, default)) fun x => h y x P
  sm : ∀ y, IsSmoothForm₂ S (h y)
  eqK : ∀ y, ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ h y (x.1 * k, x.2) = h y x
  eqv : ∀ u y (x : G × Gf), h (M.π u y) x = h y (x.1, x.2 * u)
  inj : Function.Injective h
  cl : ∀ y, dExt S (h y) = 0 ∧ dCod S (h y) = 0
end defs
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}

theorem pos_eq (C : Cusps S Γ Kf m) (j : Fin m) (x : G × Gf) {γ γ' : G × Gf} (hγ : γ ∈ Γ) (hγ' : γ' ∈ Γ)
    (h : 0 < C.b j (γ * x)) (h' : 0 < C.b j (γ' * x)) : C.b j (γ' * x) = C.b j (γ * x) := by
  have hm : γ' * γ⁻¹ ∈ Γ := Γ.mul_mem hγ' (Γ.inv_mem hγ)
  have e : γ' * γ⁻¹ * (γ * x) = γ' * x := by group
  have hP := C.uniq j _ hm (γ * x) h (by rw [e]; exact h')
  rw [← e, C.inv j _ hm hP]

theorem orbit_bd (C : Cusps S Γ Kf m) (j : Fin m) (x : G × Gf) : ∃ T, ∀ γ ∈ Γ, C.b j (γ * x) ≤ T := by
  by_cases h : ∃ γ ∈ Γ, 0 < C.b j (γ * x)
  · obtain ⟨γ₀, h₀, hp⟩ := h
    refine ⟨C.b j (γ₀ * x), fun γ hγ => ?_⟩
    by_cases hq : 0 < C.b j (γ * x)
    · exact (pos_eq C j x h₀ hγ hp hq).le
    · linarith
  · push_neg at h
    exact ⟨0, h⟩

theorem cpt_bd (C : Cusps S Γ Kf m) (j : Fin m) (Q : Set (G × Gf)) (hQ : IsCompact Q) :
    ∃ T, ∀ γ ∈ Γ, ∀ q ∈ Q, C.b j (γ * q) ≤ T := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨0, fun _ _ q hq => hq.elim⟩
  obtain ⟨T, hT⟩ := orbit_bd C j q₀
  have hQ' : IsCompact ((fun q => q₀⁻¹ * q) '' Q) := hQ.image (continuous_const.mul continuous_id)
  obtain ⟨Cl, hCl⟩ := C.lip _ hQ'
  refine ⟨T + Cl, fun γ hγ q hq => ?_⟩
  have h1 := hCl j (γ * q₀) (q₀⁻¹ * q) ⟨q, hq, rfl⟩
  have e : γ * q₀ * (q₀⁻¹ * q) = γ * q := by group
  rw [e] at h1
  have := (abs_le.mp h1).2
  linarith [hT γ hγ]

theorem exists_height_vanishing_of_hasCompactSupportMod (C : Cusps S Γ Kf m) (j : Fin m) (c : Frm G Gf ι) (hc : HasCompactSupportMod Γ c) :
    ∃ T, ∀ x, T < C.b j x → c x = 0 := by
  obtain ⟨Q, hQ, hs⟩ := hc
  obtain ⟨T, hT⟩ := cpt_bd C j Q hQ
  refine ⟨T, fun x hx => ?_⟩
  by_contra hne
  obtain ⟨γ, hγ, q, hq, rfl⟩ := hs x hne
  linarith [hT γ hγ q hq]

end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspCutoffLimit

section lim
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def halfLineIntegralLimit (f : ℝ → V) : V := limUnder atTop fun n : ℕ => ∫ t in (0 : ℝ)..n, f t

theorem step_bd (f : ℝ → V) (hf : Continuous f) (M ε : ℝ) (hε : 0 < ε) (hM : 0 ≤ M)
    (h : ∀ t, 0 ≤ t → ‖f t‖ ≤ M * Real.exp (-ε * t)) (n : ℕ) :
    dist (∫ t in (0 : ℝ)..n, f t) (∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), f t) ≤ M * Real.exp (-ε) ^ n := by
  have e : (∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), f t) - ∫ t in (0 : ℝ)..n, f t = ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f t :=
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  rw [dist_comm, dist_eq_norm, e]
  have hb : ∀ t ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ), ‖f t‖ ≤ M * Real.exp (-ε) ^ n := by
    intro t ht
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [Set.uIoc_of_le hle] at ht
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine (h t (by linarith [ht.1])).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    nlinarith [ht.1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have e1 : |((n + 1 : ℕ) : ℝ) - n| = 1 := by push_cast; simp
  rwa [e1, mul_one] at this

theorem norm_integral_sub_halfLineIntegralLimit_le (f : ℝ → V) (hf : Continuous f) (M ε : ℝ) (hε : 0 < ε) (hM : 0 ≤ M)
    (h : ∀ t, 0 ≤ t → ‖f t‖ ≤ M * Real.exp (-ε * t)) (n : ℕ) :
    ‖(∫ t in (0 : ℝ)..n, f t) - halfLineIntegralLimit f‖ ≤ M * Real.exp (-ε) ^ n / (1 - Real.exp (-ε)) := by
  have hr : Real.exp (-ε) < 1 := by
    have := Real.exp_lt_exp.2 (show -ε < 0 by linarith); rwa [Real.exp_zero] at this
  have hc := cauchySeq_of_le_geometric _ M hr (f := fun n : ℕ => ∫ t in (0 : ℝ)..n, f t) (step_bd f hf M ε hε hM h)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have : halfLineIntegralLimit f = a := ha.limUnder_eq
  rw [this, ← dist_eq_norm]
  exact dist_le_of_le_geometric_of_tendsto _ M hr (step_bd f hf M ε hε hM h) ha n

theorem geo_tendsto (M ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => M * Real.exp (-ε) ^ n / (1 - Real.exp (-ε))) atTop (𝓝 0) := by
  have hr : Real.exp (-ε) < 1 := by
    have := Real.exp_lt_exp.2 (show -ε < 0 by linarith); rwa [Real.exp_zero] at this
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr).const_mul M
  simpa using this.div_const (1 - Real.exp (-ε))

end lim

section hts
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}

theorem lipschitz_exists_height_bound_mul_compact (C : Cusps S Γ Kf m) (Q : Set G) (hQ : IsCompact Q) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ j (w : G × Gf), ∀ q ∈ Q, |C.b j (w.1 * q, w.2) - C.b j w| ≤ Cl := by
  obtain ⟨c, hc⟩ := C.lip (Q ×ˢ {(1 : Gf)}) (hQ.prod isCompact_singleton)
  refine ⟨max c 0, le_max_right _ _, fun j w q hq => ?_⟩
  have := hc j w (q, 1) ⟨hq, rfl⟩
  have e : w * (q, (1 : Gf)) = (w.1 * q, w.2) := by ext <;> simp
  rw [e] at this
  exact this.trans (le_max_left _ _)

theorem lipschitz_exists_compact_nhds_height_bound (C : Cusps S Γ Kf m) : ∃ (Q : Set G) (Cl : ℝ), Q ∈ 𝓝 (1 : G) ∧ 0 ≤ Cl ∧
    ∀ j (w : G × Gf), ∀ q ∈ Q, |C.b j (w.1 * q, w.2) - C.b j w| ≤ Cl := by
  obtain ⟨Q, hQ, hn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨Cl, h0, h⟩ := lipschitz_exists_height_bound_mul_compact C Q hQ
  exact ⟨Q, Cl, hn, h0, h⟩

theorem nhd_of (Q : Set G) (hQ : Q ∈ 𝓝 (1 : G)) (x₀ : G) : {x | x₀⁻¹ * x ∈ Q} ∈ 𝓝 x₀ := by
  have hc : Continuous fun x => x₀⁻¹ * x := continuous_const.mul continuous_id
  have : Q ∈ 𝓝 (x₀⁻¹ * x₀) := by simpa using hQ
  exact hc.continuousAt this

theorem near (C : Cusps S Γ Kf m) (Q : Set G) (Cl : ℝ)
    (h : ∀ j (w : G × Gf), ∀ q ∈ Q, |C.b j (w.1 * q, w.2) - C.b j w| ≤ Cl) (x₀ x : G) (y : Gf) (hx : x₀⁻¹ * x ∈ Q)
    (γ : G × Gf) (j) : |C.b j (γ * (x, y)) - C.b j (γ * (x₀, y))| ≤ Cl := by
  have := h j (γ * (x₀, y)) _ hx
  have e : ((γ * (x₀, y)).1 * (x₀⁻¹ * x), (γ * (x₀, y)).2) = γ * (x, y) := by
    ext <;> simp [mul_assoc]
  rwa [e] at this
end hts

end CuspCutoffLimit
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspCutoffLimit

variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}

def stab (Γ : Subgroup (G × Gf)) (P : Subgroup G) : Subgroup (G × Gf) := Γ ⊓ P.comap (MonoidHom.fst G Gf)

theorem mem_stab {P : Subgroup G} {γ : G × Gf} (h : γ ∈ Γ) (h' : γ.1 ∈ P) : γ ∈ stab Γ P :=
  Subgroup.mem_inf.2 ⟨h, Subgroup.mem_comap.2 h'⟩

def glue (C : Cusps S Γ Kf m) (j₀ : Fin m) (v : Frm G Gf ι) : Frm G Gf ι := fun x =>
  if h : ∃ γ ∈ Γ, 0 < C.b j₀ (γ * x) then v (h.choose * x) else 0

theorem glue_eq (C : Cusps S Γ Kf m) (j₀ : Fin m) (v : Frm G Gf ι) (hv : ∀ γ ∈ stab Γ (C.par j₀).P, ∀ x, v (γ * x) = v x)
    {x γ : G × Gf} (hγ : γ ∈ Γ) (h : 0 < C.b j₀ (γ * x)) : glue C j₀ v x = v (γ * x) := by
  have hex : ∃ γ ∈ Γ, 0 < C.b j₀ (γ * x) := ⟨γ, hγ, h⟩
  unfold glue
  rw [dif_pos hex]
  obtain ⟨hg, hb⟩ := hex.choose_spec
  generalize hex.choose = g at hg hb ⊢
  have hm : g * γ⁻¹ ∈ Γ := Γ.mul_mem hg (Γ.inv_mem hγ)
  have e : g * γ⁻¹ * (γ * x) = g * x := by group
  have hP := C.uniq j₀ _ hm (γ * x) h (by rw [e]; exact hb)
  rw [← e]
  exact hv _ (mem_stab hm hP) _

theorem glue_zero (C : Cusps S Γ Kf m) (j₀ : Fin m) (v : Frm G Gf ι) {x : G × Gf}
    (h : ¬ ∃ γ ∈ Γ, 0 < C.b j₀ (γ * x)) : glue C j₀ v x = 0 := dif_neg h

theorem b_tau (C : Cusps S Γ Kf m) (j : Fin m) {k : G} (hk : k ∈ S.K) {u : Gf} (hu : u ∈ Kf) (γ x : G × Gf) :
    C.b j (γ * (x.1 * k, x.2 * u)) = C.b j (γ * x) := by
  have := C.right j k hk u hu (γ * x)
  have e : ((γ * x).1 * k, (γ * x).2 * u) = γ * (x.1 * k, x.2 * u) := by ext <;> simp [mul_assoc]
  rwa [e] at this

theorem glue_tau (C : Cusps S Γ Kf m) (j₀ : Fin m) (v : Frm G Gf ι) (hv : ∀ γ ∈ stab Γ (C.par j₀).P, ∀ x, v (γ * x) = v x)
    {k : G} (hk : k ∈ S.K) {u : Gf} (hu : u ∈ Kf) (F F' : (Finset ι → ℂ) → Finset ι → ℂ) (h0 : F 0 = F' 0)
    (h : ∀ w : G × Gf, F (v (w.1 * k, w.2 * u)) = F' (v w)) (x : G × Gf) :
    F (glue C j₀ v (x.1 * k, x.2 * u)) = F' (glue C j₀ v x) := by
  by_cases hx : ∃ γ ∈ Γ, 0 < C.b j₀ (γ * x)
  · obtain ⟨γ, hγ, hb⟩ := hx
    rw [glue_eq C j₀ v hv hγ hb, glue_eq C j₀ v hv hγ (by rw [b_tau C j₀ hk hu]; exact hb), ← h]
    have e : ((γ * x).1 * k, (γ * x).2 * u) = γ * (x.1 * k, x.2 * u) := by ext <;> simp [mul_assoc]
    rw [e]
  · rw [glue_zero C j₀ v hx, glue_zero C j₀ v (fun ⟨γ, hγ, hb⟩ => hx ⟨γ, hγ, by rwa [b_tau C j₀ hk hu] at hb⟩), h0]

theorem glue_form (C : Cusps S Γ Kf m) (j₀ : Fin m) (L : ArithmeticGroupCohomology.Level ℂ Gf) (hK : L.K ≤ Kf) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ (v : Frm G Gf ι) (T₃ : ℝ), T₀ ≤ T₃ → IsContinuousForm S (stab Γ (C.par j₀).P) L v →
      (∀ y, v y ≠ 0 → T₃ < C.b j₀ y) → IsContinuousForm S Γ L (glue C j₀ v) := by
  obtain ⟨Q, Cl, hQ, h0, hl⟩ := lipschitz_exists_compact_nhds_height_bound C
  refine ⟨2 * Cl, by linarith, fun v T₃ hT hF hs => ?_⟩
  obtain ⟨he, hc⟩ := hF
  have hv := he.inv
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk x
    have := glue_tau C j₀ v hv hk Kf.one_mem (fun a => complexify₂ (Lam (S.adp k)) *ᵥ a) id (by simp)
      (fun w => by simp only [mul_one, id]; exact he.eqK k hk w) x
    simpa only [mul_one, id] using this
  · intro γ' hγ' x
    by_cases hx : ∃ γ ∈ Γ, 0 < C.b j₀ (γ * x)
    · obtain ⟨γ, hγ, hb⟩ := hx
      have e : γ * γ'⁻¹ * (γ' * x) = γ * x := by group
      rw [glue_eq C j₀ v hv hγ hb, glue_eq C j₀ v hv (Γ.mul_mem hγ (Γ.inv_mem hγ')) (by rw [e]; exact hb), e]
    · rw [glue_zero C j₀ v hx, glue_zero C j₀ v
        (fun ⟨γ, hγ, hb⟩ => hx ⟨γ * γ', Γ.mul_mem hγ hγ', by rwa [mul_assoc]⟩)]
  · intro u x
    have := glue_tau C j₀ v hv S.K.one_mem (hK u.2) id (fun a => (L.χ u : ℂ) • a) (by simp)
      (fun w => by simp only [mul_one, id]; exact he.lev u w) x
    simpa only [mul_one, id] using this
  · intro y
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    have hN := nhd_of Q hQ x₀
    by_cases hA : ∃ γ ∈ Γ, Cl < C.b j₀ (γ * (x₀, y))
    · obtain ⟨γ, hγ, hb⟩ := hA
      have hc' : Continuous fun x : G => v (γ * (x, y)) :=
        (hc (γ.2 * y)).comp (continuous_const.mul continuous_id)
      refine hc'.continuousAt.congr ?_
      filter_upwards [hN] with x hx
      have := near C Q Cl hl x₀ x y hx γ j₀
      exact (glue_eq C j₀ v hv hγ (by linarith [(abs_le.1 this).1])).symm
    · push_neg at hA
      refine (continuousAt_const (y := (0 : Finset ι → ℂ))).congr ?_
      filter_upwards [hN] with x hx
      by_cases hp : ∃ γ ∈ Γ, 0 < C.b j₀ (γ * (x, y))
      · obtain ⟨γ, hγ, hb⟩ := hp
        rw [glue_eq C j₀ v hv hγ hb]
        by_contra hne
        have h1 := hs _ (Ne.symm hne)
        have h2 := near C Q Cl hl x₀ x y hx γ j₀
        linarith [(abs_le.1 h2).2, hA γ hγ]
      · rw [glue_zero C j₀ v hp]

end CuspCutoffLimit
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspCutoffLimit

variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}

abbrev io (p : ParabolicData S) (c : Frm G Gf ι) : Frm G Gf ι := fun z => contr (p.xi z.1) *ᵥ c z

def ih (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (β : Frm G Gf ι) : Frm G Gf ι := fun x =>
  -halfLineIntegralLimit fun t => p.pull D t (io p β) x

theorem form_lim {Γ' : Subgroup (G × Gf)} (L : ArithmeticGroupCohomology.Level ℂ Gf) (h : ℕ → Frm G Gf ι) (w : Frm G Gf ι)
    (hf : ∀ n, IsContinuousForm S Γ' L (h n))
    (hu : ∀ y x₀, ∃ N ∈ 𝓝 x₀, ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ n, ∀ x ∈ N, ‖h n (x, y) + w (x, y)‖ ≤ a n) :
    IsContinuousForm S Γ' L w := by
  have ht : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (-w x)) := fun x => by
    obtain ⟨N, hN, a, ha, hb⟩ := hu x.2 x.1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ha
    have := hb n x.1 (mem_of_mem_nhds hN)
    simpa [sub_neg_eq_add] using this
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk x
    have h1 : Tendsto (fun n => complexify₂ (Lam (S.adp k)) *ᵥ h n (x.1 * k, x.2)) atTop
        (𝓝 (complexify₂ (Lam (S.adp k)) *ᵥ (-w (x.1 * k, x.2)))) :=
      ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp (ht _)
    have h2 : (fun n => complexify₂ (Lam (S.adp k)) *ᵥ h n (x.1 * k, x.2)) = fun n => h n x :=
      funext fun n => (hf n).1.eqK k hk x
    rw [h2] at h1
    have := tendsto_nhds_unique h1 (ht x)
    rw [Matrix.mulVec_neg] at this
    exact neg_injective this
  · intro γ hγ x
    have h1 := ht (γ * x)
    have h2 : (fun n => h n (γ * x)) = fun n => h n x := funext fun n => (hf n).1.inv γ hγ x
    rw [h2] at h1
    exact neg_injective (tendsto_nhds_unique h1 (ht x))
  · intro u x
    have h1 := ht (x.1, x.2 * u)
    have h2 : (fun n => h n (x.1, x.2 * u)) = fun n => (L.χ u : ℂ) • h n x := funext fun n => (hf n).1.lev u x
    rw [h2] at h1
    have := tendsto_nhds_unique h1 ((ht x).const_smul (L.χ u : ℂ))
    rw [smul_neg] at this
    exact neg_injective this
  · intro y
    have hl : TendstoLocallyUniformly (fun n x => h n (x, y)) (fun x => -w (x, y)) atTop := by
      refine Metric.tendstoLocallyUniformly_iff.2 fun e he x₀ => ?_
      obtain ⟨N, hN, a, ha, hb⟩ := hu y x₀
      refine ⟨N, hN, ?_⟩
      filter_upwards [(tendsto_order.1 ha).2 e he] with n hn x hx
      rw [dist_comm, dist_eq_norm, sub_neg_eq_add]
      exact lt_of_le_of_lt (hb n x hx) hn
    have h2 := hl.continuous (Eventually.of_forall fun n => (hf n).2 y).frequently
    have h3 : Continuous fun x => -(-w (x, y)) := h2.neg
    simpa only [neg_neg] using h3

structure FlowDecayData (C : Cusps S Γ Kf m) (j₀ : Fin m) (L : ArithmeticGroupCohomology.Level ℂ Gf) (D : ℝ → Matrix ι ι ℝ) (β : Frm G Gf ι)
    (C₀ B ε : ℝ) : Prop where
  hC : 0 ≤ C₀
  hB : 0 ≤ B
  hε : 0 < ε
  bd : ∀ t, 0 ≤ t → ∀ (c : Frm G Gf ι) x, ‖(C.par j₀).pull D t c x‖ ≤ C₀ * ‖c ((C.par j₀).flow t x)‖ ∧
    ‖(C.par j₀).pull D t (io (C.par j₀) c) x‖ ≤ C₀ * ‖c ((C.par j₀).flow t x)‖
  cf : ∀ y, Continuous fun z : ℝ × G => (C.par j₀).pull D z.1 (io (C.par j₀) β) (z.2, y)
  hf : ∀ t : ℝ, IsContinuousForm S (stab Γ (C.par j₀).P) L ((C.par j₀).htpy D t β)
  dec : ∀ x, ‖β x‖ ≤ B ∧ ∀ j, ‖β x‖ ≤ B * Real.exp (-ε * C.b j x)
  invβ : ∀ γ ∈ Γ, ∀ x, β (γ * x) = β x

variable {C : Cusps S Γ Kf m} {j₀ : Fin m} {L : ArithmeticGroupCohomology.Level ℂ Gf} {D : ℝ → Matrix ι ι ℝ} {β : Frm G Gf ι} {C₀ B ε : ℝ}

theorem ih_bd (h : FlowDecayData C j₀ L D β C₀ B ε) (x : G × Gf) (W ε' : ℝ) (hε' : 0 < ε') (hW : 0 ≤ W)
    (hw : ∀ t, 0 ≤ t → ‖β ((C.par j₀).flow t x)‖ ≤ W * Real.exp (-ε' * t)) (n : ℕ) :
    ‖(C.par j₀).htpy D n β x + ih (C.par j₀) D β x‖ ≤ C₀ * W * Real.exp (-ε') ^ n / (1 - Real.exp (-ε')) := by
  have hc : Continuous fun t => (C.par j₀).pull D t (io (C.par j₀) β) x := by
    have h1 := h.cf x.2
    have h2 : Continuous fun t : ℝ => ((t, x.1) : ℝ × G) := continuous_id.prodMk continuous_const
    have h3 := h1.comp h2
    simp only [Function.comp_def, Prod.mk.eta] at h3
    exact h3
  have := norm_integral_sub_halfLineIntegralLimit_le _ hc (C₀ * W) ε' hε' (mul_nonneg h.hC hW) (fun t ht => by
    refine ((h.bd t ht β x).2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw t ht) h.hC) n
  rwa [sub_eq_add_neg] at this

theorem exp_step (hB : 0 ≤ B) {ε a s t : ℝ} (hε : 0 < ε) (h : a + t ≤ s) :
    B * Real.exp (-ε * s) ≤ B * Real.exp (-ε * a) * Real.exp (-ε * t) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
  nlinarith

theorem near_flow (h : FlowDecayData C j₀ L D β C₀ B ε) (x : G × Gf) (a : ℝ) (ha : a ≤ C.b j₀ x) (t : ℝ) (ht : 0 ≤ t) :
    ‖β ((C.par j₀).flow t x)‖ ≤ B * Real.exp (-ε * a) * Real.exp (-ε * t) :=
  ((h.dec _).2 j₀).trans (exp_step h.hB h.hε (by linarith [C.up j₀ x t ht]))

theorem ih_form (h : FlowDecayData C j₀ L D β C₀ B ε) : IsContinuousForm S (stab Γ (C.par j₀).P) L (ih (C.par j₀) D β) := by
  obtain ⟨Q, Cl, hQ, h0, hl⟩ := lipschitz_exists_compact_nhds_height_bound C
  refine form_lim L (fun n => (C.par j₀).htpy D n β) _ (fun n => h.hf n) fun y x₀ => ?_
  refine ⟨_, nhd_of Q hQ x₀, _, geo_tendsto (C₀ * (B * Real.exp (-ε * (C.b j₀ (x₀, y) - Cl)))) ε h.hε, fun n x hx =>
    ih_bd h (x, y) _ ε h.hε (mul_nonneg h.hB (Real.exp_pos _).le) (fun t ht => ?_) n⟩
  have := near C Q Cl hl x₀ x y hx 1 j₀
  simp only [one_mul] at this
  exact near_flow h _ _ (by linarith [(abs_le.1 this).1]) t ht

theorem ih_tendsto (h : FlowDecayData C j₀ L D β C₀ B ε) (y : G × Gf) :
    Tendsto (fun n : ℕ => (C.par j₀).htpy D n β y) atTop (𝓝 (-ih (C.par j₀) D β y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (geo_tendsto (C₀ * (B * Real.exp (-ε * C.b j₀ y))) ε h.hε)
  rw [sub_neg_eq_add]
  exact ih_bd h y _ ε h.hε (mul_nonneg h.hB (Real.exp_pos _).le) (fun t ht => near_flow h y _ le_rfl t ht) n

theorem ih_coord (h : FlowDecayData C j₀ L D β C₀ B ε) (y : G × Gf) (P : Finset ι)
    (h0 : ∀ n : ℕ, (C.par j₀).htpy D n β y P = 0) : ih (C.par j₀) D β y P = 0 := by
  have h1 := (tendsto_pi_nhds.1 (ih_tendsto h y)) P
  simp only [h0] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  simpa using this

theorem geo_mean {a B ε s₁ s₂ : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h₁ : a ≤ B * Real.exp (-ε * s₁))
    (h₂ : a ≤ B * Real.exp (-ε * s₂)) : a ≤ B * Real.exp (-(ε / 2) * (s₁ + s₂)) := by
  by_contra hlt
  push_neg at hlt
  have hp : 0 ≤ B * Real.exp (-(ε / 2) * (s₁ + s₂)) := mul_nonneg hB (Real.exp_pos _).le
  have e : (B * Real.exp (-ε * s₁)) * (B * Real.exp (-ε * s₂)) =
      (B * Real.exp (-(ε / 2) * (s₁ + s₂))) * (B * Real.exp (-(ε / 2) * (s₁ + s₂))) := by
    have : Real.exp (-ε * s₁) * Real.exp (-ε * s₂) = Real.exp (-(ε / 2) * (s₁ + s₂)) * Real.exp (-(ε / 2) * (s₁ + s₂)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = B * B * (Real.exp (-ε * s₁) * Real.exp (-ε * s₂)) := by ring
      _ = _ := by rw [this]; ring
  have h3 := mul_le_mul h₁ h₂ ha (le_trans ha h₁)
  have h4 := mul_self_lt_mul_self hp hlt
  linarith

theorem flow_a (h : FlowDecayData C j₀ L D β C₀ B ε) (y : G × Gf) (hy : 0 < C.b j₀ y) (t : ℝ) (ht : 0 ≤ t) :
    ‖β ((C.par j₀).flow t y)‖ ≤ B * Real.exp (-(ε / 2) * t) := by
  have h1 := near_flow h y 0 hy.le t ht
  refine h1.trans ?_
  simp only [mul_zero, Real.exp_zero, mul_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hB
  nlinarith [h.hε]

theorem flow_b (h : FlowDecayData C j₀ L D β C₀ B ε) (y : G × Gf) (hy : 0 < C.b j₀ y) {γ : G × Gf} (hγ : γ ∈ Γ) (j : Fin m)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖β ((C.par j₀).flow t y)‖ ≤ B * Real.exp (-(ε / 2) * C.b j (γ * y)) * Real.exp (-(ε / 2) * t) := by
  have hε := h.hε
  by_cases hp : 0 < C.b j (γ * y)
  · by_cases hj : j = j₀
    · subst hj
      have e := CuspHeightOrbitBound.pos_eq C j y Γ.one_mem hγ (by simpa using hy) hp
      rw [e, one_mul]
      have h1 := near_flow h y _ le_rfl t ht
      refine h1.trans ?_
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hB
      nlinarith
    · have hc := C.cmp j₀ j (Ne.symm hj) γ hγ y t ht hy hp
      have h1 : ‖β ((C.par j₀).flow t y)‖ ≤ B * Real.exp (-ε * C.b j (γ * y)) := by
        rw [← h.invβ γ hγ]
        refine ((h.dec _).2 j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hB)
        nlinarith
      have h2 : ‖β ((C.par j₀).flow t y)‖ ≤ B * Real.exp (-ε * t) := by
        have := near_flow h y 0 hy.le t ht
        simpa using this
      refine (geo_mean (norm_nonneg _) h.hB h1 h2).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
  · push_neg at hp
    refine (flow_a h y hy t ht).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hB
    nlinarith

theorem ih_small (h : FlowDecayData C j₀ L D β C₀ B ε) (y : G × Gf) (hy : 0 < C.b j₀ y) (n : ℕ) :
    ‖(C.par j₀).htpy D n β y + ih (C.par j₀) D β y‖ ≤ C₀ * B * Real.exp (-(ε / 2)) ^ n / (1 - Real.exp (-(ε / 2))) :=
  ih_bd h y B (ε / 2) (by linarith [h.hε]) h.hB (flow_a h y hy) n

theorem norm_ih_le_of_exp_decay₂ (h : FlowDecayData C j₀ L D β C₀ B ε) (y : G × Gf) (W ε' : ℝ) (hε' : 0 < ε') (hW : 0 ≤ W)
    (hw : ∀ t, 0 ≤ t → ‖β ((C.par j₀).flow t y)‖ ≤ W * Real.exp (-ε' * t)) :
    ‖ih (C.par j₀) D β y‖ ≤ C₀ * W / (1 - Real.exp (-ε')) := by
  have := ih_bd h y W ε' hε' hW hw 0
  simpa [ParabolicData.htpy] using this

theorem ih_zero (h : FlowDecayData C j₀ L D β C₀ B ε) (y : G × Gf)
    (hz : ∀ t, 0 ≤ t → β ((C.par j₀).flow t y) = 0) : ih (C.par j₀) D β y = 0 := by
  have := norm_ih_le_of_exp_decay₂ h y 0 1 one_pos le_rfl (fun t ht => by simp [hz t ht])
  simpa using this

end CuspCutoffLimit
end LocallySymmetricDeRham
end
end
section
open scoped Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FormTranslation
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
def transl (γ : G × Gf) (c : Frm G Gf ι) : Frm G Gf ι := fun x => c (γ.1⁻¹ * x.1, γ.2⁻¹ * x.2)
theorem dRight_transl (Z : S.g) (γ : G × Gf) (c : Frm G Gf ι) :
    dRight S Z (transl γ c) = transl γ (dRight S Z c) := by
  funext x; simp [dRight, transl, mul_assoc]
theorem dExt_transl (γ : G × Gf) (c : Frm G Gf ι) : dExt S (transl γ c) = transl γ (dExt S c) := by
  funext x; simp only [dExt, dRight_transl]; rfl
theorem dCod_transl (γ : G × Gf) (c : Frm G Gf ι) : dCod S (transl γ c) = transl γ (dCod S c) := by
  funext x; simp only [dCod, dRight_transl]; rfl
theorem transl_mul (γ γ' : G × Gf) (c : Frm G Gf ι) : transl (γ * γ') c = transl γ (transl γ' c) := by
  funext x; simp [transl, mul_assoc]
theorem transl_one (c : Frm G Gf ι) : transl 1 c = c := by funext x; simp [transl]
theorem phiModuleDegree_transl {k} (γ : G × Gf) {c : Frm G Gf ι} (h : HasDegree₂ k c) : HasDegree₂ k (transl γ c) :=
  fun x P hP => h _ P hP
variable (L : ArithmeticGroupCohomology.Level ℂ Gf)
theorem form_transl (γ : G × Gf) {c : Frm G Gf ι} (h : Form S ⊥ L c) : Form S ⊥ L (transl γ c) := by
  obtain ⟨⟨hK, -, hL⟩, hs⟩ := h
  refine ⟨⟨fun k hk x => ?_, fun γ' hγ' x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · have := hK k hk (γ.1⁻¹ * x.1, γ.2⁻¹ * x.2); simpa [transl, mul_assoc] using this
  · rw [Subgroup.mem_bot.1 hγ', one_mul]
  · have := hL u (γ.1⁻¹ * x.1, γ.2⁻¹ * x.2); simpa [transl, mul_assoc] using this
  · simpa [transl] using (hs (γ.2⁻¹ * y)).shL γ.1⁻¹
theorem form_iff (Γ : Subgroup (G × Gf)) (c : Frm G Gf ι) :
    Form S Γ L c ↔ Form S ⊥ L c ∧ ∀ γ ∈ Γ, transl γ c = c := by
  constructor
  · rintro ⟨⟨hK, hΓ, hL⟩, hs⟩
    refine ⟨⟨⟨hK, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], hL⟩, hs⟩, fun γ hγ => ?_⟩
    funext x; exact hΓ _ (Γ.inv_mem hγ) x
  · rintro ⟨⟨⟨hK, -, hL⟩, hs⟩, hΓ⟩
    refine ⟨⟨hK, fun γ hγ x => ?_, hL⟩, hs⟩
    have := congrFun (hΓ _ (Γ.inv_mem hγ)) x
    have e : γ * x = (γ.1 * x.1, γ.2 * x.2) := rfl
    rw [e]; simpa [transl] using this
end FormTranslation
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InvariantBumpFunction
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {r : ℕ} (z : CentralDirections S r)
theorem l_ex (j : Fin r) (t : ℝ) (i : Fin r) : z.l (S.ex (z.Z j) t) i = t * (if j = i then 1 else 0) := by
  obtain ⟨T, hT, -, -⟩ := z.l_smooth.exT 1
  have dr : ∀ Z : S.g, HasDerivAt (fun t => z.l (S.ex Z t)) (T Z.1) 0 := fun Z =>
    hT (fun t => S.ex Z t) Z.1 0 (S.ex_zero Z) (by simpa [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero] using S.ex_d Z 0)
  have hY : ∀ a, T (S.Y a).1 = fun b => z.z b a := fun a => by
    have e : (fun t => z.l (S.ex (S.Y a) t)) = fun t : ℝ => t • fun b => z.z b a := by
      funext t; funext b; simpa using z.l_Y a t b
    have d2 : HasDerivAt (fun t : ℝ => t • fun b => z.z b a) (fun b => z.z b a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (fun b => z.z b a)
    exact (dr (S.Y a)).unique (e ▸ d2)
  have hZ : T (z.Z j).1 = fun b => if j = b then 1 else 0 := by
    rw [z.hZ, map_sum]
    funext b
    simp only [map_smul, hY, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have := z.orth j b
    simpa [dotProduct] using this
  let φ : ℝ →+ (Fin r → ℝ) := AddMonoidHom.mk' (fun t => z.l (S.ex (z.Z j) t)) fun s t => by
    rw [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_add, z.l_mul]
  have φc : Continuous φ := z.l_smooth.cont.comp (S.ex_cont _)
  have lin : ∀ t, φ t = t • φ 1 := fun t => by simpa using map_real_smul φ φc t 1
  have d3 : HasDerivAt (fun t => z.l (S.ex (z.Z j) t)) (φ 1) 0 := by
    have e : (fun t => z.l (S.ex (z.Z j) t)) = fun t : ℝ => t • φ 1 := funext lin
    rw [e]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (φ 1)
  have v : φ 1 = fun b => if j = b then 1 else 0 := by rw [← hZ]; exact d3.unique (dr _)
  have := congrFun (lin t) i
  change z.l (S.ex (z.Z j) t) i = _ at this
  rw [this, v]; simp
theorem l_one : z.l 1 = 0 := by simpa using z.l_mul 1 1
def cL (L : List (Fin r)) (v : Fin r → ℝ) : G := (L.map fun j => S.ex (z.Z j) (v j)).prod
abbrev centralProduct₂ (v : Fin r → ℝ) : G := cL z (List.finRange r) v
theorem cL_comm (L v) (x : G) : cL z L v * x = x * cL z L v := by
  induction L with
  | nil => simp [cL]
  | cons i L ih =>
    simp only [cL, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_assoc, ih, ← mul_assoc, z.comm, mul_assoc]
theorem cL_add (L v w) : cL z L (v + w) = cL z L v * cL z L w := by
  induction L with
  | nil => simp [cL]
  | cons i L ih =>
    simp only [cL, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, Pi.add_apply, LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_add]
    simp only [mul_assoc]
    rw [← mul_assoc (S.ex _ (w i)), z.comm i (w i), mul_assoc]
theorem cL_zero (L) : cL z L 0 = 1 := by
  have := cL_add z L 0 0
  simpa using this
theorem cL_neg (L v) : cL z L (-v) = (cL z L v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cL_add, neg_add_cancel, cL_zero])
theorem cL_mem (L v) : cL z L v ∈ z.CentralFlowSubgroup := by
  induction L with
  | nil => simp [cL, one_mem]
  | cons i L ih =>
    simp only [cL, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_mem (Subgroup.subset_closure ⟨i, _, rfl⟩) ih
theorem cP_mul_comm (v) (x : G) : centralProduct₂ z v * x = x * centralProduct₂ z v := cL_comm z _ v x
theorem cP_add_eq_mul (v w) : centralProduct₂ z (v + w) = centralProduct₂ z v * centralProduct₂ z w := cL_add z _ v w
theorem auxMap_at_zero : centralProduct₂ z 0 = 1 := cL_zero z _
theorem cP_neg_eq_inv (v) : centralProduct₂ z (-v) = (centralProduct₂ z v)⁻¹ := cL_neg z _ v
theorem cP_mem_Zc (v) : centralProduct₂ z v ∈ z.CentralFlowSubgroup := cL_mem z _ v
theorem cL_l (L v i) : z.l (cL z L v) i = (L.map fun j => v j * (if j = i then 1 else 0)).sum := by
  induction L with
  | nil => simp [cL, l_one]
  | cons a L ih =>
    simp only [cL, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [z.l_mul, Pi.add_apply, ih, l_ex]
theorem l_cP_eq (v) : z.l (centralProduct₂ z v) = v := by
  funext i
  rw [cL_l, ← Fin.sum_univ_def]; simp
theorem cL_single (L : List (Fin r)) (hL : L.Nodup) (j t) :
    cL z L (fun i => t * (if j = i then 1 else 0)) = if j ∈ L then S.ex (z.Z j) t else 1 := by
  induction L with
  | nil => simp [cL]
  | cons a L ih =>
    have ih' := ih hL.of_cons
    simp only [cL, List.map_cons, List.prod_cons] at ih' ⊢
    rw [ih']
    by_cases h : j = a
    · subst h
      have : j ∉ L := (List.nodup_cons.1 hL).1
      simp [this]
    · have h' : ¬ a = j := fun e => h e.symm
      simp [h, LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero, List.mem_cons]
theorem eq_cP_of_mem_Zc {s : G} (h : s ∈ z.CentralFlowSubgroup) : s = centralProduct₂ z (z.l s) := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, t, rfl⟩ := hx
    have : z.l (S.ex (z.Z j) t) = fun i => t * (if j = i then 1 else 0) := funext (l_ex z j t)
    rw [this]; show _ = cL z _ _; rw [cL_single z _ (List.nodup_finRange r)]; simp
  | one => rw [l_one, auxMap_at_zero]
  | mul x y _ _ a b => rw [z.l_mul, cP_add_eq_mul, ← a, ← b]
  | inv x _ a =>
    have e : z.l x⁻¹ = -z.l x := eq_neg_of_add_eq_zero_left (by rw [← z.l_mul]; simp [l_one])
    rw [e, cP_neg_eq_inv, ← a]
theorem smooth_comp_group_map {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : G → V} (h : IsLocallySmoothRestriction S.toLG φ) {m : G → G}
    (hm : IsLocallySmoothRestriction S.toLG fun x => S.r (m x)) : IsLocallySmoothRestriction S.toLG fun x => φ (m x) := fun x => by
  have mc : Continuous m := S.emb.continuous_iff.2 hm.cont
  obtain ⟨F, h1, h2⟩ := h (m x)
  obtain ⟨F', h3, h4⟩ := hm.comp h1 x
  exact ⟨F', h3, by filter_upwards [mc.continuousAt.eventually h2, h4] with y a b using a.trans b⟩
theorem smooth_exp_comp (Z : S.g) {w : G → ℝ} (h : IsLocallySmoothRestriction S.toLG w) : IsLocallySmoothRestriction S.toLG fun x => S.r (S.ex Z (w x)) := by
  simp only [S.r_ex]
  have ex : ContDiff ℝ ∞ (NormedSpace.exp : A → A) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt.of_le le_top
  exact h.comp (f := fun t : ℝ => NormedSpace.exp (t • Z.1)) (ex.comp (by fun_prop))
theorem smooth_r_cL (L) {w : G → Fin r → ℝ} (h : IsLocallySmoothRestriction S.toLG w) : IsLocallySmoothRestriction S.toLG fun x => S.r (cL z L (w x)) := by
  induction L with
  | nil => simpa [cL] using smooth_const_lieGroup (L := S.toLG) (1 : A)
  | cons i L ih =>
    simp only [cL, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    exact (smooth_exp_comp _ (h.app i)).mul ih
def rho (x : G) : ι → ℝ := S.pt (x * centralProduct₂ z (-z.l x))
theorem smooth_rho₂ : IsLocallySmoothRestriction S.toLG (rho z) := smooth_comp_group_map S.smooth_pt₂ (by
  simp only [map_mul]
  exact smooth_r₂.mul (smooth_r_cL z _ (z.l_smooth.comp (f := fun v => -v) contDiff_neg)))
theorem rho_K {k : G} (h : k ∈ S.K) (x : G) : rho z (x * k) = rho z x := by
  have : z.l (x * k) = z.l x := by rw [z.l_mul, z.l_K k h, add_zero]
  rw [rho, this, mul_assoc, ← cP_mul_comm, ← mul_assoc, S.pt_R h]; rfl
theorem rho_Z {s : G} (h : s ∈ z.CentralFlowSubgroup) (x : G) : rho z (x * s) = rho z x := by
  have e : s * centralProduct₂ z (-z.l (x * s)) = centralProduct₂ z (-z.l x) := by
    conv_lhs => lhs; rw [eq_cP_of_mem_Zc z h]
    rw [z.l_mul, neg_add, add_comm, cP_add_eq_mul, cP_neg_eq_inv, mul_inv_cancel_left]
  rw [rho, mul_assoc, e]; rfl
abbrev sl (x : G) : G := x * centralProduct₂ z (-z.l x)
theorem sl_l (x : G) : z.l (sl z x) = 0 := by rw [z.l_mul, l_cP_eq]; simp
theorem rho_sl (x : G) : rho z (sl z x) = rho z x := rho_Z z (cP_mem_Zc z _) x
theorem pt_sl (x : G) : S.pt (sl z x) = rho z x := rfl
theorem grp_aux {x x' c c' : G} (hc : ∀ y, c * y = y * c) : x⁻¹ * x' = (x * c)⁻¹ * (x' * c') * (c * c'⁻¹) := by
  rw [hc c'⁻¹]
  calc x⁻¹ * x' = c⁻¹ * (c * (x⁻¹ * x')) := by group
    _ = c⁻¹ * ((x⁻¹ * x') * c) := by rw [hc]
    _ = _ := by group
theorem rho_eq {x x' : G} (h : rho z x = rho z x') : ∃ s ∈ z.CentralFlowSubgroup, ∃ k ∈ S.K, x⁻¹ * x' = k * s :=
  ⟨centralProduct₂ z (-z.l x) * (centralProduct₂ z (-z.l x'))⁻¹, mul_mem (cP_mem_Zc z _) (inv_mem (cP_mem_Zc z _)), _, S.pt_eq (x := sl z x) (x' := sl z x') h,
    grp_aux (cP_mul_comm z _)⟩
theorem rho_iff {x x' : G} : rho z x = rho z x' ↔ ∃ s ∈ z.CentralFlowSubgroup, ∃ k ∈ S.K, x⁻¹ * x' = k * s := by
  refine ⟨rho_eq z, ?_⟩
  rintro ⟨s, hs, k, hk, e⟩
  have : x' = x * k * s := by rw [mul_assoc, ← e]; group
  rw [this, rho_Z z hs, rho_K z hk]
theorem small (x₀ : G) (O : Set G) (hO : IsOpen O) (hs : ∀ c c', rho z c = rho z c' → c ∈ O → c' ∈ O) (hx : x₀ ∈ O) :
    ∃ ε > 0, ∃ P : Set G, IsCompact P ∧ ∀ x, dist (rho z x) (rho z x₀) < ε → x ∈ O ∧ ∃ p ∈ P, rho z p = rho z x := by
  have hU : rho z x₀ ∈ S.U := S.pt_mem _
  obtain ⟨ε₀, e0, hε₀⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (S.U_open.mem_nhds hU)
  have Bc : IsCompact (Metric.closedBall (rho z x₀) ε₀) := isCompact_closedBall _ _
  have Pc : IsCompact {x | S.pt x ∈ Metric.closedBall (rho z x₀) ε₀} := S.proper _ hε₀ Bc
  have lc : IsClosed {x | z.l x = 0} := isClosed_eq z.l_smooth.cont continuous_const
  set P := {x | S.pt x ∈ Metric.closedBall (rho z x₀) ε₀} ∩ {x | z.l x = 0} with hP
  have P0 : IsCompact P := Pc.inter_right lc
  have Cc : IsCompact (rho z '' (P \ O)) := (P0.diff hO).image (smooth_rho₂ z).cont
  have nC : rho z x₀ ∉ rho z '' (P \ O) := by
    rintro ⟨c, hc, e⟩
    exact hc.2 (hs _ _ e.symm hx)
  obtain ⟨ε₁, e1, hε₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Cc.isClosed.isOpen_compl.mem_nhds nC)
  refine ⟨min ε₀ ε₁, lt_min e0 e1, P, P0, fun x hd => ?_⟩
  have mP : sl z x ∈ P := ⟨Metric.mem_closedBall.2 (by rw [pt_sl]; exact hd.le.trans (min_le_left _ _)), sl_l z x⟩
  have mO : sl z x ∈ O := by
    by_contra n
    refine hε₁ (Metric.mem_closedBall.2 (hd.le.trans (min_le_right _ _))) ⟨_, ⟨mP, n⟩, rho_sl z x⟩
  exact ⟨hs _ _ (rho_sl z x) mO, _, mP, rho_sl z x⟩
end InvariantBumpFunction
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.StarPoincareLemma
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ}
abbrev ExteriorCoefficients (ι : Type) := Finset ι → ℂ
def ReL : ExteriorCoefficients ι →L[ℝ] ExteriorAlgebraEndMatrix ι := LinearMap.toContinuousLinearMap
  { toFun := fun v => of fun P Q => if Q = ∅ then (v P).re else 0
    map_add' := fun v w => by ext P Q; by_cases e : Q = ∅ <;> simp [e]
    map_smul' := fun a v => by ext P Q; by_cases e : Q = ∅ <;> simp [e] }
def ImL : ExteriorCoefficients ι →L[ℝ] ExteriorAlgebraEndMatrix ι := LinearMap.toContinuousLinearMap
  { toFun := fun v => of fun P Q => if Q = ∅ then (v P).im else 0
    map_add' := fun v w => by ext P Q; by_cases e : Q = ∅ <;> simp [e]
    map_smul' := fun a v => by ext P Q; by_cases e : Q = ∅ <;> simp [e] }
def BkL : ExteriorAlgebraEndMatrix ι →L[ℝ] ExteriorCoefficients ι := LinearMap.toContinuousLinearMap
  { toFun := fun M P => (M P ∅ : ℂ)
    map_add' := fun v w => by ext P; simp
    map_smul' := fun a v => by ext P; simp }
def BiL : ExteriorAlgebraEndMatrix ι →L[ℝ] ExteriorCoefficients ι := LinearMap.toContinuousLinearMap
  { toFun := fun M P => Complex.I * (M P ∅ : ℂ)
    map_add' := fun v w => by ext P; simp [mul_add]
    map_smul' := fun a v => by ext P; simp; ring }
theorem ReL_apply₂ (v : ExteriorCoefficients ι) (P Q) : ReL v P Q = if Q = ∅ then (v P).re else 0 := rfl
theorem ImL_apply (v : ExteriorCoefficients ι) (P Q) : ImL v P Q = if Q = ∅ then (v P).im else 0 := rfl
theorem BkL_apply (M : ExteriorAlgebraEndMatrix ι) (P) : BkL M P = (M P ∅ : ℂ) := rfl
theorem BiL_apply (M : ExteriorAlgebraEndMatrix ι) (P) : BiL M P = Complex.I * (M P ∅ : ℂ) := rfl
structure IsRealCoordinateMap (R : ExteriorCoefficients ι →L[ℝ] ExteriorAlgebraEndMatrix ι) : Prop where
  mv : ∀ (M : ExteriorAlgebraEndMatrix ι) v, R (complexify₂ M *ᵥ v) = M * R v
  zr : ∀ v P Q, v P = 0 → R v P Q = 0
  cl : ∀ v P Q, Q ≠ ∅ → R v P Q = 0
theorem reMap_isRealCoordinateMap : IsRealCoordinateMap (ReL (ι := ι)) where
  mv M v := by
    ext P Q
    rw [ReL_apply₂, mul_apply]
    by_cases e : Q = ∅
    · simp [e, ReL_apply₂, mulVec, dotProduct, Complex.re_sum]
    · simp [e, ReL_apply₂]
  zr v P Q h := by simp [ReL_apply₂, h]
  cl v P Q h := by simp [ReL_apply₂, h]
theorem imMap_isRealCoordinateMap : IsRealCoordinateMap (ImL (ι := ι)) where
  mv M v := by
    ext P Q
    rw [ImL_apply, mul_apply]
    by_cases e : Q = ∅
    · simp [e, ImL_apply, mulVec, dotProduct, Complex.im_sum]
    · simp [e, ImL_apply]
  zr v P Q h := by simp [ImL_apply, h]
  cl v P Q h := by simp [ImL_apply, h]
theorem BkL_mul (M M' : ExteriorAlgebraEndMatrix ι) : BkL (M * M') = complexify₂ M *ᵥ BkL M' := by
  ext P; simp [BkL_apply, mul_apply, mulVec, dotProduct]
theorem BiL_mul (M M' : ExteriorAlgebraEndMatrix ι) : BiL (M * M') = complexify₂ M *ᵥ BiL M' := by
  ext P; simp [BiL_apply, mul_apply, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem recon (v : ExteriorCoefficients ι) : BkL (ReL v) + BiL (ImL v) = v := by
  ext P; simp [BkL_apply, BiL_apply, ReL_apply₂, ImL_apply, mul_comm Complex.I]
theorem eps_c (i : ι) : eps ℂ i = complexify₂ (eps ℝ i) := (eps_map Complex.ofRealHom i).symm
theorem eps_transpose_eq_complexify (i : ι) : (eps ℂ i)ᵀ = complexify₂ (eps ℝ i)ᵀ := by rw [eps_c]; rfl
def matrixContractionDeriv (S : Sym G A ι κ) (φ : G → ExteriorAlgebraEndMatrix ι) (x : G) : ExteriorAlgebraEndMatrix ι := ∑ i, (eps ℝ i)ᵀ * rightLieDerivative₂ S.toLG (S.Y i) φ x
theorem rightDeriv_continuousLinearMap_comp {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    {f : G → V} (h : IsLocallySmoothRestriction S.toLG f) (Z x) : rightLieDerivative₂ S.toLG Z (fun x => L (f x)) x = L (rightLieDerivative₂ S.toLG Z f x) :=
  (L.hasFDerivAt.comp_hasDerivAt 0 (h.hR Z x)).deriv
theorem rightDeriv_const_mul (M : ExteriorAlgebraEndMatrix ι) {f : G → ExteriorAlgebraEndMatrix ι} (h : IsLocallySmoothRestriction S.toLG f) (Z x) : rightLieDerivative₂ S.toLG Z (fun x => M * f x) x = M * rightLieDerivative₂ S.toLG Z f x :=
  rightDeriv_continuousLinearMap_comp (ContinuousLinearMap.mul ℝ (ExteriorAlgebraEndMatrix ι) M) h Z x
def mk (a b : G → ExteriorAlgebraEndMatrix ι) : Frm G Gf ι := fun x => BkL (a x.1) + BiL (b x.1)
theorem dRight_mk {a b : G → ExteriorAlgebraEndMatrix ι} (ha : IsLocallySmoothRestriction S.toLG a) (hb : IsLocallySmoothRestriction S.toLG b) (Z) (x : G × Gf) :
    dRight S Z (mk a b) x = BkL (rightLieDerivative₂ S.toLG Z a x.1) + BiL (rightLieDerivative₂ S.toLG Z b x.1) :=
  ((BkL.hasFDerivAt.comp_hasDerivAt 0 (ha.hR Z x.1)).add (BiL.hasFDerivAt.comp_hasDerivAt 0 (hb.hR Z x.1))).deriv
theorem mk_dExt {a b : G → ExteriorAlgebraEndMatrix ι} (ha : IsLocallySmoothRestriction S.toLG a) (hb : IsLocallySmoothRestriction S.toLG b) : dExt S (mk a b : Frm G Gf ι) = mk (dX S a) (dX S b) := by
  funext x
  simp only [dExt, dRight_mk ha hb, mk, dX, map_sum, mulVec_add, Finset.sum_add_distrib, BkL_mul, BiL_mul, eps_c]
theorem mk_dCod {a b : G → ExteriorAlgebraEndMatrix ι} (ha : IsLocallySmoothRestriction S.toLG a) (hb : IsLocallySmoothRestriction S.toLG b) :
    dCod S (mk a b : Frm G Gf ι) = mk (fun x => -matrixContractionDeriv S a x) (fun x => -matrixContractionDeriv S b x) := by
  funext x
  simp only [dCod, dRight_mk ha hb, mk, matrixContractionDeriv, map_neg, map_sum, mulVec_add, Finset.sum_add_distrib, BkL_mul, BiL_mul, eps_transpose_eq_complexify]
  abel
theorem mk_Form {a b : G → ExteriorAlgebraEndMatrix ι} (ha : IsEquivariantMatrixForm S a) (hb : IsEquivariantMatrixForm S b) : Form S ⊥ (ArithmeticGroupCohomology.Level.triv ℂ (⊤ : Subgroup Gf)) (mk a b) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => (ha.sm.comp BkL.contDiff).add (hb.sm.comp BiL.contDiff)⟩
  · simp only [mk, mulVec_add, ← BkL_mul, ← BiL_mul, ha.eq k hk, hb.eq k hk]
  · rw [Subgroup.mem_bot.1 hγ, one_mul]
  · have e : ((ArithmeticGroupCohomology.Level.triv ℂ (⊤ : Subgroup Gf)).χ u : ℂ) = 1 := rfl
    rw [e, one_smul]; rfl
variable {c : Frm G Gf ι} {R : ExteriorCoefficients ι →L[ℝ] ExteriorAlgebraEndMatrix ι} {L : ArithmeticGroupCohomology.Level ℂ Gf}
def pr (R : ExteriorCoefficients ι →L[ℝ] ExteriorAlgebraEndMatrix ι) (c : Frm G Gf ι) (x : G) : ExteriorAlgebraEndMatrix ι := R (c (x, 1))
theorem MF_pr_of_form (hR : IsRealCoordinateMap R) (h : Form S ⊥ L c) : IsEquivariantMatrixForm S (pr R c) :=
  ⟨(h.2 1).comp R.contDiff, fun k hk x => by
    have := congrArg R (h.1.eqK k hk (x, 1))
    rwa [hR.mv] at this⟩
theorem dX_pr_eq_dExt (hR : IsRealCoordinateMap R) (h : Form S ⊥ L c) (x) : dX S (pr R c) x = R (dExt S c (x, 1)) := by
  simp only [dX, dExt, map_sum, eps_c, hR.mv]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (rightDeriv_continuousLinearMap_comp R (h.2 1) _ x)
theorem dY_pr_eq_neg_dCod (hR : IsRealCoordinateMap R) (h : Form S ⊥ L c) (x) : matrixContractionDeriv S (pr R c) x = -R (dCod S c (x, 1)) := by
  simp only [matrixContractionDeriv, dCod, map_neg, map_sum, eps_transpose_eq_complexify, hR.mv, neg_neg]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (rightDeriv_continuousLinearMap_comp R (h.2 1) _ x)
theorem mk_realPart_imagPart [Subsingleton Gf] : mk (pr ReL c) (pr ImL c) = c := by
  funext x
  obtain ⟨x, y⟩ := x
  obtain rfl : y = 1 := Subsingleton.elim _ _
  exact recon _
theorem cpt_of (h : HasCompactSupportMod ⊥ c) : ∃ Q, IsCompact Q ∧ ∀ x : G, c (x, 1) ≠ 0 → x ∈ Q := by
  obtain ⟨Q, q1, q2⟩ := h
  refine ⟨Prod.fst '' Q, q1.image continuous_fst, fun x e => ?_⟩
  obtain ⟨γ, hγ, q, hq, e2⟩ := q2 _ e
  rw [Subgroup.mem_bot.1 hγ, one_mul] at e2
  exact ⟨q, hq, by rw [← e2]⟩
theorem cptG_pr (hR : IsRealCoordinateMap R) (h : HasCompactSupportMod ⊥ c) : IsSupportedInCompact (pr R c) := by
  obtain ⟨Q, q1, q2⟩ := cpt_of h
  refine ⟨Q, q1, fun x e => q2 x fun z => e ?_⟩
  simp [pr, z]
theorem mk_cpt [Subsingleton Gf] {a b : G → ExteriorAlgebraEndMatrix ι} (ha : IsSupportedInCompact a) (hb : IsSupportedInCompact b) : HasCompactSupportMod ⊥ (mk a b : Frm G Gf ι) := by
  obtain ⟨Q, q1, q2⟩ := ha
  obtain ⟨Q', r1, r2⟩ := hb
  refine ⟨(Q ∪ Q') ×ˢ {1}, (q1.union r1).prod isCompact_singleton, fun x e => ⟨1, Subgroup.one_mem _, x, ⟨?_, Subsingleton.elim _ _⟩, by simp⟩⟩
  by_contra n
  simp only [mem_union, not_or] at n
  have e1 : a x.1 = 0 := by by_contra z; exact n.1 (q2 _ z)
  have e2 : b x.1 = 0 := by by_contra z; exact n.2 (r2 _ z)
  exact e (by simp [mk, e1, e2])
end LocallySymmetricDeRham.StarPoincareLemma
end
end
section
open Matrix Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.StarPoincareLemma
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ}
  {c : Frm G Gf ι} {R : ExteriorCoefficients ι →L[ℝ] ExteriorAlgebraEndMatrix ι} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem comp2 (hS : IsStarShapedChart S) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {k : ℕ} (st : ExteriorAlgebraEndMatrix ι) (h1 : stᵀ * st = 1)
    (h2 : ∀ P Q, st P Q ≠ 0 → P = Qᶜ) (h3 : ∀ a : Matrix ι ι ℝ, aᵀ * a = 1 → a.det = 1 → st * Lam a = Lam a * st)
    (s : ℝ) (hs : s * s = 1) (h4 : ∀ i, st * (eps ℝ i)ᵀ = s • (eps ℝ i * st)) (hR : IsRealCoordinateMap R) (hF : Form S ⊥ L c) (hD : HasDegree₂ k c)
    (hC : HasCompactSupportMod ⊥ c) (hd : dCod S c = 0) (hJ : k = 0 → ∫ x, R (c (x, 1)) ∅ ∅ ∂μ = 0) :
    ∃ b, IsEquivariantMatrixForm S b ∧ IsSupportedInCompact b ∧ ∀ x, -matrixContractionDeriv S b x = pr R c x := by
  set φ := pr R c with hφ
  have mφ : IsEquivariantMatrixForm S φ := MF_pr_of_form hR hF
  have cφ : IsSupportedInCompact φ := cptG_pr hR hC
  have dφ : ∀ x, matrixContractionDeriv S φ x = 0 := fun x => by rw [hφ, dY_pr_eq_neg_dCod hR hF, hd]; simp
  have h1' : st * stᵀ = 1 := mul_eq_one_comm.1 h1
  set ψ : G → ExteriorAlgebraEndMatrix ι := fun x => st * φ x with hψ
  have mψ : IsEquivariantMatrixForm S ψ := ⟨IsLocallySmoothRestriction.mul (smooth_const_lieGroup _) mφ.sm, fun k' hk x => by
    show Lam _ * (st * φ _) = st * φ x
    rw [← mul_assoc, ← h3 _ (S.adjointP_orthogonal k' hk) (S.det_adp_eq_one hk), mul_assoc, mφ.eq k' hk]⟩
  have cψ : IsSupportedInCompact ψ := by
    obtain ⟨Q, q1, q2⟩ := cφ
    exact ⟨Q, q1, fun x e => q2 x fun z => e (by show st * φ x = 0; rw [z, mul_zero])⟩
  have E1 : ∀ i, eps ℝ i * st = s • (st * (eps ℝ i)ᵀ) := fun i => by rw [h4, smul_smul, hs, one_smul]
  have dψ : ∀ x, dX S ψ x = 0 := fun x => by
    have : dX S ψ x = s • (st * matrixContractionDeriv S φ x) := by
      rw [dX, matrixContractionDeriv, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show rightLieDerivative₂ S.toLG (S.Y i) ψ x = st * rightLieDerivative₂ S.toLG (S.Y i) φ x from rightDeriv_const_mul st mφ.sm _ x, ← mul_assoc, E1, smul_mul_assoc, mul_assoc]
    rw [this, dφ]; simp
  obtain ⟨b, b1, b2, b3⟩ : ∃ b, IsEquivariantMatrixForm S b ∧ IsSupportedInCompact b ∧ ∀ x, dX S b x = ψ x := by
    by_cases k0 : k = 0
    · subst k0
      refine cpt_top_G μ hS mψ cψ dψ (fun x P Q e => ?_) ?_
      · show (st * φ x) P Q = 0
        rw [mul_apply]
        refine Finset.sum_eq_zero fun T _ => ?_
        by_cases z : st P T = 0
        · simp [z]
        · have p := h2 _ _ z
          by_cases t : T = ∅
          · subst t
            have q : Q ≠ ∅ := by
              rcases e with e | e
              · exact absurd (by simpa using p) e
              · exact e
            rw [show φ x ∅ Q = 0 from hR.cl _ _ _ q, mul_zero]
          · rw [show φ x T Q = 0 from hR.zr _ _ _ (hD _ _ (by simpa using t)), mul_zero]
      · have e : ∀ x, ψ x Finset.univ ∅ = st Finset.univ ∅ * R (c (x, 1)) ∅ ∅ := fun x => by
          show (st * φ x) _ _ = _
          rw [mul_apply, Finset.sum_eq_single ∅ (fun T _ t => by
            rw [show φ x T ∅ = 0 from hR.zr _ _ _ (hD _ _ (by simpa using t)), mul_zero]) (by simp)]
          rfl
        simp only [e]
        rw [integral_const_mul, hJ rfl, mul_zero]
    · refine cpt_low_G hS mψ cψ dψ fun x Q => ?_
      show (st * φ x) Finset.univ Q = 0
      rw [mul_apply]
      refine Finset.sum_eq_zero fun T _ => ?_
      by_cases z : st Finset.univ T = 0
      · simp [z]
      · have p := congrArg Compl.compl (h2 _ _ z)
        simp only [compl_compl, Finset.compl_univ] at p
        subst p
        rw [show φ x ∅ Q = 0 from hR.zr _ _ _ (hD _ _ (by simpa using Ne.symm k0)), mul_zero]
  have cL : ∀ k' ∈ S.K, stᵀ * Lam (S.adp k') = Lam (S.adp k') * stᵀ := fun k' hk => by
    have := h3 _ (S.adjointP_orthogonal k' hk) (S.det_adp_eq_one hk)
    calc stᵀ * Lam (S.adp k') = stᵀ * (Lam (S.adp k') * (st * stᵀ)) := by rw [h1', mul_one]
      _ = stᵀ * (st * Lam (S.adp k')) * stᵀ := by rw [this]; simp only [mul_assoc]
      _ = Lam (S.adp k') * stᵀ := by rw [← mul_assoc, h1, one_mul]
  have E2 : ∀ i, (eps ℝ i)ᵀ * stᵀ = s • (stᵀ * eps ℝ i) := fun i => by
    calc (eps ℝ i)ᵀ * stᵀ = stᵀ * (st * (eps ℝ i)ᵀ) * stᵀ := by rw [← mul_assoc, h1, one_mul]
      _ = s • (stᵀ * eps ℝ i) := by
        rw [h4]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, h1', mul_one]
  refine ⟨fun x => ((-s) • stᵀ) * b x, ⟨IsLocallySmoothRestriction.mul (smooth_const_lieGroup _) b1.sm, fun k' hk x => ?_⟩, ?_, fun x => ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc, ← cL k' hk, mul_assoc, b1.eq k' hk]
  · obtain ⟨Q, q1, q2⟩ := b2
    exact ⟨Q, q1, fun x e => q2 x fun z => e (by simp [z])⟩
  · have : matrixContractionDeriv S (fun x => ((-s) • stᵀ) * b x) x = -(stᵀ * dX S b x) := by
      simp only [matrixContractionDeriv, dX, rightDeriv_const_mul _ b1.sm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_smul_comm, E2, smul_smul, smul_mul_assoc, neg_mul, hs, mul_assoc]
      simp
    rw [this, b3, neg_neg, hψ]
    show stᵀ * (st * φ x) = φ x
    rw [← mul_assoc, h1, one_mul]
theorem part1 [Subsingleton Gf] (hS : IsStarShapedChart S) {k : ℕ} (hF : Form S ⊥ L c) (hD : HasDegree₂ k c) (hd : dExt S c = 0) :
    (k = 0 → ∀ x x', c x = c x') ∧ (k ≠ 0 → IsExactForm₂ S ⊥ (ArithmeticGroupCohomology.Level.triv ℂ (⊤ : Subgroup Gf)) c) := by
  have cl : ∀ R, IsRealCoordinateMap R → ∀ x, dX S (pr R c) x = 0 := fun R hR x => by rw [dX_pr_eq_dExt hR hF, hd]; simp
  constructor
  · rintro rfl x x'
    have r : ∀ R, IsRealCoordinateMap R → ∀ x, pr R c x = pr R c 1 := fun R hR => eq_apply_one_of_closed_degree_zero hS (MF_pr_of_form hR hF) (cl R hR)
      fun x P Q e => hR.zr _ _ _ (hD _ _ (by simpa using e))
    rw [← mk_realPart_imagPart (c := c)]
    show BkL (pr ReL c x.1) + BiL (pr ImL c x.1) = BkL (pr ReL c x'.1) + BiL (pr ImL c x'.1)
    rw [r _ reMap_isRealCoordinateMap x.1, r _ imMap_isRealCoordinateMap x.1, r _ reMap_isRealCoordinateMap x'.1, r _ imMap_isRealCoordinateMap x'.1]
  · intro k0
    have q : ∀ R, IsRealCoordinateMap R → ∃ b, IsEquivariantMatrixForm S b ∧ ∀ x, dX S b x = pr R c x := fun R hR => by
      obtain ⟨b, b1, b2⟩ := poincare_lemma_closed hS (MF_pr_of_form hR hF) (cl R hR)
      refine ⟨b, b1, fun x => ?_⟩
      rw [b2, show (Lam 0 : ExteriorAlgebraEndMatrix ι) * pr R c 1 = 0 from exteriorPower_zero_mul_eq_zero fun Q => hR.zr _ _ _ (hD _ _ (by simpa using Ne.symm k0)), mul_zero, sub_zero]
    obtain ⟨a, a1, a2⟩ := q _ reMap_isRealCoordinateMap
    obtain ⟨b, b1, b2⟩ := q _ imMap_isRealCoordinateMap
    refine ⟨mk a b, mk_Form a1 b1, ?_⟩
    rw [mk_dExt a1.sm b1.sm, funext a2, funext b2]
    exact mk_realPart_imagPart
end LocallySymmetricDeRham.StarPoincareLemma
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LevelFixedVectors
section pull
variable {Gf 𝒢 : Type} [Group Gf] [Group 𝒢] (p : Gf →* 𝒢) (L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢)
abbrev phi : MonoidAlgebra ℂ Gf →+* MonoidAlgebra ℂ 𝒢 := MonoidAlgebra.mapDomainRingHom ℂ p
theorem phi_eq (x : MonoidAlgebra ℂ Gf) : phi p x = MonoidAlgebra.mapDomain p x := rfl
theorem phi_single (a : Gf) (c : ℂ) : phi p (MonoidAlgebra.single a c) = MonoidAlgebra.single (p a) c := by
  rw [phi_eq, MonoidAlgebra.mapDomain_single]
theorem map_ideal {x : MonoidAlgebra ℂ Gf} (hx : x ∈ (pullLev p L₀).ideal) : phi p x ∈ L₀.ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨⟨p k.1, k.2⟩, ?_⟩
    rw [map_sub, phi_single, phi_single, map_one]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact L₀.ideal.mul_mem_left _ hx
variable {p}
theorem single_sub {a b : Gf} (h : p a = p b) (c : ℂ) :
    MonoidAlgebra.single a c - MonoidAlgebra.single b c ∈ (pullLev p L₀).ideal := by
  have hk : b⁻¹ * a ∈ (pullLev p L₀).K := by
    show p (b⁻¹ * a) ∈ L₀.K
    rw [map_mul, map_inv, h, inv_mul_cancel]; exact one_mem _
  have e : (pullLev p L₀).χ ⟨_, hk⟩ = 1 := by
    have : (p.subgroupComap L₀.K) ⟨_, hk⟩ = 1 := Subtype.ext (by
      show p (b⁻¹ * a) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel])
    show L₀.χ (p.subgroupComap L₀.K ⟨_, hk⟩) = 1
    rw [this, map_one]
  have g : MonoidAlgebra.single (b⁻¹ * a) (1 : ℂ) - MonoidAlgebra.single 1 (1 : ℂ) ∈ (pullLev p L₀).ideal :=
    Ideal.subset_span ⟨⟨_, hk⟩, by simp [e]⟩
  have := (pullLev p L₀).ideal.mul_mem_left (MonoidAlgebra.single b c) g
  rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single] at this
  simpa using this
variable (hp : Function.Surjective p)
include hp
theorem sec_sub (x : MonoidAlgebra ℂ Gf) :
    x - MonoidAlgebra.mapDomain (Function.surjInv hp) (MonoidAlgebra.mapDomain p x) ∈ (pullLev p L₀).ideal := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add x y hx hy =>
    have := add_mem hx hy
    rw [sub_add_sub_comm] at this
    rwa [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add]
  | single h c =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
    exact single_sub L₀ (Function.surjInv_eq hp _).symm c
theorem ker_ideal {x : MonoidAlgebra ℂ Gf} (h : phi p x = 0) : x ∈ (pullLev p L₀).ideal := by
  have := sec_sub L₀ hp x
  rw [← phi_eq, h] at this
  simpa [MonoidAlgebra.mapDomain] using this
theorem phi_sec (z : MonoidAlgebra ℂ 𝒢) : phi p (MonoidAlgebra.mapDomain (Function.surjInv hp) z) = z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, hx, hy]
  | single h c => rw [MonoidAlgebra.mapDomain_single, phi_single, Function.surjInv_eq hp]
theorem phi_surj : Function.Surjective (phi p) := fun z => ⟨_, phi_sec hp z⟩
theorem ideal_lift {z : MonoidAlgebra ℂ 𝒢} (hz : z ∈ L₀.ideal) : ∃ i ∈ (pullLev p L₀).ideal, phi p i = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨a, ha⟩ := hp k.1
    have hk : a ∈ (pullLev p L₀).K := by show p a ∈ L₀.K; rw [ha]; exact k.2
    refine ⟨_, Ideal.subset_span ⟨⟨a, hk⟩, rfl⟩, ?_⟩
    have e : p.subgroupComap L₀.K ⟨a, hk⟩ = k := Subtype.ext ha
    rw [map_sub, phi_single, phi_single, map_one, ha]
    show _ - MonoidAlgebra.single 1 (L₀.χ (p.subgroupComap L₀.K ⟨a, hk⟩)).val = _
    rw [e]
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, h1, rfl⟩ := hx
    obtain ⟨i', h2, rfl⟩ := hy
    exact ⟨_, add_mem h1 h2, map_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨i, h1, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := phi_surj hp a
    exact ⟨_, (pullLev p L₀).ideal.mul_mem_left a' h1, map_mul _ _ _⟩
theorem mem_of_phi {x : MonoidAlgebra ℂ Gf} (h : phi p x ∈ L₀.ideal) : x ∈ (pullLev p L₀).ideal := by
  obtain ⟨i, hi, e⟩ := ideal_lift L₀ hp h
  have := add_mem hi (ker_ideal L₀ hp (x := x - i) (by rw [map_sub, e, sub_self]))
  simpa using this
theorem hecke_of_phi {t : MonoidAlgebra ℂ Gf} (h : phi p t ∈ L₀.hecke) : t ∈ (pullLev p L₀).hecke := fun x hx =>
  mem_of_phi L₀ hp (by rw [map_mul]; exact h _ (map_ideal p L₀ hx))
theorem act_lift {T : Type} [CommRing T] [Algebra ℂ T] (a : L₀.Act T) :
    ∃ a' : (pullLev p L₀).Act T, ∀ t, phi p (a'.op t) = a.op t := by
  have hs := phi_sec (p := p) hp
  refine ⟨⟨fun t => MonoidAlgebra.mapDomain (Function.surjInv hp) (a.op t), fun t => hecke_of_phi L₀ hp ?_, fun s t => mem_of_phi L₀ hp ?_,
    fun s t => mem_of_phi L₀ hp ?_, fun s => mem_of_phi L₀ hp ?_⟩, fun t => hs _⟩
  · rw [hs]; exact a.mem t
  · simp only [map_sub, map_add, hs]; exact a.add s t
  · simp only [map_sub, map_mul, hs]; exact a.mul s t
  · rw [map_sub, hs]
    have : phi p (algebraMap ℂ (MonoidAlgebra ℂ Gf) s) = algebraMap ℂ _ s := by
      rw [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coe_algebraMap]
      simp only [Function.comp_apply]
      rw [phi_single, map_one]
    rw [this]; exact a.alg s
end pull
end LevelFixedVectors
end LocallySymmetricDeRham
end
end
section
open MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
variable {𝔸 : Type} [CommGroup 𝔸] [TopologicalSpace 𝔸] [IsTopologicalGroup 𝔸] [LocallyCompactSpace 𝔸] [T2Space 𝔸]
  [MeasurableSpace 𝔸] [BorelSpace 𝔸] [SecondCountableTopology 𝔸] {Λ : Subgroup 𝔸}
def IsFiniteInCompacts (Λ : Subgroup 𝔸) : Prop := ∀ W : Set 𝔸, IsCompact W → {l : Λ | (l : 𝔸) ∈ W}.Finite
structure IsBruhatFunction₂ (Λ : Subgroup 𝔸) (f : 𝔸 → ℝ) : Prop where
  cont : Continuous f
  cpt : HasCompactSupport f
  nn : ∀ z, 0 ≤ f z
  sum : ∀ z, ∑ᶠ l : Λ, f (l * z) = 1
theorem sup_fin (hΛ : IsFiniteInCompacts Λ) {g : 𝔸 → ℝ} (hg : HasCompactSupport g) {N : Set 𝔸} (hN : IsCompact N) :
    {l : Λ | ∃ z ∈ N, g (l * z) ≠ 0}.Finite := by
  refine (hΛ (tsupport g * N⁻¹) (hg.isCompact.mul hN.inv)).subset ?_
  rintro l ⟨z, hz, h⟩
  exact ⟨l * z, subset_tsupport _ h, z⁻¹, Set.inv_mem_inv.2 hz, by simp⟩
theorem exists_bruhatFunction (hΛ : IsFiniteInCompacts Λ) {C : Set 𝔸} (hC : IsCompact C) (hcov : ∀ z, ∃ l : Λ, (l : 𝔸) * z ∈ C) :
    ∃ f, IsBruhatFunction₂ Λ f := by
  obtain ⟨g, g1, -, gc, g01⟩ := exists_continuous_one_zero_of_isCompact hC isClosed_empty (Set.disjoint_empty _)
  let S : 𝔸 → ℝ := fun z => ∑ᶠ l : Λ, g (l * z)
  have sfin : ∀ z, (Function.support fun l : Λ => g (l * z)).Finite := fun z =>
    (sup_fin hΛ gc (isCompact_singleton (x := z))).subset fun l h => ⟨z, rfl, h⟩
  have Sc : Continuous S := by
    refine continuous_finsum (fun l => g.continuous.comp (continuous_const.mul continuous_id)) fun z0 => ?_
    obtain ⟨N, hN, hz⟩ := exists_compact_mem_nhds z0
    refine ⟨N, hz, (sup_fin hΛ gc hN).subset ?_⟩
    rintro l ⟨z, h1, h2⟩
    exact ⟨z, h2, h1⟩
  have Sinv : ∀ (m : Λ) z, S (m * z) = S z := fun m z => by
    show ∑ᶠ l : Λ, g (l * (m * z)) = _
    have := finsum_comp_equiv (Equiv.mulRight m) (f := fun l : Λ => g (l * z))
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc] at this
    exact this
  have Spos : ∀ z, 0 < S z := fun z => by
    obtain ⟨l, hl⟩ := hcov z
    have h1 : (1 : ℝ) ≤ S z := by
      have := single_le_finsum (M := ℝ) l (sfin z) fun j => (g01 _).1
      rwa [show g (l * z) = 1 from g1 hl] at this
    linarith
  refine ⟨fun z => g z / S z, g.continuous.div Sc fun z => (Spos z).ne', gc.mul_right (f' := fun z => (S z)⁻¹), fun z => div_nonneg (g01 z).1 (Spos z).le, fun z => ?_⟩
  simp only [Sinv]
  simp only [div_eq_mul_inv]
  rw [← finsum_mul]
  exact mul_inv_cancel₀ (Spos z).ne'
variable {f f₁ f₂ : 𝔸 → ℝ}
theorem IsBruhatFunction₂.shift (h : IsBruhatFunction₂ Λ f) (t : 𝔸) : IsBruhatFunction₂ Λ fun z => f (z * t) where
  cont := h.cont.comp (continuous_id.mul continuous_const)
  cpt := h.cpt.comp_homeomorph (Homeomorph.mulRight t)
  nn z := h.nn _
  sum z := by simpa only [mul_assoc] using h.sum (z * t)
theorem IsBruhatFunction₂.inv (h : IsBruhatFunction₂ Λ f) : IsBruhatFunction₂ Λ fun z => f z⁻¹ where
  cont := h.cont.comp continuous_inv
  cpt := h.cpt.comp_homeomorph (Homeomorph.inv 𝔸)
  nn z := h.nn _
  sum z := by
    have := finsum_comp_equiv (Equiv.inv Λ) (f := fun l : Λ => f (l * z⁻¹))
    rw [h.sum] at this
    rw [← this]
    refine finsum_congr fun l => ?_
    simp [mul_comm]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure 𝔸) [ν.IsHaarMeasure]
theorem fsum (hΛ : IsFiniteInCompacts Λ) (h : IsBruhatFunction₂ Λ f) {T : Finset Λ} {z : 𝔸} (hT : ∀ l : Λ, f (l * z) ≠ 0 → l ∈ T) :
    ∑ l ∈ T, f (l * z) = 1 := by
  rw [← h.sum z]
  exact (finsum_eq_sum_of_support_subset _ fun l hl => hT l hl).symm
theorem integral_bruhatFunction_indep (hΛ : IsFiniteInCompacts Λ) (h1 : IsBruhatFunction₂ Λ f₁) (h2 : IsBruhatFunction₂ Λ f₂) {φ : 𝔸 → V} (hφ : Continuous φ)
    (hinv : ∀ l ∈ Λ, ∀ z, φ (l * z) = φ z) : ∫ z, f₁ z • φ z ∂ν = ∫ z, f₂ z • φ z ∂ν := by
  classical
  let T : Finset Λ := (hΛ _ (h2.cpt.isCompact.mul h1.cpt.isCompact.inv)).toFinset
  have mT : ∀ (l : Λ) (a b : 𝔸), a ∈ tsupport f₂ → b ∈ tsupport f₁ → (l : 𝔸) = a * b⁻¹ → l ∈ T := fun l a b ha hb e => by
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact e ▸ ⟨a, ha, b⁻¹, Set.inv_mem_inv.2 hb, rfl⟩
  have e1 : ∀ z, f₁ z = ∑ l ∈ T, f₁ z * f₂ (l * z) := fun z => by
    by_cases hz : f₁ z = 0
    · simp [hz]
    rw [← Finset.mul_sum, fsum hΛ h2 fun l hl => mT l _ z (subset_tsupport _ hl) (subset_tsupport _ hz) (by simp), mul_one]
  have e2 : ∀ w, f₂ w = ∑ l ∈ T, f₂ w * f₁ ((l : 𝔸)⁻¹ * w) := fun w => by
    by_cases hw : f₂ w = 0
    · simp [hw]
    have : ∑ l ∈ T, f₁ ((l : 𝔸)⁻¹ * w) = 1 := by
      rw [← h1.sum w, ← finsum_comp_equiv (Equiv.inv Λ)]
      refine (finsum_eq_sum_of_support_subset _ fun l hl => ?_).symm
      exact mT l w _ (subset_tsupport _ hw) (subset_tsupport _ (show f₁ ((l : 𝔸)⁻¹ * w) ≠ 0 from hl)) (by simp)
    rw [← Finset.mul_sum, this, mul_one]
  have i1 : ∀ l : Λ, Integrable (fun z => (f₁ z * f₂ (l * z)) • φ z) ν := fun l =>
    ((h1.cont.mul (h2.cont.comp (continuous_const.mul continuous_id))).smul hφ).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right (h1.cpt.mul_right))
  have i2 : ∀ l : Λ, Integrable (fun w => (f₂ w * f₁ ((l : 𝔸)⁻¹ * w)) • φ w) ν := fun l =>
    ((h2.cont.mul (h1.cont.comp (continuous_const.mul continuous_id))).smul hφ).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right (h2.cpt.mul_right))
  have s1 : ∫ z, f₁ z • φ z ∂ν = ∑ l ∈ T, ∫ z, (f₁ z * f₂ (l * z)) • φ z ∂ν := by
    rw [← integral_finsetSum _ fun l _ => i1 l]
    refine integral_congr_ae (.of_forall fun z => ?_)
    show f₁ z • φ z = _
    conv_lhs => rw [e1 z]
    rw [Finset.sum_smul]
  have s2 : ∫ z, f₂ z • φ z ∂ν = ∑ l ∈ T, ∫ w, (f₂ w * f₁ ((l : 𝔸)⁻¹ * w)) • φ w ∂ν := by
    rw [← integral_finsetSum _ fun l _ => i2 l]
    refine integral_congr_ae (.of_forall fun z => ?_)
    show f₂ z • φ z = _
    conv_lhs => rw [e2 z]
    rw [Finset.sum_smul]
  rw [s1, s2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_mul_left_eq_self (fun w => (f₂ w * f₁ ((l : 𝔸)⁻¹ * w)) • φ w) (l : 𝔸)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show _ = (f₂ (l * z) * f₁ ((l : 𝔸)⁻¹ * (l * z))) • φ (l * z)
  rw [inv_mul_cancel_left, hinv _ l.2, mul_comm (f₂ _)]
theorem integral_bruhatFunction_mul_right (hΛ : IsFiniteInCompacts Λ) (h : IsBruhatFunction₂ Λ f) {φ : 𝔸 → V} (hφ : Continuous φ) (hinv : ∀ l ∈ Λ, ∀ z, φ (l * z) = φ z) (t : 𝔸) :
    ∫ z, f z • φ (z * t) ∂ν = ∫ z, f z • φ z ∂ν := by
  rw [← integral_bruhatFunction_indep ν hΛ (h.shift t⁻¹) h hφ hinv, ← integral_mul_left_eq_self (fun z => f (z * t⁻¹) • φ z) t]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [mul_comm t z]
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
