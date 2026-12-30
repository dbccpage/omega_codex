import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.CuspidalTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.LocalUnitaryGroups
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.HarmonicCochains
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.SpectralComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section
open scoped Topology Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp)
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
section lin
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
abbrev IsFiniteRankMap (A : V →ₗ[ℂ] U) : Prop := FiniteDimensional ℂ (LinearMap.range A)
theorem ftr_comp_comm_of_finiteRank_left (a : U →ₗ[ℂ] V) (b : V →ₗ[ℂ] U) (h : IsFiniteRankMap a) : finiteRankTrace₃ (a ∘ₗ b) = finiteRankTrace₃ (b ∘ₗ a) :=
  (finiteRankTrace_comp (LinearMap.range a).subtype (a.rangeRestrict ∘ₗ b)).trans
    (finiteRankTrace_comp (b ∘ₗ (LinearMap.range a).subtype) a.rangeRestrict).symm
theorem IsFiniteRankMap.r {A : Module.End ℂ V} (h : IsFiniteRankMap A) (B : Module.End ℂ V) : IsFiniteRankMap (A * B) :=
  Submodule.finiteDimensional_of_le (S₂ := LinearMap.range A) (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
theorem IsFiniteRankMap.l {A : Module.End ℂ V} (h : IsFiniteRankMap A) (B : Module.End ℂ V) : IsFiniteRankMap (B * A) := by
  have : LinearMap.range (B * A) = (LinearMap.range A).map B := LinearMap.range_comp _ _
  show FiniteDimensional ℂ (LinearMap.range (B * A))
  rw [this]; infer_instance
theorem ftr_mul_comm_of_finiteRank {A : Module.End ℂ V} (h : IsFiniteRankMap A) (B : Module.End ℂ V) : finiteRankTrace₃ (A * B) = finiteRankTrace₃ (B * A) := ftr_comp_comm_of_finiteRank_left A B h
theorem trF {X : Module.End ℂ V} (h : IsFiniteRankMap X) : ∃ L : Module.End ℂ V →ₗ[ℂ] ℂ, ∀ B, L B = finiteRankTrace₃ (X * B) := by
  refine ⟨{ toFun := fun B => finiteRankTrace₃ (X * B), map_add' := fun a b => ?_, map_smul' := fun c a => ?_ }, fun _ => rfl⟩
  · have := h.r a; have := h.r b
    simpa [mul_add] using finiteRankTrace_smul_add (A := X * a) (B := X * b) 1
  · have := h.r a
    have : IsFiniteRankMap (0 : Module.End ℂ V) := by simpa using h.r 0
    simpa [finiteRankTrace_zero] using finiteRankTrace_smul_add (A := X * a) (B := 0) c
theorem finiteRankTrace_smul_of_isFiniteRankMap {X : Module.End ℂ V} (h : IsFiniteRankMap X) (c : ℂ) : finiteRankTrace₃ (c • X) = c * finiteRankTrace₃ X := by
  obtain ⟨L, hL⟩ := trF h
  simpa [hL] using L.map_smul c 1
theorem mv {k T T' C : Module.End ℂ V} (kk : k * k = 1) (h : IsFiniteRankMap C) (c1 : Commute C (k * T' * k)) :
    finiteRankTrace₃ (k * (T' * T) * C) = finiteRankTrace₃ (k * (T * (k * T' * k)) * C) := by
  have e : k * (T' * T) * C = (k * T' * k) * (k * T * C) := by
    calc _ = k * T' * (k * k) * T * C := by rw [kk]; simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  rw [e, ← ftr_mul_comm_of_finiteRank (h.l _), mul_assoc, c1.eq]
  simp only [mul_assoc]
theorem smul_conj_mul_eq_of_commute {e ε P B : Module.End ℂ V} {v : ℂ} (h1 : e * ε = v • e) (h2 : ε * e = v • e) (c1 : Commute ε B)
    (c2 : Commute (ε * P * ε) e) : (v * v) • (e * (P * B) * e) = (ε * P * ε) * (e * B * e) := by
  calc _ = (v • e) * P * B * (v • e) := by simp [mul_assoc, smul_smul]
    _ = (e * ε) * P * B * (ε * e) := by rw [h1, h2]
    _ = e * ε * P * (B * ε) * e := by simp only [mul_assoc]
    _ = (e * (ε * P * ε)) * B * e := by rw [← c1.eq]; simp only [mul_assoc]
    _ = _ := by rw [← c2.eq]; simp only [mul_assoc]
end lin
variable {G G1 : Type} [Group G] [TopologicalSpace G] [Group G1] [TopologicalSpace G1] [MeasurableSpace G1] [LG G1]
structure Lc (j : G1 →* G) (p : G →* G1) (N : Rp G) (ρ : Rp G1) (φ : ρ.Y →ₗ[ℂ] N.Y) : Prop where
  cj : Continuous j
  cp : Continuous p
  pj : ∀ a, p (j a) = a
  cm : ∀ a b, p b = 1 → j a * b = b * j a
  lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G1
  gN : N.Good
  gρ : ρ.Good
  ad : SymplecticTransfer.Admis ρ.π
  ne : φ ≠ 0
  eq : ∀ a y, φ (ρ.π a y) = N.π (j a) (φ y)
variable {j : G1 →* G} {p : G →* G1} {N : Rp G} {ρ : Rp G1} {φ : ρ.Y →ₗ[ℂ] N.Y}
abbrev res (j : G1 →* G) (N : Rp G) : Rp G1 := ⟨N.Y, N.π.comp j⟩
def IsLocalOperatorLift (j : G1 →* G) (p : G →* G1) (φ : ρ.Y →ₗ[ℂ] N.Y) (a : Module.End ℂ ρ.Y) (T : Module.End ℂ N.Y) : Prop :=
  (∀ b, p b = 1 → ∀ y, T (N.π b (φ y)) = N.π b (φ (a y))) ∧ ∀ B, (∀ g, Commute B (N.π (j g))) → Commute B T
theorem IsLocalOperatorLift.lin {a a' T T'} (h : IsLocalOperatorLift j p φ a T) (h' : IsLocalOperatorLift j p φ a' T') (c : ℂ) : IsLocalOperatorLift j p φ (c • a + a') (c • T + T') :=
  ⟨fun b hb y => by simp [h.1 b hb, h'.1 b hb], fun B hB => ((h.2 B hB).smul_right c).add_right (h'.2 B hB)⟩
theorem IsLocalOperatorLift.mul {a a' T T'} (h : IsLocalOperatorLift j p φ a T) (h' : IsLocalOperatorLift j p φ a' T') : IsLocalOperatorLift j p φ (a * a') (T * T') :=
  ⟨fun b hb y => by simp [h.1 b hb, h'.1 b hb], fun B hB => (h.2 B hB).mul_right (h'.2 B hB)⟩
theorem IsLocalOperatorLift.zero : IsLocalOperatorLift j p φ 0 0 := ⟨fun b hb y => by simp, fun B hB => Commute.zero_right _⟩
theorem IsLocalOperatorLift.smul {a T} (h : IsLocalOperatorLift j p φ a T) (c : ℂ) : IsLocalOperatorLift j p φ (c • a) (c • T) := by simpa using h.lin IsLocalOperatorLift.zero c
variable (D : Lc j p N ρ φ)
include D
theorem Lc.sm : SymplecticTransfer.Smooth (res j N).π := fun ξ => (D.gN.1 ξ).preimage D.cj
theorem Lc.cmπ {b} (hb : p b = 1) (g) : Commute (N.π b) (N.π (j g)) := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul, D.cm g b hb]
theorem Lc.dec (x : G) : ∃ b, p b = 1 ∧ x = b * j (p x) ∧ x = j (p x) * b :=
  ⟨(j (p x))⁻¹ * x, by simp [D.pj], by rw [← D.cm _ _ (by simp [D.pj])]; simp, by simp⟩
theorem Lc.ext {U : Type} [AddCommGroup U] [Module ℂ U] {T T' : N.Y →ₗ[ℂ] U}
    (h : ∀ b, p b = 1 → ∀ y, T (N.π b (φ y)) = T' (N.π b (φ y))) : T = T' := by
  let S : Submodule ℂ N.Y := ⨅ g, (LinearMap.eqLocus T T').comap (N.π g)
  have m : ∀ y, y ∈ S ↔ ∀ g, T (N.π g y) = T' (N.π g y) := fun y => by simp [S]
  rcases D.gN.2.2 S (fun g y hy => (m _).2 fun g' => by
    have := (m y).1 hy (g' * g); rwa [map_mul] at this) with e | e
  · refine (D.ne (LinearMap.ext fun y => ?_)).elim
    have : φ y ∈ S := (m _).2 fun g => by
      obtain ⟨b, hb, e, -⟩ := D.dec g
      rw [e, map_mul, Module.End.mul_apply, ← D.eq]; exact h b hb _
    rw [e] at this; exact this
  · ext y
    simpa using (m y).1 (e ▸ Submodule.mem_top) 1
theorem Lc.uq {a T T'} (h : IsLocalOperatorLift j p φ a T) (h' : IsLocalOperatorLift j p φ a T') : T = T' :=
  D.ext fun b hb y => (h.1 b hb y).trans (h'.1 b hb y).symm
theorem Lc.rπ (x : G1) : IsLocalOperatorLift j p φ (ρ.π x) (N.π (j x)) :=
  ⟨fun b hb y => by rw [D.eq]; exact (LinearMap.congr_fun (D.cmπ hb x).eq _).symm, fun B hB => hB x⟩
theorem Lc.rop (μ : Measure G1) [IsTwoSidedHaarMeasure μ] {f} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocalOperatorLift j p φ (opR μ ρ f) (opR μ (res j N) f) := by
  have k : ∀ B, (∀ g, Commute B (N.π (j g))) → Commute B (opR μ (res j N) f) := fun B hB =>
    LinearMap.ext fun y => op_map (ρ := res j N) (ρ' := res j N) D.sm D.sm hf B (fun g y => LinearMap.congr_fun (hB g).eq y) y
  refine ⟨fun b hb y => ?_, k⟩
  rw [op_map (ρ' := res j N) D.gρ.1 D.sm hf φ D.eq]
  exact (LinearMap.congr_fun (k _ (D.cmπ hb)).eq _).symm
omit D in
def Kb (K : Subgroup G1) (a : Module.End ℂ ρ.Y) : Prop := ∀ x ∈ K, ρ.π x * a = a ∧ a * ρ.π x = a
theorem Lc.cmK {K : Subgroup G1} {a T} (h : IsLocalOperatorLift j p φ a T) (hK : Kb K a) {x} (hx : p x ∈ K) : Commute (N.π x) T := by
  obtain ⟨b, hb, e, -⟩ := D.dec x
  have e1 : N.π (j (p x)) * T = T := D.uq (by simpa [(hK _ hx).1] using (D.rπ (p x)).mul h) h
  have e2 : T * N.π (j (p x)) = T := D.uq (by simpa [(hK _ hx).2] using h.mul (D.rπ (p x))) h
  rw [e, map_mul]
  exact (h.2 _ (D.cmπ hb)).mul_left (e1.trans e2.symm)
theorem Lc.biInvariant_operator (μ : Measure G1) [IsTwoSidedHaarMeasure μ] {K : Subgroup G1} {f} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv K f) : Kb K (opR μ ρ f) :=
  fun x hx => ⟨LinearMap.ext fun y => (op_fix D.gρ.1 hf hb hx y).1, LinearMap.ext fun y => (op_fix D.gρ.1 hf hb hx y).2⟩
theorem Lc.fac (μ : Measure G1) [IsTwoSidedHaarMeasure μ] {K : Subgroup G1} (ho : IsOpen (K : Set G1)) (hc : IsCompact (K : Set G1))
    (L : Module.End ℂ N.Y →ₗ[ℂ] ℂ)
    (hL : ∀ a a' T T', IsLocalOperatorLift j p φ a T → Kb K a → IsLocalOperatorLift j p φ a' T' → Kb K a' → L (T * T') = L (T' * T)) :
    ∃ c, ∀ a T, IsLocalOperatorLift j p φ a T → Kb K a → L T = c * finiteRankTrace₃ a := by
  have := SymplecticTransfer.LB.fd_adm D.ad ho
  obtain ⟨e, e1, e2, e3⟩ := ex_e D.ad ho hc μ
  have v := vol_ne (μ := μ) ho hc
  let ι := (SymplecticTransfer.LB.fx ρ.π K).subtype
  have eK : ∀ a, Kb K a → ∀ y, a (e y) = a y := fun a ha y => dual_ext fun l => by
    have := dual_opR_dcf_eq_measureReal_mul (μ := μ) D.gρ.1 ho hc (l ∘ₗ a) (y := y) fun k hk => congrArg l (LinearMap.congr_fun (ha k hk).2 y)
    rw [e2] at this
    simpa [v] using this
  have tot : ∀ A : Module.End ℂ (SymplecticTransfer.LB.fx ρ.π K), ∃ T, IsLocalOperatorLift j p φ (ι ∘ₗ A ∘ₗ e) T ∧ Kb K (ι ∘ₗ A ∘ₗ e) := fun A => by
    obtain ⟨h, h1, h2, h3⟩ := burnside (μ := μ) D.lg D.gρ D.ad ho hc
      (((μ.real K : ℂ)⁻¹ * (μ.real K : ℂ)⁻¹) • (ι ∘ₗ A ∘ₗ e))
    have : opR μ ρ h = ι ∘ₗ A ∘ₗ e := by
      ext y
      rw [h3]
      simp only [ι, Module.End.mul_apply, e2, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, Submodule.subtype_apply,
        e1, smul_smul, Submodule.coe_smul]
      field_simp
      simp
    exact ⟨_, this ▸ D.rop μ h1, this ▸ D.biInvariant_operator μ h1 h2⟩
  choose T hT kT using tot
  have l : ∀ (c : ℂ) A A', T (c • A + A') = c • T A + T A' := fun c A A' =>
    D.uq (hT _) (by simpa [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp] using (hT A).lin (hT A') c)
  have m : ∀ A A', T (A * A') = T A * T A' := fun A A' => D.uq (hT _) (by
    convert (hT A).mul (hT A') using 1
    ext y; simp [ι, e1])
  have z : T 0 = 0 := D.uq (hT _) (by simpa using IsLocalOperatorLift.zero)
  obtain ⟨c, hc'⟩ := tau
    { toFun := fun A => L (T A), map_add' := fun A A' => by simpa using congrArg L (l 1 A A'),
      map_smul' := fun c A => by simpa [z] using congrArg L (l c A 0) } fun A A' => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, m]
      exact hL _ _ _ _ (hT A) (kT A) (hT A') (kT A')
  refine ⟨c, fun a T' h hK => ?_⟩
  have mem : ∀ y, a y ∈ SymplecticTransfer.LB.fx ρ.π K := fun y x hx => LinearMap.congr_fun (hK x hx).1 y
  rw [finiteRankTrace_eq_trace_restrict₂ _ _ mem, ← hc']
  refine congrArg L (D.uq h ?_)
  convert hT (a.restrict fun y _ => mem y) using 1
  ext y; exact (eK a hK y).symm
end UnitaryTraceFormula.LocalOperatorTraces
end
end
section
open scoped Topology Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp)
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
variable {G G1 : Type} [Group G] [TopologicalSpace G] [Group G1] [TopologicalSpace G1] [MeasurableSpace G1] [LG G1]
theorem isFiniteRankMap_sum_and_trace_sum {V ι : Type} [AddCommGroup V] [Module ℂ V] (s : Finset ι) (A : ι → Module.End ℂ V) (h : ∀ i, IsFiniteRankMap (A i)) :
    IsFiniteRankMap (∑ i ∈ s, A i) ∧ finiteRankTrace₃ (∑ i ∈ s, A i) = ∑ i ∈ s, finiteRankTrace₃ (A i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty, IsFiniteRankMap, LinearMap.range_zero]; infer_instance, by simpa using finiteRankTrace_zero⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih.2]
    have := h i; have := ih.1
    exact ⟨Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (A i) ⊔ LinearMap.range (∑ i ∈ s, A i)) (by
      rintro _ ⟨T, rfl⟩; exact Submodule.add_mem_sup ⟨T, rfl⟩ ⟨T, rfl⟩), by simpa using finiteRankTrace_smul_add (A := A i) 1⟩
structure Tw (θ : G →* G) (N : Rp G) (k : Module.End ℂ N.Y) : Prop where
  ct : Continuous θ
  tt : ∀ x, θ (θ x) = x
  kk : k * k = 1
  kπ : ∀ x, k * N.π x = N.π (θ x) * k
variable {j : G1 →* G} {p : G →* G1} {N : Rp G} {ρ : Rp G1} {φ : ρ.Y →ₗ[ℂ] N.Y} {θ : G →* G} {k : Module.End ℂ N.Y}
theorem Tw.conj (w : Tw θ N k) (x) : k * N.π x * k = N.π (θ x) := by rw [w.kπ, mul_assoc, w.kk, mul_one]
theorem Tw.kc (w : Tw θ N k) {x T} (h : Commute (N.π (θ x)) T) : Commute (N.π x) (k * T * k) := by
  have a : N.π x * k = k * N.π (θ x) := by rw [w.kπ, w.tt]
  calc _ = (N.π x * k) * T * k := by simp only [mul_assoc]
    _ = k * (N.π (θ x) * T) * k := by rw [a]; simp only [mul_assoc]
    _ = k * T * (N.π (θ x) * k) := by rw [h.eq]; simp only [mul_assoc]
    _ = _ := by rw [← w.kπ]; simp only [mul_assoc]
def InTwistedBicommutant (p : G →* G1) (θ : G →* G) (K : Subgroup G1) (C : Module.End ℂ N.Y) : Prop :=
  ∀ B, (∀ x, p x ∈ K → p (θ x) ∈ K → Commute (N.π x) B) → Commute C B
variable (D : Lc j p N ρ φ) (μ : Measure G1) [IsTwoSidedHaarMeasure μ] {K : Subgroup G1}
include D
theorem Lc.eps (ho : IsOpen (K : Set G1)) (hc : IsCompact (K : Set G1)) {C : Module.End ℂ N.Y} :
    ((∀ x ∈ K, N.π (j x) * C = C) → opR μ (res j N) (doubleCosetIndicator₄ K 1) * C = (μ.real K : ℂ) • C) ∧
    ((∀ x ∈ K, C * N.π (j x) = C) → C * opR μ (res j N) (doubleCosetIndicator₄ K 1) = (μ.real K : ℂ) • C) :=
  ⟨fun h => LinearMap.ext fun y => opR_dcf_eq_smul_of_fixed (ρ := res j N) D.sm ho hc fun x hx => LinearMap.congr_fun (h x hx) y,
    fun h => LinearMap.ext fun y => dual_ext fun l => by
      simpa using dual_opR_dcf_eq_measureReal_mul (ρ := res j N) (μ := μ) D.sm ho hc (l ∘ₗ C) (y := y) fun x hx =>
        congrArg l (LinearMap.congr_fun (h x hx) y)⟩
variable (w : Tw θ N k) (hp : ∀ a, p (θ (j a)) = 1)
include w hp
theorem Lc.cz {C a T} (hC : InTwistedBicommutant p θ K C) (h : IsLocalOperatorLift j p φ a T) (hK : Kb K a) : Commute C T ∧ Commute C (k * T * k) :=
  ⟨hC _ fun x h1 _ => D.cmK h hK h1, hC _ fun x _ h2 => w.kc (D.cmK h hK h2)⟩
theorem Lc.tt {a a' T T'} (h : IsLocalOperatorLift j p φ a T) (h' : IsLocalOperatorLift j p φ a' T') (hK : Kb K a') : Commute (k * T' * k) T :=
  h.2 _ fun g => (w.kc (D.cmK h' hK (by rw [hp]; exact one_mem _))).symm
theorem Lc.mv2 {C a a' T T'} (hC : InTwistedBicommutant p θ K C) (fC : IsFiniteRankMap C) (h : IsLocalOperatorLift j p φ a T) (h' : IsLocalOperatorLift j p φ a' T') (hK : Kb K a') :
    finiteRankTrace₃ (k * (T * (k * T' * k)) * C) = finiteRankTrace₃ (k * (T * T') * C) := by
  rw [← (D.tt w hp h h' hK).eq]
  have e : k * (k * T' * k * T) * C = T' * (k * T * C) := by
    calc _ = (k * k) * T' * k * T * C := by simp only [mul_assoc]
      _ = _ := by rw [w.kk]; simp only [mul_assoc, one_mul]
  rw [e, ← ftr_mul_comm_of_finiteRank (fC.l _), mul_assoc, (D.cz w hp hC h' hK).1.eq]
  simp only [mul_assoc]
theorem Lc.one (ho : IsOpen (K : Set G1)) (hc : IsCompact (K : Set G1)) {C} (hC : InTwistedBicommutant p θ K C) (fC : IsFiniteRankMap C)
    (hK : ∀ x ∈ K, N.π (j x) * C = C) {a T} (h : IsLocalOperatorLift j p φ a T) (ha : Kb K a) :
    finiteRankTrace₃ (k * T * C) * trR μ ρ (doubleCosetIndicator₄ K 1) = μ.real K * finiteRankTrace₃ (k * C) * finiteRankTrace₃ a := by
  obtain ⟨L, hL⟩ := trF (fC.r k)
  have e : ∀ B, L B = finiteRankTrace₃ (k * B * C) := fun B => by rw [hL, mul_assoc, ftr_mul_comm_of_finiteRank fC]
  obtain ⟨c, hc'⟩ := D.fac μ ho hc L fun a a' T T' h ha h' ha' => by
    rw [e, e, mv w.kk fC (D.cz w hp hC h' ha').2 (T := T), D.mv2 w hp hC fC h h' ha']
  have h1 := hc' _ _ (D.rop μ (doubleCoset_locConstCompact ho hc)) (D.biInvariant_operator μ (doubleCoset_locConstCompact ho hc) subgroupIndicator_biInvariant)
  rw [e, mul_assoc, (D.eps μ ho hc).1 hK, mul_smul_comm, finiteRankTrace_smul_of_isFiniteRankMap (fC.l _)] at h1
  rw [← e, hc' a T h ha, h1, trR]; ring
omit w hp
variable [MeasurableSpace G] [LG G] (ν : Measure G) [IsTwoSidedHaarMeasure ν]
theorem Lc.inTwistedBicommutant_operator {F} (hF : IsLocallyConstantCompactSupport₂ F) (h : ∀ x, F x ≠ 0 → p x ∈ K ∧ p (θ x) ∈ K) : InTwistedBicommutant p θ K (opR ν N F) := fun B hB =>
  LinearMap.ext fun y => dual_ext fun l => by
    have a := isOp (μ := ν) D.gN.1 hF l (B y)
    have b := isOp (μ := ν) D.gN.1 hF (l ∘ₗ B) y
    refine a.trans (Eq.trans ?_ b.symm)
    congr 1; ext x
    by_cases e : F x = 0
    · simp [e]
    · rw [show N.π x (B y) = B (N.π x y) from LinearMap.congr_fun (hB x (h x e).1 (h x e).2).eq y]; rfl
theorem Lc.cv {f : G1 → ℂ} {F F' : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hF : IsLocallyConstantCompactSupport₂ F) (hF' : IsLocallyConstantCompactSupport₂ F')
    (h : ∀ x, F x = ∫ g, f g * F' ((j g)⁻¹ * x) ∂μ) : opR ν N F = opR μ (res j N) f * opR ν N F' :=
  (uniq D.gN.1 hF fun l y => by
  refine (isOp D.sm hf l _).trans ?_
  have e : ∀ g, l ((res j N).π g (opR ν N F' y)) = ∫ x, F' ((j g)⁻¹ * x) * l (N.π x y) ∂ν := fun g => by
    rw [← isOp D.gN.1 (IsLocallyConstantCompactSupport.left hF' (j g)) l y, op_left D.gN.1 hF']; rfl
  simp only [e, h, ← integral_const_mul, ← integral_mul_const, ← mul_assoc]
  refine integral_integral_swap (Continuous.integrable_of_hasCompactSupport ?_ ?_)
  · have := hf.1.continuous
    have := hF'.1.continuous
    have := D.cj
    have := ((orb_lc D.gN.1 y).comp l).continuous
    exact Continuous.mul (by fun_prop) (this.comp continuous_snd)
  · refine HasCompactSupport.intro (hf.2.isCompact.prod ((hf.2.isCompact.image D.cj).mul hF'.2.isCompact)) fun p hp => ?_
    by_contra h
    have h := left_ne_zero_of_mul h
    have a := subset_tsupport _ (left_ne_zero_of_mul h)
    exact hp ⟨a, _, ⟨_, a, rfl⟩, _, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩).symm
omit D in
theorem locallyConstantCompact_indicator_mul {F : G → ℂ} (hF : IsLocallyConstantCompactSupport₂ F) {q : G → G1} (hq : Continuous q) (ho : IsOpen (K : Set G1)) :
    IsLocallyConstantCompactSupport₂ fun x => (if q x ∈ K then 1 else 0) * F x := by
  have : IsLocallyConstant fun y : G1 => if y ∈ K then (1 : ℂ) else 0 :=
    lc_of_right ho fun k hk x => by simp only [K.mul_mem_cancel_right hk]
  exact ⟨(this.comp_continuous hq).mul hF.1, hF.2.mul_left⟩
omit D in
theorem op_sum (hs : SymplecticTransfer.Smooth N.π) {ι : Type} (s : Finset ι) (F : ι → G → ℂ) (h : ∀ i, IsLocallyConstantCompactSupport₂ (F i)) :
    IsLocallyConstantCompactSupport₂ (∑ i ∈ s, F i) ∧ opR ν N (∑ i ∈ s, F i) = ∑ i ∈ s, opR ν N (F i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨isLocallyConstantCompactSupport_zero, by simpa using op_zero hs⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih.2]
    exact ⟨by simpa using IsLocallyConstantCompactSupport.lin (h i) ih.1 1, by simpa using op_lin hs (h i) ih.1 1⟩
include w hp in
theorem Lc.step (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (aN : SymplecticTransfer.Admis N.π) {K0 : Subgroup G1} (hc0 : IsCompact (K0 : Set G1)) (ho : IsOpen (K : Set G1))
    (le : K ≤ K0) {f : G1 → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (fb : BiInv K f) {g F F' : G → ℂ}
    (g1 : ∀ a x, g (j a * x) = g x) (g2 : ∀ a x, g (x * θ (j a)) = g x)
    (e1 : ∀ x, F x = (if p (θ x) ∈ K0 then f (p (θ x) * p x) else 0) * g x)
    (e2 : ∀ x, F' x = (if p x ∈ K ∧ p (θ x) ∈ K then 1 else 0) * g x) (l1 : IsLocallyConstantCompactSupport₂ F) (l2 : IsLocallyConstantCompactSupport₂ F') :
    finiteRankTrace₃ (k * opR ν N F) * trR μ ρ (doubleCosetIndicator₄ K 1) = K.relIndex K0 * trR μ ρ f * finiteRankTrace₃ (k * opR ν N F') := by
  have hc : IsCompact (K : Set G1) := hc0.of_isClosed_subset (K.isClosed_of_isOpen ho) le
  have hs := D.gN.1
  have g1' : ∀ a x, g ((j a)⁻¹ * x) = g x := fun a x => by rw [← map_inv, g1]
  let F1 : G → ℂ := fun x => (if p (θ x) ∈ K then 1 else 0) * F x
  have l3 : IsLocallyConstantCompactSupport₂ F1 := locallyConstantCompact_indicator_mul l1 (D.cp.comp w.ct) ho
  have v := vol_ne (μ := μ) ho hc
  have c1 : opR ν N ((μ.real K : ℂ) • F1 + 0) = opR μ (res j N) f * opR ν N F' := by
    refine D.cv μ ν hf (IsLocallyConstantCompactSupport.lin l3 isLocallyConstantCompactSupport_zero _) l2 fun x => ?_
    simp only [e2, map_mul, map_inv, D.pj, hp, g1', inv_one, one_mul, Pi.add_apply, Pi.smul_apply, F1, e1,
      Pi.zero_apply, add_zero, smul_eq_mul]
    by_cases hx : p (θ x) ∈ K
    · simp only [hx, le hx, if_true, and_true, one_mul, (fb _ hx _).1, ← mul_assoc, integral_mul_const]
      congr 1
      rw [← integral_mul_left_eq_self _ (p x), ← Complex.real_smul, ← integral_indicator_const _ ho.measurableSet]
      congr 1; ext y
      by_cases hy : y ∈ K
      · simp [hy, (fb _ hy _).2]
      · simp [hy]
    · simp [hx]
  rw [op_lin hs l3 isLocallyConstantCompactSupport_zero, op_zero hs, add_zero] at c1
  have f2 := op_fd (μ := ν) lg aN l2
  have f3 := op_fd (μ := ν) lg aN l3
  have h1 := D.one μ w hp ho hc (D.inTwistedBicommutant_operator ν l2 fun x hx => by
    rw [e2] at hx; by_contra n; simp [n] at hx) f2 (fun x hx => by
      rw [← op_left hs l2]; congr 1; ext y
      simp only [e2, map_mul, map_inv, D.pj, hp, g1', inv_one, one_mul, K.mul_mem_cancel_left (K.inv_mem hx)])
    (D.rop μ hf) (D.biInvariant_operator μ hf fb)
  rw [mul_assoc, ← c1, mul_smul_comm, finiteRankTrace_smul_of_isFiniteRankMap (IsFiniteRankMap.l f3 _), mul_assoc, mul_assoc] at h1
  have h2 := mul_left_cancel₀ v h1
  have : CompactSpace K0 := isCompact_iff_compactSpace.1 hc0
  have : Finite (K0 ⧸ K.subgroupOf K0) := Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
  have := Fintype.ofFinite (K0 ⧸ K.subgroupOf K0)
  let Fc : K0 ⧸ K.subgroupOf K0 → G → ℂ := fun c x => F1 ((j c.out)⁻¹ * x * (θ (j c.out)⁻¹)⁻¹)
  have lc : ∀ c, IsLocallyConstantCompactSupport₂ (Fc c) := fun c => IsLocallyConstantCompactSupport.left (IsLocallyConstantCompactSupport.right l3 _) _
  have s1 : F = ∑ c, Fc c := by
    ext x
    simp only [Finset.sum_apply, Fc, F1, e1, map_mul, map_inv, inv_inv, w.tt, D.pj, hp, inv_one, one_mul, mul_one, g2, mul_assoc,
      g1', mul_inv_cancel_left]
    by_cases hx : p (θ x) ∈ K0
    · rw [Finset.sum_eq_single (QuotientGroup.mk (⟨_, hx⟩ : K0)⁻¹)]
      · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf K0) (⟨_, hx⟩ : K0)⁻¹
        have : p (θ x) * ((QuotientGroup.mk (⟨_, hx⟩ : K0)⁻¹ : K0 ⧸ K.subgroupOf K0).out : G1) ∈ K := by
          rw [hh]; simpa using Subgroup.mem_subgroupOf.1 h.2
        simp [this, le this, hx]
      · intro c _ hc
        rw [if_neg, zero_mul]
        intro m
        refine hc ?_
        rw [← c.out_eq, eq_comm]
        exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using m)
      · simp
    · rw [if_neg hx, zero_mul]
      exact (Finset.sum_eq_zero fun c _ => by simp [K0.mul_mem_cancel_right c.out.2, hx]).symm
  have s2 : ∀ c, finiteRankTrace₃ (k * opR ν N (Fc c)) = finiteRankTrace₃ (k * opR ν N F1) := fun c => by
    rw [show Fc c = fun x => (fun y => F1 (y * (θ (j c.out)⁻¹)⁻¹)) ((j c.out)⁻¹ * x) from rfl, op_left hs (IsLocallyConstantCompactSupport.right l3 _),
      op_right hs l3, ← mul_assoc, w.kπ, mul_assoc, ← ftr_mul_comm_of_finiteRank (IsFiniteRankMap.l (IsFiniteRankMap.r f3 _) _), mul_assoc, mul_assoc, ← map_mul,
      ← map_mul, inv_mul_cancel, map_one, map_one, mul_one]
  rw [s1, (op_sum ν hs _ _ lc).2, Finset.mul_sum, (isFiniteRankMap_sum_and_trace_sum _ _ fun c => IsFiniteRankMap.l (op_fd lg aN (lc c)) k).2]
  simp only [s2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  rw [mul_assoc, h2, trR]; ring
end UnitaryTraceFormula.LocalOperatorTraces
end
end
section
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
open MatrixAlgebraLatticeDatum OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def th : SimpleTraceFormula.GF E (n + 1) →* SimpleTraceFormula.GF E (n + 1) where
  toFun x := (star x)⁻¹
  map_one' := by simp
  map_mul' x y := by simp
theorem th_th (x : SimpleTraceFormula.GF E (n + 1)) : th (th x) = x := by simp [th]
theorem component_involution {w u : Pl E} (h : cP w = u) (x : SimpleTraceFormula.GF E (n + 1)) : cp u (th x) = ConjugateTransposeInverse h (cp w x) := by
  show cp u (star x)⁻¹ = _
  rw [map_inv, localComponent_star h, inv_inv]
theorem cc (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem th_cont : Continuous (th : SimpleTraceFormula.GF E (n + 1) → _) := by
  have : (th : SimpleTraceFormula.GF E (n + 1) → _) = fun x => (e0 E (n + 1) (star ((e0 E (n + 1)).symm x)))⁻¹ := funext fun x => by
    rw [e0_star]; simp [th]
  rw [this]
  exact ((e0 E (n + 1)).continuous.comp (LocB.continuous_star_finiteAdelicUnits.comp (e0 E (n + 1)).symm.continuous)).inv
theorem th_loc {w : Pl E} {x y : SimpleTraceFormula.GF E (n + 1)} (h : cp (cP w) x = cp (cP w) y) : cp w (th x) = cp w (th y) := by
  rw [component_involution (cc w), component_involution (cc w), h]
theorem th_K {w : Pl E} {x : SimpleTraceFormula.GF E (n + 1)} (h : cp (cP w) x ∈ Kw _ _) : cp w (th x) ∈ Kw w _ := by
  rw [component_involution (cc w)]; exact conjugateTransposeInverse_mem_maximalCompact _ h
theorem th_K' {w : Pl E} {x : SimpleTraceFormula.GF E (n + 1)} (h : cp (cP w) (th x) ∈ Kw _ _) : cp w x ∈ Kw w _ := by
  rw [← th_th x]; exact th_K h
theorem component_involution_placeInclusion {w u : Pl E} (h : cP u ≠ w) (a) : cp u (th (finiteAdelicPlaceInclusion (n := n) w a)) = 1 := by
  rw [component_involution (cc u), cp_iw_eq_one_of_ne w h, map_one]
variable (W : UnitaryTraceComparison.Half E)
theorem W_ne {w} (h : w ∈ W.W) : cP w ≠ w := (W.spec w).2 (Or.inl h)
theorem W_c {w} (h : w ∈ W.W) : cP w ∉ W.W := W.disj w h
variable (m : Pl E → ℕ)
def TwistedLevelSubgroup : Subgroup (SimpleTraceFormula.GF E (n + 1)) := (⨅ u, (Kw u _).comap (cp u)) ⊓
  ⨅ w ∈ W.W, (PrincipalCongruenceSubgroup₆ w _ (m w)).comap (cp w) ⊓ (PrincipalCongruenceSubgroup₆ w _ (m w)).comap ((cp w).comp th)
theorem mem_levelSubgroup_iff₃ {x : SimpleTraceFormula.GF E (n + 1)} : x ∈ TwistedLevelSubgroup W m ↔ (∀ u, cp u x ∈ Kw u _) ∧
    ∀ w ∈ W.W, cp w x ∈ PrincipalCongruenceSubgroup₆ w _ (m w) ∧ cp w (th x) ∈ PrincipalCongruenceSubgroup₆ w _ (m w) := by simp [TwistedLevelSubgroup]
theorem th_mem_JJ {x : SimpleTraceFormula.GF E (n + 1)} (h : x ∈ TwistedLevelSubgroup W m) : th x ∈ TwistedLevelSubgroup W m := by
  rw [mem_levelSubgroup_iff₃] at h ⊢
  exact ⟨fun u => th_K (h.1 _), fun w hw => ⟨(h.2 w hw).2, by rw [th_th]; exact (h.2 w hw).1⟩⟩
variable (S : Finset (Pl E)) (f : ∀ w : Pl E, GLv (Fin (n + 1)) w → ℂ)
def fac (U : Finset (Pl E)) (w : Pl E) (x : SimpleTraceFormula.GF E (n + 1)) : ℂ :=
  if w ∈ U then (if cp w x ∈ PrincipalCongruenceSubgroup₆ w _ (m w) ∧ cp w (th x) ∈ PrincipalCongruenceSubgroup₆ w _ (m w) then 1 else 0)
  else if cp w (th x) ∈ Kw w _ then f w (cp w (th x) * cp w x) else 0
def ind (x : SimpleTraceFormula.GF E (n + 1)) : ℂ := if ∀ u, u ∉ S → cP u ∉ S → cp u x ∈ Kw u _ then 1 else 0
def IndicatorFactorProduct (U : Finset (Pl E)) (x : SimpleTraceFormula.GF E (n + 1)) : ℂ := ind S x * ∏ w ∈ S, fac m f U w x
theorem principalCongruenceSubgroup_le_maximalCompact₃ (hO : LocalOrbitalIntegralBasics) (w : Pl E) (N k : ℕ) : PrincipalCongruenceSubgroup₆ w N k ≤ Kw w N := fun g hg => (((hO E w N).2.2.2.2.2.1 k).2.2.1 g |>.1 hg).1
theorem isOpen_principalCongruenceSubgroup₄ (hO : LocalOrbitalIntegralBasics) (w : Pl E) (N k : ℕ) : IsOpen (PrincipalCongruenceSubgroup₆ w N k : Set (GLv (Fin N) w)) := ((hO E w N).2.2.2.2.2.1 k).1
theorem antitone_Km (hO : LocalOrbitalIntegralBasics) (w : Pl E) (N : ℕ) : Antitone (PrincipalCongruenceSubgroup₆ w N) :=
  antitone_nat_of_succ_le fun k => ((hO E w N).2.2.2.2.2.1 k).2.1
theorem lc_ind {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {K : Subgroup G} (ho : IsOpen (K : Set G)) :
    IsLocallyConstant fun y : G => if y ∈ K then (1 : ℂ) else 0 :=
  lc_of_right ho fun k hk x => by simp only [K.mul_mem_cancel_right hk]
variable (hS : SimpleTraceFormula.Soft E (n + 1)) (hO : LocalOrbitalIntegralBasics)
include hS
theorem isOpen_adelicMaximalCompact : IsOpen {x : SimpleTraceFormula.GF E (n + 1) | ∀ u, cp u x ∈ Kw u _} := by
  have c : Continuous fun x : SimpleTraceFormula.GF E (n + 1) => (⟨x, by simp [FiniteAdelicGLAwayFrom₂]⟩ : FiniteAdelicGLAwayFrom₂ (n + 1) (∅ : Finset (Pl E))) :=
    continuous_id.subtype_mk _
  have := ((hS.one_locConstCompact ∅).1.comp_continuous c) {1}
  convert this using 1
  ext x
  simp [SimpleTraceFormula.one]
theorem ind_lc : IsLocallyConstant (ind (n := n) S) := by
  have := hS.lgF
  let B : Subgroup (SimpleTraceFormula.GF E (n + 1)) := ⨅ u, ⨅ (_ : u ∉ S), ⨅ (_ : cP u ∉ S), (Kw u _).comap (cp u)
  have ho : IsOpen (B : Set (SimpleTraceFormula.GF E (n + 1))) := Subgroup.isOpen_of_mem_nhds B (g := 1)
    (mem_of_superset ((isOpen_adelicMaximalCompact hS).mem_nhds fun u => by simp) fun x hx => by simpa [B] using fun u _ _ => hx u)
  convert lc_ind ho using 2
  simp [ind, B]
include hO
set_option synthInstance.maxHeartbeats 200000 in
theorem lcc_Ph_of_forall_lcc (hf : ∀ w, IsLocallyConstantCompactSupport₂ (f w)) (U) : IsLocallyConstantCompactSupport₂ (IndicatorFactorProduct m S f U) := by
  have := hS.lgF
  have := hS.hasCompactOpenSubgroupBasis_local
  refine ⟨(ind_lc S hS).mul ?_, ?_⟩
  · have : ∀ w, IsLocallyConstant (fac m f U w) := fun w => by
      have c1 := hS.continuousLocalComponent w
      have c2 := c1.comp th_cont
      by_cases h : w ∈ U
      · convert ((lc_ind (isOpen_principalCongruenceSubgroup₄ hO w _ (m w))).comp_continuous c1).mul ((lc_ind (isOpen_principalCongruenceSubgroup₄ hO w _ (m w))).comp_continuous c2) using 1
        ext x; simp [fac, h, ite_and]; split_ifs <;> rfl
      · convert ((lc_ind (hO E w _).2.1).comp_continuous c2).mul ((hf w).1.comp_continuous (c2.mul c1)) using 1
        ext x; simp [fac, h]
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact IsLocallyConstant.const (1 : ℂ)
    | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (this i).mul ih
  · have hR : R1Space (SimpleTraceFormula.GF E (n + 1)) := by
      first
        | exact @instR1Space _ _ (IsTopologicalGroup.regularSpace _)
        | infer_instance
    refine HasCompactSupport.intro (hS.cptS S (fun u => if u ∈ S then (Kw u (n + 1) : Set _) ∪ (Kw u (n + 1) : Set _) * tsupport (f u)
      else Kw u (n + 1)) (fun u => ?_) fun u hu => by simp [hu]) fun x hx => ?_
    · have := (hO E u (n + 1)).2.2.1
      split_ifs
      exacts [this.union (this.mul (hf u).2.isCompact), this]
    by_contra h
    have h1 : ∀ u, u ∉ S → cP u ∉ S → cp u x ∈ Kw u _ := by
      by_contra c; simp only [IndicatorFactorProduct, ind, if_neg c, zero_mul] at h; exact h trivial
    have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h)
    have h3 : ∀ u ∈ S, cp u (th x) ∈ Kw u _ := fun u hu => by
      have := h2 u hu
      unfold fac at this
      split_ifs at this with a b c
      exacts [principalCongruenceSubgroup_le_maximalCompact₃ hO _ _ _ b.2, (this rfl).elim, c, (this rfl).elim]
    refine hx fun u => ?_
    by_cases hu : u ∈ S
    · have := h2 u hu
      unfold fac at this
      rw [if_pos hu]
      split_ifs at this with a b c
      exacts [Or.inl (principalCongruenceSubgroup_le_maximalCompact₃ hO _ _ _ b.1), (this rfl).elim,
        Or.inr ⟨_, inv_mem c, _, subset_tsupport _ this, by simp⟩, (this rfl).elim]
    · rw [if_neg hu]
      by_cases hc : cP u ∈ S
      exacts [th_K' (h3 _ hc), h1 u hu hc]
variable (hW : ∀ w ∈ S, w ∈ W.W)
include hW
theorem Ph_self_eq_dcf_JJ (hm : ∀ w ∈ W.W, w ∉ S → m w = 0) : IndicatorFactorProduct m S f S = doubleCosetIndicator₄ (TwistedLevelSubgroup W m) 1 := by
  ext x
  have := hS.lgF
  rw [doubleCosetFun_one_eq_indicator, Set.indicator_apply, IndicatorFactorProduct, Finset.prod_congr rfl fun w hw => show fac m f S w x = _ from if_pos hw]
  simp only [SetLike.mem_coe, mem_levelSubgroup_iff₃, ind, Finset.prod_ite_zero, Finset.prod_const_one, Pi.one_apply, mul_ite, mul_one, mul_zero,
    ← ite_and]
  refine if_congr ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ⟨fun w hw => b w (hW w hw), fun u _ _ => a u⟩⟩ rfl rfl
  have k : ∀ u, cp u x ∈ Kw u _ := fun u => by
    by_cases hu : u ∈ S
    · exact principalCongruenceSubgroup_le_maximalCompact₃ hO _ _ _ (a u hu).1
    by_cases hc : cP u ∈ S
    exacts [th_K' (principalCongruenceSubgroup_le_maximalCompact₃ hO _ _ _ (a _ hc).2), b u hu hc]
  refine ⟨k, fun w hw => ?_⟩
  by_cases h : w ∈ S
  · exact a w h
  · rw [hm w hw h, (hO E w _).2.2.2.2.1]; exact ⟨k w, th_K (k _)⟩
omit hO in
theorem Ph_empty_eq_fH (τ : ProductTestFunction₅ E (n + 1)) (h1 : ∀ w ∈ W.W, w ∉ S → τ.f w = UnitaryTraceFormula.one w _) : IndicatorFactorProduct m S τ.f ∅ = fH W τ := by
  ext x
  have e : ∀ w, cp w (twistedNorm₂ x) = cp w (th x) * cp w x := fun w => map_mul _ _ _
  simp only [IndicatorFactorProduct, fac, Finset.notMem_empty, if_false, ind, Finset.prod_ite_zero, fH, e]
  by_cases a : ∀ w ∉ W.W, cp w x ∈ Kw w _
  · have a' : ∀ w ∈ W.W, cp w (th x) ∈ Kw w _ := fun w hw => th_K (a _ (W_c W hw))
    rw [if_pos a, if_pos fun w hw => a' w (hW w hw)]
    split_ifs with b
    · rw [one_mul, eq_comm]
      refine finprod_mem_eq_prod_of_inter_mulSupport_eq _ (Set.ext fun w => ⟨fun ⟨c, d⟩ => ⟨?_, d⟩, fun ⟨c, d⟩ => ⟨hW w c, d⟩⟩)
      by_contra n
      exact d (by simp only [h1 w c n, UnitaryTraceFormula.one]; exact if_pos (mul_mem (a' w c) (b w n fun z => W_c W c (hW _ z))))
    · push Not at b
      obtain ⟨u, u1, u2, u3⟩ := b
      have uW : u ∈ W.W := by_contra fun z => u3 (a u z)
      rw [zero_mul, finprod_mem_def, eq_comm]
      refine finprod_eq_zero _ u ?_ ?_
      · rw [Set.mulIndicator_of_mem uW, h1 u uW u1, UnitaryTraceFormula.one, if_neg]
        rwa [(Kw u _).mul_mem_cancel_left (a' u uW)]
      · have : ∀ᶠ w in cofinite, Set.mulIndicator W.W (fun w => τ.f w (cp w (th x) * cp w x)) w = 1 := by
          filter_upwards [τ.ae, hS.ae x, hS.ae (th x)] with w b1 b2 b3
          exact Set.mulIndicator_apply_eq_one.2 fun _ => by rw [b1, UnitaryTraceFormula.one, if_pos (mul_mem b3 b2)]
        exact this
  · rw [if_neg a]
    split_ifs with b c
    · refine (a fun u hu => ?_).elim
      by_cases hc : cP u ∈ S
      exacts [th_K' (c _ hc), b u (fun z => hu (hW _ z)) hc]
    all_goals simp
end UnitaryTraceFormula.LocalOperatorTraces
end
end
section
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
open MatrixAlgebraLatticeDatum OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev mu (w : Pl E) (N : ℕ) : Measure (GLv (Fin N) w) := SymplecticTransfer.normalizedHaar _ (Kw w N)
instance bsI {w : Pl E} {N : ℕ} : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
instance lgI {w : Pl E} {N : ℕ} : SimpleTraceFormula.LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
theorem mu_spec {w : Pl E} {N : ℕ} : (mu w N).IsHaarMeasure ∧ mu w N (Kw w N) = 1 :=
  SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩
instance uhI {w : Pl E} {N : ℕ} : SimpleTraceFormula.IsTwoSidedHaarMeasure (mu w N) := haveI := (mu_spec (w := w) (N := N)).1; SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear _
structure Dat (N : Rp (SimpleTraceFormula.GF E (n + 1))) (k : Module.End ℂ N.Y) (ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w))
    (φ : ∀ w, (ρ w).Y →ₗ[ℂ] N.Y) : Prop where
  hS : SimpleTraceFormula.Soft E (n + 1)
  hO : LocalOrbitalIntegralBasics
  ad : SymplecticTransfer.Admis N.π
  gd : N.Good
  tw : Tw th N k
  lc : ∀ w, Lc (finiteAdelicPlaceInclusion w) (cp w) N (ρ w) (φ w)
variable {N : Rp (SimpleTraceFormula.GF E (n + 1))} {k : Module.End ℂ N.Y} {ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)}
  {φ : ∀ w, (ρ w).Y →ₗ[ℂ] N.Y} (W : UnitaryTraceComparison.Half E) (m : Pl E → ℕ) (S : Finset (Pl E)) (f : ∀ w : Pl E, GLv (Fin (n + 1)) w → ℂ)
theorem rest_eq (hW : ∀ w ∈ S, w ∈ W.W) (U) {w} (hw : w ∈ S) {x y : SimpleTraceFormula.GF E (n + 1)} (h : ∀ u, u ≠ w → u ≠ cP w → cp u x = cp u y) :
    ind S x * ∏ u ∈ S.erase w, fac m f U u x = ind S y * ∏ u ∈ S.erase w, fac m f U u y := by
  congr 1
  · refine if_congr (forall_congr' fun u => forall_congr' fun a => forall_congr' fun b => ?_) rfl rfl
    rw [h u (fun e => a (e ▸ hw)) fun e => b (by rw [e, cc]; exact hw)]
  · refine Finset.prod_congr rfl fun u hu => ?_
    obtain ⟨a, b⟩ := Finset.mem_erase.1 hu
    have e1 := h u a fun e => W_c W (hW w hw) (e ▸ hW u b)
    have e2 := th_loc (h (cP u) (fun e => W_c W (hW u b) (e ▸ hW w hw)) fun e => a (by rw [← cc u, e, cc]))
    simp only [fac, e1, e2]
variable [LG (SimpleTraceFormula.GF E (n + 1))] (ν : Measure (SimpleTraceFormula.GF E (n + 1))) [IsTwoSidedHaarMeasure ν] (D : Dat N k ρ φ)
def tm (ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)) (w : Pl E) : ℂ := trK (ρ w) fun g => if g ∈ PrincipalCongruenceSubgroup₆ w _ (m w) then 1 else 0
theorem levelTrace_eq (w : Pl E) : tm m ρ w = trR (mu w _) (ρ w) (doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w _ (m w)) 1) := by
  unfold tm trK; congr 1; ext g; rw [doubleCosetFun_one_eq_indicator, Set.indicator_apply]; rfl
def ix (n : ℕ) (w : Pl E) : ℂ := (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)).relIndex (Kw w _)
include D
theorem ftr_opR_Ph_empty_mul_prod_eq (hW : ∀ w ∈ S, w ∈ W.W) (hf : ∀ w, IsLocallyConstantCompactSupport₂ (f w)) (hb : ∀ w ∈ S, BiInv (PrincipalCongruenceSubgroup₆ w _ (m w)) (f w)) (U : Finset (Pl E)) (hU : U ⊆ S) :
    finiteRankTrace₃ (k * opR ν N (IndicatorFactorProduct m S f ∅)) * ∏ w ∈ U, tm m ρ w =
      (∏ w ∈ U, ix m n w * trK (ρ w) (f w)) * finiteRankTrace₃ (k * opR ν N (IndicatorFactorProduct m S f U)) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert w U hw ih =>
    have wS : w ∈ S := hU (Finset.mem_insert_self _ _)
    have ne := W_ne W (hW w wS)
    have st := (D.lc w).step (mu w _) D.tw (component_involution_placeInclusion ne) ν D.hS.tdF D.ad (D.hO E w _).2.2.1 (isOpen_principalCongruenceSubgroup₄ D.hO w _ (m w))
      (principalCongruenceSubgroup_le_maximalCompact₃ D.hO w _ _) (hf w) (hb w wS) (g := fun x => ind S x * ∏ u ∈ S.erase w, fac m f U u x)
      (F := IndicatorFactorProduct m S f U) (F' := IndicatorFactorProduct m S f (insert w U))
      (fun a x => rest_eq W m S f hW U wS fun u h _ => by rw [map_mul, cp_iw_eq_one_of_ne w h, one_mul])
      (fun a x => rest_eq W m S f hW U wS fun u _ h => by
        rw [map_mul, component_involution_placeInclusion (fun e => h (by rw [← e, cc])), mul_one])
      (fun x => by rw [IndicatorFactorProduct, ← Finset.mul_prod_erase S _ wS, mul_left_comm, fac, if_neg hw])
      (fun x => by
        rw [IndicatorFactorProduct, ← Finset.mul_prod_erase S _ wS, mul_left_comm, fac, if_pos (Finset.mem_insert_self _ _)]
        congr 2
        exact Finset.prod_congr rfl fun u hu => by simp only [fac, Finset.mem_insert, (Finset.mem_erase.1 hu).1, false_or])
      (lcc_Ph_of_forall_lcc m S f D.hS D.hO hf _) (lcc_Ph_of_forall_lcc m S f D.hS D.hO hf _)
    rw [← levelTrace_eq] at st
    rw [Finset.prod_insert hw, Finset.prod_insert hw, mul_left_comm, ih ((Finset.subset_insert _ _).trans hU)]
    simp only [ix, trK] at st ⊢
    linear_combination (∏ w ∈ U, ((PrincipalCongruenceSubgroup₆ w (n + 1) (m w)).relIndex (Kw w _) : ℂ) * trR (SymplecticTransfer.normalizedHaar _ (Kw w (n + 1))) (ρ w) (f w)) * st
theorem ftr_opR_fH_mul_prod_eq (hW : ∀ w ∈ S, w ∈ W.W) (τ : ProductTestFunction₅ E (n + 1)) (h1 : ∀ w ∈ W.W, w ∉ S → τ.f w = UnitaryTraceFormula.one w _)
    (hm : ∀ w ∈ W.W, w ∉ S → m w = 0) (hb : ∀ w ∈ S, BiInv (PrincipalCongruenceSubgroup₆ w _ (m w)) (τ.f w)) :
    finiteRankTrace₃ (k * opR ν N (fH W τ)) * ∏ w ∈ S, tm m ρ w =
      (∏ w ∈ S, ix m n w) * (∏ w ∈ S, trK (ρ w) (τ.f w)) * finiteRankTrace₃ (k * opR ν N (doubleCosetIndicator₄ (TwistedLevelSubgroup W m) 1)) := by
  rw [← Ph_empty_eq_fH W m S D.hS hW τ h1, ← Ph_self_eq_dcf_JJ W m S τ.f D.hS D.hO hW hm, ← Finset.prod_mul_distrib]
  exact ftr_opR_Ph_empty_mul_prod_eq W m S τ.f ν D hW (fun w => (τ.cj w).1) hb S subset_rfl
theorem congruenceIndex_ne_zero (w) : ix m n w ≠ 0 := by
  have : CompactSpace (Kw w (n + 1)) := isCompact_iff_compactSpace.1 (D.hO E w _).2.2.1
  have : Finite (Kw w (n + 1) ⧸ (PrincipalCongruenceSubgroup₆ w _ (m w)).subgroupOf (Kw w (n + 1))) :=
    Subgroup.quotient_finite_of_isOpen _ ((isOpen_principalCongruenceSubgroup₄ D.hO w _ _).preimage continuous_subtype_val)
  exact Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
omit D in
theorem exS {P : Pl E → Prop} (h : ∀ᶠ w in cofinite, P w) : ∃ S : Finset (Pl E), (∀ w ∈ S, w ∈ W.W) ∧ ∀ w ∈ W.W, w ∉ S → P w :=
  ⟨(Set.Finite.toFinset h).filter (· ∈ W.W), fun w hw => (Finset.mem_filter.1 hw).2, fun w hw n => by_contra fun c =>
    n (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset h).2 c, hw⟩)⟩
theorem isOpen_JJ_of_eventually_eq_zero (hm : ∀ᶠ w in cofinite, m w = 0) : IsOpen (TwistedLevelSubgroup (n := n) W m : Set (SimpleTraceFormula.GF E (n + 1))) ∧ IsCompact (TwistedLevelSubgroup (n := n) W m : Set (SimpleTraceFormula.GF E (n + 1))) := by
  obtain ⟨S, s1, s2⟩ := exS W hm
  have l := lcc_Ph_of_forall_lcc m S (fun w => UnitaryTraceFormula.one w _) D.hS D.hO (fun w => (D.hO E w _).2.2.2.1.1) S
  rw [Ph_self_eq_dcf_JJ W m S _ D.hS D.hO s1 s2] at l
  have e : (TwistedLevelSubgroup (n := n) W m : Set (SimpleTraceFormula.GF E (n + 1))) = doubleCosetIndicator₄ (TwistedLevelSubgroup W m) 1 ⁻¹' {1} := by
    ext x; simp [doubleCosetFun_one_eq_indicator, Set.indicator_apply]
  have o : IsOpen (TwistedLevelSubgroup (n := n) W m : Set (SimpleTraceFormula.GF E (n + 1))) := e ▸ l.1 _
  refine ⟨o, l.2.isCompact.of_isClosed_subset ((TwistedLevelSubgroup W m).isClosed_of_isOpen o) fun x hx => subset_tsupport _ ?_⟩
  simp [doubleCosetFun_one_eq_indicator, hx]
theorem lcc_fH (τ : ProductTestFunction₅ E (n + 1)) : IsLocallyConstantCompactSupport₂ (fH W τ) := by
  obtain ⟨S, s1, s2⟩ := exS W τ.ae
  rw [← Ph_empty_eq_fH W 0 S D.hS s1 τ s2]
  exact lcc_Ph_of_forall_lcc _ S _ D.hS D.hO (fun w => (τ.cj w).1) _
theorem opR_fH_eq_zero_of_not_spherical {u} (hu : cP u = u) (h : ¬ (ρ u).Sph) (τ : ProductTestFunction₅ E (n + 1)) : opR ν N (fH W τ) = 0 := by
  have ho := (D.hO E u (n + 1)).2.1
  have hc := (D.hO E u (n + 1)).2.2.1
  have uW : u ∉ W.W := fun z => W_ne W z hu
  have z : opR (mu u _) (ρ u) (doubleCosetIndicator₄ (Kw u _) 1) = 0 := LinearMap.ext fun y => by_contra fun c =>
    h ⟨_, c, op_mem (D.lc u).gρ.1 (doubleCoset_locConstCompact ho hc) subgroupIndicator_biInvariant y⟩
  have e := (D.lc u).uq (z ▸ (D.lc u).rop (mu u _) (doubleCoset_locConstCompact ho hc)) IsLocalOperatorLift.zero
  have := ((D.lc u).eps (mu u _) ho hc (C := opR ν N (fH W τ))).1 fun x hx => by
    rw [← op_left D.gd.1 (lcc_fH W D τ)]; congr 1; ext y
    have a : ∀ w, w ≠ u → cp w ((finiteAdelicPlaceInclusion u x)⁻¹ * y) = cp w y := fun w h => by rw [map_mul, map_inv, cp_iw_eq_one_of_ne u h, inv_one, one_mul]
    have e : ∀ (w : Pl E) (z : SimpleTraceFormula.GF E (n + 1)), cp w (twistedNorm₂ z) = cp w (th z) * cp w z := fun w z => map_mul _ _ _
    refine if_congr (forall_congr' fun w => forall_congr' fun _ => ?_) (finprod_mem_congr rfl fun w hw => ?_) rfl
    · by_cases e : w = u
      · subst e; rw [map_mul, map_inv, cp_iw_self, (Kw w _).mul_mem_cancel_left (inv_mem hx)]
      · rw [a w e]
    · rw [e, e, a w fun e => uW (e ▸ hw), th_loc (a (cP w) fun e => uW (by rw [← hu, ← e, cc]; exact hw))]
  rw [e, zero_mul] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (vol_ne ho hc)
end UnitaryTraceFormula.LocalOperatorTraces
end
end
section
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
open MatrixAlgebraLatticeDatum OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {N : Rp (SimpleTraceFormula.GF E (n + 1))} {k : Module.End ℂ N.Y} {ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)}
  {φ : ∀ w, (ρ w).Y →ₗ[ℂ] N.Y} (W : UnitaryTraceComparison.Half E) (m : Pl E → ℕ)
theorem th_loc' {w u : Pl E} (e : cP u = w) {x y : SimpleTraceFormula.GF E (n + 1)} (h : cp u x = cp u y) : cp w (th x) = cp w (th y) := by
  rw [component_involution e, component_involution e, h]
theorem iw_mem_JJ {w} (hw : cP w ∉ W.W) {a} (h1 : a ∈ Kw w (n + 1)) (h2 : w ∈ W.W → a ∈ PrincipalCongruenceSubgroup₆ w _ (m w)) : finiteAdelicPlaceInclusion w a ∈ TwistedLevelSubgroup W m := by
  refine (mem_levelSubgroup_iff₃ W m).2 ⟨fun u => ?_, fun u hu => ⟨?_, ?_⟩⟩
  · by_cases e : u = w
    · subst e; rwa [cp_iw_self]
    · rw [cp_iw_eq_one_of_ne w e]; exact one_mem _
  · by_cases e : u = w
    · subst e; rw [cp_iw_self]; exact h2 hu
    · rw [cp_iw_eq_one_of_ne w e]; exact one_mem _
  · rw [component_involution_placeInclusion fun e => hw (by rw [← e, cc]; exact hu)]; exact one_mem _
variable [LG (SimpleTraceFormula.GF E (n + 1))] (ν : Measure (SimpleTraceFormula.GF E (n + 1))) [IsTwoSidedHaarMeasure ν] (D : Dat N k ρ φ) (hm : ∀ᶠ w in cofinite, m w = 0)
abbrev eJ (N : Rp (SimpleTraceFormula.GF E (n + 1))) : Module.End ℂ N.Y := opR ν N (doubleCosetIndicator₄ (TwistedLevelSubgroup W m) 1)
include D hm
theorem lcc_dcf_JJ : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ (TwistedLevelSubgroup (n := n) W m) 1) := doubleCoset_locConstCompact (isOpen_JJ_of_eventually_eq_zero W m D hm).1 (isOpen_JJ_of_eventually_eq_zero W m D hm).2
theorem action_mul_eJ_eq_of_mem_JJ {x} (hx : x ∈ TwistedLevelSubgroup W m) : N.π x * eJ W m ν N = eJ W m ν N ∧ eJ W m ν N * N.π x = eJ W m ν N :=
  ⟨LinearMap.ext fun y => (op_fix D.gd.1 (lcc_dcf_JJ W m D hm) subgroupIndicator_biInvariant hx y).1, LinearMap.ext fun y => (op_fix D.gd.1 (lcc_dcf_JJ W m D hm) subgroupIndicator_biInvariant hx y).2⟩
theorem mul_eJ_mul_eq_eJ : k * eJ W m ν N * k = eJ W m ν N := by
  obtain ⟨ho, hc⟩ := isOpen_JJ_of_eventually_eq_zero W m D hm
  have w := D.tw
  have a : ∀ x, N.π x * k = k * N.π (th x) := fun x => by rw [w.kπ, w.tt]
  refine smul_right_injective _ (vol_ne (μ := ν) ho hc) (Eq.trans (b := k * eJ W m ν N * k * eJ W m ν N) ?_ ?_)
  · refine LinearMap.ext fun y => LocalHarmonicAnalysis.GelfandKazhdan.dual_ext fun l => Eq.symm ?_
    simpa using dual_opR_dcf_eq_measureReal_mul (μ := ν) D.gd.1 ho hc (l ∘ₗ (k * eJ W m ν N * k)) (y := y) fun x hx => congrArg l (by
      rw [← Module.End.mul_apply, mul_assoc, w.kπ, ← mul_assoc, mul_assoc k, (action_mul_eJ_eq_of_mem_JJ W m ν D hm (th_mem_JJ W m hx)).2])
  · ext y
    have : eJ W m ν N (k (eJ W m ν N y)) = _ := opR_dcf_eq_smul_of_fixed D.gd.1 ho hc fun x hx => by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, a, mul_assoc, (action_mul_eJ_eq_of_mem_JJ W m ν D hm (th_mem_JJ W m hx)).1]; rfl
    simp only [Module.End.mul_apply, this, map_smul, LinearMap.smul_apply]
    rw [← Module.End.mul_apply k k, w.kk]; rfl
theorem commute_eJ : Commute k (eJ W m ν N) := by
  have := congrArg (· * k) (mul_eJ_mul_eq_eJ W m ν D hm)
  simp only [mul_assoc, D.tw.kk, mul_one] at this
  exact this
theorem auxiliary_local_property {w} (hw : w ∈ W.W) (ht : tm m ρ w ≠ 0) {g} (g1 : cp w g = 1) (g2 : cp w (th g) = 1) (x x')
    (h : finiteRankTrace₃ (k * (eJ W m ν N * N.π g * eJ W m ν N)) = 0) :
    finiteRankTrace₃ (k * (eJ W m ν N * N.π (finiteAdelicPlaceInclusion w x * (th (finiteAdelicPlaceInclusion w x') * g)) * eJ W m ν N)) = 0 := by
  have L := D.lc w
  have t := D.tw
  have hp := component_involution_placeInclusion (n := n) (W_ne W hw)
  have ho := isOpen_principalCongruenceSubgroup₄ D.hO w (n + 1) (m w)
  have hc : IsCompact (PrincipalCongruenceSubgroup₆ w (n + 1) (m w) : Set (GLv (Fin (n + 1)) w)) :=
    (D.hO E w _).2.2.1.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) (principalCongruenceSubgroup_le_maximalCompact₃ D.hO w _ _)
  have iJ := fun a (ha : a ∈ PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) => action_mul_eJ_eq_of_mem_JJ W m ν D hm (iw_mem_JJ W m (W_c W hw) (principalCongruenceSubgroup_le_maximalCompact₃ D.hO _ _ _ ha) fun _ => ha)
  have r0 := L.rop (mu w _) (doubleCoset_locConstCompact ho hc)
  have k0 := L.biInvariant_operator (mu w _) (doubleCoset_locConstCompact ho hc) subgroupIndicator_biInvariant
  have kb : ∀ x, Kb (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) (opR (mu w _) (ρ w) (doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) 1) * (ρ w).π x *
      opR (mu w _) (ρ w) (doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) 1)) := fun x y hy =>
    ⟨by rw [← mul_assoc, ← mul_assoc, (k0 y hy).1], by rw [mul_assoc, (k0 y hy).2]⟩
  have r := fun x => (r0.mul (L.rπ x)).mul r0
  have ce : InTwistedBicommutant (cp w) th (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) (eJ W m ν N) := L.inTwistedBicommutant_operator ν (lcc_dcf_JJ W m D hm) fun x hx =>
    ((mem_levelSubgroup_iff₃ W m).1 (by by_contra c; simp [doubleCosetFun_one_eq_indicator, c] at hx)).2 w hw
  have cC : InTwistedBicommutant (cp w) th (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) (eJ W m ν N * N.π g * eJ W m ν N) := fun B hB =>
    ((ce B hB).mul_left (hB g (by rw [g1]; exact one_mem _) (by rw [g2]; exact one_mem _))).mul_left (ce B hB)
  have fe : IsFiniteRankMap (eJ W m ν N) := op_fd D.hS.tdF D.ad (lcc_dcf_JJ W m D hm)
  have e1 := (L.eps (mu w _) ho hc).1 fun a ha => (iJ a ha).1
  have e2 := (L.eps (mu w _) ho hc).2 fun a ha => (iJ a ha).2
  have kc := commute_eJ W m ν D hm
  set e := eJ W m ν N
  set ε := opR (mu w _) (res (finiteAdelicPlaceInclusion w) N) (doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) 1)
  have s1 := smul_conj_mul_eq_of_commute (P := N.π (finiteAdelicPlaceInclusion w x)) (B := N.π (th (finiteAdelicPlaceInclusion w x') * g)) e2 e1
    (r0.2 _ (L.cmπ (by rw [map_mul, hp, g1, mul_one]))).symm (L.cz t hp ce (r x) (kb x)).1.symm
  have z : k * ε * k * (k * N.π (finiteAdelicPlaceInclusion w x') * k) * (k * ε * k) = k * (ε * N.π (finiteAdelicPlaceInclusion w x') * ε) * k := by
    calc _ = k * ε * (k * k) * N.π (finiteAdelicPlaceInclusion w x') * (k * k) * ε * k := by simp only [mul_assoc]
      _ = _ := by rw [t.kk]; simp only [mul_assoc, mul_one]
  have s2 := smul_conj_mul_eq_of_commute (e := e) (ε := k * ε * k) (P := k * N.π (finiteAdelicPlaceInclusion w x') * k) (B := N.π g) (v := (mu w (n + 1)).real (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)))
    (by rw [← mul_assoc, ← mul_assoc, ← kc.eq, mul_assoc k, e2, mul_smul_comm, smul_mul_assoc, mul_eJ_mul_eq_eJ W m ν D hm])
    (by rw [mul_assoc, kc.eq, ← mul_assoc, mul_assoc k, e1, mul_smul_comm, smul_mul_assoc, mul_eJ_mul_eq_eJ W m ν D hm])
    (t.kc (r0.2 _ (L.cmπ g2))).symm (by rw [z]; exact (L.cz t hp ce (r x') (kb x')).2.symm)
  rw [z, t.conj, ← map_mul] at s2
  rw [← map_mul] at s1
  have v := vol_ne (μ := mu w (n + 1)) ho hc
  have o := L.one (mu w _) t hp ho hc cC (fe.l _) (fun a ha => by rw [← mul_assoc, ← mul_assoc, (iJ a ha).1]) ((r x).mul (r x'))
    fun y hy => ⟨by rw [← mul_assoc, (kb x y hy).1], by rw [mul_assoc, (kb x' y hy).2]⟩
  rw [h, mul_zero, zero_mul, ← levelTrace_eq, ← L.mv2 t hp cC (fe.l _) (r x) (r x') (kb x'), mul_assoc k, mul_assoc _ _ (e * _ * e), ← s2,
    mul_smul_comm, ← s1, smul_smul, mul_smul_comm, finiteRankTrace_smul_of_isFiniteRankMap ((fe.l _).l _)] at o
  simpa [v, ht] using o
theorem st_in {w} (hw : cP w = w) (ht : trK (ρ w) (UnitaryTraceFormula.one w _) = 1) {g} (g1 : cp w g = 1) (x)
    (h : finiteRankTrace₃ (k * (eJ W m ν N * N.π g * eJ W m ν N)) = 0) : finiteRankTrace₃ (k * (eJ W m ν N * N.π (finiteAdelicPlaceInclusion w x * g) * eJ W m ν N)) = 0 := by
  have L := D.lc w
  have ho := (D.hO E w (n + 1)).2.1
  have hc := (D.hO E w (n + 1)).2.2.1
  have wW : w ∉ W.W := fun z => W_ne W z hw
  have iJ := fun a (ha : a ∈ Kw w (n + 1)) => action_mul_eJ_eq_of_mem_JJ W m ν D hm (iw_mem_JJ W m (by rwa [hw]) ha fun z => (wW z).elim)
  have dl := doubleCoset_locConstCompact ho hc
  have r0 := L.rop (mu w _) dl
  have k0 := L.biInvariant_operator (mu w _) dl subgroupIndicator_biInvariant
  have fe : IsFiniteRankMap (eJ W m ν N) := op_fd D.hS.tdF D.ad (lcc_dcf_JJ W m D hm)
  have e1 := (L.eps (mu w _) ho hc).1 fun a ha => (iJ a ha).1
  have e2 := (L.eps (mu w _) ho hc).2 fun a ha => (iJ a ha).2
  have d1 : Module.finrank ℂ (SymplecticTransfer.LB.fx (ρ w).π (Kw w (n + 1))) = 1 := by
    have := trR_dcf_eq_measureReal_mul_finrank (μ := mu w _) L.ad ho hc
    rw [show doubleCosetIndicator₄ (Kw w (n + 1)) 1 = UnitaryTraceFormula.one w _ from funext fun g => by rw [doubleCosetFun_one_eq_indicator, Set.indicator_apply]; rfl,
      show trR (mu w _) (ρ w) _ = 1 from ht, Measure.real, mu_spec.2] at this
    exact_mod_cast (by simpa using this.symm : (Module.finrank ℂ (SymplecticTransfer.LB.fx (ρ w).π (Kw w (n + 1))) : ℂ) = 1)
  obtain ⟨y0, -, hy⟩ := finrank_eq_one_iff'.1 d1
  set a0 := opR (mu w _) (ρ w) (doubleCosetIndicator₄ (Kw w (n + 1)) 1)
  have mem : ∀ y, a0 y ∈ SymplecticTransfer.LB.fx (ρ w).π (Kw w (n + 1)) := op_mem L.gρ.1 dl subgroupIndicator_biInvariant
  obtain ⟨s, hs⟩ := hy ⟨_, mem ((ρ w).π x y0)⟩
  have e3 : a0 * (ρ w).π x * a0 = s • a0 := LinearMap.ext fun y => by
    obtain ⟨c, hc⟩ := hy ⟨_, mem y⟩
    have h1 : c • y0.1 = a0 y := congrArg Subtype.val hc
    have h2 : s • y0.1 = a0 ((ρ w).π x y0) := congrArg Subtype.val hs
    simp only [Module.End.mul_apply, LinearMap.smul_apply]
    rw [← h1, map_smul, map_smul, ← h2, smul_comm]
  have e4 := L.uq (e3 ▸ (r0.mul (L.rπ x)).mul r0) (r0.smul s)
  have s1 := smul_conj_mul_eq_of_commute (P := N.π (finiteAdelicPlaceInclusion w x)) (B := N.π g) e2 e1 (r0.2 _ (L.cmπ g1)).symm
    (by rw [e4]; exact Commute.smul_left (e1.trans e2.symm) _)
  rw [e4, ← map_mul, smul_mul_assoc, ← mul_assoc, ← mul_assoc, e1, smul_mul_assoc, smul_mul_assoc, smul_smul] at s1
  have := congrArg (fun B => finiteRankTrace₃ (k * B)) s1
  simp only [mul_smul_comm] at this
  rw [finiteRankTrace_smul_of_isFiniteRankMap ((fe.l _).l _), finiteRankTrace_smul_of_isFiniteRankMap ((fe.l _).l _), h] at this
  simpa [vol_ne (μ := mu w (n + 1)) ho hc] using this
end UnitaryTraceFormula.LocalOperatorTraces
end
end
section
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
open MatrixAlgebraLatticeDatum OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {N : Rp (SimpleTraceFormula.GF E (n + 1))} {k : Module.End ℂ N.Y} {ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)}
  {φ : ∀ w, (ρ w).Y →ₗ[ℂ] N.Y} (W : UnitaryTraceComparison.Half E) (m : Pl E → ℕ)
def LocalLevelCondition (u : Pl E) (g : SimpleTraceFormula.GF E (n + 1)) : Prop :=
  cp u g ∈ Kw u _ ∧ (u ∈ W.W → cp u g ∈ PrincipalCongruenceSubgroup₆ u _ (m u) ∧ cp u (th g) ∈ PrincipalCongruenceSubgroup₆ u _ (m u))
theorem QQ_of_cp_eq_outside_pair {w : Pl E} {g g' : SimpleTraceFormula.GF E (n + 1)} {S : Finset (Pl E)} (h1 : cp w g' = 1) (h2 : cp (cP w) g' = 1)
    (h3 : ∀ u, u ≠ w → u ≠ cP w → cp u g' = cp u g) (h : ∀ u, u ≠ w → u ≠ cP w → u ∉ S → cP u ∉ S → LocalLevelCondition W m u g) :
    ∀ u, u ∉ S → cP u ∉ S → LocalLevelCondition W m u g' := fun u a b => by
  have o : ∀ u, cp u g' = 1 → cp (cP u) g' = 1 → LocalLevelCondition W m u g' := fun u c d => by
    rw [LocalLevelCondition, c, th_loc (y := 1) (by rw [d, map_one]), map_one, map_one]
    exact ⟨one_mem _, fun _ => ⟨one_mem _, one_mem _⟩⟩
  by_cases e : u = w
  · subst e; exact o _ h1 h2
  by_cases e' : u = cP w
  · subst e'; exact o _ h2 (by rw [cc]; exact h1)
  · rw [LocalLevelCondition, h3 u e e', th_loc (h3 (cP u) (fun z => e' (by rw [← z, cc])) fun z => e (by rw [← cc u, z, cc]))]
    exact h u e e' a b
variable [LG (SimpleTraceFormula.GF E (n + 1))] (ν : Measure (SimpleTraceFormula.GF E (n + 1))) [IsTwoSidedHaarMeasure ν] (D : Dat N k ρ φ)
include D
theorem all_zero (hm : ∀ᶠ w in cofinite, m w = 0) (ht : ∀ w ∈ W.W, tm m ρ w ≠ 0) (hi : ∀ w, cP w = w → trK (ρ w) (UnitaryTraceFormula.one w _) = 1)
    (h0 : finiteRankTrace₃ (k * eJ W m ν N) = 0) (S : Finset (Pl E)) : ∀ g, (∀ u, u ∉ S → cP u ∉ S → LocalLevelCondition W m u g) →
    finiteRankTrace₃ (k * (eJ W m ν N * N.π g * eJ W m ν N)) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro g hg
    have gJ : g ∈ TwistedLevelSubgroup W m := (mem_levelSubgroup_iff₃ W m).2 ⟨fun u => (hg u (by simp) (by simp)).1, fun u => (hg u (by simp) (by simp)).2⟩
    obtain ⟨ho, hc⟩ := isOpen_JJ_of_eventually_eq_zero W m D hm
    have : eJ W m ν N * eJ W m ν N = (ν.real (TwistedLevelSubgroup (n := n) W m) : ℂ) • eJ W m ν N := LinearMap.ext fun y =>
      opR_dcf_eq_smul_of_fixed D.gd.1 ho hc (op_mem D.gd.1 (lcc_dcf_JJ W m D hm) subgroupIndicator_biInvariant y)
    rw [(action_mul_eJ_eq_of_mem_JJ W m ν D hm gJ).2, this, mul_smul_comm, finiteRankTrace_smul_of_isFiniteRankMap (IsFiniteRankMap.l (op_fd D.hS.tdF D.ad (lcc_dcf_JJ W m D hm)) _), h0, mul_zero]
  | insert v S hv ih =>
    intro g hg
    by_cases e : cP v = v
    · obtain ⟨b, hb, -, eb⟩ := (D.lc v).dec g
      rw [eb]
      refine st_in W m ν D hm e (hi v e) hb _ (ih b (QQ_of_cp_eq_outside_pair W m (g := g) hb (by rw [e]; exact hb) (fun u a _ => ?_) fun u a b c d =>
        hg u (by simp [a, c]) (by simp [d]; exact fun z => b (by rw [← z, cc]))))
      conv_rhs => rw [eb, map_mul, cp_iw_eq_one_of_ne v a, one_mul]
    obtain ⟨w, hw, ew⟩ : ∃ w ∈ W.W, v = w ∨ v = cP w := by
      rcases (W.spec v).1 e with h | h
      exacts [⟨v, h, Or.inl rfl⟩, ⟨cP v, h, Or.inr (cc v).symm⟩]
    have ne := W_ne W hw
    let b := (th (finiteAdelicPlaceInclusion w (cp w (th g))))⁻¹ * ((finiteAdelicPlaceInclusion w (cp w g))⁻¹ * g)
    have eb : g = finiteAdelicPlaceInclusion w (cp w g) * (th (finiteAdelicPlaceInclusion w (cp w (th g))) * b) := by simp [b]
    have b1 : cp w b = 1 := by simp [b, component_involution_placeInclusion ne, cp_iw_self]
    have b2 : cp (cP w) b = 1 := by
      have := th_loc' (rfl : cP w = cP w) (cp_iw_self w (cp w (th g)))
      simp [b, this, th_th, cp_iw_eq_one_of_ne w ne]
    rw [eb]
    refine auxiliary_local_property W m ν D hm hw (ht w hw) b1 (by rw [th_loc (y := 1) (by rw [b2, map_one]), map_one, map_one]) _ _
      (ih b (QQ_of_cp_eq_outside_pair W m (g := g) b1 b2 (fun u a c => ?_) fun u a b c d => hg u ?_ ?_))
    · simp [b, component_involution_placeInclusion (u := u) (w := w) (fun z => c (by rw [← z, cc])), cp_iw_eq_one_of_ne w a]
    · rcases ew with rfl | rfl <;> simp [a, b, c]
    · have a' : cP u ≠ cP w := fun z => a (by rw [← cc u, z, cc])
      have b' : cP u ≠ w := fun z => b (by rw [← z, cc])
      rcases ew with rfl | rfl <;> simp [a', b', d]
theorem ftr_mul_eJ_ne_zero (hm : ∀ᶠ w in cofinite, m w = 0) (ht : ∀ w ∈ W.W, tm m ρ w ≠ 0) (hi : ∀ w, cP w = w → trK (ρ w) (UnitaryTraceFormula.one w _) = 1)
    {y : N.Y} (y0 : y ≠ 0) (hy : ∀ x ∈ TwistedLevelSubgroup W m, N.π x y = y) : finiteRankTrace₃ (k * eJ W m ν N) ≠ 0 := fun h0 => by
  obtain ⟨ho, hc⟩ := isOpen_JJ_of_eventually_eq_zero W m D hm
  have fe : IsFiniteRankMap (eJ W m ν N) := op_fd D.hS.tdF D.ad (lcc_dcf_JJ W m D hm)
  obtain ⟨L, hL⟩ := trF (fe.l (eJ W m ν N * k))
  have e : ∀ B, L B = finiteRankTrace₃ (k * (eJ W m ν N * B * eJ W m ν N)) := fun B => by
    rw [hL, mul_assoc, mul_assoc, ftr_mul_comm_of_finiteRank fe]; simp only [mul_assoc]
  have z : ∀ g, L (N.π g) = 0 := fun g => by
    have : ∀ᶠ u in cofinite, LocalLevelCondition W m u g := by
      filter_upwards [hm, D.hS.ae g, D.hS.ae (th g)] with u a b c
      rw [LocalLevelCondition, a, (D.hO E u _).2.2.2.2.1]; exact ⟨b, fun _ => ⟨b, c⟩⟩
    rw [e]
    exact all_zero W m ν D hm ht hi h0 (Set.Finite.toFinset this) g fun u a _ => by_contra fun c =>
      a ((Set.Finite.mem_toFinset this).2 c)
  have fd := SymplecticTransfer.LB.fd_adm D.ad ho
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional (SymplecticTransfer.LB.fx N.π (TwistedLevelSubgroup W m))).2 inferInstance
  obtain ⟨r, hr, er⟩ := SymplecticTransfer.GenericIrreducibility.dens N.π D.gd.2.1 D.gd.2.2 (LocalHarmonicAnalysis.schur_adm D.ad D.gd.2) k S
  have z2 : L r = 0 := (Submodule.span_le (p := LinearMap.ker L)).2 (by rintro _ ⟨g, rfl⟩; exact z g) hr
  have e2 : r * eJ W m ν N = k * eJ W m ν N := LinearMap.ext fun y =>
    (eq_span k r S er (hS ▸ op_mem D.gd.1 (lcc_dcf_JJ W m D hm) subgroupIndicator_biInvariant y)).symm
  have e3 : eJ W m ν N * eJ W m ν N = (ν.real (TwistedLevelSubgroup (n := n) W m) : ℂ) • eJ W m ν N := LinearMap.ext fun y =>
      opR_dcf_eq_smul_of_fixed D.gd.1 ho hc (op_mem D.gd.1 (lcc_dcf_JJ W m D hm) subgroupIndicator_biInvariant y)
  rw [e, mul_assoc, e2, ← mul_assoc, ← mul_assoc, mul_eJ_mul_eq_eJ W m ν D hm, e3, finiteRankTrace_smul_of_isFiniteRankMap fe,
    show finiteRankTrace₃ (eJ W m ν N) = _ from trR_dcf_eq_measureReal_mul_finrank D.ad ho hc] at z2
  have : Nontrivial (SymplecticTransfer.LB.fx N.π (TwistedLevelSubgroup W m)) := ⟨⟨⟨y, hy⟩, 0, fun c => y0 (congrArg Subtype.val c)⟩⟩
  simp [vol_ne (μ := ν) ho hc, Module.finrank_pos.ne'] at z2
theorem exists_Km_subset_of_mem_nhds_one {w : Pl E} {V : Set (GLv (Fin (n + 1)) w)} (hV : V ∈ 𝓝 1) : ∃ j, (PrincipalCongruenceSubgroup₆ w (n + 1) j : Set _) ⊆ V := by
  obtain ⟨J, ho, hc, hJ⟩ := SimpleTraceFormula.lGrp_GLv V hV
  obtain ⟨j, hj⟩ := (D.hO E w (n + 1)).2.2.2.2.2.2.1 _ (doubleCoset_locConstCompact ho hc)
  refine ⟨j, fun g hg => hJ ?_⟩
  have := (hj g hg 1).1
  by_contra c
  simp [doubleCosetFun_one_eq_indicator, c] at this
theorem fix_in (hi : ∀ w, cP w = w → (ρ w).Sph) (I : Finset (Pl E)) (hI : ∀ u ∈ I, cP u = u) :
    (∃ y, y ≠ 0 ∧ ∀ x ∈ TwistedLevelSubgroup W m, (∀ u ∈ I, cp u x = 1) → N.π x y = y) → ∃ y, y ≠ 0 ∧ ∀ x ∈ TwistedLevelSubgroup W m, N.π x y = y := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert w I hw ih =>
    rintro ⟨y, y0, hy⟩
    refine ih (fun u hu => hI u (Finset.mem_insert_of_mem hu)) ?_
    have e := hI w (Finset.mem_insert_self _ _)
    have L := D.lc w
    have ho := (D.hO E w (n + 1)).2.1
    have hc := (D.hO E w (n + 1)).2.2.1
    have wW : w ∉ W.W := fun z => W_ne W z e
    have dl := doubleCoset_locConstCompact ho hc
    have r0 := L.rop (mu w _) dl
    set ε := opR (mu w _) (res (finiteAdelicPlaceInclusion w) N) (doubleCosetIndicator₄ (Kw w (n + 1)) 1)
    obtain ⟨g, hg⟩ : ∃ g, ε (N.π (finiteAdelicPlaceInclusion w g) y) ≠ 0 := by
      by_contra c
      push Not at c
      let T : Submodule ℂ N.Y := ⨅ g, LinearMap.ker (ε * N.π g)
      have mT : ∀ z, z ∈ T ↔ ∀ g, ε (N.π g z) = 0 := fun z => by simp [T]
      rcases D.gd.2.2 T (fun g z hz => (mT _).2 fun g' => by
        have := (mT z).1 hz (g' * g); rwa [map_mul] at this) with b | b
      · refine y0 ((Submodule.mem_bot ℂ).1 (b ▸ (mT y).2 fun g => ?_))
        obtain ⟨b, hb, eb, -⟩ := L.dec g
        rw [eb, map_mul, Module.End.mul_apply, ← Module.End.mul_apply ε, ← (r0.2 _ (L.cmπ hb)).eq, Module.End.mul_apply, c, map_zero]
      · obtain ⟨v, v0, hv⟩ := hi w e
        have h1 := (mT (φ w v)).1 (b ▸ Submodule.mem_top) 1
        rw [r0.1 1 (map_one _), opR_dcf_eq_smul_of_fixed L.gρ.1 ho hc hv, map_one, Module.End.one_apply, map_smul, smul_eq_zero] at h1
        exact v0 (LocalHarmonicAnalysis.inj_of L.gρ.2.2 L.ne (ρ := fun g => N.π (finiteAdelicPlaceInclusion w g)) L.eq ((h1.resolve_left (vol_ne ho hc)).trans (map_zero _).symm))
    refine ⟨_, hg, fun x hx h1 => ?_⟩
    obtain ⟨b, hb, eb, -⟩ := L.dec x
    have xK := ((mem_levelSubgroup_iff₃ W m).1 hx).1 w
    have bJ : b ∈ TwistedLevelSubgroup W m := by
      rw [eb] at hx; exact (Subgroup.mul_mem_cancel_right _ (iw_mem_JJ W m (by rwa [e]) xK fun z => (wW z).elim)).1 hx
    have b1 : N.π b y = y := hy b bJ fun u hu => by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hb
      · have := h1 u hu
        rwa [eb, map_mul, cp_iw_eq_one_of_ne w (fun z => hw (z ▸ hu)), mul_one] at this
    rw [eb, map_mul, Module.End.mul_apply, show N.π (finiteAdelicPlaceInclusion w (cp w x)) (ε _) = _ from (op_fix L.sm dl subgroupIndicator_biInvariant xK _).1,
      ← Module.End.mul_apply, (r0.2 _ (L.cmπ hb)).eq, Module.End.mul_apply, ← Module.End.mul_apply (N.π b), (L.cmπ hb g).eq,
      Module.End.mul_apply, b1]
theorem exists_fixed_vector_level (hi : ∀ w, cP w = w → (ρ w).Sph) :
    ∃ m : Pl E → ℕ, (∀ᶠ w in cofinite, m w = 0) ∧ ∃ y, y ≠ 0 ∧ ∀ x ∈ TwistedLevelSubgroup W m, N.π x y = y := by
  have := D.gd.2.1
  obtain ⟨y, y0⟩ := exists_ne (0 : N.Y)
  obtain ⟨S, V, hV, h⟩ := D.hS.nhd _ ((D.gd.1 y).mem_nhds (show N.π 1 y = y by simp))
  have : ∀ w, ∃ j, (PrincipalCongruenceSubgroup₆ w (n + 1) j : Set _) ⊆ V w ∩ (fun a => cp (cP w) (th (finiteAdelicPlaceInclusion w a))) ⁻¹' V (cP w) := fun w =>
    exists_Km_subset_of_mem_nhds_one D (inter_mem (hV w) ((((D.hS.continuousLocalComponent _).comp (th_cont.comp (continuous_placeInclusion w))).continuousAt).preimage_mem_nhds
      (by simp only [Function.comp, map_one]; exact hV _)))
  choose j hj using this
  refine ⟨fun w => if w ∈ S ∪ S.image cP then j w else 0, ?_, fix_in W _ D hi (S.filter fun u => cP u = u) (by simp) ⟨y, y0, fun x hx h1 => ?_⟩⟩
  · exact (S ∪ S.image cP).eventually_cofinite_notMem.mono fun w hw => if_neg hw
  obtain ⟨a, b⟩ := (mem_levelSubgroup_iff₃ W _).1 hx
  refine h x (fun u hu => ?_) fun u _ => a u
  by_cases e : cP u = u
  · rw [h1 u (by simp [hu, e])]; exact mem_of_mem_nhds (hV u)
  rcases (W.spec u).1 e with c | c
  · have := (b u c).1
    rw [if_pos (by simp [hu])] at this
    exact (hj u this).1
  · obtain ⟨w, rfl⟩ : ∃ w, u = cP w := ⟨cP u, (cc u).symm⟩
    have := (b w (by rw [← cc w]; exact c)).2
    rw [if_pos (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hu, cc w⟩))] at this
    have e2 := (hj w this).2
    rwa [Set.mem_preimage, th_loc' (rfl : cP w = cP w) (cp_iw_self w _), th_th] at e2
end UnitaryTraceFormula.LocalOperatorTraces
end
end
section
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
open MatrixAlgebraLatticeDatum OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {N : Rp (SimpleTraceFormula.GF E (n + 1))} {k : Module.End ℂ N.Y} {ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)}
  {φ : ∀ w, (ρ w).Y →ₗ[ℂ] N.Y} (W : UnitaryTraceComparison.Half E) (m : Pl E → ℕ)
theorem isCompact_principalCongruenceSubgroup₂ (hO : LocalOrbitalIntegralBasics) (w : Pl E) (N j : ℕ) : IsCompact (PrincipalCongruenceSubgroup₆ w N j : Set (GLv (Fin N) w)) :=
  (hO E w _).2.2.1.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_principalCongruenceSubgroup₄ hO w N j)) (principalCongruenceSubgroup_le_maximalCompact₃ hO w _ _)
theorem ind_eq (w : Pl E) (N j : ℕ) : (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w N j then 1 else 0) = doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w N j) 1 := by
  ext g; rw [doubleCosetFun_one_eq_indicator, Set.indicator_apply]; rfl
def t0 (hO : LocalOrbitalIntegralBasics) (hm : ∀ᶠ w in cofinite, m w = 0) : ProductTestFunction₅ E (n + 1) where
  f w g := if g ∈ PrincipalCongruenceSubgroup₆ w _ (m w) then 1 else 0
  cj w := ⟨by rw [ind_eq]; exact doubleCoset_locConstCompact (isOpen_principalCongruenceSubgroup₄ hO w _ _) (isCompact_principalCongruenceSubgroup₂ hO w _ _), fun k hk x => by
    have := ((hO E w (n + 1)).2.2.2.2.2.1 (m w)).2.2.2
    exact if_congr ⟨fun h => by simpa [mul_assoc] using this _ (inv_mem hk) _ h, this k hk x⟩ rfl rfl⟩
  ae := hm.mono fun w h => by rw [h, (hO E w _).2.2.2.2.1]; rfl
theorem levelTrace_ne_zero [LG (SimpleTraceFormula.GF E (n + 1))] (hO : LocalOrbitalIntegralBasics) {w} (ad : SymplecticTransfer.Admis (ρ w).π) (h : AutomorphicRepresentationsGL.Fixes (ρ w) (PrincipalCongruenceSubgroup₆ w _ (m w))) : tm m ρ w ≠ 0 := by
  obtain ⟨y, y0, hy⟩ := h
  have ho := isOpen_principalCongruenceSubgroup₄ hO w (n + 1) (m w)
  have hc := isCompact_principalCongruenceSubgroup₂ hO w (n + 1) (m w)
  have fd := SymplecticTransfer.LB.fd_adm ad ho
  have : Nontrivial (SymplecticTransfer.LB.fx (ρ w).π (PrincipalCongruenceSubgroup₆ w _ (m w))) := ⟨⟨⟨y, hy⟩, 0, fun c => y0 (congrArg Subtype.val c)⟩⟩
  rw [levelTrace_eq, trR_dcf_eq_measureReal_mul_finrank ad ho hc]
  simp [vol_ne (μ := mu w _) ho hc, Module.finrank_pos.ne']
theorem fp_eq (S : Finset (Pl E)) (hW : ∀ w ∈ S, w ∈ W.W) (t : Pl E → ℂ) (h : ∀ w ∈ W.W, w ∉ S → t w = 1) :
    ∏ᶠ w ∈ W.W, t w = ∏ w ∈ S, t w :=
  finprod_mem_eq_prod_of_inter_mulSupport_eq _ (Set.ext fun w =>
    ⟨fun ⟨c, d⟩ => ⟨by_contra fun z => d (h w c z), d⟩, fun ⟨c, d⟩ => ⟨hW w c, d⟩⟩)
variable [LG (SimpleTraceFormula.GF E (n + 1))] (ν : Measure (SimpleTraceFormula.GF E (n + 1))) [IsTwoSidedHaarMeasure ν] (D : Dat N k ρ φ)
include D
theorem fixes {y : N.Y} (y0 : y ≠ 0) (hy : ∀ x ∈ TwistedLevelSubgroup W m, N.π x y = y) {w} (hw : w ∈ W.W) : AutomorphicRepresentationsGL.Fixes (ρ w) (PrincipalCongruenceSubgroup₆ w _ (m w)) := by
  by_contra h
  have ho := isOpen_principalCongruenceSubgroup₄ D.hO w (n + 1) (m w)
  have hc := isCompact_principalCongruenceSubgroup₂ D.hO w (n + 1) (m w)
  have z : opR (mu w _) (ρ w) (doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w _ (m w)) 1) = 0 := LinearMap.ext fun y => by_contra fun c =>
    h ⟨_, c, op_mem (D.lc w).gρ.1 (doubleCoset_locConstCompact ho hc) subgroupIndicator_biInvariant y⟩
  have e := (D.lc w).uq (z ▸ (D.lc w).rop (mu w _) (doubleCoset_locConstCompact ho hc)) IsLocalOperatorLift.zero
  have := opR_dcf_eq_smul_of_fixed (μ := mu w _) (D.lc w).sm ho hc (y := y) fun a ha => hy _ (iw_mem_JJ W m (W_c W hw) (principalCongruenceSubgroup_le_maximalCompact₃ D.hO _ _ _ ha) fun _ => ha)
  rw [e] at this
  exact y0 ((smul_eq_zero.1 this.symm).resolve_left (vol_ne ho hc))
theorem piece (hL : ∀ w, (ρ w).Sph → trK (ρ w) (UnitaryTraceFormula.one w _) = 1) : ∃ ε : ℂ,
    (∀ τ : ProductTestFunction₅ E (n + 1), finiteRankTrace₃ (k * opR ν N (fH W τ)) = ε * ∏ᶠ w ∈ W.W, trK (ρ w) (τ.f w)) ∧
    (ε ≠ 0 ↔ ∀ w, cP w = w → (ρ w).Sph) := by
  by_cases hi : ∀ w, cP w = w → (ρ w).Sph
  swap
  · refine ⟨0, fun τ => ?_, by simpa using hi⟩
    push Not at hi
    obtain ⟨u, hu, h⟩ := hi
    rw [opR_fH_eq_zero_of_not_spherical W ν D hu h, mul_zero, finiteRankTrace_zero, zero_mul]
  obtain ⟨m, hm, y, y0, hy⟩ := exists_fixed_vector_level W D hi
  have fx := fun w hw => fixes W m D y0 hy (w := w) hw
  have K0 := fun w => (D.hO E w (n + 1)).2.2.2.2.1
  have tn := fun w hw => levelTrace_ne_zero m D.hO (D.lc w).ad (fx w hw)
  have one : ∀ w ∈ W.W, m w = 0 → trK (ρ w) (UnitaryTraceFormula.one w _) = 1 := fun w hw h => hL w (by have := fx w hw; rwa [h, K0] at this)
  let τ0 : ProductTestFunction₅ E (n + 1) := t0 m D.hO hm
  have o0 : ∀ w, m w = 0 → τ0.f w = UnitaryTraceFormula.one w _ := fun w h => by simp only [τ0, t0, h, K0]; rfl
  have b0 : ∀ w j, m w ≤ j → BiInv (PrincipalCongruenceSubgroup₆ w _ j) (τ0.f w) := fun w j h a ha => by
    rw [show τ0.f w = _ from ind_eq w _ _]; exact subgroupIndicator_biInvariant a (antitone_Km D.hO w _ h ha)
  have p0 : ∏ᶠ w ∈ W.W, trK (ρ w) (τ0.f w) ≠ 0 := finprod_ne_zero fun w => by
    by_cases hw : w ∈ W.W
    · simp only [hw, finprod_true]; exact tn w hw
    · simp [hw]
  refine ⟨finiteRankTrace₃ (k * opR ν N (fH W τ0)) / ∏ᶠ w ∈ W.W, trK (ρ w) (τ0.f w), fun τ => ?_, iff_of_true (div_ne_zero ?_ p0) hi⟩
  · choose j hj using fun w => (D.hO E w (n + 1)).2.2.2.2.2.2.1 _ (τ.cj w).1
    obtain ⟨S, s1, s2⟩ := exS W (hm.and τ.ae)
    let m' : Pl E → ℕ := fun w => if w ∈ S then max (m w) (j w) else 0
    have a := ftr_opR_fH_mul_prod_eq W m' S ν D s1 τ (fun w a b => (s2 w a b).2) (fun w _ b => if_neg b) fun w hw a ha =>
      hj w a (antitone_Km D.hO w _ (by simp [m', hw]) ha)
    have b := ftr_opR_fH_mul_prod_eq W m' S ν D s1 τ0 (fun w a b => o0 w (s2 w a b).1) (fun w _ b => if_neg b) fun w hw => b0 w _ (by simp [m', hw])
    have c : ∏ w ∈ S, tm m' ρ w ≠ 0 := Finset.prod_ne_zero_iff.2 fun w hw => levelTrace_ne_zero m' D.hO (D.lc w).ad (by
      obtain ⟨y, y0, hy⟩ := fx w (s1 w hw)
      exact ⟨y, y0, fun a ha => hy a (antitone_Km D.hO w _ (by simp [m', hw]) ha)⟩)
    rw [fp_eq W S s1 _ fun w a b => by rw [o0 w (s2 w a b).1, one w a (s2 w a b).1]] at p0 ⊢
    rw [fp_eq W S s1 _ fun w a b => by rw [(s2 w a b).2, one w a (s2 w a b).1]]
    rw [div_mul_eq_mul_div, eq_div_iff p0]
    refine mul_right_cancel₀ c ?_
    linear_combination (∏ w ∈ S, trK (ρ w) (τ0.f w)) * a - (∏ w ∈ S, trK (ρ w) (τ.f w)) * b
  · obtain ⟨S, s1, s2⟩ := exS W hm
    have b := ftr_opR_fH_mul_prod_eq W m S ν D s1 τ0 (fun w a b => o0 w (s2 w a b)) s2 fun w hw => b0 w _ le_rfl
    intro z
    rw [z, zero_mul] at b
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => congruenceIndex_ne_zero m D w) (Finset.prod_ne_zero_iff.2 fun w hw => tn w (s1 w hw)))
      (ftr_mul_eJ_ne_zero W m ν D hm tn (fun w h => hL w (hi w h)) y0 hy) b.symm
end UnitaryTraceFormula.LocalOperatorTraces
end
end
section
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
open MatrixAlgebraLatticeDatum OrbitalEulerProduct
section lin
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
theorem IsFiniteRankMap.cr {U' : Type} [AddCommGroup U'] [Module ℂ U'] {A : V →ₗ[ℂ] U} (h : IsFiniteRankMap A) (B : U' →ₗ[ℂ] V) : IsFiniteRankMap (A ∘ₗ B) :=
  Submodule.finiteDimensional_of_le (S₂ := LinearMap.range A) (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
theorem IsFiniteRankMap.cl {U' : Type} [AddCommGroup U'] [Module ℂ U'] {A : V →ₗ[ℂ] U} (h : IsFiniteRankMap A) (B : U →ₗ[ℂ] U') : IsFiniteRankMap (B ∘ₗ A) := by
  show FiniteDimensional ℂ (LinearMap.range _)
  rw [LinearMap.range_comp]; infer_instance
theorem ftr_eq_trace_mul_ftr {m : ℕ} (s : Matrix (Fin m) (Fin m) ℂ) {A : Module.End ℂ U} (h : IsFiniteRankMap A) {B : Module.End ℂ (Fin m → U)}
    (hB : ∀ y j', B y j' = ∑ j, s j' j • A (y j)) : finiteRankTrace₃ B = s.trace * finiteRankTrace₃ A := by
  have e : B = ∑ p : Fin m × Fin m, s p.1 p.2 • (LinearMap.single ℂ (fun _ => U) p.1 ∘ₗ A) ∘ₗ LinearMap.proj p.2 := by
    refine LinearMap.ext fun y => funext fun j' => ?_
    simp only [hB, Fintype.sum_prod_type, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finset.sum_apply,
      Pi.smul_apply, LinearMap.single_apply, LinearMap.proj_apply]
    exact ((Finset.sum_eq_single j' (fun b _ hb => by simp [Pi.single_eq_of_ne hb.symm]) (by simp)).trans (by simp)).symm
  have f : ∀ p : Fin m × Fin m, IsFiniteRankMap ((LinearMap.single ℂ (fun _ => U) p.1 ∘ₗ A) ∘ₗ (LinearMap.proj p.2 : (Fin m → U) →ₗ[ℂ] U)) :=
    fun p => (h.cl _).cr _
  rw [e, (isFiniteRankMap_sum_and_trace_sum _ _ fun p => by simpa using (f p).l (s p.1 p.2 • 1)).2, Fintype.sum_prod_type, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i, finiteRankTrace_smul_of_isFiniteRankMap (f (i, i)), ftr_comp_comm_of_finiteRank_left _ _ (h.cl _)]
  · congr 2; ext y; simp
  · intro j _ hj
    rw [finiteRankTrace_smul_of_isFiniteRankMap (f (i, j)), ftr_comp_comm_of_finiteRank_left _ _ (h.cl _), show _ ∘ₗ _ = 0 by ext y; simp [Pi.single_eq_of_ne hj], finiteRankTrace_zero, mul_zero]
  · simp
theorem dec_tr {ι : Type} (P : ι → Submodule ℂ V) (E : ι → Module.End ℂ V) (h1 : ∀ i, ∀ y ∈ P i, E i y = y)
    (h2 : ∀ i j, i ≠ j → ∀ y ∈ P j, E i y = 0) (sp : ⨆ i, P i = ⊤) {R : Module.End ℂ V} (hR : IsFiniteRankMap R)
    (c : ∀ i, Commute R (E i)) (I : Module.End ℂ V) : {i | R * E i ≠ 0}.Finite ∧ finiteRankTrace₃ (I * R) = ∑ᶠ i, finiteRankTrace₃ (I * R * E i) := by
  obtain ⟨F, hF⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact _).1 ((Submodule.fg_iff_finiteDimensional _).2 hR)) P
    (sp ▸ le_top)
  have a : ∀ i ∉ F, R * E i = 0 := fun i hi => by
    rw [(c i).eq]; ext y
    exact (iSup₂_le fun j hj => h2 i j fun e => hi (e ▸ hj) : ⨆ j ∈ F, P j ≤ LinearMap.ker (E i)) (hF ⟨y, rfl⟩)
  have b : R = ∑ i ∈ F, R * E i := by
    simp only [(c _).eq, ← Finset.sum_mul]; ext y
    exact Eq.symm ((iSup₂_le fun j hj z hz => by
      show (∑ i ∈ F, E i) z = z
      rw [LinearMap.sum_apply, Finset.sum_eq_single j (fun i _ e => h2 i j e z hz) (fun n => (n hj).elim), h1 j z hz] :
        ⨆ j ∈ F, P j ≤ LinearMap.eqLocus (∑ i ∈ F, E i) LinearMap.id) (hF ⟨y, rfl⟩))
  refine ⟨F.finite_toSet.subset fun i hi => by_contra fun n => hi (a i n), ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := F) fun i hi => by_contra fun n => hi (by
    simp only [mul_assoc, a i n, mul_zero, finiteRankTrace_zero]), ← (isFiniteRankMap_sum_and_trace_sum _ _ fun i => (hR.l I).r _).2]
  simp only [mul_assoc, ← Finset.mul_sum, ← b]
end lin
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ] (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G)
  {M : Rp G} (hM : IsSmoothAdmissibleUnitarisable M) {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N)
abbrev sub : Rp G := ⟨N, LocA.invariantSubrepresentation₂ M N hN.2.1⟩
include lg hM in
theorem part_tr {m : ℕ} (s : Matrix (Fin m) (Fin m) ℂ) {I k Ep : Module.End ℂ M.Y} (e : Fin m → M.Y →ₗ[ℂ] M.Y)
    (hk : ∀ y ∈ N, k y ∈ N) (he : ∀ j x, ∀ y ∈ N, e j (M.π x y) = M.π x (e j y))
    (ind : ∀ y : Fin m → M.Y, (∀ j, y j ∈ N) → ∑ j, e j (y j) = 0 → y = 0)
    (Ie : ∀ j, ∀ y ∈ N, I (e j y) = ∑ j', s j' j • e j' (k y)) (p1 : ∀ y, Ep y ∈ ⨆ j, N.map (e j))
    (p2 : ∀ y ∈ ⨆ j, N.map (e j), Ep y = y) {f} (hf : IsLocallyConstantCompactSupport₂ f) :
    finiteRankTrace₃ (I * opR μ M f * Ep) = s.trace * finiteRankTrace₃ (k.restrict hk * opR μ (sub hN) f) := by
  let Φ : (Fin m → N) →ₗ[ℂ] M.Y := ∑ j, (e j ∘ₗ N.subtype) ∘ₗ LinearMap.proj j
  have Φa : ∀ y, Φ y = ∑ j, e j (y j) := fun y => by simp [Φ]
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun y hy => funext fun j => Subtype.ext
    (congrFun (ind (fun j => y j) (fun j => (y j).2) (by rw [← Φa, hy])) j)
  have r1 : ∀ y, Ep y ∈ LinearMap.range Φ := fun y => (iSup_le fun j => by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Pi.single j ⟨z, hz⟩, by
      rw [Φa, Finset.sum_eq_single j (fun i _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp⟩ :
      ⨆ j, N.map (e j) ≤ LinearMap.range Φ) (p1 y)
  let p : M.Y →ₗ[ℂ] (Fin m → N) := (LinearEquiv.ofInjective Φ inj).symm.toLinearMap ∘ₗ Ep.codRestrict _ r1
  have a : ∀ y, Φ (p y) = Ep y := fun y => congrArg Subtype.val ((LinearEquiv.ofInjective Φ inj).apply_symm_apply _)
  have b : ∀ y, p (Φ y) = y := fun y => inj (by
    rw [a, p2 _ (by rw [Φa]; exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨_, (y j).2, rfl⟩)])
  have ad := LocA.sub_adm M N hN hM
  have fR : IsFiniteRankMap (opR μ M f) := op_fd lg hM.2.1 hf
  rw [show I * opR μ M f * Ep = ((I * opR μ M f) ∘ₗ Φ) ∘ₗ p from LinearMap.ext fun y => by simp [a],
    ftr_comp_comm_of_finiteRank_left _ _ ((fR.l I).cr _)]
  refine ftr_eq_trace_mul_ftr s (IsFiniteRankMap.l (op_fd (ρ := sub hN) lg ad hf) _) fun y j' => ?_
  have c : I (opR μ M f (Φ y)) = Φ fun j' => ∑ j, s j' j • (k.restrict hk * opR μ (sub hN) f) (y j) := by
    have o := fun j z => op_map (μ := μ) (ρ := sub hN) (ρ' := M) ad.1 hM.1 hf (e j ∘ₗ N.subtype) (fun g y => he j g y y.2) z
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at o
    simp only [Φa, map_sum, ← o, Ie _ _ (Subtype.property _), Submodule.coe_sum, Submodule.coe_smul, map_smul]
    rw [Finset.sum_comm]; rfl
  show p (I (opR μ M f (Φ y))) j' = _
  rw [c, b]
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem piece' (hS : SimpleTraceFormula.Soft E (n + 1)) (hO : LocalOrbitalIntegralBasics) [LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) [IsTwoSidedHaarMeasure μ]
    {M : Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hM : IsSmoothAdmissibleUnitarisable M) {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) {k : Module.End ℂ M.Y}
    (hk : ∀ y ∈ N, k y ∈ N ∧ k (k y) = y ∧ ∀ x, k (M.π x y) = M.π (star x)⁻¹ (k y))
    (ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)) (gd : ∀ w, (ρ w).Good) (hL : ∀ w, (ρ w).Sph → trK (ρ w) (UnitaryTraceFormula.one w _) = 1)
    (loc : ∀ w, ∃ j : (ρ w).Y →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧ ∀ x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)),
      (∀ u ≠ w, SimpleTraceFormula.cp u (e0 E (n + 1) x) = 1) → ∀ y, j ((ρ w).π (SimpleTraceFormula.cp w (e0 E (n + 1) x)) y) = M.π x (j y)) (W : UnitaryTraceComparison.Half E) :
    ∃ ε : ℂ, (∀ τ : ProductTestFunction₅ E (n + 1), finiteRankTrace₃ (k.restrict (fun y h => (hk y h).1) * opR μ (sub hN) fun x => fH W τ (e0 E _ x)) =
      ε * ∏ᶠ w ∈ W.W, trK (ρ w) (τ.f w)) ∧ (ε ≠ 0 ↔ ∀ w, cP w = w → (ρ w).Sph) := by
  have := hS.lgF
  let e := e0 E (n + 1)
  have := UnitaryBaseChange.MatrixLatticeDatum.unimodularHaar_map e μ
  let N' : Rp (SimpleTraceFormula.GF E (n + 1)) := ⟨N, (sub hN).π.comp e.symm.toMulEquiv.toMonoidHom⟩
  have ad := LocA.sub_adm M N hN hM
  have ir := LocA.sub_irr M N hN
  have Ne : ∀ g, N'.π (e g) = (sub hN).π g := fun g => congrArg (sub hN).π (e.symm_apply_apply g)
  have gN : N'.Good := ⟨fun ξ => (ad.1 ξ).preimage e.symm.continuous, ir.1, fun U hU => ir.2 U fun g ξ hξ => by
    have := hU (e g) ξ hξ; rwa [Ne] at this⟩
  choose j j0 jN je using loc
  have D : Dat N' (k.restrict fun y h => (hk y h).1) ρ fun w => (j w).codRestrict N (jN w) :=
    { hS := hS, hO := hO, gd := gN
      ad := ⟨gN.1, fun J hJ => by
        obtain ⟨U, u1, u2⟩ := ad.2 (J.comap e.toMulEquiv.toMonoidHom) (hJ.preimage e.continuous)
        exact ⟨U, u1, fun ξ h => u2 ξ fun g hg => by have := h (e g) hg; rwa [Ne] at this⟩⟩
      tw := ⟨th_cont, th_th, LinearMap.ext fun y => Subtype.ext (hk y y.2).2.1, fun x => LinearMap.ext fun y => Subtype.ext (by
        have : e.symm (th x) = (star (e.symm x))⁻¹ := by
          rw [ContinuousMulEquiv.symm_apply_eq, map_inv, e0_star]; simp [th, e]
        show k (M.π (e.symm x) y) = M.π (e.symm (th x)) (k y)
        rw [this, (hk y y.2).2.2])⟩
      lc := fun w =>
        { cj := continuous_placeInclusion w, cp := hS.continuousLocalComponent w, pj := cp_iw_self w, lg := SimpleTraceFormula.lGrp_GLv, gN := gN, gρ := gd w, ad := SimpleTraceFormula.adm_gl (gd w)
          cm := fun a b hb => finiteAdelicGL_ext₂ fun u => by
            by_cases h : u = w
            · subst h; simp [hb]
            · simp [cp_iw_eq_one_of_ne w h]
          ne := fun z => j0 w (LinearMap.ext fun y => congrArg Subtype.val (LinearMap.congr_fun z y))
          eq := fun a y => Subtype.ext (by
            have := je w (e.symm (finiteAdelicPlaceInclusion w a)) (fun u hu => by rw [ContinuousMulEquiv.apply_symm_apply, cp_iw_eq_one_of_ne w hu]) y
            rw [ContinuousMulEquiv.apply_symm_apply, cp_iw_self] at this
            exact this) } }
  obtain ⟨ε, h1, h2⟩ := piece W (μ.map e) D hL
  refine ⟨ε, fun τ => ?_, h2⟩
  have l := lcc_fH W D τ
  rw [← h1, ← uniq (ρ := sub hN) (f := fun x => fH W τ (e0 E _ x)) ad.1 ⟨l.1.comp_continuous e.continuous, l.2.comp_homeomorph e.toHomeomorph⟩
    (A := opR (μ.map e) N' (fH W τ)) fun L y => ?_]
  rw [isOp gN.1 l L y]
  refine (integral_map_equiv e.toHomeomorph.toMeasurableEquiv _).trans ?_
  exact congrArg _ (funext fun x => congrArg (fun B : Module.End ℂ N => fH W τ (e x) * L (B y)) (Ne x))
end UnitaryTraceFormula.LocalOperatorTraces
end
end
section
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
open MatrixAlgebraLatticeDatum OrbitalEulerProduct
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.HarmonicDataCorrespondence
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
theorem exE (h : IsHarm g w s₀ M i I) (Z : Submodule ℂ g.π.E) (hZ : g.π.IrrSub Z) : ∃ e : Module.End ℂ M.Y,
    (∀ x y, e (M.π x y) = M.π x (e y)) ∧ (∀ y, e y ∈ part g i Z) ∧ (∀ y ∈ part g i Z, e y = y) ∧
    ∀ Z', Z ⟂ Z' → ∀ y ∈ part g i Z', e y = 0 := by
  by_cases hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z
  · obtain ⟨_, e, ie, eq⟩ := exists_projection_harmonicCochains h hZ hy
    refine ⟨e, eq, fun y => (mem_part g).2 fun p => by rw [ie]; exact Submodule.starProjection_apply_mem _ _,
      fun y hy => h.inj (funext fun p => by rw [ie, Submodule.starProjection_eq_self_iff.2 ((mem_part g).1 hy p)]),
      fun Z' o y hy => h.inj (funext fun p => ?_)⟩
    rw [ie, map_zero]
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 (o.symm.le ((mem_part g).1 hy p))
  · refine ⟨0, fun _ _ => by simp, fun _ => zero_mem _, fun y hy' => ?_, fun _ _ _ _ => rfl⟩
    by_contra c
    exact hy ⟨y, fun z => c (by simp [z]), (mem_part g).1 hy'⟩
theorem I_part (h : IsHarm g w s₀ M i I) : ∃ I₀, IsCompositionOperator g.𝒩 g.hD g.θ I₀ ∧ ∀ Z, g.π.IsClosedInvariant Z → ∀ y ∈ part g i Z, I y ∈ part g i (cI I₀ Z) := by
  obtain ⟨I₀, hI, act⟩ := h.act
  refine ⟨I₀, hI, fun Z hZ y hy => (mem_part g).2 fun p => ?_⟩
  rw [act]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  show I₀ (I₀ (g.π.ρ (g.j1 s₀) (i y q))) ∈ Z
  rw [I_sq g hI]
  exact hZ.2 _ _ ((mem_part g).1 hy q)
theorem wt_X {θf} (h : IsHarm g w s₀ M i I) (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X} (o : IsArchComponent g X Z) {y} (y0 : y ≠ 0)
    (hy : y ∈ part g i Z) (hT : g.Th S s₀ θf) :
    w.RelativeLieCochains (ur X) ≠ ⊥ ∧ ∀ c ∈ w.RelativeLieCochains (ur X), (∀ p, S.SmV (ur X) (c p)) → w.d (ur X) c = 0 := by
  have a1 := (mem_part g).1 hy
  obtain ⟨ip, Pk⟩ := pk' g lg hZ o
  obtain ⟨Tn, ne⟩ := decomp hZ h lg Pk y0 a1
  exact ⟨(Submodule.ne_bot_iff _).2 ⟨_, adj_co hZ Tn (h_co h _), ne⟩, fun c hc' sm => closedX h lg hZ o ⟨_, y0, a1⟩ hc' sm⟩
end
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem rho_rev (N : ℕ) (t : Fin N) : AutomorphicRepresentationsGL.rhoB N t.rev = -AutomorphicRepresentationsGL.rhoB N t := by
  have : ((t.rev : ℕ) : ℂ) + (t : ℕ) + 1 = N := by
    have h := Fin.val_rev t
    have h2 : (t.rev : ℕ) + t + 1 = N := by have := t.2; omega
    exact_mod_cast h2
  simp only [AutomorphicRepresentationsGL.rhoB]
  linear_combination -this
theorem wt_of (l : AlgebraicWeight₂ (A0 E n)) (Pi : Cusp E (Fin (n + 1)))
    (key : ∀ j, Pi.inf ((A0 E n).φ j) = entryMultiset (fun t => -((l.a ((A0 E n).φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t)) ∧
      Pi.inf (ComplexEmbedding.conjugate ((A0 E n).φ j)) = entryMultiset (fun t => (l.a ((A0 E n).φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t)) : Pi.Wt l.a := by
  intro τ
  refine ⟨l.anti τ, ?_⟩
  obtain ⟨j, hj⟩ := (A0 E n).bij.2 (InfinitePlace.mk τ)
  rcases InfinitePlace.mk_eq_iff.1 hj with e | e
  · rw [← e]
    exact (key j).1
  · rw [← e, (key j).2]
    have : (fun t : Fin (n + 1) => -((l.a (ComplexEmbedding.conjugate ((A0 E n).φ j)) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t)) =
        (fun t => (l.a ((A0 E n).φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t) ∘ (Fin.revPerm : Equiv.Perm (Fin (n + 1))) := by
      funext t
      simp only [Function.comp, Fin.revPerm_apply, l.cj, rho_rev]
      push_cast
      ring
    rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    rfl
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] [LG (A0 E n).ArchimedeanGLProduct] [LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))]
  {S : Sym (A0 E n).ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {g : Glob (A0 E n).ArchimedeanGLProduct (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} {s₀ : (A0 E n).ArchimedeanGLProduct}
  {M : Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
set_option maxHeartbeats 800000 in
theorem decomp_all (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (fa : FiniteLevelHarmonicStatement) (l : AlgebraicWeight₂ (A0 E n)) (sa : GeneralLinearSymmetricSpaceData l.ξ S w)
    (sw : ArchimedeanWeightProperties (fun i => l.a ((A0 E n).φ i)) S w) (hT : g.Th S s₀ fun y => (star y)⁻¹) (h : IsHarm g w s₀ M i I)
    {cor : Submodule ℂ g.π.E → Cusp E (Fin (n + 1)) → Prop} (br : IsSpectralComparison g M i cor) (hS : SimpleTraceFormula.Soft E (n + 1)) (hO : LocalOrbitalIntegralBasics)
    (hL : ∀ (Pi : Cusp E (Fin (n + 1))) w, (Pi.loc w).Sph → trK (Pi.loc w) (UnitaryTraceFormula.one w _) = 1) (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) [IsTwoSidedHaarMeasure μ]
    (W : UnitaryTraceComparison.Half E) : ∃ (σ : ℂ) (ε : Cusp E (Fin (n + 1)) → ℂ), (∀ Pi, ε Pi ≠ 0 ↔ Coh l.a Pi ∧ SphIn Pi) ∧ ∀ τ : ProductTestFunction₅ E (n + 1),
      IsLocallyConstantCompactSupport₂ (fun x => fH W τ (e0 E _ x)) → {Pi | σ * ε Pi * (hex ε).tm W Pi τ ≠ 0}.Finite ∧
      finiteRankTrace₃ (I * opR μ M fun x => fH W τ (e0 E _ x)) = ∑ᶠ Pi, σ * ε Pi * (hex ε).tm W Pi τ := by
  obtain ⟨F1, F2, F3⟩ := fa _ _ _ _ _ _ g S w lg sa.II s₀ _ hT M i I h
  obtain ⟨I₀, hI, act⟩ := I_part h
  let P : Cusp E (Fin (n + 1)) → Submodule ℂ M.Y := fun Pi => ⨆ Z, ⨆ (_ : cor Z Pi), part g i Z
  have Pe : ∀ {Z Pi}, cor Z Pi → P Pi = part g i Z := fun {Z Pi} c =>
    le_antisymm (iSup₂_le fun Z' c' => by rw [br.inj _ _ _ c' c]) (le_iSup₂_of_le (f := fun Z (_ : cor Z Pi) => part g i Z) Z c le_rfl)
  have hE : ∀ Pi, ∃ e : Module.End ℂ M.Y, (∀ x y, e (M.π x y) = M.π x (e y)) ∧ (∀ y, e y ∈ P Pi) ∧ (∀ y ∈ P Pi, e y = y) ∧
      ∀ Pi', Pi ≠ Pi' → ∀ y ∈ P Pi', e y = 0 := fun Pi => by
    by_cases c : ∃ Z, cor Z Pi
    · obtain ⟨Z, c⟩ := c
      obtain ⟨e, a1, a2, a3, a4⟩ := exE h Z (br.irr _ _ c).1
      refine ⟨e, a1, Pe c ▸ a2, Pe c ▸ a3, fun Pi' ne => (iSup₂_le fun Z' c' => ?_ : P Pi' ≤ LinearMap.ker e)⟩
      exact a4 Z' (br.orth _ _ (br.irr _ _ c).1 (br.irr _ _ c').1 fun e => ne (br.fn _ _ _ c (e ▸ c')))
    · refine ⟨0, fun _ _ => by simp, fun _ => zero_mem _, fun y hy => ?_, fun _ _ _ _ => rfl⟩
      exact ((iSup₂_le fun Z c' => (c ⟨Z, c'⟩).elim : P Pi ≤ ⊥) hy).symm
  choose Ep e1 e2 e3 e4 using hE
  have sp : ⨆ Pi, P Pi = ⊤ := top_le_iff.1 (h.span ▸ iSup₂_le fun Z hZ => by
    obtain ⟨Pi, c⟩ := br.ex Z hZ
    exact le_iSup_of_le Pi (Pe c).ge)
  have nc : ∀ Pi, ¬ Coh l.a Pi → Ep Pi * I * Ep Pi = 0 := fun Pi hc => by
    by_contra z
    obtain ⟨y, hy⟩ : ∃ y, Ep Pi (I (Ep Pi y)) ≠ 0 := not_forall.1 fun a => z (LinearMap.ext a)
    obtain ⟨Z, c⟩ : ∃ Z, cor Z Pi := by
      by_contra c
      exact hy ((iSup₂_le fun Z c' => (c ⟨Z, c'⟩).elim : P Pi ≤ ⊥) (e2 Pi _))
    have hZ := (br.irr _ _ c).1
    have a1 : Ep Pi y ∈ part g i Z := by rw [← Pe c]; exact e2 Pi y
    obtain ⟨Pi', c'⟩ := br.ex _ (irrSub_comapIsometry hT hI hZ)
    have m : I (Ep Pi y) ∈ P Pi' := by
      rw [Pe c']; exact act Z hZ.1 _ a1
    obtain rfl : Pi = Pi' := by_contra fun ne => hy (e4 Pi Pi' ne _ m)
    have eq := br.inj _ _ _ c c'
    have conjSelfDual₂ := (br.θ I₀ hI Z Pi c).1 fun z hz => (eq ▸ hz : z ∈ cI I₀ Z)
    have y0 : Ep Pi y ≠ 0 := fun z => hy (by simp [z])
    refine hc ⟨(br.irr _ _ c).2, conjSelfDual₂, wt_of l Pi fun j => ?_⟩
    obtain ⟨X, o, -⟩ := F1 Z hZ
    obtain ⟨c0, c1⟩ := wt_X h lg hZ o y0 a1 hT
    obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := br.occ Z Pi c X o j
    obtain ⟨b1, b2⟩ := sw.wt X c0 c1 j Y oY u₀ u0 φ hφ
    obtain ⟨d1, d2, -⟩ := br.inf Z Pi c X o j Y oY u₀ u0 φ hφ
    exact ⟨d1.trans b1, d2.trans b2⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, ∀ Pi, Coh l.a Pi → ∃ ε : ℂ, (ε ≠ 0 ↔ SphIn Pi) ∧ ∀ τ : ProductTestFunction₅ E (n + 1), IsLocallyConstantCompactSupport₂ (fun x => fH W τ (e0 E _ x)) →
      finiteRankTrace₃ (I * opR μ M (fun x => fH W τ (e0 E _ x)) * Ep Pi) = σ * ε * ∏ᶠ w ∈ W.W, trK (Pi.loc w) (τ.f w) := by
    by_cases hC : ∃ Pi, Coh l.a Pi
    swap
    · exact ⟨0, fun Pi c => (hC ⟨Pi, c⟩).elim⟩
    obtain ⟨Pi₀, c₀⟩ := hC
    obtain ⟨Z₀, h₀⟩ := br.surj Pi₀ c₀.1 c₀.2.1
    obtain ⟨X, o₀, -⟩ := F1 Z₀ (br.irr _ _ h₀).1
    obtain ⟨m, s, ss, fd, F⟩ := F3 X
    refine ⟨s.trace, fun Pi c => ?_⟩
    obtain ⟨Z, hc⟩ := br.surj Pi c.1 c.2.1
    obtain ⟨f0, f1⟩ := F Z (br.irr _ _ hc).1 (br.same Z₀ Z Pi₀ Pi l.a h₀ hc c₀.2.2 c.2.2 X o₀) fun I₁ h₁ => (br.θ I₁ h₁ Z Pi hc).2 c.2.1
    rcases Nat.eq_zero_or_pos m with hm | hm
    · refine ⟨if SphIn Pi then 1 else 0, by simp, fun τ _ => ?_⟩
      have : Ep Pi = 0 := LinearMap.ext fun y => by have := e2 Pi y; rwa [Pe hc, f0 hm] at this
      subst hm
      simp [this, finiteRankTrace_zero]
    obtain ⟨N, k, e, hN, hk, he, ind, Ie, pt⟩ := f1 hm
    have inj : ∀ y ∈ N, e ⟨0, hm⟩ y = 0 → y = 0 := fun y hy ey => by
      have := ind (_root_.Pi.single ⟨0, hm⟩ y) (fun t => by
        by_cases e' : t = ⟨0, hm⟩
        · subst e'; simpa using hy
        · simp [_root_.Pi.single_eq_of_ne e']) (by
          rw [Finset.sum_eq_single ⟨0, hm⟩ (fun b _ hb => by simp [_root_.Pi.single_eq_of_ne hb]) (by simp)]
          simpa using ey)
      simpa using congrFun this ⟨0, hm⟩
    have emb : EmbedsInCochains g M i N Z := ⟨e ⟨0, hm⟩, fun y hy => ⟨by
      rw [pt]; exact Submodule.mem_iSup_of_mem _ ⟨y, hy, rfl⟩, inj y hy, fun x => he _ x y hy⟩⟩
    obtain ⟨ε, a1, a2⟩ := piece' hS hO μ h.hm hN hk Pi.loc (fun w => (LocalCoefficients.locF_holds E _ Pi w).1.1) (hL Pi) (br.loc Z Pi hc N hN emb) W
    refine ⟨ε, a2, fun τ hl => ?_⟩
    rw [part_tr μ lg h.hm hN s e (fun y hy => (hk y hy).1) he ind Ie (by rw [← pt, ← Pe hc]; exact e2 Pi)
      (by rw [← pt, ← Pe hc]; exact e3 Pi) hl, a1, mul_assoc]
  choose! ε h1 h2 using hσ
  refine ⟨σ, fun Pi => if Coh l.a Pi then ε Pi else 0, fun Pi => ?_, fun τ hl => ?_⟩
  · by_cases c : Coh l.a Pi
    · simp only [c, if_true, true_and, h1 Pi c]
    · simp [c]
  have fR : IsFiniteRankMap (opR μ M fun x => fH W τ (e0 E _ x)) := op_fd lg h.hm.2.1 hl
  have cm : ∀ Pi, Commute (opR μ M fun x => fH W τ (e0 E _ x)) (Ep Pi) := fun Pi =>
    LinearMap.ext fun y => (op_map h.hm.1 h.hm.1 hl (Ep Pi) (e1 Pi) y).symm
  obtain ⟨b1, b2⟩ := dec_tr P Ep e3 e4 sp fR cm I
  have key : ∀ Pi, finiteRankTrace₃ (I * opR μ M (fun x => fH W τ (e0 E _ x)) * Ep Pi) =
      σ * (if Coh l.a Pi then ε Pi else 0) * ∏ᶠ w ∈ W.W, trK (Pi.loc w) (τ.f w) := fun Pi => by
    by_cases c : Coh l.a Pi
    · rw [if_pos c, h2 Pi c τ hl]
    · have ee : Ep Pi * Ep Pi = Ep Pi := LinearMap.ext fun y => e3 Pi _ (e2 Pi y)
      rw [if_neg c, mul_zero, zero_mul, ← ee, ← mul_assoc, ftr_mul_comm_of_finiteRank ((fR.l _).r _), mul_assoc I, (cm Pi).eq, ← mul_assoc, ← mul_assoc,
        nc Pi c, zero_mul, finiteRankTrace_zero]
  refine ⟨b1.subset fun Pi hP z => hP ?_, b2.trans (finsum_congr key)⟩
  exact (key Pi).symm.trans (by rw [mul_assoc, z, mul_zero, finiteRankTrace_zero])
end UnitaryTraceFormula.LocalOperatorTraces
end
end
