import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.RestrictedProduct
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent UnitaryTraceFormula UnitaryTraceFormula.FiniteRankTraceDecomposition OrbitalEulerProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace HarmonicModuleDecomposition
section irr
variable {G : Type} [Group G] {M : Rp G}
theorem irr_map {N : Submodule ℂ M.Y} {P : Module.End ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (a : Eqv M P) (ne : N.map P ≠ ⊥) :
    IsIrreducibleSubrepresentation M (N.map P) := by
  refine ⟨ne, IsInvariantSubmodule.map hN.2.1 a, fun N' hle hinv => ?_⟩
  have iv : ∀ g, ∀ y ∈ N ⊓ N'.comap P, M.π g y ∈ N ⊓ N'.comap P := fun g y hy =>
    ⟨hN.2.1 g y hy.1, by show P _ ∈ N'; rw [a g]; exact hinv g _ hy.2⟩
  rcases hN.2.2 _ inf_le_left iv with e | e
  · left
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := hle hz
    have : y ∈ N ⊓ N'.comap P := ⟨hy, hz⟩
    rw [e] at this
    simp [(Submodule.mem_bot ℂ).1 this]
  · right
    refine le_antisymm hle ?_
    rintro _ ⟨y, hy, rfl⟩
    have : y ∈ N ⊓ N'.comap P := by rw [e]; exact hy
    exact this.2
structure IrreducibleDecomposition₂ (M : Rp G) (D : Submodule ℂ M.Y) (A : Type) (N : A → Submodule ℂ M.Y) (e : A → Module.End ℂ M.Y) : Prop where
  irr : ∀ a, IsIrreducibleSubrepresentation M (N a)
  le : ∀ a, N a ≤ D
  eqv : ∀ a, Eqv M (e a)
  mem : ∀ a y, e a y ∈ N a
  sum : ∀ (W : Submodule ℂ M.Y) [FiniteDimensional ℂ W], ∃ t : Finset A, ∀ y ∈ W, y ∈ D → ∑ a ∈ t, e a y = y
theorem exists_irreducibleDecomposition (h : IsSemisimpleRepresentation₂ M) {D : Submodule ℂ M.Y} {P : Module.End ℂ M.Y} (a : Eqv M P) (hP : ∀ y, P y ∈ D)
    (hD : ∀ y ∈ D, P y = y) : ∃ (A : Type) (N : A → Submodule ℂ M.Y) (e : A → Module.End ℂ M.Y), IrreducibleDecomposition₂ M D A N e := by
  obtain ⟨s, p, d⟩ := ex_dec h
  refine ⟨{i : s // i.1.map P ≠ ⊥}, fun i => i.1.1.map P, fun i => P * p i.1,
    ⟨fun i => irr_map (d.irr i.1) a i.2, ?_, fun i => a.mul (d.eqv i.1), fun i y => ⟨p i.1 y, d.mem _ y, rfl⟩, ?_⟩⟩
  · rintro i _ ⟨y, -, rfl⟩; exact hP y
  · intro W _
    refine ⟨(d.fin W).toFinset.subtype _, fun y hy hyD => ?_⟩
    have e1 := Finset.sum_subtype_eq_sum_filter (s := (d.fin W).toFinset) (f := fun i => P (p i y))
      (p := fun i : s => i.1.map P ≠ ⊥)
    have e2 : ∑ i ∈ (d.fin W).toFinset with i.1.map P ≠ ⊥, P (p i y) = ∑ i ∈ (d.fin W).toFinset, P (p i y) :=
      Finset.sum_filter_of_ne fun i _ hne e => hne ((Submodule.mem_bot ℂ).1 (e ▸ ⟨p i y, d.mem i y, rfl⟩))
    have e3 := d.sum' (d.fin W).toFinset (y := y) fun i hi => by
      by_contra hc
      exact hi ((d.fin W).mem_toFinset.2 ⟨y, hy, hc⟩)
    refine e1.trans (e2.trans ?_)
    rw [← map_sum, e3, hD y hyD]
end irr
section loc
variable {H G1 : Type} [Group H] [Group G1] {j1 : G1 →* H} {p : H →* G1} {M : Rp H} {ρ : Rp G1}
def spn (M : Rp H) (p : H →* G1) (φ : ρ.Y →ₗ[ℂ] M.Y) (X : Submodule ℂ ρ.Y) : Submodule ℂ M.Y :=
  Submodule.span ℂ {m | ∃ b, p b = 1 ∧ ∃ z ∈ X, m = M.π b (φ z)}
theorem irreducible_le_span_translates (pj : ∀ a, p (j1 a) = a) (comm : ∀ a b, p b = 1 → j1 a * b = b * j1 a) {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N)
    (φ : ρ.Y →ₗ[ℂ] M.Y) (φ0 : φ ≠ 0) (φN : ∀ y, φ y ∈ N) (φe : ∀ a y, φ (ρ.π a y) = M.π (j1 a) (φ y)) :
    N ≤ spn M p φ ⊤ := by
  have le : spn M p φ ⊤ ≤ N := Submodule.span_le.2 (by rintro _ ⟨b, -, z, -, rfl⟩; exact hN.2.1 b _ (φN z))
  have iv : ∀ g, ∀ y ∈ spn M p φ ⊤, M.π g y ∈ spn M p φ ⊤ := fun g y hy => by
    have : spn M p φ ⊤ ≤ (spn M p φ ⊤).comap (M.π g) := Submodule.span_le.2 (by
      rintro _ ⟨b, hb, z, -, rfl⟩
      refine Submodule.subset_span ⟨(j1 (p g))⁻¹ * g * b, by simp [pj, hb], ρ.π (p g) z, trivial, ?_⟩
      have c := comm (p g) ((j1 (p g))⁻¹ * g * b) (by simp [pj, hb])
      rw [φe]
      show M.π g (M.π b (φ z)) = _
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      congr 2
      rw [← c]; group)
    exact this hy
  rcases hN.2.2 _ le iv with e | e
  · refine (φ0 (LinearMap.ext fun z => ?_)).elim
    have : φ z ∈ spn M p φ ⊤ := Submodule.subset_span ⟨1, map_one p, z, trivial, by simp⟩
    rw [e] at this
    simpa using this
  · exact e.ge
variable [TopologicalSpace G1] [IsTopologicalGroup G1]
theorem fix_mem (comm : ∀ a b, p b = 1 → j1 a * b = b * j1 a) (hs : SymplecticTransfer.Smooth ρ.π) (hM : SymplecticTransfer.Smooth (M.π.comp j1))
    {K : Subgroup G1} (hK : IsCompact (K : Set G1)) (φ : ρ.Y →ₗ[ℂ] M.Y) (φe : ∀ a y, φ (ρ.π a y) = M.π (j1 a) (φ y))
    {y : M.Y} (hy : y ∈ spn M p φ ⊤) (hf : ∀ k ∈ K, M.π (j1 k) y = y) : y ∈ spn M p φ (SymplecticTransfer.LB.fx ρ.π K) := by
  obtain ⟨P, h1, h2⟩ := SymplecticTransfer.LB.exists_proj hM hK
  have cm : ∀ a b, p b = 1 → ∀ m, M.π (j1 a) (M.π b m) = M.π b (M.π (j1 a) m) := fun a b hb m => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, comm a b hb]
  have main : spn M p φ ⊤ ≤ (spn M p φ (SymplecticTransfer.LB.fx ρ.π K)).comap ((SymplecticTransfer.LB.fx (M.π.comp j1) K).subtype ∘ₗ P) :=
    Submodule.span_le.2 (by
      rintro _ ⟨b, hb, z, -, rfl⟩
      obtain ⟨e, he, hc⟩ := SymplecticTransfer.LB.mean hs hK z (A := K) fun j hj => ⟨j, hj, rfl⟩
      have cvm : SymplecticTransfer.LB.cv ρ.π K ≤ (SymplecticTransfer.LB.cv (M.π.comp j1) K).comap (M.π b ∘ₗ φ) := SymplecticTransfer.LB.coinvariantsKer_le₂ fun a ha ξ => by
        show M.π b (φ (ρ.π a ξ - ξ)) ∈ SymplecticTransfer.LB.cv (M.π.comp j1) K
        rw [map_sub, map_sub, φe]
        rw [← cm a b hb]
        exact SymplecticTransfer.LB.action_sub_mem_coinvariantsKer (π := M.π.comp j1) ha _
      have e0 := h2 _ (cvm hc)
      have fxm : M.π b (φ e) ∈ SymplecticTransfer.LB.fx (M.π.comp j1) K := fun a ha => by
        show M.π (j1 a) _ = _
        rw [cm a b hb, ← φe, he a ha]
      have e1 : P (M.π b (φ z)) = ⟨_, fxm⟩ := by
        have : P (M.π b (φ e)) - P (M.π b (φ z)) = 0 := by
          rw [← map_sub]; simpa [map_sub] using e0
        rw [← sub_eq_zero.1 this]; exact h1 ⟨_, fxm⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      show ((P (M.π b (φ z))).1) ∈ _
      rw [e1]
      exact Submodule.subset_span ⟨b, hb, e, he, rfl⟩)
  have := main hy
  have e : ((SymplecticTransfer.LB.fx (M.π.comp j1) K).subtype ∘ₗ P) y = y := congrArg Subtype.val (h1 ⟨y, hf⟩)
  rw [Submodule.mem_comap, e] at this
  exact this
omit [TopologicalSpace G1] [IsTopologicalGroup G1] in
theorem sum_action_eq_smul_of_mem_spn (comm : ∀ a b, p b = 1 → j1 a * b = b * j1 a) (φ : ρ.Y →ₗ[ℂ] M.Y) (φe : ∀ a y, φ (ρ.π a y) = M.π (j1 a) (φ y))
    {X : Submodule ℂ ρ.Y} {I : Type} (t : Finset I) (f : I → G1) (c : ℂ) (hc : ∀ z ∈ X, ∑ i ∈ t, ρ.π (f i) z = c • z)
    {y : M.Y} (hy : y ∈ spn M p φ X) : ∑ i ∈ t, M.π (j1 (f i)) y = c • y := by
  let A : Module.End ℂ M.Y := ∑ i ∈ t, M.π (j1 (f i))
  have : spn M p φ X ≤ LinearMap.eqLocus A (c • LinearMap.id) := Submodule.span_le.2 (by
    rintro _ ⟨b, hb, z, hz, rfl⟩
    show A _ = c • _
    have e : ∀ i, M.π (j1 (f i)) (M.π b (φ z)) = M.π b (φ (ρ.π (f i) z)) := fun i => by
      rw [φe, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, comm _ b hb]
    simp only [A, LinearMap.sum_apply, e]
    rw [← map_sum, ← map_sum, hc z hz, map_smul, map_smul]; rfl)
  simpa [A, LinearMap.sum_apply] using this hy
omit [TopologicalSpace G1] [IsTopologicalGroup G1] in
theorem exists_ne_zero_of_mem_span_translates (φ : ρ.Y →ₗ[ℂ] M.Y) {X : Submodule ℂ ρ.Y} {y : M.Y} (hy : y ∈ spn M p φ X) (h0 : y ≠ 0) : ∃ z ∈ X, z ≠ 0 := by
  by_contra hc'
  have hc : ∀ z ∈ X, z = 0 := fun z hz => by_contra fun h => hc' ⟨z, hz, h⟩
  have : spn M p φ X ≤ ⊥ := Submodule.span_le.2 (by
    rintro _ ⟨b, hb, z, hz, rfl⟩
    simp [hc z hz])
  exact h0 ((Submodule.mem_bot ℂ).1 (this hy))
end loc
section glob
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem sum_localEmbedding_eq_smul (u : UnitaryTwoTwo E) (hS : SimpleTraceFormula.Soft E 4) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M Y)
    {w : Pl E} (hw : cP w ≠ w) {ρ : Rp (GLv (Fin 4) w)} (hρ : IsSplitLocalComponent u.q M Y w ρ) {I : Type} (t : Finset I)
    (f : I → GLv (Fin 4) w) (c : ℂ) (hc : ρ.Sph → ∀ z ∈ SymplecticTransfer.LB.fx ρ.π (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)), ∑ i ∈ t, ρ.π (f i) z = c • z)
    {y : M.Y} (hy : y ∈ Y) (hf : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), M.π (jj u.q hw k) y = y) :
    ∑ i ∈ t, M.π (jj u.q hw (f i)) y = c • y := by
  by_cases h0 : y = 0
  · simp [h0]
  obtain ⟨s, ir, φ, φ0, φN, φe⟩ := (loc_iff u.q M Y hw ρ).1 hρ
  have sp := spl u.q hS hw
  have h1 := irreducible_le_span_translates (j1 := jj u.q hw) (p := PP u.q w) sp.pj sp.comm hN φ φ0 φN φe hy
  have h2 := fix_mem sp.comm s (smooth_restrict₂ hM.1 (continuous_splitPlaceEmbedding u.q hw)) SymplecticTransfer.integralGLSubgroup_compact φ φe h1 hf
  obtain ⟨z, hz, z0⟩ := exists_ne_zero_of_mem_span_translates φ h2 h0
  exact sum_action_eq_smul_of_mem_spn sp.comm φ φe t f c (hc ⟨z, z0, hz⟩) h2
theorem m_eq (u : UnitaryTwoTwo E) {w : Pl E} (hw : cP w ≠ w) {j : GLv (Fin 4) w →* UUa E} (hj : IsUnitaryLocalEmbedding w j) (a : GLv (Fin 4) w) :
    u.ef.symm (j a) = jj u.q hw (SimpleTraceFormula.cp w u.q.x₀ * a * (SimpleTraceFormula.cp w u.q.x₀)⁻¹) :=
  eq_of_PP_eq_of_ne_cP u.q w hw fun v hv => by
    rw [localProjection_eq, u.qe]
    simp only [ContinuousMulEquiv.apply_symm_apply]
    by_cases e : v = w
    · subst e; rw [hj.self, PP_jj_self]
    · rw [hj.other a v e hv, PP_jj_eq_one_of_ne u.q hw _ e hv]; simp
abbrev FiniteAdelicUnitaryAction₂ (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) : Representation ℂ (UUa E) M.Y := M.π.comp u.ef.symm.toMulEquiv.toMonoidHom
theorem act_lift (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (t : MonoidAlgebra ℂ (UUa E)) :
    M.π.asAlgebraHom (IsotypicHarmonicDegree.lift u t) = (FiniteAdelicUnitaryAction₂ u M).asAlgebraHom t := by
  induction t using MonoidAlgebra.induction_on with
  | of g =>
    simp [IsotypicHarmonicDegree.lift, MonoidAlgebra.of, MonoidAlgebra.mapDomain_single]
    rfl
  | add a b ha hb => simp only [IsotypicHarmonicDegree.lift, MonoidAlgebra.mapDomain_add, map_add] at *; rw [ha, hb]
  | smul c a ha => simp only [IsotypicHarmonicDegree.lift, MonoidAlgebra.mapDomain_smul, map_smul] at *; rw [ha]
theorem act_sum (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) {I : Type} (F : Finset I) (g : I → UUa E) (y : M.Y) :
    M.π.asAlgebraHom (IsotypicHarmonicDegree.lift u (∑ i ∈ F, MonoidAlgebra.single (g i) 1)) y = ∑ i ∈ F, M.π (u.ef.symm (g i)) y := by
  rw [act_lift, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Representation.asAlgebraHom_single]
  rfl
theorem dbl_sum {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) (K : Subgroup H) (δ : H) (fin : (UnitaryTraceComparison.dc K δ).Finite) :
    ArithmeticGroupCohomology.dbl ℂ j K δ = ∑ c ∈ fin.toFinset, MonoidAlgebra.single (j c.out) 1 := by
  have e : MulAction.orbit K (δ : H ⧸ K) = UnitaryTraceComparison.dc K δ := Set.ext fun c => by
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k.1, k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
  rw [ArithmeticGroupCohomology.dbl, e, finsum_mem_eq_finite_toFinset_sum _ fin]
theorem sph_act (u : UnitaryTwoTwo E) (hS : SimpleTraceFormula.Soft E 4) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M Y)
    {w : Pl E} (hw : cP w ≠ w) {ρ : Rp (GLv (Fin 4) w)} (hρ : IsSplitLocalComponent u.q M Y w ρ) {j : GLv (Fin 4) w →* UUa E} (hj : IsUnitaryLocalEmbedding w j)
    {n : ℕ} {c : ℂ} (hev : ρ.Sph → ∀ z ∈ fx ρ (Kw w 4), hk ρ (Kw w 4) (tk w 4 n) z = c • z)
    {y : M.Y} (hy : y ∈ Y) (hf : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), M.π (u.ef.symm (j k)) y = y) :
    M.π.asAlgebraHom (IsotypicHarmonicDegree.lift u (ArithmeticGroupCohomology.dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (tk w 4 n))) y = c • y := by
  have hX : SimpleTraceFormula.cp w u.q.x₀ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := u.x0 w
  have fin : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (tk w 4 n)).Finite := _root_.UnitaryTraceComparison.Gl.finite_doubleCoset_of_compact_open SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact _
  rw [dbl_sum _ _ _ fin, act_sum]
  simp only [m_eq u hw hj]
  refine sum_localEmbedding_eq_smul u hS hM hN hw hρ fin.toFinset (fun c' => SimpleTraceFormula.cp w u.q.x₀ * c'.out * (SimpleTraceFormula.cp w u.q.x₀)⁻¹) c
    (fun sp z hz => ?_) hy fun k hk' => ?_
  · have h1 := hev sp z (mem_fx_iff₂.2 hz)
    rw [hk, finsum_mem_eq_finite_toFinset_sum _ fin] at h1
    have e : ∀ c' : GLv (Fin 4) w ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), ρ.π (SimpleTraceFormula.cp w u.q.x₀ * c'.out * (SimpleTraceFormula.cp w u.q.x₀)⁻¹) z =
        ρ.π (SimpleTraceFormula.cp w u.q.x₀) (ρ.π c'.out z) := fun c' => by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hz _ (inv_mem hX)]
    simp only [e]
    rw [← map_sum, h1, map_smul, hz _ hX]
  · have := hf ((SimpleTraceFormula.cp w u.q.x₀)⁻¹ * k * SimpleTraceFormula.cp w u.q.x₀) (mul_mem (mul_mem (inv_mem hX) hk') hX)
    rw [m_eq u hw hj] at this
    simpa [mul_assoc] using this
theorem symm_mem_level₂ (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {x : UUa E} (hx : x ∈ L.K) : u.ef.symm x ∈ (u.lev L).K := by
  show u.ef (u.ef.symm x) ∈ L.K
  rw [ContinuousMulEquiv.apply_symm_apply]; exact hx
theorem lev_chi (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {x : UUa E} (hx : x ∈ L.K) :
    ((u.lev L).χ ⟨u.ef.symm x, symm_mem_level₂ u hx⟩ : ℂ) = (L.χ ⟨x, hx⟩ : ℂ) := by
  show (L.χ ⟨u.ef (u.ef.symm x), _⟩ : ℂ) = _
  congr 3
  exact ContinuousMulEquiv.apply_symm_apply _ _
theorem ideal_act (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y)
    {x : MonoidAlgebra ℂ (UUa E)} (hx : x ∈ L.ideal) : M.π.asAlgebraHom (IsotypicHarmonicDegree.lift u x) y = 0 := by
  rw [act_lift]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have := hy ⟨u.ef.symm k.1, symm_mem_level₂ u k.2⟩
    rw [lev_chi u k.2] at this
    simp [Representation.asAlgebraHom_single, map_sub]
    exact sub_eq_zero.2 this
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
theorem op_act (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y)
    {x x' : MonoidAlgebra ℂ (UUa E)} (hx : x - x' ∈ L.ideal) :
    M.π.asAlgebraHom (IsotypicHarmonicDegree.lift u x) y = M.π.asAlgebraHom (IsotypicHarmonicDegree.lift u x') y := by
  have := ideal_act u hy hx
  rw [act_lift, map_sub, LinearMap.sub_apply, ← act_lift, ← act_lift, sub_eq_zero] at this
  exact this
def degreeSubmodule₂ (u : UnitaryTwoTwo E) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ) : Submodule ℂ M.Y where
  carrier := {y | HasDegree₂ k (h y)}
  add_mem' ha hb x P hP := by simp [map_add, ha x P hP, hb x P hP]
  zero_mem' x P hP := by simp
  smul_mem' c y hy x P hP := by simp [map_smul, hy x P hP]
section hm
variable {u : UnitaryTwoTwo E} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i : M.Y →ₗ[ℂ] (Finset u.ι × Unit → u.g.π.E)} {I : Module.End ℂ M.Y}
  {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι}
theorem deg_inv (H : u.HarmonicModuleData M i I h) (k : ℕ) : IsInvariantSubmodule M (degreeSubmodule₂ u h k) := fun g y hy x P hP => by
  rw [H.rep.eqv]; exact hy _ P hP
theorem ex_deg (H : u.HarmonicModuleData M i I h) (k : ℕ) : ∃ P : Module.End ℂ M.Y, Eqv M P ∧ (∀ y, P y ∈ degreeSubmodule₂ u h k) ∧
    ∀ y ∈ degreeSubmodule₂ u h k, P y = y := by
  choose f hf using fun y => H.cmpt y k
  have inj := H.rep.inj
  refine ⟨{ toFun := f, map_add' := fun a b => inj ?_, map_smul' := fun c a => inj ?_ }, fun g y => inj ?_,
    fun y x P hP => ?_, fun y hy => inj ?_⟩
  · funext x P
    simp only [map_add, hf]
    by_cases e : P.card = k <;> simp [e]
  · funext x P
    simp only [map_smul, hf, RingHom.id_apply]
    by_cases e : P.card = k <;> simp [e]
  · funext x P
    show h (f _) x P = h (M.π g (f y)) x P
    rw [H.rep.eqv, hf, hf]
    simp only [H.rep.eqv]
  · show h (f y) x P = 0
    rw [hf]; simp [hP]
  · show h (f y) = h y
    rw [hf]
    funext x P
    by_cases e : P.card = k
    · simp [e]
    · simp [e, hy x P e]
theorem ex_dec_deg (H : u.HarmonicModuleData M i I h) (hM : IsSmoothAdmissibleUnitarisable M) (k : ℕ) :
    ∃ (A : Type) (N : A → Submodule ℂ M.Y) (e : A → Module.End ℂ M.Y), IrreducibleDecomposition₂ M (degreeSubmodule₂ u h k) A N e := by
  obtain ⟨P, a, b, c⟩ := ex_deg H k
  exact exists_irreducibleDecomposition (ss u.unitaryFiniteAdelicGroupProperty hM) a b c
end hm
theorem fd_iso {G : Type} [Group G] [TopologicalSpace G] {L : ArithmeticGroupCohomology.Level ℂ G} (hO : OpenLev L) {M : Rp G} (hM : IsSmoothAdmissibleUnitarisable M) :
    ∃ W : Submodule ℂ M.Y, FiniteDimensional ℂ W ∧ ∀ y, IsIsotypicVector L M y → y ∈ W := by
  obtain ⟨-, J, hJo, -, hle, h1⟩ := hO
  obtain ⟨W, fd, hW⟩ := hM.2.1.2 J hJo
  refine ⟨W, fd, fun y hy => hW y fun g hg => ?_⟩
  rw [hy ⟨g, hle hg⟩, h1 g hg]; simp
theorem iso_eqv {G : Type} [Group G] {L : ArithmeticGroupCohomology.Level ℂ G} {M : Rp G} {e : Module.End ℂ M.Y} (a : Eqv M e) {y : M.Y} (hy : IsIsotypicVector L M y) :
    IsIsotypicVector L M (e y) := fun g => by rw [← a, hy g, map_smul]
theorem fix_lev (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {S : Finset (Pl E)} (hL : ProductLevelTwoTwo L S) {w : Pl E} (hw : cP w ≠ w) (hwS : w ∉ S)
    {j : GLv (Fin 4) w →* UUa E} (hj : IsUnitaryLocalEmbedding w j) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) :
    ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), M.π (u.ef.symm (j k)) y = y := by
  intro k hk'
  obtain ⟨J, hJ, hK, hJS⟩ := hL.prod
  obtain ⟨J', hJ', hJS', hχ⟩ := hL.ker
  have hc : cP w ∉ S := fun h => hwS (by have := (hL.split _ h).2; rwa [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at this)
  have hX : SimpleTraceFormula.cp w u.q.x₀ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := u.x0 w
  have hXc : SimpleTraceFormula.cp (cP w) u.q.x₀ ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin 4) := u.x0 (cP w)
  have c3 : unitaryComponent (cP w) (j k) ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin 4) := by
    have e := PP_conjugate_place_eq_Jm u.q (w := w) rfl (u.ef.symm (j k))
    rw [localProjection_eq, localProjection_eq, u.qe, u.qe] at e
    simp only [ContinuousMulEquiv.apply_symm_apply, hj.self] at e
    have h1 : SimpleTraceFormula.cp (cP w) u.q.x₀ * unitaryComponent (cP w) (j k) * (SimpleTraceFormula.cp (cP w) u.q.x₀)⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin 4) :=
      e ▸ conjugateTransposeInverse_mem_maximalCompact rfl (mul_mem (mul_mem hX hk') (inv_mem hX))
    have h2 := mul_mem (mul_mem (inv_mem hXc) h1) hXc
    simpa [mul_assoc] using h2
  have mem : ∀ J : ∀ v : Pl E, Subgroup (GLv (Fin 4) v), (∀ v ∉ S, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 4)) → j k ∈ unitaryProductLevel₃ J := fun J hJ => by
    refine Subgroup.mem_iInf.2 fun v => ?_
    by_cases e : v = w
    · subst e; show unitaryComponent v (j k) ∈ J v
      rw [hj.self, hJ v hwS]; exact hk'
    by_cases e' : v = cP w
    · subst e'; show unitaryComponent _ (j k) ∈ J _
      rw [hJ _ hc]; exact c3
    · show unitaryComponent v (j k) ∈ J v
      rw [hj.other k v e e']; exact one_mem _
  have m1 : j k ∈ L.K := hK ▸ mem J hJS
  have := hy ⟨_, symm_mem_level₂ u m1⟩
  rw [lev_chi u m1, hχ ⟨j k, m1⟩ (mem J' hJS')] at this
  simpa using this
theorem soft_of (hI : UnitaryTraceFormula.SpectralInputs) (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : SimpleTraceFormula.Soft E 4 := hI.1.2.2.2.1 E 4
theorem loc_ex (hI : UnitaryTraceFormula.SpectralInputs) (u : UnitaryTwoTwo E) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M Y)
    {w : Pl E} (hw : cP w ≠ w) : (∃ ρ, IsSplitLocalComponent u.q M Y w ρ ∧ SymplecticTransfer.Admis ρ.π) ∧
      ∀ ρ ρ', IsSplitLocalComponent u.q M Y w ρ → IsSplitLocalComponent u.q M Y w ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  uq u.q (soft_of hI E) hM hN hw
theorem hecke_spherical_eq_satake_smul (hI : UnitaryTraceFormula.SpectralInputs) {w : Pl E} {ρ : Rp (GLv (Fin 4) w)} (g : ρ.Good) {n : ℕ} (hn : n ≤ 4) (sp : ρ.Sph) :
    ∀ z ∈ fx ρ (Kw w 4), hk ρ (Kw w 4) (tk w 4 n) z = ev w 4 n (AutomorphicTensorProduct.sat ρ) • z := by
  obtain ⟨h0, hH, -, -, -, -, -, hL, -⟩ := hI
  have := (hL h0.2.2.1 hH E 4 w (by norm_num) ρ g).2.2.2.2.2.2.2 sp
  exact fun z hz => this.2.2.2.2.1 z hz n hn
theorem sph_eig (hI : UnitaryTraceFormula.SpectralInputs) (u : UnitaryTwoTwo E) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M Y)
    {w : Pl E} (hw : cP w ≠ w) {ρ : Rp (GLv (Fin 4) w)} (hρ : IsSplitLocalComponent u.q M Y w ρ) {j : GLv (Fin 4) w →* UUa E} (hj : IsUnitaryLocalEmbedding w j)
    {n : ℕ} (hn : n ≤ 4) {y : M.Y} (hy : y ∈ Y) (hf : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), M.π (u.ef.symm (j k)) y = y) :
    M.π.asAlgebraHom (IsotypicHarmonicDegree.lift u (ArithmeticGroupCohomology.dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (tk w 4 n))) y = ev w 4 n (AutomorphicTensorProduct.sat ρ) • y :=
  sph_act u (soft_of hI E) hM hN hw hρ hj (hecke_spherical_eq_satake_smul hI hρ.1 hn) hy hf
end glob
end HarmonicModuleDecomposition
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent UnitaryTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace HarmonicModuleDecomposition
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def inS (u : UnitaryTwoTwo E) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ) :
    Submodule ℂ M.Y where
  carrier := {y | IsotypicHarmonicDegree.InV u L h k y}
  add_mem' {y z} hy hz := ⟨fun g => by simp [hy.1 g, hz.1 g, smul_add], (degreeSubmodule₂ u h k).add_mem hy.2 hz.2⟩
  zero_mem' := ⟨fun g => by simp, (degreeSubmodule₂ u h k).zero_mem⟩
  smul_mem' c y hy := ⟨fun g => by simp [hy.1 g, smul_comm c], (degreeSubmodule₂ u h k).smul_mem c hy.2⟩
theorem semis_at (hI : UnitaryTraceFormula.SpectralInputs) (u : UnitaryTwoTwo E) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i I h} (H : u.HarmonicModuleData M i I h) (hM : IsSmoothAdmissibleUnitarisable M)
    {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (hL : ProductLevelTwoTwo L S)
    (hO : OpenLev (u.lev L)) (k : ℕ) : ∃ s : Finset M.Y, (∀ y ∈ s, IsotypicHarmonicDegree.InV u L h k y) ∧
    (∀ y ∈ s, ∀ t w n, w ∉ S → SphOp a w n t → ∃ z : ℂ, M.π.asAlgebraHom (IsotypicHarmonicDegree.lift u (a.op t)) y = z • y) ∧
    ∀ y, IsotypicHarmonicDegree.InV u L h k y → ∃ z : M.Y → ℂ, y = ∑ y' ∈ s, z y' • y' := by
  obtain ⟨A, N, e, d⟩ := ex_dec_deg H hM k
  obtain ⟨W, fd, hW⟩ := fd_iso hO hM
  obtain ⟨t, ht⟩ := d.sum W
  have le : inS u L h k ≤ W := fun y hy => hW y hy.1
  have fv : FiniteDimensional ℂ (inS u L h k) := Submodule.finiteDimensional_of_le le
  let b := Module.finBasis ℂ (inS u L h k)
  let s : Finset M.Y := (t ×ˢ Finset.univ).image fun p => e p.1 (b p.2).1
  have inv : ∀ x c, IsotypicHarmonicDegree.InV u L h k (e x (b c).1) := fun x c => ⟨iso_eqv (d.eqv x) (b c).2.1, d.le x (d.mem x _)⟩
  have sub : ∀ y, IsotypicHarmonicDegree.InV u L h k y → y ∈ Submodule.span ℂ (s : Set M.Y) := fun y hy => by
    rw [← ht y (hW y hy.1) hy.2]
    refine Submodule.sum_mem _ fun x hx => ?_
    have e2 : y = ∑ c, b.repr ⟨y, hy⟩ c • (b c).1 := by
      have := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [e2, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, c), by simp [hx], rfl⟩)))
  refine ⟨s, ?_, ?_, fun y hy => ?_⟩
  · intro y hy
    obtain ⟨⟨x, c⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact inv x c
  · intro y hy t' w n hwS hsp
    obtain ⟨⟨x, c⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hw, hn, j, hj, hm⟩ := hsp
    obtain ⟨⟨ρ, hρ, -⟩, -⟩ := loc_ex hI u hM (d.irr x) hw
    refine ⟨ev w 4 n (AutomorphicTensorProduct.sat ρ), ?_⟩
    rw [op_act u (inv x c).1 hm]
    exact sph_eig hI u hM (d.irr x) hw hρ hj hn (d.mem x _) (fix_lev u hL hw hwS hj (inv x c).1)
  · obtain ⟨f, -, e⟩ := Submodule.mem_span_finset.1 (sub y hy)
    exact ⟨f, e.symm⟩
theorem semis : IsotypicHarmonicDegree.SphericalEigenvectorSpanning := by
  intro hy E _ _ bs u M i I h H hM _ L S T _ _ a hL _ k
  obtain ⟨h0, -, -, -, -, -, -, -, -, -, -, hOk, -, -, hI, -, -, -, -, -, -, hMe, -, -, -, hLoc⟩ := hy
  exact semis_at hI u H hM a hL ((hOk hI.1 hMe hLoc E bs.1.1 u).2 L S hL).1 k
end HarmonicModuleDecomposition
theorem semisP_holds : IsotypicHarmonicDegree.SphericalEigenvectorSpanning := HarmonicModuleDecomposition.semis
end LocallySymmetricDeRham
end
end
