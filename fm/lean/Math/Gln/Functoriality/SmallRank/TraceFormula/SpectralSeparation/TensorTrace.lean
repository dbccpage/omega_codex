import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TensorProductTrace
open LocalHarmonicAnalysis SymplecticTransfer
section lin
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem finiteRankTrace_of_range_eigenline (D : Module.End ℂ V) {t : V} (ht : t ≠ 0) (h : ∀ x, D x ∈ Submodule.span ℂ {t}) {c : ℂ}
    (hc : D t = c • t) : FiniteDimensional ℂ (LinearMap.range D) ∧ finiteRankTrace₃ D = c := by
  refine ⟨Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {t}) (by rintro _ ⟨x, rfl⟩; exact h x), ?_⟩
  rw [SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ D _ h]
  have : D.restrict (fun x _ => h x) = c • LinearMap.id := by
    ext ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [LinearMap.restrict_apply, hc, smul_comm r c]
  rw [this, map_smul, LinearMap.trace_id, finrank_span_singleton ht]
  simp
end lin
section core
variable {H : Type} [Group H] [TopologicalSpace H] {π : UnitaryContinuousRep H} {Z : Submodule ℂ π.E}
theorem dens (hZ : π.IrrSub Z) {v : π.E} (hv : v ∈ Z) (h0 : v ≠ 0) {S : Submodule ℂ π.E}
    (hS : IsClosed (S : Set π.E)) (h : ∀ x, π.ρ x v ∈ S) : Z ≤ S := by
  have e := (hZ.2.2 _ (UnitaryContinuousRep.cyc_le hZ.1 hv) (π.cyc_ci _)).resolve_left fun e => h0 (by simpa [e] using π.mem_cyc v)
  rw [← e]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact h g)) hS
variable {G₀ B : Type} [Group G₀] [TopologicalSpace G₀] [Group B] [TopologicalSpace B] {j1 : G₀ →* H} {j2 : B →* H}
  {X : URep G₀}
theorem hom_tw (f : Gen2 j1 j2) {T : X.E →L[ℂ] π.E} (hT : T ∈ BoundedIntertwiners X π j1) (b : B) :
    (π.L (j2 b)) ∘L T ∈ BoundedIntertwiners X π j1 := fun g u => by
  show π.ρ _ (T _) = π.ρ _ (π.ρ _ (T u))
  rw [hT g u, ← π.mul, ← π.mul, f.comm]
theorem hom_Q {Q : π.E →L[ℂ] π.E} (ha : ∀ a v, Q (π.ρ (j1 a) v) = π.ρ (j1 a) (Q v)) {T : X.E →L[ℂ] π.E}
    (hT : T ∈ BoundedIntertwiners X π j1) : Q ∘L T ∈ BoundedIntertwiners X π j1 := fun g u => by
  show Q (T _) = π.ρ _ (Q (T u))
  rw [hT g u, ha]
theorem ex_T (f : Gen2 j1 j2) (hZ : π.IrrSub Z) (hX : Has X π j1 Z) {Q : π.E →L[ℂ] π.E}
    (ha : ∀ a v, Q (π.ρ (j1 a) v) = π.ρ (j1 a) (Q v)) (hd : ∃ v ∈ Z, Q v ≠ 0) :
    ∃ T ∈ BoundedIntertwiners X π j1, ∃ u, Q (T u) ≠ 0 := by
  by_contra n
  push Not at n
  obtain ⟨T, hT, h0, hm⟩ := hX
  obtain ⟨u, hu⟩ : ∃ u, T u ≠ 0 := by
    by_contra c; push Not at c; exact h0 (ContinuousLinearMap.ext c)
  obtain ⟨v, hv, hq⟩ := hd
  refine hq (dens hZ (hm u) hu (S := LinearMap.ker (Q : π.E →ₗ[ℂ] π.E))
    (isClosed_eq Q.continuous continuous_const) (fun x => ?_) hv)
  obtain ⟨a, b, rfl⟩ := f.surj x
  show Q (π.ρ _ _) = 0
  rw [π.mul, ha, show Q (π.ρ (j2 b) (T u)) = 0 from n _ (hom_tw f hT b) u, map_zero]
theorem core (f : Gen2 j1 j2) (hZ : π.IrrSub Z) (hX : Has X π j1 Z) (hM : ∀ T ∈ BoundedIntertwiners X π j1, ∀ u, T u ∈ Z)
    {Q : π.E →L[ℂ] π.E} (ha : ∀ a v, Q (π.ρ (j1 a) v) = π.ρ (j1 a) (Q v)) (hd : ∃ v ∈ Z, Q v ≠ 0)
    (hs : ∀ b, ∃ s : ℂ, ∀ v ∈ Z, Q (π.ρ (j2 b) (Q v)) = s • Q v) {c : ℂ} (hc : ∀ v ∈ Z, Q (Q v) = c • Q v)
    (hA : ∀ g, Commute Q ((π.comp j1 f.c1).L g)) :
    FiniteDimensional ℂ (LinearMap.range (onM X (π.comp j1 f.c1) Q hA)) ∧ finiteRankTrace₃ (onM X (π.comp j1 f.c1) Q hA) = c := by
  obtain ⟨T₀, hT₀, u₀, hu₀⟩ := ex_T f hZ hX ha hd
  let T₁ : X.E →L[ℂ] π.E := Q ∘L T₀
  have hT₁ : T₁ ∈ BoundedIntertwiners X π j1 := hom_Q ha hT₀
  have hu₁ : T₁ u₀ ≠ 0 := hu₀
  let C : Submodule ℂ π.E := (LinearMap.range (T₁ : X.E →ₗ[ℂ] π.E))ᗮ
  have hR : ∀ u, T₁ u ∈ Cᗮ := fun u => Submodule.le_orthogonal_orthogonal _ ⟨u, rfl⟩
  have key : ∀ v ∈ Z, Q v ∈ Cᗮ := by
    refine dens hZ (hM _ hT₁ u₀) hu₁ (S := Cᗮ.comap (Q : π.E →ₗ[ℂ] π.E))
      ((Submodule.isClosed_orthogonal C).preimage Q.continuous) fun x => ?_
    obtain ⟨a, b, rfl⟩ := f.surj x
    obtain ⟨s, hs⟩ := hs b
    show Q (π.ρ _ (Q (T₀ u₀))) ∈ Cᗮ
    rw [π.mul, ha, hs _ (hM _ hT₀ u₀), map_smul, show Q (T₀ u₀) = T₁ u₀ from rfl, ← hT₁ a u₀]
    exact Cᗮ.smul_mem _ (hR _)
  obtain ⟨a, -, ha'⟩ := hom_inner hT₁ hT₁
  have a0 : a ≠ 0 := fun e => hu₁ (inner_self_eq_zero.1 (by rw [ha', e, zero_mul] : ⟪T₁ u₀, T₁ u₀⟫_ℂ = 0))
  let s₀ : BoundedIntertwiners X (π.comp j1 f.c1) (MonoidHom.id G₀) := ⟨T₀, fun g u => hT₀ g u⟩
  let t : BoundedIntertwiners X (π.comp j1 f.c1) (MonoidHom.id G₀) := ⟨T₁, fun g u => hT₁ g u⟩
  have ht : t ≠ 0 := fun e => hu₁ (by
    have := congrArg (fun S : BoundedIntertwiners X (π.comp j1 f.c1) (MonoidHom.id G₀) => S.1 u₀) e
    exact this)
  refine finiteRankTrace_of_range_eigenline _ ht (fun T' => ?_) (c := c) (Subtype.ext (ContinuousLinearMap.ext fun u => hc _ (hM _ hT₀ u)))
  obtain ⟨d, -, hd'⟩ := hom_inner hT₁ (hom_Q ha (T := T'.1) fun g u => T'.2 g u)
  refine Submodule.mem_span_singleton.2 ⟨d / a, Subtype.ext (ContinuousLinearMap.ext fun u => ?_)⟩
  have m1 : Q (T'.1 u) - (d / a) • T₁ u ∈ Cᗮ :=
    Cᗮ.sub_mem (key _ (hM _ (fun g u => T'.2 g u) u)) (Cᗮ.smul_mem _ (hR u))
  have m2 : Q (T'.1 u) - (d / a) • T₁ u ∈ C := (Submodule.mem_orthogonal _ _).2 fun w hw => by
    obtain ⟨u', rfl⟩ := hw
    have h1 : ⟪T₁ u', Q (T'.1 u)⟫_ℂ = d * ⟪u', u⟫_ℂ := hd' u' u
    show ⟪T₁ u', _⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, ha', h1]
    field_simp
    ring
  have := (Submodule.mem_bot ℂ).1 (C.inf_orthogonal_eq_bot.le ⟨m2, m1⟩)
  exact (sub_eq_zero.1 this).symm
end core
end SimpleTraceFormula.TensorProductTrace
end
end
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TensorProductTrace
open LocalHarmonicAnalysis SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] {π : UnitaryContinuousRep H} {Z : Submodule ℂ π.E} {ι : Type} [DecidableEq ι]
  {G : ι → Type} [∀ k, Group (G k)] {J : ∀ k, G k →* H} {Q : ι → π.E →L[ℂ] π.E}
theorem L_mul (π : UnitaryContinuousRep H) (x y : H) : π.L (x * y) = π.L x * π.L y := by ext v; exact π.mul x y v
theorem L_one (π : UnitaryContinuousRep H) : π.L 1 = 1 := by ext v; exact π.one v
def OperatorListProd (Q : ι → π.E →L[ℂ] π.E) (L : List ι) : π.E →L[ℂ] π.E := (L.map Q).prod
def bL (J : ∀ k, G k →* H) (b : ∀ k, G k) (L : List ι) : H := (L.map fun k => J k (b k)).prod
theorem operatorListProd_cons (k L) : OperatorListProd Q (k :: L) = Q k * OperatorListProd Q L := by simp [OperatorListProd]
theorem bL_cons_eq_mul (b : ∀ k, G k) (k L) : bL J b (k :: L) = J k (b k) * bL J b L := by simp [bL]
structure CommutingOperatorData (J : ∀ k, G k →* H) (Q : ι → π.E →L[ℂ] π.E) (Z : Submodule ℂ π.E) : Prop where
  qq : ∀ k k', k ≠ k' → Commute (Q k) (Q k')
  qj : ∀ k k', k ≠ k' → ∀ g, Commute (Q k) (π.L (J k' g))
  qz : ∀ k, ∀ v ∈ Z, Q k v ∈ Z
theorem QL_apply_mem (D : CommutingOperatorData J Q Z) (L : List ι) {v} (hv : v ∈ Z) : OperatorListProd Q L v ∈ Z := by
  induction L with
  | nil => simpa [OperatorListProd] using hv
  | cons k L ih => rw [operatorListProd_cons]; exact D.qz k _ ih
theorem commute_operatorListProd (D : CommutingOperatorData J Q Z) {k : ι} {L : List ι} (h : k ∉ L) : Commute (Q k) (OperatorListProd Q L) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hx
    exact D.qq _ _ fun e => h (e ▸ hk')
theorem comm_Lb (D : CommutingOperatorData J Q Z) {k : ι} {L : List ι} (h : k ∉ L) (b : ∀ k, G k) : Commute (Q k) (π.L (bL J b L)) := by
  induction L with
  | nil => simp [bL, L_one]
  | cons k' L ih =>
    rw [bL_cons_eq_mul, L_mul]
    exact (D.qj _ _ (fun e => h (by rw [e]; exact List.mem_cons_self)) _).mul_right (ih fun n => h (List.mem_cons_of_mem _ n))
theorem operatorListProd_commute_action (D : CommutingOperatorData J Q Z) {k : ι} {L : List ι} (h : k ∉ L) (g : G k) : Commute (OperatorListProd Q L) (π.L (J k g)) :=
  Commute.list_prod_left _ _ fun x hx => by
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hx
    exact D.qj _ _ (fun e => h (by rw [← e]; exact hk')) _
theorem list_rk (D : CommutingOperatorData J Q Z) (s : ∀ k, G k → ℂ)
    (hs : ∀ k g, ∀ v ∈ Z, Q k (π.ρ (J k g) (Q k v)) = s k g • Q k v) (b : ∀ k, G k) (L : List ι) (hL : L.Nodup) :
    ∀ v ∈ Z, OperatorListProd Q L (π.ρ (bL J b L) (OperatorListProd Q L v)) = (L.map fun k => s k (b k)).prod • OperatorListProd Q L v := by
  induction L with
  | nil => intro v hv; simp [OperatorListProd, bL, π.one]
  | cons k L ih =>
    intro v hv
    obtain ⟨hk, hn⟩ := List.nodup_cons.1 hL
    have e : OperatorListProd Q (k :: L) * π.L (bL J b (k :: L)) * OperatorListProd Q (k :: L) =
        (Q k * π.L (J k (b k)) * Q k) * (OperatorListProd Q L * π.L (bL J b L) * OperatorListProd Q L) := by
      rw [operatorListProd_cons, bL_cons_eq_mul, L_mul]
      simp only [mul_assoc]
      rw [(operatorListProd_commute_action D hk (b k)).left_comm, (comm_Lb D hk b).symm.left_comm, (commute_operatorListProd D hk).symm.left_comm]
    have e' := DFunLike.congr_fun e v
    simp only [ContinuousLinearMap.mul_apply, π.L_apply] at e'
    rw [e', ih hn v hv, map_smul, map_smul, map_smul, hs k _ _ (QL_apply_mem D L hv), operatorListProd_cons]
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, mul_smul]
    rw [smul_comm]
theorem list_ne (D : CommutingOperatorData J Q Z) (hZ : π.IrrSub Z) (hG : ∀ k x, ∃ y g, x = y * J k g ∧ Commute (Q k) (π.L y) ∧
    ∀ g', y * J k g' = J k g' * y) (L : List ι) (hL : L.Nodup) (h : ∀ k ∈ L, ∃ v ∈ Z, Q k v ≠ 0) :
    ∃ v ∈ Z, OperatorListProd Q L v ≠ 0 := by
  induction L with
  | nil =>
    obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ.2.1
    exact ⟨v, hv, by simpa [OperatorListProd] using h0⟩
  | cons k L ih =>
    obtain ⟨hk, hn⟩ := List.nodup_cons.1 hL
    obtain ⟨v, hv, h0⟩ := ih hn fun k' h' => h k' (List.mem_cons_of_mem _ h')
    by_contra n
    push Not at n
    simp only [operatorListProd_cons, ContinuousLinearMap.mul_apply] at n
    let S : Submodule ℂ π.E :=
      { carrier := {w | ∀ g, Q k (π.ρ (J k g) w) = 0}
        add_mem' := fun a b g => by simp [a g, b g]
        zero_mem' := fun g => by simp
        smul_mem' := fun c x a g => by simp [a g] }
    have hS : IsClosed (S : Set π.E) := by
      have : (S : Set π.E) = ⋂ g, {w | Q k (π.ρ (J k g) w) = 0} := by ext x; simp [S]
      rw [this]
      exact isClosed_iInter fun g => isClosed_eq ((Q k).continuous.comp (π.ρ _).continuous) continuous_const
    have hz : Z ≤ S := dens hZ (QL_apply_mem D L hv) h0 hS fun x g' => by
      obtain ⟨y, g, rfl, c1, c2⟩ := hG k x
      have e : J k g' * (y * J k g) = y * J k (g' * g) := by rw [← mul_assoc, ← c2, mul_assoc, map_mul]
      rw [← π.mul, e, π.mul]
      have a := DFunLike.congr_fun c1.eq (π.ρ (J k (g' * g)) (OperatorListProd Q L v))
      simp only [ContinuousLinearMap.mul_apply, π.L_apply] at a
      rw [a]
      have b := DFunLike.congr_fun (operatorListProd_commute_action D hk (g' * g)).eq v
      simp only [ContinuousLinearMap.mul_apply, π.L_apply] at b
      rw [← b, n _ (hZ.1.2 _ _ hv), map_zero]
    obtain ⟨v', hv', h'⟩ := h k List.mem_cons_self
    refine h' ?_
    have := hz hv' 1
    rwa [map_one, π.one] at this
end SimpleTraceFormula.TensorProductTrace
end
end
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TensorProductTrace
open LocalHarmonicAnalysis SymplecticTransfer SmoothConvolutionOperator
section gen
variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [LG K] {μ : Measure K} [IsTwoSidedHaarMeasure μ]
theorem Op_mem (P : UnitaryContinuousRep K) {W : Submodule ℂ P.E} (hW : P.IsClosedInvariant W) {a : K → ℂ} (ha : Integrable a μ) {v} (hv : v ∈ W) :
    Op P μ a v ∈ W := by
  haveI : CompleteSpace W := hW.1.completeSpace_coe
  rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro w hw
  rw [SimpleTraceFormulaKernel.Op_eq P ha, ← integral_inner (P.op_int ha v)]
  exact integral_eq_zero_of_ae (.of_forall fun x =>
    (Submodule.mem_orthogonal' W w).1 hw _ (W.smul_mem _ (hW.2 x v hv)))
theorem noncommProd_univ_eq_list_prod {M ι : Type} [Fintype ι] [DecidableEq ι] [Monoid M] (Q : ι → M) {L : List ι} (hn : L.Nodup)
    (hL : ∀ k, k ∈ L) (h) : Finset.noncommProd Finset.univ Q h = (L.map Q).prod := by
  have e : L.toFinset = Finset.univ := by ext; simp [hL]
  have h' : (↑L.toFinset : Set ι).Pairwise (Function.onFun Commute Q) := by rw [e]; exact h
  rw [← Finset.noncommProd_toFinset L Q h' hn]
  exact Finset.noncommProd_congr e.symm (fun _ _ => rfl) _
end gen
variable {H G₀ ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [LG H] [Group G₀] [TopologicalSpace G₀] [MeasurableSpace G₀] [LG G₀] [∀ k, Group (G k)]
  [∀ k, TopologicalSpace (G k)] [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)] (m : ∀ k, Measure (G k)) [∀ k, IsTwoSidedHaarMeasure (m k)]
  (e : H ≃ₜ* G₀ × ∀ k, G k) (π : UnitaryContinuousRep H)
def FactorInclusion (k : ι) : G k →* H := (TensorTestFunction.j2 e).comp (MonoidHom.mulSingle G k)
theorem continuous_Jk (k : ι) : Continuous (FactorInclusion e k) := (TensorTestFunction.j2_cont e).comp (continuous_mulSingle (A := G) k)
def Th (k : ι) (h : G k → ℂ) : π.E →L[ℂ] π.E := Op (π.comp (FactorInclusion e k) (continuous_Jk e k)) (m k) h
def ProductFunctionOperator₂ (f : ∀ k, G k → ℂ) : π.E →L[ℂ] π.E :=
  Op (π.comp (TensorTestFunction.j2 e) (TensorTestFunction.j2_cont e)) (Measure.pi m) fun x => ∏ k, f k (x k)
theorem Jk_mul_comm_of_ne {k k' : ι} (h : k ≠ k') (g g') : FactorInclusion e k g * FactorInclusion e k' g' = FactorInclusion e k' g' * FactorInclusion e k g := by
  simp only [FactorInclusion, MonoidHom.comp_apply, ← map_mul]
  congr 1
  exact (Pi.mulSingle_commute h g g').eq
theorem comm_Th {k : ι} {h : G k → ℂ} (hi : Integrable h (m k)) (y : H) (hy : ∀ g, y * FactorInclusion e k g = FactorInclusion e k g * y) :
    Commute (π.L y) (Th m e π k h) :=
  Op_comm (π.comp _ (continuous_Jk e k)) hi (π.L y) fun g v => by
    show π.ρ y (π.ρ _ v) = π.ρ _ (π.ρ y v)
    rw [← π.mul, ← π.mul, hy]
theorem commute_factorOperator {k k' : ι} (hne : k ≠ k') {h : G k → ℂ} {h' : G k' → ℂ} (hi : Integrable h (m k))
    (hi' : Integrable h' (m k')) : Commute (Th m e π k h) (Th m e π k' h') :=
  Op_comm (π.comp _ (continuous_Jk e k')) hi' (Th m e π k h) fun g v =>
    (DFunLike.congr_fun (comm_Th m e π hi (FactorInclusion e k' g) fun g' => Jk_mul_comm_of_ne e hne.symm g g').eq v).symm
def TrivialComponentSubgroup₂ (k : ι) : Subgroup H where
  carrier := {x | (e x).2 k = 1}
  mul_mem' := fun {a b} ha hb => by
    have ha' : (e a).2 k = 1 := ha
    have hb' : (e b).2 k = 1 := hb
    show (e (a * b)).2 k = 1
    simp [ha', hb']
  one_mem' := by show (e 1).2 k = 1; simp
  inv_mem' := fun {a} ha => by
    have ha' : (e a).2 k = 1 := ha
    show (e a⁻¹).2 k = 1
    simp [ha']
theorem equiv_factorInclusion (k : ι) (g : G k) : e (FactorInclusion e k g) = (1, Pi.mulSingle k g) := TensorTestFunction.e_j2 e _
theorem gk (k : ι) : Gen2 (TrivialComponentSubgroup₂ e k).subtype (FactorInclusion e k) := by
  refine ⟨continuous_subtype_val, continuous_Jk e k, fun a b => ?_, fun h => ?_⟩
  · apply e.injective
    have ha : (e a.1).2 k = 1 := a.2
    simp only [map_mul, equiv_factorInclusion, Subgroup.coe_subtype]
    refine Prod.ext (by simp) (funext fun k' => ?_)
    by_cases hk : k' = k
    · subst hk; simp [ha]
    · simp [Pi.mulSingle_eq_of_ne hk]
  · refine ⟨⟨h * (FactorInclusion e k ((e h).2 k))⁻¹, ?_⟩, (e h).2 k, by simp⟩
    show (e _).2 k = 1
    simp [equiv_factorInclusion]
structure TensorTraceData (Z : Submodule ℂ π.E) (X : URep G₀) (ρ : ∀ k, Rp (G k)) (φ : ∀ k, (ρ k).Y →ₗ[ℂ] π.E) : Prop where
  lg : ∀ k, HasCompactOpenSubgroupBasis (G k)
  hZ : π.IrrSub Z
  hX : Has X π (TensorTestFunction.j1 e) Z
  hM : ∀ T ∈ BoundedIntertwiners X π (TensorTestFunction.j1 e), ∀ u, T u ∈ Z
  hρ : ∀ k, (ρ k).Good ∧ Admis (ρ k).π ∧ φ k ≠ 0 ∧ (∀ y, φ k y ∈ Z) ∧
    ∀ g y, φ k ((ρ k).π g y) = π.ρ (TensorTestFunction.j2 e (Pi.mulSingle k g)) (φ k y)
variable {m e π} {Z : Submodule ℂ π.E} {X : URep G₀} {ρ : ∀ k, Rp (G k)} {φ : ∀ k, (ρ k).Y →ₗ[ℂ] π.E}
theorem integratedOperator_eq_zero_iff_factorOperator (D : TensorTraceData e π Z X ρ φ) (k : ι) {h : G k → ℂ} (hh : IsLocallyConstantCompactSupport₂ h) :
    opR (m k) (ρ k) h = 0 ↔ ∀ v ∈ Z, Th m e π k h v = 0 :=
  (fac traceCalculus_holds H (TrivialComponentSubgroup₂ e k) (G k) (m k) _ _ (gk e k) (D.lg k) π Z D.hZ (ρ k) (φ k) (D.hρ k).1 (D.hρ k).2.1 (D.hρ k).2.2.1
    (D.hρ k).2.2.2.1 (D.hρ k).2.2.2.2).2.1 h hh
theorem Th_lin (D : TensorTraceData e π Z X ρ φ) (k : ι) {h h₁ h₂ : G k → ℂ} (hh : IsLocallyConstantCompactSupport₂ h) (i₁ : IsLocallyConstantCompactSupport₂ h₁) (i₂ : IsLocallyConstantCompactSupport₂ h₂) (c : ℂ)
    (he : opR (m k) (ρ k) h = c • opR (m k) (ρ k) h₁ + opR (m k) (ρ k) h₂) :
    ∀ v ∈ Z, Th m e π k h v = c • Th m e π k h₁ v + Th m e π k h₂ v := by
  intro v hv
  have s := (D.hρ k).1.1
  have l := IsLocallyConstantCompactSupport.lin i₁ i₂ c
  have z : opR (m k) (ρ k) ((-1 : ℂ) • h + (c • h₁ + h₂)) = 0 := by
    rw [op_lin s hh l, op_lin s i₁ i₂, he]
    simp only [neg_smul, one_smul]
    abel
  have := (integratedOperator_eq_zero_iff_factorOperator D k (IsLocallyConstantCompactSupport.lin hh l (-1))).1 z v hv
  rw [Th, SimpleTraceFormulaKernel.Op_lin _ (IsLocallyConstantCompactSupport.int hh) (IsLocallyConstantCompactSupport.int l), SimpleTraceFormulaKernel.Op_lin _ (IsLocallyConstantCompactSupport.int i₁) (IsLocallyConstantCompactSupport.int i₂)] at this
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, neg_smul, one_smul] at this
  exact (neg_add_eq_zero.1 this)
theorem Th_rk (D : TensorTraceData e π Z X ρ φ) (k : ι) {h : G k → ℂ} (hh : IsLocallyConstantCompactSupport₂ h) {y : (ρ k).Y} {l : (ρ k).Y →ₗ[ℂ] ℂ}
    (hr : ∀ w, opR (m k) (ρ k) h w = l w • y) (g : G k) :
    ∀ v ∈ Z, Th m e π k h (π.ρ (FactorInclusion e k g) (Th m e π k h v)) = l ((ρ k).π g y) • Th m e π k h v := by
  intro v hv
  have sm := (D.hρ k).1.1
  have lg := D.lg k
  have hb : IsLocallyConstantCompactSupport₂ (fun x => h (g⁻¹ * x)) := IsLocallyConstantCompactSupport.left hh g
  have hc := IsLocallyConstantCompactSupport.cv (μ := m k) lg hh hb
  have e1 : opR (m k) (ρ k) (fun x => ∫ z, h z * h (g⁻¹ * (z⁻¹ * x)) ∂m k) =
      l ((ρ k).π g y) • opR (m k) (ρ k) h + opR (m k) (ρ k) 0 := by
    rw [op_zero sm, add_zero, convolutionOperator_convolution lg sm hh hb, op_left sm hh g]
    ext w
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hr w, map_smul, hr, smul_eq_mul, smul_smul, mul_comm]
  have := Th_lin D k hc hh isLocallyConstantCompactSupport_zero _ e1 v hv
  rw [(integratedOperator_eq_zero_iff_factorOperator D k isLocallyConstantCompactSupport_zero).1 (op_zero sm) v hv, add_zero] at this
  rw [← this]
  have c1 : Th m e π k (fun x => ∫ z, h z * h (g⁻¹ * (z⁻¹ * x)) ∂m k) =
      Th m e π k h * (π.L (FactorInclusion e k g) * Th m e π k h) := by
    have c1 := SimpleTraceFormulaKernel.integratedOperator_convolution (π.comp (FactorInclusion e k) (continuous_Jk e k)) (μ := m k) (IsLocallyConstantCompactSupport.int hh) (IsLocallyConstantCompactSupport.int hb)
    rw [SimpleTraceFormulaKernel.Op_left _ (IsLocallyConstantCompactSupport.int hh) g] at c1
    exact c1
  rw [c1]; rfl
theorem ld (D : TensorTraceData e π Z X ρ φ) {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) :
    CommutingOperatorData (FactorInclusion e) (fun k => Th m e π k (f k)) Z where
  qq := fun k k' h => commute_factorOperator m e π h (IsLocallyConstantCompactSupport.int (hf k)) (IsLocallyConstantCompactSupport.int (hf k'))
  qj := fun k k' h g => (comm_Th m e π (IsLocallyConstantCompactSupport.int (hf k)) _ fun g' => Jk_mul_comm_of_ne e h.symm g g').symm
  qz := fun k v hv => by
    show Op (π.comp (FactorInclusion e k) (continuous_Jk e k)) (m k) (f k) v ∈ Z
    exact Op_mem (π.comp (FactorInclusion e k) (continuous_Jk e k)) (W := Z) ⟨D.hZ.1.1, fun g x hx => D.hZ.1.2 _ x hx⟩ (IsLocallyConstantCompactSupport.int (hf k)) hv
theorem Af_eq_QL_list {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) {L : List ι} (hn : L.Nodup) (hL : ∀ k, k ∈ L) :
    ProductFunctionOperator₂ m e π f = OperatorListProd (fun k => Th m e π k (f k)) L := by
  obtain ⟨h, eq⟩ := SimpleTraceFormula.opp ι G m (π.comp (TensorTestFunction.j2 e) (TensorTestFunction.j2_cont e)) f (fun k => continuous_mulSingle (A := G) k)
    fun k => IsLocallyConstantCompactSupport.int (hf k)
  exact eq.trans (noncommProd_univ_eq_list_prod _ hn hL h)
theorem Af_eq_Th_mul_QL_erase {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (k : ι) : ProductFunctionOperator₂ m e π f =
    Th m e π k (f k) * OperatorListProd (fun k => Th m e π k (f k)) (Finset.univ.erase k).toList := by
  rw [Af_eq_QL_list (L := k :: (Finset.univ.erase k).toList) hf ?_ ?_, operatorListProd_cons]
  · exact List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩
  · intro k'
    by_cases h : k' = k
    · simp [h]
    · simp [h]
theorem Af_comm_j1 {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (a : G₀) (v) :
    ProductFunctionOperator₂ m e π f (π.ρ (TensorTestFunction.j1 e a) v) = π.ρ (TensorTestFunction.j1 e a) (ProductFunctionOperator₂ m e π f v) := by
  have i : Integrable (fun x : ∀ k, G k => ∏ k, f k (x k)) (Measure.pi m) :=
    Integrable.fintype_prod_dep fun k => IsLocallyConstantCompactSupport.int (hf k)
  have := Op_comm (π.comp (TensorTestFunction.j2 e) (TensorTestFunction.j2_cont e)) i (π.L (TensorTestFunction.j1 e a)) fun b v => by
    show π.ρ _ (π.ρ _ v) = π.ρ _ (π.ρ _ v)
    rw [← π.mul, ← π.mul, (TensorTestFunction.generates_factorInclusions e).comm]
  exact (DFunLike.congr_fun this.eq v).symm
theorem exists_Af_apply_ne_zero (D : TensorTraceData e π Z X ρ φ) {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (h : ∀ k, opR (m k) (ρ k) (f k) ≠ 0) :
    ∃ v ∈ Z, ProductFunctionOperator₂ m e π f v ≠ 0 := by
  rw [Af_eq_QL_list hf (Finset.nodup_toList Finset.univ) (by simp)]
  refine list_ne (ld D hf) D.hZ (fun k x => ?_) _ (Finset.nodup_toList _) fun k _ => ?_
  · obtain ⟨a, g, rfl⟩ := (gk e k).surj x
    exact ⟨a.1, g, rfl, (comm_Th m e π (IsLocallyConstantCompactSupport.int (hf k)) _ fun g' => (gk e k).comm a g').symm, fun g' => (gk e k).comm a g'⟩
  · by_contra n
    push Not at n
    exact h k ((integratedOperator_eq_zero_iff_factorOperator D k (hf k)).2 n)
theorem inclusion_eq_listProd_factorInclusion (b : ∀ k, G k) {L : List ι} (hn : L.Nodup) (hL : ∀ k, k ∈ L) : TensorTestFunction.j2 e b = bL (FactorInclusion e) b L := by
  have := (Finset.noncommProd_mulSingle b).symm.trans (noncommProd_univ_eq_list_prod _ hn hL _)
  conv_lhs => rw [this]
  rw [map_list_prod, List.map_map]
  rfl
def PP (m : ∀ k, Measure (G k)) [∀ k, IsTwoSidedHaarMeasure (m k)] (e : H ≃ₜ* G₀ × ∀ k, G k) (π : UnitaryContinuousRep H) (X : URep G₀) (ρ : ∀ k, Rp (G k))
    (f : ∀ k, G k → ℂ) : Prop :=
  ∀ hA, FiniteDimensional ℂ (LinearMap.range (onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) (ProductFunctionOperator₂ m e π f) hA)) ∧
    finiteRankTrace₃ (onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) (ProductFunctionOperator₂ m e π f) hA) = ∏ k, trR (m k) (ρ k) (f k)
theorem traceFactorisation_of_operator_eq_zero (D : TensorTraceData e π Z X ρ φ) {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (k : ι)
    (h : opR (m k) (ρ k) (f k) = 0) : PP m e π X ρ f := fun hA => by
  have z : onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) (ProductFunctionOperator₂ m e π f) hA = 0 := by
    ext T u
    show ProductFunctionOperator₂ m e π f (T.1 u) = 0
    rw [Af_eq_Th_mul_QL_erase hf k]
    exact (integratedOperator_eq_zero_iff_factorOperator D k (hf k)).1 h _ (QL_apply_mem (ld D hf) _ (D.hM _ (fun g u => T.2 g u) u))
  rw [z, Finset.prod_eq_zero (Finset.mem_univ k) (by rw [trR, h, finiteRankTrace_zero])]
  exact ⟨by rw [LinearMap.range_zero]; infer_instance, finiteRankTrace_zero⟩
theorem PP_of_rank_le_one (D : TensorTraceData e π Z X ρ φ) {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k))
    (hr : ∀ k, ∃ (y : (ρ k).Y) (l : (ρ k).Y →ₗ[ℂ] ℂ), ∀ w, opR (m k) (ρ k) (f k) w = l w • y) : PP m e π X ρ f := by
  by_cases z : ∃ k, opR (m k) (ρ k) (f k) = 0
  · obtain ⟨k, hk⟩ := z
    exact traceFactorisation_of_operator_eq_zero D hf k hk
  push Not at z
  choose y l hy using hr
  intro hA
  have hn := Finset.nodup_toList (Finset.univ : Finset ι)
  have hL : ∀ k, k ∈ (Finset.univ : Finset ι).toList := by simp
  have ls := list_rk (ld D hf) (fun k g => l k ((ρ k).π g (y k))) (fun k g => Th_rk D k (hf k) (hy k) g)
  have e0 := Af_eq_QL_list (m := m) (e := e) (π := π) hf hn hL
  have tr : ∀ k, trR (m k) (ρ k) (f k) = l k (y k) := fun k => by
    have y0 : y k ≠ 0 := fun e0 => z k (by ext w; rw [hy, e0]; simp)
    exact (finiteRankTrace_of_range_eigenline _ y0 (fun x => by rw [hy]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) (hy k _)).2
  have := core (TensorTestFunction.generates_factorInclusions e) D.hZ D.hX D.hM (Af_comm_j1 hf) (exists_Af_apply_ne_zero D hf z) (fun b => ⟨_, fun v hv => by
    rw [inclusion_eq_listProd_factorInclusion (e := e) b hn hL, e0]; exact ls b _ hn v hv⟩) (c := ∏ k, l k (y k)) (fun v hv => by
      have := ls 1 _ hn v hv
      have b1 : bL (FactorInclusion e) (1 : ∀ k, G k) (Finset.univ : Finset ι).toList = 1 := by
        rw [← inclusion_eq_listProd_factorInclusion (e := e) 1 hn hL, map_one]
      have p : ((Finset.univ : Finset ι).toList.map fun k => l k ((ρ k).π ((1 : ∀ k, G k) k) (y k))).prod =
          ∏ k, l k (y k) := by
        simp only [Pi.one_apply, map_one, Module.End.one_apply]
        exact Finset.prod_map_toList _ _
      rw [b1, p, π.one] at this
      rw [e0]; exact this) hA
  rw [Finset.prod_congr rfl fun k _ => tr k]
  exact this
end SimpleTraceFormula.TensorProductTrace
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace ProductOperatorSplitting
open SimpleTraceFormulaKernel
section abs
variable {H G₀ ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [LG H] [Group G₀] [TopologicalSpace G₀] [MeasurableSpace G₀] [LG G₀] [∀ k, Group (G k)]
  [∀ k, TopologicalSpace (G k)] [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)]
  (e : H ≃ₜ* G₀ × ∀ k, G k)
theorem meas_abs (μ : Measure H) [IsTwoSidedHaarMeasure μ] (m : Measure G₀) [IsTwoSidedHaarMeasure m] (ν : ∀ k, Measure (G k)) [∀ k, IsTwoSidedHaarMeasure (ν k)] :
    ∃ m₀ : Measure G₀, IsTwoSidedHaarMeasure m₀ ∧ μ.map e = m₀.prod (Measure.pi ν) := by
  obtain ⟨c, c0, h⟩ := TensorTestFunction.ex_prod e μ m (Measure.pi ν)
  have : NeZero c := ⟨c0⟩
  refine ⟨c • m, IsTwoSidedHaarMeasure.smul m c, ?_⟩
  rw [h, Measure.prod_smul_right, Measure.prod_smul_left]
theorem list_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : ι → E →L[ℂ] E) (L : List ι) (y : E) :
    (L.map Q).prod y = L.foldr (fun k z => Q k z) y := by
  induction L with
  | nil => simp
  | cons k L ih => simp [ih]
theorem spl_abs (μ : Measure H) [IsTwoSidedHaarMeasure μ] (m₀ : Measure G₀) [IsTwoSidedHaarMeasure m₀] (ν : ∀ k, Measure (G k)) [∀ k, IsTwoSidedHaarMeasure (ν k)]
    (hm : μ.map e = m₀.prod (Measure.pi ν)) (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (X : SymplecticTransfer.URep G₀) (T : X.E →L[ℂ] π.E)
    (hT : T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X π (TensorTestFunction.j1 e)) {α : G₀ → ℂ} {β : ∀ k, G k → ℂ} (hα : Integrable α m₀)
    (hβ : ∀ k, Integrable (β k) (ν k)) (u : X.E) :
    Op π μ (fun z => α (e z).1 * ∏ k, β k ((e z).2 k)) (T u) =
      (Finset.univ : Finset ι).toList.foldr (fun k z => ∫ x, β k x • π.ρ (TensorTestFunction.j2 e (Pi.mulSingle k x)) z ∂ν k)
        (T (∫ g, α g • X.ρ g u ∂m₀)) := by
  have iP : Integrable (fun x : ∀ k, G k => ∏ k, β k (x k)) (Measure.pi ν) := Integrable.fintype_prod_dep hβ
  have h0 := TensorTestFunction.integratedOperator_tensorTestFunction e hm π hα iP
  have cm : Commute (Op (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) m₀ α)
      (Op (π.comp (TensorTestFunction.j2 e) (TensorTestFunction.j2_cont e)) (Measure.pi ν) fun x => ∏ k, β k (x k)) :=
    TensorProductTrace.Op_comm (π.comp (TensorTestFunction.j2 e) (TensorTestFunction.j2_cont e)) iP (Op (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) m₀ α) fun b v => by
      have := TensorProductTrace.Op_comm (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) hα (π.L (TensorTestFunction.j2 e b)) fun a v => by
        show π.ρ _ (π.ρ _ v) = π.ρ _ (π.ρ _ v)
        rw [← π.mul, ← π.mul, (TensorTestFunction.generates_factorInclusions e).comm]
      exact (DFunLike.congr_fun this.eq v).symm
  have iX : Integrable (fun g => α g • X.ρ g u) m₀ :=
    (hα.norm.mul_const ‖u‖).mono' (hα.1.smul (X.cont u).aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  have A : Op (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) m₀ α (T u) = T (∫ g, α g • X.ρ g u ∂m₀) := by
    rw [Op_eq _ hα, ← T.integral_comp_comm iX]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [map_smul]
    rw [hT g u]; rfl
  show Op π μ (TensorTestFunction.tp e α fun x => ∏ k, β k (x k)) (T u) = _
  rw [h0, cm.eq, ContinuousLinearMap.mul_apply, A]
  obtain ⟨h, eq⟩ := SimpleTraceFormula.opp ι G ν (π.comp (TensorTestFunction.j2 e) (TensorTestFunction.j2_cont e)) β (fun k => continuous_mulSingle (A := G) k) hβ
  rw [eq, TensorProductTrace.noncommProd_univ_eq_list_prod _ (Finset.nodup_toList Finset.univ) (by simp), list_apply]
  refine congrArg (fun F => List.foldr F _ _) (funext fun k => funext fun z => ?_)
  rw [Op_eq _ (hβ k)]; rfl
end abs
end ProductOperatorSplitting
namespace PoissonOperatorIdentity
open BoundedConductorFiniteness
theorem meas (so : AdelicGroupProperties) (sf : DivisionIdeleGroupProperties) : HaarMeasureSplitting := by
  intro n E _ _ _ B _ _ _ A S h1 h2 h3 h4 h5 _ _ μ' _ D' hD' f ν hν
  obtain ⟨-, -, hlg, -, -, -, huh, -⟩ := sf n E B A S h1 h2 h3 h4 h5
  have := (so E n).lgI
  have := (so E n).lgS S
  have : ∀ w : S, LG (LocalAlgebraAt B w.1)ˣ := fun w => hlg w.1
  have : ∀ w : S, IsTwoSidedHaarMeasure (ν w) := fun w => huh w.1 w.2 _ (hν w)
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (ArchimedeanGL₄ E n)) := (so E n).uhI _ inferInstance
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n S)) := (so E n).uhS S _ inferInstance
  exact ProductOperatorSplitting.meas_abs f.e μ' ((Measure.haar : Measure (ArchimedeanGL₄ E n)).prod (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n S))) ν
theorem spl (so : AdelicGroupProperties) (sf : DivisionIdeleGroupProperties) : TensorOperatorSplitting := by
  intro n E _ _ _ B _ _ _ A S h1 h2 h3 h4 h5 _ _ μ' _ D' hD' f X T hT ν m₀ hν hm₀ hm α β _ iα hβ u
  obtain ⟨-, -, hlg, -, -, -, huh, -⟩ := sf n E B A S h1 h2 h3 h4 h5
  have := (so E n).lgI
  have := (so E n).lgS S
  have : ∀ w : S, LG (LocalAlgebraAt B w.1)ˣ := fun w => hlg w.1
  have : ∀ w : S, IsTwoSidedHaarMeasure (ν w) := fun w => huh w.1 w.2 _ (hν w)
  have := hm₀
  exact ProductOperatorSplitting.spl_abs f.e μ' m₀ ν hm (LC ∅ hD') X T hT iα (fun w => (hβ w).2) u
end PoissonOperatorIdentity
end SimpleTraceFormula
end
end
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TensorProductTrace
open LocalHarmonicAnalysis SymplecticTransfer SmoothConvolutionOperator
variable {H G₀ ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [LG H] [Group G₀] [TopologicalSpace G₀] [MeasurableSpace G₀] [LG G₀] [∀ k, Group (G k)]
  [∀ k, TopologicalSpace (G k)] [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)] {m : ∀ k, Measure (G k)} [∀ k, IsTwoSidedHaarMeasure (m k)]
  {e : H ≃ₜ* G₀ × ∀ k, G k} {π : UnitaryContinuousRep H} {Z : Submodule ℂ π.E} {X : URep G₀} {ρ : ∀ k, Rp (G k)}
  {φ : ∀ k, (ρ k).Y →ₗ[ℂ] π.E}
theorem fd_lin {V : Type} [AddCommGroup V] [Module ℂ V] {A B : Module.End ℂ V} (c : ℂ)
    (_ : FiniteDimensional ℂ (LinearMap.range A)) (_ : FiniteDimensional ℂ (LinearMap.range B)) :
    FiniteDimensional ℂ (LinearMap.range (c • A + B)) :=
  Submodule.finiteDimensional_of_le (S₂ := LinearMap.range A ⊔ LinearMap.range B) (by
    rintro _ ⟨T, rfl⟩
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨T, rfl⟩) ⟨T, rfl⟩)
theorem locConstCompact_update {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (k : ι) {h : G k → ℂ} (i : IsLocallyConstantCompactSupport₂ h) :
    ∀ k', IsLocallyConstantCompactSupport₂ (Function.update f k h k') := fun k' => by
  by_cases e : k' = k
  · subst e; simpa using i
  · simpa [Function.update_of_ne e] using hf k'
theorem QL_update_of_not_mem (f : ∀ k, G k → ℂ) (k : ι) (h : G k → ℂ) {L : List ι} (hk : k ∉ L) :
    OperatorListProd (fun k' => Th m e π k' (Function.update f k h k')) L = OperatorListProd (fun k' => Th m e π k' (f k')) L := by
  unfold OperatorListProd
  congr 1
  refine List.map_congr_left fun k' h' => ?_
  rw [Function.update_of_ne (fun e => hk (by rw [← e]; exact h'))]
theorem Af_update_linear (D : TensorTraceData e π Z X ρ φ) {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (k : ι) {h h₁ h₂ : G k → ℂ} (hh : IsLocallyConstantCompactSupport₂ h)
    (i₁ : IsLocallyConstantCompactSupport₂ h₁) (i₂ : IsLocallyConstantCompactSupport₂ h₂) (c : ℂ) (he : opR (m k) (ρ k) h = c • opR (m k) (ρ k) h₁ + opR (m k) (ρ k) h₂) :
    ∀ v ∈ Z, ProductFunctionOperator₂ m e π (Function.update f k h) v =
      c • ProductFunctionOperator₂ m e π (Function.update f k h₁) v + ProductFunctionOperator₂ m e π (Function.update f k h₂) v := by
  intro v hv
  have hk : k ∉ (Finset.univ.erase k).toList := by simp
  rw [Af_eq_Th_mul_QL_erase (locConstCompact_update hf k hh) k, Af_eq_Th_mul_QL_erase (locConstCompact_update hf k i₁) k, Af_eq_Th_mul_QL_erase (locConstCompact_update hf k i₂) k]
  simp only [ContinuousLinearMap.mul_apply, Function.update_self, QL_update_of_not_mem f k _ hk]
  exact Th_lin D k hh i₁ i₂ c he _ (QL_apply_mem (ld D hf) _ hv)
theorem productFunctionOperator_commute_action {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (g : G₀) :
    Commute (ProductFunctionOperator₂ m e π f) ((π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)).L g) := by
  ext v
  exact Af_comm_j1 hf g v
theorem PP_update_linear (D : TensorTraceData e π Z X ρ φ) {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (k : ι) {h h₁ h₂ : G k → ℂ} (hh : IsLocallyConstantCompactSupport₂ h)
    (i₁ : IsLocallyConstantCompactSupport₂ h₁) (i₂ : IsLocallyConstantCompactSupport₂ h₂) (c : ℂ) (he : opR (m k) (ρ k) h = c • opR (m k) (ρ k) h₁ + opR (m k) (ρ k) h₂)
    (p₁ : PP m e π X ρ (Function.update f k h₁)) (p₂ : PP m e π X ρ (Function.update f k h₂)) :
    PP m e π X ρ (Function.update f k h) := fun hA => by
  have a₁ := productFunctionOperator_commute_action (m := m) (e := e) (π := π) (locConstCompact_update hf k i₁)
  have a₂ := productFunctionOperator_commute_action (m := m) (e := e) (π := π) (locConstCompact_update hf k i₂)
  obtain ⟨f₁, t₁⟩ := p₁ a₁
  obtain ⟨f₂, t₂⟩ := p₂ a₂
  have E : onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) (ProductFunctionOperator₂ m e π (Function.update f k h)) hA =
      c • onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) (ProductFunctionOperator₂ m e π (Function.update f k h₁)) a₁ +
        onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) (ProductFunctionOperator₂ m e π (Function.update f k h₂)) a₂ := by
    ext T u
    exact Af_update_linear D hf k hh i₁ i₂ c he _ (D.hM _ (fun g u => T.2 g u) u)
  have P : ∀ g : G k → ℂ, ∏ k', trR (m k') (ρ k') (Function.update f k g k') =
      trR (m k) (ρ k) g * ∏ k' ∈ Finset.univ.erase k, trR (m k') (ρ k') (f k') := fun g => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k' h' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase h')]
  have ad := (D.hρ k).2.1
  have : FiniteDimensional ℂ (LinearMap.range (opR (m k) (ρ k) h₁)) := op_fd (D.lg k) ad i₁
  have : FiniteDimensional ℂ (LinearMap.range (opR (m k) (ρ k) h₂)) := op_fd (D.lg k) ad i₂
  rw [E]
  refine ⟨fd_lin c f₁ f₂, ?_⟩
  rw [finiteRankTrace_smul_add c, t₁, t₂, P, P, P, trR, trR, trR, he, finiteRankTrace_smul_add c]
  ring
theorem traceFactorisation_of_rankOne_update (D : TensorTraceData e π Z X ρ φ) {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) (k : ι)
    (Hy : ∀ h, IsLocallyConstantCompactSupport₂ h → (∃ (y : (ρ k).Y) (l : (ρ k).Y →ₗ[ℂ] ℂ), ∀ w, opR (m k) (ρ k) h w = l w • y) →
      PP m e π X ρ (Function.update f k h)) : PP m e π X ρ f := by
  have s := (D.hρ k).1.1
  have ad := (D.hρ k).2.1
  have lg := D.lg k
  let S : Submodule ℂ (Module.End ℂ (ρ k).Y) :=
    { carrier := {F | ∃ h, IsLocallyConstantCompactSupport₂ h ∧ opR (m k) (ρ k) h = F ∧ PP m e π X ρ (Function.update f k h)}
      add_mem' := by
        rintro _ _ ⟨h₁, i₁, rfl, p₁⟩ ⟨h₂, i₂, rfl, p₂⟩
        have o := op_lin (μ := m k) s i₁ i₂ 1
        exact ⟨_, IsLocallyConstantCompactSupport.lin i₁ i₂ 1, by rw [o, one_smul], PP_update_linear D hf k (IsLocallyConstantCompactSupport.lin i₁ i₂ 1) i₁ i₂ 1 o p₁ p₂⟩
      zero_mem' := ⟨0, isLocallyConstantCompactSupport_zero, op_zero s, traceFactorisation_of_operator_eq_zero D (locConstCompact_update hf k isLocallyConstantCompactSupport_zero) k (by simp [op_zero s])⟩
      smul_mem' := by
        rintro c _ ⟨h, i, rfl, p⟩
        have o := op_lin (μ := m k) s i isLocallyConstantCompactSupport_zero c
        have p0 : PP m e π X ρ (Function.update f k 0) := traceFactorisation_of_operator_eq_zero D (locConstCompact_update hf k isLocallyConstantCompactSupport_zero) k (by simp [op_zero s])
        exact ⟨_, IsLocallyConstantCompactSupport.lin i isLocallyConstantCompactSupport_zero c, by rw [o, op_zero s, add_zero],
          PP_update_linear D hf k (IsLocallyConstantCompactSupport.lin i isLocallyConstantCompactSupport_zero c) i isLocallyConstantCompactSupport_zero c o p p0⟩ }
  suffices hS : opR (m k) (ρ k) (f k) ∈ S by
    obtain ⟨h, i, e1, p⟩ := hS
    have := PP_update_linear D hf k (hf k) i i 0 (by rw [zero_smul, zero_add, e1]) p p
    rwa [Function.update_eq_self] at this
  obtain ⟨K, ho, hc, bi⟩ := ex_bi lg (hf k)
  obtain ⟨ε, -, ε2, ε3⟩ := ex_e ad ho hc (m k)
  have := op_fd (μ := m k) lg ad (hf k)
  set F := opR (m k) (ρ k) (f k) with hF
  set Eo := opR (m k) (ρ k) (doubleCosetIndicator₄ K 1) with hEo
  have v0 := vol_ne (μ := m k) ho hc
  have hE : ∀ (l : (ρ k).Y →ₗ[ℂ] ℂ) (y : (ρ k).Y), Eo * l.smulRight y * Eo ∈ S := fun l y => by
    obtain ⟨h, i, -, eh⟩ := burnside (μ := m k) lg (D.hρ k).1 ad ho hc (l.smulRight y)
    exact ⟨h, i, eh, Hy h i ⟨Eo y, l ∘ₗ Eo, fun w => by
      rw [eh]
      show Eo (l (Eo w) • y) = l (Eo w) • Eo y
      exact map_smul _ _ _⟩⟩
  let b := Module.finBasis ℂ (LinearMap.range F)
  have dec : F = ∑ i, ((b.coord i) ∘ₗ F.rangeRestrict).smulRight (b i).1 := by
    refine LinearMap.ext fun w => ?_
    have := congrArg Subtype.val (b.sum_repr (F.rangeRestrict w))
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, Module.Basis.coord_apply]
    refine this.symm.trans ?_
    simp only [AddSubmonoidClass.coe_finset_sum, Submodule.coe_smul]
  have hEF : Eo * F * Eo = ((m k).real K : ℂ) ^ 2 • F := by
    ext w
    have a1 : F (Eo w) = ((m k).real K : ℂ) • F w := by
      rw [hEo, ε2, map_smul, ε3 _ (hf k) bi]
    have a2 : Eo (F w) = ((m k).real K : ℂ) • F w := opR_dcf_eq_smul_of_fixed s ho hc (op_mem s (hf k) bi w)
    simp only [Module.End.mul_apply, LinearMap.smul_apply, a1, map_smul, a2, smul_smul, sq]
  have : F = (((m k).real K : ℂ) ^ 2)⁻¹ • (Eo * F * Eo) := by
    rw [hEF, inv_smul_smul₀ (pow_ne_zero 2 v0)]
  rw [this]
  refine S.smul_mem _ ?_
  rw [dec, Finset.mul_sum, Finset.sum_mul]
  exact S.sum_mem fun i _ => hE _ _
theorem PP_of_rank_le_one_outside_finset (D : TensorTraceData e π Z X ρ φ) (s : Finset ι) : ∀ f : ∀ k, G k → ℂ, (∀ k, IsLocallyConstantCompactSupport₂ (f k)) →
    (∀ k ∉ s, ∃ (y : (ρ k).Y) (l : (ρ k).Y →ₗ[ℂ] ℂ), ∀ w, opR (m k) (ρ k) (f k) w = l w • y) → PP m e π X ρ f := by
  induction s using Finset.induction_on with
  | empty => exact fun f hf hr => PP_of_rank_le_one D hf fun k => hr k (by simp)
  | insert k s _ ih =>
    refine fun f hf hr => traceFactorisation_of_rankOne_update D hf k fun h i r => ih _ (locConstCompact_update hf k i) fun k' hk' => ?_
    by_cases e : k' = k
    · subst e; simpa using r
    · simpa [Function.update_of_ne e] using hr k' (by simp [e, hk'])
theorem _root_.SimpleTraceFormula.tensorTraceProduct_holds : TensorTraceProduct := by
  intro H G₀ ι _ _ G _ _ _ _ _ _ _ _ _ _ _ _ m _ e π Z X ρ φ lg hZ hX hM hρ f hf A hA hAe
  subst hAe
  have D : TensorTraceData e π Z X ρ φ := ⟨lg, hZ, hX, hM, hρ⟩
  obtain ⟨a, b⟩ := PP_of_rank_le_one_outside_finset (m := m) D Finset.univ f hf (by simp) hA
  refine ⟨a, b, fun hn z => ?_⟩
  obtain ⟨T, hT, u, hu⟩ := ex_T (TensorTestFunction.generates_factorInclusions e) hZ hX (Af_comm_j1 hf) (exists_Af_apply_ne_zero D hf hn)
  refine hu ?_
  have := congrArg (fun S : BoundedIntertwiners X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) (MonoidHom.id G₀) => S.1 u)
    (LinearMap.congr_fun z ⟨T, fun g u => hT g u⟩)
  exact this
end SimpleTraceFormula.TensorProductTrace
end
end
