import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.ContractingMultiplicativity
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalHypotheses
open scoped Classical Pointwise
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.JacquetHeckeEigenvector
open UnitaryTraceComparison SymplecticTransfer SymplecticTransfer.LB UnitaryBaseChange.ContractingHeckeOperators
section la
variable {X W : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup W] [Module ℂ W]
theorem exists_eigenvector_norm_eq_sq [FiniteDimensional ℂ X] (P : X →ₗ[ℂ] W) (Tx Mx : Module.End ℂ X) (Tw Mw : Module.End ℂ W) {a b lam : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hT : ∀ x, P (Tx x) = a • Tw (P x)) (hM : ∀ x, P (Mx x) = b • Mw (P x))
    (hc : ∀ w, Tw (Mw w) = Mw (Tw w)) {x0 : X} (h0 : P x0 ≠ 0) (he : Mw (P x0) = lam • P x0) (hl : lam ≠ 0)
    {r : ℕ} (hr : 0 < r) (hp : ∀ x, (Tw ^ r) (P x) = (Mw ^ (2 * r)) (P x)) :
    ∃ (y : X) (μ : ℂ), y ≠ 0 ∧ Tx y = (a * μ) • y ∧ ‖μ‖ = ‖lam‖ ^ 2 ∧ μ ≠ 0 := by
  set I := LinearMap.range P
  have hIT : ∀ w ∈ I, Tw w ∈ I := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a⁻¹ • Tx x, by rw [map_smul, hT, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
  have hIM : ∀ w ∈ I, Mw w ∈ I := by
    rintro _ ⟨x, rfl⟩
    exact ⟨b⁻¹ • Mx x, by rw [map_smul, hM, smul_smul, inv_mul_cancel₀ hb, one_smul]⟩
  let A : Submodule ℂ W := I ⊓ LinearMap.ker (Mw - lam • (1 : Module.End ℂ W))
  have memA : ∀ w, w ∈ A ↔ w ∈ I ∧ Mw w = lam • w := fun w => by
    simp [A, sub_eq_zero]
  have hA : ∀ w ∈ A, Tw w ∈ A := fun w hw => by
    obtain ⟨h1, h2⟩ := (memA w).1 hw
    exact (memA _).2 ⟨hIT w h1, by rw [← hc, h2, map_smul]⟩
  have : FiniteDimensional ℂ I := inferInstance
  have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le (inf_le_left : A ≤ I)
  have : Nontrivial A := ⟨⟨⟨P x0, (memA _).2 ⟨⟨x0, rfl⟩, he⟩⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Tw.restrict hA)
  obtain ⟨⟨x, hxA⟩, hx⟩ := hμ.exists_hasEigenvector
  have hx1 : Tw x = μ • x := congrArg Subtype.val hx.apply_eq_smul
  have hx0 : x ≠ 0 := fun e => hx.2 (Subtype.ext e)
  obtain ⟨hxI, hxM⟩ := (memA x).1 hxA
  have pT : ∀ k : ℕ, (Tw ^ k) x = μ ^ k • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hx1, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have pM : ∀ k : ℕ, (Mw ^ k) x = lam ^ k • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hxM, map_smul, ih, smul_smul, pow_succ, mul_comm]
  obtain ⟨x1, rfl⟩ := hxI
  have e1 : μ ^ r = lam ^ (2 * r) := by
    have := hp x1
    rw [pT, pM] at this
    exact smul_left_injective ℂ hx0 this
  have nμ : ‖μ‖ = ‖lam‖ ^ 2 := by
    have := congrArg norm e1
    rw [norm_pow, norm_pow, pow_mul] at this
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) hr.ne').1 this
  have μ0 : μ ≠ 0 := fun e => by
    rw [e, norm_zero] at nμ
    exact hl (norm_eq_zero.1 (by simpa using nμ.symm))
  by_contra hcon
  push Not at hcon
  let f : Module.End ℂ X := Tx - (a * μ) • 1
  have finj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y hy => by
    by_contra y0
    have h1 : Tx y = (a * μ) • y := by simpa [f, sub_eq_zero] using hy
    exact μ0 (hcon y μ y0 h1 nμ)
  have fsur := LinearMap.injective_iff_surjective.1 finj
  let g0 : Module.End ℂ W := a • Tw - (a * μ) • 1
  have hg : ∀ w ∈ I, g0 w ∈ I := fun w hw => by
    exact I.sub_mem (I.smul_mem _ (hIT w hw)) (I.smul_mem _ hw)
  let g : Module.End ℂ I := g0.restrict hg
  have gsur : Function.Surjective g := fun ⟨w, hw⟩ => by
    obtain ⟨x, rfl⟩ := hw
    obtain ⟨x', rfl⟩ := fsur x
    refine ⟨⟨P x', ⟨x', rfl⟩⟩, Subtype.ext ?_⟩
    show a • Tw (P x') - (a * μ) • P x' = P (Tx x' - (a * μ) • x')
    rw [map_sub, hT, map_smul]
  have ginj := LinearMap.injective_iff_surjective.2 gsur
  have : g ⟨P x1, ⟨x1, rfl⟩⟩ = 0 := Subtype.ext (by
    show a • Tw (P x1) - (a * μ) • P x1 = 0
    rw [hx1, smul_smul, sub_self])
  exact hx0 (congrArg Subtype.val (ginj (this.trans (map_zero g).symm)))
end la
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
def DoubleCosetOperator₆ (J : Subgroup G) (t : G) (hf : (dc J t).Finite) : V →ₗ[ℂ] V := ∑ c ∈ hf.toFinset, π c.out
theorem HL_eq_finsum_cosets (J : Subgroup G) (t : G) (hf : (dc J t).Finite) (y : V) :
    DoubleCosetOperator₆ π J t hf y = ∑ᶠ c ∈ dc J t, π c.out y := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]; simp [DoubleCosetOperator₆, LinearMap.sum_apply]
def HasUnipotentConjFactorisation (J U : Subgroup G) (t : G) : Prop := ∀ j ∈ J, ∃ a ∈ J ⊓ U, t⁻¹ * (a⁻¹ * j) * t ∈ J
variable {π} {J U : Subgroup G} {t m z : G}
theorem out_form (h : HasUnipotentConjFactorisation J U t) {c} (hc : c ∈ dc J t) : ∃ a ∈ J ⊓ U, ∃ j ∈ J, c.out = a * t * j := by
  obtain ⟨u, hu, u', hu', e⟩ := out_dc' hc
  obtain ⟨a, ha, hj⟩ := h u hu
  exact ⟨a, ha, _, J.mul_mem hj hu', by rw [e]; group⟩
theorem HL_sub_ncard_smul_mem_cv (h : HasUnipotentConjFactorisation J U t) (hf) {y} (hy : y ∈ fx π J) :
    DoubleCosetOperator₆ π J t hf y - ((dc J t).ncard : ℂ) • π t y ∈ cv π U := by
  have : DoubleCosetOperator₆ π J t hf y - ((dc J t).ncard : ℂ) • π t y = ∑ c ∈ hf.toFinset, (π c.out y - π t y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Set.ncard_eq_toFinset_card _ hf, Nat.cast_smul_eq_nsmul]
    simp [DoubleCosetOperator₆, LinearMap.sum_apply]
  rw [this]
  refine sum_mem fun c hc => ?_
  obtain ⟨a, ha, j, hj, e⟩ := out_form h (hf.mem_toFinset.1 hc)
  rw [e, pi_mul (a * t) j, hy j hj, pi_mul a t]
  exact action_sub_mem_coinvariantsKer (Subgroup.mem_inf.1 ha).2 _
theorem HL_mem_fx (hf : (dc J t).Finite) {y} (hy : y ∈ fx π J) : DoubleCosetOperator₆ π J t hf y ∈ fx π J := fun j hj => by
  rw [HL_eq_finsum_cosets]; exact hecke_apply_fixed π hf hy hj
theorem ncard_pos (hf : (dc J t).Finite) : 0 < (dc J t).ncard :=
  (Set.ncard_pos hf).2 ⟨_, 1, one_mem _, rfl⟩
def Wop (π : Representation ℂ G V) (U : Subgroup G) (g : G) (h : ∀ u ∈ U, g * u * g⁻¹ ∈ U) :
    Module.End ℂ (V ⧸ cv π U) :=
  (cv π U).mapQ (cv π U) (π g) fun _ hx => action_mem_coinvariantsKer_of_conj h hx
theorem Wop_mk (h : ∀ u ∈ U, t * u * t⁻¹ ∈ U) (x : V) :
    Wop π U t h ((cv π U).mkQ x) = (cv π U).mkQ (π t x) := rfl
theorem Wop_pow (h : ∀ u ∈ U, t * u * t⁻¹ ∈ U) (k : ℕ) (x : V) :
    (Wop π U t h ^ k) ((cv π U).mkQ x) = (cv π U).mkQ (π (t ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, Wop_mk, pow_succ', pi_mul]
theorem eig [FiniteDimensional ℂ (fx π J)] (fm : (dc J m).Finite) (ft : (dc J t).Finite)
    (hm : HasUnipotentConjFactorisation J U m) (ht : HasUnipotentConjFactorisation J U t) (nm : ∀ u ∈ U, m * u * m⁻¹ ∈ U) (nm' : ∀ u ∈ U, m⁻¹ * u * m ∈ U)
    (nt : ∀ u ∈ U, t * u * t⁻¹ ∈ U) (e : t = m ^ 2 * z) (cz : m * z = z * m) {r : ℕ} (hr : 0 < r) (hz : z ^ r ∈ J)
    {y0 : V} {lam : ℂ} (h0 : y0 ∈ fx π J) (hn : y0 ∉ cv π U) (he : π m y0 - lam • y0 ∈ cv π U) :
    ∃ (y : V) (μ : ℂ), y ≠ 0 ∧ y ∈ fx π J ∧ DoubleCosetOperator₆ π J t ft y = (((dc J t).ncard : ℂ) * μ) • y ∧ ‖μ‖ = ‖lam‖ ^ 2 ∧ μ ≠ 0 := by
  have a0 : ((dc J t).ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ncard_pos ft).ne'
  have b0 : ((dc J m).ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ncard_pos fm).ne'
  have cmt : Commute t m := by
    rw [e]; exact ((Commute.refl m).pow_left 2).mul_left (show z * m = m * z from cz.symm)
  let P : fx π J →ₗ[ℂ] V ⧸ cv π U := (cv π U).mkQ ∘ₗ (fx π J).subtype
  let Tx : Module.End ℂ (fx π J) := (DoubleCosetOperator₆ π J t ft).restrict fun _ hy => HL_mem_fx ft hy
  let Mx : Module.End ℂ (fx π J) := (DoubleCosetOperator₆ π J m fm).restrict fun _ hy => HL_mem_fx fm hy
  have lam0 : lam ≠ 0 := fun l => hn (by
    rw [l, zero_smul, sub_zero] at he
    have := action_mem_coinvariantsKer_of_conj (A := U) (B := U) (g := m⁻¹) (by simpa using nm') he
    rwa [LocalHarmonicAnalysis.Jac.pi_inv] at this)
  obtain ⟨y, μ, y1, y2, y3, y4⟩ := exists_eigenvector_norm_eq_sq P Tx Mx (Wop π U t nt) (Wop π U m nm) a0 b0
    (fun x => (Submodule.Quotient.eq _).2 (HL_sub_ncard_smul_mem_cv ht ft x.2))
    (fun x => (Submodule.Quotient.eq _).2 (HL_sub_ncard_smul_mem_cv hm fm x.2))
    (fun w => by
      obtain ⟨x, rfl⟩ := (cv π U).mkQ_surjective w
      rw [Wop_mk, Wop_mk, Wop_mk, Wop_mk, ← pi_mul, ← pi_mul, cmt.eq])
    (x0 := ⟨y0, h0⟩) (lam := lam) (fun h => hn ((Submodule.Quotient.mk_eq_zero _).1 h))
    ((Submodule.Quotient.eq _).2 he) lam0 hr (fun x => by
      show (Wop π U t nt ^ r) ((cv π U).mkQ x.1) = (Wop π U m nm ^ (2 * r)) ((cv π U).mkQ x.1)
      rw [Wop_pow, Wop_pow]
      have : t ^ r = m ^ (2 * r) * z ^ r := by
        have c2 : Commute (m ^ 2) z := Commute.pow_left (show Commute m z from cz) 2
        rw [e, c2.mul_pow, ← pow_mul]
      rw [this, pi_mul, x.2 _ hz])
  exact ⟨y.1, μ, fun h => y1 (Subtype.ext h), y.2, congrArg Subtype.val y2, y3, y4⟩
theorem card_vol {H C : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (m : Measure H) [m.IsMulLeftInvariant] (A B : Subgroup H) (hB : MeasurableSet (B : Set H)) (hBA : B ≤ A)
    (D : Set C) (hD : D.Finite) (f : H → C) (s2 : ∀ c ∈ D, ∃ a ∈ A, f a = c) (s1 : ∀ a ∈ A, f a ∈ D)
    (s3 : ∀ a ∈ A, ∀ a' ∈ A, (f a = f a' ↔ a⁻¹ * a' ∈ B)) :
    (D.ncard : ENNReal) * m B = m A := by
  choose! r r1 r2 using s2
  have cov : (A : Set H) = ⋃ c ∈ hD.toFinset, r c • (B : Set H) := by
    ext a; constructor
    · intro ha
      refine Set.mem_iUnion₂.2 ⟨f a, by simpa using s1 a ha, Set.mem_smul_set.2 ⟨(r (f a))⁻¹ * a, ?_, by simp⟩⟩
      exact (s3 _ (r1 _ (s1 a ha)) _ ha).1 (r2 _ (s1 a ha))
    · intro h
      obtain ⟨c, hc, h⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 h
      exact mul_mem (r1 c (by simpa using hc)) (hBA hb)
  have fb : ∀ c ∈ D, ∀ b ∈ B, f (r c * b) = c := fun c hc b hb => by
    exact ((s3 _ (r1 c hc) _ (mul_mem (r1 c hc) (hBA hb))).2 (by simpa using hb)).symm.trans (r2 c hc)
  rw [cov, measure_biUnion_finset]
  · simp only [measure_smul]
    rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hD]
  · intro c hc c' hc' e
    refine Set.disjoint_left.2 fun x h h' => e ?_
    obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 h
    obtain ⟨b', hb', e'⟩ := Set.mem_smul_set.1 h'
    have := fb c (by simpa using hc) b hb
    have k := fb c' (by simpa using hc') b' hb'
    rw [smul_eq_mul] at e'
    rw [e'] at k
    exact this ▸ k ▸ rfl
  · intro c _; exact hB.const_smul _
theorem count {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {N J : Subgroup H} {t : H} (hNc : IsClosed (N : Set H)) (hJo : IsOpen (J : Set H)) (hJc : IsCompact (J : Set H))
    (con : ∀ a ∈ J ⊓ N, t * a * t⁻¹ ∈ J ⊓ N) (nor : ∀ x ∈ N, t⁻¹ * x * t ∈ N) (fac : HasUnipotentConjFactorisation J N t)
    (hf : (dc J t).Finite) {c : NNReal} (hc : IsMod N t c) : ((dc J t).ncard : ℝ) * c = 1 := by
  obtain ⟨μ, hμ, e⟩ := hc
  let A : Subgroup N := J.comap N.subtype
  let B : Subgroup N := J.comap ((MulAut.conj t⁻¹).toMonoidHom.comp N.subtype)
  have Be : ∀ x : N, x ∈ B ↔ t⁻¹ * x.1 * t ∈ J := fun x => by
    show (MulAut.conj t⁻¹) x.1 ∈ J ↔ _
    rw [MulAut.conj_apply, inv_inv]
  have hB : IsOpen (B : Set N) := by
    have : (B : Set N) = (fun x : N => t⁻¹ * x.1 * t) ⁻¹' (J : Set H) := by ext x; exact Be x
    rw [this]
    exact hJo.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hA : IsOpen (A : Set N) := hJo.preimage continuous_subtype_val
  have hAc : IsCompact (A : Set N) := hNc.isClosedEmbedding_subtypeVal.isCompact_preimage hJc
  have key := card_vol μ A B hB.measurableSet (fun x hx => by
      have h := con _ ⟨(Be x).1 hx, nor _ x.2⟩
      have e2 : t * (t⁻¹ * x.1 * t) * t⁻¹ = x.1 := by group
      rw [e2] at h
      exact h.1) (dc J t) hf
    (fun x => ((x.1 * t : H) : H ⧸ J)) (fun c hc => by
      obtain ⟨u, hu, rfl⟩ := hc
      obtain ⟨a, ha, h⟩ := fac u hu
      refine ⟨⟨a, (Subgroup.mem_inf.1 ha).2⟩, (Subgroup.mem_inf.1 ha).1, QuotientGroup.eq.2 ?_⟩
      convert h using 1; group) (fun a ha => ⟨a.1, ha, rfl⟩) (fun a _ a' _ => by
      rw [QuotientGroup.eq, Be]
      have e1 : (a.1 * t)⁻¹ * (a'.1 * t) = t⁻¹ * (a⁻¹ * a').1 * t := by simp [mul_assoc]
      rw [e1])
  have eJ := e J hJo.measurableSet
  have p1 : μ (A : Set N) ≠ 0 := (hA.measure_pos μ ⟨1, one_mem A⟩).ne'
  have p2 : μ (A : Set N) ≠ ⊤ := hAc.measure_lt_top.ne
  have eB : μ (B : Set N) = c * μ (A : Set N) := by
    have e1 : (B : Set N) = {x | t⁻¹ * x.1 * t ∈ (J : Set H)} := by ext x; exact Be x
    have e2 : (A : Set N) = {x | x.1 ∈ (J : Set H)} := rfl
    rw [e1, e2]; exact eJ
  rw [eB] at key
  have := congrArg ENNReal.toReal key
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at this
  have q : (μ (A : Set N)).toReal ≠ 0 := (ENNReal.toReal_pos p1 p2).ne'
  field_simp at this
  exact this
end UnitaryBaseChange.JacquetHeckeEigenvector
