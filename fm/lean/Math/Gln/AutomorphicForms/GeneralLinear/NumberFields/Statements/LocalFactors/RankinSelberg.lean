import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.RankinSelbergStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.LocalComponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.LocalComponentFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GeneralLinearForms.SymmetricFunctions (dg sup twoRhoPairing)
open GeneralLinearForms.RankinSelbergDefinitions (up lastRow₄)
open GeneralLinearForms.Local (Has lr CompletionLanglandsSubgroup PlaceOf)
open GeneralLinearForms.LanglandsGroupStatements (FunctorialLifts₂.sat)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Pairs
section
variable {F : Type} [NormedField F] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin n) F) V} {ψ : AddChar F ℂ}
theorem model_iff {Λ} : IsModel σ ψ Λ ↔ WeightedShifting.IsModel σ ψ Λ := ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
theorem self_iff [MeasurableSpace F] {μ : Measure F} {δ} : IsSelfDual μ ψ δ ↔ WeightedShifting.IsSelfDual μ ψ δ := ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
theorem above_eq (u : GL (Fin n) F) : above u = sup 0 u := by simp [above, sup]
end

theorem localField : LocalField := fun F _ _ _ _ _ μ ψ δ h n j j' V _ _ σ Λ e m => WeightedShifting.result F μ ψ δ (self_iff.1 h) n j j' V σ Λ e (model_iff.1 m)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ}
section
variable {μ : Measure (v.adicCompletion K)} {ψ : AddChar (v.adicCompletion K) ℂ} {ϖ : (v.adicCompletion K)ˣ}
theorem standard_iff : IsStandard μ ψ ↔ GodementJacquetLocalFactors.IsStandard μ ψ := and_congr .rfl (exists_congr fun _ => self_iff)
theorem functional_iff {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GeneralLinearAtPlace v n) V} {Λ} : IsFunctional σ ψ Λ ↔ GeneralLinearForms.Pairs.Models.Functional σ ψ Λ := by
  simp only [IsFunctional, above_eq]; rfl
theorem whittaker_eq {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GeneralLinearAtPlace v n) V) (ψ) : whittakerModel σ ψ = GeneralLinearForms.Pairs.whittakerModel σ ψ := by
  simp only [whittakerModel, functional_iff]; rfl
theorem lastRow_eq (h : GeneralLinearAtPlace v m) : lastRow h = lastRow₄ h := by
  funext k; simp [lastRow, lastRow₄, RankinSelbergDefinitions.lastEntry, ite_apply]
theorem onCell_val (A : GeneralLinearAtPlace v m → ℂ) (l) (o : GeneralLinearAtPlace v m) : onCell ϖ A l (of.symm o.val) = A (dg (fun i => ϖ ^ l i) * o) := by
  rw [← GeneralLinearForms.Pairs.extendByZero_val A]
  refine congrArg (byZero A) ?_
  funext i k; simp [dg]
theorem onCell_eq (A : GeneralLinearAtPlace v m → ℂ) (l x) : onCell ϖ A l x = GodementJacquet.ex0 (fun κ => A (dg (fun i => ϖ ^ l i) * κ)) x := by
  by_cases h : IsUnit (of x)
  · obtain ⟨o, e⟩ := h
    obtain rfl : x = of.symm o.val := by rw [e]; rfl
    rw [onCell_val, GeneralLinearForms.Pairs.extendByZero_val]
  · rw [GodementJacquet.ex0, dite_eq_right h, onCell, byZero, dite_eq_right]
    rwa [show (of fun i k => ϖ.val ^ l i * x i k) = (dg fun i => ϖ ^ l i).val * of x by ext i k; simp [dg], Units.isUnit_units_mul]
theorem cell_eq (A : GeneralLinearAtPlace v m → ℂ) : cell μ ϖ A = GeneralLinearForms.Pairs.cell μ ϖ A := by
  funext l; simp only [cell, onCell_eq]; rfl
theorem ratio_iff {β} {A : GeneralLinearAtPlace v m → ℂ} {F} : IsRatio μ ϖ n β A F ↔ GeneralLinearForms.Pairs.IsRatio μ ϖ n β A F := by
  simp only [IsRatio, cell_eq, imp_and, forall_and]; rfl
theorem left_eq (le : m ≤ n) (W : GeneralLinearAtPlace v n → ℂ) (W' : GeneralLinearAtPlace v m → ℂ) (Φ) : left W W' Φ = GeneralLinearForms.Pairs.Datum.left ⟨W, W', Φ⟩ le := by
  funext h
  have : byZero W (block n h 0) = W (up le h) := (GeneralLinearForms.Pairs.extendByZero_block le W h 0).trans (by rw [GeneralLinearForms.Pairs.rows_zero, mul_one])
  rw [left, this, lastRow_eq]; rfl
theorem right_eq (W : GeneralLinearAtPlace v n → ℂ) (W' : GeneralLinearAtPlace v m → ℂ) (Φ) : right μ ψ W W' Φ = GeneralLinearForms.Pairs.Datum.right μ ψ ⟨W, W', Φ⟩ := by
  funext h; rw [right, lastRow_eq]; rfl
theorem hasFactors {le : m ≤ n} {𝒲 𝒲' β ε} (h : GeneralLinearForms.Pairs.HasFactors μ ψ ϖ le (GeneralLinearForms.Pairs.rankinSelbergData 𝒲 𝒲') β ε) : HasFactors μ ψ ϖ 𝒲 𝒲' β ε := by
  refine ⟨fun W a W' b Φ c => ?_, .trans (congrArg _ (Set.ext fun F => ?_)) h.left, .trans (congrArg _ (Set.ext fun F => ?_)) h.right⟩ <;>
    simp only [ratio_iff, left_eq le, right_eq]
  · exact h.equation ⟨W, W', Φ⟩ ⟨a, b, c⟩
  all_goals exact ⟨fun ⟨W, a, W', b, Φ, c, r⟩ => ⟨⟨W, W', Φ⟩, ⟨a, b, c⟩, r⟩, fun ⟨d, ⟨a, b, c⟩, r⟩ => ⟨d.W, a, d.W', b, d.Φ, c, r⟩⟩
end

theorem exists_level {U : Set (GeneralLinearAtPlace v n)} (o : IsOpen U) (h : 1 ∈ U) : ∃ t : v.adicCompletion K, t ≠ 0 ∧ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t ⊆ U := by
  have c := GeneralLinearForms.Pairs.isCompact_integralGL₇ (v := v) (n := n) |>.diff o
  by_cases e : ((KO v n : Set (GeneralLinearAtPlace v n)) \ U).Nonempty
  · have ct : Continuous fun (g : GeneralLinearAtPlace v n) i k => (g.val - 1) i k := continuous_pi fun i => continuous_pi fun k => (Units.continuous_val.sub continuous_const).matrix_elem i k
    obtain ⟨g, hg, mn⟩ := c.exists_isMinOn e ct.norm.continuousOn
    have p : 0 < ‖fun i k => (g.val - 1) i k‖ := norm_pos_iff.2 fun z => hg.2 (by rwa [show g = 1 from Units.ext (sub_eq_zero.1 z)])
    obtain ⟨t, t0, lt⟩ := GeneralLinearForms.Pairs.exists_lt (v := v) p
    refine ⟨t, t0, fun k hk => by_contra fun x => (lt.trans_le (isMinOn_iff.1 mn k ⟨hk.1, x⟩)).not_ge ?_⟩
    exact (WeightedShifting.norm_le_iff (norm_nonneg _)).2 hk.2
  · obtain ⟨t, t0, -⟩ := GeneralLinearForms.Pairs.exists_lt (v := v) one_pos
    exact ⟨t, t0, fun k hk => by_contra fun x => e ⟨k, hk.1, x⟩⟩

theorem comp {π : CuspidalRep K} (c : π.Component v) : GodementJacquetLocalFactors.IsComponent π.form c.σ c.i := ((Factor.core (s_form K)).comp π v c).1
theorem eigen {π : CuspidalRep K} (c : π.Component v) : SatakeSystemBackground.Eigen π.form := have := Main.Top.s_Ra_adelesLocallyCompact K; (GodementJacquetLocalFactors.s_model K _ v _ _ _ (comp c)).1

theorem free : Free where
  localField := localField
  standard K _ _ v := have ⟨μ, ψ, h⟩ := (GodementJacquetLocalFactors.rankinFactors K v).1; ⟨μ, ψ, standard_iff.2 h⟩
  invariant K _ _ v μ ψ ϖ m A g s u l o := by
    have := Main.Top.s_Ra_adelesLocallyCompact K
    obtain ⟨L, rfl, rfl, rfl⟩ := GeneralLinearForms.Pairs.exists_place (standard_iff.1 s) u
    obtain ⟨t, t0, h⟩ := exists_level o fun h => by rw [mul_one]
    simp only [cell_eq]
    exact GeneralLinearForms.Pairs.s_invariant K v L m A g ⟨l, t, t0, fun k a b => h ⟨a, b⟩⟩
  generic K _ _ π v c μ ψ s := by
    have := Main.Top.s_Ra_adelesLocallyCompact K
    have s := standard_iff.1 s
    obtain ⟨Λ, h⟩ := ((GodementJacquetLocalFactors.rankinFactors K v).2 μ ψ _ _ _ _ s (comp c)).1
    obtain ⟨L₀, -⟩ := GeneralLinearForms.Pairs.exists_standard' K
    obtain ⟨L, rfl, rfl, -⟩ := GeneralLinearForms.Pairs.exists_place s (L₀ v).unif
    obtain ⟨Λ₀, -, -, u, -⟩ := GeneralLinearForms.Pairs.Models.basic L (GeneralLinearForms.Pairs.s_howe K v L) (GeneralLinearForms.Pairs.s_mirabolic K v L) s (comp c)
    have h := model_iff.2 h
    refine ⟨Λ, h, fun Λ' h' => ?_⟩
    obtain ⟨a, rfl⟩ := u Λ (functional_iff.1 h.whittaker)
    obtain ⟨b, rfl⟩ := u Λ' (functional_iff.1 h')
    obtain ⟨x, hx⟩ := GodementJacquetLocalFactors.Model.exists_ne c.irreducible
    have a0 : a ≠ 0 := fun e => hx (h.injective x (funext fun g => by simp [coef, e]))
    exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ a0]⟩
  factor K _ _ π v c μ ψ Λ j s M le := by
    rw [(Factor.core (s_form K)).roots]
    exact ((GodementJacquetLocalFactors.rankinFactors K v).2 μ ψ _ _ _ _ (standard_iff.1 s) (comp c)).2 Λ j (model_iff.1 M) le

theorem roots_ae (k : GoodField₂.GoodFieldProperties K) {π : CuspidalRep K} (c : π.Component v) : π.roots =ᶠ[cofinite] FunctorialLifts₂.sat π.form :=
  (Sum.of_form k.level π _).1 ((eigen c).mono fun _ h => LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat h)

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  have P := GeneralLinearForms.Pairs.LocalComponents₂.premises (K := K) g
  have k := GoodField₂.formProperties_of_good g
  obtain ⟨D, hD⟩ := Main.Top.adelic_analysis_aux_one K
  refine ⟨fun π v c μ ψ ϖ s u W hW => ?_, fun π v c μ ψ Λ j j' x F F' s M e a b z => ?_, fun π π' v c c' μ ψ ϖ le s u => ?_⟩
  · have s := standard_iff.1 s
    obtain ⟨L, rfl, rfl, rfl⟩ := GeneralLinearForms.Pairs.exists_place s u
    obtain ⟨-, e, h⟩ := GeneralLinearForms.Pairs.models K v L s _ (eigen c) 1
    simp only [GeneralLinearForms.Pairs.mulShift_one'] at e h
    simp only [onCell_val]
    exact (h W (e _ _ _ (comp c) ▸ whittaker_eq c.σ L.ψ ▸ hW)).2.2 P.1 P.2.1 P.2.2.2.1.1.1
  · rw [(Factor.core (s_form K)).roots] at a b
    rw [(GodementJacquetLocalFactors.rankin K).2 P.2.2.2.2.2 v μ ψ _ _ _ _ Λ j j' D x F F' (standard_iff.1 s) (comp c) (model_iff.1 M) e hD a b z, k.level.data, epsilon, Factor.radius_eq hD]
    simp [Isobaric.rootNumber, Isobaric.conductor, Isobaric.rank]
  · have ae : (tensor {π} {π'}).roots =ᶠ[cofinite] GeneralLinearForms.Pairs.product π.form π'.form := by
      filter_upwards [Sum.unramified k.level {π}, Sum.unramified k.level {π'}, roots_ae k c, roots_ae k c'] with w a a' b b'
      exact (k.lifts.of_tensor _ _ w _ _ ⟨a, Sum.roots_single π ▸ b⟩ ⟨a', Sum.roots_single π' ▸ b'⟩).2
    have has := Sum.has k.level k.shift _ ae
    obtain ⟨-, rk, r, -⟩ := k.sum.max _ _ _ has ae
    obtain ⟨e, he, H⟩ := (GeneralLinearForms.Pairs.factors K P π.form π'.form le (eigen c) (eigen c')).2 _ D v μ ψ ϖ _ _ _ _ _ _ has hD (standard_iff.1 s) u (comp c) (comp c')
    refine ⟨e, he, ?_⟩
    rw [whittaker_eq, whittaker_eq, ← r]
    convert hasFactors H using 3 with z
    rw [epsilon, GeneralLinearForms.Pairs.epsilon, (k.sum.eps _ v).1, (k.sum.eps _ v).2, rk, Factor.radius_eq hD, zpow_natCast]

theorem same_rank [RankinSelbergDefinitions.AdeleTopologyProperties K] {R : Local.Family} (C : GeneralLinearForms.Pairs.Correspondence K R) {p : Nat.Primes} {t : K →+* PadicAlgCl p} (pl : PlaceOf t v) {π π' : CuspidalRep K} (c : π.Component v)
    (c' : π'.Component v) (e : π.n = π'.n) : (∀ x ∈ CompletionLanglandsSubgroup t, R t (FunctorialLifts₂.sat π.form) x = R t (FunctorialLifts₂.sat π'.form) x) ↔ Isomorphic c c' := by
  have a := comp c
  have a' := comp c'
  obtain ⟨n, hn, S, ne, ge⟩ := π
  obtain ⟨n', hn', S', ne', ge'⟩ := π'
  obtain rfl : n = n' := e
  exact (C n hn _ _ _ _ v _ _ _ _ _ _ p t a a' pl).trans ⟨fun ⟨i⟩ => ⟨rfl, i.toLinearEquiv, fun x y => LinearMap.congr_fun (i.isIntertwining' x) y⟩,
    fun ⟨_, i, h⟩ => ⟨.mk i fun x => LinearMap.ext (h x)⟩⟩

theorem core [RankinSelbergDefinitions.AdeleTopologyProperties K] {R : Local.Family} (C : GeneralLinearForms.Pairs.Correspondence K R) (L : Langlands) (ε : K →+* Qbar) (B : L.Bijection ε) {p : Nat.Primes} {t : K →+* PadicAlgCl p} (pl : PlaceOf t v)
    (mem : ∀ g, L.fin p g ∈ L.sub ε ↔ g ∈ CompletionLanglandsSubgroup t) {π π' : CuspidalRep K} (c : π.Component v) (c' : π'.Component v) (a : ∀ x, L.χ ε {π} (L.fin p x) = R t (FunctorialLifts₂.sat π.form) x)
    (a' : ∀ x, L.χ ε {π'} (L.fin p x) = R t (FunctorialLifts₂.sat π'.form) x) : L.χ ε {π} ∘ L.fin p = L.χ ε {π'} ∘ L.fin p ↔ Isomorphic c c' := by
  have one (π : CuspidalRep K) : (L.χ ε {π} ∘ L.fin p) 1 = π.n := by
    obtain ⟨ρ, h⟩ := B.parameter {π}
    have := h 1
    rw [map_one, OneMemClass.coe_one, OneMemClass.coe_one, trace_one, Fintype.card_fin] at this
    simpa [Isobaric.rank] using this
  by_cases e : π.n = π'.n
  · rw [← same_rank C pl c c' e]
    refine ⟨fun h x _ => (a x).symm.trans ((congrFun h x).trans (a' x)), fun h => funext fun x => ?_⟩
    by_cases m : L.fin p x ∈ L.sub ε
    · exact (a x).trans ((h x ((mem x).1 m)).trans (a' x).symm)
    · exact (B.off _ _ m).trans (B.off _ _ m).symm
  · refine iff_of_false (fun h => e ?_) fun ⟨h, _⟩ => e h
    have := one π
    rw [h, one π'] at this
    exact_mod_cast this.symm

theorem group [Footing] (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K) : Group Good W.L K := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  have P := GeneralLinearForms.Pairs.LocalComponents₂.premises (K := K) g
  have k := GoodField₂.formProperties_of_good g
  have l := W.loc K g
  have T := W.compatibility_of_good K g
  have C := GeneralLinearForms.Pairs.correspondence K (GeneralLinearForms.Pairs.LocalComponents₂.locality P l.parameters.1 l.functoriality.2.2.1) (GeneralLinearForms.Pairs.LocalComponents₂.injectivity P l.parameters.1 l.functoriality.2.2.1)
  have val {v} {π : CuspidalRep K} (c : π.Component v) (p : Nat.Primes) (t : K →+* PadicAlgCl p) : W.M.fam t (Isobaric.roots {π}) = W.M.fam t (FunctorialLifts₂.sat π.form) := by
    obtain ⟨φ, t⟩ := GoodField₂.Group.tr g k.sum W.toScene {π}
    rw [W.liftingCondition.well K φ _ t, W.liftingCondition.well K φ _ (((W.liftingCondition.rules K).2.2.1.congr _ _ _ t).2 (Sum.roots_single π ▸ roots_ae k c))]
  have fin (ε : K →+* Qbar) (p : Nat.Primes) (v) (π π' : CuspidalRep K) (c : π.Component v) (c' : π'.Component v) (pl : PlaceOf ((W.L.padic p).comp ε) v) :=
    core C W.L ε ((W.laws K g).bijection ε) pl (fun x => (T.fin ε p x).1) c c' (fun x => val c p _ ▸ (T.fin ε p x).2 {π}) fun x => val c' p _ ▸ (T.fin ε p x).2 {π'}
  exact ⟨fun ε p _ => fin ε ⟨p, Fact.out⟩⟩

end GeneralLinearForms.MainStatements₂.Pairs
