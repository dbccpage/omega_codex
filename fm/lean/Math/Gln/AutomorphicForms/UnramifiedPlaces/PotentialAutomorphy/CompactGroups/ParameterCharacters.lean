import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.Characters
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.BoundedPairings

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

namespace ParameterCharacterTheory
variable {K : Type} [Field K] [NumberField K] {R : Sys K → Prop}

theorem means (K : Type) [Field K] [NumberField K] : PlaceMeanRules K := GeneralLinearForms.LanglandsGroupStatements.dirichletMeanRulesImplication_holds GeneralLinearForms.LanglandsGroupStatements.s_chr K

section
variable {ι : Type} {α : ι → Sys K} {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] {μ : Measure G} {Fr : Pl K → G}

theorem Ip_classFunction_eq_integral (l : Law R α G μ Fr) {f g : G → ℂ} (cf : Continuous f) (cg : Continuous g) (kf : ∀ x h, f (h * x * h⁻¹) = f x) (kg : ∀ x h, g (h * x * h⁻¹) = g x)
    {φ ψ : Pl K → ℂ} (ef : ∀ᶠ v in cofinite, f (Fr v) = φ v) (eg : ∀ᶠ v in cofinite, g (Fr v) = ψ v) : HasMeanInnerProduct φ ψ (∫ x, f x * conj (g x) ∂μ) := by
  let F : C(G, ℂ) := ⟨fun x => f x * conj (g x), cf.mul (continuous_conj.comp cg)⟩
  have k x h : F (h * x * h⁻¹) = F x := congrArg₂ (fun a b : ℂ => a * conj b) (kf x h) (kg x h)
  have b : Bd fun v => F (Fr v) := ⟨‖F‖, fun v => F.norm_coe_le_norm _⟩
  have e : (fun v => F (Fr v)) =ᶠ[cofinite] fun v => φ v * conj (ψ v) :=
    (ef.and eg).mono fun v h => congrArg₂ (fun a b : ℂ => a * conj b) h.1 h.2
  exact (means K).ae _ _ _ b e (l.mean F k)

omit [CompactSpace G] [MeasurableSpace G] in
theorem trace_ae {d : ℕ} {ρ : URep G d} {a : Sys K} (h : ∀ᶠ v in cofinite, eig ρ (Fr v) = a v) : ∀ᶠ v in cofinite, (ρ (Fr v)).val.trace = tr a v :=
  h.mono fun v h => (AlgA.eig_sum ρ (Fr v)).symm.trans (congrArg Multiset.sum h)

theorem inner_trace_eq_integral_character (l : Law R α G μ Fr) {d e : ℕ} {ρ : URep G d} {σ : URep G e} {a b : Sys K} (ha : ∀ᶠ v in cofinite, eig ρ (Fr v) = a v)
    (hb : ∀ᶠ v in cofinite, eig σ (Fr v) = b v) : HasMeanInnerProduct (tr a) (tr b) (∫ x, (ρ x).val.trace * conj (σ x).val.trace ∂μ) :=
  Ip_classFunction_eq_integral l (LawA.cont ρ).matrix_trace (LawA.cont σ).matrix_trace (AlgA.trace_conj ρ) (AlgA.trace_conj σ) (trace_ae ha) (trace_ae hb)
end

theorem both {a b : Sys K} (ha : R a) (hb : R b) : ∀ i : Bool, R (cond i a b)
  | true => ha
  | false => hb

theorem one_member (A : ParameterCharacterTheory₂ R) {α : Sys K} {r : ℕ} {β : Fin r → Sys K} (rα : R α) (i : Irr α) (rβ : ∀ t, R (β t)) (e : α =ᶠ[cofinite] ∑ t, β t) :
    ∃ t, α =ᶠ[cofinite] β t := by
  have M := means K
  have bα := M.tm α (A.tm α rα)
  have bβ t := M.tm _ (A.tm _ (rβ t))
  have e' : tr α =ᶠ[cofinite] ∑ t, tr (β t) := e.mono fun v h => by
    rw [Finset.sum_apply] at h ⊢
    exact (congrArg Multiset.sum h).trans (Multiset.sum_sum _ _)
  choose a ha using fun t => A.ip (β t) α (rβ t) rα
  have s := Pair.sum_l M Finset.univ (fun t => tr (β t)) (fun t => (a t : ℂ)) bα fun t _ => ⟨bβ t, ha t⟩
  have u := Pair.unique (Pair.congr M bα bα e' .rfl i) s
  obtain ⟨t, ht⟩ := AlgA.exists_one u
  have h1 := ha t
  rw [ht, Nat.cast_one] at h1
  choose k hk using fun j => A.ip (β t) (β j) (rβ t) (rβ j)
  have s' := Pair.sum_r M Finset.univ (fun j => tr (β j)) (fun j => (k j : ℂ)) (bβ t) fun j _ => ⟨bβ j, hk j⟩
  have u' := Pair.unique (Pair.congr M (bβ t) bα .rfl e' h1) s'
  have u'' : 1 = ∑ j, k j := by exact_mod_cast u'
  have le : k t ≤ 1 := (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans u''.ge
  have bw := Pair.bd_sub bα (bβ t)
  have hw := Pair.sub_l M bα (bβ t) bw (Pair.sub_r M bα bα (bβ t) i (Pair.symm M h1)) (Pair.sub_r M (bβ t) bα (bβ t) h1 (hk t))
  have z := M.mul _ _ 0 M.one
  have nn (x : ℂ) : ((0 : ℂ) * 1).re ≤ (x * conj x).re := by
    rw [mul_conj, ofReal_re, zero_mul, zero_re]
    exact normSq_nonneg x
  have l := M.le _ _ _ _ ⟨_, fun _ => le_rfl⟩ (Pair.bounded_mul_conj bw bw) (.of_forall fun v => nn _) z hw
  have l' : (1 : ℝ) ≤ k t := by
    simp only [map_one, sub_re, one_re, natCast_re, zero_mul, zero_re] at l
    linarith
  have l'' : 1 ≤ k t := by exact_mod_cast l'
  have zero : (1 : ℂ) - conj 1 - (1 - (k t : ℂ)) = 0 := by
    rw [le_antisymm le l'']
    simp
  rw [zero] at hw
  exact ⟨t, A.eq α (β t) rα (rβ t) hw⟩

end ParameterCharacterTheory
open ParameterCharacterTheory

theorem s_alg : St_alg := by
  intro K _ _ R ae laws
  refine ⟨fun a ha => ?_, fun a b ha hb => ?_, fun a ha => ?_, fun a ha => ?_, fun a b ha hb => ?_, fun a b ha hb c => ?_, fun a ha => ?_⟩
  · obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, Fr, l⟩ := laws Unit (fun _ => a) fun _ => ha
    obtain ⟨d, ρ, h⟩ := l.par ()
    refine ⟨d, h.mono fun v h => ?_⟩
    rw [← h]
    exact ⟨AlgA.eig_card ρ _, AlgA.eig_norm ρ _⟩
  · obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, Fr, l⟩ := laws Bool _ (both ha hb)
    obtain ⟨d, ρ, h⟩ := l.par true
    obtain ⟨e, σ, h'⟩ := l.par false
    obtain ⟨n, τ, k⟩ := AlgA.exists_tensor ρ σ
    exact ae _ _ (l.rep n τ) ((h.and h').mono fun v h => (k _).trans (congrArg₂ tens h.1 h.2))
  · obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, Fr, l⟩ := laws Unit (fun _ => a) fun _ => ha
    obtain ⟨d, ρ, h⟩ := l.par ()
    obtain ⟨n, τ, k⟩ := AlgA.exists_dual ρ
    exact ae _ _ (l.rep n τ) (h.mono fun v h => (k _).trans (congrArg (Multiset.map conj) h))
  · obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, Fr, l⟩ := laws Unit (fun _ => a) fun _ => ha
    obtain ⟨d, ρ, h⟩ := l.par ()
    obtain ⟨n, τ, k⟩ := AlgA.exists_det ρ
    exact ae _ _ (l.rep n τ) (h.mono fun v h => (k _).trans (congrArg (fun m : Multiset ℂ => ({m.prod} : Multiset ℂ)) h))
  · obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, Fr, l⟩ := laws Bool _ (both ha hb)
    obtain ⟨d, ρ, h⟩ := l.par true
    obtain ⟨e, σ, h'⟩ := l.par false
    obtain ⟨m, hm⟩ := AlgA.integral_trace_mul_conj_eq_natCast μ ρ σ
    have i := inner_trace_eq_integral_character l (a := a) (b := b) h h'
    rw [hm] at i
    exact ⟨m, i⟩
  · obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, Fr, l⟩ := laws Bool _ (both ha hb)
    obtain ⟨d, ρ, h⟩ := l.par true
    obtain ⟨e, σ, h'⟩ := l.par false
    have cf : Continuous fun x => (ρ x).val.trace - (σ x).val.trace := (LawA.cont ρ).matrix_trace.sub (LawA.cont σ).matrix_trace
    have kf x y : (ρ (y * x * y⁻¹)).val.trace - (σ (y * x * y⁻¹)).val.trace = (ρ x).val.trace - (σ x).val.trace := by
      rw [AlgA.trace_conj, AlgA.trace_conj]
    have ef : ∀ᶠ v in cofinite, (ρ (Fr v)).val.trace - (σ (Fr v)).val.trace = (tr a - tr b) v :=
      ((trace_ae (a := a) h).and (trace_ae (a := b) h')).mono fun v h => congrArg₂ (fun x y : ℂ => x - y) h.1 h.2
    have z := Pair.unique (Ip_classFunction_eq_integral l cf cf kf kf ef ef) c
    have same := AlgA.eig_eq ρ σ fun g => sub_eq_zero.1 (AlgA.eq_zero_of_integral μ cf z g)
    exact (h.and h').mono fun v h => h.1.symm.trans ((same _).trans h.2)
  · obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, Fr, l⟩ := laws Unit (fun _ => a) fun _ => ha
    obtain ⟨d, ρ, h⟩ := l.par ()
    obtain ⟨r, e, σ, irr, k⟩ := AlgA.exists_split ρ
    refine ⟨r, fun t v => eig (σ t) (Fr v), fun t => ⟨l.rep _ (σ t), ?_⟩, h.mono fun v h => ?_⟩
    · have i := inner_trace_eq_integral_character l (ρ := σ t) (σ := σ t) (a := fun v => eig (σ t) (Fr v)) (b := fun v => eig (σ t) (Fr v)) (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
      rw [AlgA.integral_one μ (σ t) (irr t).1 (irr t).2] at i
      exact i
    · rw [Finset.sum_apply]
      exact h.symm.trans (k _)

theorem s_count (law : St_law) : St_count := by
  intro L _ _ Θ hE
  have A : ParameterCharacterTheory₂ (k := GaussianRationalField) (LanglandsGroupTheory.Represents Θ) := s_alg GaussianRationalField _ (fun _ _ a e => a.congr e) (law L Θ hE GaussianRationalField)
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  by_cases ne : Nonempty (LanglandsGroupTheory.Labels N GaussianRationalField)
  swap
  · exact ⟨∅, Set.countable_empty, fun α h _ => (ne (LanglandsGroupTheory.Represents.absolute h hA).1).elim⟩
  obtain ⟨Λ⟩ := ne
  obtain ⟨Fr, fr⟩ := Λ.eventually_exists.choice
  let W := FormsAsCovers.Close.flow Λ
  obtain ⟨c, hc⟩ := AlgA.exists_untwisted (H := Λ.group) (pos := fun z => Z.pos z) fun g h => Z.pos_mul _ _
  have cnt : (GaussianFoundations.Zeros.Irr W).Countable := by first | exact GaussianFoundations.Zeros.Irr.countable | exact GaussianFoundations.Zeros.Irr.countable _
  refine ⟨(fun (χ : W → ℂ) v => c χ (Fr v)) '' GaussianFoundations.Zeros.Irr W, cnt.image _, fun α h i => ?_⟩
  obtain ⟨d, ρ, hρ⟩ := (LanglandsGroupTheory.Represents.absolute h hA).2 Λ
  obtain ⟨r, e, σ, irr, k⟩ := AlgA.exists_split (H := Λ.group) ρ
  have rep t : LanglandsGroupTheory.Represents Θ fun v : Pl GaussianRationalField => eig (σ t) (Fr v) :=
    ⟨Z, N, Λ, LanglandsGroupTheory.Labels.represents_of_exists (σ t) (fr.mono fun v f => ⟨_, f, rfl⟩)⟩
  have sum : α =ᶠ[cofinite] ∑ t, fun v : Pl GaussianRationalField => eig (σ t) (Fr v) := (fr.and hρ).mono fun v f => by
    rw [Finset.sum_apply]
    exact (f.2 _ f.1).symm.trans (k _)
  obtain ⟨t, ht⟩ := one_member A h i rep sum
  obtain ⟨χ, hχ, τ, tw⟩ := GaussianFoundations.Motives.Conductors.exists_twist (Z := W) ((Matrix.unitaryGroup (Fin (e t)) ℂ).subtype.comp (σ t).toMonoidHom)
    (continuous_subtype_val.comp (σ t).continuous_toFun) (fun z => congrArg Subtype.val ((σ t).map_inv z)) ⟨0, (irr t).1⟩ (irr t).2
  refine ⟨_, ⟨χ, hχ, rfl⟩, -τ, (fr.and ht).mono fun v f => ?_⟩
  have p : Z.pos (Fr v) = Real.log (q v) := f.1.pos
  have q0 : 0 < q v := Nat.cast_pos.2 (one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have m := hc _ (σ t) χ τ tw (Fr v)
  rw [p, AlgA.exp_eq q0] at m
  exact f.2.trans m

end UnramifiedPlaces.PotentialAutomorphy
