import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Chebotarev.Equidistribution
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DegreeOnePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.AbelMeans
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.SplitPlaces

open NumberField Filter Topology Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

namespace LawD
variable (K : Type) [Field K] [NumberField K]

theorem rules : LawC.Rules (HasDirichletMean₂ (k := K)) := by
  have m := dirichletMeanRulesImplication_holds s_chr K
  refine ⟨m.one, m.add, m.mul, fun φ c b h => ?_⟩
  have e (ψ : Pl K → ℂ) (d : ℂ) : HasDirichletMean₂ ψ d ↔ Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * ∑' v, ψ v * (dirichletMeanWeight σ v : ℝ)) (𝓝[>] 1) (𝓝 d) :=
    tendsto_congr fun σ => mean_eq_tsum_dirichletMeanWeight ψ σ
  refine (e φ c).2 (LawC.lim_weights (a := fun σ => ((σ - 1 : ℝ) : ℂ)) (w := dirichletMeanWeight) dirichletMeanWeight_nonneg ?_ ((e _ 1).1 m.one) b fun ε e0 => ?_)
  · exact eventually_mem_nhdsWithin.mono fun σ hσ => (s_TraceMeans_St_mean K ∅).1 σ hσ
  · obtain ⟨ψ, d, h1, h2, h3⟩ := h ε e0
    exact ⟨ψ, d, h1, h2, (e ψ d).1 h3⟩

theorem isCharacter_normPow_mul_I (t : ℝ) : Chr fun v : Pl K => qs v (t * I) := by
  obtain ⟨f, hf⟩ := (s_chr K).one
  obtain ⟨g, -, hg, -⟩ := s_NormTwist_St_twInf K f ∅ _ t hf
  refine ⟨g, fun v hv => ?_⟩
  have := hg v hv
  simpa only [tw, ch, Multiset.map_singleton, one_mul] using this

theorem mean_qs_mul_I_eq_zero {t : ℝ} (t0 : t ≠ 0) : HasDirichletMean₂ (fun v : Pl K => qs v (t * I)) 0 := by
  have n := (s_chr K).norm _ (isCharacter_normPow_mul_I K t)
  have := (s_TraceMeans_St_mean K ∅).2 _ _ (isCharacter_normPow_mul_I K t) (s_chr K).one (fun v _ z hz => by
    obtain h | h := Multiset.mem_add.1 hz
    · rw [Multiset.mem_singleton.1 h]; exact n v
    · rw [Multiset.mem_singleton.1 h]; exact norm_one)
  rw [if_neg fun h => t0 ((numberFieldPlaces_residueCard_holds K).2.2 ∅ t fun v hv => Multiset.singleton_inj.1 (h v hv))] at this
  simpa only [HasDirichletMean₂, ch, Multiset.sum_singleton, map_one, mul_one] using this

theorem normPow_eq_exp_log (v : Pl K) (s : ℝ) : qs v ((-s : ℝ) * I) = exp (s * Real.log (q v) * I) := by
  have q0 : 0 < q v := two_pos.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  rw [qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 q0.ne'), ofReal_log q0.le]
  congr 1; push_cast; ring

variable {K}
theorem laws {R : Sys K → Prop} (X : _root_.GeneralLinearForms.LanglandsGroupStatements.Level K R) {pos : X.H → ℝ} (cp : Continuous pos) (pm : ∀ g h, pos (g * h) = pos g + pos h)
    (cr : Continuous X.real) (add : ∀ s t, X.real (s + t) = X.real s * X.real t) (pr : ∀ t, pos (X.real t) = t)
    (pf : ∀ v u, X.IsFrob v u → pos u = Real.log (q v)) (pF : ∀ v, pos (X.Fr v) = Real.log (q v.1))
    (rep : ∀ (d : ℕ) (ρ : Param X.H d) (α : Sys K), (∀ᶠ v in cofinite, ∃ u, X.IsFrob v u ∧ (ρ u).val.charpoly.roots = α v) → R α) : Laws R := by
  intro ι _ α hα
  have m := dirichletMeanRulesImplication_holds s_chr
  choose d ρ hρ using fun i => X.absolute _ (hα i)
  obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, φ, dense, sep, fac⟩ := LawA.exists_group ρ
  obtain ⟨u₀, h₀⟩ := X.ex.choice
  obtain ⟨u, u1, frob⟩ : ∃ u : Pl K → X.H, (∀ v : DegOne K, u v.1 = X.Fr v) ∧ ∀ᶠ v in cofinite, X.IsFrob v (u v) := by
    have fr : ∀ᶠ v : Pl K in cofinite, ∀ hv : (Ideal.absNorm v.asIdeal).Prime, X.IsFrob v (X.Fr ⟨v, hv⟩) := by
      refine ((eventually_cofinite.1 X.frob).image Subtype.val).subset fun v hv => ?_
      obtain ⟨p, hp⟩ := not_forall.1 hv
      exact ⟨⟨v, p⟩, hp, rfl⟩
    refine ⟨fun v => if h : (Ideal.absNorm v.asIdeal).Prime then X.Fr ⟨v, h⟩ else u₀ v, fun v => dif_pos v.2, (fr.and h₀).mono fun v hv => ?_⟩
    by_cases h : (Ideal.absNorm v.asIdeal).Prime
    · simp only [dif_pos h]; exact hv.1 h
    · simp only [dif_neg h]; exact hv.2
  refine ⟨G, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, μ, ‹_›, ‹_›, fun v => φ (u v), fun i => ?_, fun F cl => ?_, fun e σ => ?_⟩
  · obtain ⟨σ, e⟩ := fac i
    exact ⟨_, σ, ((hρ i).and frob).mono fun v hv => by rw [eig, e]; exact hv.1 _ hv.2⟩
  · refine (rules K).weyl μ sep (fun v => φ (u v)) (fun e σ e0 irr ne => ?_) F cl
    refine (rules K).irreducible cp pm cr add X.real_comm pr (D := fun v => (Ideal.absNorm v.asIdeal).Prime) (fun v => Real.log (q v) / q v) (fun v => Real.log (q v)) u
      (fun v hv => (congrArg pos (u1 ⟨v, hv⟩)).trans (pF _)) (fun y hy x => spl_window_finite hy x) (s_abel m (s_deg m) K) (fun d τ d0 ir one ne y cy sy => ?_) (fun s s0 => ?_)
      (σ.comp φ) e0 (fun Y k => irr Y (LawA.commute_dense dense σ k)) fun k => ne (LawA.trace_dense dense σ k)
    · refine (X.cheb d τ ⟨d0, ir⟩ one ne y cy sy).congr fun x => congrArg re (tsum_congr fun v => ?_)
      rw [u1 v]
    · refine (m K).ae (fun v => qs v ((-s : ℝ) * I)) _ _ ⟨1, fun v => ((s_chr K).norm _ (isCharacter_normPow_mul_I K (-s)) v).le⟩ (frob.mono fun v hv => ?_) (mean_qs_mul_I_eq_zero K (neg_ne_zero.2 s0))
      exact (normPow_eq_exp_log K v s).trans (congrArg (fun x : ℝ => exp (s * x * I)) (pf v _ hv).symm)
  · exact rep e (σ.comp φ) _ (frob.mono fun v hv => ⟨_, hv, rfl⟩)

end LawD

theorem s_law : St_law := by
  intro L _ _ Θ hE K _ _
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨Λ⟩ := ((hE.character (E := K) Θ ⟨1, rfl⟩).absolute hA).1
  exact LawD.laws (Link.level hA Λ) (pos := (_root_.FormsAsCovers.Close.flow Λ).pos) (_root_.FormsAsCovers.Close.flow Λ).continuous_pos (_root_.FormsAsCovers.Close.flow Λ).pos_mul
    (_root_.FormsAsCovers.Close.flow Λ).continuous_real (_root_.FormsAsCovers.Close.flow Λ).real_add (_root_.FormsAsCovers.Close.flow Λ).pos_real (fun v u h => LanglandsGroupTheory.Labels.IsFrob.pos h)
    (_root_.FormsAsCovers.Close.exists_frobenius Λ).choose_spec.pos fun d ρ α h => ⟨Z, N, Λ, LanglandsGroupTheory.Labels.represents_of_exists ρ h⟩

end UnramifiedPlaces.PotentialAutomorphy
