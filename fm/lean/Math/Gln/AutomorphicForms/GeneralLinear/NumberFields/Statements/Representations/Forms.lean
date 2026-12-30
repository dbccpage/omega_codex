import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.MultOne (generatedCuspForms)
open GeneralLinearForms.ConverseTheoremPreliminaries (Same)
open GeneralLinearForms.Main.Top
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.MainStatements₂
namespace Form
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem gen (φ : G K n → ℂ) : generated φ = generatedCuspForms φ := by
  have : translates id φ = MultOne.gen {φ} := congrArg (Submodule.span ℂ) (Set.ext fun w =>
    ⟨fun ⟨y, e⟩ => ⟨φ, rfl, y, e.symm⟩, fun ⟨_, m, y, e⟩ => ⟨y, by rw [e, m]; rfl⟩⟩)
  unfold generated
  rw [this]
  rfl

theorem norm_archComponent_sub_one_iff (y : G K n) : ‖(RankinSelbergDefinitions.glInfiniteComponent y).val - 1‖ ≤ 0 ↔ ∀ a b, ((y.val - 1) a b).1 = 0 := by
  have : (RankinSelbergDefinitions.glInfiniteComponent y).val - 1 = RankinSelbergDefinitions.pinf.mapMatrix (y.val - 1) := by rw [map_sub, map_one]; rfl
  rw [norm_le_zero_iff, this, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => (InfiniteAdeleRing.ringEquiv_mixedSpace K).map_eq_zero_iff

theorem level (φ : G K n → ℂ) : FiniteLevel φ ↔ ∃ M, RankinSelbergDefinitions.IsModulus₂ Set.univ M ∧ RankinSelbergDefinitions.Lev Set.univ M φ := by
  refine ⟨fun h => ?_, fun ⟨M, _, h⟩ => ?_⟩
  · obtain ⟨ε, M, e, m, H⟩ := (adelicAnalysis_aux_three_holds K n).nhd' _ h
    exact ⟨M, m, fun y g N => H y ⟨N.1.trans e.le, N.2⟩ ((norm_archComponent_sub_one_iff y).1 N.1) g⟩
  · filter_upwards [(adelicAnalysis_aux_three_holds K n).opn 1 M one_pos] with y N z g
    exact h y g ⟨(norm_archComponent_sub_one_iff y).2 z, N.2⟩

theorem strong (n : ℕ) (h : 0 < n) : MultOne.Strong K n := (MultOne.multiplicityOne K n h).2.1

theorem vecs_eq (π : CuspidalRep K) {φ} (h : φ ∈ π.vectors) : generatedCuspForms φ = π.vectors := (gen φ).symm.trans (π.generates φ h)

theorem vecs_form (π : CuspidalRep K) : generatedCuspForms π.form.φ = π.vectors := vecs_eq π (Subtype.property _)

theorem max (π : CuspidalRep K) : ExactTransfers.Mx π.form := by
  refine @Classical.epsilon_spec _ (fun φ => ExactTransfers.Mx (π.toForm φ)) ?_
  obtain ⟨φ, h⟩ := π.nonempty
  obtain ⟨e, m, c, E⟩ := (strong _ π.pos φ (π.toForm ⟨φ, h⟩).cusp).2.1
  rw [vecs_eq π h] at m
  obtain ⟨⟨_, _, g, c'⟩, rfl, s, x⟩ := s_ExactTransfers_St_max K ⟨_, π.pos, e, c⟩ E
  have := (((strong _ π.pos e c).2.2.2 ⟨c, E⟩).2 g ⟨c', s.mono fun _ ⟨a, h⟩ => ⟨a, h.2⟩⟩).1 s
  exact ⟨⟨g, vecs_eq π m ▸ this ▸ (strong _ π.pos g c').1⟩, x⟩

theorem eigen (π : CuspidalRep K) : SatakeSystemBackground.Eigen π.form := (max π).1.2.1.mono fun _ ⟨a, h⟩ => ⟨a, h.1⟩

theorem same (π : CuspidalRep K) (f : RamanujanSelberg.Form K) (h : SatakeSystemBackground.Eigen f) : Same π.form f ↔ (⟨_, π.vectors⟩ : Σ m, Set (G K m → ℂ)) = ⟨_, generatedCuspForms f.φ⟩ := by
  rw [← vecs_form]
  exact MultOne.same_iff strong _ _ (eigen π) h

theorem cl (π : CuspidalRep K) (φ) : φ ∈ π.forms ↔ WhittakerRays.InCuspidalClass π.form φ := by
  refine ⟨fun ⟨m, e, l⟩ => ⟨(π.toForm ⟨φ, m⟩).cusp, (same π (π.toForm ⟨φ, m⟩) e).2 (congrArg _ (vecs_eq π m).symm), (level φ).1 l⟩, fun ⟨c, s, l⟩ => ?_⟩
  have e : IsEigen φ := s.mono fun _ ⟨a, h⟩ => ⟨a, h.2⟩
  have : π.vectors = generatedCuspForms φ := eq_of_heq (Sigma.mk.inj ((same π ⟨_, π.pos, φ, c⟩ e).1 s)).2
  exact ⟨this ▸ (strong _ π.pos φ c).1, e, (level φ).2 l⟩

theorem ex (f : RamanujanSelberg.Form K) (h : SatakeSystemBackground.Eigen f) : ∃! π : CuspidalRep K, Same π.form f := by
  have S := strong _ f.pos f.φ f.cusp
  refine ⟨⟨_, f.pos, generatedCuspForms f.φ, ⟨_, S.1⟩, fun ψ m => (gen ψ).trans ((S.2.2.2 ⟨f.cusp, h⟩).1.2 ψ m)⟩, (same _ f h).2 rfl, fun π s => ?_⟩
  have := (same π f h).1 s
  obtain ⟨n, _, V, _, _⟩ := π
  obtain ⟨m, _, φ, _⟩ := f
  cases this
  rfl

theorem inf (π : CuspidalRep K) (τ) : RamanujanSelberg.HasInfinitesimalCharacter τ π.form.φ (π.exponents τ) := by
  obtain ⟨c, i, x⟩ := max π
  obtain ⟨φ, m, h⟩ := Classical.epsilon_spec (p := fun l => ∃ φ ∈ π.forms, RamanujanSelberg.HasInfinitesimalCharacter τ φ l) ((i τ).imp fun _ h => ⟨_, (cl π _).2 c, h⟩)
  obtain ⟨_, s, -⟩ := (cl π φ).1 m
  exact (x _ s).2 τ _ h

end Form

theorem s_form : St_form := fun _ _ _ => ⟨fun _ => Form.gen, Form.max, Form.cl, Form.ex, Form.inf⟩

end GeneralLinearForms.MainStatements₂
