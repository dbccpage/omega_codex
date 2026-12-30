import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.Local (lr Has LocalRootRules)
open GeneralLinearForms.LanglandsGroupStatements (FunctorialLifts₂.sat)
open GeneralLinearForms.Main.Top

namespace GeneralLinearForms.MainStatements₂
namespace Level
variable {K : Type} [Field K] [NumberField K]

theorem hasLevel_iff {m : ℕ} (v : Pl K) (l : ℕ) (φ : G K (m + 1) → ℂ) : HasLevel v l φ ↔ Newforms.Fix v l φ := by
  have row {ϖ} (h : Unif v ϖ) (k : GeneralLinearAtPlace v (m + 1)) : LocalLevelBound.Row v (ϖ.val ^ l) k.val ↔ ∀ a b : Fin (m + 1), a.val + 1 = m + 1 → ‖(k.val - 1) a b‖ ≤ (q v)⁻¹ ^ l := by
    have : ‖ϖ.val‖ = (q v)⁻¹ := by simpa using (((adelic_analysis_basis_statement K).nrm v ϖ.val).2.1 1).1 h
    simp only [LocalLevelBound.Row, norm_pow, this, Matrix.sub_apply, Matrix.one_apply]
    refine ⟨fun r a b e => ?_, fun r b => by simpa only [eq_comm] using r (Fin.last m) b rfl⟩
    obtain rfl : a = Fin.last m := Fin.ext (Nat.succ.inj e)
    simpa only [eq_comm] using r b
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1))
  have u : Unif v (Units.mk0 x fun e => by simp [e] at hx; exact WithZero.exp_ne_zero hx.symm) := hx
  exact ⟨fun h ϖ hϖ k hk r => h k hk ((row hϖ k).1 r), fun h k hk r => h _ u k hk ((row u k).2 r)⟩

theorem translates_eq {n : ℕ} (v : Pl K) (φ : G K n → ℂ) : translates (finitePlaceEmbedding v) φ = WhittakerRays.spn {v} φ := by
  have C := adelicAnalysis_aux_three_holds K n
  refine congrArg _ (Set.ext fun ψ => ⟨?_, ?_⟩)
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨(C.jF v h).1, fun w k => (C.jF v h).2.2 w (by simpa using k)⟩, rfl⟩
  · rintro ⟨y, ⟨a, b⟩, rfl⟩
    have : finitePlaceEmbedding v (RankinSelbergDefinitions.gv v y) = y := C.ext _ _ ((C.jF v _).1.trans a.symm) fun w => by
      by_cases k : w = v
      · subst k; exact (C.jF w _).2.1
      · rw [(C.jF v _).2.2 w k, b w (by simpa using k)]
    exact ⟨RankinSelbergDefinitions.gv v y, by simp only [this]⟩

theorem mem (f : FormProperties K) (π : CuspidalRep K) : π.form.φ ∈ π.forms := (f.cl π _).2 (f.max π).1

theorem full [RankinSelbergDefinitions.AdeleTopologyProperties K] (N : EpsilonFactors₂.Local K) (m : ℕ) (F : Newforms.CuspEigenformOfRank K m) : ∃ 𝔠 : Pl K →₀ ℕ,
    Newforms.Full F 𝔠 (Local.lr (LanglandsGroupStatements.FunctorialLifts₂.sat F.f)) (fun v => (EpsilonFactors₂.epsilonExponentAndRootNumber v F.f).2) ∧ ∀ v, (EpsilonFactors₂.epsilonExponentAndRootNumber v F.f).1 = 𝔠 v := by
  obtain ⟨𝔠, β, w, h⟩ := Newforms.noPremise K m F
  have e := fun v => have i := (N F.f v F.eigen _ _ _).2 ⟨rfl, rfl⟩
    ((h.place v).equation _ _ _).1 ⟨fun z hz => ⟨(i.1 z hz).1, (pow_le_one₀ (norm_nonneg _) (i.1 z hz).2).trans_lt (EpsilonFactors₂.Loc.q1 v)⟩, i.2⟩
  obtain rfl : Local.lr (LanglandsGroupStatements.FunctorialLifts₂.sat F.f) = β := funext fun v => (e v).1
  obtain rfl : (fun v => (EpsilonFactors₂.epsilonExponentAndRootNumber v F.f).2) = w := funext fun v => (e v).2.2
  exact ⟨𝔠, h, fun v => (e v).2.1⟩

theorem newforms [RankinSelbergDefinitions.AdeleTopologyProperties K] (f : FormProperties K) (N : EpsilonFactors₂.Local K) (π : CuspidalRep K) : (∀ v, (EpsilonFactors₂.epsilonExponentAndRootNumber v π.form).1 = π.conductor v) ∧
    (∀ v, π.conductor v = 0 → ∃ φ ∈ π.forms, Sat v φ (lr (FunctorialLifts₂.sat π.form) v)) ∧ (∃ φ ∈ π.forms, ∀ v, HasLevel v (π.conductor v) φ) ∧
    ∀ v j, ∀ φ ∈ π.forms, HasLevel v (π.conductor v) φ →
      Set.finrank ℂ {ψ | ψ ∈ translates (finitePlaceEmbedding v) φ ∧ HasLevel v (π.conductor v + j) ψ} = (π.n - 1 + j).choose (π.n - 1) := by
  have cl := f.cl π
  have e := (mem f π).2.1
  obtain ⟨_ | m, pos, V, ne, gen⟩ := π
  · exact absurd pos (lt_irrefl _)
  set π : CuspidalRep K := ⟨m + 1, pos, V, ne, gen⟩
  obtain ⟨𝔠, full, d⟩ := full N m ⟨π.form.φ, π.form.cusp, e⟩
  obtain ⟨U, bot, st, hU⟩ := full.space
  have mU (φ) : φ ∈ π.forms ↔ φ ∈ U ∧ φ ≠ 0 := (cl φ).trans
    ⟨fun h => ⟨(hU φ).2 (.inr h), h.1.ne⟩, fun h => ((hU φ).1 h.1).resolve_left h.2⟩
  have c (v) : π.conductor v = 𝔠 v := by
    have : {l | ∃ φ ∈ π.forms, HasLevel v l φ} = Set.Ici (𝔠 v) := Set.ext fun l =>
      (exists_congr fun φ => (and_congr (mU φ) (hasLevel_iff v l φ)).trans and_assoc).trans ((full.place v).least U (st v) bot l)
    rw [CuspidalRep.conductor, this, csInf_Ici]
  obtain ⟨φ, hφ, h0, lv⟩ := (full.least U st bot 𝔠).2 le_rfl
  have k := (mU φ).2 ⟨hφ, h0⟩
  simp only [c]
  refine ⟨d, fun v h => ⟨φ, k, ((full.place v).hecke φ ((cl φ).1 k) (lv v)).1 h⟩, ⟨φ, k, fun v => (hasLevel_iff v _ φ).2 (lv v)⟩, fun v j ψ a b => ?_⟩
  rw [translates_eq]
  refine Eq.trans ?_ (((full.place v).dimension ψ ((cl ψ).1 a) ((hasLevel_iff v _ ψ).1 b)).2 j)
  exact congrArg _ (Set.ext fun χ => and_congr_right' (hasLevel_iff v _ χ))

theorem core [RankinSelbergDefinitions.AdeleTopologyProperties K] (f : FormProperties K) (F : FactorProperties K) (N : EpsilonFactors₂.Local K) (E : GodementJacquetLocalFactors.EpsilonFactors K) (L : LocalRootRules K) (P : EpsilonFactors₂.Product K) : CuspidalRepLevelProperties K := by
  have eps (π : CuspidalRep K) (v) (c : π.Component v) (a w) : IsEpsilon (π.roots v) a w c.coefficients ↔ (a, w) = EpsilonFactors₂.epsilonExponentAndRootNumber v π.form := by
    rw [(F.same v _ _ _).2, (F.comp π v c).2, F.roots]
    exact E _ v _ _ _ (F.comp π v c).1 a w
  have data (π : CuspidalRep K) (v) : EpsilonFactors₂.epsilonExponentAndRootNumber v π.form = ((π.conductor v : ℤ), π.rootNumber v) :=
    ((eps π v (F.ne π v).some _ _).1 (Classical.epsilon_spec (p := fun w => ∀ c : π.Component v, IsEpsilon (π.roots v) (π.conductor v) w c.coefficients)
      ⟨_, fun c => (eps π v c _ _).2 (Prod.ext ((newforms f N π).1 v).symm rfl)⟩ _)).symm
  have has (π : CuspidalRep K) : Has ⟨1, fun _ => π.form, 0⟩ (FunctorialLifts₂.sat π.form) :=
    ⟨fun _ => rfl, (mem f π).2.1.mono fun v h => ⟨fun _ => FunctorialLifts₂.sat π.form v, fun _ => LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat (g := π.form) h, by simp⟩⟩
  have up (π : CuspidalRep K) (v a) : (∃ φ ∈ π.forms, Sat v φ a) ↔ Sat v π.form.φ a :=
    ⟨fun ⟨φ, h, s⟩ => ((f.max π).2.2 _ ((f.cl π φ).1 h).2.1).1 v a s, fun s => ⟨_, mem f π, s⟩⟩
  have sat (π : CuspidalRep K) (v a) : Sat v π.form.φ a ↔ π.conductor v = 0 ∧ π.roots v = a := by
    rw [F.roots]
    refine ⟨fun s => ⟨Nat.sInf_eq_zero.2 (.inl ⟨_, mem f π, fun k hk _ => s.2.1 k hk⟩), (L.sat _ _ (has π)).2 v a ⟨fun _ => a, fun _ => s, by simp⟩⟩, ?_⟩
    rintro ⟨h, rfl⟩
    exact (up π v _).1 ((newforms f N π).2.1 v h)
  refine ⟨fun π v => data π v, sat, fun π => ⟨fun v => ⟨F.ne π v, fun c c' => (GodementJacquetLocalFactors.free K).1.uniq _ v _ _ _ _ _ _ (F.comp π v c).1 (F.comp π v c').1⟩, fun v c => ?_,
    fun v c β => ?_, fun v c a w => by rw [eps, data, Prod.mk.injEq], (P _ _ (has π)).1.mono fun v h => ?_, fun v a => (up π v a).trans (sat π v a), fun τ l => ?_,
    (newforms f N π).2.2.1, (newforms f N π).2.2.2⟩⟩
  · exact and_assoc.1 ((GodementJacquetLocalFactors.free K).1.adm _ v _ _ _ (F.comp π v c).1)
  · rw [(F.same v _ _ _).1, (F.same v _ _ _).1, (F.comp π v c).2, F.roots]
    exact (GodementJacquetLocalFactors.free K).2.cusp _ v _ _ _ (F.comp π v c).1 β
  · simpa [EpsilonFactors₂.cond, EpsilonFactors₂.root, data] using h
  · exact ⟨fun ⟨φ, h, s⟩ => (s_ExactTransfers_St_inU K _ _ τ _ _ ((f.cl π φ).1 h).2.1 (f.inf π τ) s).symm, fun e => ⟨_, mem f π, e ▸ f.inf π τ⟩⟩
end Level

theorem s_level : St_level := fun t f F K _ _ =>
  have := s_Ra_adelesLocallyCompact K
  have W := (MainTheorems₃.all_number_fields_of_transfers t).2.product K
  Level.core (f K) (F K) W.1 ((GodementJacquetLocalFactors.result t).2 K) ((MainTheorems₃.analytic t).systems K) W.2.2

end GeneralLinearForms.MainStatements₂
