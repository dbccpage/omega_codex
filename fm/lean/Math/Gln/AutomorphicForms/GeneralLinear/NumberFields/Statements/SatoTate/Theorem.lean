import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Components
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.RankTwoEigenform
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open GeneralLinearForms.Link GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.Local (Has)
open ModelCorollaries.Statement.SatoTateLaw₂ (mean_congr sharp_congr)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Sato2
variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J] {n : J → ℕ} {α β : J → Sys K} {a b a' b' : Sys K}

theorem twist_eq (a : Sys K) (t : ℝ) : twist a t = ST.tw a t := funext fun v => by rw [twist, ← Sato.exp_neg_log_absNorm_eq_wave]; rfl
theorem twist_congr (e : a =ᶠ[cofinite] b) (t : ℝ) : ST.tw a t =ᶠ[cofinite] twist b t := e.mono fun v e => by rw [← twist_eq, twist, twist, e]
theorem lawIn_iff {Γ} : LawIn n α Γ ↔ ST.LawIn n α Γ := and_congr_right' (exists_congr fun _ => and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩)
theorem moment_congr {k m} (h : Moment a k m) (e : a =ᶠ[cofinite] b) : Moment b k m := mean_congr h (e.mono fun v e => by simp only [e])
theorem det_congr (h : FiniteDet a) (e : a =ᶠ[cofinite] b) : FiniteDet b := h.imp fun _ h => ⟨h.1, (h.2.and e).mono fun _ k => k.2 ▸ k.1⟩
theorem spread_congr (h : Spread a) (e : a =ᶠ[cofinite] b) : Spread b := fun f =>
  h ((f.union ((eventually_cofinite.1 e).image fun v => ‖(a v).sum‖)).subset (by
    rintro _ ⟨v, rfl⟩
    by_cases k : a v = b v
    exacts [.inl ⟨v, by simp only [k]⟩, .inr ⟨v, k, rfl⟩]))
theorem apart_congr (h : Apart a a') (e : a =ᶠ[cofinite] b) (e' : a' =ᶠ[cofinite] b') : Apart b b' :=
  (h.and_eventually (e.and e')).mono fun _ k => k.2.1 ▸ k.2.2 ▸ k.1
theorem lacunary_congr (e : a =ᶠ[cofinite] b) : Lacunary a ↔ Lacunary b :=
  not_congr ⟨fun h => mean_congr h (e.mono fun v e => by simp only [e]), fun h => mean_congr h (e.mono fun v e => by simp only [e])⟩

theorem tree_congr (h : ST.SatoTate n α) (e : ∀ i, α i =ᶠ[cofinite] β i) : ST.SatoTate n β := by
  obtain ⟨t, Γ, d, ⟨c, g, r, q⟩, f⟩ := h
  have w : ∀ᶠ v in cofinite, ∀ i, ST.tw (α i) (t i) v = ST.tw (β i) (t i) v := eventually_all.2 fun i => twist_eq (β i) _ ▸ twist_congr (e i) _
  refine ⟨t, Γ, fun i k => d i (det_congr k (e i).symm), ⟨c, g, (r.and w).mono fun v k i => (k.1 i).trans (k.2 i), q⟩, fun x y => ?_⟩
  obtain ⟨u, h⟩ := f (fun i => ⟨moment_congr (k := 4) (x i).1 (e i).symm, spread_congr (x i).2 (e i).symm⟩) fun i j ne => apart_congr (y ne) (e i).symm (e j).symm
  refine ⟨u, ?_⟩
  intro _ _ ν _ _ Φ T z hz
  exact mean_congr (h ν Φ T z ((hz.and w).mono fun v k i => (k.1 i).trans (congrArg _ (k.2 i).symm))) (w.mono fun v k => by simp only [k])
theorem law_of (h : ST.SatoTate n α) : Law n α := by
  simp only [Law, twist_eq, lawIn_iff]
  exact h

theorem arc {x : J → Pl K → ℝ} {l c} (h : ST.Arc x l c) : Arc x l c := fun y z k => mean_congr (h y z k) (.of_forall fun v => by congr)
theorem circles {x : J → Pl K → ℂ} {P} (h : ST.Circles x P) : Circles x P := ⟨arc h.1, fun p => ⟨(h.2 p).1, arc (h.2 p).2⟩⟩

abbrev comp (D : SatoTateComponents.Data n α) (e : ∀ᶠ v in cofinite, ∀ i, α i v = β i v) : Components n β :=
  { Γ := D.G, g := D.g, roots := (D.roots.and e).mono fun _ k i => (k.1 i).trans (k.2 i), law := ⟨D.equidistributed₂.1, D.equidistributed₂.2⟩, M := D.M, κ := D.κ, onto := D.onto, ker := D.ker, artin := D.artin }
theorem laws {D : SatoTateComponents.Data n α} (h : D.Laws) (e : ∀ᶠ v in cofinite, ∀ i, α i v = β i v) : (comp D e).Laws := by
  refine ⟨h.indep, fun N _ _ _ _ => (h.field N).trans (exists_congr fun ε => and_congr_right' (eventually_congr (e.mono fun v k => ?_))), fun P => mean_congr (h.level P) (e.mono fun v k => ?_)⟩
  · simp only [k]; rfl
  · simp only [k]; rfl

theorem card (π : CuspidalRep K) : ∀ᶠ v in cofinite, (π.roots v).card = π.n := (sat π).mono fun _ h => h.1
theorem has (π : CuspidalRep K) : Has ⟨1, fun _ => π.form, 0⟩ π.roots := ⟨fun _ => rfl, (sat π).mono fun v h => ⟨fun _ => π.roots v, fun _ => h, by simp⟩⟩
theorem hl (π : CuspidalRep K) : ExactTransfers.HasIsobaricInfinitesimalCharacter₂ π.roots π.exponents := ⟨_, (has π).2, fun τ => ⟨fun _ => π.exponents τ, fun _ => Form.inf π τ, by simp⟩⟩
theorem ofForm (f : Form K) (h : ∀ᶠ v in cofinite, Sat v f.φ (a v)) : ∃ π : CuspidalRep K, π.roots =ᶠ[cofinite] a ∧ ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → π.exponents τ = l := by
  obtain ⟨π, s, -⟩ := Form.ex f (h.mono fun _ h => ⟨_, h⟩)
  refine ⟨π, ?_, fun τ l i => s_ExactTransfers_St_inU K _ _ τ _ _ s (Form.inf π τ) i⟩
  filter_upwards [s, h, sat π] with v ⟨c, x, y⟩ h k
  exact (satake_uniqueness K π.form v _ _ k x).trans (satake_uniqueness K _ v _ _ y h)
theorem rank_one {π : CuspidalRep K} {e : Pl K → ℂ} (h : π.roots =ᶠ[cofinite] fun v => {e v}) : π.n = 1 := by
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v, x, y⟩ := (h.and (card π)).exists
  rw [← y, x]; rfl

theorem release (π : CuspidalRep K) : ∃ F : FormsOfAllRanks.Statement.Eigenform π.n K, F.φ = π.form.φ ∧ ModelCorollaries.Statement.CuspFormAnyRank.params ⟨π.n, π.pos, F⟩ =ᶠ[cofinite] π.roots := by
  let S := (eventually_cofinite.1 (sat π)).toFinset
  have h v (hv : v ∉ S) : Sat v π.form.φ (π.roots v) := by simpa [S] using hv
  have : ∀ v, ∃ x : Fin π.n → ℂ, v ∉ S → Finset.univ.val.map x = π.roots v := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h' => absurd hv h'⟩
    · exact (LanglandsGroupStatements.exists_list _ (h v hv).1).imp fun _ e _ => e
  choose x hx using this
  refine ⟨toReleaseK ⟨π.form.φ, S, x, LanglandsGroupStatements.isCuspK_of_isCuspForm π.form.cusp, fun v hv => ⟨(h v hv).2.1, fun ϖ hϖ j _ hj g => ?_⟩⟩, rfl, S.eventually_cofinite_notMem.mono hx⟩
  rw [← Finset.esymm_map_val, hx v hv]
  exact (h v hv).2.2 ϖ hϖ j hj g
theorem normalised {π : CuspidalRep K} (h : Normalised π) {F : FormsOfAllRanks.Statement.Eigenform π.n K} (e : F.φ = π.form.φ) : ModelCorollaries.Statement.CuspFormAnyRank.IsNormalised ⟨π.n, π.pos, F⟩ := fun z t p x y g => by
  have : GeneralLinearGroup.scalar (Fin π.n) z = blockScalarDiagonal π.n z := Units.ext (by simp [blockScalarDiagonal])
  simp only [e, this]
  exact h _ (Subtype.property _) z t p x y g

theorem twistOf {π π' : CuspidalRep K} {ψ : GaussianFoundations.Statement.Hecke K} (e : a =ᶠ[cofinite] π.roots) (e' : a' =ᶠ[cofinite] π'.roots) (h : ST.IsTwist a a' ψ) :
    ∃ η : CuspidalRep K, (η.roots =ᶠ[cofinite] fun v => {ψ.χ v.asIdeal}) ∧ IsTwist π π' η := by
  obtain ⟨ξ, hξ⟩ := (SteinbergRankThree.Full.Cases.isCharacter_iff (χ := fun v => ψ.χ v.asIdeal)).2 ⟨ψ, .of_forall fun _ => rfl⟩
  obtain ⟨f, hf⟩ := GoodFieldModel.Hecke.form GoodFieldModel.s_member (GoodFieldModel.Hecke.wa ξ hξ) (.of_forall fun _ => rfl)
  obtain ⟨η, k, -⟩ := ofForm f hf
  refine ⟨η, k, rank_one k, ?_⟩
  filter_upwards [e, e', h, k] with v e e' h k
  rw [← e, ← e', k, h]
  simp [ten, ch]
theorem dihedral {π : CuspidalRep K} (e : a =ᶠ[cofinite] π.roots) (h : ST.SelfTwist a) : Dihedral π := by
  obtain ⟨ψ, n, t⟩ := h
  obtain ⟨η, k, t⟩ := twistOf e e t
  exact ⟨η, (n.and_eventually k).mono fun v k => by simpa [k.2] using k.1, t⟩

theorem rankTwo (K : Type) [Field K] [NumberField K] : RankTwo K := by
  have R := ST.joinTwo.2 K
  choose f e using one (K := K)
  have law (J : Type) [Fintype J] (π : J → CuspidalRep K) (h : ∀ i, (π i).n = 2) := tree_congr (R.law J fun i => f _ (h i)) fun i => e _ (h i)
  have fourth (π : CuspidalRep K) (h) (d : ¬Dihedral π) : Moment π.roots 4 2 := moment_congr (R.fourth _ (mt (dihedral (e π h)) d)) (e π h)
  have apart (π π' : CuspidalRep K) (h h') (d : ¬Dihedral π) (t : ¬∃ η, IsTwist π π' η) : Apart π.roots π'.roots :=
    apart_congr (R.apart _ _ (mt (dihedral (e π h)) d) fun ⟨_, k⟩ => t ((twistOf (e π h) (e π' h') k).imp fun _ => And.right)) (e π h) (e π' h')
  refine ⟨fun π => ⟨_, Level.mem (s_form K) π, sat π⟩, fun J _ π h => law_of (law J π h), fun π t h => moment_congr ((SatoTateGroupIdentification.final.groups K).2 (f π h) t) (twist_congr (e π h) t),
    fourth, fun φ a s t c l h x => ?_, apart, fun J _ π h t => circles <| ST.st_circles J K _ (law J π fun i => (h i).1) (fun i => ⟨fourth _ (h i).1 (h i).2.1, (h i).2.2⟩)
      fun i j ne => apart _ _ (h i).1 (h j).1 (h i).2.1 (t ne), fun J _ π h => ?_⟩
  · obtain ⟨F, rfl, p⟩ := eigenform c l h
    exact (show _ ↔ Spread _ from ⟨(spread_congr · p.symm), (spread_congr · p)⟩).trans (R.spread F s t fun τ => ⟨(x τ).1, (x τ).2, (x τ).3⟩)
  obtain ⟨t, d, D, l⟩ := (SatoTateComponents.final.2 K).1.forms J fun i => f _ (h i)
  exact ⟨t, fun i k => d i (det_congr k (e _ _).symm), _, laws l (eventually_all.2 fun i => twist_congr (e _ (h i)) _)⟩

theorem halfPlane : HalfPlane := ⟨fun N p χ μ f a h k => circles (ST.joinTwo.1.maass N p χ μ f a ⟨⟨h.1, h.2, h.3, h.4, h.5⟩, h.6, h.7⟩ k),
  fun N p χ w f a h k => circles (ST.joinTwo.1.holomorphic N p χ w f a ⟨h.1, h.2, h.3⟩ k)⟩

theorem groups {Γ} (i : J) (l : LawIn n α Γ) (s : Moment (α i) 2 1) : Projection α Γ i :=
  have ⟨x, y⟩ := (SatoTateGroupIdentification.final.groups K).1 J n α Γ i (lawIn_iff.1 l) s
  ⟨⟨x.1, x.2, x.3, x.4, x.5, x.6, x.7⟩, y, fun B ε => (SatoTateGroupIdentification.finalDual K).groups J n α Γ i B ε (lawIn_iff.1 l) s⟩

theorem rank (P : Isobaric K) : ∀ᶠ v in cofinite, (P.roots v).card = P.rank := by
  induction P using Multiset.induction_on with
  | empty => exact .of_forall fun _ => rfl
  | cons π P ih => filter_upwards [card π, ih] with v x y using by simp_all [Isobaric.roots, Isobaric.rank]
theorem sum_single {d : ℕ} (x : Fin d → ℂ) : ∑ i, ({x i} : Multiset ℂ) = Finset.univ.val.map x := by
  rw [Finset.sum, ← Multiset.sum_map_singleton (Finset.univ.val.map x), Multiset.map_map]; rfl
theorem ex_eq (z ζ : ℂ) : LanglandsGroupStatements.ex z ζ = Complex.exp (conj z * ζ - z * conj ζ) := congrArg Complex.exp (by
  apply Complex.ext <;> simp
  ring)

variable (g : Good K)
include g
theorem normal [Footing] {P : Isobaric K} (h : Normal P) : SatoTateComponents.Normal P.roots := by
  obtain ⟨π, rfl, h⟩ | h := h
  · obtain ⟨F, e, p⟩ := release π
    rw [Extension.single]
    exact .inl ⟨_, p.symm, h.imp_left fun h => normalised h e⟩
  · exact .inr ⟨((GoodField₂.formProperties_of_good g).sum.has P).2.1, h⟩

theorem exact [Footing] {P : J → Isobaric K} {D : SatoTateComponents.Data (fun i => (P i).rank) fun i => (P i).roots} (h : SatoTateComponents.SatoTateComponentsGoodField.ExactG D) : (comp D (.of_forall fun _ _ => rfl)).Exact Good := by
  have s := (GoodField₂.formProperties_of_good g).sum
  refine ⟨fun v c => ?_, fun E _ _ _ gE => ?_, ?_, fun E _ _ _ χ gE ⟨o, ab⟩ => ?_, fun gM cm => ?_⟩
  · obtain ⟨u, x, m, q⟩ := h.unram v (fun i => (P i).roots v) fun i => ⟨_, (s.has _).1, (s.sat _ v _).2 ⟨c i, rfl⟩⟩
    exact ⟨fun Q σ e k => u Q σ e fun x => by simpa using k x, x, m, congrFun q⟩
  · obtain ⟨j, e, H, x, y, z⟩ := h.base E gE
    exact ⟨j, e, H, x, y, lawIn_iff.2 z⟩
  · obtain ⟨u, x, y⟩ := h.hodge _ fun i => (s.has (P i)).2.2
    exact ⟨u, fun τ ζ i => (x τ ζ i).trans (by simp only [ex_eq]), y⟩
  · have e b : (χ b).roots =ᶠ[cofinite] fun w => {((χ b).roots w).sum} := (card _).mono fun w c => by
      obtain ⟨z, k⟩ := Multiset.card_eq_one.1 (c.trans (o b))
      simp [k]
    refine h.cm E (fun b w => ((χ b).roots w).sum) gE ⟨fun b => (Descent.was E).congr _ _ ((api E).sat _ _ (has _)).1 (e b), ?_⟩
    filter_upwards [ab, eventually_all.2 e] with w x y i
    exact (x i).trans ((Finset.sum_congr rfl fun a _ => y _).trans (sum_single _))
  · obtain ⟨χ, z, c, ⟨wa, ab⟩, l, r⟩ := h.torus gM cm
    choose f x y using fun b => GoodFieldModel.s_member D.M _ _ ((Descent.was D.M).tm _ (wa b)) (.of_forall fun _ => rfl) (l b)
    choose η e i using fun b => ofForm (f b) (x b)
    refine ⟨η, z, c, ⟨fun b => rank_one (e b), ?_⟩, fun b τ => i b τ _ (y b τ), r⟩
    filter_upwards [ab, eventually_all.2 e] with w x y i
    exact (x i).trans ((Finset.sum_congr rfl fun a _ => y _).trans (sum_single _)).symm

theorem square [Footing] (π : CuspidalRep K) (t : ℝ) : Moment (twist π.roots t) 2 1 := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, ab⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h ab i K).1
  obtain ⟨F, -, p⟩ := release π
  obtain ⟨ρ, c, i⟩ := ModelCorollaries.Statement.Forward.exists_rep Λ (SatoTateComponents.SatoTateComponentsGoodField.glob g).covers.1 h ab ⟨π.n, π.pos, F⟩
  simp only [Moment, twist_eq, ST.CompactGroupLaw.norm_tw]
  exact (ST.satoTateMoments_holds Λ _ ρ _ i (c.congr p)).2 1 1 (by simpa only [pow_one] using ST.Irr.mean i)
theorem simple [Footing] (π : CuspidalRep K) : Moment π.roots 2 1 := by simpa only [Moment, twist_eq, ST.CompactGroupLaw.norm_tw] using square g π 0

theorem data [Footing] (π : CuspidalRep K) (h : Normal {π}) : ∃ D : SatoTateComponents.Data (fun _ : Unit => π.n) fun _ => π.roots, D.Laws ∧ SatoTateComponents.SatoTateComponentsGoodField.ExactG D :=
  SatoTateComponents.SatoTateComponentsGoodField.data g _ _ _ fun _ => ⟨Extension.single π ▸ normal g h, card π⟩
theorem unram [Footing] {π : CuspidalRep K} {v} (c : π.conductor v = 0) : ∃ Y, Has Y π.roots ∧ Y.HasIsobaricSatakeParameters v (π.roots v) :=
  ⟨_, has π, fun _ => π.roots v, fun _ => ((GoodField₂.formProperties_of_good g).level.sat π v _).2 ⟨c, rfl⟩, by simp⟩

omit g in
theorem base_of [Footing] {π : CuspidalRep K} {E : Type} [Field E] [NumberField E] [Algebra K E] (gE : Good E) (e : a =ᶠ[cofinite] π.roots)
    (h : ∃ π' : ModelCorollaries.Statement.CuspFormAnyRank E, π'.params =ᶠ[cofinite] res E a) : (baseChange E {π}).card = 1 := by
  obtain ⟨c, h⟩ := h
  obtain ⟨f, hf⟩ := (LanglandsGroupStatements.s_eig E).2 c.n c.pos (ofReleaseK c.form)
  obtain ⟨η, k, -⟩ := ofForm (a := c.params) f ((Finset.eventually_cofinite_notMem _).mono hf)
  have : baseChange E {π} = {η} := Extension.of_eq (GoodField₂.formProperties_of_good gE).sum (by
    filter_upwards [k, h, Extension.down (E := E) e] with w k h e
    rw [Extension.single, Extension.single, k, h, ← e]; rfl)
  rw [this]; rfl

omit g in
theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := by
  obtain ⟨A, X⟩ := (SatoTateComponents.SatoTateComponentsGoodField.glob g).satoTate
  choose F e p using release (K := K)
  refine ⟨fun J _ π => law_of (tree_congr (A.law J fun i => ⟨_, _, F (π i)⟩) fun i => p _), fun π h => ?_, square g, fun π α h => moment_congr (A.fourth _ ⟨_, α.pos, F α⟩ ?_) (p π),
    fun π => ?_, fun J _ P h => ?_, fun π E _ _ _ gE h => base_of gE (p π) (SatoTateComponents.SatoTateComponentsGoodField.cuspidal g _ E gE (mt (lacunary_congr (p π)).1 h)), fun π nm nl h => ?_, fun π s nl h => ?_⟩
  · obtain ⟨H, c, l, m⟩ := A.corollaryC _ (normalised h (e π))
    refine ⟨H, c, fun μ _ _ Φ k => mean_congr (l μ Φ k) ((p π).mono fun v e => by simp only [e]), fun j l => sharp_congr (m j l) ((p π).mono fun v e => by simp only [e])⟩
  · filter_upwards [h, p π, p α] with v h x y
    rw [x, y, h]
  · obtain ⟨Y, y, j⟩ := hl π
    exact (show _ ↔ Spread _ from ⟨(spread_congr · (p π).symm), (spread_congr · (p π))⟩).trans (X _ _ ⟨Y, (y.and (p π)).mono fun v k => k.2.symm ▸ k.1, j⟩)
  · obtain ⟨D, l, x⟩ := SatoTateComponents.SatoTateComponentsGoodField.data g J _ _ fun i => ⟨normal g (h i), rank (P i)⟩
    exact ⟨_, laws l _, exact g x⟩
  · obtain ⟨D, -, ex⟩ := data g π nm
    have law : ST.LawIn _ _ D.G := ⟨D.compact, D.g, D.roots, D.equidistributed₂⟩
    have nm := ((SatoTateGroupIdentification.final.groups K).1 Unit _ _ D.G () law (simple g π)).1
    suffices f : SatoTateGroupIdentification.Full (D.G.map (Pi.evalMonoidHom _ ())) from @ST.st_haar _ _ _ K _ _ _ D.G (fun _ => π.pos) law fun s e => by
      obtain ⟨x, m, q⟩ := f _ (e ())
      exact (show x = s from funext fun _ => q) ▸ m
    obtain ⟨v, c, r⟩ | ⟨τ, r⟩ | ⟨three, fr⟩ := h
    · obtain ⟨x, m, q⟩ := (ex.unram v _ fun _ => unram g c).2
      exact nm.one nl ⟨_, ⟨x, m, rfl⟩, (congrArg Ratios (congrFun q ())).mpr r⟩
    · obtain ⟨u, q, -⟩ := ex.hodge _ fun _ => hl π
      obtain ⟨ζ, r⟩ := SatoTateGroupIdentification.Glue.ratios r
      exact nm.one nl ⟨_, ⟨_, (u τ (.ofAdd ζ)).2, rfl⟩, (congrArg SatoTateGroupIdentification.Ratios (q τ ζ ())).mpr r⟩
    · refine (nm.three three nl).resolve_right fun ⟨B, _, _, k⟩ => ?_
      obtain ⟨v, ne, q⟩ := (fr.and_eventually D.roots).exists
      obtain ⟨z, k⟩ := k _ ⟨_, (D.g v).2, rfl⟩
      exact ne z (q () ▸ SatoTateGroupIdentification.Glue.dual k)
  · obtain ⟨D, -, ex⟩ := data g π (.inl ⟨π, rfl, .inr ⟨2, two_pos, by
      filter_upwards [s, sat π] with v s u
      have k := congr(($s).prod)
      rw [← map_multiset_prod] at k
      have o : ‖(π.roots v).prod‖ = 1 := Multiset.prod_induction (‖·‖ = 1) _ (fun x y a b => by simp [a, b]) norm_one (Descent.unr K π.form v _ u)
      rw [sq]
      nth_rw 2 [k]
      rw [Complex.mul_conj', o]; simp⟩⟩)
    have law : LawIn _ _ D.G := lawIn_iff.2 ⟨D.compact, D.g, D.roots, D.equidistributed₂⟩
    have G := groups () law (simple g π)
    obtain ⟨B, ε, he, hB, k, m, -⟩ := G.form 0 (s.mono fun v s => by simpa [map_multiset_sum] using congr(($s).sum))
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, div_one] at k m
    refine ⟨_, B, ε, law, he, hB, m, by simpa only [one_smul] using k, G.similitudes B ε nl he hB (fun x m => ⟨_, k x m⟩) ?_⟩
    obtain ⟨v, c, r⟩ | ⟨τ, r⟩ := h
    · obtain ⟨x, m, q⟩ := (ex.unram v _ fun _ => unram g c).2
      exact ⟨x, m, 1, k x m, (congrArg (DistinctProductsExcept 1) (congrFun q ())).mpr r⟩
    · obtain ⟨u, q, -⟩ := ex.hodge _ fun _ => hl π
      obtain ⟨ζ, r⟩ := SatoTateGroupIdentification.DualGlue.ratios r
      exact ⟨_, (u τ (.ofAdd ζ)).2, 1, k _ (u τ _).2, (congrArg (SatoTateGroupIdentification.DistinctProductsExcept 1) (q τ ζ ())).mpr r⟩

omit g
theorem onTransfers [Footing] (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : OnTransfers K := ⟨fun π => by
  refine ⟨fun h E _ _ _ => (onGood K (allGood t K)).cuspidal π E (allGood t E) h, fun h => ?_⟩
  obtain ⟨F, -, p⟩ := release π
  refine mt (lacunary_congr p).2 ((((SatoTateComponents.final.2 K).2 t).lacunary _).2 fun E _ _ _ => ?_)
  obtain ⟨η, k⟩ := Multiset.card_eq_one.1 (h E)
  obtain ⟨F', -, p'⟩ := release η
  refine ⟨_, p'.trans ?_⟩
  filter_upwards [Extension.down (E := E) (p.and (Extension.ae (goodFieldProperties_of_transfers t K).sum {π}))] with w ⟨x, y⟩
  have := ((((MainStatements₂.representations_theorem_of_transfers t).fields K).extension.1 E).of_baseChange _ w _ y).2
  rw [k, Extension.single, Extension.single, ← x] at this
  exact this⟩

theorem trivial {M : Type} [Field M] [NumberField M] [A : Algebra ℚ M] [G : @IsGalois ℚ _ M _ A]
    (h : ∀ (Q : Pl M) (σ : @AlgEquiv ℚ M M _ _ _ A A), (∀ x : 𝓞 M, σ • x - x ^ 1 ∈ Q.asIdeal) → σ = 1) (σ : @AlgEquiv ℚ M M _ _ _ A A) : σ = 1 :=
  @ST.MinkowskiRankTwo.eq_one _ _ _ A G (fun Q _ g k => h ⟨Q, inferInstance, Ideal.IsMaximal.ne_bot_of_isIntegral_int ‹_›⟩ g k) _

theorem free [Footing] : Free := by
  refine ⟨halfPlane, rankTwo, fun K _ _ J _ α h => ?_, fun _ _ _ _ _ _ _ _ => groups, fun 𝒢 J _ P D ex c => ?_, fun π nm c => ?_⟩
  · obtain ⟨n, D, l⟩ := (SatoTateComponents.final.2 K).1.varieties J α fun i => have ⟨X, β, j, c, l, e⟩ := h i; ⟨X.d, X.c, X.S, β, j, Var.smooth X, c, l, e⟩
    exact ⟨n, _, laws l (.of_forall fun _ _ => rfl)⟩
  · exact GaussianFoundations.Lie.component_eq_top.1 (top_unique fun x _ => (D.ker x).1 (@trivial _ _ _ D.algebra D.galois
      (fun Q σ k => (ex.unramified _ (c _)).1 Q σ rfl fun x => by simpa using k x) _))
  · have g := MainStatements₂.goodOf.good.1
    obtain ⟨D, laws, ex⟩ := data g π nm
    have one x : D.κ x = 1 := @trivial _ _ _ D.alg D.gal (fun Q σ k => (ex.unram _ _ fun _ => unram g (c _)).1 Q σ rfl k) _
    have k := laws.level (.X ((), 1))
    rw [Nat.card_eq_zero.2 (.inl ⟨fun ⟨s, h⟩ => by
      obtain ⟨y, rfl⟩ := D.onto s
      have := h 1 ((one _).trans (one _).symm)
      simp only [SatoTateComponents.ev, SatoTateComponents.spec, MvPolynomial.eval_X, zpow_one, Multiset.map_id', ← trace_eq_sum_roots_charpoly] at this
      simp [π.pos.ne'] at this⟩)] at k
    exact not_not.2 (show SatoTateComponents.Density _ _ by simpa [SatoTateComponents.ev] using k)

end GeneralLinearForms.MainStatements₂.Sato2
