import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic

open NumberField Filter RamanujanSelberg Matrix Complex
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic FunctorialLifts₂.sat FunctorialLifts₂.ps)
open GeneralLinearForms.Local (Has lr LocalRootRules CompletionLanglandsSubgroup LG)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open Automorphic (IsChar isChar_iff)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
variable {F : Type} [Field F] [NumberField F]

theorem api (F : Type) [Field F] [NumberField F] : LocalRootRules F := Local.s_lr F (Descent.unr F)

theorem has₁ (π : CuspidalRep F) : Has ⟨1, fun _ => π.form, 0⟩ (FunctorialLifts₂.sat π.form) :=
  ⟨fun _ => rfl, (Level.mem (s_form F) π).2.1.mono fun v h => ⟨fun _ => FunctorialLifts₂.sat π.form v, fun _ => LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat (g := π.form) h, by simp⟩⟩

theorem sat_of {π : CuspidalRep F} {v a} (s : Sat v π.form.φ a) : π.conductor v = 0 ∧ π.roots v = a := by
  rw [(Factor.core (s_form F)).roots]
  exact ⟨Nat.sInf_eq_zero.2 (.inl ⟨_, Level.mem (s_form F) π, fun k hk _ => s.2.1 k hk⟩), ((api F).sat _ _ (has₁ π)).2 v a ⟨fun _ => a, fun _ => s, by simp⟩⟩

theorem of_level (π : CuspidalRep F) (v) (h : π.conductor v = 0) : ∃ a, Sat v π.form.φ a := by
  have f := s_form F
  have := Main.Top.s_Ra_adelesLocallyCompact F
  have cl := f.cl π
  have mx := (f.max π).2.2
  have e := (Level.mem f π).2.1
  obtain ⟨_ | m, pos, V, ne, gen⟩ := π
  · exact absurd pos (lt_irrefl _)
  set π : CuspidalRep F := ⟨m + 1, pos, V, ne, gen⟩
  obtain ⟨𝔠, β, w, full⟩ := Newforms.noPremise F m ⟨π.form.φ, π.form.cusp, e⟩
  obtain ⟨U, bot, st, hU⟩ := full.space
  have mU (φ) : φ ∈ π.forms ↔ φ ∈ U ∧ φ ≠ 0 := (cl φ).trans
    ⟨fun h => ⟨(hU φ).2 (.inr h), h.1.ne⟩, fun h => ((hU φ).1 h.1).resolve_left h.2⟩
  have c : π.conductor v = 𝔠 v := by
    have : {l | ∃ φ ∈ π.forms, HasLevel v l φ} = Set.Ici (𝔠 v) := Set.ext fun l =>
      (exists_congr fun φ => (and_congr (mU φ) (Level.hasLevel_iff v l φ)).trans and_assoc).trans ((full.place v).least U (st v) bot l)
    rw [CuspidalRep.conductor, this, csInf_Ici]
  obtain ⟨φ, hφ, h0, lv⟩ := (full.least U st bot 𝔠).2 le_rfl
  have k := (cl φ).1 ((mU φ).2 ⟨hφ, h0⟩)
  exact ⟨_, (mx _ k.2.1).1 v _ (((full.place v).hecke φ k (lv v)).1 (c ▸ h))⟩

theorem sat₁ (π : CuspidalRep F) (v a) : Sat v π.form.φ a ↔ π.conductor v = 0 ∧ π.roots v = a :=
  ⟨sat_of, fun ⟨h, e⟩ => have ⟨_, s⟩ := of_level π v h; e ▸ (sat_of s).2.symm ▸ s⟩

theorem satake_isob_iff (P : Shifted F) (v a) : P.toIsobaricSum₂.HasIsobaricSatakeParameters v a ↔ (∀ y ∈ P, y.1.conductor v = 0) ∧ P.roots v = a := by
  have e : _ = P.roots v := Shift.sum P fun y => (y.1.roots v).map fun z : ℂ => z * (q v ^ (-y.2) : ℝ)
  rw [← Shift.all, ← e]
  refine ⟨fun ⟨b, h, e⟩ => ⟨fun i => ((sat₁ _ _ _).1 (h i)).1, ?_⟩, fun ⟨h, e⟩ => ⟨_, fun i => (sat₁ _ _ _).2 ⟨h i, rfl⟩, e.symm⟩⟩
  exact (Finset.sum_congr rfl fun i _ => congrArg _ ((sat₁ _ _ _).1 (h i)).2).trans e.symm

theorem sat (P : Isobaric F) (v a) : P.toIsobaricSumUnshifted.HasIsobaricSatakeParameters v a ↔ Satake P v a := by
  rw [Isobaric.toIsobaricSumUnshifted, satake_isob_iff, Sum.roots_zero]
  simp [Satake, Isobaric.conductor, Multiset.sum_eq_zero_iff]

theorem rank (P : Isobaric F) : P.toIsobaricSumUnshifted.rank = P.rank := by
  simpa [Isobaric.toIsobaricSumUnshifted, Isobaric.rank] using (Shift.size (P.map fun π => (π, (0 : ℝ)))).2

theorem ae₁ (π : CuspidalRep F) : ∀ᶠ v in cofinite, Sat v π.form.φ (π.roots v) := (Level.mem (s_form F) π).2.1.mono fun _ ⟨_, s⟩ => (sat_of s).2.symm ▸ s

theorem ae (P : Isobaric F) : ∀ᶠ v in cofinite, Satake P v (P.roots v) := by
  suffices ∀ᶠ v in cofinite, P.conductor v = 0 from this.mono fun _ h => ⟨h, rfl⟩
  induction P using Multiset.induction_on with
  | empty => simp [Isobaric.conductor]
  | cons π P ih => filter_upwards [ih, ae₁ π] with v a b; simpa [Isobaric.conductor, (sat_of b).1] using a

theorem has (P : Isobaric F) : Has P.toIsobaricSumUnshifted P.roots := ⟨Sum.unitary P, (ae P).mono fun v h => (sat P v _).2 h⟩
theorem wa (P : Isobaric F) : IsWeaklyAutomorphic P.roots := ((api F).sat _ _ (has P)).1
theorem hl (P : Isobaric F) : HasIsobaricInfinitesimalCharacter₂ P.roots P.exponents :=
  ⟨P.toIsobaricSumUnshifted, (has P).2, fun τ => (Shift.inf (s_form F) _ τ _).2 (by simp [Isobaric.exponents, Multiset.bind_map])⟩
theorem lr_eq (P : Isobaric F) : lr P.roots = P.roots := funext fun v => ((GodementJacquetLocalFactors.free F).2.sum _ _ v (has P)).trans <| by
  refine (congrArg Multiset.sum (Sum.members_map P fun π => lr (FunctorialLifts₂.sat π.form) v)).trans ?_
  simp only [← (Factor.core (s_form F)).roots]; rfl

theorem single {P : Isobaric F} (h : P.rank = 1) : ∃ η : CuspidalRep F, P = {η} ∧ η.n = 1 := by
  induction P using Multiset.induction_on with
  | empty => simp [Isobaric.rank] at h
  | cons π P _ =>
    induction P using Multiset.induction_on with
    | empty => exact ⟨π, rfl, by simpa [Isobaric.rank] using h⟩
    | cons π' P _ => have := π.pos; have := π'.pos; simp [Isobaric.rank] at h; omega

theorem ok {P : Isobaric F} (h : Allowed Good P) : GoodFieldModel.IsGoodFieldOrRankOne P.roots := h.imp_right fun h => by
  obtain ⟨η, rfl, e⟩ := single h
  rw [Sum.roots_single]
  exact (ae₁ η).mono fun v s => s.1.trans e

theorem of_one {γ : Sys F} (w : IsWeaklyAutomorphic γ) (r : GoodFieldModel.RankOne γ) : ∃ η : CuspidalRep F, η.n = 1 ∧ η.roots =ᶠ[cofinite] γ := by
  have := (Main.Top.numberFieldPlaces_residueCard_holds F).2.1
  obtain ⟨f, hf⟩ := GoodFieldModel.Hecke.form GoodFieldModel.s_member w r
  obtain ⟨η, s, -⟩ := (s_form F).ex f (hf.mono fun _ h => ⟨_, h⟩)
  have e := hf.mono fun v h => (((s_form F).max η).2.2 _ s).1 v _ h
  obtain ⟨v, a, b⟩ := (e.and r).exists
  exact ⟨η, a.1.symm.trans b, e.mono fun v h => (sat_of h).2⟩

theorem unique₁ {π π' : CuspidalRep F} (h : π.roots =ᶠ[cofinite] π'.roots) : π = π' :=
  ((s_form F).ex π'.form ((ae₁ π').mono fun _ h => ⟨_, h⟩)).unique (by filter_upwards [h, ae₁ π, ae₁ π'] with v a b c using ⟨_, b, a ▸ c⟩) ((s_form F).max _).1.2.1

variable (W : CommonWitness) {ε : F →+* Qbar} {x : W.M.Z} {P : Isobaric F}

theorem tr (o : GoodFieldModel.IsGoodFieldOrRankOne P.roots) : ∃ φ, W.M.Tr φ P.roots := (W.M.aut F _).1 ⟨wa P, o⟩

theorem one_roots (F : Type) [Field F] [NumberField F] (W : CommonWitness) : (one F).roots =ᶠ[cofinite] SatakeSystemBackground.ch 1 := by
  obtain ⟨η, -, h⟩ := of_one ((W.M.aut F _).2 ⟨_, (W.liftingCondition.rules F).2.2.1.one⟩).1 (.of_forall fun _ => rfl)
  exact Classical.epsilon_spec (p := fun P : Isobaric F => P.roots =ᶠ[cofinite] fun _ => {1}) ⟨{η}, Sum.roots_single η ▸ h⟩

variable {W}
theorem tr_eq {φ ψ} {γ : Sys F} (t : W.M.Tr φ γ) (t' : W.M.Tr ψ γ) : φ = ψ := DFunLike.coe_injective <|
  W.extra.dense F _ _ _ _ t.1.choose_spec t'.1.choose_spec ((t.2.1.and t'.2.1).mono fun v h u f => by simpa using (h.1 u f 1).trans (h.2 u f 1).symm)

theorem chi_eq {φ} (h : W.Carries x ε) (t : W.M.Tr φ P.roots) (z) : W.L.χ ε P z = extend φ (x⁻¹ * z * x) := by
  have e : (∃ x, W.Carries x ε) ∧ ∃ φ, W.M.Tr φ P.roots := ⟨⟨x, h⟩, φ, t⟩
  obtain ⟨d, c⟩ := t.1
  show W.chi ε P z = _
  rw [GoodField₂.Scene.chi, dite_eq_left e, tr_eq e.2.choose_spec t, ← extend_conj c (GoodField₂.Group.diff e.1.choose_spec h)]
  congr 1
  group

theorem param {φ} (h : W.Carries x ε) (t : W.M.Tr φ P.roots) {d} (ρ : UnitaryRep (W.L.sub ε) d) : W.L.IsParameter ε P ρ ↔ ⇑φ = Cuspidal.trc (GoodField₂.Group.back h ρ) := by
  rw [funext_iff, (GoodField₂.Group.iso h).surjective.forall]
  refine forall_congr' fun z => ?_
  rw [show W.L.χ ε P z = φ (GoodField₂.Group.iso h z) from (chi_eq h t z).trans (dite_eq_left ((GoodField₂.Group.mem h _).1 z.2)),
    show Cuspidal.trc (GoodField₂.Group.back h ρ) (GoodField₂.Group.iso h z) = (ρ z).val.trace from congrArg (fun w => (ρ w).val.trace) ((GoodField₂.Group.iso h).symm_apply_apply z)]

theorem carries (h : W.Carries x ε) (y) : W.Carries (y * x) (move W.L y ε) := fun a => by rw [map_mul, AlgEquiv.mul_apply, h a]; rfl

theorem fin_mem (W : CommonWitness) (ε : F →+* Qbar) (p : Nat.Primes) (g : LG p) : W.L.fin p g ∈ W.L.sub ε ↔ g ∈ CompletionLanglandsSubgroup ((W.M.e p).comp ε) := by
  obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
  exact (GoodField₂.Group.mem h _).trans (((W.liftingCondition.rules F).2.2.2 p).1.mem x _ g fun a => congrArg (W.M.e p) (h a))

variable (W) (o : GoodFieldModel.IsGoodFieldOrRankOne P.roots) (ε)
include o
theorem parameter : ∃ ρ : UnitaryRep (W.L.sub ε) P.rank, W.L.IsParameter ε P ρ := by
  obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
  obtain ⟨φ, t⟩ := tr W o
  obtain ⟨ρ, c, e⟩ := isChar_iff.1 (rank P ▸ ((W.liftingCondition.rules F).2.2.1.dim φ _ _ t (has P)).1)
  refine ⟨ContinuousMonoidHom.comp ⟨ρ, c⟩ (GoodField₂.Group.iso h), (param h t _).2 (funext fun u => (e u).symm.trans ?_)⟩
  exact congrArg (fun w => (ρ w).val.trace) ((GoodField₂.Group.iso h).apply_symm_apply u).symm

theorem off (z) (n : z ∉ W.L.sub ε) : W.L.χ ε P z = 0 := by
  obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
  obtain ⟨φ, t⟩ := tr W o
  exact (chi_eq h t z).trans (dite_eq_right ((GoodField₂.Group.mem h z).not.1 n))

theorem moved (y z) : W.L.χ (move W.L y ε) P (y * z * y⁻¹) = W.L.χ ε P z := by
  obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
  obtain ⟨φ, t⟩ := tr W o
  refine (chi_eq (carries h y) t _).trans (.trans ?_ (chi_eq h t z).symm)
  congr 1
  group

theorem fin (p : Nat.Primes) (g : LG p) : W.L.χ ε P (W.L.fin p g) = W.M.fam ((W.M.e p).comp ε) P.roots g := by
  obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
  obtain ⟨φ, t⟩ := tr W o
  rw [chi_eq h t, W.liftingCondition.well F φ _ t, ((W.liftingCondition.rules F).2.2.2 p).1.eq x _ φ g (fun a => congrArg (W.M.e p) (h a)) t.1.choose_spec.map_conj]
  rfl

omit o in
theorem torus_eq (ζ z : ℂ) : LanglandsGroupStatements.ex z ζ = torus ζ z := congrArg exp (by
  apply Complex.ext <;> simp
  ring)

theorem exponents (w ζ) (e : IsNumber w (exp ζ)) : W.L.χ ε P (W.L.inf w) = ((P.exponents (W.L.complex.comp ε)).map (torus ζ)).sum := by
  obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
  obtain ⟨φ, t⟩ := tr W o
  obtain rfl : w = Twisted.eW ζ := Subtype.ext (Units.ext e)
  refine (chi_eq h t _).trans ((W.P.named F φ _ _ t (hl P) x ζ).trans ?_)
  rw [show W.P.b F x = W.c.comp ε from RingHom.ext fun a => (W.names F x a).trans (congrArg W.c (h a))]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => torus_eq ζ z)

end GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
