import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.FrobeniusElements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.LowRank
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.ArchimedeanUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Transfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.SatakePointCounts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix Function
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open ModelCorollaries.Statement (Corresponds)
open GaussianFoundations LanglandsGroupTheory GaussianFoundations.Integers
open GeneralLinearForms.Link
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Params
variable {K : Type} [Field K] [NumberField K] {W : CommonWitness} {L : Lin} [GaussianFoundations.World L] [Large L] {Θ : Theta L} {N : Cover Θ W.M.Z} {Λ : Labels N K} {ε : K →+* Qbar} {d : ℕ} {a : Sys K}

theorem aut_iff : IsWeaklyAutomorphic a ↔ Fields2.Automorphic a := ⟨Fields2.aut, fun ⟨Y, h⟩ => ((Sato2.api K).sat Y a h).1⟩
theorem dim {ρ : UnitaryRep Λ.group d} (c : Corresponds Λ ρ a) {n} (h : ∀ᶠ v in cofinite, (a v).card = n) : d = n := by
  have : Infinite (Pl K) := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v, x, y⟩ := (c.card.and h).exists
  exact x.symm.trans y
theorem of_number {w : WeilReal} {u : ℂ} (h : w.1.val = (u : Quaternion ℝ)) : ∃ z : ℂˣ, z.val = u ∧ w = FiniteCoverTheory.toWeil z :=
  ⟨Units.mk0 u fun e => w.1.ne_zero (by rw [h, e]; simp), rfl, Subtype.ext (Units.ext h)⟩
theorem of_phase {w : WeilReal} (h : phase w ≠ 0) : ∃ ζ, w = FiniteCoverTheory.toWeil (FiniteCoverTheory.Forms.unitExp ζ) := by
  obtain ⟨x, y⟩ := w.2.resolve_right fun k => h (by simp [phase, k.1, k.2])
  obtain ⟨z, -, rfl⟩ := of_number (w := w) (u := ⟨w.1.val.re, w.1.val.imI⟩) (Quaternion.ext _ _ rfl rfl x y)
  exact ⟨Complex.log z, congrArg FiniteCoverTheory.toWeil (Units.ext (Complex.exp_log z.ne_zero).symm)⟩
theorem poly_zero (v) : FiniteCoverTheory.Statement.polynomial a 0 v = monic (a v) := by simp [FiniteCoverTheory.Statement.polynomial, monic]

namespace Bridge
variable (B : Bridge W Λ ε)
abbrev pull (ρ : UnitaryRep (W.L.sub ε) d) : UnitaryRep Λ.group d := ρ.comp B.J
omit [Large L] in
theorem onto : Surjective (B.pull (d := d)) := fun σ => ⟨σ.comp B.J.symm, ContinuousMonoidHom.ext fun w => congrArg σ (B.J.symm_apply_apply w)⟩
theorem conj (ρ : UnitaryRep (W.L.sub ε) d) : ∀ᶠ v in cofinite, ∀ (u : W.L.sub ε) w, Shape.Frob W.L ε v u → Λ.IsFrob v w → ∃ y, B.pull ρ w = ρ (y * u * y⁻¹) := by
  filter_upwards [B.frob d ρ, Λ.eventually_conj (B.pull ρ) GaussianFoundations.Motives.Local.noSmall_unitary] with v h k u w f f'
  obtain ⟨u', f, e⟩ := h.2 u f
  obtain ⟨g, k⟩ := k u' w f f'
  exact ⟨B.J g, by rw [k, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, ← e]; rfl⟩
theorem sys [Footing] {ρ : UnitaryRep (W.L.sub ε) d} : HasSystem ρ a ↔ Corresponds Λ (B.pull ρ) a := by
  refine eventually_congr ?_
  filter_upwards [B.conj ρ, Λ.eventually_exists] with v h ⟨w, f⟩
  have e (u : W.L.sub ε) (w) (x : Shape.Frob W.L ε v u) (y : Λ.IsFrob v w) : (B.pull ρ w).val.charpoly.roots = unitaryMatrixEigenvalues (ρ u) := by
    obtain ⟨y, e⟩ := h u w x y
    rw [e, map_mul, map_mul, map_inv, ST.roots_conj']; rfl
  obtain ⟨u, g⟩ := Shape.frobenius W.L ε v
  exact ⟨fun k => ⟨⟨w, f⟩, fun w f => (e ⟨u, g.1⟩ w g f).trans (k _ g)⟩, fun k u g => (e u w g f).symm.trans (k.2 w f)⟩
theorem sys' [Footing] {ρ : UnitaryRep (W.L.sub ε) d} : HasSystem ρ a ↔ FiniteCoverTheory.Statement.HasEigenvalues Λ (B.pull ρ) a :=
  B.sys.trans ⟨fun h => h.mono fun _ => And.right, Λ.eventually_exists.and⟩
omit [Large L] in
theorem irr {ρ : UnitaryRep (W.L.sub ε) d} : Simple (fun z => (ρ z).val) ↔ ST.Irr (B.pull ρ) :=
  and_congr_right' (forall_congr' fun _ => imp_congr_left B.J.surjective.forall)
include B
theorem simple [Footing] : IsSimple W.L ε d a ↔ ∃ σ : UnitaryRep Λ.group d, ST.Irr σ ∧ Corresponds Λ σ a := by
  rw [B.onto.exists]; exact exists_congr fun _ => and_congr B.irr B.sys
theorem cu [Footing] (h : IsSimple W.L ε d a) : LFunctionPoles₂.HasIrreducibleParameter Λ a := ⟨d, B.simple.1 h⟩
theorem par [Footing] (hA : IsAbsolute N) : HasParameter W.L ε a ↔ Represents Θ a :=
  ⟨fun ⟨_, _, h⟩ => (B.sys.1 h).represents, fun h => have ⟨d, σ, c⟩ := LFunctionPoles₂.s_rep (Λ := Λ) hA a h; have ⟨ρ, e⟩ := B.onto σ; ⟨d, ρ, B.sys.2 (e ▸ c)⟩⟩
omit [Large L] in
theorem weight {ρ : UnitaryRep (W.L.sub ε) d} {k} : HasWeight ρ k ↔ FiniteCoverTheory.Statement.HasWeight W.P.ι (B.pull ρ) k := by
  refine (mul_left_surjective B.x).forall.trans (forall_congr' fun g => exists_congr fun h => and_congr_right' ?_)
  have e (z : Λ.group) (y : W.M.Z) : (B.J z).val = B.x * g * y * (B.x * g)⁻¹ ↔ z.val = g * y * g⁻¹ := by
    rw [B.val, show B.x * g * y * (B.x * g)⁻¹ = B.x * (g * y * g⁻¹) * B.x⁻¹ by group, mul_left_inj, mul_right_inj]
  refine ⟨fun h u => ?_, fun h w u k => ?_⟩
  · obtain ⟨z, x, y⟩ := h (FiniteCoverTheory.toWeil u) u rfl
    obtain ⟨z, rfl⟩ := B.J.surjective z
    exact ⟨z, (e _ _).1 x, y⟩
  · obtain ⟨u, rfl, rfl⟩ := of_number k
    obtain ⟨z, x, y⟩ := h u
    exact ⟨B.J z, (e _ _).2 x, y⟩
theorem both [Footing] {k} : (∃ ρ : UnitaryRep (W.L.sub ε) d, HasWeight ρ k ∧ HasSystem ρ a) ↔ ∃ σ : UnitaryRep Λ.group d, FiniteCoverTheory.Statement.HasWeight W.P.ι σ k ∧ FiniteCoverTheory.Statement.HasEigenvalues Λ σ a := by
  rw [B.onto.exists]; exact exists_congr fun _ => and_congr B.weight B.sys'

variable (hE : Equipped L) (hA : IsAbsolute N) (hι : FiniteCoverTheory.IsInfinite N W.P.ι)
include hE hA hι
theorem exps [Footing] {ρ : UnitaryRep (W.L.sub ε) d} (h : HasSystem ρ a) {l} (v : ∀ A, Val a A → A = fun τ => LanglandsGroupStatements.tx (l τ)) : HasExponents ρ l := fun y w ζ z e k => by
  obtain ⟨A, x, t⟩ := labels hE hA hι Λ _ (B.sys'.1 h)
  obtain rfl := v A x
  obtain ⟨z, rfl⟩ := B.J.surjective z
  obtain rfl : w = Twisted.eW ζ := Subtype.ext (Units.ext e)
  have k : z.val = (y * B.x)⁻¹ * W.P.ι (Twisted.eW ζ) * (y * B.x) := by rw [show W.P.ι (Twisted.eW ζ) = _ from k, B.val]; group
  simp only [← Sato2.ex_eq]
  refine Local.Mod.ps_inj fun j => (LanglandsGroupStatements.uni_pow _ j).trans ?_
  have p : Twisted.eW (j * ζ) = Twisted.eW ζ ^ j := by
    rw [Twisted.eW, Twisted.eW, ← map_pow]; exact congrArg _ (Units.ext (Complex.exp_nat_mul ζ j))
  rw [← map_pow, ← map_pow]
  refine (t _ _ (fun δ κ l a b => B.named δ κ l a b y) (j * ζ) (z ^ j) (by
    rw [Subgroup.coe_pow, k, p, map_pow]; simpa only [inv_inv] using conj_pow (a := (y * B.x)⁻¹) (b := W.P.ι (Twisted.eW ζ)) (i := j))).trans ?_
  simp only [LanglandsGroupStatements.tx, LanglandsGroupStatements.FunctorialLifts₂.ps, Multiset.map_map, Function.comp_def, LanglandsGroupStatements.s_ex.pow]

theorem sources [Footing] (B' : ∀ ε, Nonempty (Bridge W Λ ε)) (Q : ∀ a : Sys ℚ, Represents Θ a ↔ IsWeaklyAutomorphic a) : Sources W.L ε := by
  have P := Descent.s_pre L Θ hE
  have p {a : Sys K} := B.par (a := a) hA
  refine ⟨fun d ρ => ⟨(ModelCorollaries.Statement.exists_corresponds (B.pull ρ)).imp fun _ => B.sys.2, ?_⟩, fun ε' a => p.trans ((B' ε').some.par hA).symm, fun s m n a r U h e => ?_,
    fun a n h c => p.trans (.trans ?_ aut_iff), fun π n => ?_, fun π d ρ h => B.exps hE hA hι h fun _ => Val.cusp,
    fun n h a x c => Fields2.aut (Footing.low K L Θ hE n (fun S τ m l ⟨f, e, k⟩ => p.1 (h f S τ (e ▸ l) k)) a (p.1 x) c),
    fun a h => p.2 (P.restrict K a ((Q a).2 (aut_iff.2 h))), fun a h => Fields2.aut ((Q _).1 (P.induce K a (p.1 h))),
    fun d => ⟨fun r f => (RankTwo.s_artin K L Θ hE d r f).imp fun a h => ⟨p.2 h.1, h.2.mono fun _ => And.right⟩, fun ρ a h f => ?_⟩,
    fun a d k => B.both.trans (FiniteCoverTheory.Main.reciprocity hE hA hι K Λ d k a), fun a d k ℓ _ x y => B.both.2 (FiniteCoverTheory.Main.one_prime hE hA hι K Λ d k ℓ a x y),
    fun d k ρ a σ x y => ?_, fun X α τ c j l => ?_⟩
  · filter_upwards [B.frob d ρ, B.conj ρ] with v h k
    refine ⟨h.1, fun u u' f f' => ?_⟩
    obtain ⟨w, g, e⟩ := h.2 u' f'
    exact e ▸ k u w f g
  · have this (i : Fin s) : ∃ ρ : UnitaryRep (W.L.sub ε) (n i), HasSystem ρ (a i) := by
      obtain ⟨d, ρ, k⟩ := h i
      obtain rfl := dim (B.sys.1 k) (n := n i) (e.mono fun v e => by rw [← e i, unitaryMatrixEigenvalues, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin])
      exact ⟨ρ, k⟩
    choose ρ k using this
    exact ⟨m, r.comp ⟨MonoidHom.pi fun i => (ρ i).1, continuous_pi fun i => (ρ i).continuous⟩,
      ((eventually_all.2 k).and e).mono fun v k u f => LFunctionPoles₂.lifts.roots_eq r fun i => (k.1 i u f).trans (k.2 i).symm⟩
  · obtain rfl | rfl := h
    exacts [GoodFieldModel.s_hecke GoodFieldModel.s_member L Θ hE K a c, ((Footing.two K).iff L Θ hE a c).symm]
  · obtain ⟨d, σ, h⟩ := Analytic.cu Λ hE hA π n
    obtain rfl := dim h.2 (Sato2.card π)
    exact B.simple.2 ⟨σ, h⟩
  · exact (FiniteCoverTheory.Main.artin hE hA hι K Λ d _ a (B.sys'.1 h) (f.subset (by rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩))).imp fun r k => ⟨k.1, k.2.mono fun v k => poly_zero (a := a) v ▸ k⟩
  · obtain ⟨ρ', a', x, y, z⟩ := FiniteCoverTheory.Main.conjugates hE hA hι K Λ d k _ a σ (B.weight.1 x) (B.sys'.1 y)
    obtain ⟨ρ', rfl⟩ := B.onto ρ'
    exact ⟨ρ', a', B.weight.2 x, B.sys'.2 y, z⟩
  · obtain ⟨L', _, _, Θ', -, all⟩ := varietiesAreParameters
    obtain ⟨_, _, _, _, _, h⟩ := (all K _ _ _ (Var.smooth X)).2 α c j l
    obtain ⟨i, b, co⟩ := varietiesAreAlgebraic K _ _ _ (Var.smooth X) α c j l
    obtain ⟨ρ, x, y⟩ := B.both.2 ((FiniteCoverTheory.Main.reciprocity hE hA hι K Λ b j _).2 ⟨FiniteCoverTheory.Join.isWeil_of_int h i, co⟩)
    obtain rfl := dim (B.sys.1 y) (((Varieties.inDegree X α c j l).card τ).mono fun v e => (Multiset.card_map _ _).trans e)
    have := B.exps hE hA hι y fun _ => Val.variety c l
    cases j <;> exact ⟨ρ, x, y, this⟩

omit B in
theorem core : ST.St_core Λ := ST.core_of Λ _ (ST.st_law Λ) (ST.st_norm Λ) (ST.st_inf Λ _ hE hA hι) fun _ _ n => ⟨ST.mixedFourthMoments_holds n K, ST.st_larsen n (ST.st_proj n), ST.st_haar n K⟩

theorem poles [Footing] : Poles W.L ε := by
  have k := LFunctionPoles₂.poleHypothesesForAll K L Θ _ N Λ hA
  have p {a : Sys K} := B.par (a := a) hA
  have ru : LFunctionPoles₂.Rules (Represents Θ) (LFunctionPoles₂.HasIrreducibleParameter Λ) (LFunctionPoles₂.IsRepresentedWithPartialPoles Θ) := by
    refine ⟨fun _ ⟨_, _, _, c⟩ => c.represents, fun γ r => ?_, fun J _ n α c => core (Λ := Λ) hE hA hι J n α fun i => ?_, LFunctionPoles₂.s_lifts k, LFunctionPoles₂.s_pairs k, LFunctionPoles₂.s_squares k, LFunctionPoles₂.s_adjoint k⟩
    · obtain ⟨d, ρ, c⟩ := k.rep γ r
      obtain ⟨T, t, -⟩ := k.part d ρ γ c
      exact ⟨T, ⟨r, t⟩, fun _ t' => k.sums.unique _ _ _ t'.2.primes t.primes⟩
    · obtain ⟨⟨d, ρ, h⟩, n⟩ := c i
      obtain rfl := dim h.2 n
      exact ⟨ρ, h⟩
  refine ⟨fun a h => (ru.ex a (p.1 h)).imp fun T t => ⟨Analytic.hasPoles t.1.2, fun _ t' => k.sums.unique _ _ _ t'.primes t.1.2.primes⟩, fun u => ?_,
    fun s m n a t Γ r U h l e => (Analytic.orders ru (fun i => p.1 (h i)) l r U e).imp fun T x => ⟨Analytic.hasPoles x.1.2, x.2⟩,
    fun d e a b x y => (ru.pairs a b (B.cu x) (B.cu y)).imp fun T x => ⟨Analytic.hasPoles x.1.2, x.2⟩,
    fun d a ψ x y => (ru.squares a ψ (B.cu x) (p.1 y)).imp fun T => Exists.imp fun T' x => ⟨Analytic.hasPoles x.1.2, Analytic.hasPoles x.2.1.2, x.2.2⟩,
    fun d a x => Analytic.hasPoles (ru.adjoint a (B.cu x)).2⟩
  obtain ⟨σ, e, c⟩ := LFunctionPoles₂.exists_of_char (Λ := Λ) (LFunctionPoles₂.isChar_pos u) (γ := fun v => {LFunctionPoles₂.expImaginary u (LFunctionPoles₂.lg v)}) (.of_forall fun v w f j => by
    simp [LanglandsGroupStatements.FunctorialLifts₂.ps, LFunctionPoles₂.expImaginary_pow, LFunctionPoles₂.frob_pos f])
  obtain ⟨η, rfl⟩ := B.onto σ
  refine ⟨η, B.sys.2 c, fun h => ContinuousMonoidHom.ext (B.J.surjective.forall.2 fun w => ST.eq_one_of_trace _ ((e w).trans (by simp [h]))), fun d ρ a T x y => ?_⟩
  obtain ⟨T', t, ct⟩ := k.part d _ a (B.sys.1 x)
  obtain rfl := k.sums.unique _ _ _ y.primes t.primes
  exact (ct u).2.trans (congrArg _ (Set.ext fun x => (forall_congr' fun w => by rw [← e]; rfl).trans B.J.surjective.forall.symm))

theorem laws [Footing] : Laws W.L ε := by
  have D := SatoTateComponents.s_data (fun K _ _ => SatoTateComponents.s_zero K) SatoTateComponents.s_field K hE hA hι Λ fun M _ _ _ _ => ⟨_, (ModelCorollaries.Statement.exists_galois hE hA Λ M).choose_spec⟩
  refine ⟨fun J _ n a h => Sato2.law_of (core hE hA hι J n a fun i => B.simple.1 (h i)), fun J _ n a h => ?_, fun J _ n ρ a h => ?_, fun d a h => ?_, fun d ρ a x y => ?_, fun π ⟨ρ, x, y⟩ => ?_⟩
  · choose ρ irr c using fun i => B.simple.1 (h i)
    choose t σ nf c _ z using fun i => ST.st_norm Λ _ _ _ (irr i) (c i)
    obtain ⟨D, _, l, -⟩ := D J _ _ σ fun i => ⟨nf i, c i⟩
    exact ⟨t, z, _, Sato2.laws l (eventually_all.2 fun i => Sato2.twist_congr .rfl _)⟩
  · obtain ⟨D, φ, l, su, val, -⟩ := D J n a (fun i => B.pull (ρ i)) fun i => ⟨ST.Var.still (ST.st_two Λ hE hA) (B.sys.1 (h i).1) (h i).2, B.sys.1 (h i).1⟩
    refine ⟨_, Sato2.laws l (.of_forall fun _ _ => rfl), fun g => ⟨fun m => ?_, fun ⟨z, e⟩ => ?_⟩⟩
    · obtain ⟨w, e⟩ := su ⟨g, m⟩
      exact ⟨B.J w, (congrArg Subtype.val e).symm.trans (funext (val w))⟩
    · obtain ⟨w, rfl⟩ := B.J.surjective z
      exact (e.trans (funext (val w)).symm) ▸ (φ w).2
  · obtain ⟨σ, i, c⟩ := B.simple.1 h
    obtain ⟨x, y⟩ := ST.satoTateMoments_holds Λ d σ a i c
    exact y 1 1 (by simpa using x)
  · refine (ST.st_inf Λ _ hE hA hι d _ a (B.irr.1 x) (B.sys.1 y)).trans ⟨fun ⟨g, z, h⟩ => ⟨B.x * g⁻¹, _, B.J _, Shape.phase_ne (FiniteCoverTheory.Forms.unitExp z), ?_, not_exists.1 h⟩,
      fun ⟨g, w, z, h, e, n⟩ => ?_⟩
    · rw [B.val]
      show B.x * (g⁻¹ * W.P.ι _ * g) * B.x⁻¹ = B.x * g⁻¹ * W.P.ι _ * (B.x * g⁻¹)⁻¹
      group
    · obtain ⟨ζ, rfl⟩ := of_phase h
      refine ⟨g⁻¹ * B.x, ζ, not_exists.2 ?_⟩
      rwa [show z = B.J (FiniteCoverTheory.Forms.atCoset Λ W.P.ι (g⁻¹ * B.x) (FiniteCoverTheory.Forms.unitExp ζ)) from Subtype.ext (by
        rw [B.val, e]
        show g * W.P.ι _ * g⁻¹ = B.x * ((g⁻¹ * B.x)⁻¹ * W.P.ι _ * (g⁻¹ * B.x)) * B.x⁻¹
        group)] at n
  · have e (g : W.M.Z) (ζ) := B.exps hE hA hι y (fun _ => Val.cusp) g (Twisted.eW ζ) ζ (B.J (FiniteCoverTheory.Forms.atCoset Λ W.P.ι (g * B.x) (FiniteCoverTheory.Forms.unitExp ζ))) rfl (by
      rw [B.val]
      show W.P.ι _ = g * (B.x * ((g * B.x)⁻¹ * W.P.ι (Twisted.eW ζ) * (g * B.x)) * B.x⁻¹) * g⁻¹
      group)
    refine (ST.st_inf Λ _ hE hA hι _ _ _ (B.irr.1 x) (B.sys.1 y)).trans ((mul_right_surjective B.x).exists.trans ?_)
    replace e (g ζ) : (B.pull ρ (FiniteCoverTheory.Forms.atCoset Λ W.P.ι (g * B.x) (FiniteCoverTheory.Forms.unitExp ζ))).val.charpoly.roots = _ := e g ζ
    simp only [ST.scalar_iff_roots, e, Multiset.forall_mem_map_iff, ← Sato2.ex_eq]
    refine ⟨fun ⟨g, ζ, k⟩ => by_contra fun n => k fun z hz w hw => by rw [not_not.1 fun ne => n ⟨_, z, hz, w, hw, ne⟩], fun ⟨τ, z, hz, w, hw, ne⟩ => ?_⟩
    obtain ⟨η, rfl⟩ := (Shape.comp_bij W.L.complex).2 τ
    obtain ⟨g, rfl⟩ := Shape.reach W.L ε η
    obtain ⟨ζ, k⟩ := Function.ne_iff.1 (LanglandsGroupStatements.s_ex.inj.ne ne)
    exact ⟨g, ζ, fun x => k (x z hz w hw)⟩
end Bridge

theorem shape [Footing] (W : CommonWitness) : Shape W.L := ⟨fun K _ _ ε => by
  obtain ⟨L, _, _, Θ, N, hE, hA, hι, h⟩ := bridge W
  obtain ⟨Λ, -, B⟩ := h K
  obtain ⟨-, Q, -⟩ := h ℚ
  exact ⟨(B ε).some.sources hE hA hι B fun a => Q a goodOf.good.1, (B ε).some.poles hE hA hι, (B ε).some.laws hE hA hι⟩⟩

theorem group [Footing] (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K) : Group Good W.L K := ⟨fun ε a => by
  obtain ⟨L, _, _, Θ, N, -, hA, -, h⟩ := bridge W
  obtain ⟨Λ, Q, B⟩ := h K
  exact ((B ε).some.par hA).trans ((Q a g).trans aut_iff)⟩

end GeneralLinearForms.MainStatements₂.Params
