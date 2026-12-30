import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.UniquenessStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.FrobeniusSplittings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ArtinHeckeCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.FirstPart
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.RealPlaceDatum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Topology RamanujanSelberg Matrix Function Complex
open GeneralLinearForms.Twisted (eW)
open GeneralLinearForms.Unique (mats Gives Cheb)
open GeneralLinearForms.Unique.IsArtinParameterOf (detCharacter₃ rep rep_apply)
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness
open Shape
variable {L L' : Langlands} {K : Type} [Field K] [NumberField K] {ε ε' : K →+* Qbar}

theorem unr (k : Foundations K) (P : Isobaric K) : ∀ᶠ v in cofinite, Satake P v (P.roots v) := by
  refine (?_ : ∀ᶠ v in cofinite, P.conductor v = 0).mono fun v h => ⟨h, rfl⟩
  induction P using Multiset.induction_on with
  | empty => exact .of_forall fun _ => rfl
  | cons π P h =>
    filter_upwards [h, (k.invariants π).unramified] with v a b
    rw [Isobaric.conductor, Multiset.map_cons, Multiset.sum_cons, b.1, zero_add]; exact a

theorem IsModel.frob (m : IsModel K L) {P v a u} (s : Satake P v a) (f : Frob L ε v u) (j : ℕ) : L.χ ε P (u ^ j) = powerSum j a := by
  obtain ⟨i, p, _, x, w, pl, d, e⟩ := f
  have e' : L.fin p ((w, 1) ^ j) = x * u ^ j * x⁻¹ := by rw [map_pow, e, conj_pow]
  rw [← (m.bijection ε).move P x, ← e']
  refine ((m.finite _ p v P pl).unramified a).1 s _ j (e' ▸ mem_mv.2 (pow_mem i j)) ?_
  rw [HasDegree, pow_one] at d
  rw [HasDegree, ← d, ← zpow_natCast ((p : ℝ) ^ _), ← _root_.zpow_mul]
  simp [mul_comm]

theorem IsModel.eig (m : IsModel K L) {P v a d} {ρ : UnitaryRep (L.sub ε) d} (h : L.IsParameter ε P ρ) (s : Satake P v a) {u : L.sub ε} (f : Frob L ε v u) :
    (ρ u).val.charpoly.roots = a := Local.Mod.ps_inj fun j => (LanglandsGroupTheory.Forms.trace_pow (mats ρ) u j).symm.trans ((h (u ^ j)).symm.trans (m.frob s f j))

theorem IsModel.rank (m : IsModel K L) {P d} {ρ : UnitaryRep (L.sub ε) d} (h : L.IsParameter ε P ρ) : P.rank = d := by
  obtain ⟨σ, k⟩ := (m.bijection ε).parameter P
  simpa using (k 1).symm.trans (h 1)

theorem IsModel.char (m : IsModel K L) {P : Isobaric K} (r : P.rank = 1) (ε : K →+* Qbar) : ∃ η : L.sub ε →ₜ* Circle, ∀ z : L.sub ε, L.χ ε P z = η z := by
  obtain ⟨σ, k⟩ := (m.bijection ε).parameter P
  generalize P.rank = d at r σ k
  subst r
  exact ⟨detCharacter₃ σ, fun z => (k z).trans ((trace_fin_one _).trans (det_fin_one _).symm)⟩

theorem weilExp_add (a b : ℂ) : eW (a + b) = eW a * eW b := (congrArg FiniteCoverTheory.toWeil (Units.ext (exp_add a b))).trans (map_mul _ _ _)
theorem logNorm_weilExp (a : ℂ) : logNorm (eW a) = 2 * a.re := by
  have : ‖(eW a).1.1‖ = Real.exp a.re := by
    rw [← norm_exp, Twisted.Weil.val_e, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  refine (congrArg (fun r => Real.log (r ^ 2)) this).trans ?_
  simp
theorem continuous_weilExp : Continuous eW := FiniteCoverTheory.toWeil.continuous.comp (Units.isEmbedding_val₀.continuous_iff.2 continuous_exp)

theorem IsModel.line (m : IsModel K L) (s : Splitting L) {P : Isobaric K} (r : P.rank = 1) (t : ℝ) :
    L.χ ε P (s.real t) ^ Fintype.card (K →+* Qbar) = ∏ τ : K →+* ℂ, ((P.exponents τ).map fun z => exp (conj z * (t / 2 : ℝ) - z * conj ((t / 2 : ℝ) : ℂ))).sum := by
  choose η h using m.char r
  let N : Subgroup L.Z := ⨅ a : K →+* Qbar, L.sub a
  have o : IsOpen (N : Set L.Z) := by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite (open_sub L)
  let V : N →ₜ* Circle := ⟨.mk' (fun z => ∏ a, η a ⟨z, Subgroup.mem_iInf.1 z.2 a⟩) fun y z => by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun a _ => map_mul (η a) ⟨y, _⟩ ⟨z, _⟩,
    continuous_finsetProd _ fun a _ => (η a).continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have val (z : N) : (V z : ℂ) = ∏ a, L.χ a P z := (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun a _ => (h a _).symm)
  have inv (x : L.Z) (u u' : N) (e : u'.1 = x * u * x⁻¹) : V u' = V u := Subtype.ext (by
    refine (val u').trans (Eq.trans ?_ (val u).symm)
    rw [e]
    exact (Fintype.prod_bijective _ (comp_bij (L.gal x : Qbar →+* Qbar)) _ _ fun a => ((m.bijection a).move P x u).symm).symm)
  let c (ζ : ℂ) : N := ⟨L.inf (eW ζ), Subgroup.mem_iInf.2 fun a => mem_sub.2 fun y => L.complex.injective
    ((L.gal_inf _ _).trans (ite_eq_right ((Twisted.Weil.inner _).2 ⟨ζ, rfl⟩)))⟩
  have add (a b) : c (a + b) = c a * c b := Subtype.ext ((congrArg L.inf (weilExp_add a b)).trans (map_mul _ _ _))
  have bar (a) : V (c (conj a)) = V (c a) := inv (L.inf GeneralLinearForms.Langlands.quaternionJ₃)⁻¹ _ _ (by
    refine (congrArg L.inf (Twisted.Weil.outer _ a GeneralLinearForms.Langlands.outer_j).2.1).symm.trans ?_
    rw [inv_inv]
    exact (map_mul L.inf _ _).trans (congrArg (· * _) ((map_mul L.inf _ _).trans (congrArg (· * _) (map_inv L.inf _)))))
  have re (a : ℂ) : V (c a) = V (c a.re) := by
    rw [← add_halves a, add, map_mul]
    nth_rewrite 1 [← bar]
    rw [← map_mul, ← add]
    congr 2
    apply Complex.ext <;> simp [-map_div₀]
  let l : N →ₜ* N := ⟨.mk' (fun z => c (s.pos z / 2 : ℝ)) fun y z => by rw [← add, Subgroup.coe_mul, s.pos_mul, add_div, ofReal_add],
    (L.inf.continuous.comp (continuous_weilExp.comp (continuous_ofReal.comp ((s.continuous_pos.comp continuous_subtype_val).div_const _)))).subtype_mk _⟩
  have fin := m.shape.finite N 1 (rep (V / V.comp l)) o fun x w u n e => by
    obtain ⟨ζ, rfl⟩ := (Twisted.Weil.inner w).1 n
    have : V u = V (c (s.pos u / 2 : ℝ)) := by
      rw [inv x (c ζ) u e, re, e, s.pos_conj, show s.pos _ = _ from (s.inf (eW ζ)).trans (logNorm_weilExp ζ), mul_div_cancel_left₀ _ two_ne_zero]
    have : (V / V.comp l) u = 1 := div_eq_one.2 this
    refine Subtype.ext ((rep_apply _ _).trans ?_)
    rw [this]; simp
  let ρ (t : ℝ) : N := ⟨_, s.real_mem o t⟩
  have key : V (ρ t) = V (c (t / 2 : ℝ)) := by
    have : Finite (rep (V / V.comp l)).toMonoidHom.range := fin
    have e := congrArg Subtype.val (pow_card_eq_one' (x := (rep (V / V.comp l)).toMonoidHom.rangeRestrict (ρ (t / Nat.card (rep (V / V.comp l)).toMonoidHom.range))))
    rw [← map_pow, show ρ _ ^ _ = ρ t from Subtype.ext ((s.real_pow _ _).trans (by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]))] at e
    have e : ((V / V.comp l) (ρ t) : ℂ) = 1 := by simpa using congrFun₂ ((rep_apply _ _).symm.trans (congrArg Subtype.val e)) 0 0
    refine (div_eq_one.1 (Circle.coe_eq_one.1 e)).trans ?_
    show V (c (s.pos (s.real t) / 2 : ℝ)) = _
    rw [s.pos_real]
  have := (val _).symm.trans ((congrArg _ key).trans (val _))
  refine Eq.trans ?_ (this.trans (Fintype.prod_bijective _ (comp_bij L.complex) _ _ fun a => (m.infinite P).exponents a _ _ rfl))
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun a _ => ?_
  obtain ⟨x, rfl⟩ := reach L ε a
  rw [← (m.bijection ε).move P x, ← s.real_comm, mul_inv_cancel_right]

variable (s : Splitting L) (s' : Splitting L') (ε ε')
def ln (t : ℝ) : L.sub ε := ⟨_, s.real_mem (open_sub L ε) t⟩
theorem oneParameter_div_pow (t : ℝ) {n : ℕ} (h : n ≠ 0) : ln ε s (t / n) ^ n = ln ε s t := Subtype.ext ((s.real_pow _ _).trans (by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h)]; rfl))
def dn : L.sub ε →ₜ* pre (into s) (L.sub ε) :=
  ⟨(s.snd.toMonoidHom.comp (L.sub ε).subtype).codRestrict _ fun u => (s.inc_mem (open_sub L ε)).2 u.2, (s.snd.continuous.comp continuous_subtype_val).subtype_mk _⟩
def up : pre (into s) (L.sub ε) →ₜ* L.sub ε :=
  ⟨(s.inc.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun u => u.2, (s.inc.continuous.comp continuous_subtype_val).subtype_mk _⟩
abbrev IsFrobeniusInPreimage (v : Pl K) (x : pre (into s) (L.sub ε)) : Prop := Fr s ε v x

variable {ε ε'}
theorem trivial_line [Footing] (k : Foundations K) (m : IsModel K L) (m' : IsModel K L') {P d d'} {σ : UnitaryRep (L.sub ε) d} {σ' : UnitaryRep (L'.sub ε') d'}
    (h : L.IsParameter ε P σ) (h' : L'.IsParameter ε' P σ') (i : Simple fun z => (σ z).val) (n : ∀ t, σ (ln ε s t) = 1) (t) : σ' (ln ε' s' t) = 1 := by
  have i' := Group.schur (((m'.bijection ε').cuspidal P _ _ h').1 (((m.bijection ε).cuspidal P _ _ h).2 i))
  obtain ⟨Q, hQ, -⟩ := (m.bijection ε).automorphic 1 (rep (detCharacter₃ σ))
  obtain ⟨η, e⟩ := m'.char (m.rank hQ) ε'
  have tr1 {G : Type} [Group G] [TopologicalSpace G] (η : G →ₜ* Circle) (g) : (rep η g).val.trace = η g := by simp [rep_apply]
  have same := m'.shape.chebotarev K ε' 1 1 (rep η) (rep (detCharacter₃ σ')) (by
    filter_upwards [unr k P, unr k Q] with v a b u' f'
    obtain ⟨u, f⟩ := frobenius L ε v
    have := (m'.frob b f' 1).trans (m.frob b f 1).symm
    rw [pow_one, pow_one, e, hQ ⟨u, f.1⟩, tr1] at this
    rw [tr1, tr1, this]
    show (σ _).1.det = (σ' _).1.det
    rw [det_eq_prod_roots_charpoly, det_eq_prod_roots_charpoly, m.eig h a f, m'.eig h' a f'])
  have one (t) : (σ' (ln ε' s' t)).1.det = 1 := by
    have := (m'.line (ε := ε') s' (m.rank hQ) (t / Fintype.card (K →+* Qbar))).trans (m.line (ε := ε) s (m.rank hQ) _).symm
    have a := hQ (ln ε s (t / Fintype.card (K →+* Qbar)))
    rw [tr1, show (detCharacter₃ σ _ : ℂ) = 1 from (congrArg (·.1.det) (n _)).trans det_one] at a
    have : Nonempty (K →+* Qbar) := ⟨ε⟩
    rw [show L.χ ε Q (s.real _) = 1 from a, one_pow, show L'.χ ε' Q (s'.real _) = _ from e (ln ε' s' _), ← Circle.coe_pow, ← map_pow, oneParameter_div_pow _ _ _ Fintype.card_ne_zero] at *
    refine Eq.trans ?_ ‹((η _ : Circle) : ℂ) = 1›
    exact ((tr1 _ _).symm.trans ((same _).trans (tr1 _ _))).symm
  obtain ⟨c, hc⟩ := i'.2 (σ' (ln ε' s' (t / d'))).1 fun g => by
    have : Commute (ln ε' s' (t / d')) g := Subtype.ext (s'.real_comm _ _)
    exact this.map (mats σ')
  have := one (t / d')
  rw [← oneParameter_div_pow ε' s' t i'.1.ne', map_pow]
  refine Subtype.ext ?_
  rw [hc, det_smul, det_one, mul_one, Fintype.card_fin] at this
  rw [SubmonoidClass.coe_pow, hc, smul_pow, this]; simp

theorem dn_up (g) : dn ε s (up ε s g) = g := Subtype.ext (s.snd_inc _)

theorem twin [Footing] (k : Foundations K) (m : IsModel K L) (m' : IsModel K L') {d} (ρ : UnitaryRep (pre (into s) (L.sub ε)) d) (i : Unique.IrrOn Set.univ ρ) :
    ∃ f', Unique.IsUnitaryRepCharacter f' ∧ Unique.SameFrobeniusEigenvalues (IsFrobeniusInPreimage ε s) (IsFrobeniusInPreimage ε' s') (Unique.tr ρ) f' := by
  obtain ⟨P, h, -⟩ := (m.bijection ε).automorphic d (ρ.comp (dn ε s))
  obtain ⟨σ', h'⟩ := (m'.bijection ε').parameter P
  have n := trivial_line s s' k m m' h h' ⟨i.1, fun V hV => (Unique.UniquenessHypothesesOverField.irr ρ i).2 V fun g => by rw [← dn_up s g]; exact hV _⟩ fun t => by
    show ρ (dn ε s _) = 1
    rw [show dn ε s (ln ε s t) = 1 from Subtype.ext (s.snd_real t), map_one]
  refine ⟨Unique.tr (σ'.comp (up ε' s')), Unique.isCh_tr_rep _, ?_⟩
  filter_upwards [unr k P] with v a x x' ⟨u, f, b⟩ ⟨u', f', b'⟩ j
  have e1 : mats ρ x = (ρ.comp (dn ε s) ⟨u, f.1⟩).1 := by rw [show x = dn ε s ⟨u, f.1⟩ from Subtype.ext b.symm]; rfl
  have e2 : mats (σ'.comp (up ε' s')) x' = (σ' ⟨u', f'.1⟩).1 := by
    have : ⟨u', f'.1⟩ = ln ε' s' (s'.pos u') * up ε' s' x' := Subtype.ext (by
      show u' = s'.real _ * s'.inc x'.1
      rw [← b']; exact (s'.real_mul_inc _).symm)
    rw [this, map_mul, n, one_mul]; rfl
  exact (LanglandsGroupTheory.Forms.trace_pow (mats ρ) x j).trans (Eq.trans (by rw [e1, e2, m.eig h a f, m'.eig h' a f']) (LanglandsGroupTheory.Forms.trace_pow (mats (σ'.comp (up ε' s'))) x' j).symm)

theorem cheb [Footing] : Cheb (IsFrobeniusInPreimage ε s) := by
  refine ⟨.of_forall fun v => let ⟨u, f⟩ := frobenius L ε v; ⟨dn ε s ⟨u, f.1⟩, u, f, rfl⟩, fun O o ⟨x, hx⟩ n => ?_⟩
  obtain ⟨O', o', rfl⟩ := isOpen_induced_iff.1 o
  obtain ⟨t, v, h, u, f, i⟩ := (s.near (z := s.inc x) (U := s.snd ⁻¹' O') n x.2 ((o'.preimage s.snd.continuous).mem_nhds (by rw [Set.mem_preimage]; exact (s.snd_inc x).symm ▸ hx))).exists
  rw [Set.mem_preimage, map_mul, s.snd_real, mul_one] at i
  exact h ⟨dn ε s ⟨u, f.1⟩, i, u, f, rfl⟩

instance : CompactSpace (pre (into s) (L.sub ε)) :=
  isCompact_iff_compactSpace.1 (((L.sub ε).isClosed_of_isOpen (open_sub L ε)).preimage (into s).continuous).isCompact

theorem gives [Footing] (k : Foundations K) (m : IsModel K L) (m' : IsModel K L') : Gives (IsFrobeniusInPreimage ε s) (IsFrobeniusInPreimage ε' s') := by
  refine ⟨cheb s, fun f hf => ?_⟩
  have := ((Unique.t_char ⟨pre (into s) (L.sub ε)⟩).1 f).1 hf
  clear hf
  induction this using AddSubmonoid.closure_induction with
  | mem f h => obtain ⟨d, ρ, h, rfl⟩ := h; exact twin s s' k m m' ρ h
  | zero => exact ⟨0, Unique.isUnitaryCharacter_zero, .of_forall fun _ _ _ _ _ _ => rfl⟩
  | add f g _ _ a b => obtain ⟨f', a, a'⟩ := a; obtain ⟨g', b, b'⟩ := b; exact ⟨_, a.add b, Unique.UniquenessHypothesesOverField.FTwin.add a' b'⟩

end GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness
