import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SmoothRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymmetricPowerDeduction.Loc WeilDeligneTheory WeilDeligneTheory.A CharactersWithLocalConditions AutomorphyLiftingStatement WithZero
open scoped Pointwise Classical
variable {x y : Pt} {s : G} {σ : x.k ≃+* y.k} {F : x.K ≃+* y.K} {n : ℕ}
def cj (s : G) (θ : G → ℂ) : G → ℂ := fun g => θ (s⁻¹ * g * s)
theorem cj_cj_inv₆ (θ) : cj s (cj s⁻¹ θ) = θ := funext fun g => by simp [cj, mul_assoc]
theorem conjFunction_mul (a b) : cj s (a * b) = cj s a * cj s b := rfl
section
variable (t : Tp x y s σ F)
include t
theorem tq : x.q = y.q := t.q
theorem tp : IsNormPreservingLocalIso F := by
  have q : SymplecticTransfer.qv x.v = SymplecticTransfer.qv y.v := by rw [Lc.q_eq, Lc.q_eq, tq t]
  refine ⟨fun a => ?_, q⟩
  by_cases h : a = 0
  · simp [h]
  have e : Valued.v a = _ := WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ (Units.mk0 a h)
  rw [SymplecticTransfer.norm_of_val _ e, SymplecticTransfer.norm_of_val _ ((t.val a).trans e), q]
theorem tsymm : Tp y x s⁻¹ σ.symm F.symm := by
  refine ⟨fun a => ?_, by rw [t.pl, inv_smul_smul], (tp t).symm.cont, fun a => F.injective ?_⟩
  · obtain ⟨a, rfl⟩ := σ.surjective a
    rw [σ.symm_apply_apply, t.res]; exact (s.symm_apply_apply _).symm
  · exact (F.apply_symm_apply _).trans ((congrArg _ (σ.apply_symm_apply a).symm).trans (t.ex.2 _).symm)
theorem tDeg {g m} : IsDeg y.k y.P g m ↔ IsDeg x.k x.P (s⁻¹ * g * s) m := by
  have e : GaloisComparison.qq y.k y.P = GaloisComparison.qq x.k x.P := (tq t).symm
  refine and_congr t.gal (exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_)
  rw [e]
  simp only [t.pl, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul]
  exact ⟨fun h x => by simpa using h (s • x), fun h x => by simpa using h (s⁻¹ • x)⟩
theorem tW {g} : g ∈ y.W ↔ s⁻¹ * g * s ∈ x.W := by simp only [weil.mem, tDeg t]
theorem tI {g} : g ∈ LocalInertiaGroup y.k y.P ↔ s⁻¹ * g * s ∈ LocalInertiaGroup x.k x.P :=
  and_congr (by rw [t.pl]; exact mem_Ine_smul) t.gal
theorem deg_transport (g) : deg y.k y.P g = deg x.k x.P (s⁻¹ * g * s) :=
  congrArg Classical.epsilon (funext fun _ => propext (tDeg t))
theorem transport_weilNorm (z) : nrm y.k y.P z = cj s (nrm x.k x.P z) := funext fun g => by
  rw [nrm, deg_transport t, show GaloisComparison.qq y.k y.P = _ from (tq t).symm]; rfl
theorem restrict_char_eq_conj {b θ} (h : IsSmoothCharacterBounded b x.k x.P n θ) : restrictConjCharacter y.W s θ = cj s θ := funext fun g => by
  by_cases hg : g ∈ y.W
  · exact restrictConjCharacter_of_mem hg
  · rw [restrictConjCharacter_of_not_mem hg]; exact (h.not_mem (mt (tW t).2 hg)).symm
theorem tB {b θ} (h : IsSmoothCharacterBounded b x.k x.P n θ) : IsSmoothCharacterBounded b y.k y.P n (cj s θ) :=
  restrict_char_eq_conj t h ▸ h.res (fun _ => (tW t).1) fun _ => (tI t).1
theorem tCh {θ} (h : IsCh x.k x.P n θ) : IsCh y.k y.P n (cj s θ) := (tB t (isWeilCharacter_iff.1 h)).isWeilCharacter₂
theorem tIrr (a : BoundedIrreducibleWeilCharacter x.k x.P) : IsIrr y.k y.P (cj s a.1) := by
  obtain ⟨_, -, h⟩ := a.isB (b := True)
  rw [← restrict_char_eq_conj t h]
  obtain ⟨_, n, ρ, a, b, c, rfl⟩ := a
  exact ⟨n, _, a.cj (fun _ => (tW t).1) fun _ => (tI t).1, b.comp _ fun g => ⟨⟨s * g * s⁻¹, (tW t).2 (by
    simp [mul_assoc])⟩, Subtype.ext (by simp [cjH, mul_assoc])⟩, c.imp fun C h g => h _, (character_comp_conj _ ρ).symm⟩
def t0 (a : BoundedIrreducibleWeilCharacter x.k x.P) : BoundedIrreducibleWeilCharacter y.k y.P := ⟨_, tIrr t a⟩
def t1 (a : IrrF x × ℝ) : IrrF y × ℝ := ((t0 t a.1.1, a.1.2), a.2)
theorem tP (φ : Par x) : resP x y s φ = φ.map (t1 t) := by
  refine (Multiset.bind_congr fun a _ => ?_).trans (Multiset.bind_singleton _ _)
  obtain ⟨_, -, h⟩ := a.1.1.isB (b := True)
  rw [restrictIndecomposable, boundedConstituents_eq_of_sum_eq weil (x := y) (M := {t0 t a.1.1}) ((Multiset.sum_singleton _).trans (restrict_char_eq_conj t h).symm)]; rfl
theorem transport_parameter_function (φ : Par x) (u) : Z y (resP x y s φ) u = cj s (Z x φ u) := funext fun g => by
  rw [tP t, Z_apply, cj, Z_apply, Multiset.map_map]
  simp only [Function.comp, TwistedIrreducibleInvariant, t1, transport_weilNorm t]; rfl
theorem transport_tensor_param (φ ψ : Par x) : resP x y s (tenP φ ψ) = tenP (resP x y s φ) (resP x y s ψ) :=
  Z_inj weil y (funext fun u => funext fun g => by rw [z_tenP weil, transport_parameter_function t, transport_parameter_function t, transport_parameter_function t]; exact z_tenP weil ..)
theorem transport_param_of_character {θ} (h : IsCh x.k x.P n θ) : resP x y s (parameterOfCharacter x θ) = parameterOfCharacter y (cj s θ) :=
  Z_inj weil y (funext fun u => funext fun g => by
    rw [transport_parameter_function t, invariant_parameterOfCharacter weil y (isWeilCharacter_iff.1 (tCh t h))]; exact invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 h) ..)
theorem transport_reciprocity_character (C : CFT) (χ : y.Kˣ →* ℂˣ) : chQ y χ = cj s (chQ x (χ.comp (un F.toRingHom))) := funext fun g => by
  by_cases hg : g ∈ y.W
  · obtain ⟨w, a, b⟩ := t.rc C ⟨_, (tW t).1 hg⟩
    obtain rfl : (w : G) = g := by rw [a]; simp [mul_assoc]
    rw [chQ, subgroupExtendByZero_coe, b, cj, chQ, subgroupExtendByZero_of_mem₂ _ ((tW t).1 hg)]; rfl
  · rw [chQ, cj, chQ, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ (mt (tW t).2 hg)]
theorem transport_unramified_iff {a : BoundedIrreducibleWeilCharacter x.k x.P} : IsUnramifiedIrreducible (t0 t a) ↔ IsUnramifiedIrreducible a :=
  ⟨fun h g hg => by simpa [t0, cj, mul_assoc] using h (s * g * s⁻¹) ((tI t).2 (by simpa [mul_assoc])),
    fun h g hg => h _ ((tI t).1 hg)⟩
theorem transport_epsilon_datum (a : BoundedIrreducibleWeilCharacter x.k x.P) (z) : E.xf (t0 t a) z = E.xf a z := by
  unfold E.xf
  rw [transport_unramified_iff t]
  split_ifs with h
  · rw [tq t, show (t0 t a).1 _ = a.1 _ from rfl, h.val weil x ((tW t).1 (weil.phi y).1), ← deg_transport t, (weil.phi y).2.1]
    simp
  · rfl
theorem transport_goodPsi {ψ} (h : GoodPsi y ψ) : GoodPsi x (pψ F ψ) :=
  ⟨h.1.comp (tp t).cont, fun e => h.2 (AddChar.ext _ _ fun a => by
    obtain ⟨a, rfl⟩ := F.surjective a; exact DFunLike.congr_fun e a)⟩
theorem transport_addChar_conductor (ψ) : nPsi x (pψ F ψ) = nPsi y ψ := by
  unfold nPsi
  congr 1; ext m
  simp only [Set.mem_setOf_eq, F.surjective.forall, t.val]; rfl
theorem transport_units_surjective : Function.Surjective (un F.toRingHom) := fun a => ⟨un F.symm.toRingHom a, Units.ext (by simp)⟩
theorem transport_conductor (χ : y.Kˣ →* ℂˣ) : cond x (χ.comp (un F.toRingHom)) = cond y χ := by
  unfold WeilDeligneTheory.cond
  congr 1; ext m
  simp only [Set.mem_setOf_eq, (transport_units_surjective t).forall]
  refine forall_congr' fun u => ?_
  rw [← t.val u, ← t.val (u - 1), map_sub, map_one]; rfl
theorem transport_isAddHaarMeasure {dy : Measure y.K} (h : dy.IsAddHaarMeasure) : (dy.map F.symm).IsAddHaarMeasure :=
  haveI : BorelSpace x.K := ⟨rfl⟩
  haveI : BorelSpace y.K := ⟨rfl⟩
  (tp t).symm.eA.isAddHaarMeasure_map dy
theorem tO (dy : Measure y.K) : (dy.map F.symm).real x.O = dy.real y.O := by
  haveI : BorelSpace x.K := ⟨rfl⟩
  haveI : BorelSpace y.K := ⟨rfl⟩
  refine (map_measureReal_apply (f := F.symm) (tp t).symm.cont.measurable (WeilDeligneTheory.F.closed_le x.v 1).measurableSet).trans ?_
  congr 1; ext a; exact iff_of_eq (congrArg (· ≤ 1) ((tsymm t).val a))
theorem transport_tate_epsilon {χ : y.Kˣ →* ℂˣ} (h : Continuous χ) (ψ dy) :
    tate x (χ.comp (un F.toRingHom)) (pψ F ψ) (dy.map F.symm) = tate y χ ψ dy := by
  haveI : BorelSpace x.K := ⟨rfl⟩
  haveI : BorelSpace y.K := ⟨rfl⟩
  unfold tate
  rw [transport_conductor t, transport_addChar_conductor t, tO t, tq t]
  split_ifs with h0
  · have u : ∀ z : Pt, z.Unif (Classical.epsilon fun π : z.Kˣ => z.Unif π : z.Kˣ) := fun z =>
      Classical.epsilon_spec (p := fun π : z.Kˣ => z.Unif π) ((WeilDeligneTheory.F.ex_pi z.v).imp fun π h => WeilDeligneTheory.F.completion_ord_eq_iff.1 h)
    obtain ⟨m, hm⟩ := WeilDeligneTheory.F.exists_principalUnits_le_ker χ h
    have := (Nat.sInf_eq_zero.1 h0).resolve_right (Set.Nonempty.ne_empty ⟨(-m).toNat, fun u a b =>
      hm u ⟨a, b.trans (exp_le_exp.2 (by omega))⟩⟩)
    congr 4
    have k : Valued.v ((un F.toRingHom (Classical.epsilon fun π : x.Kˣ => x.Unif π) *
        (Classical.epsilon fun π : y.Kˣ => y.Unif π)⁻¹ : y.Kˣ) : y.K) = 1 := by
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, u y]
      erw [t.val, u x]
      exact mul_inv_cancel₀ exp_ne_zero
    have := this _ k (Valuation.map_sub_le _ (k.le.trans (by simp)) (by simp))
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  · refine (setIntegral_map_equiv (tp t).symm.eA.toHomeomorph.toMeasurableEquiv _ _).trans ?_
    congr 1
    · congr 1; ext a; exact iff_of_eq (congrArg (· = _) ((tsymm t).val a))
    funext a
    by_cases h : a = 0
    · rw [dif_pos h]; exact dif_pos (h ▸ map_zero F.symm)
    · rw [dif_neg h]
      refine (dif_neg (mt F.symm.map_eq_zero_iff.1 h)).trans ?_
      exact congrArg₂ (fun (a : y.Kˣ) b => (((χ a)⁻¹ : ℂˣ) : ℂ) * (ψ b : ℂ)) (Units.ext (F.apply_symm_apply a))
        (F.apply_symm_apply a)
theorem transport_trace {x' y' : Pt} {τ E} (t' : Tp x' y' s τ E) (l : x.IsLocalExtension x') (l' : y.IsLocalExtension y') (b) :
    y.tr y' (E b) = F (x.tr x' b) := by
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.liesOver_inclusion_of_le l).ex
  obtain ⟨f', hf'⟩ := (WeilDeligneTheory.F.liesOver_inclusion_of_le l').ex
  have e1 := hf'.comp t.ex
  rw [show (WeilDeligneTheory.F.inc l'.1).comp σ.toRingHom = τ.toRingHom.comp (WeilDeligneTheory.F.inc l.1) from RingHom.ext fun a => Subtype.ext
    ((t.res a).trans (t'.res (WeilDeligneTheory.F.inc l.1 a)).symm)] at e1
  rw [WeilDeligneTheory.F.tr_eq l'.1 hf', WeilDeligneTheory.F.tr_eq l.1 hf]
  let _ := f.toAlgebra
  let _ := f'.toAlgebra
  rw [Algebra.trace_eq_of_equiv_equiv F E (e1.uniq (t'.ex.comp hf)), F.apply_symm_apply]
theorem conj_induced_char {x' y' : Pt} {τ E} (t' : Tp x' y' s τ E) (l : x.IsLocalExtension x') {θ} (h : IsCh x'.k x'.P n θ) :
    cj s (induceCharacter x.W x'.W θ) = induceCharacter y.W y'.W (cj s θ) := funext fun g => by
  by_cases hg : g ∈ y.W
  swap; · rw [cj, induceCharacter, induceCharacter, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ (mt (tW t).2 hg)]
  obtain ⟨T, _, r, hr⟩ := (WeilDeligneTheory.E.liesOver_one_of_le₂ l).reps weil
  rw [← l.2] at hr
  have hr' : Reps y.W y'.W fun i => s * r i * s⁻¹ := ⟨fun i => (tW t).2 (by simpa [mul_assoc] using hr.mem i),
    fun a ha => (hr.ex _ ((tW t).1 ha)).imp fun i h => (tW t').2 (by simpa [mul_assoc] using h),
    fun i j h => hr.inj i j (by simpa [mul_assoc] using (tW t').1 h)⟩
  rw [cj, induceCharacter_eq_sum hr θ (fun u _ hu g => (isWeilCharacter_iff.1 h).cls weil ((weil.le x').2 hu) g) ((tW t).1 hg),
    induceCharacter_eq_sum hr' _ (fun u _ hu g => (isWeilCharacter_iff.1 (tCh t' h)).cls weil ((weil.le y').2 hu) g) hg]
  simp [cj, mul_assoc]
end
theorem ex_pull (s : G) (y : Pt) : ∃ x σ F, Tp x y s σ F := by
  let τ := y.k.equivMap (s⁻¹ : G).toAlgHom
  let x := ptP (y.k.map (s⁻¹ : G).toAlgHom) τ.toLinearEquiv.finiteDimensional _ (smul_max y.max s⁻¹)
  obtain ⟨E, hE⟩ := exists_localTransport (x := x) (x' := y) (s := s) (σ := τ.symm.toRingEquiv) (fun a => by
    obtain ⟨b, rfl⟩ := τ.surjective a
    exact (congrArg Subtype.val (τ.symm_apply_apply b)).trans (s.apply_symm_apply b).symm) (smul_inv_smul s y.P).symm
  exact ⟨x, _, E, hE⟩
theorem pt_ext {x x' : Pt} (h : x.k = x'.k) (h' : x.P = x'.P) : x = x' := by
  obtain ⟨k, _, v, P, _, a⟩ := x
  obtain ⟨k', _, v', P', _, a'⟩ := x'
  obtain rfl : k = k' := h
  obtain rfl : P = P' := h'
  obtain rfl : v = v' := HeightOneSpectrum.ext (a.symm.trans a')
  rfl
theorem transport_epsilon_unique {x' σ' F'} (t : Tp x y s σ F) (t' : Tp x' y s σ' F') (e : EpsFun) (ψ) (dy : Measure y.K) (θ) :
    e x (pψ F ψ) (dy.map F.symm) θ = e x' (pψ F' ψ) (dy.map F'.symm) θ := by
  have k : ∀ {x σ F}, Tp x y s σ F → ∀ a, a ∈ x.k ↔ s a ∈ y.k := fun {x σ F} t a =>
    ⟨fun h => t.res ⟨a, h⟩ ▸ (σ _).2, fun h => by
      have := (σ.symm ⟨_, h⟩).2
      rw [(tsymm t).res] at this
      exact (s.symm_apply_apply a) ▸ this⟩
  obtain rfl : x = x' := pt_ext (SetLike.ext fun a => (k t a).trans (k t' a).symm)
    ((tsymm t).pl.trans (tsymm t').pl.symm)
  obtain rfl : σ = σ' := RingEquiv.ext fun a => Subtype.ext ((t.res a).trans (t'.res a).symm)
  obtain rfl : F = F' := RingEquiv.ext fun a => RingHom.congr_fun (t.ex.uniq t'.ex) a
  rfl
theorem transport_epsilon_character (C : CFT) (D : DeligneEpsilonExistsUnique₂) (t : Tp x y s σ F) {ψ dy θ} (g : GoodPsi y ψ) (h : dy.IsAddHaarMeasure)
    (hθ : IsCh x.k x.P n θ) : deligneEpsilon y ψ dy (cj s θ) = deligneEpsilon x (pψ F ψ) (dy.map F.symm) θ := by
  choose X S Fq T using ex_pull s
  have I := E.isEps D
  have b : ∀ {y n θ}, IsCh y.k y.P n θ → IsCh (X y).k (X y).P n (cj s⁻¹ θ) := fun h => tCh (tsymm (T _)) h
  have : IsEps fun y ψ dy θ => deligneEpsilon (X y) (pψ (Fq y) ψ) (dy.map (Fq y).symm) (cj s⁻¹ θ) := by
    refine ⟨fun y ψ dy n θ g h a => I.ne _ _ _ n _ (transport_goodPsi (T y) g) (transport_isAddHaarMeasure (T y) h) (b a),
      fun y P' hP' ho' ψ dy n θ u hu e g h a => ?_,
      fun y ψ dy n n' θ θ' g h a a' => I.add _ _ _ n n' _ _ (transport_goodPsi (T y) g) (transport_isAddHaarMeasure (T y) h) (b a) (b a'),
      fun y ψ dy n θ c g h a c0 => ?_, fun y y' ψ ψ' dy dy' n θ θ' l g e h h' a a' => ?_, fun y ψ dy χ g h c => ?_⟩
    · have m := (T y).gal.1 hu
      have e' : s⁻¹ • P' = (s⁻¹ * u * s) • (X y).P := by rw [e, (T y).pl, mul_smul, mul_smul]
      let x' : Pt := ⟨(X y).k, (X y).fd, (X y).v, s⁻¹ • P', smul_max hP' _, (Same.under ⟨_, m, e'⟩).symm.trans (X y).ov⟩
      have t' : Tp x' ⟨y.k, y.fd, y.v, P', hP', ho'⟩ s (S y) (Fq y) := ⟨(T y).res, (smul_inv_smul s P').symm, (T y).ex⟩
      refine (transport_epsilon_unique (T _) t' ..).trans (Eq.trans ?_ (I.iso (X y) _ x'.max x'.ov _ _ n _ _ m e' (transport_goodPsi (T y) g)
        (transport_isAddHaarMeasure (T y) h) (b a)))
      congr 1; funext z
      by_cases hz : z ∈ x'.W
      · rw [restrictConjCharacter_of_mem hz, cj, restrictConjCharacter_of_mem ((tW (tsymm t')).1 hz)]; simp [cj, mul_assoc]
      · rw [restrictConjCharacter_of_not_mem hz, cj, restrictConjCharacter_of_not_mem (mt (tW (tsymm t')).2 hz)]
    · beta_reduce
      haveI : BorelSpace (X y).K := ⟨rfl⟩
      haveI : BorelSpace y.K := ⟨rfl⟩
      rw [Measure.map_smul (f := (Fq y).symm) (hf := (tp (T y)).symm.cont.measurable.aemeasurable)]
      exact I.meas _ _ _ n _ c (transport_goodPsi (T y) g) (transport_isAddHaarMeasure (T y) h) (b a) c0
    · obtain ⟨x', τ, E, l', t'⟩ := (T y).pull l
      beta_reduce
      rw [transport_epsilon_unique (T y') t' deligneEpsilon, transport_epsilon_unique (T y') t' deligneEpsilon, conj_induced_char (tsymm (T y)) (tsymm t') l a, conj_induced_char (tsymm (T y)) (tsymm t') l a']
      exact I.ind _ x' _ _ _ _ n _ _ l' (transport_goodPsi (T y) g) (fun z => (e _).trans (congrArg ψ (transport_trace (T y) t' l' l z)))
        (transport_isAddHaarMeasure (T y) h) (transport_isAddHaarMeasure t' h') (tCh (tsymm t') a) (tCh (tsymm t') a')
    · beta_reduce
      rw [transport_reciprocity_character (T y) C, ← transport_tate_epsilon (T y) c, ← I.one _ _ _ _ (transport_goodPsi (T y) g) (transport_isAddHaarMeasure (T y) h)
        (c.comp (Continuous.units_map _ (tp (T y)).cont))]
      congr 1; funext z; simp [cj, mul_assoc]
  rw [D.2 _ _ I this y ψ dy n _ g h (tCh t hθ), transport_epsilon_unique (T y) t deligneEpsilon]
  congr 1; funext z; simp [cj, mul_assoc]
theorem transport_epsilon_param (C : CFT) (D : DeligneEpsilonExistsUnique₂) (t : Tp x y s σ F) {ψ} (g : GoodPsi y ψ) (φ : Par x) (z) :
    epsPsi y ψ (resP x y s φ) z = epsPsi x (pψ F ψ) φ z := by
  haveI : BorelSpace x.K := ⟨rfl⟩
  have a := psi'.sd _ _ g
  have b := psi'.sd _ _ (transport_goodPsi t g)
  have e : (sd y ψ).map F.symm = sd x (pψ F ψ) := by
    have := transport_isAddHaarMeasure t a.1
    have := b.1
    have k : ∀ μ : Measure x.K, μ.IsAddHaarMeasure → μ x.O ≠ ⊤ := fun μ _ => (WeilDeligneTheory.F.compact_O x.v).measure_lt_top.ne
    refine SymplecticTransfer.addHaar_unique _ _ (B := x.O) ((ENNReal.toReal_eq_toReal_iff' (k _ ‹_›) (k _ ‹_›)).1 ?_)
      ((WeilDeligneTheory.F.open_le x.v 0).measure_ne_zero _ ⟨0, by simp⟩) (k _ ‹_›)
    exact (tO t _).trans (a.2.trans (by rw [← transport_addChar_conductor t, ← tq t]; exact b.2.symm))
  rw [tP t, epsPsi, epsPsi, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun c _ => ?_
  obtain ⟨m, hm⟩ := E.isLocalWeilCharacter_mul_segment (E.ch_of_irreducible c.1.1) c.1.2 (z + c.2)
  simp only [Function.comp, t1, E.indecomposableEpsilon_eq, transport_epsilon_datum]
  rw [← e, ← transport_epsilon_character C D t g a.1 hm, conjFunction_mul]
  congr 3
  funext u
  simp only [seg, transport_weilNorm t, cj, Finset.sum_apply]
end AutomorphicRepresentationsGL.Ld
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open scoped TensorProduct Pointwise
open SymplecticTransfer hiding IndS dualP
open PiTensorProduct Lc SymmetricPowerDeduction.Loc Topology
open WeilDeligneTheory hiding shift
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L}
  {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {c : Fv K v ≃+* Fv L w}
theorem IsNormPreservingLocalIso.good (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv ι w)} (g : ρ.Good) : (pull c ρ).Good :=
  ⟨fun y => (g.1 y).preimage h.gcont, g.2.1, fun W hW => g.2.2 W fun g y hy => by
    obtain ⟨g, rfl⟩ := gm_surj (c := c) g; exact hW g y hy⟩
theorem IsNormPreservingLocalIso.sc (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} (g : SC ρ) : SC (pull c ρ) :=
  ⟨g.1, h.good g.2.1, fun a b y => Submodule.span_mono (by
    rintro _ ⟨u, hu, y, rfl⟩
    obtain ⟨u, rfl⟩ := gm_surj (c := c) u
    refine ⟨u, mem_unipotentRadicalGL.2 fun i j l => c.injective ((mem_unipotentRadicalGL.1 hu i j l).trans ?_), y, rfl⟩
    simp [one_apply, apply_ite c]) (g.2.2 a b y)⟩
theorem inQ_map_localIso {β : Blocks n} {l} {p : GLv (Fin n) v} (e : β.HasLeviComponent l p) : β.HasLeviComponent (fun i => gm c (l i)) (gm c p) :=
  ⟨fun a b k => (congrArg c (e.1 a b k)).trans (map_zero c), fun i a b => congrArg c (e.2 i a b)⟩
theorem IsNormPreservingLocalIso.ind (h : IsNormPreservingLocalIso c) {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) w)} {z f} (hf : f ∈ ParabolicInducedSpace β π z) :
    f ∘ gm c ∈ ParabolicInducedSpace β (fun i => pull c (π i)) z := mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq (mem_of_superset
      (h.gcont.continuousAt.preimage_mem_nhds ((mem_I.1 hf).1.mem_nhds (by rw [map_one]; exact rightTranslate_one₃ _)))
      fun g e => funext fun u => by simpa [rt] using congrFun e (gm c u)), fun l p g e => by
    simp only [Function.comp, map_mul]
    rw [(mem_I.1 hf).2 _ _ _ (inQ_map_localIso e)]
    simp only [act, h.norm_det_map₂]; rfl⟩
theorem IsNormPreservingLocalIso.quo (h : IsNormPreservingLocalIso c) {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) w)} {z ρ} :
    Quo (ParabolicInducedSpace β π z) ρ → Quo (ParabolicInducedSpace β (fun i => pull c (π i)) z) (pull c ρ) := fun ⟨T, a, b⟩ => by
  have k : ∀ f ∈ ParabolicInducedSpace β (fun i => pull c (π i)) z, f ∘ gm c.symm ∈ ParabolicInducedSpace β π z := fun f hf => by
    have := mem_I.1 (h.symm.ind hf)
    refine mem_I.2 ⟨this.1, fun l p g e => (this.2 l p g e).trans ?_⟩
    refine congrArg (fun A => (_ • PiTensorProduct.map A) _) (funext fun i => congrArg (π i).π (gm_gm _))
  refine ⟨T ∘ₗ LinearMap.funLeft ℂ _ (gm c.symm), eq_top_iff.2 fun y _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := a.ge (Submodule.mem_top (x := y))
    exact ⟨_, h.ind hf, congrArg T (funext fun g => congrArg f (gm_gm g))⟩
  · refine Eq.trans (congrArg T (funext fun u => congrArg f ?_)) (b (gm c g) _ (k f hf))
    rw [map_mul]; exact congrArg _ (gm_gm (c := c.symm) g).symm
theorem IsNormPreservingLocalIso.seg (h : IsNormPreservingLocalIso c) {σ : Rp (GLv (Fin m) w)} {k} {Δ : Rp (GLv (Fin n) w)} :
    IsSeg σ k Δ → IsSeg (pull c σ) k (pull c Δ) := fun ⟨a, b, β, _, d, e, q⟩ =>
  ⟨h.sc a, h.good b, β, _, d, fun i => (e i).imp fun _ e => by rw [e]; rfl, h.quo q⟩
theorem exists_iso_character_twist_of_gl_one {ρ : Rp (GLv (Fin 1) v)} (g : ρ.Good) : ∃ χ : (Fv K v)ˣ →* ℂˣ, Continuous χ ∧
    IsIsomorphicRep (twC (triv _) (χ.comp GeneralLinearGroup.det)) ρ := by
  choose a ha using ex_cc g
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  have inj := smul_left_injective ℂ y0
  let χ : (Fv K v)ˣ →* ℂ := ⟨⟨a, inj (by simpa using (LinearMap.congr_fun (ha 1) y).symm)⟩, fun p q => inj (by
    have := LinearMap.congr_fun (ha (p * q)) y
    rw [map_mul, map_mul, ha p, ha q] at this
    simpa [smul_smul, mul_comm] using this.symm)⟩
  have e : ∀ k : GLv (Fin 1) v, ρ.π k = a k.det • 1 := fun k => by
    rw [← ha]; congr 1
    exact Units.ext (Matrix.ext fun i j => by simp [GeneralLinearGroup.scalar, Subsingleton.elim i 0, Subsingleton.elim j 0])
  have := (Red.line g y0 (c := fun k => a k.det) fun k => by simp [e]).1
  refine ⟨χ.toHomUnits, continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr ?_),
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ y) ⟨inj, this⟩, fun k (c : ℂ) => ?_⟩
  · have : Continuous (GeneralLinearGroup.scalar (Fin 1) : (Fv K v)ˣ → GLv (Fin 1) v) :=
      Continuous.units_map _ (continuous_matrix fun i j => by
        simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using continuous_id')
    filter_upwards [(this.tendsto' 1 1 (map_one _)).eventually (LocalHarmonicAnalysis.Jac.smooth_iff.1 g.1 y)] with z hz
    exact Units.ext (inj (by rw [ha] at hz; simpa [χ] using hz.symm))
  · show (a k.det * c) • y = ρ.π k (c • y)
    rw [e]; simp [smul_smul, mul_comm]
end
variable {x y : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
section
variable {r : RecFun x} (R : IsRec' x r)
include R
theorem r_iso {ρ ρ' : Rp (GLv ι x.v)} (h : ρ.Good) (e : IsIsomorphicRep ρ ρ') : r ι ρ = r ι ρ' :=
  R.iso ι ι (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y => by
    have : rx (.refl ι) g = g := Units.ext rfl
    rw [reidx_pi, this]; exact he g y⟩)
theorem correspondence_reidx (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : ρ.Good) : r ι' (reidx e ρ) = r ι ρ :=
  (R.iso ι ι' e ρ _ h RIso.refl).symm
theorem r_fin {ρ : Rp (GLv ι x.v)} (h : ρ.Good) : r _ (reindexToFin ρ) = r ι ρ := correspondence_reidx R _ h
theorem seg_rec {σ : Rp (GLv (Fin m) x.v)} {k} {Δ : Rp (GLv (Fin n) x.v)} {a t} (h : IsSeg σ k Δ)
    (e : r _ σ = {((a, 0), t)}) : r _ Δ = {((a, k), t)} := by
  obtain ⟨s, g, β, π, d, f, q⟩ := h
  obtain ⟨b, -⟩ := β.surj ⟨0, by omega⟩
  rw [R.seg n β π a t Δ b.pos (fun i => by
    obtain ⟨f, hf⟩ := f i; rw [hf]; exact ⟨good_reidx _ s.2.1, (correspondence_reidx R _ s.2.1).trans e⟩) g q, d]; rfl
theorem sc_rec {σ : Rp (GLv (Fin m) x.v)} (h : SC σ) : ∃ a t, r _ σ = {((a, 0), t)} :=
  (R.sc _ σ ⟨⟨0, h.1⟩⟩ h.2.1).1 h.2.2
variable (H : (locOf x).Laws)
include H
theorem sc_of {σ : Rp (GLv (Fin m) x.v)} (g : σ.Good) {a t} (e : r _ σ = {((a, 0), t)}) : SC σ := by
  have : 0 < m := by simpa [← Fintype.card_fin m ▸ R.dim _ σ g, e, parameterDim] using H.dim_pos _
  exact ⟨this, g, (R.sc _ σ ⟨⟨0, this⟩⟩ g).2 ⟨a, t, e⟩⟩
theorem seg_ex {Δ : Rp (GLv (Fin n) x.v)} (g : Δ.Good) {a k t} (e : r _ Δ = {((a, k), t)}) :
    ∃ (m : ℕ) (σ : Rp (GLv (Fin m) x.v)), IsSeg σ k Δ ∧ r _ σ = {((a, 0), t)} := by
  obtain ⟨β, u, e1, c, -⟩ := AutomorphicComparison.exists_blocks (n := n) (Multiset.replicate (k + 1) ()) (fun _ => (locOf x).dim (a, 0))
    (fun _ => 0) (fun _ _ => H.dim_pos _) (by
      rw [← Fintype.card_fin n, ← R.dim _ Δ g, e]; simp [parameterDim, locOf]; ring)
  have hr : β.r = k + 1 := by simpa using (congrArg Multiset.card e1).symm
  obtain ⟨σ, gσ, hσ⟩ := R.surj (Fin ((locOf x).dim (a, 0))) {((a, 0), t)} (by simp [parameterDim])
  let f := fun i => Fintype.equivFinOfCardEq (c i)
  obtain ⟨ρ, gρ, q⟩ := ex_quo (π := fun i => reidx (f i) σ) (z := fun i => -rhoB β.r i) fun i => good_reidx _ gσ
  have k1 : ∀ ρ, Rp.Good ρ → Quo _ ρ → IsSeg σ k ρ := fun ρ g q => ⟨sc_of R H gσ hσ, g, β, _, hr, fun i => ⟨f i, rfl⟩, q⟩
  exact ⟨_, σ, k1 _ g (quo_iso q (R.inj _ _ _ gρ g ((seg_rec R (k1 _ gρ q) hσ).trans e.symm))), hσ⟩
theorem std {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) : ∃ (β : Blocks n) (a : Fin β.r → IrrF x × ℝ)
    (π : ∀ i, Rp (GLv (β.B i) x.v)), r _ ρ = ∑ i, {a i} ∧ (∀ i, (π i).Good ∧ r _ (π i) = {a i}) ∧
      (Antitone fun i => (a i).2) ∧ Quo (ParabolicInducedSpace β π 0) ρ := by
  obtain ⟨β, a, e, c, m⟩ := AutomorphicComparison.exists_blocks (r _ ρ) (fun a => (locOf x).dim a.1) Prod.snd (fun _ _ => H.dim_pos _)
    ((R.dim _ ρ h).trans (Fintype.card_fin n))
  choose π g using fun i => R.surj (β.B i) {a i} (by simp [parameterDim, c])
  obtain ⟨ρ', g', q⟩ := ex_quo (z := 0) fun i => (g i).1
  exact ⟨β, a, π, e, g, m, quo_iso q (R.inj _ _ _ g' h (by rw [R.lang _ β π a ρ' g (noPrec m) g' q, e]))⟩
end
variable (C : CFT) (D : DeligneEpsilonExistsUnique₂) (He : HenniartLocalConverseTheorem) {r : RecFun x} {r' : RecFun y} (R : IsRec' x r) (R' : IsRec' y r')
  (H' : (locOf y).Laws) {s σ F} (t : A.Tp x y s σ F)
include C D He R R' H' t
theorem tr_sc (n : ℕ) : ∀ ρ : Rp (GLv (Fin n) y.v), SC ρ → r' _ ρ = resP x y s (r _ (pull F ρ)) := by
  induction n using Nat.strong_induction_on with | h n ih =>
  intro ρ h
  have p := tp t
  rcases (Nat.succ_le_of_lt h.1).eq_or_lt with rfl | hn
  · obtain ⟨χ, a, e, he⟩ := exists_iso_character_twist_of_gl_one h.2.1
    have a' : Continuous (χ.comp (A.un F.toRingHom)) := a.comp (Continuous.units_map _ p.cont)
    have i : IsIsomorphicRep (twC (triv _) ((χ.comp (A.un F.toRingHom)).comp GeneralLinearGroup.det)) (pull F ρ) := ⟨e, fun g z =>
      Eq.trans (congrArg (fun u => e ((χ u : ℂ) • z)) (Units.ext (gm_det g).symm)) (he (gm F g) z)⟩
    rw [r_iso R' h.2.1 (RIso.symm ⟨e, he⟩), R'.gl1 χ a, r_iso R (p.good h.2.1) (RIso.symm i),
      R.gl1 _ a', parameterOfQuasicharacter, parameterOfQuasicharacter, transport_param_of_character t (((WeilDeligneTheory.rec' C weil).ch1 _ _).2 ⟨_, a', rfl⟩), transport_reciprocity_character t C]
  obtain ⟨a, u, e⟩ := sc_rec R (p.sc h)
  obtain ⟨ρ', g', e'⟩ := R'.surj (Fin n) (resP x y s (r _ (pull F ρ))) (Nat.cast_injective (R := ℂ) (by
    rw [Z_dim weil, transport_parameter_function t, ← R.dim _ _ (p.good h.2.1), Z_dim weil]; simp [cj]))
  have s' : SC ρ' := sc_of R' H' g' (by rw [e', e, tP t]; rfl)
  have gp := (psi'.std y).2
  rw [← e']
  refine r_iso R' h.2.1 (He y n ρ ρ' _ hn h s' gp fun m τ l k P Pd ε P' Pd' ε' a b => funext fun z => ?_)
  rw [R'.pairE _ _ _ _ _ _ _ _ s' k gp b, e', ih m l τ k, ← transport_tensor_param t, transport_epsilon_param C D t gp]
  exact R.pairE _ _ _ _ _ _ _ _ (p.sc h) (p.sc k) (transport_goodPsi t gp) (p.le a) z
theorem tr_seg (ρ : Rp (GLv ι y.v)) (g : ρ.Good) {a} (e : r' _ ρ = {a}) : ∃ b, r _ (pull F ρ) = {b} ∧ t1 t b = a := by
  obtain ⟨⟨a, k⟩, u⟩ := a
  obtain ⟨m, τ, h, e1⟩ := seg_ex R' H' (good_reidx _ g) ((r_fin R' g).trans e)
  obtain ⟨b, u', e2⟩ := sc_rec R ((tp t).sc h.1)
  have := tr_sc C D He R R' H' t _ τ h.1
  rw [e1, e2, tP t, Multiset.map_singleton, Multiset.singleton_inj, Prod.ext_iff, Prod.ext_iff] at this
  exact ⟨_, (r_fin R ((tp t).good g)).symm.trans (seg_rec R ((tp t).seg h) e2),
    Prod.ext (Prod.ext this.1.1.symm rfl) this.2.symm⟩
theorem tr_all (ρ : Rp (GLv ι y.v)) (g : ρ.Good) : r' _ ρ = resP x y s (r _ (pull F ρ)) := by
  obtain ⟨β, a, π, e, h, m, q⟩ := std R' H' (ρ := reindexToFin ρ) (good_reidx _ g)
  choose b b1 b2 using fun i => tr_seg C D He R R' H' t _ (h i).1 (h i).2
  have := R.lang _ β _ b _ (fun i => ⟨(tp t).good (h i).1, b1 i⟩) (noPrec (by simpa only [← b2, t1] using m))
    ((tp t).good (good_reidx _ g)) ((tp t).quo q)
  rw [← r_fin R' g, e, ← r_fin R ((tp t).good g), show r _ (reindexToFin (pull F ρ)) = _ from this, tP t, AutomorphicComparison.sum_sing,
    AutomorphicComparison.sum_sing, Multiset.map_map]
  simp only [← b2]; rfl
omit C D He R R' H' t in
theorem exists_transport_of_compatible {c : x.K ≃+* y.K} (h : y.P = s • x.P) (hc : Continuous c)
    (h1 : ∀ a : x.k, ∃ b : y.k, (b : CharactersWithLocalConditions.Qb) = s a ∧ c (algebraMap x.k x.K a) = algebraMap y.k y.K b)
    (h2 : ∀ b : y.k, ∃ a : x.k, (b : CharactersWithLocalConditions.Qb) = s a) : ∃ σ, A.Tp x y s σ c := by
  choose b b1 b2 using h1
  let f : x.k →+* y.k := RingHom.codRestrict ((s : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap x.k CharactersWithLocalConditions.Qb)) y.k fun a =>
    (b1 a : _ = _) ▸ (b a).2
  exact ⟨.ofBijective f ⟨f.injective, fun z => (h2 z).imp fun a e => Subtype.ext e.symm⟩, fun _ => rfl, h, hc,
    fun a => (b2 a).trans (congrArg _ (Subtype.ext (b1 a)))⟩
end AutomorphicRepresentationsGL.Ld
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open scoped TensorProduct Pointwise
open SymplecticTransfer hiding IndS dualP
open PiTensorProduct Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle}
def SegmentPairLFactorFormula : Prop := ∀ (x : Pt) (n n' m m' : ℕ) (σ : Rp (GLv (Fin m) x.v)) (σ' : Rp (GLv (Fin m') x.v)) k k'
  (Δ : Rp (GLv (Fin n) x.v)) (Δ' : Rp (GLv (Fin n') x.v)) ψ P Q, GoodPsi x ψ → IsSeg σ k Δ → IsSeg σ' k' Δ' →
  LF Δ Δ' ψ P → LF σ σ' ψ Q →
  ∀ s, evq x.v P s = ∏ i ∈ Finset.range (min k k' + 1), evq x.v Q (s + ((k + k' : ℂ) / 2 - i))
theorem goodPsi_inv (g : GoodPsi x ψ) : GoodPsi x ψ⁻¹ :=
  ⟨(g.1.comp continuous_neg).congr fun a => (AddChar.inv_apply ψ a).symm, mt inv_eq_one.1 g.2⟩
theorem gen_iso {ρ ρ' : Rp (GLv (Fin n) x.v)} : IsIsomorphicRep ρ ρ' → Generic ρ ψ → Generic ρ' ψ := fun ⟨e, he⟩ h =>
  let ⟨Λ, a, b⟩ := gen_iff.1 h
  gen_iff.2 ⟨Λ ∘ₗ e.symm.toLinearMap, fun z => a (LinearMap.ext fun y => by simpa using LinearMap.congr_fun z (e y)),
    fun u hu y => by obtain ⟨y, rfl⟩ := e.surjective y; simp [← he, b u hu y]⟩
theorem tenP_sum_left₂ {α : Type} [Fintype α] (f : α → Par x) (φ) : tenP (∑ i, f i) φ = ∑ i, tenP (f i) φ :=
  map_sum (⟨⟨fun a => tenP a φ, zero_tensorParameter φ⟩, fun a b => add_tensorParameter a b φ⟩ : Par x →+ Par x) f Finset.univ
theorem L_seg (a b : BoundedIrreducibleWeilCharacter x.k x.P) (k k' : ℕ) (t t' : ℝ) (s : ℂ) :
    ParameterLFactorInv (tenP (l := locOf x) {((a, k), t)} {((b, k'), t')}) s = ∏ i ∈ Finset.range (min k k' + 1),
      ParameterLFactorInv (tenP (l := locOf x) {((a, 0), t)} {((b, 0), t')}) (s + ((k + k' : ℂ) / 2 - i)) := by
  simp only [tenP, ParameterLFactorInv, Multiset.singleton_bind, locOf, Multiset.map_bind, Multiset.map_map, Multiset.prod_bind,
    Function.comp]
  rw [← Multiset.prod_map_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => ?_)
  refine Finset.prod_congr (s₁ := Finset.range (min k k' + 1)) rfl fun i hi => ?_
  have : 2 * i ≤ k + k' := by have := Finset.mem_range.1 hi; omega
  simp only [min_self, zero_add, Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_zero, mul_one]
  split_ifs
  · congr 4; push_cast [this]; ring
  · rfl
theorem det_bdd {H : Type} [Group H] {ρ : H →* Mat n ℂ} (h : Bdd ρ) (g) : ‖(ρ g).det‖ = 1 := by
  obtain ⟨C, h⟩ := h
  have b : ∀ g, ‖(ρ g).det‖ ≤ 1 := fun g => le_of_not_gt fun l => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((Fintype.card (Fin n)).factorial • C ^ Fintype.card (Fin n)) l
    have := Matrix.det_le (abv := (NormedField.toAbsoluteValue ℂ)) (h (g ^ k))
    rw [map_pow, det_pow, map_pow] at this
    exact this.not_gt hk
  have : ‖(ρ g).det‖ * ‖(ρ g⁻¹).det‖ = 1 := by rw [← norm_mul, ← det_mul, ← map_mul]; simp
  nlinarith [b g, b g⁻¹, norm_nonneg (ρ g).det, norm_nonneg (ρ g⁻¹).det]
variable {r : RecFun x} (R : IsRec' x r) (W : WeilGroupTheorems)
include R W
theorem r_tw {ρ : Rp (GLv ι x.v)} (h : ρ.Good) (z) : r ι (ρ.tw z) = twP z (r ι ρ) := by
  rw [tw_eq, R.tw ι ρ _ h (E.continuous_normQuasicharacter z), ← tenP_normCharacter_eq_twist, parameterOfQuasicharacter, ← one_mul (E.om x z), E.character_mul_normQuasicharacter W.rc, chQ_one_eq_triv, mul_comm]
theorem expo {σ : Rp (GLv (Fin n) x.v)} (g : σ.Good) {a t} (e : r _ σ = {((a, 0), t)}) : HasCentralExponent₄ σ t := fun ω c z => by
  obtain ⟨w, rfl⟩ := W.rc.surj x z
  obtain ⟨d, ρ, s, -, b, hρ⟩ := a.2
  have hd : n = d := by
    have := (IsSmoothCharacterBounded.one (b := False) ⟨ρ, s, False.elim, hρ⟩)
    simpa [e, parameterDim, locOf, this] using (R.dim _ σ g).symm
  rw [← R.cc _ σ ω d _ g c (s.tw weil t) (by simp [e, character_twist_weilNormHom, chP, seg, hρ]) w, twistRep_apply₅, det_smul, norm_mul,
    det_bdd b, norm_pow, SymplecticTransfer.norm_of_val _ (W.rc.val x w), q_eq, show weilNormHom weil x t w = nrm x.k x.P t w from rfl,
    norm_nrm weil, mul_one, ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), hd]
  simp only [Fintype.card_fin, Complex.ofReal_re]; congr 1; ring
theorem pos1 {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {a} (e : r _ ρ = {a}) : 0 < Fintype.card ι := by
  simpa [← R.dim _ ρ g, e, parameterDim] using (W.laws x).dim_pos _
theorem exists_segment_of_param₂ {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {a : Fin β.r → IrrF x × ℝ}
    (h : ∀ i, (π i).Good ∧ r _ (π i) = {a i}) (i) :
    ∃ (m : ℕ) (σ : Rp (GLv (Fin m) x.v)), IsSeg σ (a i).1.2 (reindexToFin (π i)) ∧ r _ σ = {(((a i).1.1, 0), (a i).2)} :=
  seg_ex R (W.laws x) (good_reidx _ (h i).1) ((r_fin R (h i).1).trans (h i).2)
theorem th_sc {σ : Rp (GLv (Fin n) x.v)} (h : SC σ) : r _ (du σ) = dualP (r _ σ) :=
  (correspondence_reidx R _ (good_dual₂ h.2.1)).symm.trans (R.dual _ _ (th σ) h.2.1 (good_reidx _ (good_dual₂ h.2.1))
    (sc_unit h (W.psi.std x).2.1 (W.psi.std x).2.2).2)
theorem th_seg {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {a} (e : r _ ρ = {a}) : r _ (du ρ) = {((locOf x).dual a.1, -a.2)} := by
  obtain ⟨⟨a, k⟩, t⟩ := a
  obtain ⟨m, σ, ⟨s, g', β, π, d, f, q⟩, e1⟩ := seg_ex R (W.laws x) (good_reidx _ g) ((r_fin R g).trans e)
  choose f hf using f
  obtain rfl := funext hf
  rw [← induced_twist_zero_eq] at q
  have q := quo_th q
  have : rπ (fun i => (reidx (f i) σ).tw (-rhoB β.r i)) = fun k => (rπ (fun i => reidx (f i) σ) k).tw (-rhoB β.r k) :=
    funext fun k => by
      have : - -rhoB β.r (Fin.revPerm.symm k) = -rhoB β.r k := by
        have : k.1 + 1 ≤ β.r := k.2
        simp only [rhoB, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
        rw [Nat.cast_sub this]; push_cast; ring
      rw [rπ, du_tw_eq_tw_neg, this]
      exact congrArg (Rp.mk _) (MonoidHom.ext fun g => congrArg
        (fun u => (‖u‖ : ℂ) ^ (-rhoB β.r k) • (rπ (fun i => reidx (f i) σ) k).π g) (det_reindexGL₂ _ g))
  rw [this, induced_twist_zero_eq] at q
  have := R.seg _ (rv β) _ ((locOf x).dual (a, 0)).1 (-t) _ (pos1 R W g e) (fun i => ⟨good_reidx _ (good_dual₂
    (good_reidx _ s.2.1)), (correspondence_reidx R _ (good_dual₂ (good_reidx _ s.2.1))).trans ((correspondence_reidx R _ (good_dual₂ s.2.1)).trans
      (by rw [th_sc R W s, e1]; rfl))⟩) (good_reidx _ (good_dual₂ g')) q
  rw [show (rv β).r = _ from d] at this
  exact (r_fin R (good_dual₂ g)).symm.trans ((correspondence_reidx R _ (good_dual₂ g')).symm.trans this)
theorem r_th {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) : r _ (th ρ) = dualP (r _ ρ) := by
  obtain ⟨β, a, π, e, g, m, q⟩ := std R (W.laws x) h
  rw [R.lang _ (rv β) (rπ π) (fun k => ((locOf x).dual (a k.rev).1, -(a k.rev).2)) (th ρ)
    (fun k => ⟨good_reidx _ (good_dual₂ (g _).1), (correspondence_reidx R _ (good_dual₂ (g _).1)).trans (th_seg R W (g _).1 (g _).2)⟩)
    (noPrec fun i j hij => neg_le_neg (m (Fin.rev_le_rev.2 hij))) (good_reidx _ (good_dual₂ h)) (quo_th q), e]
  refine (Equiv.sum_comp Fin.revPerm fun k => ({((locOf x).dual (a k).1, -(a k).2)} : Par x)).trans ?_
  rw [AutomorphicComparison.sum_sing, AutomorphicComparison.sum_sing, SymmetricPowerDeduction.Loc.dualP, Multiset.map_map]; rfl
variable (Z : SegmentProductWhittakerType) (gp : GoodPsi x ψ)
include Z gp
theorem generic_of_parameter_eq_singleton {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {a} (e : r _ ρ = {a}) : Generic ρ ψ := by
  have h : 0 < n := by simpa using pos1 R W g e
  obtain ⟨Λ, b, c, -⟩ := Z x n (β1 h) (fun i => reidx (e1 h i) ρ) ψ gp fun i =>
    let ⟨m, σ, s, _⟩ := exists_segment_of_param₂ R W (a := fun _ => a) (fun i => ⟨good_reidx _ g, (correspondence_reidx R _ g).trans e⟩) i; ⟨m, σ, _, s⟩
  exact gen_iso (one_iso h g) (gen_iff.2 ⟨Λ, b, c⟩)
theorem eqv {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {a : Fin β.r → IrrF x × ℝ}
    (h : ∀ i, (π i).Good ∧ r _ (π i) = {a i})
    {ρ} (g : Rp.Good ρ) (q : Quo (ParabolicInducedSpace β π 0) ρ) (w : Generic ρ ψ) : Eqv ψ (parabolicProduct β π) ρ :=
  have s : AreSegments β π := fun i => let ⟨m, σ, s, _⟩ := exists_segment_of_param₂ R W h i; ⟨m, σ, _, s⟩
  ⟨whittakerModel_induced_eq_of_quotient q w (Z x n β π ψ gp s), whittakerModel_induced_eq_of_quotient q (gen_inv' w) (Z x n β π _ (goodPsi_inv gp) s), sgn_quo (fun i => (h i).1) g q⟩
variable (J : JPSSRankinSelbergLocalFactors)
include J
theorem ex1 {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} (g : ρ.Good) (g' : ρ'.Good) {a b}
    (e : r _ ρ = {a}) (e' : r _ ρ' = {b}) : ∃ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε :=
  J x n m ρ ρ' ψ (by simpa using pos1 R W g e) (by simpa using pos1 R W g' e') g g' gp (generic_of_parameter_eq_singleton R W Z gp g e)
    (generic_of_parameter_eq_singleton R W Z gp g' e')
theorem L_all (J8 : SegmentPairLFactorFormula) (J9 : RankinSelbergLFactorOfInduced) {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} (hn : 0 < n) (hm : 0 < m)
    (g : ρ.Good) (g' : ρ'.Good) (w : Generic ρ ψ) (w' : Generic ρ' ψ) {P} (h : LF ρ ρ' ψ P) (s) :
    evq x.v P s = ParameterLFactorInv (tenP (r _ ρ) (r _ ρ')) s := by
  obtain ⟨β, a, π, e, k, o, q⟩ := std R (W.laws x) g
  obtain ⟨β', a', π', e', k', o', q'⟩ := std R (W.laws x) g'
  choose d σ s1 s2 using exists_segment_of_param₂ R W k
  choose d' σ' s1' s2' using exists_segment_of_param₂ R W k'
  choose Q Qd η hQ using fun i j => ex1 R W Z gp J (s1 i).2.1 (s1' j).2.1 ((r_fin R (k i).1).trans (k i).2)
    ((r_fin R (k' j).1).trans (k' j).2)
  rw [J9 x n m β β' π π' ψ P Q hn hm gp ⟨_, o, fun i => ⟨_, _, _, s1 i, expo R W (s1 i).1.2.1 (s2 i)⟩⟩
    ⟨_, o', fun i => ⟨_, _, _, s1' i, expo R W (s1' i).1.2.1 (s2' i)⟩⟩
    (((eqv R W Z gp k g q w).le (eqv R W Z gp k' g' q' w')).2 h) fun i j => (lFactor_and_dual_lFactor_of_le (hQ i j)).1, e, e', tenP_sum_left₂]
  simp only [tensorParameter_sum, parameterLFactorInv_sum₂, evq, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨P0, _, _, h0⟩ := ex1 R W Z gp J (s1 i).1.2.1 (s1' j).1.2.1 (s2 i) (s2' j)
  refine (J8 x _ _ _ _ _ _ _ _ _ _ ψ _ P0 gp (s1 i) (s1' j) (lFactor_and_dual_lFactor_of_le (hQ i j)).1 (lFactor_and_dual_lFactor_of_le h0).1 s).trans
    (Eq.trans (Finset.prod_congr rfl fun u _ => ?_) (L_seg ..).symm)
  rw [R.pairL _ _ _ _ _ _ (s1 i).1 (s1' j).1 gp (lFactor_and_dual_lFactor_of_le h0).1, s2, s2']
theorem L_two (J8 : SegmentPairLFactorFormula) (J9 : RankinSelbergLFactorOfInduced) {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} (hn : 0 < n) (hm : 0 < m)
    (g : ρ.Good) (g' : ρ'.Good) (w : Generic ρ ψ) (w' : Generic ρ' ψ) {P Pd ε} (h : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) :
    evq x.v P = ParameterLFactorInv (tenP (r _ ρ) (r _ ρ')) ∧ evq x.v Pd = ParameterLFactorInv (dualP (tenP (r _ ρ) (r _ ρ'))) :=
  ⟨funext (L_all R W Z gp J J8 J9 hn hm g g' w w' (lFactor_and_dual_lFactor_of_le h).1), funext fun s => by
    rw [(W.laws x).dual_tensorParameter, ← r_th R W g, ← r_th R W g']
    exact L_all R W Z (goodPsi_inv gp) J J8 J9 hn hm (good_reidx _ (good_dual₂ g)) (good_reidx _ (good_dual₂ g')) (gen_th w)
      (gen_th w') (lFactor_and_dual_lFactor_of_le h).2 s⟩
end AutomorphicRepresentationsGL.Ld
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open scoped TensorProduct Pointwise
open SymplecticTransfer hiding IndS dualP
open PiTensorProduct Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle}
section
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {χ : AddChar (Fv K v) Circle}
def sh (v : Pl K) (c : ℂ) (P : Polynomial ℂ) : Polynomial ℂ := P.comp (.C ((qv v : ℂ) ^ (-c)) * .X)
theorem q0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ v).ne'
theorem evalQPowNeg_shift (c P s) : evq v (sh v c P) s = evq v P (s + c) := by
  simp [evq, sh, Polynomial.eval_comp, Complex.cpow_add _ _ (q0 (v := v))]
theorem quot_sh (c) {P Ψ e} : Quot v P Ψ e → Quot v (sh v c P) (fun s => Ψ (s + c)) fun s => e (s + c) :=
  fun ⟨⟨Q, N, h⟩, x, k⟩ => ⟨⟨.C (((qv v : ℂ) ^ c) ^ N)⁻¹ * Q.comp (.C ((qv v : ℂ) ^ c) * .X), N, fun s => by
    have := h (s + c)
    have e : (qv v : ℂ) ^ c ≠ 0 := fun e => q0 ((Complex.cpow_eq_zero_iff _ _).1 e).1
    rw [Complex.cpow_add _ _ q0] at this
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    rw [mul_comm (_ ^ c), ← this, mul_pow]; field_simp⟩, x - c.re, fun s hs =>
    (k (s + c) (by simp; linarith)).trans (congrArg _ (evalQPowNeg_shift c P s).symm)⟩
theorem lFactorGenerator_shift (c) {I J : Set (ℂ → ℂ)} {P} (e : J = (fun Ψ s => Ψ (s + c)) '' I) (h : GeneratesLFactorIdeal v I P) :
    GeneratesLFactorIdeal v J (sh v c P) := by
  subst e
  obtain ⟨a, b, Ψ, d, e⟩ := h
  refine ⟨by simpa [sh, Polynomial.eval_comp] using a, ?_, _, ?_, quot_sh c e⟩
  · rintro _ ⟨Ψ, h, rfl⟩
    exact let ⟨_, h⟩ := b Ψ h; ⟨_, quot_sh c h⟩
  · exact (Submodule.map_span (LinearMap.funLeft ℂ ℂ (· + c)) I).le ⟨Ψ, d, rfl⟩
def tf (a : ℂ) (W : GLv (Fin n) v → ℂ) (g : GLv (Fin n) v) : ℂ := (‖g.val.det‖ : ℂ) ^ a * W g
theorem whittakerModel_twist (ρ : Rp (GLv (Fin n) v)) (a) : Wh (ρ.tw a) χ = tf a '' Wh ρ χ := by
  have k : ∀ Λ : ρ.Y →ₗ[ℂ] ℂ, WhF (ρ.tw a) χ Λ ↔ WhF ρ χ Λ := fun Λ => forall₂_congr fun u hu => by
    rw [show (ρ.tw a).π u = ρ.π u from show (‖u.val.det‖ : ℂ) ^ a • ρ.π u = _ by simp [hu.det]]; rfl
  have l : ∀ (Λ : ρ.Y →ₗ[ℂ] ℂ) y, (tf a fun g => Λ (ρ.π g y)) = fun g => Λ ((ρ.tw a).π g y) :=
    fun Λ y => funext fun g => (map_smul Λ _ _).symm
  ext W
  exact ⟨fun ⟨Λ, a, y, e⟩ => ⟨_, ⟨Λ, (k Λ).1 a, y, rfl⟩, (l Λ y).trans e.symm⟩,
    fun ⟨_, ⟨Λ, a, y, rfl⟩, e⟩ => ⟨Λ, (k Λ).2 a, y, e.symm.trans (l Λ y)⟩⟩
theorem blk_det (hm : m < n) (h : GLv (Fin m) v) (x : Fin 0 → Fin m → Fv K v) : (blk n h x).val.det = h.val.det := by
  rw [blk, tv (blk_unit hm h x)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm.le
  rw [← det_submatrix_equiv_self finSumFinEquiv, ← mul_one h.val.det, ← det_one (n := Fin k), ← det_fromBlocks_zero₂₁ _ 0]
  congr 1
  ext (a | a) (b | b) <;> simp [one_apply, Fin.ext_iff]
  rw [if_neg (by have := a.2; omega)]; rfl
theorem rankinSelbergIntegral_lt_twist (hm : m < n) (a b) (W : GLv (Fin n) v → ℂ) (W' : GLv (Fin m) v → ℂ) :
    PsiJ χ 0 (tf a W) (tf b W') = fun s => PsiJ χ 0 W W' (s + (a + b)) := funext fun s =>
  congrArg intN (funext fun h => by
    simp only [tf, blk_det hm, integral_const_mul]
    rw [show s + (a + b) - ((n : ℂ) - m) / 2 = a + b + (s - ((n : ℂ) - m) / 2) by ring, Complex.cpow_add _ _ (norm_det_ne_zero h),
      Complex.cpow_add _ _ (norm_det_ne_zero h)]; ring)
theorem rankinSelbergIntegral_eq_twist (a b) (W W' : GLv (Fin n) v → ℂ) (Φ) :
    PsiE (tf a W) (tf b W') Φ = fun s => PsiE W W' Φ (s + (a + b)) := funext fun s =>
  congrArg intN (funext fun h => by simp only [tf, Complex.cpow_add _ _ (norm_det_ne_zero h)]; ring)
theorem lFactor_twist {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {P} (a b) :
    LF ρ ρ' χ P → LF (ρ.tw a) (ρ'.tw b) χ (sh v (a + b) P) := by
  rintro (⟨h, k⟩ | ⟨h, k⟩ | ⟨rfl, k⟩)
  · refine .inl ⟨h, lFactorGenerator_shift _ (Set.ext fun Ψ => ?_) k⟩
    simp only [whittakerModel_twist, Set.exists_mem_image, rankinSelbergIntegral_lt_twist h, Set.mem_setOf_eq]
    exact ⟨fun ⟨W, a, W', b, e⟩ => ⟨_, ⟨W, a, W', b, rfl⟩, e.symm⟩, fun ⟨_, ⟨W, a, W', b, rfl⟩, e⟩ => ⟨W, a, W', b, e.symm⟩⟩
  · refine .inr (.inl ⟨h, lFactorGenerator_shift _ (Set.ext fun Ψ => ?_) k⟩)
    simp only [whittakerModel_twist, Set.exists_mem_image, rankinSelbergIntegral_lt_twist h, Set.mem_setOf_eq, add_comm b]
    exact ⟨fun ⟨W, a, W', b, e⟩ => ⟨_, ⟨W, a, W', b, rfl⟩, e.symm⟩, fun ⟨_, ⟨W, a, W', b, rfl⟩, e⟩ => ⟨W, a, W', b, e.symm⟩⟩
  · refine .inr (.inr ⟨rfl, lFactorGenerator_shift _ (Set.ext fun Ψ => ?_) k⟩)
    simp only [whittakerModel_twist, Set.exists_mem_image, rankinSelbergIntegral_eq_twist, Set.mem_setOf_eq]
    exact ⟨fun ⟨W, a, W', b, Φ, c, e⟩ => ⟨_, ⟨W, a, W', b, Φ, c, rfl⟩, e.symm⟩,
      fun ⟨_, ⟨W, a, W', b, Φ, c, rfl⟩, e⟩ => ⟨W, a, W', b, Φ, c, e.symm⟩⟩
theorem whittakerModel_subset_of_iso₂ {ρ ρ' : Rp (GLv (Fin n) v)} : IsIsomorphicRep ρ ρ' → Wh ρ' χ ⊆ Wh ρ χ := by
  rintro ⟨e, he⟩ _ ⟨Λ, a, y, rfl⟩
  exact ⟨Λ ∘ₗ e.toLinearMap, fun u hu y => by simp [he, a u hu], e.symm y, funext fun g => by simp [he]⟩
theorem eqv_iso {ρ ρ' : Rp (GLv (Fin n) v)} (g : ρ.Good) (g' : ρ'.Good) (h : IsIsomorphicRep ρ ρ') : Eqv χ ρ ρ' := by
  refine ⟨(whittakerModel_subset_of_iso₂ (RIso.symm h)).antisymm (whittakerModel_subset_of_iso₂ h), (whittakerModel_subset_of_iso₂ (RIso.symm h)).antisymm (whittakerModel_subset_of_iso₂ h), ?_⟩
  obtain ⟨c, hc⟩ := ex_cc g (-1)
  obtain ⟨e, he⟩ := h
  have := g.2.1
  have := g'.2.1
  rw [sgn_eq hc, sgn_eq (c := c) (LinearMap.ext fun y => ?_)]
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← he, hc]; simp
end
theorem segmentPairLFactorFormula_of_rankinSelberg (W : WeilGroupTheorems) (H : LocalLanglandsExistsPerField) (J : RankinSelbergLFactorOfSegments) : SegmentPairLFactorFormula := fun x n n' m m' σ σ' k k' Δ Δ' ψ P Q gp a a' b c s => by
  obtain ⟨r, R⟩ := H x
  have key : ∀ {n m k} {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)}, IsSeg σ k Δ → ∃ (t : ℝ) (τ : Rp (GLv (Fin m) x.v)),
      IsSeg τ k (Δ.tw t) ∧ HasCentralExponent₄ τ 0 ∧ Eqv ψ τ (σ.tw t) := fun {n m k σ Δ} h => by
    obtain ⟨u, t, e⟩ := sc_rec R h.1
    have e1 : r _ (σ.tw (-t : ℝ)) = {((u, 0), 0)} := by rw [r_tw R W h.1.2.1, e, twistParameter_real_eq_shift]; simp [SymmetricPowerDeduction.Loc.shift]
    obtain ⟨d, τ, p, q⟩ := seg_ex R (W.laws x) (good_tw h.2.1 (-t : ℝ)) (a := u) (k := k) (t := 0) (by
      rw [r_tw R W h.2.1, seg_rec R h e, twistParameter_real_eq_shift]; simp [SymmetricPowerDeduction.Loc.shift])
    obtain rfl : d = m := by
      have a := R.dim _ _ p.1.2.1
      have b := R.dim _ _ (good_tw h.1.2.1 (-t : ℝ))
      rw [e1, ← q, a] at b; simpa using b
    exact ⟨-t, τ, p, expo R W p.1.2.1 q, eqv_iso p.1.2.1 (good_tw h.1.2.1 _)
      (R.inj _ _ _ p.1.2.1 (good_tw h.1.2.1 _) (q.trans e1.symm))⟩
  obtain ⟨t, τ, p1, p2, p3⟩ := key a
  obtain ⟨t', τ', q1, q2, q3⟩ := key a'
  have := J x _ _ _ _ _ _ _ _ _ _ ψ _ _ gp p1 q1 p2 q2 (lFactor_twist _ _ b) ((p3.le q3).2 (lFactor_twist _ _ c)) (s - (t + t'))
  simp only [evalQPowNeg_shift, sub_add_cancel] at this
  rw [this]
  exact Finset.prod_congr rfl fun i _ => by congr 1; ring
end AutomorphicRepresentationsGL.Ld
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open scoped TensorProduct Pointwise
open SymplecticTransfer hiding IndS dualP
open PiTensorProduct Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle}
theorem eps_add (φ φ' : Par x) (s) : epsPsi x ψ (φ + φ') s = epsPsi x ψ φ s * epsPsi x ψ φ' s := by simp [epsPsi]
theorem eps_sum {α} (S : Finset α) (f : α → Par x) (s) : epsPsi x ψ (∑ a ∈ S, f a) s = ∏ a ∈ S, epsPsi x ψ (f a) s := by
  classical induction S using Finset.induction_on with
  | empty => simp [epsPsi]
  | insert a S h ih => simp [eps_add, *]
open Finset WeilDeligneTheory.E in
theorem gam (hD : DeligneEpsilonExistsUnique₂) (gp : GoodPsi x ψ) (φ : (locOf x).Par) (s : ℂ) : epsPsi x ψ φ s * ParameterLFactorInv φ s * ParameterLFactorInv (dualP (sup φ)) (1 - s)
    = epsPsi x ψ (sup φ) s * ParameterLFactorInv (sup φ) s * ParameterLFactorInv (dualP φ) (1 - s) := by
  induction φ using Multiset.induction_on with
  | empty => simp [SymmetricPowerDeduction.Loc.sup, dualP, epsPsi]
  | cons a φ ih =>
    rw [← Multiset.singleton_add]
    simp only [SymmetricPowerDeduction.Loc.sup_add, SymmetricPowerDeduction.Loc.dualParameter_add₂, eps_add, SymmetricPowerDeduction.Loc.parameterLFactorInv_add]
    suffices h : epsPsi x ψ {a} s * ParameterLFactorInv {a} s * ParameterLFactorInv (dualP (sup {a})) (1 - s)
        = epsPsi x ψ (sup {a}) s * ParameterLFactorInv (sup {a}) s * ParameterLFactorInv (dualP {a}) (1 - s) by
      linear_combination (epsPsi x ψ φ s * ParameterLFactorInv φ s * ParameterLFactorInv (dualP (sup φ)) (1 - s)) * h +
        (epsPsi x ψ (sup {a}) s * ParameterLFactorInv (sup {a}) s * ParameterLFactorInv (dualP {a}) (1 - s)) * ih
    obtain ⟨⟨χ, j⟩, r⟩ := a
    obtain ⟨d1, d2⟩ := unr_dual (x := x) (χ, 0)
    simp only [SymmetricPowerDeduction.Loc.sup, dualP, epsPsi, ParameterLFactorInv, Multiset.singleton_bind, Multiset.map_map, Multiset.map_singleton,
      Multiset.prod_singleton]
    change indecomposableEpsilon x ψ (χ, j) (s + r) * (locOf x).Linv (χ, j) (s + r) *
        ∏ i ∈ range (j + 1), (locOf x).Linv ((locOf x).dual (χ, 0)) (1 - s + (-(r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i)) : ℝ)) =
      (∏ i ∈ range (j + 1), indecomposableEpsilon x ψ (χ, 0) (s + (r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ))) *
        (∏ i ∈ range (j + 1), (locOf x).Linv (χ, 0) (s + (r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ))) *
        (locOf x).Linv (((locOf x).dual (χ, 0)).1, j) (1 - s + (-r : ℝ))
    have e1 : ∏ i ∈ range (j + 1), indecomposableEpsilon x ψ (χ, 0) (s + (r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ)) =
        deligneEpsilon x ψ (sd x ψ) (χ.1 * seg x j (s + r)) := by
      rw [e_seg hD psi' gp (ch_of_irreducible χ)]
      refine prod_congr rfl fun i _ => ?_
      simp only [indecomposableEpsilon_eq, seg, range_zero, prod_empty, mul_one, zero_add, range_one, sum_singleton]
      congr 3; push_cast; ring
    rw [e1, indecomposableEpsilon_eq, mul_assoc, mul_assoc, mul_assoc]
    congr 1
    by_cases h : IsUnramifiedIrreducible χ
    swap; · simp only [locOf, xf, if_neg h] at d1 ⊢; simp [mt d1.1 h]
    let Y : ℕ → ℂ := fun i => χ.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + r + j / 2 - i))
    have Y0 : ∀ i, Y i ≠ 0 := fun i => neg_ne_zero.1 ((if_pos h).symm.trans_ne (xf_ne_zero χ (s + r + j / 2 - i)))
    have k : ∀ (i : ℕ) (z : ℂ), z = -(s + r + j / 2 - (i + 1 : ℕ)) →
        1 - ((locOf x).dual (χ, 0)).1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-z) = 1 - (Y (i + 1))⁻¹ := fun i z hz => by
      rw [d2 h, hz, Complex.cpow_neg, ← mul_inv]
    have e2 : ∀ i ∈ range (j + 1), (locOf x).Linv ((locOf x).dual (χ, 0))
        (1 - s + (-(r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i)) : ℝ)) = 1 - (Y (i + 1))⁻¹ := fun i _ =>
      (if_pos (d1.2 h)).trans (k i _ (by simp [locOf]; ring))
    have e3 : ∀ i ∈ range (j + 1), (locOf x).Linv (χ, 0) (s + (r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ)) =
        1 - Y i := fun i _ => (if_pos h).trans (by simp only [Y]; congr 3; push_cast; ring)
    have e4 : (locOf x).Linv (((locOf x).dual (χ, 0)).1, j) (1 - s + (-r : ℝ)) = 1 - (Y (j + 1))⁻¹ :=
      (if_pos (d1.2 h)).trans (k j _ (by push_cast; ring))
    have e5 : (locOf x).Linv (χ, j) (s + r) = 1 - Y 0 := (if_pos h).trans (by simp [Y])
    have e6 : ∀ i ∈ range j, xf χ (s + r + j / 2 - (i + 1 : ℕ)) = -Y (i + 1) := fun i _ => if_pos h
    rw [prod_congr rfl e2, prod_congr rfl e3, e4, e5, prod_congr rfl e6, prod_range_succ, prod_range_succ',
      ← prod_congr rfl (s₁ := range j) fun i _ => show -Y (i + 1) * (1 - (Y (i + 1))⁻¹) = 1 - Y (i + 1) by
        have := Y0 (i + 1); field_simp; ring, prod_mul_distrib]
    ring
theorem eps_cont (W : WeilGroupTheorems) (gp : GoodPsi x ψ) (φ : Par x) : Continuous (epsPsi x ψ φ) := by
  refine continuous_multiset_prod _ fun a _ => ?_
  obtain ⟨_, h⟩ := E.isLocalWeilCharacter_mul_segment (E.ch_of_irreducible a.1.1) a.1.2 0
  obtain ⟨A, a1, a2⟩ := W.eps.shape x ψ _ _ _ gp (W.psi.sd x ψ gp).1 h
  simp only [E.indecomposableEpsilon_eq, E.seg_tw _ (_ + _), ← mul_assoc, a2]
  refine (continuous_const.mul (continuous_const.cpow (by fun_prop) fun _ => by simp [a1])).mul
    (continuous_finsetProd _ fun i _ => ?_)
  unfold E.xf
  split_ifs
  · exact (continuous_const.mul (Continuous.const_cpow (by fun_prop) (.inl (q_ne weil x)))).neg
  · exact continuous_const
theorem ne_zero_comp_one_sub_of_differentiable {f : ℂ → ℂ} (h : Differentiable ℂ f ∧ SymmetricPowerDeduction.HoldsCodiscretely fun s => f s ≠ 0) : SymmetricPowerDeduction.HoldsCodiscretely fun s => f (1 - s) ≠ 0 :=
  SymmetricPowerDeduction.holdsCodiscretely_ne_zero_of_differentiable (h.1.comp (by fun_prop)) (let ⟨s, hs⟩ := h.2.ex; ⟨1 - s, by simpa using hs⟩)
theorem alg (W : WeilGroupTheorems) (D : DeligneEpsilonExistsUnique₂) (gp : GoodPsi x ψ) {ε : ℂ → ℂ} (c : Continuous ε) {I : Type} [Fintype I] {Φ : Par x}
    {Ψ : I → Par x} (e : sup Φ = sup (∑ i, Ψ i)) (h : ∀ s, ε s * ParameterLFactorInv Φ s * ∏ i, ParameterLFactorInv (dualP (Ψ i)) (1 - s) =
      (∏ i, epsPsi x ψ (Ψ i) s * ParameterLFactorInv (Ψ i) s) * ParameterLFactorInv (dualP Φ) (1 - s)) : ε = epsPsi x ψ Φ := funext fun z => by
  have H := W.laws x
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z) (c.continuousAt.mono_left nhdsWithin_le_nhds)
    ((eps_cont W gp Φ).continuousAt.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [(H.diff_L Φ).2 z, ne_zero_comp_one_sub_of_differentiable (H.diff_L (dualP (∑ i, Ψ i))) z, ne_zero_comp_one_sub_of_differentiable (H.diff_L (dualP (sup Φ))) z]
    with s a b d
  have A := gam D gp Φ s
  have B := gam D gp (∑ i, Ψ i) s
  have C := h s
  rw [Finset.prod_mul_distrib, ← eps_sum, ← parameterLFactorInv_sum₂, ← parameterLFactorInv_sum₂, ← dualParameter_sum] at C
  rw [← e] at B
  refine mul_right_cancel₀ (mul_ne_zero a (mul_ne_zero b d)) ?_
  linear_combination ParameterLFactorInv (dualP (sup Φ)) (1 - s) * C + ParameterLFactorInv (dualP Φ) (1 - s) * B -
    ParameterLFactorInv (dualP (∑ i, Ψ i)) (1 - s) * A
variable {r : RecFun x}
def HasBlockDecomposition (r : RecFun x) (ρ : Rp (GLv (Fin n) x.v)) (p : IrrF x × ℝ → Prop) : Prop :=
  ∃ (β : Blocks n) (a : Fin β.r → IrrF x × ℝ) (π : ∀ i, Rp (GLv (β.B i) x.v)), sup (r _ ρ) = sup (∑ i, ({a i} : Par x)) ∧
    (∀ i, (π i).Good ∧ r _ (π i) = {a i}) ∧ (∀ i, p (a i)) ∧ Quo (ParabolicInducedSpace β π 0) ρ
def EpsilonFactorCompatible (r : RecFun x) (ψ : AddChar x.K Circle) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) : Prop :=
  ∀ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ε = epsPsi x ψ (tenP (r _ ρ) (r _ ρ'))
variable (R : IsRec' x r) (W : WeilGroupTheorems)
include R W
theorem hasBlockDecomposition_true {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) : HasBlockDecomposition r ρ fun _ => True :=
  let ⟨β, a, π, e, k, _, q⟩ := std R (W.laws x) g; ⟨β, a, π, by rw [e], k, fun _ => trivial, q⟩
theorem hasBlockDecomposition_of_parameter_singleton {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {a} (e : r _ ρ = {a}) : HasBlockDecomposition r ρ fun a => a.1.2 = 0 := by
  obtain ⟨⟨a, j⟩, t⟩ := a
  obtain ⟨m, σ, ⟨s, -, β, π, hr, f, q⟩, e1⟩ := seg_ex R (W.laws x) g e
  have k : ∀ i, (π i).Good ∧ r _ (π i) = {((a, 0), t)} := fun i => by
    obtain ⟨f, hf⟩ := f i; rw [hf]; exact ⟨good_reidx _ s.2.1, (correspondence_reidx R _ s.2.1).trans e1⟩
  refine ⟨β, fun i => ((a, 0), t - ((j : ℝ) / 2 - i)), fun i => (π i).tw (-rhoB β.r i), ?_, fun i => ⟨good_tw (k i).1 _, ?_⟩,
    fun _ => rfl, by rw [induced_twist_zero_eq]; exact q⟩
  · rw [(W.laws x).sup_of_len (φ := ∑ i, _) fun b hb => by obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 hb; rfl, e,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ({((a, 0), t - ((j : ℝ) / 2 - i))} : Par x)), hr, ← Finset.sum_range_reflect]
    refine (Multiset.singleton_bind _ _).trans ((Multiset.bind_singleton _ _).symm.trans
      (Finset.sum_congr (s₁ := Finset.range (j + 1)) rfl fun i hi => ?_))
    have : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    simp [locOf, this]; ring
  · have : -rhoB β.r i = ((-((j : ℝ) / 2 - i) : ℝ) : ℂ) := by simp [rhoB, hr]
    rw [r_tw R W (k i).1, (k i).2, this, twistParameter_singleton, tw1, Complex.ofReal_im, Complex.ofReal_re, twistIrr_zero]; rfl
variable (D : DeligneEpsilonExistsUnique₂) (Z : SegmentProductWhittakerType) (gp : GoodPsi x ψ) (J : JPSSRankinSelbergLocalFactors) (J2 : RankinSelbergEpsilonMonomial) (J3 : RankinSelbergGammaMultiplicative) (J8 : SegmentPairLFactorFormula) (J9 : RankinSelbergLFactorOfInduced)
  {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} (hn : 0 < n) (hm : 0 < m)
  (g : ρ.Good) (g' : ρ'.Good) (w : Generic ρ ψ) (w' : Generic ρ' ψ)
include D Z gp J J2 J3 J8 J9 hn hm g g' w w'
theorem e_cont {P Pd ε} (h : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : Continuous ε := by
  obtain ⟨c, f, e⟩ := J2 x n m ρ ρ' ψ P Pd ε hn hm g g' gp w w' h
  rw [funext e]
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast (residueCard_pos₃ _).ne')))
theorem step1 {p} (d : HasBlockDecomposition r ρ p) (H : ∀ (N : ℕ) (τ : Rp (GLv (Fin N) x.v)) a, τ.Good → r _ τ = {a} → p a → EpsilonFactorCompatible r ψ τ ρ') :
    EpsilonFactorCompatible r ψ ρ ρ' := fun P Pd ε h => by
  obtain ⟨β, a, π, e, k, hp, q⟩ := d
  have k1 : ∀ i, (reindexToFin (π i)).Good := fun i => good_reidx _ (k i).1
  have k2 := fun i => (r_fin R (k i).1).trans (k i).2
  have k3 := fun i => generic_of_parameter_eq_singleton R W Z gp (k1 i) (k2 i)
  have k4 := fun i => pos1 R W (k i).1 (k i).2
  choose Q Qd η hQ using fun i => J x _ m _ ρ' ψ (k4 i) hm (k1 i) g' gp (k3 i) w'
  have := (J3 x n m β π ρ' ψ P Pd ε Q Qd η hn hm gp (fun i => ⟨(k i).1, k3 i⟩) g' w').1
    (((eqv R W Z gp k g q w).le Eqv.rfl).1 h) hQ
  have l := fun i => L_two R W Z gp J J8 J9 (k4 i) hm (k1 i) g' (k3 i) w' (hQ i)
  have l0 := L_two R W Z gp J J8 J9 hn hm g g' w w' h
  refine alg W D gp (e_cont R W D Z gp J J2 J3 J8 J9 hn hm g g' w w' h) (Ψ := fun i => tenP (r _ (reindexToFin (π i))) (r _ ρ'))
    (by simp only [k2, ← tenP_sum_left₂, (W.laws x).supTensor, e]) fun s => ?_
  simpa only [l0.1, l0.2, (l _).1, (l _).2, fun i => H _ _ _ (k1 i) (k2 i) (hp i) _ _ _ (hQ i)] using this s
theorem step2 {p} (d : HasBlockDecomposition r ρ' p) (H : ∀ (N : ℕ) (τ : Rp (GLv (Fin N) x.v)) a, τ.Good → r _ τ = {a} → p a → EpsilonFactorCompatible r ψ ρ τ) :
    EpsilonFactorCompatible r ψ ρ ρ' := fun P Pd ε h => by
  obtain ⟨β, a, π, e, k, hp, q⟩ := d
  have k1 : ∀ i, (reindexToFin (π i)).Good := fun i => good_reidx _ (k i).1
  have k2 := fun i => (r_fin R (k i).1).trans (k i).2
  have k3 := fun i => generic_of_parameter_eq_singleton R W Z gp (k1 i) (k2 i)
  have k4 := fun i => pos1 R W (k i).1 (k i).2
  choose Q Qd η hQ using fun i => J x n _ ρ _ ψ hn (k4 i) g (k1 i) gp w (k3 i)
  have := (J3 x m n β π ρ ψ P Pd ε Q Qd η hm hn gp (fun i => ⟨(k i).1, k3 i⟩) g w).2
    ((Eqv.rfl.le (eqv R W Z gp k g' q w')).1 h) hQ
  have l := fun i => L_two R W Z gp J J8 J9 hn (k4 i) g (k1 i) w (k3 i) (hQ i)
  have l0 := L_two R W Z gp J J8 J9 hn hm g g' w w' h
  refine alg W D gp (e_cont R W D Z gp J J2 J3 J8 J9 hn hm g g' w w' h) (Ψ := fun i => tenP (r _ ρ) (r _ (reindexToFin (π i))))
    (by simp only [k2, ← tensorParameter_sum, (W.laws x).supTensor, e]) fun s => ?_
  simpa only [l0.1, l0.2, (l _).1, (l _).2, fun i => H _ _ _ (k1 i) (k2 i) (hp i) _ _ _ (hQ i)] using this s
theorem E_all : EpsilonFactorCompatible r ψ ρ ρ' := by
  have p : ∀ {N} {τ : Rp (GLv (Fin N) x.v)} {a}, τ.Good → r _ τ = {a} → 0 < N := fun g e => by simpa using pos1 R W g e
  refine step2 R W D Z gp J J2 J3 J8 J9 hn hm g g' w w' (hasBlockDecomposition_true R W g') fun _ τ _ a b _ =>
    step2 R W D Z gp J J2 J3 J8 J9 hn (p a b) g a w (generic_of_parameter_eq_singleton R W Z gp a b) (hasBlockDecomposition_of_parameter_singleton R W a b) fun _ τ' u a' b' hu => ?_
  refine step1 R W D Z gp J J2 J3 J8 J9 hn (p a' b') g a' w (generic_of_parameter_eq_singleton R W Z gp a' b') (hasBlockDecomposition_true R W g) fun _ τ _ a b _ =>
    step1 R W D Z gp J J2 J3 J8 J9 (p a b) (p a' b') a a' (generic_of_parameter_eq_singleton R W Z gp a b) (generic_of_parameter_eq_singleton R W Z gp a' b') (hasBlockDecomposition_of_parameter_singleton R W a b)
      fun _ τ ⟨⟨_, _⟩, _⟩ a b hv P Pd ε h => funext (R.pairE _ _ _ _ _ _ _ _ ?_ ?_ gp h)
  · obtain rfl : _ = 0 := hv
    exact sc_of R (W.laws x) a b
  · obtain ⟨⟨_, _⟩, _⟩ := u
    obtain rfl : _ = 0 := hu
    exact sc_of R (W.laws x) a' b'
end AutomorphicRepresentationsGL.Ld
end
end
section
namespace AutomorphicRepresentationsGL
open WeilDeligneTheory
theorem isRec_of (W : WeilGroupTheorems) (D : DeligneEpsilonExistsUnique₂) (J : JPSSRankinSelbergLocalFactors) (J2 : RankinSelbergEpsilonMonomial) (J3 : RankinSelbergGammaMultiplicative) (J8 : Ld.SegmentPairLFactorFormula) (J9 : RankinSelbergLFactorOfInduced) (Z : SegmentProductWhittakerType) {x r}
    (R : IsRec' x r) : IsRec x r :=
  { R with pair := fun _ _ _ _ _ _ _ _ hn hm g g' gp w w' h s =>
      have l := Ld.L_two R W Z gp J J8 J9 hn hm g g' w w' h
      ⟨congrFun l.1 s, congrFun l.2 s, congrFun (Ld.E_all R W D Z gp J J2 J3 J8 J9 hn hm g g' w w' _ _ _ h) s⟩ }
theorem localLanglandsGL_of_existsPerField (W : WeilGroupTheorems) (C : CFT) (D : DeligneEpsilonExistsUnique₂) (H : LocalLanglandsExistsPerField) (He : HenniartLocalConverseTheorem) (J : JPSSRankinSelbergLocalFactors) (J2 : RankinSelbergEpsilonMonomial) (J3 : RankinSelbergGammaMultiplicative) (J8 : RankinSelbergLFactorOfSegments)
    (J9 : RankinSelbergLFactorOfInduced) (Z : SegmentProductWhittakerType) : LocalLanglandsGL := by
  have J8 := Ld.segmentPairLFactorFormula_of_rankinSelberg W H J8
  choose r R using H
  refine ⟨r, fun x => isRec_of W D J J2 J3 J8 J9 Z (R x), fun x y s c h hc h1 h2 ι _ _ ρ g => ?_⟩
  obtain ⟨σ, t⟩ := Ld.exists_transport_of_compatible h hc h1 h2
  exact Ld.tr_all C D He (R x) (R y) (W.laws y) t ρ g
end AutomorphicRepresentationsGL
end
