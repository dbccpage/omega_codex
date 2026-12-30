import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.CompactMeans

open NumberField Filter RamanujanSelberg MeasureTheory Complex
open QuaternionForms (WeilGroup)
open QuaternionForms.Local.Fields (Inertial isOpen_inertia isCompact_inertia)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic primeDegreeK expUnit₃)
open GeneralLinearForms.Local (LG PlaceOf CompletionLanglandsSubgroup Unr HasArtinLFactor sp)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open scoped ComplexConjugate

namespace GeneralLinearForms.MainStatements₂
namespace Places
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {v : Pl K}

theorem upperOf_eq (J : Subgroup (WeilGroup p)) : upperOf J = QuaternionForms.Local.up (WeilGroup.ramificationGroup p) J := by
  have l : lower (p := p) = QuaternionForms.PadicAbsoluteGaloisGroup.lower := funext₂ fun L u => Subgroup.closure_eq (QuaternionForms.PadicAbsoluteGaloisGroup.lower L u)
  have u : upper p = WeilGroup.ramificationGroup p := by unfold upper; rw [l]; rfl
  unfold upperOf; rw [u]; rfl

theorem mean_prob {J : Subgroup (WeilGroup p)} (hJ : IsCompact (J : Set (WeilGroup p))) {F : WeilGroup p → ℂ} (hF : Continuous F) :
    mean J F = ∫ τ, F τ ∂QuaternionForms.Ram.prob J := by
  have := isCompact_iff_compactSpace.1 hJ
  have : CompactSpace J := this
  have : IsProbabilityMeasure (Measure.haarMeasure (G := J) ⊤) := ⟨Measure.haarMeasure_self⟩
  rw [QuaternionForms.Ram.prob, dite_eq_left hJ]
  refine Eq.trans ?_ ((MeasurableEmbedding.subtype_coe hJ.isClosed.measurableSet).integral_map F).symm
  exact @mean_eq p _ J F hJ hF (inferInstanceAs (MeasurableSpace J)) (inferInstanceAs (BorelSpace J)) (Measure.haarMeasure (G := J) ⊤)
    (inferInstanceAs (Measure.haarMeasure (G := J) ⊤).IsMulLeftInvariant) this

theorem hasDegree_iff (h : PlaceOf t v) (g : LG p) (j : ℕ) : HasDegree v g j ↔ WeilGroup.deg g.1 = primeDegreeK v * j := by
  have e : q v = ((p : ℕ) : ℝ) ^ primeDegreeK v := (congrArg (Nat.cast : ℕ → ℝ) (Twisted.DecompositionGroups₂.norm_eq h)).trans (Nat.cast_pow ..)
  show ((p : ℕ) : ℝ) ^ WeilGroup.deg g.1 = q v ^ j ↔ _
  rw [e, ← pow_mul, ← zpow_natCast, zpow_right_inj₀ (Nat.cast_pos.2 p.2.pos) (Nat.cast_ne_one.2 p.2.ne_one), Nat.cast_mul]

theorem one_lt_q (v : Pl K) : 1 < q v := Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem atPrime (L : Langlands) (ε : K →+* Qbar) (P : Isobaric K) {F : LG p → ℂ} (h : PlaceOf t v) (mem : ∀ g, L.fin p g ∈ L.sub ε ↔ g ∈ CompletionLanglandsSubgroup t)
    (val : ∀ g, L.χ ε P (L.fin p g) = F g) (o : IsOpen (CompletionLanglandsSubgroup t : Set (LG p))) (c : Continuous F) (one : F 1 = P.rank) (sph : ∀ a, Satake P v a ↔ Unr t v F a)
    (fac : HasArtinLFactor t v F (P.roots v)) (int : IntegrableOn (EpsilonFactors₂.codim (EpsilonFactors₂.inert t) F) (Set.Ioi 1)) (eq : P.conductor v = EpsilonFactors₂.artin (EpsilonFactors₂.inert t) F (P.roots v)) :
    L.AtPrime ε p v P := by
  have ci : Continuous fun τ : WeilGroup p => ((τ, 1) : LG p) := by fun_prop
  have hI : Inertial (EpsilonFactors₂.inert t) := ⟨isOpen_inertia.inter (o.preimage ci), inf_le_left⟩
  have e : L.inertiaOf ε p = EpsilonFactors₂.inert t := Subgroup.ext fun τ => and_congr .rfl (mem (τ, 1))
  have cd : (fun s => (F 1 - mean (upperOf (EpsilonFactors₂.inert t) s) fun τ => F (τ, 1)).re) = EpsilonFactors₂.codim (EpsilonFactors₂.inert t) F := funext fun s => by
    rw [upperOf_eq]; exact congrArg (fun x => (F 1 - x).re) (mean_prob (hI.filtration.4 s) (c.comp ci))
  refine ⟨fun a => ?_, ⟨(P.roots v).map fun z => (z / ‖z‖, ⌊-2 * Real.logb (q v) ‖z‖⌋₊), ?_, ?_, fun (g : LG p) j m d j0 => ?_⟩, ?_, ?_⟩
  · refine (sph a).trans (forall_congr' fun g => forall_comm.trans (forall_congr' fun j => ?_))
    exact imp_congr (mem g).symm (imp_congr (hasDegree_iff h g j).symm (val g ▸ .rfl))
  · refine Multiset.forall_mem_map_iff.2 fun z hz => ?_
    obtain ⟨k, hk⟩ := fac.1 z hz
    have : ‖z‖ ≠ 0 := (hk ▸ Real.rpow_pos_of_pos (one_pos.trans (one_lt_q v)) _).ne'
    simp [this]
  · rw [Multiset.map_map]
    refine ((Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id _)).symm
    obtain ⟨k, hk⟩ := fac.1 z hz
    have q0 := one_pos.trans (one_lt_q v)
    have : -2 * Real.logb (q v) ‖z‖ = k := by rw [hk, Real.logb_rpow q0 (one_lt_q v).ne']; ring
    simp only [Function.comp, this, Nat.floor_natCast, ← hk]
    exact div_mul_cancel₀ _ (ofReal_ne_zero.2 (hk ▸ Real.rpow_pos_of_pos q0 _).ne')
  · simp only [val, e, Multiset.map_map]
    refine (@mean_eq_average p _ _ _ (WeilGroup.inertia p) isCompact_inertia hI.compact hI.1 hI.2 (c.comp (continuous_const.mul ci))
      (inferInstanceAs (MeasurableSpace (WeilGroup.inertia p))) (inferInstanceAs (BorelSpace (WeilGroup.inertia p))) (Measure.haar (G := WeilGroup.inertia p))
      (inferInstanceAs (Measure.haar (G := WeilGroup.inertia p)).IsHaarMeasure)).trans (Eq.trans ?_ (fac.2 g ((mem g).1 m) ⟨j, j0⟩ ((hasDegree_iff h g j).1 d)))
    exact congrArg (fun s => ⨍ τ in s, F (g * (τ.1, 1)) ∂Measure.haar (G := WeilGroup.inertia p)) (Set.ext fun τ => and_iff_right τ.2)
  · rw [← map_one (L.fin p)]
    simp only [val, e]
    exact ⟨hI.compact, fun s _ => upperOf_eq (EpsilonFactors₂.inert t) ▸ hI.filtration.4 s, cd ▸ int⟩
  · simp only [val, e]
    rw [eq, EpsilonFactors₂.artin, EpsilonFactors₂.swanIntegral, ← cd, ← natCast_re P.rank, ← one]
    rfl

theorem hasShifts {χ μ} (h : FiniteCoverTheory.HasShifts χ μ) : HasShifts χ μ := by
  induction h with
  | one β => exact .even β
  | sign β => exact .odd β
  | induced β k => exact .induced β k
  | zero => exact .zero
  | add _ _ a b => exact a.add b

theorem atInfinity (L : Langlands) (P : Isobaric K) {A} (hA : Twisted.IsArch A) (val : ∀ ε w, L.χ ε P (L.inf w) = A (L.complex.comp ε) P.roots w)
    (wa : IsWeaklyAutomorphic P.roots) (hl : HasIsobaricInfinitesimalCharacter₂ P.roots P.exponents) (co : Completed K) : L.AtInfinity P := by
  refine ⟨fun ε w ζ e => ?_, ?_⟩
  · obtain rfl : w = FiniteCoverTheory.toWeil (expUnit₃ ζ) := Subtype.ext (Units.ext e)
    refine (val ε _).trans ((hA.inf _ _ _ ζ wa hl).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => congrArg exp ?_)))
    apply Complex.ext <;> simp
    ring
  · obtain ⟨μ, T, Λ, h, u⟩ := co P
    obtain ⟨μ', s, s'⟩ := hA.gamma _ wa
    refine ⟨μ, T, Λ, h, (congrArg₂ HasShifts (funext fun w => Eq.trans ?_ (Finset.sum_apply (w : Twisted.RealWeilGroup) _ fun τ => A τ P.roots).symm) (u _ s').symm).mpr (hasShifts s)⟩
    refine Fintype.sum_bijective L.complex.comp ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, by simp [Embeddings.card]⟩) _ _ fun ε => val ε w
    exact RingHom.ext fun x => L.complex.injective (RingHom.congr_fun e x)

end Places
open Places

theorem s_places : St_places := fun S g co F _ _ P => by
  obtain ⟨has, wa, hl⟩ := (S.sum F).has P
  have := Main.Top.s_Ra_adelesLocallyCompact F
  have liftingCondition := Twisted.liftingCondition S.M
  obtain ⟨-, rk, lr, -⟩ := (S.sum F).max P _ _ has .rfl
  obtain ⟨φ, tr⟩ := (S.M.aut F _).1 wa
  obtain ⟨_, -, int, -⟩ := S.par.conductor F _ _ has
  have fin (ε : F →+* Qbar) (p : Nat.Primes) (v) (h : PlaceOf ((S.M.e p).comp ε) v) : S.L.AtPrime ε p v P := by
    have lc := ((liftingCondition.rules F).2.2.2 p).1
    have eq := ((MainTheorems₃.all_number_fields_of_transfers S.t).2.exponent _ F liftingCondition.isRec _ _ has p _ v h).2
    have fac := liftingCondition.isRec.factor F p _ v _ wa h
    have one := (liftingCondition.isRec.char F p ((S.M.e p).comp ε) _ _ has).map_one
    have c := lc.cont ((S.M.e p).comp ε) φ
    rw [((S.sum F).eps P v).1, lr, Int.cast_natCast] at eq
    rw [lr] at fac
    rw [rk] at one
    rw [← liftingCondition.well F φ _ tr] at c
    exact atPrime S.L ε P h (fun x => ((g F).fin ε p x).1) (fun x => ((g F).fin ε p x).2 P) (lc.isOpen _).1 c one (fun a => (g F).sph P p _ v a h) fac (int p _ v h).1 eq
  exact ⟨atInfinity S.L P (S.par.parameters.2.2 F).1 (fun ε => (g F).inf ε P) wa hl (co F), fun ε p _ => fin ε ⟨p, Fact.out⟩⟩

end GeneralLinearForms.MainStatements₂
