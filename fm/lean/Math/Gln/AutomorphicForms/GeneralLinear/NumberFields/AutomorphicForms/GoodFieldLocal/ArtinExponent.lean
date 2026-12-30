import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.CharacterRestrictions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.SwanConductorTwist
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Inductivity

open NumberField Filter Complex RamanujanSelberg MeasureTheory Set
open QuaternionForms QuaternionForms.Local.Fields
open Automorphic (IsChar)
open scoped Classical

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.ind GeneralLinearForms.EpsilonFactors₂.Equal

theorem equal (cd : St_codim) {M : Model} (r : M.Rules) (n : M.EmbeddingsMatchPlaces) (wl : M.Well) (gd : M.Good) {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (gK : GoodField K)
    (A : EpsilonFactors₂.All K) (pr : Product K) (dp : Deep K) (co : Conductor K M.fam) : Equal K M.fam := fun Y γ hY p t v hv => by
  obtain ⟨api, -, tr, R⟩ := r K
  have q1 (u : Pl K) : 1 < q u := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 u)
  have has {f : Form K} (e : Eigen f) := has_one (e.mono fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat)
  have ex {f : Form K} (e : Eigen f) := (M.aut K _).1 ⟨(api.sat _ _ (has e)).1, .inl gK⟩
  have hI {l : Nat.Primes} (t : K →+* PadicAlgCl l) : Inertial (inert t) :=
    ⟨isOpen_inertia.inter (((R l).1.isOpen t).1.preimage (.prodMk_left 1)), inf_le_left⟩
  have mul {l : Nat.Primes} (t : K →+* PadicAlgCl l) (φ ψ : C(M.H K, ℂ)) : M.loc t (φ * ψ :) = M.loc t φ * M.loc t ψ := funext fun g => by
    obtain ⟨j, h⟩ := (R l).1.hom t
    by_cases m : g ∈ CompletionLanglandsSubgroup t
    exacts [by simp [h _ ⟨g, m⟩], by simp [(R l).1.off t _ g m]]
  have six {f : Form K} (e : Eigen f) {φ} (h : M.Tr φ (FunctorialLifts₂.sat f)) : ∃ a : Pl K → ℝ, HasSum (fun u => ((epsilonExponentAndRootNumber u f).1 - a u) * Real.log (q u)) 0 ∧
      ∀ (l : Nat.Primes) (t : K →+* PadicAlgCl l) u, PlaceOf t u → IntegrableOn (codim (inert t) (M.loc t φ)) (Ioi 1) ∧ a u = artin (inert t) (M.loc t φ) (lr (FunctorialLifts₂.sat f) u) := by
    obtain ⟨a, -, ha, μ, ε, un, -⟩ := co _ _ (has e)
    obtain ⟨ev, -, x⟩ := pr _ _ (has e)
    obtain ⟨_, -, x, -⟩ := x _ _ _ ((un ..).2 ⟨rfl, rfl, rfl⟩)
    obtain ⟨S, s⟩ := (eventually_cofinite.1 (ev.and (eventually_cofinite.2 a.hasFiniteSupport : ∀ᶠ u in cofinite, a u = 0))).exists_finset_coe
    have s u (hu : u ∉ S) := not_not.1 (mt (Set.ext_iff.1 s u).2 hu)
    simp only [EpsilonFactors₂.cond, Fin.sum_univ_one] at s x
    rw [mul_right_inj' (by simp [discr_ne_zero]), finprod_eq_prod_of_mulSupport_subset (s := S) _ fun u => not_imp_comm.1 fun hu => by simp [s u hu],
      a.prod_of_support_subset (s := S) (fun u h => by_contra fun hu => by simp [s u hu] at h) _ fun _ _ => Real.rpow_zero _] at x
    have q0 u := one_pos.trans (q1 u)
    have x := congrArg Real.log x
    rw [Real.log_prod fun u _ => (Real.rpow_pos_of_pos (q0 u) _).ne', Real.log_prod fun u _ => (zpow_pos (q0 u) _).ne'] at x
    refine ⟨a, ?_, fun l t u hu => wl K φ _ h l t ▸ ha l t u hu⟩
    have e : ∑ u ∈ S, ((epsilonExponentAndRootNumber u f).1 - a u) * Real.log (q u) = 0 := by simpa [sub_mul, Real.log_rpow (q0 _), sub_eq_zero] using x.symm
    exact e ▸ hasSum_sum_of_ne_finset_zero fun u hu => by simp [s u hu]
  have last {δ : Pl K → ℝ} (h : HasSum (fun u => δ u * Real.log (q u)) 0) (o : ∀ u ≠ v, δ u = 0) : δ v = 0 :=
    (mul_eq_zero.1 (h.unique (hasSum_single v fun u hu => by simp [o u hu])).symm).resolve_right (Real.log_pos (q1 v)).ne'
  obtain ⟨j, hj⟩ := (R p).1.hom t
  have one (φ : M.H K → ℂ) : M.loc t φ 1 = φ 1 := (hj φ 1).trans (by rw [map_one])
  have cusp {f : Form K} (e : Eigen f) {φ} (h : M.Tr φ (FunctorialLifts₂.sat f)) : (epsilonExponentAndRootNumber v f).1 = artin (inert t) (M.loc t φ) (lr (FunctorialLifts₂.sat f) v) := by
    obtain ⟨c, φ1⟩ := tr.dim _ _ _ h (has e)
    obtain ⟨-, -, -, s₀, s1, hs⟩ := cd p _ _ (M.loc t φ) (hI t) ((Well.isChar (R p).1 t c).comp
      (((MonoidHom.inl _ _).comp (inert t).subtype).codRestrict _ fun τ => τ.2.2) ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
    obtain ⟨θ, g, b, -, sθ, sg, big, dg, lθ, lg, off⟩ := dp f v ⌈s₀⌉ e
    have ev : ∀ᶠ u in cofinite, Sat u θ.φ {b u} := (eventually_cofinite_ne v).mono sθ
    have eθ : Eigen θ := ev.mono fun _ h => ⟨_, h⟩
    obtain ⟨χ, hχ⟩ := ex eθ
    obtain ⟨a, ha, xa⟩ := six e h
    obtain ⟨aθ, hθ, xθ⟩ := six eθ hχ
    obtain ⟨ag, hg, xg⟩ := six (sg.mono fun _ h => ⟨_, h⟩) ((tr.congr _ _ _ (tr.mul _ _ _ _ h hχ)).2 ((ev.and sg).mono fun u ⟨x, y⟩ => by
      simp [FunctorialLifts₂.sat_eq x, FunctorialLifts₂.sat_eq y, ten, tw, Multiset.bind_singleton]))
    have cχ := (tr.dim _ _ _ hχ (has eθ)).1
    have := (numberFieldPlaces_residueCard_holds K).2.1
    rw [RealIsobaricSum.rank, Fin.sum_univ_one, ← ev.exists.choose_spec.1, Multiset.card_singleton] at cχ
    have χ1 : M.loc t χ 1 = 1 := by simpa [one] using cχ.map_one
    obtain ⟨d, D, -⟩ := A.2.1.dif
    have un u (hu : u ≠ v) : (epsilonExponentAndRootNumber u θ).1 - aθ u = 0 ∧ ag u = a u := by
      obtain ⟨l, t, h⟩ := (n K).1 u
      have s : RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, fun _ => θ, 0⟩ u {b u} := ⟨fun _ => _, fun _ => sθ u hu, by simp⟩
      have o τ (m : τ ∈ inert t) : M.loc t χ (τ, 1) = 1 := by
        simpa [wl K χ _ hχ, FunctorialLifts₂.ps] using gd K _ _ (has eθ) (.inl gK) l t u _ h s (τ, 1) m.2 0 (by simpa using mem_inertia.1 m.1)
      rw [(xθ l t u h).2, (xg l t u h).2, (xa l t u h).2, artin_congr (hI t) (G := 1) o rfl, (api.sat _ _ (has eθ)).2 u _ s, A.2.2.1 θ u _ d eθ (sθ u hu) D, mul]
      exact ⟨by simp [artin, swanIntegral, codim], artin_congr (hI t) (fun τ m => by simp [o τ m]) (off u hu).2⟩
    have x := last hθ fun u hu => (un u hu).1
    have y := last (δ := fun u => (epsilonExponentAndRootNumber u f).1 - a u - ((epsilonExponentAndRootNumber u g).1 - ag u)) (by simpa only [← sub_mul, sub_zero] using ha.sub hg) fun u hu => by simp [un u hu, off u hu]
    have φ1 : M.loc t φ 1 = f.n := by simpa [one, RealIsobaricSum.rank] using φ1
    rw [(xθ p t v hv).2, lθ, artin, χ1] at x
    have big : s₀ < (epsilonExponentAndRootNumber v θ).1 := (Int.le_ceil _).trans_lt (Int.cast_lt.2 big)
    rw [(xg p t v hv).2, lg, mul, artin, swan_twist_eq_mul (hI t) s1 hs φ1 χ1 (fun σ m τ m' => ?_) (by simp at x; linarith), dg] at y
    · simp [φ1, χ1] at x y
      rw [← (xa p t v hv).2]
      linear_combination y + f.n * x
    · obtain ⟨ρ, -, -, e⟩ := Well.isChar (R p).1 t cχ
      simpa [Matrix.trace, Matrix.mul_apply, ← e ⟨(σ, 1), m.2⟩, ← e ⟨(τ, 1), m'.2⟩] using (e (⟨(σ, 1), m.2⟩ * ⟨(τ, 1), m'.2⟩)).symm
  choose φ hφ using fun i => ex (LocalInverseRoots.eigen hY i)
  have sum (T : Finset (Fin Y.r)) : M.Tr (∑ i ∈ T, φ i) (∑ i ∈ T, FunctorialLifts₂.sat (Y.f i)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨⟨0, by convert Automorphic.isChar_const (G := M.H K) 0; simp⟩, .of_forall fun _ _ _ _ => rfl, .inl gK⟩
    | insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ⟨⟨_, (hφ i).1.choose_spec.add ih.1.choose_spec⟩, ((hφ i).2.1.and ih.2.1).mono fun u h x m k => (congrArg₂ (· + ·) (h.1 x m k) (h.2 x m k)).trans (FunctorialLifts₂.ps_add ..).symm, .inl gK⟩
  have e : EpsilonFactors₂.cond Y v = artin (inert t) (M.fam t γ) (lr γ v) := by
    rw [wl K _ γ ((tr.congr _ _ _ (sum .univ)).2 (hY.2.mono fun u h => by rw [← (FunctorialLifts₂.members hY.1 h).2, FunctorialLifts₂.sy_map_univ_eq_sum_sat, Finset.sum_apply])), lr_sum hY, Finset.sum_apply,
      artin_congr (hI t) (G := ∑ i, M.loc t (φ i)) (fun τ m => by simp [hj _ ⟨(τ, 1), m.2⟩]) rfl,
      artin_sum (hI t) (fun i => (R p).1.cont t _) fun i => ((six (LocalInverseRoots.eigen hY i) (hφ i)).choose_spec.2 p t v hv).1, EpsilonFactors₂.cond, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => cusp (LocalInverseRoots.eigen hY i) (hφ i)
  obtain ⟨a, a0, ha, -⟩ := co γ Y hY
  exact ⟨Int.cast_nonneg_iff.1 ((a0 v).trans_eq ((ha p t v hv).2.trans e.symm)), e⟩

end GeneralLinearForms.GoodFieldModel
