import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.GlobalTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Periods
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

namespace Values
open Scal

theorem IsNormalisedByLocalModel.isSharp (h : V.IsNormalisedByLocalModel) {π S₀ C} (hπ : IsLim B W L π S₀ C) (hν : IsFix ν) {x : A →+* Ultra ℂ_[p]} {Θ : Bool → (edge B L S).𝔸 A}
    (k : ∀ t, V.IsTheta x π ν S t (Θ t)) : IsSharp B W S V.per V.z x π ν Θ := by
  rintro δ δ₀ ⟨lim, χ₀, k₀, l₀, alg⟩
  choose χ' w l cr eq _ using alg
  replace lim : ∀ t g, Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g)) := fun t =>
    (toCl_surjective _ S).forall.2 (by simpa only [Scal.tw_one] using lim t)
  obtain ⟨c, hc⟩ : ∃ c : B.PrimesAboveP L → ℤˣ →* ℂ_[p]ˣ, ∀ v ε, c v ε = B.comp v.emb (cen B L π) (sg v.K ε) *
      (B.comp v.emb ν (sg v.K ε) / Loc.algHom (fun σ => k₀ (toAbsoluteGalois p (glob v σ))) (sg v.K ε)) ^ W.N :=
    ⟨fun v => ((B.comp v.emb (cen B L π)).toMonoidHom *
      ((B.comp v.emb ν).toMonoidHom / (Loc.algHom fun σ => k₀ (toAbsoluteGalois p (glob v σ))).toMonoidHom) ^ W.N).comp (sg v.K), fun _ _ => rfl⟩
  refine ⟨fun t => (k t).overAt, fun t j χ => algebraMap ℂ_[p] _ (∏ v : B.PrimesAboveP L,
      (∏ σ, if side σ = t then pf p W j.factorial (k₀ (toAbsoluteGalois p (glob v σ))) else 1) * u0 V t (B.comp v.emb (cen B L π)) j.factorial (B.comp v.emb (tw ν χ))),
    algebraMap ℂ_[p] _ (∏ v, c v (B.sign v.emb))⁻¹.1, ?_, fun t j χ η e => ?_, fun η fin => ?_⟩
  · rw [norm_algebraMap']
    rw [Units.val_inv_eq_inv_val, norm_inv, inv_eq_one, Units.coe_prod, norm_prod]
    refine Finset.prod_eq_one fun v _ => (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩).norm_eq_one
    rw [← Units.val_pow_eq_pow_val, ← map_pow, Int.units_sq, map_one, Units.val_one]
  · refine congrArg _ (Fintype.prod_congr _ _ fun v => congrArg _ (u0_congr h _ _ _ fun z m => ?_))
    rw [B.comp_apply, B.comp_apply, Scal.tw_apply, Scal.tw_apply, ContinuousMonoidHom.mul_apply, ← mul_assoc]
    exact mul_eq_left.2 (e _ ((site B _ v.emb).mem z m))
  obtain ⟨_, lν⟩ := exists_isLift B (hν.tw fin).fin
  have ev : ∀ {P : ℕ → Chars (Cl L.toSubgroup S) ℂ_[p] → Prop} {δ : ℕ → Chars (Cl L.toSubgroup S) ℂ_[p]} {δ₀ : Chars (Cl L.toSubgroup S) ℂ_[p]},
      (∀ g, Tendsto (fun i => (δ i g : ℂ_[p])) atTop (𝓝 (δ₀ g))) → (edge B L S).Far P →
      ∀ᶠ j : ℕ in atTop, ∀ i, P j.factorial (δ i * η) := fun {P δ δ₀} l f => by
    obtain ⟨r, r1, b⟩ := Scal.exists_ball (δ := fun i => δ i * η) (δ₀ := δ₀ * η) fun g => (l g).mul_const (η g).1
    filter_upwards [factorial_tendsto_atTop.eventually (f r r1), eventually_ge_atTop 2] with j a le i
    exact a (even_iff_two_dvd.2 (Nat.dvd_factorial two_pos le)) _ fun g _ => b i g trivial
  have pw : ∀ t, ∀ᶠ j : ℕ in atTop, ∀ i, al B (tw 1 (δ t i)) ^ (j.factorial / 2) = 1 := fun t =>
    half_fac_all (b := al B (tw 1 δ₀)) (fun i => (l t i).fin_prod) l₀.fin_prod (by
      simp only [auxMap_apply_formula, B.comp_apply, Scal.tw_one]
      exact tendsto_finsetProd _ fun v _ => Units.isEmbedding_val₀.tendsto_nhds_iff.2 (lim t _))
  filter_upwards [eventually_all.2 fun t => ev (lim t) (k t).val, ev (δ := fun _ => δ₀) (fun _ => tendsto_const_nhds) (far_good S h hπ.isFix_cen hν),
    eventually_all.2 pw, half_fac ((al B).isOfFinOrder hπ.isFix_cen.fin), half_fac ((al B).isOfFinOrder (hν.tw fin).fin)] with j
  generalize j.factorial = n
  intro val good a1 a2 a3
  have lift : ∀ {δ : Chars (Cl L.toSubgroup S) ℂ_[p]} {χ' k}, IsLift B (tw 1 δ) χ' k → ∃ χ', IsLift B (tw ν ((edge B L S).θ V.z n * (δ * η))) χ' k := fun l => by
    obtain ⟨_, a⟩ := exists_isLift B (IsFix.one.tw ((edge B L S).isOfFinOrder_θ V.z n)).fin
    have := a.mul (l.mul lν)
    rw [zero_add, add_zero, ← Scal.tw_mul, ← Scal.tw_mul] at this
    exact ⟨_, this⟩
  choose _ l using fun t i => lift (l t i)
  obtain ⟨_, l₀⟩ := lift l₀
  refine ⟨fun t i => ?_, ?_⟩
  · refine (congrArg _ ?_).mp (hasL_perAt_prod_smul hπ (l t i) (val t i V.z ⟨_, _, l t i, cr t i⟩) n)
    have : (al B (cen B L π) * al B (tw ν ((edge B L S).θ V.z n * (δ t i * η))) ^ W.N) ^ (n / 2) = 1 := by
      rw [Scal.tw_mul, Scal.tw_mul, map_mul, map_mul, al_tw_theta_eq_one, one_mul, mul_pow, pow_right_comm, mul_pow, a1, a2, a3]; simp
    rw [smul_smul, scal_eq, this, Units.val_one, mul_one, ← Finset.prod_mul_distrib, Algebra.smul_def]
    refine congrArg (algebraMap ℂ_[p] _ · * _) (Fintype.prod_congr _ _ fun v => congrArg (· * _) (Fintype.prod_congr _ _ fun σ => ?_))
    split_ifs with e
    · rw [eq t i (glob_mem.2 e)]
    · exact placeFactor_eq_one_of_le_neg_top n ((cr t i).2 _ (mt glob_mem.1 e))
  choose ε hε good using fun v => good 0 v V.z _ _ l₀
  have pos : ∀ (v : B.PrimesAboveP L) σ, W.top < Loc.integerWeights (B.comp v.emb (tw ν ((edge B L S).θ V.z n * (δ₀ * η)))) σ := fun v σ => by
    rw [wts_comp_eq_of_isLift l₀]; exact ((cr _ 0).1 _ rfl).trans_eq (eq _ 0 rfl)
  have T := fun t v => (good v).lim (pos v) t (fun i => B.comp v.emb (tw ν ((edge B L S).θ V.z n * (δ t i * η))))
    (fun i => ⟨((l t i).isAlg _).1, fun σ e => by rw [wts_comp_eq_of_isLift l₀, wts_comp_eq_of_isLift (l t i)]; exact eq t i (glob_mem.2 e)⟩) fun z => by
      simp only [B.comp_apply, Scal.tw_apply, ContinuousMonoidHom.mul_apply, Units.val_mul]
      exact (((lim t _).mul_const _).const_mul _).const_mul _
  simp only [← map_mul, ← Finset.prod_mul_distrib]
  refine ((continuous_algebraMap ℂ_[p] (Ultra ℂ_[p])).tendsto _).comp
    ((tendsto_finsetProd _ fun v _ => ((T true v).const_mul _).mul ((T false v).const_mul _)).mono_right (congrArg 𝓝 ?_).le)
  refine (Fintype.prod_congr _ (fun v => (V.z.e (.ofAdd ((B.sign v.emb * Module.finrank ℚ_[p] v.K : ℤ) / (p : ℚ_[p]) ^ n)) ^ W.N / c v (B.sign v.emb)).1)
    fun v => ?_).trans ?_
  · have e := (good v).prod (pos v) _ (hε v rfl)
    rw [wts_comp_eq_of_isLift l₀, B.comp_apply _ (tw ν _), Scal.tw_apply, ← B.comp_apply, ← B.comp_apply,
      eq_one_of_sq B.odd (_ * (δ₀ * η)) (by simp only [← map_mul, Int.units_mul_self, map_one]), mul_one, ← hc] at e
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    exact .trans (congrArg (· * _) (Fintype.prod_congr _ _ fun σ => by cases side σ <;> simp)) e
  · rw [← Units.coe_prod, Finset.prod_div_distrib, Finset.prod_pow, ← map_prod, ← ofAdd_sum, ← Finset.sum_div, ← Int.cast_sum, sum_sign]
    simp

end Values
end ArtinSoluble.L.Fam
