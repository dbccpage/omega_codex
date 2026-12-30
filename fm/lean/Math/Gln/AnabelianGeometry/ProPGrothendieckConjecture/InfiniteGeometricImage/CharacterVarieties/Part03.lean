import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.TorsionPointDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Translation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.HullUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Pushforward
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Valuation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.RelatorCrossedHoms

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Multiplicative ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}
theorem groupElement_add (a b : Fin h → ℤ_[p]) : th p (a + b) = th p a * th p b := up_th_add p a b
theorem groupElement_zero : th p (0 : Fin h → ℤ_[p]) = 1 := AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one (p := p)
theorem groupElement_single_eq_one_add_X [d : DecidableEq (Fin h)] (i : Fin h) : th p (Pi.single i (1 : ℤ_[p])) = (1 + X i : padicIntMvPowerSeries p h) := by cases Subsingleton.elim d (instDecidableEqFin h); exact AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_single (p := p) i
variable (p h) in
def ktH : Multiplicative (Fin h → ℤ_[p]) →* padicIntMvPowerSeries p h := ⟨⟨fun a => th p a.toAdd, groupElement_zero⟩, fun _ _ => groupElement_add _ _⟩
theorem groupElement_nsmul (a : Fin h → ℤ_[p]) (n : ℕ) : th p (n • a) = th p a ^ n := map_pow (ktH p h) (ofAdd a) n
theorem continuous_th : Continuous (th p (h := h)) := ac_th_cont id continuous_id
theorem eq_top_of_isClosed_of_groupElement_mem (P : Submodule ℤ_[p] (padicIntMvPowerSeries p h)) (c : IsClosed (P : Set (padicIntMvPowerSeries p h))) (t : ∀ a, th p a ∈ P) : P = ⊤ := by
  have k : ∀ f : padicIntMvPowerSeries p h, ∀ a, f * th p a ∈ P := powerSeries_induction_one_add_X_of_isClosed (P := fun f => ∀ a, f * th p a ∈ P) (by rw [Set.ofPred_forall]; exact isClosed_iInter fun a => c.preimage (continuous_mul_const (th p a)))
    (fun r a => by rw [← smul_eq_C_mul]; exact P.smul_mem _ (t a)) (fun f g u v a => by rw [sub_mul]; exact P.sub_mem (u a) (v a)) fun f i u a => by rw [mul_assoc, ← groupElement_single_eq_one_add_X, ← groupElement_add]; exact u _
  exact eq_top_iff.2 fun f _ => by simpa [groupElement_zero] using k f 0
theorem lv_of_one_add_X_pow_eq_one {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} (c : Continuous ev) {n : ℕ} (e : ∀ i, (1 + ev (X i)) ^ p ^ n = 1) : IsPointOfLevel ev n := ⟨c, fun a => DFunLike.congr_fun (padicInt_pi_monoidHom_ext_of_continuous (ψ := (ev.toMonoidHom.comp (ktH p h)) ^ p ^ n) (ψ' := 1)
  ((c.comp (continuous_th.comp continuous_toAdd)).pow _) continuous_const fun i => by simpa [ktH, groupElement_single_eq_one_add_X] using e i) (ofAdd a)⟩
theorem tq_iff_r4T {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} : Tq ev ↔ isFiniteOrderPoint ev := ⟨fun ⟨n, c, e⟩ => ⟨c, n, fun i => by simpa [groupElement_single_eq_one_add_X] using e (Pi.single i 1)⟩, fun ⟨c, n, e⟩ => ⟨n, lv_of_one_add_X_pow_eq_one c e⟩⟩
theorem continuous_eval_smul {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} (k : Continuous ev) (c : ℤ_[p]) (f) : ev (c • f) = zC p c * ev f := by rw [smul_eq_C_mul, map_mul, continuous_ringHom_apply_C k]
theorem existsUnique_point_of_character {n : ℕ} (ψ : Multiplicative (Fin h → ℤ_[p]) →* ℂ_[p]) (e : ψ ^ p ^ n = 1) : ∃! ev, IsPointOfLevel ev n ∧ ∀ a, ev (th p a) = ψ (ofAdd a) := by
  have e' := fun a => DFunLike.congr_fun e a
  obtain ⟨ev, c, v⟩ := exists_continuous_eval_X_eq (zC p) (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous (fun z => by rw [SenTheoryCharts.norm_zC₂]; exact z.norm_le_one) (fun i => ψ (ofAdd (Pi.single i 1)) - 1) fun i => norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ (e' _)
  have l : ψ ∈ FiniteOrderCharacters₂ p _ := ((primePowMultiples_le_eqLocus_iff n ψ).1 fun x ⟨y, o⟩ => (congrArg (fun v => ψ (ofAdd v)) o).symm.trans (by
    have := e' (ofAdd y)
    rwa [MonoidHom.pow_apply, ← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow] at this)).1
  have q := fun a => DFunLike.congr_fun (padicInt_pi_monoidHom_ext_of_continuous (ψ := ev.toMonoidHom.comp (ktH p h)) (c.comp (continuous_th.comp continuous_toAdd)) l.continuous fun i => by simp [ktH, groupElement_single_eq_one_add_X, v]; congr!) (ofAdd a)
  exact ⟨ev, ⟨⟨c, fun a => (congrArg (· ^ p ^ n) (q a)).trans (e' _)⟩, q⟩, fun ev' u => continuous_eval_mvPowerSeries_ext u.1.1 c fun i => by rw [v, ← u.2, groupElement_single_eq_one_add_X]; simp⟩
theorem ev_th_eq_of_pow_dvd_sub {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {n : ℕ} (l : IsPointOfLevel ev n) {a b : Fin h → ℤ_[p]} (e : ∀ i, (p : ℤ_[p]) ^ n ∣ a i - b i) : ev (th p a) = ev (th p b) := by
  choose c hc using e
  rw [show a = b + p ^ n • c from funext fun i => by simp [← hc], groupElement_add, groupElement_nsmul, map_mul, map_pow, l.2, mul_one]
theorem eq_zero_of_finsum_mul_ev_th_eq_zero {n : ℕ} (a : (Fin h → ZMod (p ^ n)) → ℂ_[p]) (z : ∀ ev, IsPointOfLevel ev n → ∑ᶠ y, a y * ev (th p fun i => (y i).val) = 0) : a = 0 := by
  obtain ⟨S, -, -, s⟩ := exists_character_sum_eq_index (p := p) (⊥ : Subgroup (Multiplicative (Fin h → ZMod (p ^ n)))) Subgroup.index_ne_zero_of_finite 1
  funext y
  have k : ∀ φ : Multiplicative (Fin h → ZMod (p ^ n)) →* ℂ_[p], ∑ x, a x * φ (ofAdd (x - y)) = 0 := fun φ => by
    obtain ⟨ev, ⟨l, v⟩, -⟩ := existsUnique_point_of_character (n := n) (φ.comp (AddMonoidHom.toMultiplicative ((PadicInt.toZModPow n).toAddMonoidHom.compLeft (Fin h)))) (MonoidHom.ext fun x => by
      rw [MonoidHom.pow_apply, MonoidHom.comp_apply, ← map_pow]
      exact (congrArg φ (congrArg ofAdd (funext fun i => (nsmul_eq_mul _ _).trans (by rw [ZMod.natCast_self, zero_mul]; rfl)))).trans (map_one φ))
    have := z ev l
    rw [finsum_eq_sum_of_fintype] at this
    simp only [sub_eq_add_neg, ofAdd_add, map_mul, ← mul_assoc, ← Finset.sum_mul]
    refine mul_eq_zero_of_left (.trans (Finset.sum_congr rfl fun x _ => ?_) this) _
    rw [v]
    exact congrArg (fun t => a x * φ (ofAdd t)) (funext fun i => by simp [-ZMod.natCast_val, ZMod.natCast_zmod_val])
  have := Finset.sum_eq_zero (s := S) fun φ _ => k φ
  rw [Finset.sum_comm] at this
  simp only [← Finset.mul_sum, s, Subgroup.mem_bot, ofAdd_eq_one, sub_eq_zero] at this
  simpa [hp.out.ne_zero] using this
theorem existsUnique_coeffs_eval_eq_finsum (n : ℕ) (f : padicIntMvPowerSeries p h) : ∃! a : (Fin h → ZMod (p ^ n)) → ℤ_[p], ∀ ev, IsPointOfLevel ev n → ev f = ∑ᶠ y, zC p (a y) * ev (th p fun i => (y i).val) := by
  refine existsUnique_of_exists_of_unique ?_ fun a b u v => funext fun y => padicInt_to_padicComplex_injective (sub_eq_zero.1 (congrFun (eq_zero_of_finsum_mul_ev_th_eq_zero (fun y => zC p (a y) - zC p (b y)) fun ev l => by
    have := (u ev l).symm.trans (v ev l)
    simpa only [finsum_eq_sum_of_fintype, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using this) y))
  let K : Submodule ℤ_[p] (padicIntMvPowerSeries p h) := ⟨⟨⟨{f | ∀ ev, IsPointOfLevel ev n → ev f = 0}, fun u v ev l => by rw [map_add, u ev l, v ev l, add_zero]⟩, fun ev _ => map_zero ev⟩, fun c f u ev l => by rw [continuous_eval_smul l.1, u ev l, mul_zero]⟩
  let L := Fintype.linearCombination ℤ_[p] fun y : Fin h → ZMod (p ^ n) => th p fun i => ((y i).val : ℤ_[p])
  have c : IsClosed (K : Set (padicIntMvPowerSeries p h)) := show IsClosed {f | ∀ ev, IsPointOfLevel ev n → ev f = 0} by simp only [Set.ofPred_forall]; exact isClosed_iInter fun ev => isClosed_iInter fun l => isClosed_eq l.1 continuous_const
  obtain ⟨k, u, _, ⟨a, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ((eq_top_of_isClosed_of_groupElement_mem (K ⊔ LinearMap.range L) (by
    rw [Submodule.coe_sup]; exact c.add_right_of_isCompact (isCompact_range (continuous_finsetSum _ fun y _ => by simp only [smul_eq_C_mul]; exact (WithPiTopology.continuous_C.comp (continuous_apply y)).mul continuous_const))) fun a =>
      Submodule.mem_sup.2 ⟨_, fun ev l => by rw [map_sub, sub_eq_zero]; exact ev_th_eq_of_pow_dvd_sub l fun i => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow n).le (by simp [RingHom.mem_ker, -ZMod.natCast_val, ZMod.natCast_zmod_val])), _,
        ⟨Pi.single (fun i => PadicInt.toZModPow n (a i)) 1, by simp [L, -ZMod.natCast_val]⟩, sub_add_cancel _ (th p fun i => ((PadicInt.toZModPow n (a i)).val : ℤ_[p]))⟩).ge (Submodule.mem_top (x := f)))
  exact ⟨a, fun ev l => by rw [map_add, u ev l, zero_add, finsum_eq_sum_of_fintype]; simp only [L, Fintype.linearCombination_apply, map_sum, continuous_eval_smul l.1]⟩
theorem exists_continuous_algHom_th {h' : ℕ} (L : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] Fin h' → ℤ_[p]) : ∃ π : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h', Continuous π ∧ ∀ a, π (th p a) = th p (L a) :=
  ⟨substAlgHom (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.push_hasSubst (p := p) (LinearMap.toMatrix' L).transpose), up_push_cont p _, fun a => (up_push_th p _ a).trans (by rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec])⟩
theorem iwasawaAlgebraBasics_holds : IwasawaAlgebraBasics := fun _ _ _ => ⟨continuous_th, eq_top_of_isClosed_of_groupElement_mem, fun _ z => eq_zero_of_finiteOrderPoint_vanishing fun e u => z e (tq_iff_r4T.2 u), fun _ => exists_continuous_algHom_th, fun _ c f k => ⟨continuous_eval_smul k c f, norm_le_one_of_continuous_ringHom k f⟩, fun n => ⟨existsUnique_point_of_character, existsUnique_coeffs_eval_eq_finsum n, eq_zero_of_finsum_mul_ev_th_eq_zero⟩⟩
end ProPGrothendieck.CharacterVariety
