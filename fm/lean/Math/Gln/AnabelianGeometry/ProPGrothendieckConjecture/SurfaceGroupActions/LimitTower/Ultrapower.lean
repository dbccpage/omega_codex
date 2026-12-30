import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LimitFormValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Classical Cardinal
open scoped Matrix
variable {k K : Type} [Field k] [Field K] {μ : (ℕ → k) →+* K}
theorem exists_ultrapower_field (k : Type) [Field k] : ∃ (K : Type) (_ : Field K) (μ : (ℕ → k) →+* K), Up μ := by
  refine ⟨Germ (hyperfilter ℕ : Filter ℕ) k, inferInstance, Germ.coeRingHom _, fun x => x.inductionOn fun f => ⟨f, rfl⟩, fun f hf => ?_⟩
  refine Germ.coe_eq.2 ?_
  filter_upwards [hf.compl_mem_hyperfilter] with l hl
  simpa using hl
theorem ultrapower_eq_zero_of_zero_imp {f g : ℕ → k} (hf : μ f = 0) (h : ∀ l, f l = 0 → g l = 0) : μ g = 0 := by
  have : g = (fun l => g l / f l) * f := funext fun l => by
    by_cases e : f l = 0
    · simp [e, h l e]
    · simp [e]
  rw [this, map_mul, hf, mul_zero]
theorem exists_ultrafilter_ker_iff (μ : (ℕ → k) →+* K) : ∃ U : Ultrafilter ℕ, ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0 := by
  let e : Set ℕ → ℕ → k := fun s l => if l ∈ s then 0 else 1
  have he : ∀ s l, e s l = 0 ↔ l ∈ s := fun s l => by simp [e]
  let Φ : Filter ℕ :=
    { sets := {s | μ (e s) = 0}
      univ_sets := by
        have : e Set.univ = 0 := funext fun l => by simp [e]
        show μ (e Set.univ) = 0
        rw [this, map_zero]
      sets_of_superset := fun h1 h2 => ultrapower_eq_zero_of_zero_imp h1 fun l hl => (he _ l).2 (h2 ((he _ l).1 hl))
      inter_sets := fun {s t} h1 h2 => by
        have : e (s ∩ t) = e s + e t - e s * e t := funext fun l => by
          by_cases a : l ∈ s <;> by_cases b : l ∈ t <;> simp [e, a, b]
        show μ (e (s ∩ t)) = 0
        rw [this, map_sub, map_add, map_mul, show μ (e s) = 0 from h1, show μ (e t) = 0 from h2]
        simp }
  refine ⟨Ultrafilter.ofComplNotMemIff Φ fun s => ?_, fun f => ?_⟩
  · show ¬ μ (e sᶜ) = 0 ↔ μ (e s) = 0
    have h1 : e sᶜ + e s = 1 := funext fun l => by by_cases a : l ∈ s <;> simp [e, a]
    have h2 : e sᶜ * e s = 0 := funext fun l => by by_cases a : l ∈ s <;> simp [e, a]
    have h3 := congrArg μ h1
    have h4 := congrArg μ h2
    rw [map_add, map_one] at h3
    rw [map_mul, map_zero, mul_eq_zero] at h4
    exact ⟨h4.resolve_left, fun a b => by simp [a, b] at h3⟩
  · show μ f = 0 ↔ μ (e {l | f l = 0}) = 0
    exact ⟨fun h => ultrapower_eq_zero_of_zero_imp h fun l hl => (he _ l).2 hl, fun h => ultrapower_eq_zero_of_zero_imp h fun l hl => (he _ l).1 hl⟩
theorem charZero_of_ringHom_pi [CharZero k] (μ : (ℕ → k) →+* K) : CharZero K := (μ.comp (Pi.constRingHom ℕ k)).charZero_iff (RingHom.injective _) |>.1 inferInstance
theorem isAlgClosed_of_surjective_pi [IsAlgClosed k] (hs : Function.Surjective μ) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun p hm hi => ?_
  obtain ⟨P, h1, h2, h3⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective μ hs p) hm
  have : ∀ l, ∃ x, (P.map (Pi.evalRingHom (fun _ : ℕ => k) l)).IsRoot x := fun l =>
    IsAlgClosed.exists_root _ (by rw [h3.degree_map, h2]; exact (Polynomial.degree_pos_of_irreducible hi).ne')
  choose x hx using this
  have h0 : P.eval x = 0 := funext fun l => by
    have := Polynomial.eval₂_at_apply (p := P) (Pi.evalRingHom (fun _ : ℕ => k) l) x
    rw [← Polynomial.eval_map] at this
    exact this.symm.trans (hx l)
  exact ⟨μ x, by rw [← h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]⟩
theorem nonempty_ringHom_padicAlgCl_of_surjective_pi [CharZero k] (hs : Function.Surjective μ) (p : ℕ) [Fact p.Prime] (h : Nonempty (k →+* PadicAlgCl p)) : Nonempty (K →+* PadicAlgCl p) := by
  obtain ⟨j⟩ := h
  have := charZero_of_ringHom_pi μ
  have h1 : 𝔠 ≤ #(PadicAlgCl p) := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)
  have h2 : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
  have h3 : #k ≤ 𝔠 := (mk_le_of_injective j.injective).trans ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le h2 aleph0_le_continuum))
  have h4 : #K ≤ 𝔠 := (mk_le_of_surjective hs).trans (by
    rw [← continuum_power_aleph0, ← power_def, mk_nat]
    exact power_le_power_right h3)
  obtain ⟨φ, -⟩ := emb_card ℚ K (PadicAlgCl p) mk_le_aleph0 (aleph0_lt_continuum.trans_le h1) (h4.trans h1)
  exact ⟨φ⟩
section
variable {U : Ultrafilter ℕ} {G m : Type} [Fintype m] {R : ℕ} {ρ : ℕ → G → Matrix m m k} {F : ℕ → MvPolynomial (m ⊕ m) k} {ρ' : G → Matrix m m K} {F' : MvPolynomial (m ⊕ m) K}
theorem fo_of_eventually_fo (hs : Function.Surjective μ) (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, IsFormWithoutRadical R (F l)) (hL : IsUltralimit μ ρ F ρ' F') : IsFormWithoutRadical R F' := by
  have hH := hF.mono fun l hl => hl.1
  refine ⟨isHomogeneous_of_coeff_eq_ultralimit hU hH hL.2, hF.exists.elim fun _ h => h.2.1, fun h0 => ?_, fun w' hw => ?_⟩
  · obtain ⟨S, hS⟩ := exists_finset_mem_iff_degree_eq (m ⊕ m) R
    have : ∀ᶠ l in U, ∀ d ∈ S, (F l).coeff d = 0 := (eventually_all_finset S).2 fun d _ => (hU _).1 (by rw [← hL.2, h0, coeff_zero])
    obtain ⟨l, h1, h2⟩ := (hF.and this).exists
    refine h1.2.2.1 (MvPolynomial.ext _ _ fun d => ?_)
    by_cases hd : d ∈ S
    · exact h2 d hd
    · exact h1.1.coeff_eq_zero fun e => hd ((hS d).2 e)
  · obtain ⟨w, rfl⟩ := exists_seq_lift_of_surjective hs w'
    have : ∀ᶠ l in U, ∀ x : (m → k) × (m → k), eval (Sum.elim (x.1 + w l) x.2) (F l) = eval (Sum.elim x.1 x.2) (F l) := eventually_forall_of_forall_seq fun x => by
      rw [← ultralimit_eq_iff_eventually_eq hU, ← eval_sumElim_ultralimit_form hU hH hL, ← eval_sumElim_ultralimit_form hU hH hL, ← hw fun i => μ fun l => (x l).1 i]
      congr 3
      ext i
      exact ultralimit_add _ _
    rw [ultralimit_pi_eq_zero_iff hU]
    filter_upwards [hF, this] with l h1 h2 using h1.2.2.2 _ fun a b => h2 (a, b)
theorem mem_zs_iff_eventually (hs : Function.Surjective μ) (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) (hL : IsUltralimit μ ρ F ρ' F')
    (y : ℕ → m → k) : (fun i => μ (y · i)) ∈ FormCurvePoints F' ↔ ∀ᶠ l in U, y l ∈ FormCurvePoints (F l) := by
  simp only [FormCurvePoints, Set.mem_ofPred_eq, eventually_and, ne_eq, ultralimit_pi_eq_zero_iff hU, Ultrafilter.eventually_not]
  refine and_congr_right fun _ => ⟨fun H => ?_, fun H a' b' ha hb => ?_⟩
  · have : ∀ᶠ l in U, ∀ x : (m → k) × (m → k), x.1 ⬝ᵥ y l = 0 → x.2 ⬝ᵥ y l = 0 → eval (Sum.elim x.1 x.2) (F l) = 0 := eventually_forall_of_forall_seq fun x => by
      have := H (fun i => μ fun l => (x l).1 i) (fun i => μ fun l => (x l).2 i)
      rw [ultralimit_dotProduct, ultralimit_dotProduct, eval_sumElim_ultralimit_form hU hF hL, hU, hU, hU] at this
      simpa only [Ultrafilter.eventually_imp] using this
    exact this.mono fun l hl a b => hl (a, b)
  · obtain ⟨a, rfl⟩ := exists_seq_lift_of_surjective hs a'
    obtain ⟨b, rfl⟩ := exists_seq_lift_of_surjective hs b'
    rw [ultralimit_dotProduct, hU] at ha hb
    rw [eval_sumElim_ultralimit_form hU hF hL, hU]
    filter_upwards [H, ha, hb] with l h1 h2 h3 using h1 _ _ h2 h3
theorem mem_fx_iff_eventually (hs : Function.Surjective μ) (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) (hL : IsUltralimit μ ρ F ρ' F')
    (q : G) : q ∈ ProjectiveFixedPointElements ρ' F' ↔ ∀ᶠ l in U, q ∈ ProjectiveFixedPointElements (ρ l) (F l) := by
  have key : ∀ (y : ℕ → m → k) (c : ℕ → k), ((fun i => μ (y · i)) ᵥ* ρ' q = μ c • fun i => μ (y · i)) ↔ ∀ᶠ l in U, y l ᵥ* ρ l q = c l • y l := fun y c => by
    rw [← ultralimit_pi_eq_iff_eventually_eq hU, isUltralimit_vecMul hL]
    refine Eq.congr_right (funext fun i => ?_)
    exact (ultralimit_mul _ _).symm
  constructor
  · rintro ⟨y', hy, c', hc⟩
    obtain ⟨y, rfl⟩ := exists_seq_lift_of_surjective hs y'
    obtain ⟨c, rfl⟩ := hs c'
    filter_upwards [(mem_zs_iff_eventually hs hU hF hL y).1 hy, (key y c).1 hc] with l h1 h2 using ⟨_, h1, _, h2⟩
  · intro H
    obtain ⟨y, hy⟩ := H.choice
    obtain ⟨c, hc⟩ := (hy.mono fun l h => h.2).choice
    exact ⟨_, (mem_zs_iff_eventually hs hU hF hL y).2 (hy.mono fun l h => h.1), _, (key y c).2 hc⟩
end
theorem ultrapowerProperties_holds : UltrapowerProperties := by
  intro k G _ _ _ _ _ h R _
  refine ⟨exists_ultrapower_field k, fun K _ μ hμ => ⟨charZero_of_ringHom_pi μ, isAlgClosed_of_surjective_pi hμ.1, nonempty_ringHom_padicAlgCl_of_surjective_pi hμ.1, ?_⟩⟩
  obtain ⟨U, hU⟩ := exists_ultrafilter_ker_iff μ
  refine ⟨U, hU, fun ρ F hF => ?_⟩
  have hH := hF.mono fun l hl => hl.1
  obtain ⟨F', hF'⟩ := exists_coeff_eq_ultralimit hU hH
  let ρ' : G →* Matrix (Fin h) (Fin h) K :=
    { toFun := fun q => Matrix.of fun i j => μ fun l => ρ l q i j
      map_one' := by
        ext i j
        simp only [map_one, Matrix.of_apply, Matrix.one_apply]
        split_ifs
        · exact map_one μ
        · exact map_zero μ
      map_mul' := fun q r => by
        ext i j
        simp only [map_mul, Matrix.of_apply, Matrix.mul_apply, ultralimit_sum₂, ultralimit_mul] }
  have hL : IsUltralimit μ (ρ ·) F ρ' F' := ⟨fun _ _ _ => rfl, hF'⟩
  exact ⟨ρ', F', hL, fo_of_eventually_fo hμ.1 hU hF hL, mem_fx_iff_eventually hμ.1 hU hH hL, mem_Jn_iff_eventually hμ.1 hU hH hL⟩
theorem ultrapowerStatement_of : GridRelationsBaseChange → UltrapowerProperties := fun _ => ultrapowerProperties_holds
end ProPGrothendieck.SurfaceActionLimitTower.C
