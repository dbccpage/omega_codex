import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.CoverStatements
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.ReadingTruncation
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.DegreeExists
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.JetSystems
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.CountBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.ResiduesModPrimePowers

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open PeriodBoundJetGap (Fld)
open JetTheory (NameSampleSpace Ren coord iv nm)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
def GeometryStatement : Prop := ∀ (m n k : ℕ) (Δ : Fam m n k) (x : UniversalCover₂ Δ.x) (w : ℕ), ∃ (G : Geo x) (c : ℝ), 0 < c ∧ ∀ B, ∀ᶠ κ : ℕ in atTop, ∀ γ p, ∃ F : MvPolynomial (CentreVariables m B) ℤ,
  MumfordTateTateForms.AS.HasSmallDegreeAndCoefficients (κ ^ 3) F ∧ (G.S γ).Alg w B κ (G.β γ) (G.ll γ) (G.L γ) p F ∧ ∀ y v I (α : CentreVariables m B →₀ ℕ), ‖y‖ ≤ 1 → ‖v‖ ≤ 1 → (G.S γ).Jet w p y v I → α.degree < w →
    ‖MvPolynomial.aeval ((G.S γ).pt B κ (G.β γ) (G.ll γ) (G.L γ) y v) (hd α F) - (MvPolynomial.rename Sum.inl I).coeff α‖ ≤ Real.exp (-c * κ ^ (B + 2))

theorem names {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] {N : ℕ} [NeZero N] (h : 2 ≤ N) {f : R → ℕ} (hf : f.Injective) (μ g : C → ℕ) (ne : ∀ e s, g s ≠ f e) :
    ∃ π : (Aff R C (ZMod N))ˣ →* Ren, ∀ u ω, (fun e => coord N (f e) ((π u).1 ω)) = u.1.app (fun e => coord N (f e) ω) (fun s => iv (coord (μ s) (g s)) ω) ∧
      ∀ a, (∀ e, a ≠ nm N (f e)) → (π u).1 ω a = ω a := by
  have ex : ∀ (z : R → ZMod N) (ω : NameSampleSpace), ∃ ω' : NameSampleSpace, (fun e => coord N (f e) ω') = z ∧ ∀ a, (∀ e, a ≠ nm N (f e)) → ω' a = ω a := fun z ω => by
    refine ⟨fun a => if p : ∃ e, nm N (f e) = a then p.choose_spec ▸ (JetTheory.Vars.letter h _).symm (z p.choose) else ω a, funext fun e => ?_,
      fun a p => dif_neg fun ⟨e, q⟩ => p e q.symm⟩
    have : ∀ e' (p : nm N (f e') = nm N (f e)), JetTheory.Vars.letter h _ (p ▸ (JetTheory.Vars.letter h _).symm (z e')) = z e := fun e' p => by
      obtain rfl := hf (congrArg Prod.snd p); simp
    rw [JetTheory.Vars.coord_eq h, dif_pos ⟨e, rfl⟩, this]
  have on : ∀ {ω ω' : NameSampleSpace}, (fun e => coord N (f e) ω) = (fun e => coord N (f e) ω') → ∀ a, ((∀ e, a ≠ nm N (f e)) → ω a = ω' a) → ω a = ω' a := fun p a q => by
    by_cases r : ∃ e, a = nm N (f e)
    · obtain ⟨e, rfl⟩ := r; exact (JetTheory.Vars.letter h _).injective (congrFun p e)
    · exact q fun e a => r ⟨e, a⟩
  choose t t₁ t₂ using fun (u : Aff R C (ZMod N)) ω => ex (u.app (fun e => coord N (f e) ω) fun s => iv (coord (μ s) (g s)) ω) ω
  have t₃ : ∀ u ω s, iv (coord (μ s) (g s)) (t u ω) = iv (coord (μ s) (g s)) ω := fun u ω s => by
    simp only [iv, coord, t₂ u ω (nm (μ s) (g s)) fun e p => ne e s (congrArg Prod.snd p)]
  have one : ∀ z ξ, (1 : Aff R C (ZMod N)).app z ξ = z := fun _ _ => by simp [Aff.app]
  have mul : ∀ (u u' : Aff R C (ZMod N)) z ξ, (u * u').app z ξ = u.app (u'.app z ξ) ξ := fun _ _ _ _ => by simp [Aff.app, Matrix.add_mulVec, Matrix.mulVec_add, add_assoc]
  let π : (Aff R C (ZMod N))ˣ →* Equiv.Perm NameSampleSpace := MonoidHom.toHomPerm
    { toFun u := t u.1
      map_one' := funext fun ω => funext fun a => on (ω' := ω) ((t₁ 1 ω).trans (one _ _)) a (t₂ _ _ a)
      map_mul' u u' := funext fun ω => funext fun a => on (ω' := t u.1 (t u'.1 ω)) ((t₁ (u.1 * u'.1) ω).trans ((mul _ _ _ _).trans (by rw [t₁, t₁]; simp only [t₃]))) a
        fun p => (t₂ _ _ a p).trans ((t₂ _ _ a p).trans (t₂ _ _ a p)).symm }
  refine ⟨π.codRestrict _ fun u => ⟨Finset.univ.image (fun e => nm N (f e)) ∪ Finset.univ.image fun s => nm (μ s) (g s),
    fun ω => funext fun a => t₂ _ _ _ fun e p => a.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, p.symm⟩)), fun ω ω' p => funext fun a => on (ω := t u.1 ω) (ω' := t u.1 ω') ?_ a.1 fun q => ?_⟩, fun u ω => ⟨t₁ _ _, t₂ _ _⟩⟩
  · have a : ∀ e, ω (nm N (f e)) = ω' (nm N (f e)) := fun e => congrFun p ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩
    have b : ∀ s, ω (nm (μ s) (g s)) = ω' (nm (μ s) (g s)) := fun e => congrFun p ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩
    rw [t₁, t₁]; simp only [iv, coord, a, b]
  · rw [t₂ _ _ _ q, t₂ _ _ _ q]; exact congrFun p a

theorem small_ex (L : Type) [Field L] [NumberField L] : ∃ η, Small L η := by
  obtain ⟨η, h⟩ := (Set.finite_range fun p : B L × (L →+* ℂ) => ‖p.2 (RingOfIntegers.basis L p.1)‖).bddAbove
  exact ⟨η, RingOfIntegers.basis L, by simpa only [← integralBasis_apply] using! (integralBasis L).linearIndependent,
    fun b σ => (h ⟨(b, σ), rfl⟩).trans (by linarith [Real.add_one_le_exp η])⟩

theorem join_of (hF : CoverFrameStatement) (hG : FoundationStatement) (hO : GeometryStatement) : JoinProperty := by
  intro m n k l Δ T k0 hl ⟨Cr, cr⟩ wit
  obtain ⟨A, ⟨dg⟩⟩ := base
  obtain ⟨C₀, pr⟩ := MumfordTateTateForms.VJ.primes4
  obtain ⟨L, _, _, gi, σ, hσ⟩ := MumfordTateTateForms.VJ.gauss
  refine ⟨A, dg, (U.jetSystems_holds A _).some, (U.jetSystems_holds A _).some, (eventually_ge_atTop (C₀ + 1)).mono fun C hC x B U Q hB hU hQ => ?_⟩
  obtain ⟨G, c, c0, hf⟩ := hO m n k Δ x (2 * k)
  have B0 : B ≠ 0 := by have : 0 < 3 ^ (2 * k + 5) * C := mul_pos (by positivity) (by omega); omega
  have l1 := hl.one_lt
  replace hQ := hQ.mono_left hU
  let τ := fun j => ⌊Real.log (Q j)⌋₊
  let κ := fun j => B.nthRoot (Q j)
  let J := fun j => max 1 (Nat.log 2 (Nat.log 2 (τ j)))
  let ν := fun (s : Fin 4) j => max 3 (Nat.clog l (max 1 (Q j) ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s)))
  let b : Base := ⟨U, hU, fun j => max 1 (τ j ^ 2), fun _ => le_max_left _ _⟩
  have τT : Tendsto τ U atTop := tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hQ))
  have κT : Tendsto κ U atTop := tendsto_atTop.2 fun a => (hQ.eventually_ge_atTop (a ^ B)).mono fun j h => (Nat.le_nthRoot_iff B0).2 h
  have lT : ∀ a, ∀ᶠ j in U, a ≤ Nat.log 2 (Nat.log 2 (τ j)) := fun a => (τT.eventually_ge_atTop (2 ^ 2 ^ a)).mono fun j h =>
    Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two h)
  have hJ : ∀ᶠ j in U, 2 ^ 2 ^ J j ≤ τ j := by
    filter_upwards [lT 1, τT.eventually_ge_atTop 2] with j h p
    simp only [J, max_eq_right h]
    exact Nat.pow_le_of_le_log (by omega) (Nat.pow_log_le_self 2 (Nat.log_pos one_lt_two p).ne')
  have hν : ∀ᶠ j in U, ∀ s : Fin 4, Q j ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s) ≤ l ^ ν s j ∧ l ^ ν s j < l * Q j ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s) := by
    filter_upwards [hQ.eventually_gt_atTop (l ^ 2)] with j h s
    have p := h.trans_le (Nat.le_self_pow (n := 8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s) (by omega) _)
    have q := (Nat.lt_clog_iff_pow_lt l1).2 p
    simp only [ν, max_eq_right (show 1 ≤ Q j by omega), max_eq_right (show 3 ≤ _ from q)]
    refine ⟨Nat.le_pow_clog l1 _, lt_of_eq_of_lt ?_ (Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self l1 ((Nat.one_le_pow _ _ hl.pos).trans_lt p)) hl.pos)⟩
    rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos (by omega)).symm
  have hN : ∀ᶠ j in U, l ^ ν 3 j ≤ Q j ^ (16 * k + 9) := by
    filter_upwards [hν, hQ.eventually_ge_atTop l] with j h p
    exact (h 3).2.le.trans ((Nat.mul_le_mul_right _ p).trans_eq (by rw [← pow_succ']; congr 1; change _ + (8 * k + 4) + 1 = _; ring))
  have sm : ∀ (X : ℕ → ℕ) (a : ℕ), (∀ᶠ j in U, X j ≤ Q j ^ (a * J j ^ 2)) → ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (X j) ≤ C * b.H₀ j := fun X a h => ⟨2 * a, by
    filter_upwards [h, hJ, τT.eventually_ge_atTop 1] with j h p q
    have j2 : ((J j ^ 2 : ℕ) : ℝ) ≤ τ j := Nat.cast_le.2 (le_trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans (by
      rw [← pow_mul']; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_pow (by omega) _))) p)
    have q1 : Real.log (Q j) ≤ 2 * τ j := by linarith [Nat.lt_floor_add_one (Real.log (Q j)), (Nat.one_le_cast (α := ℝ)).2 q]
    have : Real.log (X j) ≤ Real.log (Q j ^ (a * J j ^ 2) : ℕ) := by
      rcases (X j).eq_zero_or_pos with e | e
      exacts [by rw [e, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _, Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 h)]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul] at this
    refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left j2 (Nat.cast_nonneg a)) q1 (Real.log_natCast_nonneg _) (by positivity)).trans_eq (by ring)⟩
  have J1 : ∀ j a, a ≤ a * J j ^ 2 := fun j a => Nat.le_mul_of_pos_right _ (pow_pos (lt_max_of_lt_left one_pos) _)
  have nN : ∀ j, NeZero (l ^ ν 3 j) := fun _ => ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨η, hη⟩ := small_ex L
  obtain ⟨g, hg⟩ := hG A dg b { L := fun _ => L } ⟨|η| + Real.log (Module.finrank ℚ L), .of_forall fun j => by
    have := Real.log_natCast_nonneg (Module.finrank ℚ L)
    have p := le_mul_of_one_le_right (show 0 ≤ |η| + Real.log (Module.finrank ℚ L) by positivity) (b.ge j)
    exact ⟨Small.mono (by linarith [le_abs_self η]) hη, by linarith [abs_nonneg η]⟩⟩
  choose nl hn using fun j => exists_injective_nat (Le n (J j) ⊕ Co (J j) ⊕ Fin n × (Option (Va m B G.Γ) → Fin (κ j ^ C + 1)))
  choose π hπ using fun j => names (N := l ^ ν 3 j) (Nat.one_lt_pow (by simp [ν]) l1) ((hn j).comp Sum.inl_injective) (fun s : Co (J j) => l ^ ν s.1 j)
    (fun s => nl j (.inr (.inl s))) fun _ _ e => by simpa using hn j e
  obtain ⟨fh, hf⟩ := ((κT.eventually (hf B)).mono fun _ h => Classical.skolem.1 fun γ => Classical.skolem.1 (h γ)).choice
  have Q1 := hQ.eventually_ge_atTop 2
  exact ⟨{ G with
    prime := hl, pos := k0, wit := wit, b := b, F := _, g := g, gi := fun _ => gi, σ := fun _ => σ, σ_eq := fun _ => hσ, 𝒮 := _, 𝒮₁ := _, C := C, E := _, B := B
    CE := ⟨le_rfl, hB⟩, Cr := Cr, crys := fun p a b => (cr p a b).some, Q := Q, Q_top := hQ, τ := τ, κ := κ, ν := ν 3, μ := fun s j => l ^ ν s j, J := J
    nJ := fun _ => ⟨by simp [J]⟩, J_top := tendsto_atTop.2 fun a => (lT a).mono fun _ h => le_max_of_le_right h
    μ_dvd := fun s j => ⟨pow_dvd_pow _ (max_le_max le_rfl (Nat.clog_mono_right _ (Nat.pow_le_pow_right (lt_max_of_lt_left one_pos) (by fin_cases s <;> simp <;> omega)))), rfl⟩
    num := by
      filter_upwards [τT.eventually_ge_atTop 1, hJ, hν, hQ.eventually (eventually_forall_ge_atTop.2 pr)] with j a b d e
      refine ⟨rfl, max_eq_right (one_le_pow₀ (Nat.one_le_cast.2 a)), Nat.pow_nthRoot_le (.inl B0), Nat.lt_pow_nthRoot_add_one B0 _, b, d, fun X h => ?_⟩
      rw [show (pr4 X).card = _ from Finset.card_subtype _ _]
      refine ⟨(e X (by rcases h with rfl | rfl; exacts [le_rfl, Nat.le_self_pow (by omega) _])).trans ?_, MumfordTateTateForms.VJ.primes4' X⟩
      have := Real.log_natCast_nonneg X
      gcongr; omega
    top := ⟨fun j _ => max 1 (Q j) ^ (4 * k + 4), fun _ _ => pow_pos (lt_max_of_lt_left one_pos) _, sm _ ((4 * k + 4) * card (Option (Va m B G.Γ))) (Q1.mono fun j q => by
      rw [card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, max_eq_right (by omega), ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (J1 j _))⟩
    top_eq := Q1.mono fun j q _ => congrArg (· ^ _) (max_eq_right (by omega))
    fr := fun j => (hF _ _ _ _ _ _ _ _ (le_max_left _ _)).some
    Gs := sm _ ((16 * k + 9) * (n * n)) (by
      filter_upwards [hN, Q1] with j h q
      refine (@card_le_of_injective _ (Fin n → Fin n → ZMod (l ^ ν 3 j)) (T.Λ _).fin _ (·.1.1) fun _ _ e => Subtype.ext (Units.ext e)).trans ?_
      simp only [card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, ← pow_mul (l ^ _)]
      exact (Nat.pow_le_pow_left h _).trans (pow_mul (Q j) _ _ ▸ Nat.pow_le_pow_right (by omega) (J1 j _)))
    Fs := sm _ ((16 * k + 9) * ((n + 1) * (n + 1) + 4 * (n + 1))) (by
      filter_upwards [hN] with j h
      refine (card_le_of_injective (β := (Le n (J j) → Le n (J j) → ZMod (l ^ ν 3 j)) × (Le n (J j) → Co (J j) → ZMod (l ^ ν 3 j))) (fun u => (u.1.a, u.1.b))
        fun _ _ e => Units.ext (Aff.ext (congrArg Prod.fst e) (congrArg Prod.snd e))).trans ?_
      simp only [card_prod, card_option, card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, ← pow_mul (l ^ _), ← pow_add (l ^ _)]
      exact (Nat.pow_le_pow_left h _).trans_eq (by rw [← pow_mul]; congr 1; ring))
    Ps := fun q => sm _ ((2 * (2 * k - 1) + 1 + 1) * ((n + 1) * 4 * (2 * k))) (Q1.mono fun j p => by
      refine (@card_le_of_injective _ _ (_) _ Subtype.val Subtype.val_injective).trans ?_
      simp only [card_prod, card_option, card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine (Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_succ (n := 2 * (2 * k - 1) + 1) p))) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left ((min_le_right _ _).trans (by nlinarith)) _).trans_eq (pow_mul (Q j) 2 _).symm) (Nat.div_le_self _ _))
    nl := fun j => ⟨nl j, hn j⟩, π := π, π_eq := hπ, fh := fh, fh_eq := ⟨c, c0, hf⟩ }, hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end JetModuleSystems.S
