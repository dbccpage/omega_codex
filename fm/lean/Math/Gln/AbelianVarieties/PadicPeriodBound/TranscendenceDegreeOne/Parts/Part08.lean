import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part09
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part10
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.IntegralMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.Existence
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Foundation
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.FiniteFibres
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Generators

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU (yK yA)
theorem card_aff (R C : Type) [Fintype R] [DecidableEq R] [Fintype C] (N : ℕ) [NeZero N] [Fintype (Aff R C (ZMod N))ˣ] :
    card (Aff R C (ZMod N))ˣ ≤ N ^ (card R * card R + card C * card R) :=
  (Fintype.card_le_of_injective (β := (R → R → ZMod N) × (R → C → ZMod N)) (fun u : (Aff _ _ _)ˣ => (u.1.a, u.1.b))
    fun _ _ e => Units.ext (Aff.ext (congrArg Prod.fst e) (congrArg Prod.snd e))).trans_eq (by simp [pow_add, pow_mul])
theorem cx_of (hB : FamilyBlocksStatement) : TameFramesAlongScalesExist := by
  intro K₀ n γ l hl Φ K fam le fin ee _ A dg k δ C E B h lam 𝒮 𝒮₁ Ax _ _ U Q Q₀ κ I Z p p' _ _ P P' γ0 k0 CE hZ fP fP' hU hQ num ⟨a, a0, d1⟩
  have st : Std Φ K l := ⟨fam, le, fin⟩
  obtain ⟨C₄, pr⟩ := MumfordTateTateForms.VJ.primes4
  obtain ⟨d₀, C₁, d0, bas, ⟨C₂, C₃, base⟩, co⟩ := MumfordTateTateForms.LU.coords K₀ n γ l Φ K fam le fin ee
  obtain ⟨C₀, tw, c1⟩ := ((MumfordTateTateForms.LU.tow' K₀ n γ l Φ K fam le fin ee p p' ((fun z : Φ.T => Φ.y z) '' Z) P P' (hZ.1.image _) fP fP').and (eventually_ge_atTop C₁)).exists
  have l1 := hl.1.one_lt
  let τ := fun j => ⌊Real.log (Q j)⌋₊
  let J := fun j => max 1 (Nat.log 2 (Nat.log 2 (τ j)))
  let ν := fun j => max 1 (Nat.log l (Q j ^ (3 * lam)))
  let b : Base := ⟨U, hU, fun j => max 1 (τ j ^ h), fun _ => le_max_left _ _⟩
  have gT := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hQ)
  have τT : Tendsto τ U atTop := tendsto_nat_floor_atTop.comp gT
  have lT : ∀ a, ∀ᶠ j in U, a ≤ Nat.log 2 (Nat.log 2 (τ j)) := fun a => (τT.eventually_ge_atTop (2 ^ 2 ^ a)).mono fun j h =>
    Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two h)
  have hJ : ∀ᶠ j in U, 2 ^ 2 ^ J j ≤ τ j := by
    filter_upwards [lT 1, τT.eventually_ge_atTop 2] with j h p
    simp only [J, max_eq_right h]
    exact Nat.pow_le_of_le_log (by omega) (Nat.pow_log_le_self 2 (Nat.log_pos one_lt_two p).ne')
  have hν : ∀ᶠ j in U, Q j ^ (5 * lam) ≤ l ^ (2 * ν j) ∧ l ^ ν j ≤ Q j ^ (3 * lam) ∧ I j ≤ ν j := by
    filter_upwards [hQ.eventually_ge_atTop l, num] with j q w
    have q1 : 0 < Q j := by omega
    have e : ν j = Nat.log l (Q j ^ (3 * lam)) := max_eq_right (Nat.log_pos l1 (q.trans (Nat.le_self_pow (by omega) _)))
    refine ⟨Nat.le_of_mul_le_mul_right (c := l ^ 2) ?_ (by positivity), e ▸ Nat.pow_log_le_self _ (by positivity), e ▸ Nat.le_log_of_pow_le l1 w.2.2⟩
    calc _ ≤ Q j ^ (5 * lam) * Q j ^ lam := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left q 2).trans (Nat.pow_le_pow_right q1 (by omega)))
      _ = (Q j ^ (3 * lam)) ^ 2 := by ring
      _ ≤ (l ^ (ν j + 1)) ^ 2 := Nat.pow_le_pow_left (e ▸ (Nat.lt_pow_succ_log_self l1 _).le) _
      _ = _ := by ring
  let m := fun j => Nat.log l (Q j ^ (2 * lam)) + 1
  have hm : ∀ᶠ j in U, l ^ m j ≤ Q j ^ (2 * lam) * l ∧ l ^ m j ≤ Q j ^ (3 * lam) := (hQ.eventually_ge_atTop l).mono fun j q =>
    have q1 : 0 < Q j := by omega
    have e : l ^ m j ≤ Q j ^ (2 * lam) * l := Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by positivity))
    ⟨e, e.trans ((Nat.mul_le_mul_left _ q).trans (pow_succ (Q j) _ ▸ Nat.pow_le_pow_right q1 (by omega)))⟩
  have q2 : ∀ᶠ j in U, Real.log (Q j) ≤ 2 * τ j := (τT.eventually_ge_atTop 1).mono fun j q => by
    linarith [Nat.lt_floor_add_one (Real.log (Q j)), (Nat.one_le_cast (α := ℝ)).2 q]
  have H2 : ∀ᶠ j in U, (τ j : ℝ) ^ 2 ≤ b.H₀ j := (τT.eventually_ge_atTop 1).mono fun j q => le_max_of_le_right (pow_le_pow_right₀ (Nat.one_le_cast.2 q) CE.2.2.1)
  have sm : ∀ (X : ℕ → ℕ) (a : ℕ), (∀ᶠ j in U, X j ≤ Q j ^ (a * J j ^ 2)) → ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (X j) ≤ C * b.H₀ j := fun X a h => ⟨2 * a, by
    filter_upwards [h, hJ, q2, H2] with j h p q1 q
    have j2 : ((J j ^ 2 : ℕ) : ℝ) ≤ τ j := Nat.cast_le.2 (le_trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans (by
      rw [← pow_mul']; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_pow (by omega) _))) p)
    have : Real.log (X j) ≤ Real.log (Q j ^ (a * J j ^ 2) : ℕ) := by
      rcases (X j).eq_zero_or_pos with e | e
      exacts [by rw [e, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _, Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 h)]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul] at this
    refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_left q (by positivity)))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left j2 (Nat.cast_nonneg a)) q1 (Real.log_natCast_nonneg _) (by positivity)).trans_eq (by ring)⟩
  have J1 : ∀ j a, a ≤ a * J j ^ 2 := fun j a => Nat.le_mul_of_pos_right _ (pow_pos (lt_max_of_lt_left one_pos) _)
  have nN : ∀ j, NeZero (l ^ ν j) := fun _ => ⟨pow_ne_zero _ hl.1.ne_zero⟩
  have ν0 : ∀ j, ν j ≠ 0 := fun j => by simp [ν]
  have Q1 := hQ.eventually_ge_atTop 2
  let D := fun j => C₁ * (3 * (C₀ * ν j ^ 2) + C₀ + (C₀ * ν j ^ 2 + C₀) + 1)
  have hD : ∀ M : ℕ, ∀ᶠ j in U, M * D j ≤ τ j ^ 3 := fun M => by
    filter_upwards [hν, q2, τT.eventually_ge_atTop (M * (C₁ * (6 * C₀ + 1) * (12 * lam) ^ 2))] with j w q r
    have v : ν j ≤ 12 * lam * τ j := by
      have := Real.log_le_log (by positivity) (Nat.cast_le.2 ((Nat.pow_le_pow_left l1 _).trans w.2.1))
      push_cast at this
      rw [Real.log_pow, Real.log_pow] at this
      have v : (ν j : ℝ) ≤ 12 * lam * τ j := by
        push_cast at this
        nlinarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg lam), mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (ν j)), Nat.cast_nonneg (α := ℝ) (ν j)]
      exact_mod_cast v
    have o := pow_pos (Nat.pos_of_ne_zero (ν0 j)) 2
    calc _ ≤ M * (C₁ * ((6 * C₀ + 1) * ν j ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left C₀ o]))
      _ ≤ M * (C₁ * ((6 * C₀ + 1) * (12 * lam * τ j) ^ 2)) := by gcongr
      _ = M * (C₁ * (6 * C₀ + 1) * (12 * lam) ^ 2) * τ j ^ 2 := by ring
      _ ≤ _ := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ r
  obtain ⟨g, hg⟩ := foundationStatement_holds A dg b (cF K) (Y.smallF b K)
  choose nl hn using fun j => exists_injective_nat ((LetterRow γ δ × Fin (J j) ⊕ Fin (J j)) ⊕ Unit × Fin (J j))
  choose π hπ using fun j => names (N := l ^ ν j) (Nat.one_lt_pow (ν0 j) l1) (((hn j).comp Sum.inl_injective).comp Sum.inl_injective)
    (fun s : Bool × Fin (J j) => cond s.1 (l ^ m j) (l ^ I j)) (fun s => nl j (cond s.1 (.inr ((), s.2)) (.inl (.inr s.2))))
    fun _ s e => by obtain ⟨_ | _, _⟩ := s <;> simpa using hn j e
  choose X fr cG ni tC tp tp' using fun j => tw (ν j) (ν0 j)
  obtain ⟨z, hz⟩ := hZ.2.1
  have L := fun j => (lv1 st (fr j) (D := D j) Ax bas (tC j ((Pi.evalRingHom _ z).comp (X j).S.subtype) ⟨z, hz, rfl⟩)
    (co _ (X j) _ _ (fr j) _ _ (Nat.add_le_add_left c1 _))).some
  have hG : ∀ᶠ j in U, card (X j).G ≤ Q j ^ (3 * lam * C₀) := hν.mono fun j w => (cG j).trans (by rw [pow_mul', pow_mul (Q j)]; exact Nat.pow_le_pow_left w.2.1 _)
  let β : ExponentialSizeIndexSets b := { ι := fun j => (X j).G × Fin d₀, ne := fun _ => ⟨1, 0, d0⟩, small := sm _ (3 * lam * C₀ + 1) (by
    filter_upwards [hG, hQ.eventually_ge_atTop d₀] with j w q
    rw [card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul w q).trans (pow_succ (Q j) _ ▸ Nat.pow_le_pow_right (by omega) (J1 j _))) }
  let cov : Cov (fun _ => K) (VariableIndexType n Ax) β :=
    { S := fun j => MvPolynomial Ax (TowerFunctionSubring (X j)), y := fun j => yA (yS (X j)) Ax, fr := fun j x => .C ((L j).fr x), h := fun j => .C (L j).h
      a := fun j c => ((L j).a c).map (MvPolynomial.map (algebraMap _ K)), a_eq := fun j => (L j).a_eq }
  let 𝒬 : ℕ → Finset Nat.Primes := fun j => ((Finset.Icc (Q j) (2 * Q j)).filter fun q => Nonempty (𝓞 K →+* ZMod q)).subtype Nat.Prime
  have lg : ∀ j i, i ≠ 0 → Real.log (Real.log (Q j)) ≤ (Q j ^ i : ℕ) := fun j i i0 => (Real.log_le_self (Real.log_natCast_nonneg _)).trans
    ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (Nat.le_self_pow i0 _)))
  have iQ : ∀ j, JetModuleSystems.U.PrimesInRange (Q j) (2 * Q j) (𝒬 j) := fun j q m => Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 m)).1
  have cQ : ∀ᶠ j in U, Q j ≤ (⌈a⁻¹⌉₊ : ℕ) * Real.log (Q j) * (𝒬 j).card := by
    filter_upwards [d1, gT.eventually_gt_atTop 0] with j d o
    have e : Set.ncard {q ∈ Set.Icc (Q j) (2 * Q j) | q.Prime ∧ Nonempty (𝓞 K →+* ZMod q)} = (𝒬 j).card := by
      rw [show (𝒬 j).card = _ from Finset.card_subtype _ _, ← Set.ncard_coe_finset]; congr 1; ext q; simp; tauto
    replace o : 0 < Real.log (Q j) := o
    rw [e, div_le_iff₀' o, ← le_inv_mul_iff₀ a0, ← mul_assoc] at d
    exact d.trans (by gcongr; exact Nat.le_ceil _)
  have cL : ∀ᶠ j in U, JetModuleSystems.U.PrimesInRange (Q j ^ lam) (2 * Q j ^ lam) (pr4 (Q j ^ lam)) ∧ (Q j ^ lam : ℕ) ≤ C₄ * Real.log (Q j ^ lam : ℕ) * (pr4 (Q j ^ lam)).card :=
    (hQ.eventually (eventually_forall_ge_atTop.2 pr)).mono fun j e => ⟨fun q m => Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 m)).1, by
      rw [show (pr4 _).card = _ from Finset.card_subtype _ _]; exact e _ (Nat.le_self_pow (by omega) _)⟩
  have pQ := pickK b K _ (Real.tendsto_log_atTop.comp gT) (cQ.mono fun j w => ⟨by simpa using lg j 1 one_ne_zero, iQ j, w⟩)
  have pL := pickK b K _ (Real.tendsto_log_atTop.comp gT) (cL.mono fun j w => ⟨lg j lam (by omega), w⟩)
  exact ⟨{
    pos := k0, ne := ⟨()⟩, b := b, g := g, 𝒮 := 𝒮, 𝒮₁ := 𝒮₁, C := C, E := E, B := B, h := h, lam := lam, CE := CE, Q := Q, Q_top := hQ, Q₀ := Q₀, τ := τ, κ := κ
    μ := fun _ j => l ^ m j, μ_pos := fun _ _ => by positivity, J := J
    nJ := fun _ => ⟨by simp [J]⟩, J_top := tendsto_atTop.2 fun a => (lT a).mono fun _ h => le_max_of_le_right h
    num := by
      filter_upwards [τT.eventually_ge_atTop 1, hJ, hm, num, Q1] with j a b d e q
      exact ⟨rfl, max_eq_right (one_le_pow₀ (Nat.one_le_cast.2 a)), e.1, e.2.1, b, fun _ =>
        ⟨(Nat.lt_pow_succ_log_self l1 _).le, d.2.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩⟩
    𝒬 := 𝒬, 𝓛 := fun j => pr4 (Q j ^ lam)
    pr := by
      rintro _ (rfl | rfl)
      exacts [⟨(frequently_true_iff_neBot _).1 (pQ.mono fun _ _ => trivial), _, cQ.mono fun j w => ⟨iQ j, w, MumfordTateTateForms.LU.count _ _ (iQ j)⟩⟩,
        ⟨(frequently_true_iff_neBot _).1 (pL.mono fun _ _ => trivial), _, cL.mono fun j w => ⟨w.1, w.2, MumfordTateTateForms.LU.count _ _ w.1⟩⟩]
    Ps := fun q => sm _ ((2 * (2 * k - 1) + 1 + 1) * (card (LetterRow γ δ) * (2 * k))) ((Q1.and num).mono fun j ⟨p, w⟩ => by
      refine (@card_le_of_injective _ _ (_) _ Subtype.val Subtype.val_injective).trans ?_
      rw [card_fun, card_prod, card_prod, card_prod (LetterRow γ δ), card_prod Unit, card_unit]
      simp only [Fintype.card_fin]
      refine (Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_succ (n := 2 * (2 * k - 1) + 1) p))) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left ((min_le_right _ _).trans (by nlinarith)) _).trans_eq (pow_mul (Q j) 2 _).symm) ((Nat.div_le_self _ _).trans w.1.2))
    nc := fun j => ⟨_, (hn j).comp Sum.inr_injective⟩
    std := ⟨hl.1, fam, le, ee, γ0⟩, Z := Z, Z_finite_nonempty_le := hZ, gens := (thetaQuotientGenerators_holds K₀ n γ l Φ K fam le fin ee Z hZ.1).some, ν := ν, μ' := (l ^ I ·)
    ν_eq := (hν.and hm).mono fun j ⟨w, u⟩ => ⟨w.1, w.2.1, pow_dvd_pow _ (le_max_of_le_right (Nat.le_log_of_pow_le l1 u.2)), pow_dvd_pow _ w.2.2⟩
    X := X, C₀ := C₀, fr := fr, nice := fun j => ⟨ni j, cG j, fun φ ⟨z, m, e⟩ _ => tC j φ ⟨z, m, (funext e).symm⟩⟩
    d₀ := d₀, base := ⟨C₂, C₃, fun j => base _ (X j)⟩
    Gx := { ι := fun j => (X j).G, small := sm _ _ ((hG.and Q1).mono fun j w => w.1.trans (Nat.pow_le_pow_right (by omega) (J1 j _))) }
    eG := fun _ => .refl _, β := β, eβ := fun _ => .refl _
    Fx := { ι := fun j => (Aff (LetterRow γ δ × Fin (J j)) (Bool × Fin (J j)) (ZMod (l ^ ν j)))ˣ, small := sm _ (3 * lam * (card (LetterRow γ δ) * (card (LetterRow γ δ) + 2))) (hν.mono fun j h => by
      refine (card_aff _ _ _).trans ?_
      rw [card_prod (LetterRow γ δ), card_prod Bool, card_bool, Fintype.card_fin]
      exact (Nat.pow_le_pow_left h.2.1 _).trans_eq (by rw [← pow_mul]; congr 1; ring)) }
    eF := fun _ => .refl _, cov := cov, iso := fun _ => .refl _
    iso_eq := fun j => ⟨fun u => (show yA (yS (X j)) Ax (.X (.inr u)) = _ from MvPolynomial.eval₂Hom_X' _ _ _).symm, fun f =>
      ⟨fun i e => .trans (congrArg MvPolynomial.C (Subtype.ext (a2 := yS (X j) (.X i)) (e.trans (show yK Φ K (.X i) = _ from MvPolynomial.eval₂Hom_X' _ _ i).symm))) (show yA (yS (X j)) Ax (.X (.inl i)) = _ from MvPolynomial.eval₂Hom_X' _ _ _).symm,
        fun r e => .trans (congrArg MvPolynomial.C (Subtype.ext (a2 := yS (X j) (.C r)) (e.trans (show yK Φ K (.C r) = _ from MvPolynomial.eval₂Hom_C _ _ r).symm))) (show yA (yS (X j)) Ax (.C r) = _ from MvPolynomial.eval₂Hom_C _ _ _).symm,
        fun x e => congrArg MvPolynomial.C (Subtype.ext (e.trans ((L j).fr_eq x).symm))⟩⟩
    good := fun e he => ⟨fun i ε ε0 => by
      filter_upwards [he, hD ⌈ε⁻¹⌉₊] with j he w x' x v
      refine (Nat.cast_le.2 ((L j).deg (i j) x x' v)).trans ?_
      rcases v with v | v
      · exact (inv_mul_le_iff₀ ε0).1 ((mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)).trans (by exact_mod_cast w.trans (he v)))
      · exact Nat.cast_zero.trans_le (by positivity), fun j => (L j).ok⟩
    a_int := ⟨fun j => (L j).a, (hD 1).mono fun j w i => ⟨rfl, fun x y y' σ => ((L j).hs i x y y' σ).trans (Real.exp_le_exp.2 (by exact_mod_cast (one_mul _).ge.trans w))⟩⟩
    h_eq := fun j => ⟨_, by nlinarith [Nat.zero_le (C₀ * ν j ^ 2)], fun f e => congrArg MvPolynomial.C (Subtype.ext (e.trans (L j).h_eq.symm))⟩
    bk := (hB A _ b _ g.K g.m g.hK (tendsto_atTop_mono' _ H2 ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp τT))) _ β cov).some
    nl := fun j => ⟨_, (hn j).comp Sum.inl_injective⟩, nl_ne_nc := fun j x s e => Sum.inl_ne_inr (hn j e), π := π
    π_eq := fun j u ω => ⟨(hπ j u ω).1.trans (congrArg _ (funext fun s => by obtain ⟨_ | _, _⟩ := s <;> rfl)), (hπ j u ω).2⟩ },
    ⟨hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    pQ.mono fun v w => w.mono fun j w => w.2 (Finset.mem_filter.1 (Finset.mem_subtype.1 w.1)).2,
    (hm.and (τT.eventually_ge_atTop l)).mono fun j w => w.1.1.trans (Nat.mul_le_mul_left _ w.2), fun j => ⟨ν0 j, tp j, tp' j⟩⟩
theorem parts_lemma71 : TameFramesAlongScalesExist := cx_of family_blocks_holds
theorem cx_all : TameFramesAlongScalesExist ∧ ScaleDataExist := ⟨parts_lemma71, parts_lemma85⟩

end TranscendenceDegreeOne.E
