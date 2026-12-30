import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesRelations.LocalEigenfunction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesRelations.CosetProducts
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx ArtinAllFieldsProofs.ChartPrincipalSeriesMap
open _root_.ArtinAllFields.Cx.Lc
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

theorem pow_mem_sub {u : R} (hp : (p : R) ∈ I) (h : u - 1 ∈ I) : ∀ k : ℕ, u ^ p ^ k - 1 ∈ I ^ (k + 1)
  | 0 => by simpa using h
  | k + 1 => by
    have ih := pow_mem_sub hp h k
    rw [pow_succ p k, pow_mul, pow_succ' I (k + 1), ← geom_sum_mul (u ^ p ^ k) p]
    refine Submodule.mul_mem_mul ?_ ih
    have e : Ideal.Quotient.mk I (u ^ p ^ k) = 1 := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (Ideal.pow_le_self (Nat.succ_ne_zero k) ih)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp only [map_pow] at e ⊢
    simp only [e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact hp

theorem pow_depth (hc : IsChart p g η I) {f : (Af K)ˣ →* Rˣ} (hf : ∀ a, (f a : R) - 1 ∈ I) (j : ι) (a : (Af K)ˣ) :
    f (a ^ p ^ depth p (g j).w) = 1 := by
  have := pow_mem_sub hc.p_mem (hf a) (depth p (g j).w)
  rw [pow_succ, hc.deep j, Submodule.bot_mul, Submodule.mem_bot, sub_eq_zero] at this
  ext; rw [map_pow, Units.val_pow_eq_pow_val, this, Units.val_one]

theorem norm_cast_one (hc : IsChart p g η I) (j : ι) : (Ideal.absNorm (g j).w.asIdeal : R) = 1 := by
  have h0 : (p : R) ^ depth p (g j).w = 0 := (Submodule.mem_bot R).1 (hc.deep j ▸ Ideal.pow_mem_pow hc.p_mem _)
  have h1 : p ^ depth p (g j).w ∣ Ideal.absNorm (g j).w.asIdeal - 1 :=
    (pow_dvd_pow p (Nat.div_le_self _ 2)).trans pow_padicValNat_dvd
  obtain ⟨m, hm⟩ := h1
  have h2 : 1 ≤ Ideal.absNorm (g j).w.asIdeal := Nat.one_le_iff_ne_zero.2 (EpsilonCharacter.absNorm_ne _)
  rw [← Nat.sub_add_cancel h2, hm]
  simp [h0]

variable [Algebra ℤ_[p] R]

theorem eps_Q (X : Side p K) (hc : IsChart p g η I) (T : Set (Pl K)) (x : (Af K)ˣ) :
    eps p T R (part (pQ g) x) = 1 := by
  rw [prod_sec hc.inj x, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [section_localComponent]
  set w := (g j).w with hw
  by_cases hT : w ∈ T
  swap
  · have : part T (part {w} x) = 1 := idele_ext fun v => by
      by_cases v ∈ T <;> by_cases v = w <;> simp_all
    simp only [eps, MonoidHom.comp_apply, this, map_one]
  have tame : w ∉ wild p K := (hc.valid j).tame
  have hu : eps p T R (unif w) = 1 := by
    ext; simpa [hw, norm_cast_one hc j] using eps_unif (R := R) (p := p) (T := T) tame hT (X.totallyComplex)
  set m : ℤ := WithZero.log (ArtinSoluble.Z.K.Ad.val w x.val) with hm
  have val_ne : ∀ (y : (Af K)ˣ) v, ArtinSoluble.Z.K.Ad.val v y.val ≠ 0 := fun y v =>
    left_ne_zero_of_mul_eq_one (by rw [← map_mul, Units.mul_inv, map_one] : ArtinSoluble.Z.K.Ad.val v y.val * ArtinSoluble.Z.K.Ad.val v y⁻¹.val = 1)
  have val_zpow : ∀ (y : (Af K)ˣ) v (n : ℤ), ArtinSoluble.Z.K.Ad.val v (y ^ n).val = ArtinSoluble.Z.K.Ad.val v y.val ^ n := fun y v n =>
    (congrArg Units.val (map_zpow (Units.map (ArtinSoluble.Z.K.Ad.val v).toMonoidWithZeroHom.toMonoidHom) y n)).trans (Units.val_zpow_eq_zpow_val _ _)
  have unit : IsSUnit (wild p K) (part {w} x * unif w ^ m) := fun v _ => by
    rw [Units.val_mul, map_mul, val_zpow, valuation_part, valuation_unif]
    by_cases hv : v = w
    · subst hv
      rw [if_pos rfl, if_pos (Set.mem_singleton _), ← WithZero.exp_log (val_ne x w), ← hm, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    · rw [if_neg hv, if_neg (by simpa using hv), one_zpow, one_mul]
  have e : part (wild p K)ᶜ (part {w} x * unif w ^ m) = part {w} x * unif w ^ m := idele_ext fun v => by
    by_cases hv : v ∈ (wild p K)ᶜ
    · simp [hv]
    · have : v ≠ w := fun e => hv (by rw [e]; exact tame)
      simp [hv, this, unif]
  have := eps_unit (R := R) (T := T) (p := p) (T' := wild p K) le_rfl unit (X.totallyComplex)
  rw [e, map_mul, map_zpow, hu, one_zpow, mul_one] at this
  exact this

theorem wt_Q (X : Side p K) (hc : IsChart p g η I) (δ : Fin N → (Af K)ˣ →* Rˣ) (t : Fin N → (Af K)ˣ) :
    X.wt (pQ g) δ t = ∏ i, (δ i (part (pQ g) (t i)))⁻¹ := by
  simp [Side.wt, MonoidHom.finsetProd_apply, eps_Q X hc]

theorem not_P (X : Side p K) (hc : IsChart p g η I) (j : ι) : (g j).w ∉ X.P :=
  fun h => (hc.valid j).tame (X.nonempty.2.subset h)

variable (g) in
def chiAt (δ : Fin N → (Af K)ˣ →* Rˣ) (j : ι) : (Fin N → ((g j).w.adicCompletion K)ˣ) →* Rˣ :=
  ∏ i, ((δ i).comp ((sec (g j).w).comp (Pi.evalMonoidHom _ i)))⁻¹

theorem chiAt_apply (δ : Fin N → (Af K)ˣ →* Rˣ) (j : ι) (s : Fin N → ((g j).w.adicCompletion K)ˣ) :
    chiAt g δ j s = ∏ i, (δ i (sec (g j).w (s i)))⁻¹ := by
  simp [chiAt, MonoidHom.finsetProd_apply]

theorem chiAt_eq_one_of_mem_dia (hc : IsChart p g η I) {δ : Fin N → (Af K)ˣ →* Rˣ} (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (j : ι)
    (s : Fin N → ((g j).w.adicCompletion K)ˣ) (h : ∀ i, s i ∈ diamondUnitSubgroup p g j) : chiAt g δ j s = 1 := by
  rw [chiAt_apply]
  refine Finset.prod_eq_one fun i _ => ?_
  obtain ⟨u, -, hu⟩ := h i
  rw [← hu, powMonoidHom_apply, map_pow, pow_depth hc (hd i) j, inv_one]

theorem wt_prod (X : Side p K) (hc : IsChart p g η I) (δ : Fin N → (Af K)ˣ →* Rˣ) (t : Fin N → (Af K)ˣ) :
    X.wt (pQ g) δ t = ∏ j, chiAt g δ j (fun i => evU (g j).w (t i)) := by
  simp only [wt_Q X hc, chiAt_apply]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => by rw [prod_sec hc.inj, map_prod, Finset.prod_inv_distrib]

theorem localMatrix_diag_eq (v : Pl K) (t : Fin N → (Af K)ˣ) : evG v (ArtinAllFields.Cx.diag t) = ArtinAllFields.Loc.diag fun i => evU v (t i) :=
  Units.ext ((map_diag v t).trans rfl)

theorem tri_at (X : Side p K) (hc : IsChart p g η I) {b : GA K N} {t : Fin N → (Af K)ˣ} (h : X.IsTri (part (pQ g) b) t) (j : ι) :
    ∃ n ∈ ArtinAllFields.Loc.unip (Fin N) ((g j).w.adicCompletion K), evG (g j).w b = ArtinAllFields.Loc.diag (fun i => evU (g j).w (t i)) * n := by
  set s : Fin N → ((g j).w.adicCompletion K)ˣ := fun i => evU (g j).w (t i)
  have e : ∀ i k, k ≤ i → (evG (g j).w b).val i k = (ArtinAllFields.Loc.diag s).val i k := fun i k hk => by
    have h1 : evG (g j).w (part (pQ g) b) = evG (g j).w b := by rw [evalGL_part, if_pos (Set.mem_range_self j)]
    have h2 : evG (g j).w (X.nat (ArtinAllFields.Cx.diag t)) = ArtinAllFields.Loc.diag s := by rw [evalGL_nat, if_neg (not_P X hc j), localMatrix_diag_eq]
    rw [← h1, ← h2, val_evalGL, val_evalGL, Matrix.map_apply, Matrix.map_apply, h i k hk]
  refine ⟨(ArtinAllFields.Loc.diag s)⁻¹ * evG (g j).w b, ⟨fun i k hk => ?_, fun i => ?_⟩, (mul_inv_cancel_left _ _).symm⟩
  · rw [← map_inv, Units.val_mul, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]
    simp [Matrix.diagonal_mul, e i k hk.le, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, hk.ne']
  · rw [← map_inv, Units.val_mul, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]
    simp [Matrix.diagonal_mul, e i i le_rfl, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]

theorem exists_tri (X : Side p K) (hc : IsChart p g η I) (s : ∀ j, Fin N → ((g j).w.adicCompletion K)ˣ)
    (n : ∀ j, GL (Fin N) ((g j).w.adicCompletion K)) (hn : ∀ j, n j ∈ ArtinAllFields.Loc.unip (Fin N) ((g j).w.adicCompletion K)) :
    ∃ (b : GA K N) (t : Fin N → (Af K)ˣ), X.IsTri (part (pQ g) b) t ∧ part (pQ g) b = b ∧
      ∀ j, evG (g j).w b = ArtinAllFields.Loc.diag (s j) * n j ∧ (fun i => evU (g j).w (t i)) = s j := by
  obtain ⟨b, hb, hb'⟩ := exists_lift hc.inj fun j => ArtinAllFields.Loc.diag (s j) * n j
  have tj : ∀ j, (fun i => evU (g j).w (∏ k, sec (g k).w (s k i))) = s j := fun j => funext fun i => by
    rw [map_prod, Fintype.prod_eq_single j fun k hk => localComponent_section_of_ne (fun e => hk (hc.inj e.symm)) _, localComponent_section]
  have pb : part (pQ g) b = b := ga_ext fun v => by
    rw [evalGL_part]; split_ifs with h
    · rfl
    · exact (hb' v fun j e => h ⟨j, e.symm⟩).symm
  refine ⟨b, _, ?_, pb, fun j => ⟨hb j, tj j⟩⟩
  rw [pb]
  intro i k hk
  refine ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_
  show (evG v b).val i k = (evG v (X.nat (ArtinAllFields.Cx.diag _))).val i k
  rw [evalGL_nat, localMatrix_diag_eq]
  by_cases h : ∃ j, v = (g j).w
  · obtain ⟨j, rfl⟩ := h
    rw [if_neg (not_P X hc j), hb j, tj j, Units.val_mul, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, Matrix.diagonal_mul, Matrix.diagonal_apply]
    rcases hk.eq_or_lt with rfl | hlt
    · simp [(hn j).2]
    · simp [(hn j).1 i k hlt, hlt.ne']
  · have h1 : (fun i => evU v (∏ k, sec (g k).w (s k i))) = 1 := funext fun i => by
      rw [map_prod]; exact Finset.prod_eq_one fun k _ => localComponent_section_of_ne (fun e => h ⟨k, e⟩) _
    rw [hb' v (fun j e => h ⟨j, e⟩), h1, map_one]
    split_ifs <;> simp

theorem baseFn_eq (X : Side p K) (hc : IsChart p g η I) {δ : Fin N → (Af K)ˣ →* Rˣ} (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (x : GA K N) :
    baseFn X g δ x = ∏ j, phi (diamondUnitSubgroup p g j) (chiAt g δ j) (evG (g j).w x) := by
  rw [baseFn]
  split_ifs with h
  · obtain ⟨hq, ht, e⟩ := h.choose_spec.choose_spec.choose_spec
    rw [wt_prod X hc, Units.coe_prod]
    refine Finset.prod_congr rfl fun j _ => (phi_eq (tame hc j) (chiAt_eq_one_of_mem_dia hc hd j) ?_).symm
    obtain ⟨n, hn, en⟩ := tri_at X hc ht j
    conv_lhs => rw [e]
    rw [map_mul, en, ← mul_assoc]
    exact cell_mk (mem_iwahoriLevel_iff_iwahoriAt.1 hq j) hn _
  · by_contra ne
    refine h ?_
    have k : ∀ j, ∃ s, Cell (diamondUnitSubgroup p g j) (evG (g j).w x) s := fun j => by
      by_contra kk
      exact ne (Finset.prod_eq_zero (Finset.mem_univ j) (phi_zero kk)).symm
    choose s hs using k
    choose q hq n hn e using fun j => cell_exists (hs j)
    obtain ⟨b, t, ht, -, hb⟩ := exists_tri X hc s n hn
    refine ⟨x * b⁻¹, b, t, mem_iwahoriLevel_iff_iwahoriAt.2 fun j => ?_, ht, by group⟩
    rw [map_mul, map_inv, (hb j).1, e j]
    convert hq j using 1
    group

end ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
