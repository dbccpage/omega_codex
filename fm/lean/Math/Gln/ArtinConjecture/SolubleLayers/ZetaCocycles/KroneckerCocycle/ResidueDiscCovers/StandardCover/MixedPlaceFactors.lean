import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.LocalSchwartzFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.FourierTransform
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
noncomputable section
open Filter Topology Function
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Mx
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {ι κ ν : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype ν] [Nonempty ν]
  {G : Cover p K ι} {G' : Cover p K κ} {H : Cover p K ν}

def flip (m : Mul G G' H) : Mul G' G H where
  map := m.map.flip
  mor := m.mor.comp (Disc.isMor_snd.prod Disc.isMor_fst)
  q_map τ x y := (m.q_map τ y x).trans (mul_comm _ _)
  size_map := m.size_map.imp fun _ h => ⟨h.1, fun x y => by rw [mul_comm (G'.size x)]; exact h.2 y x⟩

theorem rad_pos {I v} (h : G.IsBase I v) : 0 < G.D.rad v := by
  rw [Tower₄.rad_eq, norm_pos_iff, ← Tower₄.co_zero G]; exact Tower₄.co_inj.ne (by simpa using h.zeros.inj.ne one_ne_zero)

theorem small (m : Mul G G' H) {w c} (hH : H.IsMult w c) {I v} (h : G.IsBase I v) :
    ∀ᶠ a in 𝓝 (0 : K), ∀ x, G'.D.rad (a • x) ≤ G'.D.rad x := by
  classical
  obtain ⟨⟨A, A0, hA⟩, B, B0, hB⟩ := TateModuleBases.le_mul m (rad_pos h)
  obtain ⟨C, hC⟩ := hH.size_smul
  filter_upwards [(tendsto_norm_zero.const_mul (A * |C| * B)).eventually (eventually_le_nhds (b := 1) (by simp))] with a ha x
  refine not_lt.1 fun lt => ?_
  obtain ⟨r, r0, r1⟩ := exists_between lt
  obtain ⟨s, s0, hs⟩ := TateModuleBases.of_rad G' ((Disc.ReciprocityFractions.rad_le.1 le_rfl).1.trans_lt r0) (r1.trans (G'.D.rad_lt _))
  refine r1.not_ge ((hs _).1 ((hA _).trans ?_))
  have := (hs x).2 r0.le
  have : 0 ≤ H.size (m.map v x) := Real.rpow_nonneg (inv_nonneg.2 (neg_nonneg.2
    (Real.log_nonpos (Disc.ReciprocityFractions.rad_le.1 le_rfl).1 (H.D.rad_lt _).le))) _
  calc _ ≤ A * (|C| * ‖a‖ * (B * s)) := by
        rw [(m.map v).map_smul]; gcongr; refine (hC _ _).trans ?_; gcongr
        exacts [le_abs_self C, (hB x).trans (by gcongr; assumption)]
    _ ≤ s := by nlinarith

variable {U : Unif p K} {N : ℕ} (T : Tower U (N + 1))

theorem dual_base (z : P.Roots p) {τ v} (h : (T.G 0 (Nat.zero_le _)).IsBase (fun _ => τ) v) : ∃ I v',
    (∀ σ, (∃ i, I i = σ) ↔ σ ≠ τ) ∧ Bijective (Sum.elim (fun _ : Fin (0 + 1) => τ) I) ∧ (T.G N N.le_succ).IsBase I v' ∧
      ∀ a : K, T.w (a • (T.mul N N.lt_succ_self).map v v') = psi z a := by
  have e : Fin (N + 1 + 1) ≃ Emb p K := (Fintype.equivFinOfCardEq (by rw [card_emb, T.rank])).symm
  obtain ⟨i, rfl⟩ := e.surjective τ
  obtain ⟨x, hx⟩ := T.exists_bases
  have h0 := hx 0 (Nat.zero_le _) _ h.inj
  rw [T.prod_zero] at h0
  obtain ⟨a, a0, (ha : x (e i) = _)⟩ := h.exists_smul h0
  obtain ⟨u, u0, uq, hu⟩ := T.isMult.exists_psi z
  obtain ⟨b, b0, rfl⟩ := (hx _ le_rfl e e.injective).exists_smul (T.isMult.isBase e.injective u0 uq)
  have inj := e.injective.comp i.succAbove_right_injective
  have rg : ∀ σ, (∃ j, (e ∘ i.succAbove) j = σ) ↔ σ ≠ e i := e.surjective.forall.2 (by simp)
  refine ⟨_, _, rg, ⟨h.inj.sumElim inj (by simp), fun σ => ?_⟩, ((hx N N.le_succ _ inj).smul a0).smul b0, fun c => ?_⟩
  · by_cases k : σ = e i
    exacts [⟨.inl 0, k.symm⟩, ((rg σ).2 k).elim fun j h => ⟨.inr j, h⟩]
  · rw [← hu, T.prod_succ N N.lt_succ_self _ i, comp_apply, ha]
    simp only [LinearMap.map_smul]; rfl

end ArtinSoluble.C.Rec.Mx

namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.Mx
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

theorem exists_coverType_of_pair (l : Leg k ι) {z : P.Roots p} {I v hv a b} {d : ℕ} {B : C.Rec.FT.Side p l.K (Fin d)}
    (E : C.Rec.FT.Pair z ⟨l.G, I, v, hv, l.G.per z v, a, b⟩ B) : ∃ t : l.LocalFactorType z, t.I = I ∧ t.v = v := by
  have i : Fin l.d := ⟨0, l.pos⟩
  have : Nonempty _ := ⟨i⟩
  refine ⟨⟨I, v, hv, a, ⟨fun x => E.w (x, (1 : l.K) • B.v), E.symm.w_zero _, fun _ _ => E.add_left _ _ _⟩, ?_,
    fun c => (E.w_base c 1).trans (by rw [mul_one]), fun x => (congrFun ((E.chars fun _ => 1).log i) x).trans ?_, hv.dense.mono ?_⟩, rfl, rfl⟩
  · exact (C.Rec.Disc.isMor_id.prod (ψ := fun _ => (1 : l.K) • B.v) fun j a => C.Rec.Disc.const_mem (R := C.Rec.padicComplexIntegers₄ p)
      (C.Rec.Symb.le_one (C.Rec.Disc.T_mem (D := B.G.D) j a) _)).comp_mem (C.Rec.Disc.holIn_mono C.Rec.IsRingOfIntegersOfClosed.le E.mem)
  · simp [C.Rec.FT.Side.q, div_eq_inv_mul]
  rintro _ ⟨Ψ, h, -, rfl⟩
  refine ⟨Ψ, h, ?_⟩
  rw [C.Rec.Cover.frac, Finset.prod_eq_one, Finset.prod_eq_one]
  · simp
  · intro τ h; rw [Set.indicator_of_notMem (by simpa using h)]; simp
  · intro τ _; rw [Set.indicator_apply]; split_ifs <;> simp

theorem exists_leg {X : CMTypeData k p} (F : Fld k X.ι) {U : C.Rec.Unif p F.K} {N : ℕ} (T : C.Rec.Tower U (N + 1)) (hU : U.π = p) (z : P.Roots p)
    (u : Bool) : ∃ d pos G rank small, ∃ A : M p (Fin 1) →L[ℂ_[p]] M p (Fin d), C.Rec.M.IsOver (Witt p) A ∧
      ∀ τ v, (T.G 0 (Nat.zero_le _)).IsBase (fun _ => τ) v → ∃ (t : Leg.LocalFactorType ⟨F, d, pos, G, rank, small⟩ z) (c s : ℂ_[p]), ‖c‖ = 1 ∧ ‖s‖ = 1 ∧
        (∀ σ, (∃ i, t.I i = σ) ↔ (u ↔ σ ≠ τ)) ∧ ∀ x m e, m ≠ 0 → t.vec (F.localSchwartzFactor z u x m) e = (c * s ^ (e (F.σ τ) + 1)) •
          A ((T.G 0 (Nat.zero_le _)).bracket z (fun _ => τ) v (F.ball x m) fun σ => if σ = τ then e (F.σ σ) + 1 else -e (F.σ σ)) := by
  obtain ⟨x, hx⟩ := T.exists_bases
  have b0 := hx 0 (Nat.zero_le _) (fun _ => (C.Rec.LF.nonempty_emb p F.K).some) (injective_of_subsingleton (α := Fin 1) _)
  obtain ⟨_, _, -, -, b1, -⟩ := C.Rec.Mx.dual_base T z b0
  obtain ⟨𝔉, h𝔉⟩ := T.exists_fourier_all hU z
  have ov : C.Rec.M.IsOver (Witt p) 𝔉 := by
    obtain ⟨_, _, -, bij, b1, e⟩ := C.Rec.Mx.dual_base T z b0
    exact F.unr.2.2 ▸ (h𝔉 _ _ _ _ bij b0 b1 e).isOver
  cases u
  on_goal 1 =>
    let l : Leg k X.ι := ⟨F, _, Nat.succ_pos _, T.G 0 (Nat.zero_le _), T.rankOne hU N.succ_pos,
      C.Rec.Mx.small (C.Rec.Mx.flip (T.mul N N.lt_succ_self)) T.isMult b1⟩
    refine ⟨0 + 1, l.pos, T.G 0 (Nat.zero_le _), l.rank, l.small, .id _ _, C.Rec.Symb.single_mem _, fun τ v hv => ?_⟩
  on_goal 2 =>
    let l : Leg k X.ι := ⟨F, _, Nat.succ_pos _, T.G N N.le_succ, T.rankOne hU N.lt_succ_self, C.Rec.Mx.small (T.mul N N.lt_succ_self) T.isMult b0⟩
    refine ⟨N + 1, l.pos, T.G N N.le_succ, l.rank, l.small, 𝔉, ov, fun τ v hv => ?_⟩
  all_goals
    obtain ⟨I, v', rg, bij, hv', w⟩ := C.Rec.Mx.dual_base T z hv
    obtain ⟨_, _, _, _, E, -⟩ := C.Rec.FT.FourierWeights.pair_of (T.mul N N.lt_succ_self) T.isMult z bij hv hv' one_ne_zero (by simpa only [one_smul] using w)
  · obtain ⟨t, tI, tv⟩ := exists_coverType_of_pair l E
    have r (σ : Emb p F.K) : (∃ i : Fin (0 + 1), t.I i = σ) ↔ σ = τ := by rw [tI]; exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
    refine ⟨t, 1, 1, norm_one, norm_one, fun σ => (r σ).trans (by simp), fun x m e _ => ?_⟩
    rw [one_pow, one_mul, one_smul, Leg.LocalFactorType.vec, ContinuousLinearMap.id_apply, Fld.localSchwartzFactor, if_neg Bool.false_ne_true]
    congr 1; exact funext fun σ => if_congr (r σ) rfl rfl
  · obtain ⟨t, rfl, rfl⟩ := exists_coverType_of_pair l E.symm
    obtain ⟨c, hc, val⟩ := (h𝔉 _ _ _ _ bij hv hv' w).value
    rw [F.unr.2.1, mul_one] at hc
    refine ⟨t, c⁻¹, -1, by simp [hc], by simp, fun σ => (rg σ).trans (by simp), fun x m e m0 => ?_⟩
    rw [val (F.ball x m) _ (C.Rec.LF.isSchwartz_indicator_ball _ (norm_pos_iff.2 (Nat.cast_ne_zero.2 m0))) fun σ => by
      rw [Set.range_const, Set.mem_singleton_iff]; split_ifs with h <;> simp only [h, iff_true, iff_false] <;> omega,
      Fin.sum_univ_one, if_pos rfl, ← Nat.cast_succ, zpow_natCast, smul_smul, ← mul_assoc, mul_assoc c⁻¹, ← mul_pow, neg_mul_neg, one_mul, one_pow,
      mul_one, inv_mul_cancel₀ (norm_ne_zero_iff.1 (ne_zero_of_eq_one hc)), one_smul, Leg.LocalFactorType.vec, Fld.localSchwartzFactor, if_pos rfl]
    congr 1; refine funext fun σ => (if_congr (rg σ) rfl rfl).trans ?_
    by_cases h : σ = τ <;> simp [h, add_comm]

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.Mx
