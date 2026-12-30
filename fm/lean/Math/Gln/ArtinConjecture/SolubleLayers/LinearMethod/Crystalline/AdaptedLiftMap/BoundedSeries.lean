import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves.BoundedSeries
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk GalAux Tilt
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R n : Type} [NormedCommRing R] [Algebra (Unr p) R]
  [hR : Coef p R] [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ : weil K} {δ : weil K → R}
  {S : Type} [NormedCommRing S] [Algebra (Unr p) S] (F : Type) [NormedField F] [Algebra (Unr p) F] [Coef p F]

theorem bdd_map {f : R →+* S} (h : IsHom p f) {s : ℕ → R} (b : ∃ M, ∀ i, ‖s i‖ ≤ M) : ∃ M, ∀ i, ‖f (s i)‖ ≤ M := by
  obtain ⟨M, hM⟩ := b
  obtain ⟨C, C0, a, a0, b, b0, hol⟩ := h.holder
  exact ⟨max (C * M ^ a) (C * M ^ b), fun i => le_max_iff.2 ((hol (s i)).imp
    (fun h => h.trans (by gcongr; exact hM i)) fun h => h.trans (by gcongr; exact hM i))⟩

variable (hΦ : IsFrob Φ) (V : K.fixingSubgroup →ₜ* Matrix n n R) (hV : ∀ g i j, ‖V g i j‖ ≤ 1) (hρ : ∀ w, ρ w = δ w • V (weilToGalois w))
include hΦ hV hρ

theorem exists_series (h : Coh ρ) : ∃ (a₀ : weil K → n → R) (a : weil K → ℕ → n → R), (∀ w, ∃ M, ∀ i, ‖a w i‖ ≤ M) ∧
    ∀ {f : R →+* F} {η} (k : Over f ρ η) {r : K.fixingSubgroup →ₜ* Matrix n n F},
      (∀ w, r (weilToGalois w) = η w) → ‖f (δ Φ - 1)‖ < 1 → ∃ y ∈ cocycles r, ofGal η y = k.map h ∧
        ∀ w j, HasSum (fun i => f (δ Φ - 1) ^ i * f (a w i j)) (f (a₀ w j) - y (weilToGalois w) j) := by
  obtain ⟨c, hc, rfl⟩ := Coh.exists_cls h
  choose Q le v eq using exists_solve_le (r := V) (ρ := V.comp weilToGalois) (fun _ => rfl) zero_le_one (fun _ => hV _) hΦ.1
  simp only [one_mul] at le
  have tv (w x) : tw ρ w x = δ w • tw (V.comp weilToGalois) w x := by ext; simp [tw_apply, hρ, Finset.smul_sum, mul_smul]
  have nv (w x J) : ‖ν J (tw (V.comp weilToGalois) w x)‖ ≤ ‖ν J (w.1 • x)‖ :=
    le_trans (le_of_eq (by congr 1; ext; simp [tw_apply])) ((mat_le zero_le_one (hV (weilToGalois w)) (ν J (w.1 • x))).trans_eq (one_mul _))
  obtain ⟨b, b0, bs⟩ : ∃ b : ℕ → n → Per p R, b 0 = c Φ ∧ ∀ i, b (i + 1) = -(b i + Q (b i)) := ⟨Nat.rec _ fun _ b => -(b + Q b), rfl, fun _ => rfl⟩
  have bb (i J) : ‖ν J (b i)‖ ≤ ‖ν J (b 0)‖ := antitone_nat_of_succ_le (f := fun k => ‖ν J (b k)‖)
    (fun k => by rw [bs, map_neg, norm_neg, map_add]; exact le_add le_rfl (le _ J)) (Nat.zero_le i)
  have bd (i J) : ‖ν J (Q (b i))‖ ≤ ‖ν J (b 0)‖ := (le _ J).trans (bb i J)
  refine ⟨fun w => co 1 (c w), fun w i => co 1 (cob ρ (Q (b i)) w), fun w => ?_, fun {f η} k r h' lt => ?_⟩
  · refine ⟨‖δ w‖ * ‖ν (.pure (deg w.1)) (b 0)‖ + ‖ν (.pure 0) (b 0)‖, fun i => ?_⟩
    have := co_le (x := cob ρ (Q (b i)) w) (.pure 0) 1
    rw [basis_one, gw_one_eq_one, mul_one] at this
    refine this.trans ?_
    rw [cob_apply, map_sub, tv]
    refine norm_sub_le_of_le ((ν_smul _ _).trans (mul_le_mul_of_nonneg_left ((nv _ _ _).trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)) (norm_nonneg _))) (bd i _)
    rw [ν_apply, Pi.smul_apply, ← Ann.mor_res (J := .pure (deg w.1)) w.1 fun s h => by simp [NonemptyInterval.mem_pure.1 h]]
    exact (Ann.norm_mor_le _ _ _).trans ((norm_le_pi_norm (ν _ (Q (b i))) j).trans (bd i _))
  have eY : f (δ Φ) = f (δ Φ - 1) + 1 := by simp
  generalize f (δ Φ - 1) = Y at *
  obtain ⟨L, hL, cm⟩ : ∃ L : (n → Per p R) →SL[f] n → Per p F, (∀ x, L x = fun i => Per.map k.hom (x i)) ∧ ∀ w x, tw η w (L x) = L (tw ρ w x) :=
    ⟨k.mor.F, fun _ => rfl, fun w x => (k.mor.comm w x).symm⟩
  obtain ⟨x, sx⟩ := summable_map L bd lt
  obtain ⟨s, sb⟩ := summable_map L bb lt
  have sol := (hasSum_err (ρ := η) (Φ := Φ) sb sx).unique ((((hasSum_nat_add_iff' 1).2 sb).map pr continuous_nonconstPart).congr_fun fun i => by
    rw [Function.comp_apply, ← sub_eq_zero, ← map_sub, ← pr_cst_eq_zero (p := p) fun j => Y ^ i * (Y + 1) * f (v (b i) j), map_smul, cm, tv]
    congr 1; ext j
    have := congr(Per.map k.hom ($(eq (b i)) j))
    rw [cst_apply, Per.map_algebraMap] at this
    simp [← this, hL, bs, eY, Algebra.smul_def]; ring)
  rw [map_sub pr s, map_sub pr s, sub_right_inj, Finset.sum_range_one, eq_comm, ← sub_eq_zero, ← map_sub, nonconstPart_apply, sub_eq_zero, pow_zero, one_smul, b0] at sol
  have mem := k.mem hc
  have mp : k.map (cls _ c) = _ := k.map_cls hc
  rw [← funext fun w => hL (c w)] at mem mp
  obtain ⟨z, cz, e, hz⟩ := main_of (q := fun _ _ => 0) continuous_const h' mem.1 (fun v w => by rw [map_zero]; exact sub_eq_zero.2 (mem.2 v w).symm) hΦ sol
  have coc : z ∈ cocycles r := ⟨cz, fun v w => (sub_eq_zero.1 (e v w)).symm⟩
  refine ⟨z, coc, (mp.trans ((cls_eq_iff mem (gal_mem h' coc)).2 ⟨x, funext fun w => (sub_sub_cancel (L (c w)) _).symm.trans (congrArg _ (hz w))⟩)).symm, fun w j => ?_⟩
  have := (sx.mapL (tw η w)).sub sx
  rw [← cob_apply, ← sub_sub_cancel (L (c w)) (cob _ x w), hz] at this
  simp only [map_smul, cm] at this
  simpa [co, hL, cob_apply, coef_map, mul_sub] using
    ((Pi.hasSum.1 this j).map (Per.res (.pure 0)) (Per.continuous_res _)).mapL (Ann.coef 1)

theorem exists_values (weak : Weak (δ Φ - 1)) (h : Coh ρ) : ∃ u : weil K → n → R,
    ∀ {f : R →+* F} {η} (k : Over f ρ η) {r : K.fixingSubgroup →ₜ* Matrix n n F},
      (∀ w, r (weilToGalois w) = η w) → ‖f (δ Φ - 1)‖ < 1 → ∃ y ∈ cocycles r, ofGal η y = k.map h ∧ ∀ w j, y (weilToGalois w) j = f (u w j) := by
  obtain ⟨a₀, a, bd, H⟩ := exists_series F hΦ V hV hρ h
  choose s bs es using fun w j => weak (a w · j) ((bd w).imp fun _ h i => (norm_le_pi_norm _ j).trans (h i))
  refine ⟨fun w j => a₀ w j - s w j 0, fun {f η} k r hr lt => (H k hr lt).imp fun y => .imp_right (.imp_right fun sum w j => ?_)⟩
  generalize δ Φ - 1 = Y at *
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).zero_mul_isBoundedUnder_le (g := fun i => f (s w j i))
    (isBoundedUnder_of (bdd_map k.hom (bs w j)))).const_sub (f (s w j 0))
  rw [sub_zero] at this
  rw [map_sub, tendsto_nhds_unique (this.congr fun n => ?_) (sum w j).tendsto_sum_nat, sub_sub_cancel]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, es, map_sub, map_mul]; ring

end ArtinSoluble.L.Crys.CrystallineNaturality
