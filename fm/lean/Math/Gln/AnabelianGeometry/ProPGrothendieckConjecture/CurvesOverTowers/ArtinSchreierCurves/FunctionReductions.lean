import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.DegreeFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.ReducedCurve

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {κ : ArtinSchreierExponent₂ p} {X : ClosedCurveField p} (U : CurveWithCusps X) (v : SheetVertexData X) (r : Qb p → PrimeFieldAlgClosure p)
def IsDivisorReductionOfExponent (w : X.Ω) (E : ArtinSchreierPoint₂ κ →₀ ℤ) : Prop := ∃ (k : ℕ) (W : Fin k → X.ValuationRings) (n : Fin k → ℤ) (x : Fin k → ArtinSchreierPoint₂ κ), E = ∑ i, Finsupp.single (x i) (n i) ∧ (∀ i, W i ∈ v.P ∧ (x i).1 = (r (v.S (W i)), r (X.ev (W i) v.y)) ∧
  (W i).valuation w = (W i).valuation (v.t - X.c (X.ev (W i) v.t)) ^ n i ∧ ∀ j, ∀ s ∈ U.J, s • W i = W j → i = j) ∧ ∀ W' ∈ v.P, W'.valuation w = 1 ∨ ∃ i, ∃ s ∈ U.J, s • W i = W'
def IsReducedArtinSchreierClass (ξ : AddChar RatModInt₂ (Qb p)) (h : X.Au → RatModInt₂) (c : ArtinSchreierClassGroup κ) : Prop := ∃ (w : _) (E : ArtinSchreierPoint₂ κ →₀ ℤ), w ≠ 0 ∧ (∀ s ∈ U.J, s w = X.c (ξ (h s)) * w) ∧ IsDivisorReductionOfExponent U v r w E ∧ c = E
end
variable {p : ℕ} [Fact p.Prime] {κ : ArtinSchreierExponent₂ p} {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {a b : Qb p} {W : X.ValuationRings} {s : X.Au} {w : X.Ω} {x : ArtinSchreierPoint₂ κ}
structure VertexSubgroupDataOfExponent (κ : ArtinSchreierExponent₂ p) (A U : CurveWithCusps X) (v : SheetVertexData X) (χ : X.Au → ZMod N) (r : Qb p → PrimeFieldAlgClosure p) (H : Subgroup X.Au) : Prop where
  hp : p ≠ 2
  hm : A.IsHomExtendedByZero (pure 0) χ
  le : A.IsCoveringWithSameCusps U
  ke : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0
  vx : IsArtinSchreierVertexOfOrder A κ.ν v χ
  rd : IsResidueReductionMap p r
  eH : ∀ s, s ∈ H ↔ s ∈ A.J ∧ p • χ s = 0
theorem s2_mk (hp : p ≠ 2) (hm : A.IsHomExtendedByZero (pure 0) χ) (le : A.IsCoveringWithSameCusps U) (ke : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0) (vx : IsArtinSchreierVertexOfOrder A κ.ν v χ) (rd : IsResidueReductionMap p r) : ∃ H, VertexSubgroupDataOfExponent κ A U v χ r H :=
  ⟨⟨⟨⟨{s ∈ A.J | p • χ s = 0}, fun a c => ⟨mul_mem a.1 c.1, by rw [hm.1 _ a.1 _ c.1, smul_add, a.2, c.2, add_zero]⟩⟩, one_mem _, by simp [map_one_eq_zero_of_hom hm]⟩, fun a => ⟨inv_mem a.1, by rw [vertexHom_map_inv hm a.1, smul_neg, a.2, neg_zero]⟩⟩, hp, hm, le, ke, vx, rd, fun _ => Iff.rfl⟩
def vR (v : SheetVertexData X) (r : Qb p → PrimeFieldAlgClosure p) (W : X.ValuationRings) (x : ArtinSchreierPoint₂ κ) : Prop := W ∈ v.P ∧ x.1 = (r (v.S W), r (X.ev W v.y))
variable {H : Subgroup X.Au} (h : VertexSubgroupDataOfExponent κ A U v χ r H)
include h
namespace VertexSubgroupDataOfExponent
theorem sh : IsSheetOverDisc X v.t ∅ H v.V v.ρ v.b := (Set.ext h.eH : (H : Set X.Au) = _) ▸ h.vx.2.2.1
theorem uh : U.J ≤ H := fun s j => (h.eH s).2 ⟨h.le.1.1 j, by simp [((h.ke s).1 j).2]⟩
theorem lh : H ≤ X.PointwiseFixingSubgroup (insert v.t X.ConstantField₃) := fun s j => l1_le h.vx.2.1 ((h.eH s).1 j).1
theorem un (k : W ∈ v.P) : ∀ s ∈ X.PointwiseFixingSubgroup (insert v.t X.ConstantField₃), s • W = W → s ∈ U.J := fun s g e => h.le.1.2.2 W k.1.1 (h.vx.2.2.2.1 W k).1 s ((h.eH s).1 (h.sh.2.2.2.2 s g W k (e.symm ▸ k))).1 e
theorem yj (j : s ∈ U.J) : s v.y = v.y := (h.vx.2.2.2.2.2 s (h.le.1.1 j) ((h.eH s).1 (h.uh j)).2).1 ((h.ke s).1 j).2
theorem mv (j : s ∈ H) (k : W ∈ v.P) : s • W ∈ v.P ∧ X.ev (s • W) v.t = X.ev W v.t := by
  have g := mem_Fx_insert_Cs_iff.1 (h.lh j)
  refine ⟨⟨smul_mem_PP_of_mem_Fx_insert_Cs (h.lh j) k.1, ?_⟩, by rw [← ev_smul_apply_of_fixes_c k.1.1 g.2 k.1.2.1, g.1]⟩
  rw [← h.sh.2.2.1 s j, ev_smul_apply_of_fixes_c k.1.1 g.2 (s0_val h.sh W k.1).1]; exact k.2
theorem yn (k : W ∈ v.P) : ‖v.S W‖ ≤ 1 ∧ ‖X.ev W v.y‖ ≤ 1 ∧ ∃ x, vR (κ := κ) v r W x := by
  have a : v.S W ∈ unitBallSubring₃ p := norm_ev_sub_div_le_one h.sh k.1
  have l := (h.vx.2.2.2.1 W k).2.2
  have c : X.ev W v.y ∈ unitBallSubring₃ p := not_lt.1 fun q : 1 < ‖X.ev W v.y‖ => by
    have := s2_nr (pow_mem a κ.ν) l
    have u := lt_self_pow₀ q (Fact.out : p.Prime).one_lt
    rw [norm_sub_eq_max_of_norm_ne_norm (norm_pow (X.ev W v.y) p ▸ u.ne')] at this
    exact q.not_ge (le_of_max_le_right this)
  refine ⟨a, c, ⟨_, ?_⟩, k, rfl⟩
  exact (by rw [map_sub, map_pow]; rfl : _ = unitBallReduction h.rd (⟨_, c⟩ ^ p - ⟨_, c⟩)).trans (((s2_eq h.rd (sub_mem (pow_mem c p) c) (pow_mem a κ.ν)).2 l).trans (map_pow (unitBallReduction h.rd) ⟨_, a⟩ κ.ν))
theorem ad {j : ℕ} (n : ‖b‖ ≤ 1) (l : ‖a - b - j‖ < 1) : r a = r b + j := by
  have m := (unitBallSubring₃ p).add_mem n (natCast_mem _ j)
  rw [sub_sub] at l
  exact ((s2_eq h.rd (s2_nr m l) m).2 l).trans ((map_add (unitBallReduction h.rd) ⟨b, n⟩ (j : unitBallSubring₃ p)).trans (congrArg _ (map_natCast _ j)))
theorem tr (j : s ∈ H) (n : s ∉ U.J) : ∃ i : ℕ, (i : PrimeFieldAlgClosure p) ≠ 0 ∧ ∀ W ∈ v.P, r (X.ev (s • W) v.y) = r (X.ev W v.y) + i :=
  ((h.vx.2.2.2.2.2 s ((h.eH s).1 j).1 ((h.eH s).1 j).2).2 fun z => n ((h.ke s).2 ⟨((h.eH s).1 j).1, z⟩)).imp fun i q => ⟨mt (CharP.cast_eq_zero_iff _ p i).1 q.1, fun W k => h.ad (h.yn k).2.1 (q.2 W k)⟩
theorem su (x : ArtinSchreierPoint₂ κ) : ∃ W, vR (κ := κ) v r W x := by
  obtain ⟨a, n, e⟩ := h.rd.2.2 x.1.1
  obtain ⟨W, k, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h.sh n
  obtain ⟨y, -, q⟩ := (h.yn k).2.2
  obtain ⟨s, j, z, ne⟩ := h.vx.2.2.2.2.1
  have j := (h.eH s).2 ⟨j, z⟩
  obtain ⟨i, i0, t⟩ := h.tr j fun u => ne ((h.ke s).1 u).2
  have it (m : ℕ) : r (X.ev (s ^ m • W) v.y) = y.1.2 + m * i := by
    induction m with
    | zero => simp [q]
    | succ m ih => rw [pow_succ', mul_smul, t _ (h.mv (pow_mem j m) k).1, ih]; push_cast; ring
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p (PrimeFieldAlgClosure p)).1 ((Subfield.mem_bot_iff_pow_eq_self (PrimeFieldAlgClosure p) p (x := (x.1.2 - y.1.2) / i)).2 (by
    rw [div_pow, show (i : PrimeFieldAlgClosure p) ^ p = i from map_natCast (frobenius _ p) i, sub_pow_char]; congr 1
    linear_combination x.2 - y.2 + congrArg (· ^ κ.ν) (e.symm.trans (congrArg Prod.fst q).symm)))
  refine ⟨_, (h.mv (pow_mem j (m % p).toNat) k).1, Prod.ext (by rw [← e, SheetVertexData.S, (h.mv (pow_mem j _) k).2]) ?_⟩
  rw [it, ← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (Int.emod_nonneg _ (NeZero.ne _)), ← CharP.intCast_eq_intCast_mod (PrimeFieldAlgClosure p) p, hm, div_mul_cancel₀ _ i0, add_sub_cancel]
def T : Subring (X.Ω × Rb κ) where
  carrier := {z | (∀ s ∈ U.J, s z.1 = z.1) ∧ ∀ W x, vR (κ := κ) v r W x → z.1 ∈ W ∧ ‖X.ev W z.1‖ ≤ 1 ∧ r (X.ev W z.1) = a0_ev x z.2}
  one_mem' := ⟨by simp, fun W x k => by simp [placeValue_one k.1.1.1, h.rd.1]⟩
  zero_mem' := ⟨by simp, fun W x k => by simpa [place_ev_zero k.1.1.1] using show r 0 = 0 from map_zero (unitBallReduction h.rd)⟩
  mul_mem' a c := ⟨fun s j => by simp [a.1 s j, c.1 s j], fun W x k => by
    obtain ⟨a1, a2, a3⟩ := a.2 W x k; obtain ⟨c1, c2, c3⟩ := c.2 W x k
    rw [Prod.fst_mul, place_ev_mul k.1.1.1 a1 c1, Prod.snd_mul, map_mul, ← a3, ← c3]; exact ⟨mul_mem a1 c1, (unitBallSubring₃ p).mul_mem a2 c2, (h.rd.2.1 _ _ a2 c2).2.1⟩⟩
  add_mem' a c := ⟨fun s j => by simp [a.1 s j, c.1 s j], fun W x k => by
    obtain ⟨a1, a2, a3⟩ := a.2 W x k; obtain ⟨c1, c2, c3⟩ := c.2 W x k
    rw [Prod.fst_add, place_ev_add k.1.1.1 a1 c1, Prod.snd_add, map_add, ← a3, ← c3]; exact ⟨add_mem a1 c1, (unitBallSubring₃ p).add_mem a2 c2, (h.rd.2.1 _ _ a2 c2).1⟩⟩
  neg_mem' a := ⟨fun s j => by simp [a.1 s j], fun W x k => by
    obtain ⟨a1, a2, a3⟩ := a.2 W x k
    rw [Prod.fst_neg, place_ev_neg k.1.1.1 a1, Prod.snd_neg, map_neg, ← a3]; exact ⟨neg_mem a1, (unitBallSubring₃ p).neg_mem a2, map_neg (unitBallReduction h.rd) ⟨_, a2⟩⟩⟩
theorem tc (n : ‖a‖ ≤ 1) : (X.c a, algebraMap (PrimeFieldAlgClosure p) (Rb κ) (r a)) ∈ h.T := ⟨fun s j => (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh j))).2 a, fun W x k => by
  rw [placeValue_const k.1.1.1]; exact ⟨c_mem_valuationSubring k.1.1.1 a, n, ((AdjoinRoot.lift_of _).trans (eval_C ..)).symm⟩⟩
theorem ty : (v.y, a1_Y) ∈ h.T := ⟨fun _ => h.yj, fun W x k => ⟨(h.vx.2.2.2.1 W k.1).2.1, (h.yn k.1).2.1, by simp [a1_Y, a0_ev, k.2]⟩⟩
omit h in
theorem es (k : W ∈ v.P) : X.c v.ρ⁻¹ * (v.t - X.c (X.ev v.V v.t)) ∈ W ∧ X.ev W (X.c v.ρ⁻¹ * (v.t - X.c (X.ev v.V v.t))) = v.S W :=
  have a := sub_mem k.1.2.1 (c_mem_valuationSubring k.1.1 (X.ev v.V v.t))
  ⟨mul_mem (c_mem_valuationSubring k.1.1 _) a, by rw [place_ev_c_mul k.1.1 _ a, place_ev_sub k.1.1 k.1.2.1 (c_mem_valuationSubring k.1.1 _), placeValue_const k.1.1, inv_mul_eq_div]; rfl⟩
theorem ts : (X.c v.ρ⁻¹ * (v.t - X.c (X.ev v.V v.t)), a1_S) ∈ h.T := ⟨fun s j => by simp only [map_mul, map_sub, mem_Fx_insert_Cs_iff.1 (h.lh (h.uh j))], fun W x k => by
  rw [(es k.1).2]; exact ⟨(es k.1).1, (h.yn k.1).1, by simp [a1_S, a0_ev, k.2]⟩⟩
theorem th (j : ∀ s ∈ H, s w = w) (m : ∀ W ∈ v.P, w ∈ W ∧ ‖X.ev W w‖ ≤ 1) : w ∈ h.T.map (RingHom.fst _ _) := by
  obtain ⟨g, hg⟩ := exists_polynomial_approx_on_sheet h.hp h.vx.1 h.sh h.lh j m one_half_pos
  have c := norm_coeff_le_of_norm_eval_le g (M := 1) fun z n => by
    obtain ⟨W, k, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h.sh n
    exact s2_nr (m W k).2 (((norm_sub_rev _ _).trans_le (hg W k)).trans_lt one_half_lt_one)
  obtain ⟨z, a, e⟩ : aeval (X.c v.ρ⁻¹ * (v.t - X.c (X.ev v.V v.t))) g ∈ h.T.map (RingHom.fst _ _) := by
    rw [aeval_eq_sum_range]; exact sum_mem fun i _ => Algebra.smul_def (g.coeff i) (_ : X.Ω) ▸ mul_mem ⟨_, h.tc (c i), rfl⟩ (pow_mem (Subring.mem_map.2 ⟨_, h.ts, rfl⟩) i)
  refine ⟨(w, z.2), ⟨fun s k => j s (h.uh k), fun W x k => ⟨(m W k.1).1, (m W k.1).2, ((s2_eq h.rd (m W k.1).2 (a.2 W x k).2.1).2 ?_).trans (a.2 W x k).2.2⟩⟩, rfl⟩
  rw [show z.1 = _ from e, (aeval_mem_and_ev_aeval k.1.1.1 (es k.1).1 g).2, (es k.1).2]; exact (hg W k.1).trans_lt one_half_lt_one
theorem tu (j : ∀ s ∈ U.J, s w = w) (m : ∀ W ∈ v.P, w ∈ W ∧ ‖X.ev W w‖ ≤ 1) : ∃ g, (w, g) ∈ h.T := by
  classical
  obtain ⟨ι, _, ⟨i1⟩, q, σ, hq, σ1, hσ⟩ := exists_transversal_perm_action H U.J ⟨mt (Subgroup.relIndex_eq_zero_of_le_right h.lh) ((kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X h.hp).2.2 v.t U.J h.vx.1 (h.uh.trans h.lh) (l1_cs U).2).1⟩
  have cq {w} (m : ∀ W ∈ v.P, w ∈ W ∧ ‖X.ev W w‖ ≤ 1) i W (k : W ∈ v.P) : q i w ∈ W ∧ X.ev W (q i w) = X.ev ((q i)⁻¹ • W) w ∧ X.ev W (q i w) ∈ unitBallSubring₃ p :=
    have a := m _ (h.mv (inv_mem (hq i)) k).1
    have c := (inv_smul_mem_places_and_eval_eq (h.lh (hq i)) k.1).2.2 a.1
    ⟨c.1, c.2, c.2 ▸ a.2⟩
  have ym W (k : W ∈ v.P) := And.intro (h.vx.2.2.2.1 W k).2.1 (h.yn k).2.1
  have t (n : ℕ) : ∑ i, q i (w * v.y ^ n) ∈ h.T.map (RingHom.fst _ _) := by
    have c := cq (w := w * v.y ^ n) fun W k => ⟨mul_mem (m W k).1 (pow_mem (ym W k).1 n), by rw [place_ev_mul k.1.1 (m W k).1 (pow_mem (ym W k).1 n), place_ev_pow k.1.1 (ym W k).1]; exact (unitBallSubring₃ p).mul_mem (m W k).2 (pow_mem (ym W k).2 n)⟩
    refine h.th (fun s k => ?_) fun W k => ⟨sum_mem fun i _ => (c i W k).1, place_ev_sum k.1.1 _ _ (fun i _ => (c i W k).1) ▸ (unitBallSubring₃ p).sum_mem fun i _ => (c i W k).2.2⟩
    rw [map_sum, ← Equiv.sum_comp (σ s) fun i => q i _]
    refine Finset.sum_congr rfl fun i _ => (q (σ s i)).symm_apply_eq.1 ?_
    have a := (hσ s k i _).1 rfl
    exact (map_mul ((q (σ s i))⁻¹ * s * q i) _ _).trans (by rw [map_pow, j _ a, h.yj a])
  obtain ⟨z, a, e⟩ : ∑ i, q i w * (1 - (q i v.y - v.y) ^ (p - 1)) ∈ h.T.map (RingHom.fst _ _) := by
    convert sub_mem (t 0) (sum_mem (t := Finset.range (p - 1 + 1)) fun n _ => mul_mem (t n) (mul_mem (pow_mem (Subring.neg_mem _ (x := v.y) (Subring.mem_map.2 ⟨_, h.ty, rfl⟩)) (p - 1 - n)) (natCast_mem _ ((p - 1).choose n)))) using 1
    simp only [Finset.sum_mul, map_mul, map_pow, pow_zero, mul_one, mul_sub, Finset.sum_sub_distrib, sub_eq_add_neg (q _ _) v.y, add_pow, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  refine ⟨z.2, j, fun W x k => ⟨(m W k.1).1, (m W k.1).2, Eq.trans ?_ (a.2 W x k).2.2⟩⟩
  have i0 : q (σ (q i1)⁻¹ i1) ∈ U.J := by simpa using (hσ _ (inv_mem (hq i1)) i1 _).1 rfl
  generalize σ (q i1)⁻¹ i1 = i at i0
  let R := ((unitBallSubring₃ p).comap (placeValueRingHom k.1.1.1))
  let φ : R →+* PrimeFieldAlgClosure p := (unitBallReduction h.rd).comp ((placeValueRingHom k.1.1.1).restrict R _ fun _ m => m)
  let Z : R := ∑ i, ⟨⟨_, (cq m i W k.1).1⟩, (cq m i W k.1).2.2⟩ * (1 - (⟨⟨_, (cq ym i W k.1).1⟩, (cq ym i W k.1).2.2⟩ - ⟨⟨_, (ym W k.1).1⟩, (ym W k.1).2⟩) ^ (p - 1))
  have : z.1 = Z.1.1 := e.trans (by simp [Z])
  rw [this]
  show _ = φ Z
  simp only [Z, map_sum, map_mul, map_sub, map_pow, map_one]
  show _ = ∑ i, r (X.ev W (q i w)) * (1 - (r (X.ev W (q i v.y)) - r (X.ev W v.y)) ^ (p - 1))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun i' _ ne => ?_, j _ i0, h.yj i0, sub_self, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), sub_zero, mul_one]
  obtain ⟨n, n0, c⟩ := h.tr (inv_mem (hq i')) fun u => ne (by simpa [σ1, eq_comm] using (hσ 1 (one_mem _) i i').2 (by simpa using mul_mem u i0))
  rw [(cq ym i' W k.1).2.1, c W k.1, add_sub_cancel_left, mul_right_cancel₀ n0 (((pow_sub_one_mul (NeZero.ne p) _).trans (map_natCast (frobenius (PrimeFieldAlgClosure p) p) n)).trans (one_mul _).symm), sub_self, mul_zero]
end VertexSubgroupDataOfExponent
end ProPGrothendieck.CurvesOverTowers.N
