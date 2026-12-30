import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition PlacesInDistinctOrbits)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
theorem exists_scalar_norm_slightly_above_one {p : ℕ} [hp : Fact p.Prime] (o : p ≠ 2) {ζ : ℕ → Qb p} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {n : ℕ} (n0 : n ≠ 0) {c : ℝ} (c1 : 1 < c) :
    ∃ (i J : ℕ) (κ : Qb p), J ≡ 1 [MOD p - 1] ∧ J ≠ 0 ∧ κ = (p : Qb p)⁻¹ ^ n * (ζ (i + 2) - 1) ^ J ∧ 1 ≤ ‖κ‖ ∧ ‖κ‖ ≤ c ∧ ‖κ‖ ^ ((p - 1) * p ^ (i + 1)) = (p : ℝ) ^ ((p - 1) * n - 1) := by
  have p2 := hp.out.two_le
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := zero_lt_one.trans p1
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt c1).eventually_ge_atTop ((p : ℝ) ^ ((p - 1) * n - 1)))
  have z1 : ∀ n, ‖ζ (n + 1) - 1‖ ^ p ^ n = ‖ζ 1 - 1‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' p, pow_mul, ← ih]; congr 1; exact (U.norm_primitiveRoot_sub_one_bounds o z n).2.2
  have e := ProPGrothendieck.CurveTowers.C.norm_prime_eq_norm_primitiveRoot_sub_one_pow (p := p) (ζ := ζ 1) (by simpa using (z 1).1)
  rw [ProPGrothendieck.CurveTowers.C.norm_natCast_prime_eq_inv₂] at e
  have E0 : (p - 1) * p ^ (M + 1) ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ hp.out.ne_zero)
  have hJ : 1 + (p - 1) * (n * (p ^ (M + 1) - 1)) + ((p - 1) * n - 1) = n * ((p - 1) * p ^ (M + 1)) := by
    obtain ⟨P, hP⟩ : ∃ P, p ^ (M + 1) = P + 1 := ⟨_, (Nat.sub_add_cancel (Nat.pos_of_ne_zero (pow_ne_zero _ hp.out.ne_zero))).symm⟩
    obtain ⟨B, hB⟩ : ∃ B, (p - 1) * n = B + 1 := ⟨_, (Nat.sub_add_cancel (Nat.pos_of_ne_zero (mul_ne_zero (by omega) n0))).symm⟩
    rw [hP, Nat.add_sub_cancel, show (p - 1) * (n * P) = ((p - 1) * n) * P by ring, show n * ((p - 1) * (P + 1)) = ((p - 1) * n) * (P + 1) by ring, hB, Nat.add_sub_cancel]
    ring
  have k : ‖(p : Qb p)⁻¹ ^ n * (ζ (M + 2) - 1) ^ (1 + (p - 1) * (n * (p ^ (M + 1) - 1)))‖ ^ ((p - 1) * p ^ (M + 1)) = (p : ℝ) ^ ((p - 1) * n - 1) := by
    generalize 1 + (p - 1) * (n * (p ^ (M + 1) - 1)) = J at *
    have a : (‖ζ (M + 2) - 1‖ ^ J) ^ ((p - 1) * p ^ (M + 1)) = ((p : ℝ) ^ J)⁻¹ := by
      rw [← pow_mul, mul_comm J, pow_mul, mul_comm (p - 1), pow_mul, z1 (M + 1), ← e, inv_pow]
    rw [norm_mul, norm_pow, norm_pow, norm_inv, ProPGrothendieck.CurveTowers.C.norm_natCast_prime_eq_inv₂, inv_inv, mul_pow, a, ← pow_mul, ← hJ, pow_add, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ p0.ne'), one_mul]
  refine ⟨M, _, _, ?_, by omega, rfl, ?_, ?_, k⟩
  · simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  · by_contra h
    exact (k ▸ pow_lt_one₀ (norm_nonneg _) (not_le.1 h) E0).not_ge (one_le_pow₀ p1.le)
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (zero_le_one.trans c1.le) E0).1 (k ▸ hM _ ?_)
    have := (Nat.lt_pow_self hp.out.one_lt (n := M + 1))
    nlinarith [Nat.sub_pos_of_lt hp.out.one_lt]
theorem card_locallyConstantHom_eq_card_continuousHom {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H] {π : G →* H} (c : Continuous π) (s : Function.Surjective π) (q : ℕ) :
    Nat.card {l : H →* Multiplicative (ZMod q) // IsLocallyConstant l} = Nat.card {l : G →* Multiplicative (ZMod q) // Continuous l ∧ π.ker ≤ l.ker} := by
  refine Nat.card_congr (Equiv.ofBijective (fun l => ⟨l.1.comp π, l.2.continuous.comp c, fun d h => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 h, map_one]⟩) ⟨fun a b h => Subtype.ext (MonoidHom.ext (s.forall.2 fun d => DFunLike.congr_fun (congrArg Subtype.val h) d)), fun l => ?_⟩)
  obtain ⟨e, ce, he⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π l.1 c s l.2.1 fun d h => l.2.2 h
  exact ⟨⟨e, IsLocallyConstant.iff_continuous _ |>.2 ce⟩, Subtype.ext (MonoidHom.ext he)⟩
theorem point_valuation_lt_one_of_abv_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {W : ValuationSubring F} (P : IsSpecialFibrePoint₂ p v W) {a : F} (h : v a < 1) : W.valuation a < 1 :=
  (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (or_iff_not_imp_left.2 fun n i => by
    have := P.1 _ i
    rw [map_inv₀, inv_le_one₀ (v.pos n)] at this
    exact this.not_gt h)
theorem deriv_ne_zero_and_ne_zero_of_Pa {p : ℕ} [hp : Fact p.Prime] {R : CurveTowers.S.CharPTower p} (ok : R.IsUnramifiedOrdinary) {w y} (pa : R.IsParameterAtPlace w y) : R.d y ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨m, -, h⟩ := (CurveTowers.S.p2_of CurveTowers.S.p1_holds p R ⊤ hp.out ok).2.2 w y pa
  have : R.d y ≠ 0 := fun o => by simp [o] at h
  exact ⟨this, fun o => this (by rw [o, map_zero])⟩
theorem valuation_const_eq_one_of_Pl {p : ℕ} {R : CurveTowers.S.CharPTower p} {w : ValuationSubring R.E} (pl : IsPlaceTrivialOnConstants R.k w) {c : R.k} (h : c ≠ 0) : w.valuation (algebraMap R.k R.E c) = 1 :=
  (A.P.valuation_eq_one_iff_mem_inv_mem₃ _ _).2 ⟨(map_ne_zero _).2 h, pl.2 _ (isAlgebraic_algebraMap c), by rw [← map_inv₀]; exact pl.2 _ (isAlgebraic_algebraMap _)⟩
structure ResidueMapGraph {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
    (V : Fin (r + 1) → ValuationSubring T.KK) (R : CurveTowers.S.CharPTower p) (ρ : Y.Q →* R.F) (C : Fin (r + 1) → ValuationSubring R.E) (G : Subring (T.KK × R.E)) : Prop where
  ok : R.IsUnramifiedOrdinary
  gv : X.HasTwoPoleForms R C
  rc : Continuous ρ
  rs : Function.Surjective ρ
  rk : ∀ d, ρ d = 1 ↔ d ∈ DistinguishedElements T v
  le : ∀ b y, (b, y) ∈ G → v b ≤ 1 ∧ (y ≠ 0 → v b = 1 ∧ (b⁻¹, y⁻¹) ∈ G) ∧ ∀ b', (b', y) ∈ G ↔ v (b' - b) < 1
  ac : ∀ b y d, (b, y) ∈ G → (T.af d b, ρ d • y) ∈ G
  dr : ∀ b y, (b, y) ∈ G → (∀ d ∈ DistinguishedElements T v, T.af d b = b) → (D b, R.d y) ∈ G ∧ ∀ d ∈ DistinguishedElements T v, T.af d (D b) = D b
  up : ∀ y, R.IsFixedBySubgroup₆ ⊤ y → ∃ b ∈ fx (Qb p) T.af ⊤, (b, y) ∈ G
  dn : ∀ b, v b ≤ 1 → (∀ d ∈ DistinguishedElements T v, T.af d b = b) → ∃ y, (b, y) ∈ G
  ct : ∀ c : R.k, ∃ c' : Qb p, (algebraMap _ _ c', algebraMap _ _ c) ∈ G
  pt : ∀ w, IsPlaceTrivialOnConstants R.k w → ∃ W, IsSpecialFibrePoint₂ p v W ∧ (∀ b y, (b, y) ∈ G → (b ∈ W ↔ y ∈ w)) ∧ (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V 0) ↔ ∃ q, w = ρ q • C 0)
  lo : ∀ (U : OpenNormalSubgroup Y.Q) m, DistinguishedElements T v ⊆ U → m ∈ X.LogFormsWithPolesInOrbits R (U.toSubgroup.map ρ) C ⊤ → ∃ a, (a, m) ∈ G ∧ (∀ d ∈ DistinguishedElements T v, T.af d a = a) ∧ HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup a fun i q => ¬ X.IsRegularFormAt R (ρ q • C i) m
theorem exists_residueMapGraph (bf : CuspidalFrameLemma) (p0 : P0) : ForAllCuspidalTowers fun p _ Y T v D x ζ _ r S V => ∃ (R : CurveTowers.S.CharPTower p) (ρ : Y.Q →* R.F) (C : Fin (r + 1) → ValuationSubring R.E) (G : Subring (T.KK × R.E)), ResidueMapGraph T v D x ζ S V R ρ C G := by
  intro p hp Y T v D x fl na cv xm dx ζ γ r S V hζ mk
  obtain ⟨iv, -, gd, -⟩ := bf p Y T v D x fl na cv xm dx ζ γ r S V hζ mk
  obtain ⟨R, A₀, f, ρ, C, ok, gv, hA, h0, ρc, ρs, ρk, eq, f0, of, lo⟩ := p0 p Y T v D x fl na cv xm dx ζ γ r S V hζ mk
  have ir : ∀ d, ρ d = 1 ↔ d ∈ DistinguishedElements T v := fun d => Set.ext_iff.1 ρk d
  obtain ⟨G, hG, g⟩ := A.P.exists_graph_of_residue_map na A₀ f (fun a => ((hA _).1 a.2).1) h0 fun a k o => (hA _).2 ⟨by rw [map_inv₀, o, inv_one], fun d i => by rw [map_inv₀, ((hA _).1 k).2 d i]⟩
  have gA : ∀ a : A₀, (a.1, f a) ∈ G := fun a => (hG _ _).2 ⟨a, rfl, by simp⟩
  have un : ∀ {b y y'}, (b, y) ∈ G → (b, y') ∈ G → y = y' := fun {b y y'} k o => by_contra fun n => by simpa using ((g _ _ (A.P.pair_sub_mem k o)).2.1 (sub_ne_zero.2 n)).1
  refine ⟨R, ρ, C, G, ok, gv, ρc, ρs, ir, g, fun b y d k => ?_, fun b y k o => ?_, fun y h => ?_, fun b h o => ⟨_, gA ⟨b, (hA _).2 ⟨h, o⟩⟩⟩, fun c => ?_, fun w pl => ?_, fun U m i h => ?_⟩
  · obtain ⟨a, rfl, l⟩ := (hG _ _).1 k
    refine (hG _ _).2 ⟨⟨T.af d a, (hA _).2 ⟨(iv _ _).trans_le ((hA _).1 a.2).1, fun i h => ?_⟩⟩, (eq a _).1 d rfl, by rwa [← iv d, map_sub] at l⟩
    have := ((hA _).1 a.2).2 (d⁻¹ * i * d) ((ir _).1 (by simp [(ir i).2 h]))
    conv_rhs => rw [← this]
    rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  · let O : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer _ b).comap T.af, T.lin.2 b⟩
    obtain ⟨d1, d2⟩ := (gd O o).1.2.2.2.2 b ((tower_mem_fixedField_iff T _ _).2 fun _ o => o)
    rw [dx, map_one, mul_one] at d2
    have d3 : ∀ d ∈ DistinguishedElements T v, T.af d (D b) = D b := fun d i => (tower_mem_fixedField_iff T _ _).1 d1 d (o d i)
    let a : A₀ := ⟨b, (hA _).2 ⟨(g _ _ k).1, o⟩⟩
    rw [un k (gA a), ← (eq a ⟨_, (hA _).2 ⟨d2.trans (g _ _ k).1, d3⟩⟩).2 rfl]
    exact ⟨gA ⟨_, _⟩, d3⟩
  · obtain ⟨a, m, rfl⟩ := (f0 y).1 h
    exact ⟨a, m, gA a⟩
  · obtain ⟨a, c', e, h⟩ := (f0 _).2.1 ⟨c, rfl⟩
    exact ⟨c', e ▸ h ▸ gA a⟩
  · obtain ⟨W, P, hW, z⟩ := of w pl
    refine ⟨W, P, fun b y k => ?_, z⟩
    obtain ⟨a, rfl, l⟩ := (hG _ _).1 k
    rw [← hW, ← add_mem_cancel_left (P.2.1 _ l) (y := a.1), sub_add_cancel]
  · obtain ⟨a, e, l⟩ := lo U m i h
    exact ⟨a, e ▸ gA a, ((hA _).1 a.2).2, l⟩
namespace ResidueMapGraph
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
  {V : Fin (r + 1) → ValuationSubring T.KK} {R : CurveTowers.S.CharPTower p} {ρ : Y.Q →* R.F} {C : Fin (r + 1) → ValuationSubring R.E} {G : Subring (T.KK × R.E)} (F : ResidueMapGraph T v D x ζ S V R ρ C G)
include F
theorem un {b y y'} (h : (b, y) ∈ G) (k : (b, y') ∈ G) : y = y' := by_contra fun n => by simpa using ((F.le _ _ (A.P.pair_sub_mem h k)).2.1 (sub_ne_zero.2 n)).1
theorem dv {b y b' y'} (h : (b, y) ∈ G) (k : (b', y') ∈ G) (n : y' ≠ 0) : (b / b', y / y') ∈ G := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact A.P.mul_mem_graph h ((F.le _ _ k).2.1 n).2
theorem zp {b y} (h : (b, y) ∈ G) (n : y ≠ 0) (m : ℤ) : (b ^ m, y ^ m) ∈ G := by
  cases m with
  | ofNat m => simpa using A.P.pair_pow_mem₂ h m
  | negSucc m =>
    simp only [zpow_negSucc]
    exact ((F.le _ _ (A.P.pair_pow_mem₂ h (m + 1))).2.1 (pow_ne_zero _ n)).2
theorem fi {b y} (h : (b, y) ∈ G) (m : b ∈ fx (Qb p) T.af ⊤) : R.IsFixedBySubgroup₆ ⊤ y := F.rs.forall.2 fun d _ => F.un (by
  have := F.ac _ _ d h
  rwa [(tower_mem_fixedField_top_iff T _).1 m d] at this) h
theorem z0 {b} (h : (b, (0 : R.E)) ∈ G) : v b < 1 := by simpa using ((F.le _ _ (zero_mem G : ((0 : T.KK), (0 : R.E)) ∈ G)).2.2 b).1 h
variable {L : IntermediateField (Qb p) T.KK} {W : ValuationSubring T.KK} {w : ValuationSubring R.E} (P : IsSpecialFibrePoint₂ p v W) (gw : ∀ b y, (b, y) ∈ G → b ∈ L → (b ∈ W ↔ y ∈ w))
include P gw
theorem lt {b y} (h : (b, y) ∈ G) (m : b ∈ L) : W.valuation b < 1 ↔ w.valuation y < 1 := by
  by_cases n : y = 0
  · subst n
    simpa using point_valuation_lt_one_of_abv_lt_one P (F.z0 h)
  have := (F.le _ _ h).2.1 n
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, gw _ _ this.2 (inv_mem m), or_iff_right n, or_iff_right fun e => by simpa [e] using this.1]
omit P in
theorem vl {b y b' y'} (h : (b, y) ∈ G) (m : b ∈ L) (h' : (b', y') ∈ G) (m' : b' ∈ L) (n : y' ≠ 0) : W.valuation b ≤ W.valuation b' ↔ w.valuation y ≤ w.valuation y' := by
  have b0 : b' ≠ 0 := fun e => by simpa [e] using ((F.le _ _ h').2.1 n).1
  rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 b0)), ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n)), ← map_div₀, ← map_div₀, W.valuation_le_one_iff, w.valuation_le_one_iff, gw _ _ (F.dv h h' n) (div_mem m m')]
theorem ua (hL : L = fx (Qb p) T.af ⊤) {b y} (pa : R.IsParameterAtPlace w y) (h : (b, y) ∈ G) (m : b ∈ L) : IsParameterAt L W b :=
  ⟨m, (F.lt P gw h m).2 pa.2.2.1, fun a ma la => by
    obtain ⟨z, hz⟩ := F.dn a (P.1 _ ((W.valuation_le_one_iff _).1 la.le)) fun d _ => (tower_mem_fixedField_top_iff T _).1 (hL ▸ ma) d
    exact (F.vl gw hz ma h m (deriv_ne_zero_and_ne_zero_of_Pa F.ok pa).2).2 (pa.2.2.2 _ ((F.lt P gw hz ma).1 la))⟩
theorem pa (hL : L = fx (Qb p) T.af ⊤) {s} (u : IsParameterAt L W s) (pl : IsPlaceTrivialOnConstants R.k w) : ∃ y, (s, y) ∈ G ∧ R.IsParameterAtPlace w y := by
  obtain ⟨y0, p0⟩ := ((CurveTowers.S.p1_holds p R ⊤ hp.out F.ok).1 w pl).1
  obtain ⟨b0, m0, h0⟩ := F.up y0 p0.2.1
  rw [← hL] at m0
  have n0 := (deriv_ne_zero_and_ne_zero_of_Pa F.ok p0).2
  have v0 := ((F.le _ _ h0).2.1 n0).1
  have l0 := u.2.2 b0 m0 ((F.lt P gw h0 m0).2 p0.2.2.1)
  have s1 := P.1 _ ((W.valuation_le_one_iff _).1 u.2.1.le)
  obtain ⟨y, hy⟩ := F.dn s s1 fun d _ => (tower_mem_fixedField_top_iff T _).1 (hL ▸ u.1) d
  have b1 : b0 ≠ 0 := fun e => by simp [e] at v0
  have s0 : s ≠ 0 := fun e => by
    rw [e, map_zero, le_zero_iff, map_eq_zero] at l0
    exact b1 l0
  have yn : y ≠ 0 := fun e => by
    have := P.1 _ ((W.valuation_le_one_iff (b0 / s)).1 (by rw [map_div₀]; exact div_le_one_of_le₀ l0 zero_le))
    rw [map_div₀, v0, div_le_one (v.pos s0)] at this
    exact this.not_gt (F.z0 (e ▸ hy))
  exact ⟨y, hy, pl, F.fi hy (hL ▸ u.1), (F.lt P gw hy u.1).1 u.2.1, fun a o => (p0.2.2.2 a o).trans ((F.vl gw h0 m0 hy u.1 yn).1 l0)⟩
omit P gw
theorem om {ξ} (rg : ProPGrothendieck.CurveTowers.G.ReducesToRegularForm v D (fx (Qb p) T.af ⊤) ξ)
    (hz : ∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt (fx (Qb p) T.af ⊤) W s → W.valuation (ξ / D s) < 1 → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V 0)) :
    ∃ ω, R.IsFixedBySubgroup₆ ⊤ ω ∧ ∀ w s, R.IsParameterAtPlace w s → PlaceCondition R ⊤ ![C 0] w → w.valuation (ω / R.d s) = 1 := by
  have key : ∀ w y, R.IsParameterAtPlace w y → ∃ W b, IsSpecialFibrePoint₂ p v W ∧ (∀ b y, (b, y) ∈ G → (b ∈ W ↔ y ∈ w)) ∧ (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V 0) ↔ ∃ q, w = ρ q • C 0) ∧ (D b, R.d y) ∈ G ∧ IsParameterAt (fx (Qb p) T.af ⊤) W b := fun w y pa => by
    obtain ⟨W, P, gw, z⟩ := F.pt w pa.1
    obtain ⟨b, m, h⟩ := F.up y pa.2.1
    exact ⟨W, b, P, gw, z, (F.dr _ _ h fun d _ => (tower_mem_fixedField_top_iff T _).1 m d).1, F.ua P (fun b y h _ => gw b y h) rfl pa h m⟩
  obtain ⟨y0, p0⟩ := ((CurveTowers.S.p1_holds p R ⊤ hp.out F.ok).1 _ (F.gv.1 0).1).1
  obtain ⟨W, b, P, -, -, hd, u⟩ := key _ y0 p0
  have v1 : v ξ ≤ 1 := by
    have := P.1 _ (rg.2 W b P u)
    rwa [map_div₀, ((F.le _ _ hd).2.1 (deriv_ne_zero_and_ne_zero_of_Pa F.ok p0).1).1, div_one] at this
  obtain ⟨ω, hω⟩ := F.dn ξ v1 fun d _ => (tower_mem_fixedField_top_iff T _).1 rg.1 d
  refine ⟨ω, F.fi hω rg.1, fun w y pa o => ?_⟩
  obtain ⟨W, b, P, gw, z, hd, u⟩ := key w y pa
  have q := F.dv hω hd (deriv_ne_zero_and_ne_zero_of_Pa F.ok pa).1
  refine le_antisymm ((w.valuation_le_one_iff _).2 ((gw _ _ q).1 (rg.2 W b P u))) (not_lt.1 fun l => ?_)
  obtain ⟨q', e⟩ := z.1 (hz W b P u ((F.lt (L := ⊤) P (fun b y h _ => gw b y h) q trivial).2 l))
  exact o.2 0 (ρ q') trivial e.symm
end ResidueMapGraph
end ProPGrothendieck.CurveTowers.W
