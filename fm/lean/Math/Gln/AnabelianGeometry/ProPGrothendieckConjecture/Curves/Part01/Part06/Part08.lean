import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial Topology
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition co_bd lt_sq_of_sub_one_le_mul co_re co_m eventually_pow_dvd_nhds_zero norm_pow_sub_le_inv_and_valuation_pow co_j co_M co_ap dvd_appr_one_of_dvd co_cl co_c2 characterValueIs ultrametric_norm_add_lt₇ ultrametric_norm_add_le₃ ultrametric_norm_sub_lt₄ norm_sub_le_of_norm_le_of_norm_le norm_pow_le_one_of_norm_le_one₃ norm_pow_sub_pow_le_norm_sub₇ norm_pow_sub_sub_pow_sub_pow_le exists_padicAlgCl_norm_sub_lt norm_mul_le_right_of_norm_le_one)
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_mem_Zg_image_Rw_eq_and_Mv {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {x s u : T.KK} {W : ValuationSubring T.KK} {N : Subfield T.KK} {n j k i c : ℕ} {J : Type} [Finite J]
    (hJ : Nat.card J = n) (n0 : ¬ p ∣ n) (tm : Tm T v x W s N n) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (sR : s ∈ OrdinaryDiscRegularFunctions T x W) {R : J → Set (Qb p)} {Q : (T.KK → ℂ_[p]) → Prop}
    (q : ∀ Φ ∈ OrdinaryTowerAutomorphisms T v N, Φ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W → ∀ z z', IsOrdinaryPointOver T v x W z → IsOrdinaryPointOver T v x W z' → MovesPointTo T x W Φ z z' → Q z → Q z') {η r : ℝ} {z₀ : T.KK → ℂ_[p]} (z0 : IsOrdinaryPointOver T v x W z₀) (z1 : z₀ u = 1)
    (c3 : ∀ z z', IsOrdinaryPointOver T v x W z → IsOrdinaryPointOver T v x W z' → ‖z s - z' s‖ = ‖z u ^ p ^ j - z' u ^ p ^ j‖) (hR : ∀ ω, ∀ w ∈ R ω, ‖w‖ = r ∧ ∀ w' ∈ R ω, ‖w' - w‖ < r) (hη : (p : ℝ) ^ (-η) < r) (r1 : r ≤ 1)
    (l : max ‖z₀ s‖ (p : ℝ)⁻¹ < (r ^ p ^ k) ^ p ^ j) (hr : ((r ^ p ^ k) ^ p ^ j) ^ (n * p ^ c * (p - 1)) = ((p : ℝ) ^ p ^ i)⁻¹) (cov : ∀ z, IsOrdinaryPointOver T v x W z → Q z → ∃ ω, ∃ w ∈ R ω, OrdinaryPointValueCondition T v x W k u η z w)
    {z : T.KK → ℂ_[p]} (a : IsOrdinaryPointOver T v x W z) (b : Q z) (ω : J) : ∃ Φ ∈ OrdinaryTowerAutomorphisms T v N, Φ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W ∧ ∃ z', ∃ w' ∈ R ω, OrdinaryPointValueCondition T v x W k u η z' w' ∧ Q z' ∧ MovesPointTo T x W Φ z z' := by
  obtain ⟨Φ, f1, f2, f3, g, f4, f5, f6⟩ := tm
  have it := exists_pow_fixes_Pc_smul_eq f1 f2 f4 (q Φ f1 f2.1) a b
  choose y y1 y2 y3 using fun t => (it t).2.2.2
  choose f w w1 w2 using fun t => cov _ (y1 t) (y2 t)
  have fs : ∀ t, (Φ ^ t) s = s := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ]; exact (congrArg (Φ ^ t : RingAut T.KK) f3).trans ih
  have ys : ∀ t, y t s = g ^ t • z s := fun t => by rw [← y3 t s sR, fs]
  obtain ⟨l1, l2⟩ := max_lt_iff.1 l
  have r0 : 0 ≤ r := le_trans (by positivity) hη.le
  have pt : ∀ z ω, ∀ w ∈ R ω, ∀ w' ∈ R ω, OrdinaryPointValueCondition T v x W k u η z w' → ‖z u ^ p ^ j - 1 - ((w : ℂ_[p]) ^ p ^ k) ^ p ^ j‖ < (r ^ p ^ k) ^ p ^ j := fun z ω w a w' a' h =>
    norm_pow_sub_one_sub_pow_pow_lt (fun ρ e => by simpa using norm_add_lt_of_lt_of_lt ((h.2 ρ e).trans_lt hη) ((hR ω w a).2 w' a')) ((hR ω w a).1.trans_le r1) r0 r1 l2
  have zs : ‖z s‖ = (r ^ p ^ k) ^ p ^ j := by
    obtain ⟨ω, w, a', h⟩ := cov z a b
    have e : ‖((w : ℂ_[p]) ^ p ^ k) ^ p ^ j‖ = (r ^ p ^ k) ^ p ^ j := by rw [norm_pow, norm_pow, PadicComplex.norm_extends, (hR ω w a').1]
    have e1 := r1_add ((pt z ω w a' w a' h).trans_eq e.symm)
    rw [add_sub_cancel, e, ← one_pow (p ^ j), ← z1, ← c3 z z₀ a z0] at e1
    rw [← e1, ← r1_add (l1.trans_eq e1.symm), sub_add_cancel]
  obtain ⟨o, o1, o2⟩ := f6 (z s) i c (zs ▸ hr)
  have inj : Function.Injective fun t : Fin n => f t := fun t t' e => Fin.ext (eq_of_norm_pow_smul_sub_pow_smul_lt n0 o1 (fun a h => by have := f5 a h; rwa [f4, ← map_sub, hc] at this) o2 t.2 t'.2 (by
    rw [← ys, ← ys, c3 _ _ (y1 _) (y1 _), zs]
    simpa using ultrametric_norm_sub_lt₄ (pt _ _ _ (w1 t) _ (w1 t) (w2 t)) (pt _ _ _ (w1 t) _ ((show f t = f t' from e) ▸ w1 t') (w2 t'))))
  obtain ⟨t, rfl⟩ := (inj.bijective_of_nat_card_le (by simp [hJ])).2 ω
  exact ⟨_, (it t).1, (it t).2.1, y t, w t, w1 t, w2 t, y2 t, g ^ (t : ℕ), (it t).2.2.1, y3 t⟩

theorem markedCoreLemma_of_sheetsToOrbit : LayersAreSmooth → OrdinaryKummerFormExists → OrdinaryDiscs → OrdinaryDiscPointsLemma → SheetsOfOneRadius → RemovalOfPoles → OrdinaryKummerRootsExist → OrdinaryDiscEquivariance → C2 → C3 → OrdinaryDiscAuxStatement → C4 → D5 → D6 → C7 → D8 → OrdinaryCharacterAtRoot → OrdinarySheetsToOrbit → MarkedCoreLemma := by
  intro _ _ _ _ _ _ _ eq _ c3 ss c4 c5 c6 c7 c8 ch eg p hp Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ m oy L0 ld hT1 hT2 W s co wv N V₀ m' e H e₀ n₀ A₀ C₀ md nc hw w1 w2 hz tm gc hH hn
  classical
  have r1 := R.r1_holds
  have r2 := R.r2_of r1
  have cl := R.cl_of r1 r2 R.loneTermRamifies_holds
  have c2 := R.c2_of r1 r2 R.loneTermRamifies_holds
  have x1 := C.x1_of r1 r2
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have n0 : n₀ ≠ 0 := fun h => hz.2.1 (h ▸ dvd_zero _)
  obtain ⟨t, t1, t2, -⟩ := oy.2.2.2.1 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  have cτ : Continuous τ := ld.1.comp (continuous_id.subtype_mk fun _ => trivial)
  have ce : Continuous e₀ := by obtain ⟨_, _, -, h, -⟩ := hz.2.2; exact h.1
  replace c3 := c3 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ co wv
  replace ss := ss p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ co wv
  replace c5 := c5 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ co wv V₀ m' e H e₀ n₀ A₀ C₀
  replace c6 := c6 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ co wv N
  replace c7 := c7 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ co wv
  replace ch := ch p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ co wv N
  replace c8 := c8 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ co wv 2
  replace eg := eg p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 N H
  obtain ⟨e₂, he⟩ := hw 1 2 two_ne_zero
  obtain ⟨F, F1⟩ : ∃ E : Y.Q → ℤ_[p], ∀ d : OrdinaryCyclicTowerLevel τ 2, E d = (e₂ d).toAdd := ⟨fun d => if h : d ∈ OrdinaryCyclicTowerLevel τ 2 then (e₂ ⟨d, h⟩).toAdd else 0, fun d => dif_pos d.2⟩
  have F2 : OrdinarySubgroupMapCondition (OrdinaryCyclicTowerLevel τ 2) F := ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp he.1).congr fun d => (F1 d).symm),
    fun a x b y => by rw [F1 ⟨a, x⟩, F1 ⟨b, y⟩, ← toAdd_mul, ← map_mul]; exact F1 (⟨a, x⟩ * ⟨b, y⟩)⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ q : Y.Q, q ^ p ^ A ∈ H := by
    obtain ⟨P, hP⟩ := exists_openNormalSubgroup_of_eventually_nhds_one₃ (R := (· ∈ H)) H.mem_nhds_one
    exact (exists_pow_pow_mem_of_isOpen_normal P.toSubgroup P.isOpen).imp fun _ h q => hP _ (h q)
  obtain ⟨V, V1, V2⟩ := ordinary_exists_not_pow_dvd_map_conj_sub gc H cτ
  obtain ⟨P, hP⟩ := exists_openNormalSubgroup_of_eventually_nhds_one₃ (R := fun d => d ∈ H ∧ d ∈ V ∧ (p : ℤ_[p]) ^ (A + 2) ∣ F d) (Eventually.and H.mem_nhds_one (Eventually.and V1 (eventually_pow_dvd_of_ordinarySubgroupMapCondition (isOpen_levelSubgroup_of_continuous cτ 2) F2 _)))
  have ti : ∀ d, d ∈ DistinguishedElements T v ↔ t d = 1 := fun d => by rw [← t2]; rfl
  have ik : ∀ b d, d ∈ OrdinaryLevelSet T v τ b ↔ d ∈ t.ker ⊓ OrdinaryCyclicTowerLevel τ b := fun b d => and_congr_left' (ti d)
  obtain ⟨k, k2, hk⟩ := exists_level_near_ker_inf_ker t1.1 cτ ((ti _).1 hT1) hT2 P
  obtain ⟨n, n1, n2⟩ := ((ss P).and (eventually_gt_atTop (p ^ (k + 1)))).exists
  obtain ⟨j, j1, j2, j3⟩ := co_j hp.out.one_lt k n
  obtain ⟨u, hu⟩ := (c3.2 j (by omega)).1
  obtain ⟨-, -, -, u1, u2, -⟩ := (c3.2 j (by omega)).2 u hu
  obtain ⟨z₀, u3, u4⟩ := (u1 1).1 (by simp)
  have u5 : max ‖z₀ s‖ (p : ℝ)⁻¹ < 1 := max_lt (u3.1.2.2 s co.2.1 co.2.2.2.1) (inv_lt_one_of_one_lt₀ p1)
  have : Finite (Y.Q ⧸ P.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ P.isOpen
  let I := {f : Y.Q ⧸ P.toSubgroup → ZMod p // (∀ a ∈ t.ker ⊓ OrdinaryCyclicTowerLevel τ k, (a ∈ P.toSubgroup → f a = 0) ∧ ∀ b ∈ t.ker ⊓ OrdinaryCyclicTowerLevel τ k, f (a * b : Y.Q) = f a + f b) ∧ ∃ a, t a = 1 ∧ τ a = 1 ∧ f a ≠ 0}
  let ε : I ⊕ Unit → Y.Q → ℕ := Sum.elim (fun f d => (f.1 d).val) fun _ d => (F d).appr 1
  have εP : ∀ ι, ∀ d ∈ OrdinaryLevelSet T v τ k, d ∈ P → p ∣ ε ι d := by
    rintro (f | ι) d a b
    · simp [ε, (f.2.1 d ((ik _ _).1 a)).1 b]
    · exact dvd_appr_one_of_dvd ((dvd_pow_self _ (by omega)).trans (hP d b).2.2)
  have AS : ∀ ι, ∃ y g a n', IsOrdinaryArtinSchreierCovering T v x ζ τ W j u (ε ι) y g a (a n') ∧ ‖a n'‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j) ∧ ¬ p ∣ n' ∧ (ι = .inr () → n' = 1) := by
    rintro (f | _)
    · obtain ⟨a, a1, a2, a3⟩ := f.2.2
      obtain ⟨y, g, a, n', b1, b2, b3⟩ := c7 P k j u (ε (.inl f)) j1 hu (fun a x => ⟨εP _ a x, fun b y => (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
        simpa [ε] using (f.2.1 a ((ik _ _).1 x)).2 b ((ik _ _).1 y))⟩) ⟨a, (ti _).2 a1, a2, fun h => a3 (by simpa [ε] using (ZMod.natCast_eq_zero_iff _ _).2 h)⟩
      exact ⟨y, g, a, n', b1, b3, b2, by simp⟩
    · obtain ⟨y, g, a, b1, b2⟩ := c8 j V₀ m' e e₂ F u le_rfl (by omega) nc he F1 w1 hu
      exact ⟨y, g, a, 1, b1, b2.trans (Real.rpow_le_rpow_of_exponent_le p1.le (by gcongr; exact p1.le)), by simpa using hp.out.ne_one, fun _ => rfl⟩
  choose y g a n' s1 s2 s3 s4 using AS
  obtain ⟨n₁, n3⟩ := Finite.exists_le n'
  obtain ⟨ϱ, hϱ⟩ := IsAlgClosed.exists_pow_nat_eq (ζ j - 1) (Nat.pos_of_ne_zero n0)
  obtain ⟨K₅, k1, δ, δ0, k3⟩ := c5 j u ϱ nc w1 w2 hz hu hϱ
  have := fun ι => (s1 ι).2.2.2.2.2.1
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮ϱ⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨K₁, k4, e₁, c4⟩ := c4 p Y T v D x fu hv hc xT dx ζ S gd hi hζ N ((Set.finite_range y).insert u).toFinset {W}
    (ℚ_[p]⟮ϱ⟯ ⊔ (K₅ ⊔ ⨆ ι, adjoin ℚ_[p] (Set.range (g ι) ∪ Set.range (a ι)))) md oy (by simpa using ⟨s, co⟩) inferInstance
  simp only [ge_iff_le, sup_le_iff, iSup_le_iff, adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at k4
  obtain ⟨e0, m₀, m1, m2⟩ : e₁ ≠ 0 ∧ ∃ m₀ : ℕ, n₀ * m₀ * (p ^ (j - 1) * (p - 1)) = e₁ ∧ HasValuationEq ϱ (m₀ / e₁) := by
    obtain ⟨_, _, _, _, ro, -⟩ := c4 0
    have e0 : e₁ ≠ 0 := fun h => ro.2.1.2.1 (by simp [h])
    obtain ⟨z, hz⟩ := (ro.2.2.2 _ k4.1).1 fun h => (hζ j).1.sub_one_ne_zero (Nat.one_lt_pow (by omega) hp.out.one_lt) (by rw [← hϱ, h, zero_pow n0])
    exact ⟨e0, exists_nat_mul_eq_of_pow_eq_primitiveRoot_sub_one (by omega) (hζ j).1 e0 hϱ hz⟩
  obtain ⟨i, i1, i2⟩ := iterateEquivariance_num n n₁ C₀ m1 e0 (by omega)
  obtain ⟨b₀, b6⟩ := exists_pow_lt_of_lt_one (show 0 < ((p : ℝ) ^ p ^ (i + 1))⁻¹ by positivity) u5
  obtain ⟨b, ⟨⟨b1, b2⟩, b3⟩, ⟨b4, b7⟩, b5⟩ := ((i2.and V2).and ((n1.and (eventually_ge_atTop (b₀ + C₀))).and (((tendsto_const_nhds (x := (p : ℝ) ^ (i + 1) / (p - 1) + (n + 3))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt p1)).eventually (ge_mem_nhds δ0)))).exists
  obtain ⟨c, hc'⟩ : ∃ c, c = b + A₀ - C₀ := ⟨_, rfl⟩
  have d0 := Nat.div_mul_cancel (Nat.gcd_dvd_right (p ^ i * m₀) (p ^ c - 1))
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := b2 _ _ _ c (by omega) rfl rfl d0
  obtain ⟨K, ϖ, Z, ρ, ro, zp, hZ⟩ := c4 (b - j)
  simp only [Set.Finite.mem_toFinset, Set.mem_insert_iff, or_imp, forall_and, Set.forall_mem_range, Finset.mem_singleton, forall_eq] at hZ
  obtain ⟨z1, z2, ⟨z3, z4⟩, z5, z6⟩ := hZ
  obtain ⟨β, β1, β2⟩ := (ro.2.2.2 _ k4.1).2
  obtain ⟨β3, β4⟩ := norm_pow_sub_le_inv_and_valuation_pow i m2 β2
  generalize (p ^ c - 1) / (p ^ i * m₀).gcd (p ^ c - 1) = d at *
  generalize p ^ i * m₀ = μ at *
  have ba := ro.2.1
  generalize e₁ * p ^ (b - j) = E' at d1 d2 d5 d6 d7 β4 ba
  obtain ⟨U, hU⟩ := (c3.2 b (by omega)).1
  obtain ⟨r, hr⟩ := b4 _ N hU
  obtain ⟨e₃, he₃⟩ := hw (p ^ i) b (by omega)
  let l : ↥(H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) →* Multiplicative ℤ_[p] := e₀.comp (Subgroup.inclusion inf_le_left) * (e₃.comp (Subgroup.inclusion inf_le_right)) ^ p ^ b
  have lc : Continuous l := (ce.comp (continuous_subtype_val.subtype_mk _)).mul ((he₃.1.comp (continuous_subtype_val.subtype_mk _)).pow _)
  have q0 : (0 : ℝ) < p ^ b := by positivity
  obtain ⟨Ψ, q1, q4, q5, q6⟩ := k3 K₁ k4.2.1 K e₁ ϖ i b U β e₃ l _ b1 ro hU β3 rfl (le_trans (by gcongr; linarith [n.cast_nonneg (α := ℝ)]) b5) he₃
    (fun d d₀ d₁ x y => by
      obtain rfl : d₀ = Subgroup.inclusion inf_le_left d := Subtype.ext x
      obtain rfl : d₁ = Subgroup.inclusion inf_le_right d := Subtype.ext y
      rfl)
  clear_value l
  rw [← hc'] at q6
  have o1 : ∀ ω : Qb p, ω ^ n₀ = 1 → ‖ω‖ = 1 := fun ω => r2_n1 n0
  have q2 : ∀ ω : Qb p, ω ^ n₀ = 1 → ∀ o, ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ ((C ω * Ψ).coeff o - t) (1 / (e₁ * p ^ (b - j))) := fun ω h o => by
    obtain ⟨t, a, b⟩ := (q1 o).2
    exact ⟨ω * t, Te_mul₂ (padicElementCondition_of_pow_eq_one hz.2.1 h) a, by rwa [ValuationAtLeast₂, coeff_C_mul, ← mul_sub, norm_mul, o1 ω h, one_mul]⟩
  obtain ⟨R₀, mo₀⟩ : ∃ R : _ → Set (Qb p), ∀ ω, ω ^ n₀ = 1 → IsModelPolynomialWithSmallRoots K E' c μ d (β ^ p ^ i) X (C ω * Ψ) (R ω) := ⟨_, fun ω h => ⟨by omega, fun o => ⟨by rw [coeff_X]; split_ifs <;> simp,
    by rw [coeff_C_mul]; exact mul_mem (ba.2.2.1 _ (padicElementCondition_of_pow_eq_one hz.2.1 h)) (q1 o).1, by rw [coeff_X]; split_ifs <;> simp, by
    obtain ⟨t, a, b⟩ := q2 ω h o
    simpa using r2_add (b.trans (c2_r1.2 (by positivity)).le) (c2_t1 a)⟩, by simp, by simp, by simp [o1 ω h, q4], by simp [o1 ω h, q5], pow_mem β1 _, β4, d2, d3, d0, d4, rfl⟩⟩
  let O : OpenSubgroup Y.Q := ⟨H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b, H.isOpen.inter (isOpen_levelSubgroup_of_continuous cτ b)⟩
  have n4 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast n0
  obtain ⟨cov, c6⟩ := c6 P.toOpenSubgroup O l j b c n₀ n μ d E' u U r K ϖ _ _ R₀ _ lc (fun d h => ⟨(hP d h.1).1, h.2⟩) (by omega)
    hu hU hr ba hz.1 hz.2.1 mo₀ (d5.trans_le (by exact_mod_cast (by omega : 1 ≤ n))) j2 (by
      obtain ⟨o, a, b⟩ := q6
      rw [mul_div_assoc, d1, mul_div_cancel₀ _ n4]
      exact ⟨o, a, fun a z ρ x y z' => (b a z ρ x y z').imp_left fun h h' => (h h').imp fun _ h => ⟨h.1, h.2.trans (prime_rpow_neg_le_rpow_neg_iff.2 (by
        rw [← add_div]; exact le_min b5 (by gcongr; exact le_min i1 j3)))⟩⟩) rfl
  obtain ⟨J, hJ, J1⟩ : ∃ J : Finset (Qb p), J.card = n₀ ∧ ∀ ω, ω ∈ J ↔ ω ^ n₀ = 1 := by
    have : NeZero n₀ := ⟨n0⟩
    obtain ⟨o, ho⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n₀
    exact ⟨_, ho.card_nthRootsFinset, fun ω => mem_nthRootsFinset (by omega) _⟩
  replace hJ : Nat.card J = n₀ := by simpa using hJ
  let R : J → _ := fun w => R₀ w
  have mo := fun w : J => mo₀ w ((J1 _).1 w.2)
  replace c6 := fun w : J => c6 w ((J1 _).1 w.2)
  let w₉ : J := ⟨1, (J1 _).2 (one_pow _)⟩
  replace r1 := fun w => r1 p K E' ϖ _ c μ d _ _ _ _ ba zp (mo w)
  replace r2 := fun w => r2 p K E' ϖ _ c μ d _ _ _ _ ba zp (mo w)
  replace x1 := fun w w' => x1 p K E' ϖ _ c μ d _ _ _ _ ba zp (mo w) _ _ _ (mo w')
  obtain ⟨μ0, -, μ1, -⟩ := c2_num ba (mo w₉)
  have μ2 : (0 : ℝ) < μ / E' / p ^ c := by positivity
  have μ3 : (μ / E' / p ^ c : ℝ) < μ / E' / (p ^ c - 1) := div_lt_div_of_pos_left μ0 (by linarith) (by linarith)
  have jb : j ≤ b := by omega
  have kb : ∀ d ∈ OrdinaryLevelSet T v τ b, d ∈ OrdinaryLevelSet T v τ k := fun d h => ⟨h.1, levelSubgroup_le_of_le₃ (by omega) h.2⟩
  have p2 : 1 < p ^ c := Nat.one_lt_pow (by omega) hp.out.one_lt
  have two : ∀ w w₀, ∃ w₁ ∈ R w, w₁ ≠ w₀ := fun w => Set.exists_ne_of_one_lt_ncard ((r1 w).1 ▸ p2)
  have nk : ∀ z w₀, OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b) z w₀ → ∀ κ ∈ OrdinaryLevelSet T v τ b, OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b) (z ∘ T.af κ) w₀ := fun z w₀ h κ hκ =>
    iterateEquivariance_nr h ((((c3.1 z h.1.1).2 h.1) κ).2 hκ.1) (congrArg z (act_eq_self_of_isOrdinaryLevelParameter (hζ j).1.1 hu jb hκ))
  have CH' : ∀ ι, ∃ o M A t, p ^ o * M ≤ e₁ ∧ ¬ p ∣ M ∧ t (n' ι) ≠ 0 ∧ ∀ w : J, HasRootOfUnityLeadingTerms K ϖ o M (1 / (e₁ * p ^ (b - j))) A (C w.1 * Ψ) t ∧
      ∀ (σ : Z) z w₀ κ, w₀ ∈ R w → ρ σ w₀ = w₀ → OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b) z w₀ → OrdinaryPointActionCondition T v x τ W r b σ z κ → characterValueIs (ρ σ) (A.eval w₀) (ε ι κ) := fun ι => by
    obtain ⟨o, M, a3, a4, x, y, a5⟩ := co_M ro ((k4.2.2 ι).2 _) (s1 ι).2.2.1 (s2 ι) (by omega) n2
    obtain ⟨A, t, a1, a2⟩ := ch P.toSubgroup j b n e₁ _ _ _ _ K₁ K ϖ _ _ _ _ _ _ jb hu hU hr ro (s1 ι) (fun d h => εP ι d (kb d h))
      (fun i => ⟨(k4.2.2 ι).1 i, (k4.2.2 ι).2 i⟩) x y j2 μ2
    have a6 := (a1 (n' ι)).2.2.2 (le_trans (by gcongr; exact n3 ι) d6)
    exact ⟨o, M, A, t, a4, a3, fun h' => by rw [h', zero_pow (pow_ne_zero _ hp.out.ne_zero), zero_sub, norm_neg, a5] at a6; exact a6.false, fun w =>
      ⟨fun o => ⟨(a1 o).1, (a1 o).2.1, (a1 o).2.2.1, q2 _ ((J1 _).1 w.2) o⟩, fun σ z w₀ κ x₁ x₂ x₃ x₄ Y' =>
      a2 σ (z1 σ) (ρ σ) z w₀ κ Y' (z6 σ) (z3 σ) (z4 σ ι) ((r1 w).2.1 w₀ x₁).1.le x₃ x₂ x₄⟩⟩
  have sep : ∀ w ι, ∀ w₀ ∈ R w, ∀ w₁ ∈ R w, w₁ ≠ w₀ → ∃ σ : Z, (∀ y ∈ R w, ρ σ y = y) ∧ ∀ z z' κ κ', OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b) z w₀ →
      OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b) z' w₁ → OrdinaryPointActionCondition T v x τ W r b σ z κ → OrdinaryPointActionCondition T v x τ W r b σ z' κ' → ¬ (p : ℤ) ∣ ε ι κ' - ε ι κ := fun w ι w₀ x₀ w₁ x₁ x₂ => by
    obtain ⟨o, M, A, t, a2, a1, a6, a7⟩ := CH' ι
    obtain ⟨_, ⟨σ, rfl⟩, a8, a9⟩ := co_cl cl ba zp (mo w) β1 (n := n' ι) (fun k h => d7 o M k a2 a1 (h.trans (n3 ι))) (a7 w).1 (s3 ι) a6 x₀ x₁ x₂
    exact ⟨σ, a8, fun z z' κ κ' y₀ y₁ y₂ y₃ => a9 _ _ ((a7 w).2 σ z _ κ x₀ (a8 _ x₀) y₀ y₂) ((a7 w).2 σ z' _ κ' x₁ (a8 _ x₁) y₁ y₃)⟩
  refine ⟨O, fun d h => h.1, l, eg P b A (p ^ c) J l (fun _ => W) (fun _ => s) (fun _ => U) _ (fun _ => r) Z ((MulAction.toPermHom _ (Qb p)).comp ρ) R
    (fun _ => OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b)) {F} lc (fun d h => (hP d h).1) hH (fun d h => (hk d ((ik _ _).1 (kb d h))).imp fun d' h => ⟨(ti _).2 h.1, h.2⟩) hA ?_ (fun w w' => ?_) p2
    (by rintro _ rfl; exact ⟨Ad_anti (levelSubgroup_le_of_le₃ (by omega)) F2, fun d h _ => (hP d h).2.2⟩) ?_
    (fun γ _ x y => ?_) fun w => ⟨co, wv, hU, hr, (r1 w).1, fun σ => ⟨z1 σ, z2 σ, z5 σ, fun w' h w₀ x => ?_⟩, fun w₀ x₀ => ⟨(c6 w w₀ x₀).1, fun w₁ => ⟨fun x₁ => ?_, ?_⟩,
      fun z hz => ⟨hz.1, fun w₁ x₁ z' hz' => ⟨fun h => ((c6 w w₀ x₀).2 z hz).2.1 z' (h ▸ hz'), ?_⟩, nk z w₀ hz, fun σ z' x y => pointValueCondition_of_movesPointTo hz x y hu.2.2.1 (z3 σ) (z6 σ w₀),
        ((c6 w w₀ x₀).2 z hz).2.2⟩, fun ε' x y w₁ x₁ x₂ => ?_, fun w' ne y₀ x₁ hst => ?_⟩⟩⟩
  · have h : Y.nn (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) * p ^ C₀ = n₀ * p ^ A₀ * (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b).index := hn O fun d h => h.1
    rw [hJ, show p ^ b = p ^ C₀ * p ^ (b - C₀) by rw [← pow_add]; congr 1; omega, show p ^ c = p ^ A₀ * p ^ (b - C₀) by rw [← pow_add]; congr 1; omega, ← mul_assoc, h]
    ring
  · obtain ⟨w₀, x₀, -⟩ := two w 0
    obtain ⟨z, a1⟩ := (c6 w w₀ x₀).1
    obtain ⟨z, -, a1, a2, -⟩ := ((c6 w w₀ x₀).2 z a1).2.2
    have a3 : ((((p : ℝ) ^ (-(μ / E' / p ^ c : ℝ))) ^ p ^ (b - j)) ^ p ^ j) ^ (n₀ * p ^ c * (p - 1)) = ((p : ℝ) ^ p ^ (i + 1))⁻¹ := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      rw [← pow_mul _ (p ^ (b - j)), ← pow_add, Nat.sub_add_cancel jb, prime_rpow_neg_pow, prime_rpow_neg_pow, d1, Real.rpow_neg (by linarith), ← Real.rpow_natCast _ (p ^ (i + 1))]
      push_cast [Nat.cast_sub hp.out.one_le]
      congr 2
      field_simp
    obtain ⟨Φ, f1, f2, z', w₁, f3, f4, f5, f6⟩ := exists_mem_Zg_image_Rw_eq_and_Mv (Q := IsOrdinarySimpleZero T v D x ζ W s l) (R := R) hJ hz.2.1 tm hc ⟨1, one_ne_zero, by
        rw [one_smul]; exact isIntegral_algebraMap (x := (⟨s, Subring.subset_closure co.2.1⟩ : Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W)))⟩
      (fun Φ f1 f2 z z' a a' f3 => by
        obtain ⟨g, f4, -⟩ := id f3
        exact (((eq p Y T v D x fu hv hc xT dx ζ O gd hi hζ N W s g Φ f1 co f4).2 W s z co f2 a.1).2 z' f3 a'.1.1).2.1 l lc) u3 u4 (fun z z' a a' => (u2 z z' a a').1)
      (fun ω w a => ⟨((r1 ω).2.1 w a).1, fun w' a' => by
        by_cases h : w' = w
        · rw [h, sub_self, norm_zero]; positivity
        · rw [((r1 ω).2.1 w a).2.2 w' a' h]; exact prime_rpow_neg_lt_rpow_neg_iff.2 μ3⟩)
      (prime_rpow_neg_lt_rpow_neg_iff.2 (μ3.trans ((lt_div_iff₀ q0).2 (((div_mul_eq_mul_div _ _ _).trans_lt d5).trans_le (le_add_of_nonneg_left n.cast_nonneg))))) (c2_r1.2 μ2).le
      (lt_of_pow_lt_pow_left₀ _ (by positivity) (((pow_le_pow_of_le_one (by positivity) u5.le (by
        have := Nat.lt_pow_self (n := c) hp.out.one_lt
        have := Nat.mul_le_mul (Nat.mul_le_mul_right (p ^ c) (Nat.pos_of_ne_zero n0)) (show 1 ≤ p - 1 by have := hp.out.two_le; omega)
        omega)).trans_lt b6).trans_eq a3.symm)) a3
      (fun z a a' => by obtain ⟨ω, h, h'⟩ := cov z a a'; exact ⟨⟨ω, (J1 _).2 h⟩, h'⟩) a1.1 a2 w'
    exact ⟨Φ, f1, f2, z, z', w₀, x₀, w₁, f3, 1, one_mem _, a1, f4, a2, f5, by rw [map_one]; exact f6⟩
  · obtain ⟨w₀, x₀, -⟩ := two w₉ 0
    obtain ⟨w₁, x₁, x₂⟩ := two w₉ w₀
    obtain ⟨σ, a5, a6⟩ := sep w₉ (.inr ()) w₀ x₀ w₁ x₁ x₂
    have kp : ∀ w₀ ∈ R w₉, ∃ z κ, OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b) z w₀ ∧ OrdinaryPointActionCondition T v x τ W r b σ z κ := fun w₀ x₀ => by
      obtain ⟨z, hz⟩ := (c6 w₉ w₀ x₀).1
      obtain ⟨z', x, y⟩ := (z5 σ).2 z hz.1
      obtain ⟨κ, x', y'⟩ := ((c6 w₉ w₀ x₀).2 z hz).2.1 z' (pointValueCondition_of_movesPointTo hz x y hu.2.2.1 (z3 σ) (by rw [z6, a5 _ x₀]))
      exact ⟨z, κ, hz, x', z', x, y, y'⟩
    obtain ⟨z, κ, y₀, y₁⟩ := kp w₀ x₀
    obtain ⟨z', κ', y₂, y₃⟩ := kp w₁ x₁
    by_contra! h
    exact a6 z z' κ κ' y₀ y₂ y₁ y₃ (dvd_sub (Int.natCast_dvd_natCast.2 (dvd_appr_one_of_dvd (h _ rfl _ y₃.1))) (Int.natCast_dvd_natCast.2 (dvd_appr_one_of_dvd (h _ rfl _ y₁.1))))
  · obtain ⟨G, k', o, a1, a2, a3, a4, a5, a6⟩ := b3 γ x y
    exact ⟨G, k', o, ⟨a1, mem_levelSubgroup_of_map_eq_one a2⟩, a3, a4, a5, fun d h _ => a6 d (hP d h).2.1⟩
  · exact (congrArg (· w₀) (map_pow ρ σ p)).trans ((x1 w w').1 (ρ σ) h w₀ x)
  · obtain ⟨_, ⟨σ, rfl⟩, h⟩ := (r2 w w₀ x₀).1 w₁ x₁
    exact ⟨σ, h⟩
  · rintro ⟨σ, rfl⟩
    exact c2_orb (mo w) (ρ σ) x₀
  · rintro ⟨κ, a1, a2⟩
    obtain ⟨z₁, a3, a4, a5, -⟩ := ((c6 w w₀ x₀).2 _ (nk z w₀ hz κ a1)).2.2
    obtain ⟨z₂, -, a6, -, a7⟩ := ((c6 w w₁ x₁).2 _ hz').2.2
    obtain ⟨d, a8, a9⟩ := (((c3.2 b (by omega)).2 _ hU).2.2.2.2.1 z₁ z₂ a4.1 a6.1).2 (a7 z₁ (((hr z' hz'.1).2.2.2.2 _ a2).2.2.1 _ a3) a5)
    exact ((c6 w w₀ x₀).2 z₂ (iterateEquivariance_nr (nk z₁ w₀ a4 d a8) a6.1 (a9 _ hu.2.2.1))).1 w₁ x₁ a6
  · simp only [ik] at x y
    obtain ⟨f, a1, a2⟩ := exists_additive_extension_on_quotient (I := t.ker ⊓ OrdinaryCyclicTowerLevel τ b) (P := P.toSubgroup) (J := t.ker ⊓ OrdinaryCyclicTowerLevel τ k) (fun d h => (hk d h).imp fun d' h => ⟨⟨h.1, mem_levelSubgroup_of_map_eq_one h.2.1⟩, h.2.2⟩) ε' x
    obtain ⟨d, a3, a4⟩ := y
    obtain ⟨d', a5, a6, a7⟩ := hk d ⟨a3.1, levelSubgroup_le_of_le₃ (by omega) a3.2⟩
    obtain ⟨σ, a8, a9⟩ := sep w (.inl ⟨f, a2, d', a5, a6, by rwa [← QuotientGroup.eq.2 a7, a1 d a3]⟩) w₀ x₀ w₁ x₁ x₂
    exact ⟨σ, a8, fun z z' κ κ' y₀ y₁ y₂ y₃ h => a9 z z' κ κ' y₀ y₁ y₂ y₃ (by
      show (p : ℤ) ∣ ((f κ').val : ℕ) - ((f κ).val : ℕ)
      rw [a1 _ ((ik _ _).1 y₂.1), a1 _ ((ik _ _).1 y₃.1), h, sub_self]
      exact dvd_zero _)⟩
  obtain ⟨w₁, x₂, x₃⟩ := two w w₀
  obtain ⟨_, ⟨σ₀, rfl⟩, rfl⟩ := (r2 w w₀ x₀).1 w₁ x₂
  have x₄ := c2_orb (mo w') (ρ σ₀) x₁
  have x₅ : ρ σ₀ y₀ ≠ y₀ := mt (hst σ₀).2 x₃
  have v2 := ((r1 w).2.1 w₀ x₀).2.2 _ x₂ x₃
  have v3 := (((r1 w').2.1 y₀ x₁).2.2 _ x₄ x₅).trans v2.symm
  obtain ⟨o, M, B, t', g2, g1, a5, a6⟩ := CH' (.inr ())
  rw [s4 _ rfl] at a5
  have v4 : ‖t' 1‖ = 1 := by
    obtain ⟨o, a, b⟩ := ((a6 w).1 1).2.1
    exact r2_n1 (N := p ^ o - 1) (by have := Nat.one_lt_pow a hp.out.one_lt; omega) (mul_left_cancel₀ a5 (by rw [mul_pow_sub_one (pow_ne_zero _ hp.out.ne_zero), b, mul_one]))
  obtain ⟨_, ⟨σ, rfl⟩, g6, g7⟩ := co_c2 c2 ba zp (mo w) (mo w') β1 (d7 o M 0 g2 g1 (by omega)) (a6 w).1 (a6 w').1 x₀ x₂ x₁ x₄
    ((x1 w w').2 _ x₀ _ x₁ (by rintro _ ⟨σ, rfl⟩; exact hst σ)) x₃ x₅ (by
      rw [HasValuationEq, ← mul_sub, norm_mul, v4, one_mul, ← v2]
      refine (r2_sub le_rfl v3.le).eq_of_not_lt fun h => ne (Subtype.ext (eq_of_pow_eq_one_of_norm_sub_lt_one hz.2.1 ((J1 _).1 w.2) ((J1 _).1 w'.2) ?_).symm)
      have := norm_sub_lt_one_of_norm_pow_div_add_lt_one (norm_sub_pow_div_add_coeff_one_lt_one ba (mo w) x₀ x₂ x₃) (norm_sub_pow_div_add_coeff_one_lt_one ba (mo w') x₁ x₄ x₅) ((mo w).2.1 1).2.2.2 h
      rwa [coeff_C_mul, coeff_C_mul, ← sub_mul, norm_mul, q5, mul_one] at this)
  exact ⟨_, rfl, σ₀, σ, g6, fun z κ hz dv => g7 _ _ _ _ ((a6 w).2 σ _ _ _ x₂ (g6 _ (.inl x₂)) (hz 0).1 (hz 0).2) ((a6 w).2 σ _ _ _ x₀ (g6 _ (.inl x₀)) (hz 1).1 (hz 1).2)
    ((a6 w').2 σ _ _ _ x₄ (g6 _ (.inr x₄)) (hz 2).1 (hz 2).2) ((a6 w').2 σ _ _ _ x₁ (g6 _ (.inr x₁)) (hz 3).1 (hz 3).2) (co_ap dv)⟩
end ProPGrothendieck.CurveTowers.A.P
