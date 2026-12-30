import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part35

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition PlacesInDistinctOrbits)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
theorem smul_finsum_quotient_out_smul {F E : Type} [Group F] [AddCommMonoid E] [DistribMulAction F E] (U : Subgroup F) (P : E) (hP : ∀ γ ∈ U, γ • P = P) (g : F) : g • ∑ᶠ q : F ⧸ U, q.out • P = ∑ᶠ q : F ⧸ U, q.out • P := by
  rw [← DistribMulAction.toAddMonoidHom_apply, AddMonoidHom.map_finsum_of_injective _ (MulAction.injective g)]
  refine finsum_eq_of_bijective (g • ·) (MulAction.bijective g) fun q => ?_
  obtain ⟨h, k⟩ := QuotientGroup.mk_out_eq_mul U (g * q.out)
  have : g • q = ((g * q.out : F) : F ⧸ U) := by
    conv_lhs => rw [← q.out_eq']
    rfl
  rw [this, k, mul_smul, mul_smul, hP _ h.2]
  rfl
theorem inv_prime_pow_smul_mem_scaled {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {𝓧 : ℝ → Set K} (h : ∀ ρ > 0, ∀ ξ, ξ ∈ 𝓧 ρ ↔ (p : K) * ξ ∈ 𝓧 (ρ / p)) (n : ℕ) {ρ : ℝ} {ξ : K} (r0 : 0 < ρ) (m : ξ ∈ 𝓧 ρ) :
    ((p : Qb p)⁻¹ ^ n) • ξ ∈ 𝓧 ((p : ℝ) ^ n * ρ) := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have pk : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap (Qb p) K)]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  induction n with
  | zero => simpa using m
  | succ n ih =>
    rw [pow_succ' (p : Qb p)⁻¹, mul_smul, pow_succ' (p : ℝ), mul_assoc]
    refine (h _ (by positivity) _).2 ?_
    rwa [Algebra.smul_def, map_inv₀, map_natCast, mul_inv_cancel_left₀ pk, mul_div_cancel_left₀ _ p0.ne']
namespace ResidueMapGraph
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
  {V : Fin (r + 1) → ValuationSubring T.KK} {R : CurveTowers.S.CharPTower p} {ρ : Y.Q →* R.F} {C : Fin (r + 1) → ValuationSubring R.E} {G : Subring (T.KK × R.E)} (F : ResidueMapGraph T v D x ζ S V R ρ C G)
  (na : IsNonarchimedean v)
include F
theorem fz {U' : Subgroup R.F} {m} (h : ∃ f, R.IsFixedBySubgroup₆ U' f ∧ m = R.d f / f) : ∀ γ ∈ U', γ • m = m := by
  obtain ⟨f, h, rfl⟩ := h
  intro γ o
  rw [smul_div₀', ← F.ok.2.2.2.2.2.1, h γ o]
theorem l1 {U : OpenNormalSubgroup Y.Q} {U' : Subgroup R.F} (hU : U.toSubgroup.map ρ = U') (iU : DistinguishedElements T v ⊆ U) {m} (h : m ∈ X.LogFormsWithPolesInOrbits R U' ![C 0] ⊤) :
    ∃ a Q, (a, m) ∈ G ∧ (∀ d ∈ DistinguishedElements T v, T.af d a = a) ∧ HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup a Q ∧ ∀ i q, Q i q → i = 0 := by
  subst hU
  obtain ⟨a, h1, h2, h3⟩ := F.lo U m iU ⟨h.1, fun w o => h.2 w ⟨o.1, fun i => by rw [Subsingleton.elim i 0]; exact o.2 0⟩⟩
  exact ⟨a, _, h1, h2, h3, fun k q o => by_contra fun n => o (h.2 _ ⟨CurveTowers.S.place_smul_group_element _ (F.gv.1 k).1, fun u δ _ e => by
    rw [Subsingleton.elim u 0] at e
    exact n ((F.gv.1 0).2 k ((ρ q)⁻¹ * δ) trivial (by rw [mul_smul, inv_smul_eq_iff]; exact e)).symm⟩)⟩
section
variable {U : OpenNormalSubgroup Y.Q} {U' : Subgroup R.F} (hU : U.toSubgroup.map ρ = U') (iU : DistinguishedElements T v ⊆ U) {𝓧 : ℝ → Set T.KK} {e : ℕ}
  (m2 : ∀ m m' m'' Q Q' Q'', ∀ b ≤ e, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m Q → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m' Q' → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m'' Q'' → (∀ i q, Q' i q ∨ Q'' i q → i = 0) →
    (∃ ξ ∈ 𝓧 1, v (ξ ^ p ^ b - m ^ (p ^ b - 1) * m') < 1) ∧ ∀ k J, 2 ≤ k → J ≡ 1 [MOD p - 1] → J ≠ 0 →
      ∃ ξ, (ζ k - 1) ^ J • ξ ∈ 𝓧 (‖ζ k - 1‖ ^ J) ∧ v (ξ ^ p ^ (b + k) - m ^ ((p ^ b - 1) * p ^ k) * m' ^ (p ^ k - 3) * (m' * D m'' - m'' * D m')) < 1)
include hU iU m2
theorem ga : ∀ u ∈ X.PowersOfMeans R U' C 0 e, (∀ γ ∈ U', γ • u = u) ∧ ∃ ξ ∈ 𝓧 1, (ξ ^ p ^ e, u) ∈ G := by
  rintro _ ⟨m, hm, m', hm', b, hb, rfl⟩
  obtain ⟨α, a1, -, a3⟩ := F.lo U m iU (hU ▸ hm)
  obtain ⟨β, Q, b1, -, b3, b4⟩ := F.l1 hU iU hm'
  obtain ⟨ξ, x1, x2⟩ := (m2 α β β _ Q Q b hb a3 b3 b3 fun i q o => b4 i q (o.elim id id)).1
  refine ⟨fun γ o => by simp only [smul_pow', smul_mul', F.fz hm.1 γ o, F.fz hm'.1 γ o], ξ, x1, ?_⟩
  have := A.P.pair_pow_mem₂ (((F.le _ _ (A.P.mul_mem_graph (A.P.pair_pow_mem₂ a1 (p ^ b - 1)) b1)).2.2 _).2 x2) (p ^ (e - b))
  rwa [← pow_mul, ← pow_add, Nat.add_sub_cancel' hb] at this
theorem gb {k J : ℕ} (k2 : 2 ≤ k) (J1 : J ≡ 1 [MOD p - 1]) (J0 : J ≠ 0) : ∀ z ∈ X.GluedLevelSet R U' C 0 e k, (∀ γ ∈ U', γ • z = z) ∧ ∃ ξ, (ζ k - 1) ^ J • ξ ∈ 𝓧 (‖ζ k - 1‖ ^ J) ∧ (ξ ^ p ^ (e + k), z) ∈ G := by
  rintro _ ⟨m, hm, m', hm', m'', hm'', b, hb, rfl⟩
  obtain ⟨α, a1, -, a3⟩ := F.lo U m iU (hU ▸ hm)
  obtain ⟨β, Q, b1, b2, b3, b4⟩ := F.l1 hU iU hm'
  obtain ⟨β', Q', c1, c2, c3, c4⟩ := F.l1 hU iU hm''
  obtain ⟨ξ, x1, x2⟩ := (m2 α β β' _ Q Q' b hb a3 b3 c3 fun i q o => o.elim (b4 i q) (c4 i q)).2 k J k2 J1 J0
  refine ⟨fun γ o => by simp only [X.wr, smul_pow', smul_mul', smul_sub, ← F.ok.2.2.2.2.2.1, F.fz hm.1 γ o, F.fz hm'.1 γ o, F.fz hm''.1 γ o], ξ, x1, ?_⟩
  have := A.P.pair_pow_mem₂ (((F.le _ _ (A.P.mul_mem_graph (A.P.mul_mem_graph (A.P.pair_pow_mem₂ a1 ((p ^ b - 1) * p ^ k)) (A.P.pair_pow_mem₂ b1 (p ^ k - 3))) (A.P.pair_sub_mem (A.P.mul_mem_graph b1 (F.dr _ _ c1 c2).1) (A.P.mul_mem_graph c1 (F.dr _ _ b1 b2).1)))).2.2 _).2 x2) (p ^ (e - b))
  rwa [← pow_mul, ← pow_add, show b + k + (e - b) = e + k by omega] at this
end
include na
theorem cl (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (o : p ≠ 2) (vp : v p < 1) {𝓧 : ℝ → Set T.KK} {cG : ℝ} {U' : Subgroup R.F} {e : ℕ} (x0 : ∀ ρ > 0, 0 ∈ 𝓧 ρ ∧ ∀ ξ ∈ 𝓧 ρ, ∀ ξ' ∈ 𝓧 ρ, ξ - ξ' ∈ 𝓧 ρ)
    (gn : ∀ (a b : ℕ) (ρ ρ' : ℝ) (ξ : Fin (p ^ (b + a) - p ^ b) → T.KK), 1 ≤ ρ' → ρ' ^ p ^ a = ρ → ρ ≤ cG → (∀ i, ξ i ∈ 𝓧 1) → ∀ y ∈ 𝓧 ρ, ∃ μ ∈ 𝓧 ρ', v (μ ^ p ^ (b + a) - y ^ p ^ b * ∏ i, ξ i) < ρ ^ p ^ b)
    {Ga Gs : Set R.E} (hGa : ∀ u ∈ Ga, (∀ γ ∈ U', γ • u = u) ∧ ∃ ξ ∈ 𝓧 1, (ξ ^ p ^ e, u) ∈ G) {k c a : ℕ} {κ κ' : Qb p} (hGs : ∀ z ∈ Gs, (∀ γ ∈ U', γ • z = z) ∧ ∃ ξ, κ • ξ ∈ 𝓧 ‖κ‖ ∧ (ξ ^ p ^ (e + k), z) ∈ G)
    (k1 : 1 ≤ ‖κ'‖) (k2 : κ' ^ p ^ a = κ) (k3 : ‖κ‖ ≤ cG) {P : R.E}
    (hP : P ∈ AddSubgroup.closure {y | ∃ z ∈ Gs, ∃ u : Fin (p ^ (k + c + a) - p ^ (k + c)) → R.E, (∀ i, u i ∈ Ga) ∧ y = z ^ p ^ c * ∏ i, u i}) :
    (∀ γ ∈ U', γ • P = P) ∧ ∃ μ ∈ 𝓧 ‖κ'‖, ((μ / algebraMap _ _ κ') ^ p ^ (e + (k + c + a)), P) ∈ G := by
  have r0 : 0 < ‖κ'‖ := zero_lt_one.trans_le k1
  have κ0 : κ ≠ 0 := k2 ▸ pow_ne_zero _ (norm_pos_iff.1 r0)
  have κn : algebraMap (Qb p) T.KK κ ≠ 0 := (map_ne_zero _).2 κ0
  generalize hm : algebraMap (Qb p) T.KK κ' = m
  obtain ⟨Φ, hΦ⟩ := A.P.exists_addSubgroup_prime_pow_graph na o vp G (fun b y k => ⟨(F.le b y k).1, fun b' => ((F.le b y k).2.2 b').2⟩) (e + (k + c + a)) m
  suffices (∀ γ ∈ U', γ • P = P) ∧ ∃ μ ∈ 𝓧 ‖κ'‖, (μ, P) ∈ Φ from ⟨this.1, this.2.imp fun μ h => ⟨h.1, (hΦ _ _).1 h.2⟩⟩
  induction hP using AddSubgroup.closure_induction with
  | zero => exact ⟨fun _ _ => smul_zero _, 0, (x0 _ r0).1, zero_mem Φ⟩
  | add _ _ _ _ i j =>
    obtain ⟨i1, μ, i2, i3⟩ := i
    obtain ⟨j1, ν, j2, j3⟩ := j
    exact ⟨fun γ o => by rw [smul_add, i1 γ o, j1 γ o], μ + ν, by simpa using (x0 _ r0).2 _ i2 _ ((x0 _ r0).2 _ (x0 _ r0).1 _ j2), add_mem i3 j3⟩
  | neg _ _ i =>
    obtain ⟨i1, μ, i2, i3⟩ := i
    exact ⟨fun γ o => by rw [smul_neg, i1 γ o], -μ, by simpa using (x0 _ r0).2 _ (x0 _ r0).1 _ i2, neg_mem i3⟩
  | mem _ i =>
    obtain ⟨z, hz, u, hu, rfl⟩ := i
    obtain ⟨z1, ξ, z2, z3⟩ := hGs z hz
    choose u1 η u2 u3 using fun i => hGa (u i) (hu i)
    obtain ⟨μ, y4, y5⟩ := gn a (k + c) ‖κ‖ ‖κ'‖ η k1 (by rw [← norm_pow, k2]) k3 u2 _ z2
    refine ⟨fun γ o => by simp only [Finset.smul_prod', smul_pow', smul_mul', z1 γ o, fun i => u1 i γ o], μ, y4, (hΦ _ _).2 ?_⟩
    have q : ((ξ ^ p ^ (k + c) * ∏ i, η i) ^ p ^ e, z ^ p ^ c * ∏ i, u i) ∈ G := by
      have q1 := prod_mem fun l (_ : l ∈ Finset.univ) => u3 l
      rw [← prod_mk_prod] at q1
      convert A.P.mul_mem_graph (A.P.pair_pow_mem₂ z3 (p ^ c)) q1 using 2
      rw [mul_pow, Finset.prod_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, show k + c + e = e + k + c by omega]
    have mN : m ^ p ^ (k + c + a) = algebraMap _ _ κ ^ p ^ (k + c) := by rw [← hm, ← k2, map_pow, ← pow_mul, ← pow_add, add_comm a]
    have l : v ((μ / m) ^ p ^ (k + c + a) - ξ ^ p ^ (k + c) * ∏ i, η i) < 1 := by
      have e1 : μ ^ p ^ (k + c + a) - (κ • ξ) ^ p ^ (k + c) * ∏ i, η i = algebraMap _ _ κ ^ p ^ (k + c) * ((μ / m) ^ p ^ (k + c + a) - ξ ^ p ^ (k + c) * ∏ i, η i) := by
        rw [div_pow, mN, Algebra.smul_def, mul_pow, mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ κn)]
        ring
      rw [e1, map_mul, map_pow, cv] at y5
      exact lt_of_mul_lt_mul_left (y5.trans_eq (mul_one _).symm) (by positivity)
    have b1 : v (ξ ^ p ^ (k + c) * ∏ i, η i) ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero e hp.out.ne_zero)).1 ((map_pow v _ _).symm.trans_le (F.le _ _ q).1)
    rw [add_comm e, pow_add, pow_mul]
    exact ((F.le _ _ q).2.2 _).2 (abv_pow_sub_pow_lt_one na (et_int na (v.map_sub _ _ ▸ l) b1) b1 l _)
theorem ts (o : p ≠ 2) (vp : v p < 1) {t : Y.Q →* Y.Q} (ti : ∀ y, t (t y) = t y) (tk : ∀ d, t d = 1 ↔ d ∈ DistinguishedElements T v) {U' : Subgroup R.F} {H : Subgroup t.range} [Finite (t.range ⧸ H)] (hH : H = U'.comap (ρ.comp t.range.subtype)) {m : T.KK}
    (fm : ∀ d, T.af d m = m) {N : ℕ} {μ P} (hP : ∀ γ ∈ U', γ • P = P) (h : ((μ / m) ^ p ^ N, P) ∈ G) : (((∑ᶠ q : t.range ⧸ H, T.af q.out μ) / m) ^ p ^ N, ∑ᶠ q : R.F ⧸ U', q.out • P) ∈ G := by
  subst hH
  obtain ⟨Φ, hΦ⟩ := A.P.exists_addSubgroup_prime_pow_graph na o vp G (fun b y k => ⟨(F.le b y k).1, fun b' => ((F.le b y k).2.2 b').2⟩) N m
  have := Fintype.ofFinite (t.range ⧸ U'.comap (ρ.comp t.range.subtype))
  have sj : Function.Surjective (ρ.comp t.range.subtype) := fun g => by
    obtain ⟨d, rfl⟩ := F.rs g
    have := (F.rk ((t d)⁻¹ * d)).2 ((tk _).1 (by simp [ti]))
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact ⟨⟨t d, d, rfl⟩, this⟩
  rw [← CurveTowers.S.finsum_quotient_comap_smul_eq (ρ.comp t.range.subtype) sj U' P hP, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (hΦ _ _).1 ?_
  rw [prod_mk_sum]
  exact sum_mem fun q _ => (hΦ _ _).2 (by
    have := F.ac _ _ (q.out : Y.Q) h
    rwa [map_pow, map_div₀, fm] at this)
omit na in
theorem mo (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {L : IntermediateField (Qb p) T.KK} (hL : L = fx (Qb p) T.af ⊤) {W : CurveTowers.T.L.ResidueDisc₂ T.KK} {s : T.KK} (P : IsSpecialFibrePoint₂ p v W.W) (gw : ∀ b y, (b, y) ∈ G → b ∈ L → (b ∈ W.W ↔ y ∈ C 0)) {y}
    (hs : (s, y) ∈ G) (pa : R.IsParameterAtPlace (C 0) y) (sL : s ∈ L) (dL : D s ∈ L) {κ' : Qb p} (κ0 : κ' ≠ 0) {N : ℕ} {ξ h₀} {n : ℤ} (h : ((ξ / algebraMap _ _ κ') ^ p ^ N, h₀) ∈ G) (fH : R.IsFixedBySubgroup₆ ⊤ h₀) (od : HasOrderAt₂ R (C 0) (h₀ / R.d y ^ p ^ N) n) :
    v ξ = ‖κ'‖ ∧ HasPowerOrderAt T v D L W s ξ N n := by
  obtain ⟨dy, y0⟩ := deriv_ne_zero_and_ne_zero_of_Pa F.ok pa
  have e := od y pa
  have z0 : (C 0).valuation y ^ n ≠ 0 := zpow_ne_zero n ((map_ne_zero _).2 y0)
  have h0 : h₀ ≠ 0 := fun o => by
    rw [o, zero_div, map_zero] at e
    exact z0 e.symm
  have m0 : algebraMap (Qb p) T.KK κ' ≠ 0 := (map_ne_zero _).2 κ0
  have vx : v ξ = ‖κ'‖ := by
    have := ((F.le _ _ h).2.1 h0).1
    rw [map_pow, pow_eq_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero _ hp.out.ne_zero), map_div₀, cv, div_eq_one_iff_eq (norm_ne_zero_iff.2 κ0)] at this
    exact this
  have vu : (C 0).valuation (h₀ / (y ^ n * R.d y ^ p ^ N)) = 1 := by rw [mul_comm, ← div_div, map_div₀, e, map_zpow₀, div_self z0]
  obtain ⟨c0, hc⟩ := ((CurveTowers.S.p1_holds p R ⊤ hp.out F.ok).1 (C 0) pa.1).2.1 _ ((ValuationSubring.valuation_le_one_iff _ _).1 vu.le)
  have c1 : c0 ≠ 0 := fun o => by
    rw [CurveTowers.S.CharPTower.HasValueAtPlace₈, o, map_zero, sub_zero, vu] at hc
    exact lt_irrefl _ hc
  have a0 : algebraMap R.k R.E c0 ≠ 0 := (map_ne_zero _).2 c1
  obtain ⟨c', hc'⟩ := F.ct c0
  obtain ⟨b, bL, hb⟩ := F.up h₀ fH
  rw [← hL] at bL
  have hd := (F.dr _ _ hs fun d _ => (tower_mem_fixedField_top_iff T _).1 (hL ▸ sL) d).1
  have hq := A.P.mul_mem_graph hc' (A.P.mul_mem_graph (F.zp hs y0 n) (A.P.pair_pow_mem₂ hd (p ^ N)))
  have q0 : algebraMap R.k R.E c0 * (y ^ n * R.d y ^ p ^ N) ≠ 0 := mul_ne_zero a0 (mul_ne_zero (zpow_ne_zero _ y0) (pow_ne_zero _ dy))
  have q1 : algebraMap (Qb p) T.KK c' * (s ^ n * D s ^ p ^ N) ≠ 0 := fun o => by simpa [o] using ((F.le _ _ hq).2.1 q0).1
  have n1 : ‖c'‖ = 1 := (cv c').symm.trans ((F.le _ _ hc').2.1 a0).1
  refine ⟨vx, κ' ^ p ^ N * c', b / (algebraMap _ _ c' * (s ^ n * D s ^ p ^ N)), div_mem bL (mul_mem (L.algebraMap_mem c') (mul_mem (zpow_mem sL n) (pow_mem dL _))), ?_, ?_⟩
  · refine (F.lt P gw (A.P.pair_sub_mem (F.dv hb hq q0) (one_mem G)) (sub_mem (div_mem bL (mul_mem (L.algebraMap_mem c') (mul_mem (zpow_mem sL n) (pow_mem dL _)))) (one_mem L))).2 ?_
    rw [show h₀ / (algebraMap R.k R.E c0 * (y ^ n * R.d y ^ p ^ N)) - 1 = (h₀ / (y ^ n * R.d y ^ p ^ N) - algebraMap R.k R.E c0) / algebraMap R.k R.E c0 by field_simp, map_div₀, valuation_const_eq_one_of_Pl pa.1 c1, div_one]
    exact hc
  · rw [show ξ ^ p ^ N - (κ' ^ p ^ N * c') • (b / (algebraMap _ _ c' * (s ^ n * D s ^ p ^ N)) * s ^ n * D s ^ p ^ N) = algebraMap _ _ κ' ^ p ^ N * ((ξ / algebraMap _ _ κ') ^ p ^ N - b) by
      rw [Algebra.smul_def, map_mul, map_pow, div_pow, mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ m0), mul_assoc (b / _), mul_assoc, ← mul_assoc (algebraMap _ _ c'), mul_comm (algebraMap _ _ c') (b / _), mul_assoc (b / _),
        div_mul_cancel₀ _ q1], map_mul, map_pow, cv, norm_mul, norm_pow, n1, mul_one]
    exact mul_lt_of_lt_one_right (by positivity) (((F.le _ _ hb).2.2 _).1 h)
end ResidueMapGraph
end ProPGrothendieck.CurveTowers.W
