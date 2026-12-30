import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
theorem exists_coprime_pow_eq_prime_zpow {n u a : ℕ} {ρ A : ℚ} (np : n.Coprime p) (nA : n.Coprime A.den) (ρ0 : ρ ≠ 0) (h : ∀ l : ℕ, l.Prime → l ≠ p → l ∣ n * p ^ u → padicValRat l ((n * p ^ u : ℕ) * ρ) = 0) {w : ℝ} (hw : w = (p : ℝ) ^ ((-ρ / p ^ a - A - a : ℚ) : ℝ)) :
    ∃ (g : ℕ) (z : ℤ), n.Coprime g ∧ g ≠ 0 ∧ IsCoprime z n ∧ w ^ (n * g) = (p : ℝ) ^ z := by
  have p0 := hp.1.ne_zero
  have n0 : n ≠ 0 := by rintro rfl; exact hp.1.ne_one (by simpa using np)
  have x0 : ((n * p ^ u : ℕ) : ℚ) * ρ ≠ 0 := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = ((n * p ^ u : ℕ) : ℚ) * ρ := ⟨_, rfl⟩
  rw [← hx] at h x0
  have c : n.Coprime (x.num.natAbs * x.den) := Nat.coprime_of_dvd fun l hl ln o => by
    have := Fact.mk hl
    have q := h l hl (by rintro rfl; exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes np ln dvd_rfl)) (ln.mul_right _)
    rw [padicValRat, padicValInt, sub_eq_zero, Nat.cast_inj] at q
    have i := (dvd_iff_padicValNat_ne_zero (p := l) (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 x0))).trans (q ▸ (dvd_iff_padicValNat_ne_zero (p := l) x.den_nz).symm)
    exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced (((Nat.Prime.dvd_mul hl).1 o).elim id i.2) (((Nat.Prime.dvd_mul hl).1 o).elim i.1 id))
  refine ⟨x.den * A.den * p ^ (u + a), -(x.num * A.den) + n * -((A.num + a * A.den) * x.den * p ^ (u + a)), (c.coprime_mul_left_right.mul_right nA).mul_right (np.pow_right _), by have := x.den_nz; have := A.den_nz; positivity,
    IsCoprime.add_mul_left_left (IsCoprime.neg_left (IsCoprime.mul_left (Int.isCoprime_iff_gcd_eq_one.2 (by exact c.coprime_mul_right_right.symm)) (Nat.isCoprime_iff_coprime.2 nA.symm))) _, ?_⟩
  rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_intCast]; congr 1
  rw [← Rat.cast_natCast (α := ℝ) (n * _), ← Rat.cast_intCast (α := ℝ), ← Rat.cast_mul]; congr 1
  push_cast at hx ⊢
  rw [← x.mul_den_eq_num, ← A.mul_den_eq_num]; generalize (x.den : ℚ) = D; rw [hx]; field_simp; ring
section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
theorem le_deep {f : Cubic K} {u w : K} (h : LiesOnCubicCurve f u w) (q : ‖f.b‖ + ‖f.c‖ + ‖f.d‖ + 1 < ‖u‖) : ‖u / w‖ ^ 2 * ‖u‖ = 1 := by
  have := norm_nonneg f.b; have := norm_nonneg f.c; have := norm_nonneg f.d
  have u1 : 1 < ‖u‖ := by linarith
  have : ‖w ^ 2‖ = ‖u ^ 3‖ := t1_eq (by
    rw [norm_sub_rev, (w2_on.1 h).2.2, add_assoc, add_assoc, add_sub_cancel_left, norm_pow]
    refine t1_lt ?_ (t1_lt ?_ (lt_of_lt_of_le (by linarith) (le_self_pow₀ u1.le three_ne_zero))) <;> rw [norm_mul]
    · rw [norm_pow, pow_succ' _ 2]; gcongr; linarith
    · rw [pow_succ _ 2]; gcongr; nlinarith)
  rw [norm_div, div_pow, ← norm_pow w, this, norm_pow]; field_simp
theorem le_alg [CharP K p] {A E κ S η : K} {g N J : ℕ} (hη : ‖η - 1‖ < 1) (h1 : ‖κ * (S * η) ^ N‖ = 1) (h : ‖A * (E * (S * η) ^ g) ^ p ^ J - (1 + κ * (S * η) ^ N) ^ p ^ J‖ < 1) :
    ‖κ * S ^ N‖ = 1 ∧ ‖(-E * S ^ g) ^ p ^ J * A - (-κ * S ^ N - 1) ^ p ^ J‖ < 1 := by
  have n1 : ‖η‖ = 1 := (t1_eq (a := (1 : K)) (by rwa [norm_one, norm_sub_rev])).trans norm_one
  have n2 : ‖κ * S ^ N‖ = 1 := by simpa [n1] using h1
  have n3 : ‖A * (E * (S * η) ^ g) ^ p ^ J‖ ≤ 1 := by
    simpa only [sub_add_cancel] using t1_add h.le (show ‖(1 + κ * (S * η) ^ N) ^ p ^ J‖ ≤ 1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (t1_add norm_one.le h1.le))
  refine ⟨n2, ?_⟩
  rw [show (-E * S ^ g) ^ p ^ J * A - (-κ * S ^ N - 1) ^ p ^ J = -(A * (E * (S * η) ^ g) ^ p ^ J - (1 + κ * (S * η) ^ N) ^ p ^ J) + (A * (E * S ^ g) ^ p ^ J * ((η ^ g) ^ p ^ J - 1) + -((κ * S ^ N) ^ p ^ J * ((η ^ N) ^ p ^ J - 1))) by
    simp only [← iterateFrobenius_def, map_mul, map_neg, map_sub, map_add, map_one, mul_pow]; ring]
  refine t1_lt (by rwa [norm_neg]) (t1_lt ?_ ?_)
  · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (by simpa [n1] using n3) (norm_nonneg _) (t2_pow (t2_pow hη _) _)
  · rw [norm_neg, norm_mul, norm_pow, n2, one_pow, one_mul]; exact t2_pow (t2_pow hη _) _
end
theorem le_dp {w : AbsoluteValue T.KK ℝ} (hw : ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) {f x y X} {ϖ θ A : Qb p} (h : IsCircleAboutOrigin w f x y X ϖ ‖A * ϖ‖) (o : ‖θ‖ = 1) : IsCircleAboutOrigin w f x y (θ • X) (ϖ / θ) ‖A * (ϖ / θ)‖ := by
  have θ0 : θ ≠ 0 := by rintro rfl; simp at o
  refine ⟨by rw [smul_smul, div_mul_cancel₀ _ θ0, h.1], fun c => ?_, by simpa [o] using h.2.2⟩
  rw [← mul_div_cancel₀ c θ0, map_mul, Algebra.smul_def, ← mul_sub, map_mul, hw, h.2.1]; simp [o]
theorem le_lb (hv : ∀ c : Qb p, v (algebraMap _ Ω c) = ‖c‖) {a : ℕ → Qb p} {x} (h : L.Lc a x) : (‖x‖ < 1 → ∀ᶠ n in L.F, ‖a n‖ < 1) ∧ (‖x‖ ≠ 1 → ∀ᶠ n in L.F, ‖a n‖ ≠ 1) ∧ (x ≠ 0 → ∀ β > (1 : ℝ), ∀ᶠ n in L.F, β⁻¹ ≤ ‖a n‖) :=
  ⟨fun o => by simpa [hv] using LimitField₂.HasLimitInField.lt h LimitField₂.hasLimitInField_one (by simpa), fun o => ((tendsto_norm_pow_of_mapsIntoFinitePadicExtension hv h).eventually_ne o).mono fun n q r => by simp [r] at q, fun o β b =>
    (((tendsto_pow_prime_pow_atTop_zero (by positivity) (inv_lt_one_of_one_lt₀ b)).mono_left L.le).eventually_lt (tendsto_norm_pow_of_mapsIntoFinitePadicExtension hv h) (norm_pos_iff.2 o)).mono fun n q => (lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) q).le⟩
theorem coordinate_transcendental_and_deriv_ne_zero {K} (ok : e.EllipticSubgroupCondition K) {U : OpenSubgroup Y.Q} (le : K ≤ U) : Algebra.IsAlgebraic (fx (Qb p) T.af U) T.KK ∧ Transcendental (Qb p) (e.x U) ∧ Algebra.IsAlgebraic (IntermediateField.adjoin (Qb p) {e.x U}) T.KK ∧ e.D (e.x U) ≠ 0 ∧
    e.D (e.x U) ∈ fx (Qb p) T.af U := by
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨n, s⟩ := w2_S ok le
  have a : Algebra.IsAlgebraic (fx (Qb p) T.af U) T.KK := ⟨fun x => (((_root_.ProPGrothendieck.tower_isGalois_fixedField_top T).to_normal.toIsAlgebraic.1 x).isIntegral.map_of_comp_eq (IntermediateField.inclusion (_root_.ProPGrothendieck.tower_fixedField_top_le T U)).toRingHom (.id _) rfl).isAlgebraic⟩
  exact ⟨a, fun o => (ok.2.2 U le).2.2.1 (ok.1.2 _ o), w2_alg s.eq (by rwa [(ok.2.2 U le).1]), s.dx ▸ mul_ne_zero two_ne_zero n, s.dx ▸ mul_mem (ofNat_mem _ 2) (coordinates_mem_fixed ok le).2⟩
variable (L ι σ) in
def LimitRepresentationCondition (A : ℕ → Set T.KK) (x : ℤ → L.K) : Prop := ∃ f : ℕ → T.KK, (∀ᶠ a in L.F, f a ∈ A a) ∧ ∀ i : ℤ, IsTowerLimit L ι (T.af (σ ^ i) ∘ f) (x i)
theorem le_lift {M Γ Γ' : Set (ℤ → L.K)} {A B : ℕ → Set T.KK} (hM : ∀ x ∈ M, LimitRepresentationCondition L ι σ A x) (hΓ : ∀ x ∈ Γ, LimitRepresentationCondition L ι σ B x) (hΓ' : ∀ x ∈ Γ', LimitRepresentationCondition L ι σ B x) {n q Ψ} (h : Ψ ∈ SumsOfProducts₂ (U.V.GeneratorPowers p n M Γ Γ') q) :
    LimitRepresentationCondition L ι σ (fun a => SumsOfProducts₂ (U.V.GeneratorPowers p n (A a) (B a) (B a)) q) Ψ := by
  have gn : ∀ x ∈ U.V.GeneratorPowers p n M Γ Γ', LimitRepresentationCondition L ι σ (fun a => U.V.GeneratorPowers p n (A a) (B a) (B a)) x := by
    rintro x ⟨μ, m, o⟩
    obtain ⟨f, hf, lf⟩ : LimitRepresentationCondition L ι σ (fun a => insert 1 (A a)) μ := m.elim (by rintro rfl; exact ⟨1, .of_forall fun _ => .inl rfl, fun _ => .of LimitField₂.hasLimitInField_one (by simp [-map_zpow])⟩) fun m => (hM μ m).imp fun _ o => ⟨o.1.mono fun _ => .inr, o.2⟩
    rcases o with rfl | ⟨γ, m, rfl⟩ | ⟨γ, m, rfl⟩
    · exact ⟨f ^ n, hf.mono fun a o => ⟨_, o, .inl rfl⟩, fun i => ((lf i).pow n).cg (.of_forall fun _ => (map_pow (T.af _) _ _).symm)⟩
    · obtain ⟨g, hg, lg⟩ := hΓ γ m
      exact ⟨g ^ (n - 1) * f, (hf.and hg).mono fun a o => ⟨_, o.1, .inr (.inl ⟨_, o.2, rfl⟩)⟩, fun i => (((lg i).pow _).mul (lf i)).cg (.of_forall fun _ => by simp [-map_zpow])⟩
    · obtain ⟨g, hg, lg⟩ := hΓ' γ m
      exact ⟨g ^ (n / p), hg.mono fun a o => ⟨1, .inl rfl, .inr (.inr ⟨_, o, rfl⟩)⟩, fun i => ((lg i).pow _).cg (.of_forall fun _ => (map_pow (T.af _) _ _).symm)⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨g, hg, rfl⟩ := h
    choose f hf lf using fun i => gn _ (hg i)
    exact ⟨∏ i, f i, (eventually_all.2 hf).mono fun a o => AddSubgroup.subset_closure ⟨_, o, Finset.prod_apply _ _ _⟩, fun i => Finset.prod_apply i _ g ▸ (isTowerLimit_prod _ fun j _ => lf j i).cg (.of_forall fun _ => by simp [-map_zpow])⟩
  | zero => exact ⟨0, .of_forall fun _ => zero_mem _, fun _ => .of LimitField₂.hasLimitInField_zero (by simp [-map_zpow])⟩
  | add x y _ _ h h' => exact h.elim fun f o => h'.elim fun g o' => ⟨f + g, (o.1.and o'.1).mono fun a q => add_mem q.1 q.2, fun i => ((o.2 i).add (o'.2 i)).cg (.of_forall fun _ => (map_add (T.af _) _ _).symm)⟩
  | neg x _ h => exact h.elim fun f o => ⟨-f, o.1.mono fun a q => neg_mem q, fun i => (o.2 i).neg.cg (.of_forall fun _ => (map_neg (T.af _) _).symm)⟩
theorem le_adj (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)) (G : IsGenericPointOfLimitCurve t t' e α L ι 0) (s1 : t σ = 1) (s2 : t' σ = ofAdd 1) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {u}
    (hu : Km T ζ (t'.comp (⊤ : Subgroup _).subtype) (k + 1) u) (nu : FamilyLimitCondition t t' e α L (lf e α fun _ => u) 0) {R} {y : ℕ → T.KK} {x} (hy : ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a 0) R (y a)) (hx : ∀ i : ℤ, IsTowerLimit L ι (T.af (σ ^ i) ∘ lf e α y) (x i)) :
    LimitRepresentationCondition L ι σ (fun a => Lo t t' e σ a k (α a) R) x := by
  have ku := af_kummer_generator_action hζ hu
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have z1 : IsPrimitiveRoot (algebraMap (Qb p) T.KK (ζ 1)) p := by simpa using (hζ 1).1.map_of_injective (algebraMap (Qb p) T.KK).injective
  have it : ∀ n, T.af (σ ^ n) u = ζ (k + 1) ^ n • u := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', tower_action_mul₂, ih, tower_action_smul₂, (ku σ).2.2 s2, smul_smul, pow_succ]
  have zk : ∀ k, ζ (k + 1) ^ p ^ k = ζ 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' p, pow_mul, (hζ _).2, ih]
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (hy.mono fun a o => show ∃ j : Fin p, T.af (σ ^ p ^ k) (y a * u ^ (-j : ℤ)) = y a * u ^ (-j : ℤ) by
    obtain ⟨j, jp, q⟩ := z1.eq_pow_of_pow_eq_one (ξ := T.af (σ ^ p ^ k) (y a) / y a) (by rw [div_pow, ← map_pow, tower_mem_fixedField_iff₂.1 o.2.1 _ ((pow_mem_lv_iff_pow_dvd s1 s2 _).2 dvd_rfl), div_self (pow_ne_zero _ o.1)])
    have := z1.ne_zero hp.1.ne_zero; have := hu.1
    refine ⟨⟨j, jp⟩, ?_⟩
    rw [map_mul, map_zpow₀, it, zk, ← (eq_div_iff o.1).1 q, Algebra.smul_def, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow]; field_simp)
  refine ⟨lf e α (y * (fun _ => u) ^ (-j : ℤ)), (hy.and hj).mono fun a o => ⟨_, o.1.mul ((lg_of_mem_fx_ker_inf ab hu.1 (tower_mem_fixedField_iff₂.2 fun d o => (ku d).2.1 (mem_lv_iff_pow_dvd.1 o).2) (tower_mem_fixedField_iff₂.2 fun d o => (ku d).1 o.2)).zpow _), o.2, rfl⟩, fun i => ?_⟩
  simpa using ((hx i).add (((nu.zsmul (-j)).tl ab ok (d := σ ^ i) (by simp [s1])).2 ι G)).cg (g := T.af (σ ^ i) ∘ lf e α (y * (fun _ => u) ^ (-j : ℤ))) (hy.mono fun a o => by
    simp only [Function.comp, Pi.add_apply]; rw [logForm_mul₂ o.1 (zpow_ne_zero _ hu.1), Pi.add_apply, lf_zpow_eq_zsmul hu.1, map_add])
end ProPGrothendieck.CurveTowers.U.M
