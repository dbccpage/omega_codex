import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (na : IsNonarchimedean v) {a b a' b' : K} {r c : ℝ}
theorem eventually_pow_mul_lt (h : v a < 1) (b : K) (hr : 0 < r) : ∀ᶠ m in atTop, v (a ^ m * b) < r := by
  simp only [map_mul, map_pow]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg a) h).mul_const (v b)).eventually_lt_const (by simpa using hr)
include na
theorem absoluteValue_sub_lt_of_lt₂ (h : v a < r) (k : v b < r) : v (a - b) < r := by rw [sub_eq_add_neg]; exact et_alt na h (by rwa [v.map_neg])
theorem absoluteValue_le_of_sub_le (h : v (a - b) ≤ r) (k : v b ≤ r) : v a ≤ r := by
  simpa using (na (a - b) b).trans (max_le h k)
theorem absoluteValue_mul_sub_mul_le {s : ℝ} (hc : 0 ≤ c) (h : v a ≤ r) (k : v b' ≤ s) (l : v (a - a') ≤ c * r) (l' : v (b - b') ≤ c * s) : v (a * b - a' * b') ≤ c * (r * s) := by
  have r0 := (v.nonneg _).trans h
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  refine (na _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul h l' (v.nonneg _) r0).trans_eq (by ring)
  · exact (mul_le_mul l k (v.nonneg _) (by positivity)).trans_eq (by ring)
theorem absoluteValue_pow_sub_pow_le (hc : 0 ≤ c) (h : v a ≤ r) (k : v b ≤ r) (l : v (a - b) ≤ c * r) (n : ℕ) : v (a ^ n - b ^ n) ≤ c * r ^ n := by
  induction n with
  | zero => simpa using hc
  | succ n i =>
    rw [pow_succ', pow_succ', pow_succ']
    exact absoluteValue_mul_sub_mul_le na hc h (by rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg _) k n) l i
theorem pow_prime_sub_pow_mul_le_of_near {μ : K} {p : ℕ} {c₁ : ℝ} (p0 : p ≠ 0) (hc : 0 ≤ c₁) (h1 : c₁ ≤ c ^ p) (h2 : c ^ p ≤ 1) (x : v a' ≤ r) (x' : v b' ≤ r) (l : v (a - a') ≤ c₁ * r) (l' : v (b - b') ≤ c₁ * r)
    (h : v (μ ^ p - a ^ (p - 1) * b) ≤ (c * r) ^ p) : v μ ≤ r ∧ v (μ ^ p - a' ^ (p - 1) * b') ≤ (c * r) ^ p := by
  have r0 := (v.nonneg _).trans x
  have y : v a ≤ r := absoluteValue_le_of_sub_le na (l.trans (mul_le_of_le_one_left r0 (h1.trans h2))) x
  have e := absoluteValue_mul_sub_mul_le na hc (show v (a ^ (p - 1)) ≤ r ^ (p - 1) by rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg _) y _) x' (absoluteValue_pow_sub_pow_le na hc y x l _) l'
  rw [pow_sub_one_mul p0] at e
  have f : v (μ ^ p - a' ^ (p - 1) * b') ≤ (c * r) ^ p := by
    have := (na _ _).trans (max_le h (e.trans (by rw [mul_pow]; gcongr)))
    rwa [sub_add_sub_cancel] at this
  refine ⟨(pow_le_pow_iff_left₀ (v.nonneg _) r0 p0).1 ?_, f⟩
  rw [← map_pow]
  refine absoluteValue_le_of_sub_le na (f.trans ?_) ?_
  · rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) h2
  · rw [map_mul, map_pow, ← pow_sub_one_mul p0 r]; gcongr
end
theorem absoluteValue_prime_mul_lt_four_fifths {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (o : p ≠ 2) {ζ : Qb p} (z : IsPrimitiveRoot ζ p) {a : F} {r : ℝ}
    (r0 : 0 < r) (h : ‖ζ - 1‖ * v a ≤ 101 / 100 * r) : v (p * a) < 4 / 5 * r := by
  have n : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by simpa using PadicAlgCl.norm_extends p (p : ℚ_[p])
  have p3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have n3 : ‖(p : Qb p)‖ ≤ 3⁻¹ := n ▸ inv_anti₀ (by norm_num) (by exact_mod_cast p3)
  have k := (g2_nz z).2.trans (pow_le_pow_of_le_one (norm_nonneg _) (g2_nz z).1.le p3)
  have l : ‖(p : Qb p)‖ ≤ 7 / 10 * ‖ζ - 1‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) three_ne_zero).1 ?_
    have := mul_le_mul k n3 (norm_nonneg _) (by positivity)
    have := pow_nonneg (norm_nonneg (ζ - 1)) 3
    rw [pow_succ, mul_pow]
    linarith
  rw [map_mul, ← map_natCast (algebraMap (Qb p) F), cv]
  have := mul_le_mul_of_nonneg_right l (v.nonneg a)
  linarith
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
  (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include na cv z
theorem leadApproximation_restrict_subgroup (lu : SmoothLayersFormModPower) {O O' : OpenSubgroup Y.Q} (h : O'.toSubgroup ≤ O.toSubgroup) {s₀} (o : IsSmoothWithCoordinate v D (fx _ T.af O) s₀) {e : O.toSubgroup →* Multiplicative ℤ_[p]} {ξ} {ρ : ℝ} (l : IsLeadApproximation T v D ζ e ξ ρ) (ρ0 : 0 < ρ) :
    (∀ s m y, IsSmoothWithCoordinate v D (fx _ T.af O') s → v (p ^ m * D s) < ρ → Km T ζ (e.comp (inclusion h)) m y → v (p ^ m * D y / y - ξ) < ρ) ∧ IsLeadApproximation T v D ζ (e.comp (inclusion h)) ξ ρ := by
  have c : Continuous (e.comp (inclusion h)) := l.1.comp (continuous_subtype_val.subtype_mk _)
  have k : ∀ s m y, IsSmoothWithCoordinate v D (fx _ T.af O') s → v (p ^ m * D s) < ρ → Km T ζ (e.comp (inclusion h)) m y → v (p ^ m * D y / y - ξ) < ρ := fun s m y a b d => by
    obtain ⟨M, u, w⟩ := ((((lu p Y T v D ζ O' s na cv z a).2.2.2 _ m c).2 ρ y d b).2.and l.2).exists
    obtain ⟨y₀, q⟩ := ((lu p Y T v D ζ O s₀ na cv z o).2.2.2 e M l.1).1
    simpa using absoluteValue_sub_lt_of_lt₂ na (w y₀ q) (u y₀ ⟨q.1, fun d => q.2 (inclusion h d)⟩)
  obtain ⟨s, a⟩ := ((lu p Y T v D ζ O s₀ na cv z o).2.2.1 O' h).1
  exact ⟨k, c, (eventually_pow_mul_lt (g2_v1 cv (z 1).1) (D s) ρ0).mono fun m b y => k s m y a b⟩
theorem exists_radicial_step_of_inertia_acts {V : OpenSubgroup Y.Q} {e : V.toSubgroup →* Multiplicative ℤ_[p]} {s y₀} (sm : IsSmoothWithCoordinate v D (fx _ T.af V) s) (k₀ : Km T ζ e 1 y₀) {d d' : V.toSubgroup} (hd : (p : ℤ_[p]) ^ 1 ∣ (e d).toAdd - (1 : ℕ))
    (dd : e d' = e d) (i : d'.1 ∈ DistinguishedElements T v) (σ : T.KK ≃ₐ[fx (Qb p) T.af V] T.KK) (hσ : ∀ a, σ a = T.af d a) : ∃ η G y w, IsRadicialStep v D (fx _ T.af V) (ζ 1) η G y w σ ∧ Km T ζ e 1 y := by
  have pp : p.Prime := Fact.out
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨g, gL, G, Gm, η, e1, G1, o⟩ := kummerNormalForm_holds p _ v D _ Y.odd na cv s _ sm z1 (y₀ ^ p) ((tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z (isKummerRoot_pow z k₀ p) ⟨d, m⟩).2 (by simp)) (pow_ne_zero _ k₀.1)
  have g0 : g ≠ 0 := fun a => pow_ne_zero p k₀.1 (by rw [e1, a, zero_pow pp.ne_zero, zero_mul])
  obtain ⟨y, rfl⟩ : ∃ y, y₀ = g * y := ⟨y₀ / g, (mul_div_cancel₀ _ g0).symm⟩
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ g0)] at e1
  have k : Km T ζ e 1 y := ⟨right_ne_zero_of_mul k₀.1, fun d => mul_left_cancel₀ g0 (by rw [mul_smul_comm, ← k₀.2, map_mul, (tower_mem_fixedField_iff T _ _).1 gL d d.2])⟩
  have ky : T.af d y = ζ 1 • y := by rw [k.2, g2_ap (z 1).1.1 hd, pow_one]
  obtain ⟨o1, o2, o3⟩ := o.resolve_left fun a => by
    subst a
    have z2 := z1.map_of_injective (algebraMap (Qb p) T.KK).injective
    have y1 := et_y na z2 G1 (by rw [e1, Algebra.smul_def]; simp)
    have n1 : v (algebraMap _ _ (ζ 1) - 1) < 1 := by simpa [← cv] using (g2_nz z1).1
    have n0 : algebraMap _ T.KK (ζ 1) - 1 ≠ 0 := sub_ne_zero.2 (z2.ne_one pp.one_lt)
    have := i ((y - 1) / (algebraMap _ _ (ζ 1) - 1)) (by rw [map_div₀]; exact div_le_one_of_le₀ y1 (v.nonneg _))
    rw [map_div₀ (T.af d'), map_sub (T.af d'), map_sub (T.af d'), map_one, T.lin.1, k.2, dd, ← k.2, ky, Algebra.smul_def, ← sub_div, sub_sub_sub_cancel_right, ← sub_one_mul, mul_div_cancel_left₀ _ n0,
      g2_one na (y1.trans_lt n1) v.map_one] at this
    exact this.false
  have η0 : η ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt o1)
  exact ⟨η, G, y, η⁻¹ • (y - 1), ⟨z1, o1, o2, ((s0_holds p _ v D _ Y.odd na cv s sm).2 G Gm).2.2 o3, e1, by simp [η0], (hσ _).trans ky⟩, k⟩
omit na cv in
theorem exists_kummerRoot_transfer_norm {V W : OpenSubgroup Y.Q} (h : W.toSubgroup ≤ V.toSubgroup) {f : V.toSubgroup →* Multiplicative ℤ_[p]} {y} (k : Km T ζ f 1 y) (hW : ∀ a : V.toSubgroup, a.1 ∈ W.toSubgroup ↔ (p : ℤ_[p]) ^ 1 ∣ (f a).toAdd)
    [(W.toSubgroup.subgroupOf V.toSubgroup).FiniteIndex] (l : W.toSubgroup.subgroupOf V.toSubgroup →* Multiplicative ℤ_[p]) {M g} (kg : Km T ζ (l.comp ((inclusion h).codRestrict _ fun d => d.2)) M g)
    {d : V.toSubgroup} {σ : T.KK ≃ₐ[fx (Qb p) T.af V] T.KK} (hσ : ∀ a, σ a = T.af d a) (hy : σ y = ζ 1 • y) :
    ∃ n, Km T ζ (MonoidHom.transfer l) M n ∧ g ^ p ^ M ∈ (fx (Qb p) T.af V)⟮y⟯ ∧ n ^ p ^ M = ∏ i ∈ Finset.range p, (σ ^ i) (g ^ p ^ M) := by
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  let W₀ := W.toSubgroup.subgroupOf V.toSubgroup
  have st : ∀ a : V.toSubgroup, a ∈ W₀ ↔ T.af a y = y := fun a => (hW a).trans (g2_kf z k a).symm
  have lin : ∀ a (c : Qb p) b, T.af a (c • b) = c • T.af a b := fun a c b => by rw [Algebra.smul_def, map_mul, T.lin.1, ← Algebra.smul_def]
  have dn : ∀ n : ℕ, T.af (d ^ n :) y = ζ 1 ^ n • y ∧ ∀ a, (σ ^ n) a = T.af (d ^ n :) a := fun n => by
    induction n with
    | zero => simp
    | succ n o => exact ⟨by rw [pow_succ, coe_mul, map_mul, RingAut.mul_apply, ← hσ, hy, lin, o.1, smul_smul, pow_succ'],
        fun a => by rw [pow_succ, pow_succ, coe_mul, map_mul, RingAut.mul_apply, AlgEquiv.mul_apply, o.2, hσ]⟩
  have qe : ∀ a b : V.toSubgroup, (a : V.toSubgroup ⧸ W₀) = b ↔ T.af b y = T.af a y := fun a b => by
    rw [QuotientGroup.eq, st, coe_mul, map_mul, coe_inv, map_inv]
    exact (T.af a).symm_apply_eq
  have bj : Function.Bijective fun n : Fin p => ((d ^ n.1 : V.toSubgroup) : V.toSubgroup ⧸ W₀) := ⟨fun a b o => Fin.ext (z1.pow_inj a.2 b.2 (smul_left_injective _ k.1 ((dn a).1.symm.trans (((qe _ _).1 o).symm.trans (dn b).1)))),
    QuotientGroup.mk_surjective.forall.2 (fun a => ⟨⟨_, (PadicInt.appr_lt _ 1).trans_eq (pow_one p)⟩, (qe _ _).2 ((k.2 a).trans (dn _).1.symm)⟩)⟩
  have tf := act_prod_eq_transfer_mul_prod (T.af.comp V.toSubgroup.subtype) _ l ((algebraMap _ T.KK).toMonoidHom.comp (g2c (z M).1.1)) (fun a b => T.lin.1 _ _) (w := g)
    (fun a => (kg.2 ⟨_, a.2⟩).trans (Algebra.smul_def _ _)) _ bj
  have gal : IsGalois (fx (Qb p) T.af V)⟮y⟯ T.KK := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser T.lin.2 fun a o => ⟨algebraMap (fx (Qb p) T.af V) _ ⟨a, (tower_mem_fixedField_iff T _ _).2 fun b _ => o b⟩, rfl⟩
  obtain ⟨⟨_, gy⟩, rfl : _ = g ^ p ^ M⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (fx (Qb p) T.af V)⟮y⟯) (g ^ p ^ M)).2 fun γ => by
    obtain ⟨a, m, o⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 _ V.isOpen).2.2 γ.toRingEquiv fun b m => γ.commutes (algebraMap (fx (Qb p) T.af V) _ ⟨b, m⟩)
    exact (RingEquiv.congr_fun o _).trans ((g2_kf z (isKummerRoot_pow z kg _) ⟨a, ((st ⟨a, m⟩).2 ((RingEquiv.congr_fun o y).symm.trans (γ.commutes (AdjoinSimple.gen _ y))))⟩).2 (by simp))
  exact ⟨∏ n : Fin p, T.af (d ^ n.1 :) g, ⟨Finset.prod_ne_zero_iff.2 fun n _ => (map_ne_zero _).2 kg.1, fun a => (tf a).trans (Algebra.smul_def _ _).symm⟩, gy, by
    rw [← Finset.prod_pow, Finset.prod_range]; simp only [(dn _).2, map_pow]⟩
end
def forallFramesWithSubgroup (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type), (J → AbsoluteValue T.KK ℝ) → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (J → ℝ) → (_ _ : Subgroup Y.Q) → (J → T.KK) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type) [Finite J] (v : J → AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) (r : J → ℝ) (N : Subgroup Y.Q) (U : OpenSubgroup Y.Q) (s : J → _), (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) →
    N ≤ U.toSubgroup → (N.subgroupOf U.toSubgroup).Normal → EveryKillingClassIsNorm p N U.toSubgroup → (∀ j, IsNonarchimedean (v j) ∧ (∀ c : Qb p, v j (algebraMap _ _ c) = ‖c‖) ∧ 0 < r j ∧ IsSmoothWithCoordinate (v j) D (fx _ T.af U) (s j) ∧ ∀ u ∈ U, ∃ d ∈ DistinguishedElements T (v j), d⁻¹ * u ∈ N) →
    R p Y T J v D ζ r N U.toSubgroup s
theorem exists_killingClassForms_pow_near (lu : SmoothLayersFormModPower) (mp : MeanOfTwoForms) (dv : FormDivisionLemma) (q : ℕ) (c₀ : ℝ) (h₀ : c₀ < 1) : ∃ c < (1 : ℝ), forallFramesWithSubgroup fun p _ _ T _ v D ζ r N U _ => p = q → ∀ ξ ∈ KillingClassForms T v D ζ r N N U c₀, ∀ ξ' ∈ KillingClassForms T v D ζ r N N U c₀,
    ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p - ξ ^ (p - 1) * ξ') ≤ (c * r j) ^ p := by
  obtain ⟨cM, cM1, mp⟩ := mp q
  obtain ⟨c₁, b1, b2, b3⟩ : ∃ c₁ : ℝ, c₁ < 1 ∧ c₀ ≤ c₁ ∧ 4 / 5 ≤ c₁ := ⟨max c₀ (4 / 5), max_lt h₀ (by norm_num), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨c, c1, c2, c3, c4⟩ := ((((continuous_pow q).tendsto' 1 1 (one_pow q)).eventually_const_lt b1).and ((lt_mem_nhds b1 : ∀ᶠ c in nhds 1, c₁ < c).and (lt_mem_nhds cM1))).exists_lt
  refine ⟨c, c1, ?_⟩
  rintro p _ Y T J _ v D ζ r N U s₀ z - - fk H rfl ξ ⟨O₁, e₁, n1, u1, k1, l1⟩ ξ' ⟨O₂, e₂, n2, u2, k2, l2⟩
  have pp : p.Prime := Fact.out
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  choose na cv r0 sm₀ ie using H
  have b0 : 0 < c₁ := by linarith
  have cp : c ^ p ≤ 1 := pow_le_one₀ (by linarith) c1.le
  have mo : ∀ j {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {ξ ρ ρ'}, ρ ≤ ρ' → IsLeadApproximation T (v j) D ζ e ξ ρ → IsLeadApproximation T (v j) D ζ e ξ ρ' := fun j _ _ _ _ _ h l => ⟨l.1, l.2.mono fun m a y k => (a y k).trans_le h⟩
  have zr : ∀ j {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {ξ ρ}, v j ξ < ρ → IsLeadApproximation T (v j) D ζ e ξ ρ → IsLeadApproximation T (v j) D ζ e 0 ρ := fun j _ _ _ _ h l => ⟨l.1, l.2.mono fun m a y k => by
    simpa using et_alt (na j) (a y k) h⟩
  have cr : ∀ j {a b : ℝ}, a ≤ b → a * r j ≤ b * r j := fun j _ _ h => mul_le_mul_of_nonneg_right h (r0 j).le
  have cr1 : ∀ j, c₁ * r j ≤ r j := fun j => (cr j b1.le).trans_eq (one_mul _)
  have cr0 : ∀ j, 0 < c₁ * r j := fun j => mul_pos b0 (r0 j)
  by_cases big : ∀ j, v j ξ < c₁ * r j
  · refine ⟨0, ⟨O₁, e₁, n1, u1, k1, fun j => ⟨by simpa using (r0 j).le, mo j (cr j c3.le) (zr j (big j) (mo j (cr j b2) (l1 j).2))⟩⟩, fun j => ?_⟩
    refine (pow_prime_sub_pow_mul_le_of_near (na j) (a := 0) (b := ξ') pp.ne_zero b0.le c2.le cp (l1 j).1 (l2 j).1 (by simpa using (big j).le) (by simpa using (cr0 j).le) ?_).2
    rw [zero_pow pp.ne_zero, zero_pow (Nat.sub_pos_of_lt pp.one_lt).ne', zero_mul, sub_zero, map_zero]
    exact pow_nonneg ((cr0 j).le.trans (cr j c3.le)) _
  obtain ⟨j₀, big⟩ := not_forall.1 big
  have ls : ∀ O : OpenSubgroup Y.Q, O.toSubgroup ≤ U → ∀ j, ∃ s, IsSmoothWithCoordinate (v j) D (fx _ T.af O) s := fun O h j => ((lu p Y T (v j) D ζ U _ (na j) (cv j) z (sm₀ j)).2.2.1 O h).1
  obtain ⟨O, e, e', n, u, k, k', l⟩ : ∃ (O : OpenSubgroup Y.Q) (e e' : O.toSubgroup →* Multiplicative ℤ_[p]), N ≤ O ∧ O.toSubgroup ≤ U ∧ (∀ d : O.toSubgroup, d.1 ∈ N → e d = 1) ∧ (∀ d : O.toSubgroup, d.1 ∈ N → e' d = 1) ∧
      ∀ j, IsLeadApproximation T (v j) D ζ e ξ (c₁ * r j) ∧ IsLeadApproximation T (v j) D ζ e' ξ' (c₁ * r j) :=
    ⟨O₁ ⊓ O₂, e₁.comp (inclusion inf_le_left), e₂.comp (inclusion inf_le_right), le_inf n1 n2, le_trans inf_le_left u1, fun d m => k1.2.2 _ m, fun d m => k2.2.2 _ m, fun j =>
      ⟨(leadApproximation_restrict_subgroup (na j) (cv j) z lu _ (ls _ u1 j).choose_spec (mo j (cr j b2) (l1 j).2) (cr0 j)).2, (leadApproximation_restrict_subgroup (na j) (cv j) z lu _ (ls _ u2 j).choose_spec (mo j (cr j b2) (l2 j).2) (cr0 j)).2⟩⟩
  choose sO hO using ls O u
  obtain ⟨i, hi⟩ := (eventually_all.2 fun j => dv p Y T (v j) D ζ O _ (na j) (cv j) z (hO j) e e' (r j) (101 / 100 * r j) (fun ρ h =>
    ⟨zr j ((l1 j).1.trans_lt h) (mo j ((cr1 j).trans h.le) (l j).1), zr j ((l2 j).1.trans_lt h) (mo j ((cr1 j).trans h.le) (l j).2)⟩) (r0 j) (by linarith [r0 j])).exists
  obtain ⟨A, A1, A2⟩ := g2_op (l j₀).1.1 i
  obtain ⟨B, B1, B2⟩ := g2_op (l j₀).2.1 i
  obtain ⟨V, lV, mV⟩ : ∃ (V : OpenSubgroup Y.Q) (h : V.toSubgroup ≤ O.toSubgroup), ∀ d : O.toSubgroup, d.1 ∈ V.toSubgroup ↔ (p : ℤ_[p]) ^ i ∣ (e d).toAdd ∧ (p : ℤ_[p]) ^ i ∣ (e' d).toAdd :=
    ⟨⟨(A ⊓ B).map (Subgroup.subtype _), O.isOpen.isOpenMap_subtype_val _ (A1.inter B1)⟩, map_subtype_le _, fun d => (mem_map_iff_mem Subtype.val_injective).trans (and_congr (A2 d) (B2 d))⟩
  replace hi := fun j s => hi j V s fun d => ⟨fun m => ⟨⟨d, lV m⟩, rfl, (mV _).1 m⟩, fun ⟨o, a, b⟩ => a ▸ (mV o).2 b⟩
  have NV : N ≤ V.toSubgroup := fun a m => (mV ⟨a, n m⟩).2 (by simp [k ⟨a, n m⟩ m, k' ⟨a, n m⟩ m])
  have r1 := fun j => leadApproximation_restrict_subgroup (na j) (cv j) z lu lV (hO j) (l j).1 (cr0 j)
  have r2 := fun j => (leadApproximation_restrict_subgroup (na j) (cv j) z lu lV (hO j) (l j).2 (cr0 j)).2
  obtain ⟨f, fc, q⟩ := g2_div (r1 j₀).2.1 i fun d => ((mV (inclusion lV d)).1 d.2).1
  obtain ⟨f', fc', q'⟩ := g2_div (r2 j₀).1 i fun d => ((mV (inclusion lV d)).1 d.2).2
  have kl : ∀ (e : V.toSubgroup →* Multiplicative ℤ_[p]) d, (e ^ p ^ i) d = 1 → e d = 1 := fun e d o =>
    (mul_eq_zero.1 ((toAdd_pow_prime_pow_apply e i d).symm.trans o)).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero))
  have t1 : ∀ d : V.toSubgroup, d.1 ∈ N → f d = 1 := fun d m => kl f d (q ▸ k _ m)
  have t2 : ∀ d : V.toSubgroup, d.1 ∈ N → f' d = 1 := fun d m => kl f' d (q' ▸ k' _ m)
  rw [← q] at r1
  rw [← q'] at r2
  choose s sm using ls V (lV.trans u)
  have rf : ∀ j y, Km T ζ f 1 y → v j (p ^ i * (p * D y / y) - ξ) < c₁ * r j := fun j y k => by
    convert (r1 j).1 _ _ y (sm j) (by rw [pow_add, pow_one, mul_assoc]; exact (absoluteValue_prime_mul_lt_four_fifths (cv j) Y.odd z1 (r0 j) (hi j _ (sm j))).trans_le (cr j b3)) (isKummerRoot_pow_prime_pow z k i) using 3
    ring
  obtain ⟨d₀, hd⟩ : ∃ d, ¬ (p : ℤ_[p]) ^ 1 ∣ (f d).toAdd := not_forall.1 fun a => big (by
    simpa using rf j₀ 1 ⟨one_ne_zero, fun d => by rw [map_one, (g2_c1 (z 1).1 _).2 (a d), one_smul]⟩)
  rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at hd
  obtain ⟨w, hw⟩ := hd.exists_left_inv
  obtain ⟨d, hd⟩ : ∃ d, (p : ℤ_[p]) ^ 1 ∣ (f d).toAdd - (1 : ℕ) := ⟨d₀ ^ w.appr 1, by
    rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_one, ← hw, ← sub_mul]
    exact (dvd_sub_comm.1 (g2_as w 1)).mul_right _⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : T.KK ≃ₐ[fx (Qb p) T.af V] T.KK, ∀ a, σ a = T.af d a := ⟨AlgEquiv.ofRingEquiv (f := T.af d) fun a => (tower_mem_fixedField_iff T _ _).1 a.2 _ d.2, fun _ => rfl⟩
  obtain ⟨C, C1, C2⟩ := g2_op fc 1
  obtain ⟨W, lW, mW⟩ : ∃ (W : OpenSubgroup Y.Q) (h : W.toSubgroup ≤ V.toSubgroup), ∀ d : V.toSubgroup, d.1 ∈ W.toSubgroup ↔ (p : ℤ_[p]) ^ 1 ∣ (f d).toAdd :=
    ⟨⟨C.map (Subgroup.subtype _), V.isOpen.isOpenMap_subtype_val _ C1⟩, map_subtype_le _, fun d => (mem_map_iff_mem Subtype.val_injective).trans (C2 d)⟩
  have NW : N ≤ W.toSubgroup := fun a m => (mW ⟨a, NV m⟩).2 (by simp [t1 ⟨a, NV m⟩ m])
  have W3 : IsOpen (W.toSubgroup.subgroupOf V.toSubgroup : Set V.toSubgroup) := W.isOpen.preimage continuous_subtype_val
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have := Subgroup.quotient_finite_of_isOpen _ W3
  have := (W.toSubgroup.subgroupOf V.toSubgroup).finiteIndex_of_finite_quotient
  obtain ⟨t, tc, tN, rfl⟩ := fk V (lV.trans u) _ f' V.isOpen W3 (fun a m => NW m) ⟨NV, fc', t2⟩
  have kc : Continuous (t.comp ((inclusion lW).codRestrict _ fun d => d.2)) := tc.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  choose s' sm' using ls W (lW.trans (lV.trans u))
  obtain ⟨M, hM⟩ := (eventually_all.2 fun j => ((tendsto_add_atTop_nat i).eventually (r2 j).2).and (eventually_pow_mul_lt (g2_v1 (cv j) (z 1).1) (p ^ (i + 1) * D (s' j)) (cr0 j))).exists
  obtain ⟨g, kg⟩ := ((lu p Y T _ D ζ W _ (na j₀) (cv j₀) z (sm' j₀)).2.2.2 _ M kc).1
  obtain ⟨y₀, k₀⟩ := ((lu p Y T _ D ζ V _ (na j₀) (cv j₀) z (sm j₀)).2.2.2 _ 1 fc).1
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have key : ∀ j, v j (p ^ (M + (i + 1)) * D g / g) ≤ r j ∧ v j ((p ^ (M + (i + 1)) * D g / g) ^ p - ξ ^ (p - 1) * ξ') ≤ (c * r j) ^ p := fun j => by
    obtain ⟨d', i', m'⟩ := ie j d (u (lV d.2))
    have dV : d' ∈ V.toSubgroup := by simpa using mul_mem d.2 (inv_mem (NV m'))
    obtain ⟨η, G, y, x, sp, ky⟩ := exists_radicial_step_of_inertia_acts (na j) (cv j) z (sm j) k₀ hd (d' := ⟨d', dV⟩) (by
      have := t1 (⟨d', dV⟩⁻¹ * d) m'
      rwa [map_mul, map_inv, inv_mul_eq_one] at this) i' σ hσ
    obtain ⟨a, ka, gy, ha⟩ := exists_kummerRoot_transfer_norm z lW ky mW t kg hσ sp.2.2.2.2.2.2
    have e1 := rf j y ky
    have e2 := (hM j).1 a (isKummerRoot_pow_prime_pow z ka i)
    rw [add_comm, pow_add, mul_div_assoc, mul_assoc, ← Nat.cast_pow p M, ← g2_dp D ka.1] at e2
    have P0 : 0 < v j (p ^ i) := (v j).pos (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero))
    have dw : ∀ b, v j (p ^ i * b) ≤ r j → v j b ≤ r j / v j (p ^ i) := fun b h => by rwa [le_div_iff₀' P0, ← map_mul]
    have h := mp p _ (v j) D _ Y.odd (na j) (cv j) rfl _ η G y x σ (r j / v j (p ^ i)) sp (by
      have := pow_le_pow_left₀ (by positivity) (hi j G sp.2.2.2.1) 20
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine (le_of_eq (by rw [map_mul]; ring)).trans (this.trans ?_)
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) (show (2 : ℝ) ≤ p by exact_mod_cast pp.two_le)) (by positivity)) _ gy _ ha
      (dw _ (absoluteValue_le_of_sub_le (na j) (e2.le.trans (cr1 j)) (l2 j).1)) (dw _ (absoluteValue_le_of_sub_le (na j) (e1.le.trans (cr1 j)) (l1 j).1))
    refine pow_prime_sub_pow_mul_le_of_near (na j) pp.ne_zero b0.le c2.le cp (l1 j).1 (l2 j).1 e1.le e2.le (le_trans ?_ ((pp.odd_of_ne_two Y.odd).pow_le_pow.2 (cr j c4.le)))
    rw [← mul_div_assoc cM, div_pow (cM * _), le_div_iff₀' (by positivity), ← map_pow, ← map_mul, mul_div_assoc, g2_dp D kg.1, mul_sub, ← mul_pow, ← pow_sub_one_mul pp.ne_zero ((p : T.KK) ^ i), mul_mul_mul_comm, ← mul_pow] at h
    convert h using 4
    push_cast
    ring
  refine ⟨_, ⟨W, _ ^ p ^ (i + 1), NW, lW.trans (lV.trans u), ⟨NW, kc.pow _, fun a m => ?_⟩, fun j => ⟨(key j).1, mo j (cr j c3.le)
    (((lu p Y T _ D ζ W _ (na j) (cv j) z (sm' j)).2.2.2 _ _ (kc.pow _)).2 _ g (isKummerRoot_pow_prime_pow z kg (i + 1)) (by rw [pow_add, mul_assoc]; exact (hM j).2))⟩⟩, fun j => (key j).2⟩
  rw [MonoidHom.pow_apply, MonoidHom.comp_apply, tN _ m, one_pow]
theorem g2_of (lu : SmoothLayersFormModPower) (mp : MeanOfTwoForms) (dv : FormDivisionLemma) : G2 := fun q c₀ h₀ =>
  let ⟨c, h, k⟩ := exists_killingClassForms_pow_near lu mp dv q c₀ h₀
  ⟨c, h, fun p _ Y T J _ v D ζ r N => k p Y T J v D ζ r N⟩
end ProPGrothendieck.CurveTowers.T.K
