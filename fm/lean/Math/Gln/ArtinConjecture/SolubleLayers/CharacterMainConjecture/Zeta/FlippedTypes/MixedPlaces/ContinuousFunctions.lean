import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.StrongApproximation
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open NumberField IsDedekindDomain Filter Topology
variable {F R : Type} [Field F] [NumberField F] [NormedField R] {Cn Po Et P : Set (Pl F)} {f : F × F → R} {v : Pl F} {p : ℕ}

def Cmp (j : F →+* R) (v : Pl F) : Prop := ∀ x y, ‖j x‖ ≤ ‖j y‖ ↔ v.valuation F x ≤ v.valuation F y

def LC {X : Type} (V W : Set (Pl F)) (g : F × F → X) : Prop :=
  ∃ M > 0, ∀ x x' : F × F, Near V M x.1 x'.1 → Near W M x.2 x'.2 → g x = g x'

theorem Cmp.eq_one {j : F →+* R} (h : Cmp j v) {x} : ‖j x‖ = 1 ↔ v.valuation F x = 1 := by
  simpa [le_antisymm_iff] using (h x 1).and (h 1 x)

theorem Cmp.tendsto {j : F →+* R} (h : Cmp j v) (p0 : p ≠ 0) (hp : ‖(p : R)‖ < 1) {b : ℕ → F}
    (hb : ∀ c : F, c ≠ 0 → ∀ᶠ n in atTop, v.valuation F (b n) ≤ v.valuation F c) : Tendsto (fun n => j (b n)) atTop (𝓝 0) :=
  Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε hp
    exact (hb (p ^ r) (by simp [p0])).mono fun n hn => by rw [dist_zero_right]; exact ((h _ _).2 hn).trans_lt (by simpa)

theorem ev_fact (x : F) {c : F} (hc : c ≠ 0) : ∀ᶠ n : ℕ in atTop, ∀ (v : Pl F) (y : F),
    v.valuation F y ≤ v.valuation F n.factorial → v.valuation F (y * x) ≤ v.valuation F c := by
  obtain ⟨m, hm, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic (x / c))).exists_integral_multiple
  filter_upwards [eventually_ge_atTop m.natAbs] with n hn v y hy
  obtain ⟨a, e⟩ := Int.dvd_natCast.2 (Nat.dvd_factorial (by simpa) hn)
  have : n.factorial * x = a • m • (x / c) * c := by rw [← Int.cast_natCast, e]; simp; field_simp
  grw [map_mul, hy, ← map_mul, this, map_mul]
  exact mul_le_of_le_one_left' (HeckeSeries₂.val_int v ⟨_, h.zsmul a⟩)

theorem near_dvd {M N : ℕ} {x y : F} (h : Near P N x y) (d : M ∣ N) : Near P M x y := fun v hv => (h v hv).trans (HeckeSeries₂.val_dvd v d)

theorem near_symm {M : ℕ} {x y : F} (h : Near P M x y) : Near P M y x := fun v hv => ((v.valuation F).map_sub_swap y x).trans_le (h v hv)

theorem near_unit {M : ℕ} {x y : F} (h : Near P (M * p) x y) (hv : v ∈ P) (hp : v.valuation F p < 1) (hx : v.valuation F x = 1) :
    v.valuation F y = 1 ∧ v.valuation F (x⁻¹ - y⁻¹) ≤ v.valuation F M := by
  have hy := (Valuation.map_eq_of_sub_lt _ (hx ▸ (near_dvd (near_symm h) (dvd_mul_left p M) v hv).trans_lt hp)).trans hx
  refine ⟨hy, ?_⟩
  rw [inv_sub_inv (by rintro rfl; simp at hx) (by rintro rfl; simp at hy)]
  simpa [hx, hy] using near_dvd (near_symm h) (dvd_mul_right M p) v hv

theorem LC.of_ne {V W : Set (Pl F)} {M : ℕ} (hM : 0 < M)
    (h : ∀ x x' : F × F, f x ≠ 0 → Near V M x.1 x'.1 → Near W M x.2 x'.2 → f x = f x') : LC V W f :=
  ⟨M, hM, fun x x' a b => by
    have := (h x x' · a b); have := (h x' x · (near_symm a) (near_symm b)); grind⟩

theorem bounded (h : IsCts Cn Po Et f) (h1 : Cn.Finite) (h2 : Po.Finite) : ∃ C, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨M, hM, sup⟩ := h.supp; obtain ⟨N, hN, ct⟩ := h.cont 1 one_pos
  have M0 : (M : F) ≠ 0 := by simp [hM.ne']
  have ne : ((M * N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  let I := Ideal.span {((M * N : ℕ) : 𝓞 F)}
  have : Finite (𝓞 F ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [I, hM.ne', hN.ne'])
  have rep (x : F) (hx : ∀ v : Pl F, v.valuation F x ≤ 1) : ∃ a : 𝓞 F ⧸ I, ∀ v : Pl F, v.valuation F (x - (a.out : 𝓞 F)) ≤ v.valuation F (M * N : ℕ) := by
    obtain ⟨x, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F x hx
    obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk I x)).symm)
    refine ⟨Ideal.Quotient.mk I x, fun v => ?_⟩
    rw [← map_sub (algebraMap (𝓞 F) F), e, map_mul, map_natCast, map_mul]; exact mul_le_of_le_one_right' (HeckeSeries₂.val_int v b)
  obtain ⟨C, hC⟩ := Finite.exists_le fun a : (𝓞 F ⧸ I) × (𝓞 F ⧸ I) => ‖f (((a.1.out : 𝓞 F) : F) / M, ((a.2.out : 𝓞 F) : F))‖
  refine ⟨max (C + 1) 0, fun (x, y) => ?_⟩
  by_cases z : f (x, y) = 0; · simp [z]
  obtain ⟨sx, -, sy⟩ := sup x y z
  obtain ⟨t, t1, t2⟩ := HeckeSeries₂.approx h1 ne fun _ => M * x
  obtain ⟨u, u1, u2⟩ := HeckeSeries₂.approx h2 ne fun _ => y
  obtain ⟨a, ha⟩ := rep (M * x - t) fun v => by
    by_cases hv : v ∈ Cn
    · rw [Valuation.map_sub_swap]; exact (t1 ⟨v, hv⟩).trans (HeckeSeries₂.val_nat _ _)
    · exact Valuation.map_sub_le _ (by simpa using sx v hv) ((t2 v hv).trans (HeckeSeries₂.val_nat _ _))
  obtain ⟨b, hb⟩ := rep u fun v => by
    by_cases hv : v ∈ Po
    · simpa using Valuation.map_add_le _ ((u1 ⟨v, hv⟩).trans (HeckeSeries₂.val_nat _ _)) (sy v hv).le
    · exact (u2 v hv).trans (HeckeSeries₂.val_nat _ _)
  refine le_max_of_le_left ((norm_le_insert' _ _).trans (add_le_add (hC (a, b)) (ct _ _ _ _ (fun v hv => ?_) (near_dvd (fun v hv => ?_) (dvd_mul_left N M)))))
  · rw [sub_div' M0, map_div₀, div_le_iff₀' ((Valuation.pos_iff _).2 M0), mul_comm x]
    convert Valuation.map_add_le _ (ha v) (t2 v hv) using 1
    · congr 1; ring
    · simp
  · simpa using Valuation.map_sub_le _ (hb v) (u1 ⟨v, hv⟩)

theorem isCts_smul (h : IsCts Cn Po Et f) (c : R) {Et'} (le : Et' ⊆ Et) : IsCts Cn Po Et' (c • f) where
  supp := h.supp.imp fun _ => .imp_right fun h x y z => (h x y (right_ne_zero_of_mul z)).imp_right (.imp_left fun h v hv => h v (le hv))
  cont ε hε := by
    obtain ⟨δ, hδ, e⟩ := exists_pos_mul_lt hε ‖c‖
    exact (h.cont δ hδ).imp fun M => .imp_right fun h x x' y y' a b => by
      simp only [Pi.smul_apply, ← smul_sub, norm_smul]; grw [h _ _ _ _ a b, e]

theorem isCts_comp_inv_snd (h : IsCts Cn Po Et f) (p0 : p ≠ 0) (hp : ∀ v ∈ Po, v.valuation F p < 1) : IsCts Cn Po Et fun z => f (z.1, z.2⁻¹) := by
  obtain ⟨M, hM, sup⟩ := h.supp
  replace sup := fun x y => sup x y⁻¹
  simp only [map_inv₀, inv_eq_one] at sup
  refine ⟨⟨M, hM, sup⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN, ct⟩ := h.cont ε hε
  refine ⟨N * p, by positivity, fun x x' y y' a b => ?_⟩
  by_cases z : f (x, y⁻¹) = 0
  · by_cases z' : f (x', y'⁻¹) = 0; · simp [z, z', hε.le]
    exact ct _ _ _ _ (near_dvd a (dvd_mul_right _ _)) (near_symm fun v hv => (near_unit (near_symm b) hv (hp v hv) ((sup _ _ z').2.2 v hv)).2)
  exact ct _ _ _ _ (near_dvd a (dvd_mul_right _ _)) fun v hv => (near_unit b hv (hp v hv) ((sup _ _ z).2.2 v hv)).2

theorem isCts_snd_mul (h : IsCts Cn Po Et f) (h1 : Cn.Finite) (h2 : Po.Finite) (p0 : p ≠ 0) (hp : ‖(p : R)‖ < 1) {j : F →+* R} (hj : Cmp j v) (hv : v ∈ Po) :
    IsCts Cn Po Et fun z => j z.2 * f z := by
  obtain ⟨M, hM, sup⟩ := h.supp
  refine ⟨⟨M, hM, fun x y z => sup x y (right_ne_zero_of_mul z)⟩, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := bounded h h1 h2
  obtain ⟨δ, hδ, e⟩ := exists_pos_mul_lt (half_pos hε) C
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ hp
  obtain ⟨N, hN, ct⟩ := h.cont _ (half_pos hε)
  refine ⟨N * p ^ r, by positivity, fun x x' y y' a b => ?_⟩
  wlog z : f (x, y) ≠ 0 generalizing x x' y y'
  · by_cases z' : f (x', y') = 0; · simp [not_not.1 z, z', hε.le]
    rw [norm_sub_rev]; exact this _ _ _ _ (near_symm a) (near_symm b) z'
  have d : ‖j (y - y')‖ ≤ δ := ((hj _ _).2 (near_dvd b (dvd_mul_left _ _) v hv)).trans (by simpa using hr.le)
  have : j y * f (x, y) - j y' * f (x', y') = j y * (f (x, y) - f (x', y')) + f (x', y') * j (y - y') := by rw [map_sub]; ring
  dsimp only
  grw [this, norm_add_le, norm_mul, norm_mul, hj.eq_one.2 ((sup _ _ z).2.2 v hv), d, hC (x', y'),
    ct _ _ _ _ (near_dvd a (dvd_mul_right _ _)) (near_dvd b (dvd_mul_right _ _))]
  linarith

theorem lc_test (e : ℂ →+* R) (p0 : p ≠ 0) (hp : ∀ v ∈ P, v.valuation F p < 1) (hv : v ∈ P) {φ : F × UnitsAt P → ℂ} (hφ : IsTest P ∅ 0 φ) (γ : Fˣ)
    (sup : ∀ z, f z ≠ 0 → ∀ v ∈ P, v.valuation F (γ * z.2) = 1) (eq : ∀ z, e (φ z) = f (γ * z.1, (γ.1 * z.2.1)⁻¹)) :
    LC Pᶜ P f ∧ ∀ z, f z ∈ e.fieldRange := by
  have key (z : F × F) (h : ∀ v ∈ P, v.valuation F (γ * z.2) = 1) : ∃ y : UnitsAt P, y.1.1 = (γ * z.2)⁻¹ ∧ e (φ (z.1 * γ.1⁻¹, y)) = f z :=
    ⟨⟨.mk0 (γ * z.2) fun e => by have := h v hv; rw [e] at this; simp at this, h⟩⁻¹, rfl, by
      rw [eq]; congr 1; ext; exacts [by simp [mul_comm z.1], show (γ.1 * (γ * z.2)⁻¹)⁻¹ = _ by simp [mul_comm z.2⁻¹]]⟩
  obtain ⟨M, hM, -, h, -⟩ := hφ
  have ne : ((M * p : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  obtain ⟨n, n1, n2⟩ := ((ev_fact γ.1⁻¹ ne).and (ev_fact γ.1 ne)).exists
  refine ⟨.of_ne n.factorial_pos fun z z' ne a b => ?_, fun z => ?_⟩
  · have u (v) (hv : v ∈ P) := near_unit (M := M) (y := γ * z'.2) (fun v hv => by rw [← mul_sub, mul_comm]; exact n2 v _ (b v hv)) hv (hp v hv) (sup z ne v hv)
    obtain ⟨y, y1, y2⟩ := key z (sup z ne); obtain ⟨y', y3, y4⟩ := key z' fun v hv => (u v hv).1
    rw [← y2, ← y4]
    exact congrArg e (h _ _ _ _ (near_dvd (fun v hv => by rw [← sub_mul]; exact n1 v _ (a v hv)) (dvd_mul_right M p))
      fun v hv => by rw [y1, y3]; exact (u v hv).2)
  by_cases ne : f z = 0; · exact ne ▸ zero_mem _
  exact ⟨_, (key z (sup z ne)).choose_spec.2⟩

end ArtinSoluble.C.Zeta.Flip.MixedPlaces
