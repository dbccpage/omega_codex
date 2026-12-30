import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
theorem exists_km_and_norm_ratio_sub_one_le (lu : CurveTowers.T.K.SmoothLayersFormModPower) : W.ForAllValuedEllipticModels fun p _ Y T t _ e v ζ => ∀ α, TendsToPeriod t e v ζ α → (∀ (l : Y.Q →* Multiplicative ℤ_[p]) m, Continuous l → ∃ y, Km T ζ (MonoidHom.comp l (⊤ : Subgroup _).subtype) m y) ∧ ∀ a, ‖α a / (p * α (a + 1)) - 1‖ ≤ (p : ℝ)⁻¹ := by
  intro p hp Y T t t' e ab _ v ζ na hv hζ α ⟨⟨s, hs⟩, a0, hα⟩
  have km := fun (l : Y.Q →* Multiplicative ℤ_[p]) m (c : Continuous l) => ((lu p Y T v e.D ζ ⊤ s na hv hζ hs).2.2.2 (MonoidHom.comp l (⊤ : Subgroup _).subtype) m (c.comp continuous_subtype_val)).1
  refine ⟨km, fun a => ?_⟩
  obtain ⟨m, h1, h2⟩ := ((hα a).2.2.and (hα (a + 1)).2.2).exists
  obtain ⟨y, hy⟩ := km t m ab.2.1
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.one_le
  have A0 := norm_pos_iff.2 a0
  have := na (p ^ m * e.D y / y - algebraMap _ _ (p ^ (a + 1) * α (a + 1))) (-(p ^ m * e.D y / y - algebraMap _ _ (p ^ a * α a)))
  rw [← sub_eq_add_neg, sub_sub_sub_cancel_left, ← map_sub, hv, v.map_neg] at this
  replace := this.trans (max_le ((h2 y hy).le.trans (div_le_div_of_nonneg_left A0.le (by positivity) (le_self_pow₀ p1 (by omega)))) ((h1 y hy).le.trans (div_le_div_of_nonneg_left A0.le (by positivity) (le_self_pow₀ p1 (by omega)))))
  have n : ‖(p : Qb p) ^ (a + 1) * α (a + 1)‖ = ‖α 0‖ := by rw [norm_mul, norm_pow, padicAlgCl_norm_prime₂, (hα _).1, inv_pow]; field_simp
  have n0 := norm_pos_iff.1 (n ▸ A0)
  rw [show α a / (p * α (a + 1)) - 1 = (p ^ a * α a - p ^ (a + 1) * α (a + 1)) / (p ^ (a + 1) * α (a + 1)) by
    have := left_ne_zero_of_mul n0; have := right_ne_zero_of_mul n0; have : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero; field_simp; ring, norm_div, n, div_le_iff₀ A0]
  rwa [div_eq_inv_mul] at this
theorem powerConvergence_big (l1 : W.L1) : ForAllTowersWithLimitField fun p _ _ T t t' e ζ α _ _ _ _ L => ∀ C ε k, Fa t t' e α L C → t ε = ofAdd 1 → t' ε = 1 → (∀ s, AreApartOnHighLevels t t' k e.O (mv T (ε ^ p ^ s) e.O)) ∧
    (∀ᶠ s in atTop, ‖uu t t' e α L k (mv T (ε ^ p ^ s) e.O)‖ = (‖ζ 1 - 1‖⁻¹ ^ 2) ^ p ^ (s + 1)) ∧ Tendsto (fun s => ‖uu t t' e α L k (mv T (ε ^ p ^ s) e.O)‖) atTop atTop := by
  intro p hp Ω _ _ _ v p2 na hv Y T t t' e ζ α L ι ab ok hζ hα C ε k F e1 e2
  have ap : ∀ s, AreApartOnHighLevels t t' k e.O (mv T (ε ^ p ^ s) e.O) := fun s => F.apart_move_of_eventually_not_mem ok.1 ((eventually_gt_atTop s).mono fun a h o => by
    have := (mem_lv_iff_pow_dvd.1 o).1
    simp only [map_pow, e1, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, Nat.cast_pow] at this
    exact h.not_ge ((pow_dvd_pow_iff (Nat.cast_ne_zero.2 hp.1.ne_zero) PadicInt.prime_p.not_unit).1 this))
  have z1 : ∀ n, ‖ζ (n + 1) - 1‖ ^ p ^ n = ‖ζ 1 - 1‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' p, pow_mul, ← ih]; congr 1; exact (norm_primitiveRoot_sub_one_bounds p2 hζ n).2.2
  have q := ((l1 p Y T t t' e ab ok _ ζ (isNonarchimedean_comp_and_apply_algebraMap na hv ι).1 (isNonarchimedean_comp_and_apply_algebraMap na hv ι).2 hζ α k _ _ hα rfl rfl).2 ε e1 e2).mono fun s h => tendsto_nhds_unique (tendsto_norm_pow_of_mapsIntoFinitePadicExtension hv (F.pt (ap s)).1)
    ((tendsto_const_nhds (x := (‖ζ 1 - 1‖⁻¹ ^ 2) ^ p ^ (s + 1))).congr' (((eventually_gt_atTop s).filter_mono L.le).mono fun a ha => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt ha
      have := h _ ha
      rw [show s + n + 1 - s = n + 1 by omega] at this
      simp only [eq_inv_of_mul_eq_one_left this, ← z1 n, inv_pow, ← pow_mul]; congr 2; ring))
  have z0 : 0 < ‖ζ 1 - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 ((hζ 1).1.ne_one (by simpa using hp.1.one_lt)))
  exact ⟨ap, q, (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ ((one_lt_inv₀ z0).2 (norm_primitiveRoot_sub_one_bounds p2 hζ 0).2.1) two_ne_zero)).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).comp (tendsto_add_atTop_nat 1)).congr' (q.mono fun s h => h.symm)⟩
theorem norm_sub_div_add_le_max_mul {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {f : Cubic K} {u w b κ : K} {C : ℝ} (h : LiesOnCubicCurve f (u + κ) w) (o : ‖b - w / u‖ ≤ C * ‖u / w‖) (q : ‖κ‖ + ‖f.b‖ + ‖f.c‖ + ‖f.d‖ + 1 < ‖u‖) :
    ‖b - w / (u + κ)‖ ≤ max C ‖κ‖ * ‖(u + κ) / w‖ := by
  have := norm_nonneg κ; have := norm_nonneg f.b; have := norm_nonneg f.c; have := norm_nonneg f.d
  have n : ‖u + κ‖ = ‖u‖ := t1_eq (by simp; linarith)
  have u0 : 0 < ‖u‖ := by linarith
  have u1 : 1 ≤ ‖u‖ := by linarith
  have w2 : ‖w‖ ^ 2 ≤ ‖u‖ ^ 3 := by
    rw [← norm_pow, (w2_on.1 h).2.2]
    refine t1_add (t1_add (t1_add (by rw [norm_pow, n]) ?_) ?_) (le_trans (by linarith) (le_self_pow₀ u1 three_ne_zero)) <;> rw [norm_mul]
    · rw [norm_pow, n, pow_succ' _ 2]; gcongr; linarith
    · rw [n, pow_succ _ 2]; gcongr; nlinarith
  rw [show b - w / (u + κ) = b - w / u + κ * (w / (u * (u + κ))) by have := norm_pos_iff.1 u0; have := norm_pos_iff.1 (n ▸ u0); field_simp; ring, norm_div (u + κ), n]
  refine t1_add (o.trans (by rw [norm_div]; gcongr; exact le_max_left _ _)) ?_
  rw [norm_mul, norm_div, norm_mul, n]
  refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity)
  by_cases w0 : ‖w‖ = 0
  · simp [w0]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
theorem orbit_coordinates_mem_subfield {K : Type} [Field K] {f ξ η ζ c} {x y z : ℤ → K} (q : 1 < p ^ 2) (h : TorsionTranslatesData p f ξ η ζ c x y z) {A : Subfield K} (a : ξ 1 ∈ A) (b : η 1 ∈ A) (x0 : x 0 ∈ A) (y0 : y 0 ∈ A) (i : ℕ) : x i ∈ A ∧ y i ∈ A := by
  induction i with
  | zero => exact ⟨x0, y0⟩
  | succ i ih =>
    obtain ⟨-, -, -, e1, e2⟩ := (h.2.2.2.2.2 i).2.2.2.2 1 _ one_pos q rfl
    have m : ph (x i) (y i) (ξ 1) (η 1) ∈ A := div_mem (add_mem ih.2 b) (sub_mem ih.1 a)
    have o : x (i + (1 : ℕ)) ∈ A := e1 ▸ sub_mem (sub_mem (sub_mem (pow_mem m 2) ih.1) a) (h.2.1 ▸ neg_mem a)
    rw [Nat.cast_add]; exact ⟨o, e2 ▸ sub_mem (neg_mem ih.2) (mul_mem m (sub_mem o ih.1))⟩
theorem po_bot_totalDegree_aeval {K I J : Type} [Field K] (G : MvPolynomial I ℤ) (g : I → J → K) : IsPolynomialOfDegreeLE₂ (⊥ : Subring K) g G.totalDegree fun j => MvPolynomial.aeval (g · j) G :=
  isPolynomialOfDegreeLE_bot_of_restrictTotalDegree ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 le_rfl) le_rfl fun _ => rfl
namespace Fa
variable (F : Fa t t' e α L C) (s1 : t σ = 1) (s2 : t' σ = ofAdd 1)
include F s1 s2
theorem level_coordinates_eq_pow (w4 : W4) (hα : L.Lc (fun n => α (n - 1) / (p * α n)) 1) (s : ℕ) : uu t t' e α L (2 + s) (mv T ((σ ^ p ^ s) ^ 1) e.O) = uu t t' e α L 2 (mv T (σ ^ 1) e.O) ^ p ^ s ∧ ww t t' e α L (2 + s) (mv T ((σ ^ p ^ s) ^ 1) e.O) = ww t t' e α L 2 (mv T (σ ^ 1) e.O) ^ p ^ s ∧
    ∀ i, uu t t' e α L (2 + s) (e.E i) = uu t t' e α L 2 (e.E i) ^ p ^ s := by
  simp only [pow_one]
  induction s with
  | zero => simp
  | succ s ih =>
    have n : ∀ s, ¬ p ^ (2 + s) ∣ p ^ s := fun s o => by have := (Nat.pow_dvd_pow_iff_le_right hp.1.one_lt).1 o; omega
    have a := fun s => F.areApartOnHighLevels_of_not_dvd s1 s2 (n s)
    have w := fun a => w4 p Y T t t' e F.ab F.ok a (2 + s) _ _ rfl rfl
    have w' := fun a => (w a).2 _ (mt (pow_mem_lv_iff_pow_dvd s1 s2 _).1 (n s))
    simp only [← pow_mul, ← pow_succ] at w'
    simp only [pow_succ p, pow_mul (uu t t' e α L _ _), pow_mul (ww t t' e α L _ _), ← ih.1, ← ih.2.1, ← ih.2.2]
    exact ⟨F.fr hα (F.cm _ _ (a s)).1 (F.pt (a s)).1 (F.pt (a (s + 1))).1 fun a => (w' a).1, F.fr hα (F.cm _ _ (a s)).2 (F.pt (a s)).2 (F.pt (a (s + 1))).2 fun a => (w' a).2,
      fun i => F.fr hα (F.cm _ _ (F.apE _ i)).1 (F.pt (F.apE _ i)).1 (F.pt (F.apE (2 + (s + 1)) i)).1 fun a => (w a).1 i⟩
theorem cycle_on_higher_level (p2 : p ≠ 2) {s b} {y : ℕ → T.KK} (hy : ∀ᶠ a in L.F, y a ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a (2 + s))) (o : FamilyLimitCondition t t' e α L (y - M.fs t t' e α (2 + s) (mv T σ e.O)) b) {c : ℕ} (c0 : (c : L.K) ≠ 0) (hc : FamilyLimitCondition t t' e α L (∑ j ∈ range (p ^ 2 * p ^ s), T.af (σ ^ j) ∘ y) c)
    {κ} (hκ : κ = (uu t t' e α L (2 + s) (mv T ((σ ^ p ^ s) ^ 1) e.O) + (ff t t' e α L (2 + s)).b) / 2) : ∃ ζ, ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∃ x y', TorsionTranslatesData p (sc (ff t t' e α L (2 + s)) κ) (fun j => uu t t' e α L (2 + s) (mv T ((σ ^ p ^ s) ^ j) e.O) + κ)
      (fun j => ww t t' e α L (2 + s) (mv T ((σ ^ p ^ s) ^ j) e.O)) ζ c x y' fun n => ∑ l ∈ range (p ^ s), LimitValueOfFamily L y (tl ι (σ ^ (p ^ s * n + l : ℤ))) := by
  have r2 : ∀ a (i : ℕ), (σ ^ p ^ s) ^ i ∈ TowerLevelSubgroup t t' a (2 + s) ↔ p ^ 2 ∣ i := fun a i => add_comm s 2 ▸ prime_pow_pow_mem_level_add_iff_dvd s1 s2 2 i
  choose! ζ hζ using fun j (j0 : 0 < j) (j1 : j < p ^ 2) => F.sum s1 s2 o (N := p ^ s * j) fun q => (Nat.le_of_dvd j0 ((r2 0 j).1 (by rwa [← pow_mul, pow_mem_lv_iff_pow_dvd s1 s2]))).not_gt j1
  refine ⟨ζ, fun ι G => ?_⟩
  have := F.cy (y := ∑ l ∈ range (p ^ s), T.af (σ ^ l) ∘ y) (ζ := ζ) p2 (by simp [s1]) r2 (hy.mono fun a q => by rw [Finset.sum_apply]; exact sum_mem fun l _ => af_mem_fx_of_normal₂ (lv_normal a _) q _) c0 (by rwa [(prod_sum_action_pow_range_mul _ _ _ _).1, mul_comm])
    (fun j j0 j1 => by rw [(prod_sum_action_pow_range_mul _ _ _ _).1, ← pow_mul]; exact hζ j j0 j1) hκ (fun j _ _ => ⟨rfl, rfl⟩) G
  refine ⟨_, _, by
    convert this using 2 with n
    refine (isTowerLimit_sum _ fun l _ => ?_).limitValueOfFamily_eq_of_isTowerLimit.symm
    have q := F.li (F.ap1 s1 s2 s) o G (d := σ ^ (p ^ s * n + l : ℤ)) (by simp [s1])
    rw [(li_tl_iff_li_af_comp.2 q).limitValueOfFamily_eq_of_isTowerLimit, ← li_tl_iff_li_af_comp, tl_tl, ← zpow_natCast σ, ← zpow_mul, ← zpow_natCast σ, ← zpow_add, Nat.cast_pow]; exact q⟩
end Fa
def LimitAuxiliaryLemma : Prop := ForAllTowersWithLimitField fun p _ Y T t t' e _ α _ _ _ _ L => ∀ N (σ ε : Y.Q) r (V : Fin r → ValuationSubring T.KK) R, IsModelSubfield T N → t σ = 1 → t' σ = ofAdd 1 → t ε = ofAdd 1 → t' ε = 1 → (∀ i, AreApartOnHighLevels t t' 0 e.O (V i) ∧ ∀ j ≠ i, AreApartOnHighLevels t t' 0 (V i) (V j)) → R = insert e.O (Set.range V) →
  HasTwoBranchPointRoots T (t.ker ⊓ t'.ker) R → (¬ ∃ m ≠ 0, ∀ W ∈ insert (mv T σ e.O) (Set.range e.E), Tendsto (fun a => ‖us t t' e α 2 W a ^ p ^ m - us t t' e α 2 W a‖ ^ p ^ a) atTop (nhds 0)) →
  ∃ (d : U.V.CubicLevelConstants L.K r) (π la κ κ₀ : L.K) (A : ℚ) (C₁ : ℝ) (z g : ℕ → ℕ → T.KK) (h : Fin r → ℕ → T.KK), (la = π ∨ la = π⁻¹) ∧ ‖π‖ < 1 ∧ ‖π‖ = (p : ℝ) ^ (-A : ℝ) ∧ d.CubicConstantsCondition p π ∧ (∀ B : Subfield L.K, (∀ a k, IsCompatibleSequence a → L.Lc a k → k ∈ B) → π ∈ B ∧ κ ∈ B) ∧
    (∀ᶠ s in atTop, L.Lc (us t t' e α 2 (mv T (ε ^ p ^ s) e.O)) (d.U s - κ) ∧ L.Lc (ws t t' e α 2 (mv T (ε ^ p ^ s) e.O)) (d.W s) ∧ LiesOnCubicCurve d.f (d.U s) (d.W s) ∧ ‖d.B s - d.W s / d.U s‖ ≤ C₁ * ‖d.U s / d.W s‖ ∧
      ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 0) {e.O, mv T (ε ^ p ^ s) e.O} (g s a)) ∧ (∀ s, ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a (s + 2)) (TowerLevelSubgroup t t' a 0) {e.O} (z s a) ∧ ∀ l, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 0) R (h l a)) ∧
    ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∃ (x y : ℤ → L.K) (Z : ℕ → ℤ → L.K), d.IsPointFamily p x y (Z 0) ∧ HigherLevelCondition p Z la ∧ IsTowerLimit L ι (xs t t' e α 0) (tr p 2 x - κ₀) ∧ IsTowerLimit L ι (ys t t' e α 0) (tr p 2 y) ∧ ∀ i : ℤ, (∀ s, IsTowerLimit L ι (T.af (σ ^ i) ∘ lf e α (z s)) (Z s i)) ∧
      (∀ l, x i ≠ d.u l ∧ IsTowerLimit L ι (T.af (σ ^ i) ∘ lf e α (h l)) (d.ga x y l i)) ∧ ∀ s, IsTowerLimit L ι (T.af (σ ^ i) ∘ lf e α (g s)) (ph (x i) (y i) (d.U s) (d.W s) + d.B s)
set_option maxHeartbeats 1600000 in
omit hp in
theorem limitAuxiliaryLemma_of (lu : CurveTowers.T.K.SmoothLayersFormModPower) (w3 : W3) (w4 : W4) (w5 : W5) (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) (l2 : L2) (l3 : L3) (ga : W.FieldsOfDefinitionLemma) (o2 : N.O2) (lF : N.LF) (t2 : U.V.T2) (t3 : T3) (r1 : R1) (ld : U.V.NormedFieldAuxiliaryLemma) (l6 : L6) : LimitAuxiliaryLemma := by
  intro p hp Ω _ _ _ v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα N σ ε r V R md s1 s2 e1 e2 hV hR rc nc
  classical
  obtain ⟨C, F⟩ := exists_limitFieldProperties_of l1 uc l2 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα
  replace l3 := l3 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα
  have l3c : L3c t t' e α L := fun k y => (l3 k y).2.2
  obtain ⟨a6, C₁, l6⟩ := l6 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα 2 _ fun i => (F.pt (F.apE 2 i)).1
  obtain ⟨km, rα⟩ := exists_km_and_norm_ratio_sub_one_le lu p Y T t t' e ab ok _ ζ (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).1 (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).2 hζ α hα
  have hα1 : L.Lc (fun n => α (n - 1) / (p * α n)) 1 := mapsIntoFinitePadicExtension_congr hv lc_const_one (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt : (1 : ℝ) < p)) (((eventually_ge_atTop 1).filter_mono L.le).mono fun n hn => by
    have := rα (n - 1); rwa [Nat.sub_add_cancel hn, norm_sub_rev] at this)
  obtain ⟨apε, -, big⟩ := powerConvergence_big l1 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα C ε 2 F e1 e2
  have mO : e.O ∈ R := hR ▸ Set.mem_insert _ _
  have mV : ∀ l, V l ∈ R := fun l => hR ▸ Set.mem_insert_of_mem _ ⟨l, rfl⟩
  have aV := fun l => AreApartOnHighLevels₂.up (hV l).1 (Nat.zero_le 2)
  have q1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.1.one_lt
  have aσ : ∀ j, 0 < j → j < p ^ 2 → AreApartOnHighLevels t t' 2 e.O (mv T (σ ^ j) e.O) := fun j j0 j1 => F.areApartOnHighLevels_of_not_dvd s1 s2 fun o => (Nat.le_of_dvd j0 o).not_gt j1
  have sz : ∀ i : ℤ, t (σ ^ i) = 1 := fun i => by simp [s1]
  choose z bz hz nz using fun s => F.two l3c rc mO mO rfl (F.ap1 s1 s2 s)
  choose h bh hh nh using fun l => F.two l3c rc mO (mV l) w2_m1.symm (aV l)
  choose g bg hg ng using fun s => F.two l3c rc mO mO rfl (apε s)
  choose ut hut using fun a => km t (a + 1) ab.2.1
  obtain ⟨u3, hu3⟩ := km t' 3 ab.2.2.1
  obtain ⟨c, c0, hc⟩ := F.trc s1 s2 l3c w5 hζ hu3 (hz 0)
  choose j hj using fun s => F.prt s1 s2 w3 l3c ((hz s).mono fun _ o => o.1) ((hz 0).mono fun _ o => o.1) (F.ap1 s1 s2 0) (nz s) (nz 0)
  have zf := fun s => (hz s).mono fun a o => logForm_mem_fixedField (α := α) ok o.1.2.1
  choose! ζ' hζ' using fun j (j0 : 0 < j) (j1 : j < p ^ 2) => F.sum s1 s2 (nz 0) (N := j) fun o => (Nat.le_of_dvd j0 o).not_gt j1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (uu t t' e α L 2 (mv T (σ ^ 1) e.O) + (ff t t' e α L 2).b) / 2 := ⟨_, rfl⟩
  obtain ⟨ξ, hξ, hξ'⟩ : ∃ ξ : ℕ → L.K, (∀ j, 0 < j → j < p ^ 2 → ξ j = uu t t' e α L 2 (mv T (σ ^ j) e.O) + κ) ∧ ∀ j, ¬ (0 < j ∧ j < p ^ 2) → ξ j = 0 :=
    ⟨fun j => if 0 < j ∧ j < p ^ 2 then _ else 0, fun j a b => if_pos ⟨a, b⟩, fun j o => if_neg o⟩
  have cy := fun ι G => F.cy (ι := ι) (η := fun j => ww t t' e α L 2 (mv T (σ ^ j) e.O)) p2 s1 (fun a => pow_mem_lv_iff_pow_dvd s1 s2) (zf 0) c0 hc hζ' hκ (fun j a b => ⟨hξ j a b, rfl⟩) G
  obtain ⟨κ₀, κ0C, hκ₀⟩ := F.sum_limitCoordinate_eq s1 s2 w3 2
  choose b₀ hb₀ using fun l => F.exists_limit_trace_sub s1 s2 w3 (s := 2) (hV l).1 (nh l)
  choose! jg hjg using fun s => (l6 _ (g s) _ _ _ (apε s) ((hg s).mono fun _ o => ⟨o.1.1, o.1.2.1⟩) (F.pt (apε s)).1 (F.pt (apε s)).2 (ng s)).2
  have p0 : ((p ^ 2 : ℕ) : L.K) = 0 := by simp
  have tx : ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → tr p 2 (fun n => XX t t' e α L 2 (tl ι (σ ^ n)) + κ) = XX t t' e α L 0 ι + κ₀ ∧ tr p 2 (fun n => LimitCoordinate t t' e α L 2 (tl ι (σ ^ n))) = LimitCoordinate t t' e α L 0 ι ∧ ∀ l,
      tr p 2 (fun n => ph (XX t t' e α L 2 (tl ι (σ ^ n)) + κ) (LimitCoordinate t t' e α L 2 (tl ι (σ ^ n))) (uu t t' e α L 2 (V l) + κ) (ww t t' e α L 2 (V l)) + bh l) = ph (XX t t' e α L 0 ι + κ₀) (LimitCoordinate t t' e α L 0 ι) (uu t t' e α L 0 (V l) + κ₀) (ww t t' e α L 0 (V l)) + b₀ l := fun ι G => by
    simp only [tr, zpow_natCast, auxFunction_translation_invariant]
    refine ⟨by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, p0, ← (hκ₀ ι G).1]; ring, (hκ₀ ι G).2, fun l => (isTowerLimit_sum _ fun n _ => F.li (aV l) (nh l) G (by simp [s1])).uq ?_⟩
    simpa [-map_pow] using (F.fs G (hV l).1).add ((hb₀ l).2 ι G)
  have cl : ∀ {A : Subfield L.K} k κ, κ ∈ A → (∀ i, uu t t' e α L k (e.E i) ∈ A) → (sc (ff t t' e α L k) κ).b ∈ A ∧ (sc (ff t t' e α L k) κ).c ∈ A ∧ (sc (ff t t' e α L k) κ).d ∈ A := fun k κ a b => by
    have := b 1; have := b 2
    simp only [sc, ff]; refine ⟨?_, ?_, ?_⟩ <;> apply_rules (maxDepth := 30) only [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem, zero_mem, *]
  have κm : ∀ {A : Subfield L.K}, uu t t' e α L 2 (mv T (σ ^ 1) e.O) ∈ A → (∀ i, uu t t' e α L 2 (e.E i) ∈ A) → κ ∈ A := fun a b => hκ ▸ div_mem (add_mem a (sub_mem (neg_mem (b 1)) (b 2))) (ofNat_mem _ 2)
  have EC := fun k i => (F.ptC (F.apE k i)).1
  have κC := κm (F.ptC (aσ 1 one_pos q1)).1 (EC 2)
  have fC := cl 2 κ κC (EC 2)
  have f0C := cl 0 κ₀ κ0C (EC 0)
  have rt : ∀ {A : Subfield L.K}, (∀ x, IsAlgebraic A x → x ∈ A) → (sc (ff t t' e α L 2) κ).b ∈ A → (sc (ff t t' e α L 2) κ).c ∈ A → (sc (ff t t' e α L 2) κ).d ∈ A → ∀ i, uu t t' e α L 2 (e.E i) + κ ∈ A := fun hA a b d i =>
    (mem_iff_mem_of_on_cubic hA (on_sc (F.onp (F.apE 2 i)) κ) a b d).2 ((F.eE 2).2.1 i ▸ zero_mem _)
  obtain ⟨ι₁, G₁⟩ := F.ge
  have fb := (cy ι₁ G₁).2.1
  obtain ⟨H, st, hH, hJ⟩ := ga p Y T t t' e ab ok N σ md s1 s2
  obtain ⟨A, mA, lA, cA⟩ := exists_subfield_relative_algebraic_closure (L.F0 H)
  have n1 : uu t t' e α L 2 (e.E 1) ≠ 0 := fun q => by simpa using (F.eE 2).2.2 1 0 (q.trans (F.eE 2).1.symm)
  have E1 := (eventually_ge_atTop 2).and (F.apE 2 1).2.2
  have ra : ∀ W ∈ Set.range (fun j : ℕ => mv T (σ ^ j) e.O) ∪ Set.range e.E, AreApartOnHighLevels t t' 2 e.O W → uu t t' e α L 2 W / uu t t' e α L 2 (e.E 1) ∈ A := fun W m a => by
    by_cases n : uu t t' e α L 2 W = 0
    · rw [n, zero_div]; exact zero_mem _
    exact lA (Subfield.subset_closure ⟨_, (F.rat a n ((E1.and a.2.2).mono fun b o γ i => ⟨hH b o.1.1 γ i W m o.2, hH b o.1.1 γ i _ (.inr ⟨1, rfl⟩) o.1.2⟩)).2⟩)
  have A1 := cA _ (isAlgebraic_of_subfield_le₃ (Subfield.closure_le.2 (by rintro _ rfl; exact ra _ (.inr ⟨2, rfl⟩) (F.apE 2 2))) a6)
  have uA := fun W m a => (div_mul_cancel₀ (uu t t' e α L 2 W) n1 ▸ mul_mem (ra W m a) A1 : uu t t' e α L 2 W ∈ A)
  have EA := fun i => uA _ (.inr ⟨i, rfl⟩) (F.apE 2 i)
  have σA := fun j a b => uA _ (.inl ⟨j, rfl⟩) (aσ j a b)
  have κA := κm (σA 1 one_pos q1) EA
  have fA := cl 2 κ κA EA
  have ξA : ∀ j, ξ j ∈ A := fun j => by
    by_cases o : 0 < j ∧ j < p ^ 2
    exacts [hξ j o.1 o.2 ▸ add_mem (σA j o.1 o.2) κA, hξ' j o ▸ zero_mem _]
  have ηA := (mem_iff_mem_of_on_cubic cA (on_sc (F.onp (aσ 1 one_pos q1)) κ) fA.1 fA.2.1 fA.2.2).1 (add_mem (σA 1 one_pos q1) κA)
  have ζA : ζ' 1 ∈ A := cA _ (isAlgebraic_of_subfield_le₃ (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact sub_mem (σA 1 one_pos q1) (EA i))) (l6 _ (z 0) _ _ _ (aσ 1 one_pos q1) ((hz 0).mono fun _ o => ⟨o.1.1, o.1.2.1⟩)
    (F.pt (aσ 1 one_pos q1)).1 (F.pt (aσ 1 one_pos q1)).2 ((hζ' 1 one_pos q1).cg (.of_forall fun a => by simp))).1)
  have ηC := (F.ptC (aσ 1 one_pos q1)).2
  obtain ⟨i₀, tμ⟩ : ∃ i, Transcendental (⊥ : Subfield L.K) (![ξ 1, ww t t' e α L 2 (mv T (σ ^ 1) e.O), (sc (ff t t' e α L 2) κ).c, (sc (ff t t' e α L 2) κ).d] i) := by
    by_contra! o
    obtain ⟨B, mB, -, cB⟩ := exists_subfield_relative_algebraic_closure (⊥ : Subfield L.K)
    replace o := fun i => (mB _).2 (not_not.1 (o i))
    have q := rt cB (fb ▸ neg_mem (o 0)) (o 2) (o 3)
    have k0 : κ ∈ B := by simpa [(F.eE 2).1] using q 0
    have : ∀ W ∈ insert (mv T σ e.O) (Set.range e.E), AreApartOnHighLevels t t' 2 e.O W ∧ ∃ m ≠ 0, uu t t' e α L 2 W ^ p ^ m = uu t t' e α L 2 W := by
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨F.ap1 s1 s2 0, exists_pow_prime_pow_eq_of_isAlgebraic_bot _ ((mB _).1 (by simpa [hξ 1 one_pos q1] using sub_mem (o 0) k0))⟩
      · exact ⟨F.apE 2 i, exists_pow_prime_pow_eq_of_isAlgebraic_bot _ ((mB _).1 (by simpa using sub_mem (q i) k0))⟩
    choose! ha m m0 hm using this
    have fin := (Set.finite_range e.E).insert (mv T σ e.O)
    have M0 : ∏ W ∈ fin.toFinset, m W ≠ 0 := prod_ne_zero_iff.2 fun W w => m0 W (fin.mem_toFinset.1 w)
    refine nc ⟨_, M0, fun W w => tendsto_norm_pow_sub_self_pow_zero hv (F.cm _ _ (ha W w)).1 (F.pt (ha W w)).1 M0 ?_⟩
    obtain ⟨n, hn⟩ := dvd_prod_of_mem m (fin.mem_toFinset.2 w)
    rw [hn]; clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hm W w]
  obtain ⟨Gp, hG⟩ := r1 p c hp.1 p2
  have μs : ∀ s ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → MvPolynomial.aeval (fun n : ℤ => ∑ l ∈ range (p ^ s), LimitValueOfFamily L (lf e α (z s)) (tl ι (σ ^ (p ^ s * n + l : ℤ)))) (Gp i₀) =
      ![ξ 1, ww t t' e α L 2 (mv T (σ ^ 1) e.O), (sc (ff t t' e α L 2) κ).c, (sc (ff t t' e α L 2) κ).d] i₀ ^ p ^ s := fun s ι G => by
    obtain ⟨_, o⟩ := F.cycle_on_higher_level s1 s2 p2 (zf s) (nz s) c0 (by have := (F.familyLimitCondition_sum s1 (p ^ 2) (hj s)).add hc; rwa [sub_add_cancel, p0, zero_mul, zero_add, (prod_sum_action_pow_range_mul σ _ _ _).2] at this) rfl
    obtain ⟨_, _, o⟩ := o ι G
    obtain ⟨f1, f2, f3⟩ := F.level_coordinates_eq_pow s1 s2 w4 hα1 s
    rw [hG _ _ _ _ _ _ _ _ o, hξ 1 one_pos q1, hκ]
    simp only [sc, ff, f1, f2, f3, ← iterateFrobenius_def]
    clear tμ; fin_cases i₀ <;> simp [-pow_one, map_ofNat]
  have μA : ∀ {B : Subfield L.K}, ww t t' e α L 2 (mv T (σ ^ 1) e.O) ∈ B → (sc (ff t t' e α L 2) κ).b ∈ B ∧ (sc (ff t t' e α L 2) κ).c ∈ B ∧ (sc (ff t t' e α L 2) κ).d ∈ B → ![ξ 1, ww t t' e α L 2 (mv T (σ ^ 1) e.O), (sc (ff t t' e α L 2) κ).c, (sc (ff t t' e α L 2) κ).d] i₀ ∈ B := fun a b => by
    clear tμ μs; fin_cases i₀; exacts [neg_mem_iff.1 (fb ▸ b.1), a, b.2.1, b.2.2]
  have μC := μA ηC fC
  have μB : ∀ B : Subfield L.K, (∀ a k, IsCompatibleSequence a → L.Lc a k → k ∈ B) → _ ∈ B ∧ κ ∈ B := fun B o =>
    have a := fun i => o _ _ (F.cm _ _ (F.apE 2 i)).1 (F.pt (F.apE 2 i)).1
    have b := κm (o _ _ (F.cm _ _ (aσ 1 one_pos q1)).1 (F.pt (aσ 1 one_pos q1)).1) a
    ⟨μA (o _ _ (F.cm _ _ (aσ 1 one_pos q1)).2 (F.pt (aσ 1 one_pos q1)).2) (cl 2 κ b a), b⟩
  replace μA := μA ηA fA
  generalize ![ξ 1, ww t t' e α L 2 (mv T (σ ^ 1) e.O), (sc (ff t t' e α L 2) κ).c, (sc (ff t t' e α L 2) κ).d] i₀ = μ at tμ μs μA μC μB
  obtain ⟨⟨l, l', fl, ll, l0, l1'⟩, m, π, Aq, m0, hla, π1, πn, hLf⟩ := lF p Ω v p2 na hv L H μ st ((mA _).1 μA) tμ
  have π0 : π ≠ 0 := norm_pos_iff.1 (πn ▸ Real.rpow_pos_of_pos (by exact_mod_cast hp.1.pos) _)
  have πB : ∀ {B : Subfield L.K}, μ ∈ B → π ∈ B := fun μC => by have := sub_mem (pow_mem μC (p ^ m)) μC; rcases hla with o | o <;> rw [o] at this; exacts [this, inv_mem_iff.1 this]
  have πC := πB μC
  replace hLf := fun x o => hLf x ((mA x).1 o)
  obtain ⟨cP, πP⟩ := subfieldClosureCondition_and_subset_hull (p := p) ({π} : Set L.K)
  have aP : ∀ x ∈ A, IsAlgebraic (AuxiliarySubfieldHull p {π}) x := fun x o => isAlgebraic_of_subfield_le₃ (Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2 πP) cP.1) (hLf x o)
  have x0 : XX t t' e α L 0 ι₁ + κ₀ ∉ C := fun o => (F.xy G₁ 0).2.2.2 (by simpa using sub_mem o κ0C)
  have o0 := on_sc (F.xy G₁ 0).2.2.1 κ₀
  have LD : ∀ B ≤ C, ww t t' e α L 2 (mv T (σ ^ 1) e.O) ∈ B → (sc (ff t t' e α L 2) κ).b ∈ B ∧ (sc (ff t t' e α L 2) κ).c ∈ B ∧ (sc (ff t t' e α L 2) κ).d ∈ B → ({(sc (ff t t' e α L 0) κ₀).b, (sc (ff t t' e α L 0) κ₀).c, (sc (ff t t' e α L 0) κ₀).d} : Set L.K) ⊆ B ∧
      ∀ l, uu t t' e α L 2 (V l) + κ ∈ B → ww t t' e α L 2 (V l) ∈ B → bh l ∈ B → ({uu t t' e α L 0 (V l) + κ₀, ww t t' e α L 0 (V l), b₀ l} : Set L.K) ⊆ B := fun B lB a b => by
    have xy := F.xy (G₁.tl ab ok (sz 0)) 2
    have ld := fun n a u => ld L.K B C _ _ _ n a u lB (on_sc xy.2.2.1 κ) b.1 b.2.1 b.2.2 fun o => xy.2.2.2 (by simpa using sub_mem (F.alg _ o) κC)
    generalize eS : Subfield.closure ((B : Set L.K) ∪ {XX t t' e α L 2 (tl ι₁ (σ ^ (0 : ℤ))) + κ, LimitCoordinate t t' e α L 2 (tl ι₁ (σ ^ (0 : ℤ)))}) = S at ld
    have lS : ∀ x ∈ B, x ∈ S := fun x o => eS ▸ Subfield.subset_closure (.inl o)
    have ob := orbit_coordinates_mem_subfield q1 (cy ι₁ G₁) (lS _ (neg_mem_iff.1 (fb ▸ b.1))) (lS _ a) (eS ▸ Subfield.subset_closure (.inr (.inl rfl))) (eS ▸ Subfield.subset_closure (.inr (.inr rfl)))
    obtain ⟨t1, t2, t3⟩ := tx ι₁ G₁
    have xS : XX t t' e α L 0 ι₁ + κ₀ ∈ S := t1 ▸ sum_mem fun i _ => (ob i).1
    have yS : LimitCoordinate t t' e α L 0 ι₁ ∈ S := t2 ▸ sum_mem fun i _ => (ob i).2
    refine ⟨?_, fun l u w β => ?_⟩
    · have := ld 3 ![_, _, _] _ (linearIndependent_sq_self_one F.alg x0) (fun i => by fin_cases i; exacts [⟨f0C.1, pow_mem xS 2⟩, ⟨f0C.2.1, xS⟩, ⟨f0C.2.2, one_mem _⟩]) (by
        convert sub_mem (pow_mem yS 2) (pow_mem xS 3) using 1; rw [(w2_on.1 o0).2.2]; simp [Fin.sum_univ_three]; ring)
      rintro _ (rfl | rfl | rfl); exacts [this 0, this 1, this 2]
    · have gS : ph (XX t t' e α L 0 ι₁ + κ₀) (LimitCoordinate t t' e α L 0 ι₁) (uu t t' e α L 0 (V l) + κ₀) (ww t t' e α L 0 (V l)) + b₀ l ∈ S := by rw [← t3 l]; exact sum_mem fun i _ => add_mem (div_mem (add_mem (ob i).2 (lS _ w)) (sub_mem (ob i).1 (lS _ u))) (lS _ β)
      have uC := add_mem (F.ptC (hV l).1).1 κ0C
      have wC := (F.ptC (hV l).1).2
      have bC := F.nlC (hb₀ l)
      have := ld 3 ![b₀ l, uu t t' e α L 0 (V l) + κ₀, ww t t' e α L 0 (V l) - b₀ l * (uu t t' e α L 0 (V l) + κ₀)] _ (linearIndependent_self_ph_add_one F.alg o0 f0C.1 f0C.2.1 f0C.2.2 x0 uC wC bC) (fun i => by fin_cases i; exacts [⟨bC, xS⟩, ⟨uC, gS⟩, ⟨sub_mem wC (mul_mem bC uC), one_mem _⟩]) (by
        have n : XX t t' e α L 0 ι₁ + κ₀ - (uu t t' e α L 0 (V l) + κ₀) ≠ 0 := fun o => x0 (sub_eq_zero.1 o ▸ uC)
        convert sub_mem (mul_mem gS xS) yS using 1
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ph]; field_simp; ring)
      rintro _ (rfl | rfl | rfl); exacts [this 1, by simpa using add_mem (this 2) (mul_mem (this 0) (this 1)), this 0]
  let D : U.V.CubicLevelConstants L.K r := ⟨sc (ff t t' e α L 2) κ, sc (ff t t' e α L 0) κ₀, ξ, fun j => ww t t' e α L 2 (mv T (σ ^ j) e.O), ζ', fun s => uu t t' e α L 2 (mv T (ε ^ p ^ s) e.O) + κ, fun s => ww t t' e α L 2 (mv T (ε ^ p ^ s) e.O), fun s => bg s - jg s, c,
    fun l => uu t t' e α L 2 (V l) + κ, fun l => ww t t' e α L 2 (V l), bh, fun l => uu t t' e α L 0 (V l) + κ₀, fun l => ww t t' e α L 0 (V l), b₀⟩
  have sE := (subfieldClosureCondition_and_subset_hull (p := p) ({π, D.η 1, D.ζ 1, D.f.b, D.f.c, D.f.d} ∪ Set.range D.u ∪ Set.range D.w ∪ Set.range D.b)).2
  have LE := LD (D.E p π) (sInf_le ⟨by
    rintro _ ((((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩)
    exacts [πC, ηC, F.nlC (hζ' 1 one_pos q1), fC.1, fC.2.1, fC.2.2, add_mem (F.ptC (aV l)).1 κC, (F.ptC (aV l)).2, F.nlC (nh l)], F.cl, fun a o => F.alg a (.of_pow hp.1.pos (isAlgebraic_algebraMap (⟨_, o⟩ : C)))⟩)
    (sE (by simp [D])) ⟨sE (by simp [D]), sE (by simp [D]), sE (by simp [D])⟩
  have lu : ∀ a, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 0) ∅ (ut a) := fun a => lg_of_mem_fx_ker_inf ab (hut a).1 (tower_mem_fixedField_iff₂.2 fun d o => (af_kummer_generator_action hζ (hut a) d).2.1 (mem_lv_iff_pow_dvd.1 o).1) (tower_mem_fixedField_iff₂.2 fun d o => (af_kummer_generator_action hζ (hut a) d).1 o.1)
  refine ⟨D, π, μ ^ p ^ m - μ, κ, κ₀, Aq, max C₁ ‖κ‖, z, fun s => g s * ut ^ (-jg s), h, hla, π1, πn, ⟨?_, Set.subset_inter LE.1 fun x o => hLf x ((LD (A ⊓ C) inf_le_right ⟨ηA, ηC⟩ ⟨⟨fA.1, fC.1⟩, ⟨fA.2.1, fC.2.1⟩, fA.2.2, fC.2.2⟩).1 o).1,
    fun i => ⟨on_sc (F.onp (aV i)) κ, ?_, ?_, fun j j0 j1 o => ?_, on_sc (F.onp (hV i).1) κ₀, LE.2 i (sE (by simp [D])) (sE (by simp [D])) (sE (by simp [D])), fun i' o o' => by_contra fun n => F.ne 0 _ _ (hV i).1 (hV i').1 ((hV i).2 i' (Ne.symm n)) (add_right_cancel o) o'⟩⟩,
    fun B o => (μB B o).imp_left πB, ((big.eventually_gt_atTop C₁).and (big.eventually_gt_atTop _)).mono fun s o => ⟨by simpa [D] using (F.pt (apε s)).1, (F.pt (apε s)).2, on_sc (F.onp (apε s)) κ, norm_sub_div_add_le_max_mul (on_sc (F.onp (apε s)) κ) (hjg s o.1) o.2,
      (hg s).mono fun a o => (o.1.mono le_rfl (fun W m => ⟨W, m, conjugatePlaces_refl⟩) (level_antitone₂ a (Nat.zero_le 2))).mul (((lu a).mono le_rfl (by simp) le_rfl).zpow _)⟩,
    fun s => ((hz s).and (eventually_all.2 hh)).mono fun a o => ⟨o.1.1.mono (level_antitone₂ a (by omega)) (by rintro _ (rfl | rfl); exacts [⟨_, rfl, conjugatePlaces_refl⟩, ⟨_, rfl, σ, mem_level_zero_of_eq_one s1 a, rfl⟩]) (level_antitone₂ a (Nat.zero_le _)),
      fun l => (o.2 l).1.mono le_rfl (by rintro _ (rfl | rfl); exacts [⟨_, mO, conjugatePlaces_refl⟩, ⟨_, mV l, conjugatePlaces_refl⟩]) (level_antitone₂ a (Nat.zero_le 2))⟩, fun ι G => ?_⟩
  · rintro _ ((rfl | rfl | rfl) | ⟨j, rfl⟩); exacts [hLf _ ζA, hLf _ fA.2.1, hLf _ fA.2.2, hLf _ (ξA j)]
  · by_cases n : uu t t' e α L 2 (V i) = 0
    · exact t0_alg (aP _ (by simpa [D, n] using κA))
    obtain ⟨J, Cn, an, ix, hJ⟩ := hJ _ (aV i).2.1
    obtain ⟨-, f1, f2⟩ := F.rat (H := H ⊓ J) (aV i) n ((E1.and (aV i).2.2).mono fun b o γ m => ⟨hJ b o.1.1 γ m o.2, hH b o.1.1 γ m.1 _ (.inr ⟨1, rfl⟩) o.1.2⟩)
    have := t3 p L.K π hp.1 p2 π0 π1 _ _ _ _ cP (πP rfl) (aP _ A1) (aP _ κA) ((t2 p L.K π hp.1 p2 π0 π1).2.2 l' _ (aP _ (lA (Subfield.subset_closure ⟨l, fl, ll⟩))) (o2 p Ω v p2 na hv L H J l _ l' _ Cn st an ix fl f1 ll f2 l0 l1'))
    rwa [mul_div_cancel₀ _ n1] at this
  · obtain ⟨B, mB, lB, cB⟩ := exists_subfield_relative_algebraic_closure (Subfield.closure {D.f.b, D.f.c, D.f.d, D.u i})
    have sB : ∀ x ∈ ({D.f.b, D.f.c, D.f.d, D.u i} : Set L.K), x ∈ B := fun x o => lB (Subfield.subset_closure o)
    refine (mB _).1 (cB _ (isAlgebraic_of_subfield_le₃ (Subfield.closure_le.2 ?_) (l6 _ (h i) _ _ _ (aV i) ((hh i).mono fun _ o => ⟨o.1.1, o.1.2.1⟩) (F.pt (aV i)).1 (F.pt (aV i)).2 (nh i)).1))
    rintro _ ⟨n, rfl⟩
    simpa [D] using sub_mem (sB (D.u i) (by simp)) (rt cB (sB D.f.b (by simp)) (sB D.f.c (by simp)) (sB D.f.d (by simp)) n)
  · have u : uu t t' e α L 2 (V i) = _ := add_right_cancel (o.trans (hξ j j0 j1))
    have ap : ∀ d, t d = 1 → AreApartOnHighLevels t t' 2 (V i) (mv T d e.O) := fun d q => ⟨(aV i).2.1, translate_isPlace ok.1 d, (hV i).1.2.2.mono fun a n w => n (conjugatePlaces_trans ⟨d, mem_level_zero_of_eq_one q a, rfl⟩ (conjugatePlaces_symm (conjugatePlaces_mono (level_antitone₂ a (Nat.zero_le 2)) w)))⟩
    have nn : ∀ a, σ ^ j ∉ TowerLevelSubgroup t t' a 2 := fun a o => (Nat.le_of_dvd j0 ((pow_mem_lv_iff_pow_dvd s1 s2 j).1 o)).not_gt j1
    have w := fun a => ((F.w2 a 2).2.2 _).2 (nn a) _ rfl
    have ai := F.apart_move_of_eventually_not_mem ok.1 (.of_forall fun a => mt inv_mem_iff.1 (nn a))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((w2_on.1 (F.onp (aV i))).2.2.trans (u ▸ (w2_on.1 (F.onp (aσ j j0 j1))).2.2.symm)) with q | q
    · exact F.ne 2 _ _ (aV i) (aσ j j0 j1) (ap _ (by simp [s1])) u q
    · exact F.ne 2 _ _ (aV i) ai (ap _ (by simp [s1])) (u.trans (congrArg L.lm (funext fun a => congrArg (algebraMap _ _ <| · / _) (w a).1.symm)))
        (q.trans (LimitField₂.HasLimitInField.uq ((LimitField₂.HasLimitInField.neg (F.pt (aσ j j0 j1)).2).cg (.of_forall fun a => by rw [ws, show e.w (TowerLevelSubgroup t t' a 2) _ = _ from (w a).2.1, neg_div, map_neg]; rfl)) (F.pt ai).2))
  obtain ⟨t1, t2, t3⟩ := tx ι G
  have lz : ∀ s ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → IsTowerLimit L ι (lf e α (z s)) (LimitValueOfFamily L (lf e α (z s)) ι) := fun s ι G => by
    have := ((F.fs G (F.ap1 s1 s2 s)).add ((nz s).2 ι G)).cg (g := lf e α (z s)) (.of_forall fun a => by simp)
    rwa [this.limitValueOfFamily_eq_of_isTowerLimit]
  have Gn := fun i => G.tl ab ok (sz i)
  refine ⟨_, _, fun s i => LimitValueOfFamily L (lf e α (z s)) (tl ι (σ ^ i)), ⟨cy ι G, by rw [t1, t2]; exact on_sc (F.xy G 0).2.2.1 κ₀, fun l => by rw [t1, t2]; exact t3 l⟩, ⟨p ^ m * (Gp i₀).totalDegree, fun s => ⟨⟨j s, fun i => ⟨?_, ?_⟩⟩, ?_⟩⟩,
    by rw [t1, add_sub_cancel_right]; exact (F.xy G 0).1, t2 ▸ (F.xy G 0).2.1, fun i => ⟨fun s => li_tl_iff_li_af_comp.1 (lz s _ (Gn i)), fun l => ⟨fun o => F.xne (Gn i) (aV l) (add_right_cancel o), ?_⟩, fun s => ?_⟩⟩
  · simp only [zpow_add, ← tl_tl]
    exact (li_tl_iff_li_af_comp.2 ((lz s _ (Gn i)).cg ((zf s).mono fun a o => (tower_mem_fixedField_iff₂.1 o _ ((zpow_mem_level_iff_dvd s1 s2 _).2 (by rw [add_comm]))).symm))).limitValueOfFamily_eq_of_isTowerLimit
  · refine (isTowerLimit_sum (f := fun n => T.af ((σ ^ p ^ 2) ^ n) ∘ lf e α (z s)) _ fun n _ => ?_).uq (by simpa [-map_pow] using (lz 0 _ (Gn i)).add ((hj s).2 _ (Gn i)))
    rw [← li_tl_iff_li_af_comp, tl_tl, ← pow_mul, ← zpow_natCast σ, ← zpow_add]; push_cast; exact lz s _ (Gn _)
  · have P := ((po_bot_totalDegree_aeval (Gp i₀) fun n i => ∑ l ∈ range (p ^ s), LimitValueOfFamily L (lf e α (z s)) (tl ι (σ ^ (i + (p ^ s * n + l) : ℤ)))).comp zero_le_one fun n => by
      convert isPolynomialOfDegreeLE_sum (range (p ^ s)) zero_le_one fun l _ => isPolynomialOfDegreeLE_variable (A := ⊥) (g := sh fun i => LimitValueOfFamily L (lf e α (z s)) (tl ι (σ ^ i))) (p ^ s * n + l) using 1; ext; simp [sh])
    have q : (1 : ℝ) ≤ (p ^ m : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ hp.1.pos
    convert ((P.pow (p ^ m)).sub (P.le (le_mul_of_one_le_left (by positivity) q))) using 1
    · push_cast; ring
    · ext i
      have := μs s _ (Gn i)
      simp only [tl_tl, ← zpow_add] at this
      rw [Pi.sub_apply, Pi.pow_apply, this, sub_pow_char_pow, pow_right_comm]
  · simpa only [CubicLevelConstants.ga, D, auxFunction_translation_invariant] using F.li (aV l) (nh l) G (sz i)
  · simpa only [D, auxFunction_translation_invariant] using F.li (apε s) (y := lf e α (g s * ut ^ (-jg s))) (b := bg s - jg s) (by
      simpa [sub_eq_add_neg] using ((ng s).add (((l3 0 ut).1 hut).1.zsmul (-jg s))).cg (g := lf e α (g s * ut ^ (-jg s)) - M.fs t t' e α 2 (mv T (ε ^ p ^ s) e.O)) ((hg s).mono fun a o => by
        rw [Pi.sub_apply, logForm_mul₂ o.1.1 (zpow_ne_zero _ (hut a).1), Pi.add_apply, Pi.add_apply, lf_zpow_eq_zsmul (hut a).1, Pi.sub_apply]; ring)) G (sz i)
end ProPGrothendieck.CurveTowers.U.M
