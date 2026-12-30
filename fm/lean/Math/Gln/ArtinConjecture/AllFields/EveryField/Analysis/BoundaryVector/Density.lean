import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.BoundaryVector
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N h : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K)
  [HasQuad K] [Fact (7 ≤ p)] {s : Bool} {𝒱 : Weight N} (P : Par N) {x : GL (Fin N) K} {w w' e : ℕ}

local notation "𝔦" => algebraMap (NormalClosureIntegers K) ℂ_[p]

theorem two : 2 < p := by have : 7 ≤ p := Fact.out; omega
theorem inj : Function.Injective 𝔦 := (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective
theorem dvd_iff {a : NormalClosureIntegers K} : (p : NormalClosureIntegers K) ^ e ∣ a ↔ ‖𝔦 a‖ ≤ (p : ℝ)⁻¹ ^ e := by
  rw [NormalClosureIntegers.dvd_iff, ← CritCl.norm_algebraMap_OK, ← CritCl.norm_algebraMap_OK, map_pow, map_natCast, norm_pow, CritCl.np]

theorem exists_lift {z} (m : z ∈ CritCl.NormalClosureCoefficientField K) (l : ‖z‖ ≤ 1) : ∃ a, 𝔦 a = z := by obtain ⟨a, m, rfl⟩ := m; exact ⟨⟨a, m, l⟩, rfl⟩

theorem tendsto_of_le {z : ℂ_[p]} {y : ℕ → ℂ_[p]} (h : ∀ n, ‖z - y n‖ ≤ (p : ℝ)⁻¹ ^ n) : Tendsto y atTop (𝓝 z) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_eq_norm' ..).trans_le (h n)) CritCl.tend)

theorem mem_of_near {z} (h : ∀ n : ℕ, ∃ a, ‖z - 𝔦 a‖ ≤ (p : ℝ)⁻¹ ^ n) : z ∈ CritCl.NormalClosureCoefficientField K := by
  choose a h using h
  obtain ⟨a, rfl⟩ := (isCompact_range (AddMonoidHomClass.isometry_of_norm 𝔦 CritCl.norm_algebraMap_OK).continuous).isClosed.mem_of_tendsto (tendsto_of_le h)
    (.of_forall fun _ => ⟨_, rfl⟩)
  exact CritCl.algebraMap_normalClosureIntegers_mem a

theorem aeval_nat (Q : (NormalClosureIntegers K)[X]) : Q.aeval (w : ℂ_[p]) = 𝔦 (Q.eval w) := by rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_natCast]

theorem le_one (f : Crit K s 𝒱) (ω) : ‖f ω‖ ≤ 1 := (f.le_cl fun _ => True).1 ω

theorem of_gen (u) {m} (h : ∀ σ ∉ cmType K !s, m σ = 0) (ω) : Crit.of s 𝒱 (gen s 𝒱 u m) ω = gen s 𝒱 u m ω.w ω.y :=
  Crit.of_gen two u fun σ k => h σ (by simp_all [cmType])

theorem crit_ind (A : Crit K s 𝒱 → Prop) (gen : ∀ u m, (∀ σ ∉ cmType K !s, m σ = 0) → A (.of s 𝒱 (gen s 𝒱 u m))) (zero : A 0)
    (add : ∀ f g, A f → A g → A (f + g)) (smul : ∀ (Q : (NormalClosureIntegers K)[X]) f, A f → A (Q • f)) (sat : ∀ (k : ℕ) f, A ((p ^ k : (NormalClosureIntegers K)[X]) • f) → A f)
    (lim : ∀ (f : Crit K s 𝒱) (g : ℕ → Crit K s 𝒱), (∀ n, A (g n)) → (∀ n ω, ‖f ω - g n ω‖ ≤ (p : ℝ)⁻¹ ^ n) → A f) (f) : A f := by
  suffices ∀ n : ℕ, ∃ g, A g ∧ ∀ ω, ‖f ω - g ω‖ ≤ (p : ℝ)⁻¹ ^ n by choose g a b using this; exact lim f g a b
  intro n
  have := NeZero.pos p
  obtain ⟨φ, m, l⟩ := (Crit.exists_iff.1 ⟨f, rfl⟩).2 ((p : ℝ)⁻¹ ^ n) (by positivity)
  obtain ⟨g, e⟩ := Crit.exists_of_cl (φ := φ) (fun ω => by
    simpa using CritCl.add_le ((norm_sub_rev ..).trans_le ((l ω).trans (pow_le_one₀ (by positivity) CritCl.p1.le))) (le_one f ω)) (.of m)
  obtain ⟨k, g', a, e'⟩ := CritCl.ind (P := fun φ => ∃ (k : ℕ) (g : _), A g ∧ ∀ ω, g ω = p ^ k * φ ω) m
    (fun k u m h => ⟨k, _, gen u m h, fun ω => by rw [of_gen u h, mul_div_cancel₀ _ (pow_ne_zero _ CritCl.p0)]⟩) ⟨0, 0, zero, by simp⟩
    (fun _ _ ⟨k, f, a, e⟩ ⟨l, g, b, e'⟩ => ⟨k + l, _, add _ _ (smul (p ^ l) f a) (smul (p ^ k) g b), fun ω => by simp [e, e']; ring⟩)
    fun Q _ ⟨k, f, a, e⟩ => ⟨k, _, smul Q f a, fun ω => by rw [Crit.smul_apply, e, mul_left_comm]⟩
  exact ⟨g, sat k g (by convert a; ext; simp [e, e']), fun ω => e ω ▸ l ω⟩

def om (w : ℕ) : AffinoidPoint K N := ⟨w, 1, IsUltrametricDist.norm_natCast_le_one _ w, 1, by simp, fun σ i j => by simpa using Circ.Bd.one (L := ℂ_[p]) i j,
  fun i => Set.mem_of_eq_of_mem (by ext; simp [Matrix.one_apply]) (small K).zero_mem⟩

@[simp] theorem weightPoint_w : (om w : AffinoidPoint K N).w = w := rfl
theorem om_mul_y_eq_mats (m : x ∈ iwahoriSubgroup₈ K N) : ((om w).mul x).y = mats x.val := (AffinoidPoint.mul_y _ (iwahori_le_monoid m)).trans (mul_one _)

theorem apply_mem (m : x ∈ iwahoriSubgroup₈ K N) : ∀ f : Crit K s 𝒱, f ((om w).mul x) ∈ CritCl.NormalClosureCoefficientField K := by
  refine crit_ind _ (fun u n h => ?_) (zero_mem _) (fun _ _ => add_mem) (fun Q f h => ?_) (fun k f h => ?_)
    fun f g a l => mem_of_near fun n => by obtain ⟨c, e⟩ := exists_lift (a n) (le_one ..); exact ⟨c, e ▸ l n _⟩
  · rw [of_gen u h, om_mul_y_eq_mats m, AffinoidPoint.mul_w, weightPoint_w]
    have ent (σ i j) : mats x.val σ i j ∈ CritCl.NormalClosureCoefficientField K := CritCl.emb_mem σ _
    refine mul_mem (mem_of_near fun e => ?_) (prod_mem fun σ _ => mul_mem (sum_mem fun _ _ => (CritCl.NormalClosureCoefficientField K).mul_mem
      (CritCl.ρ_mem (CritCl.NormalClosureCoefficientField K).toSubring (ent σ) _ _) (intCast_mem _ _)) (prod_mem fun _ _ => pow_mem (div_mem (ent ..) (ent ..)) _))
    obtain ⟨Q, k⟩ := exists_near_pw_prod_embIn (s := s) two (.mk0 (x 0 0) (norm_ne_zero_iff.1 ((norm_diag m 0).trans_ne one_ne_zero))) e
    exact ⟨Q.eval w, aeval_nat Q ▸ k w (IsUltrametricDist.norm_natCast_le_one _ w)⟩
  · rw [Crit.smul_apply, AffinoidPoint.mul_w, weightPoint_w, aeval_nat]; exact mul_mem (CritCl.algebraMap_normalClosureIntegers_mem _) h
  · simpa [NeZero.ne p] using div_mem h (natCast_mem _ (p ^ k))

theorem cut_le : ‖P.cut x‖ ≤ 1 := by
  unfold Par.cut; split_ifs with m
  exacts [(Circ.norm_alg (Circ.orient_orient₂ P.o x ▸ Circ.ori_mem_cptG P.o (Circ.iw_le_cptG m)) _).le, by simp]

def cf (w : ℕ) (f : Crit K P.s P.𝒱) (x : GL (Fin N) K) : NormalClosureIntegers K := Function.invFun 𝔦 (P.coef f (om w) x)

variable (K) in
def tp : Crit K P.s P.𝒱 := .of _ _ (top P.s P.𝒱)

variable {P} {f g : Crit K P.s P.𝒱}

theorem map_integralCoef_eq_coef : 𝔦 (cf P w f x) = P.coef f (om w) x := by
  refine Function.invFun_eq (exists_lift ?_ ((C.Rec.padicComplexIntegers₄ p).mul_mem (cut_le P) (le_one ..)))
  unfold Par.coef Par.cut; split_ifs with m
  · rw [algHom_apply]; exact mul_mem (prod_mem fun σ _ => zpow_mem (CritCl.emb_mem ..) _) (apply_mem m f)
  · simp

theorem coef_top_eq_highest : P.coef (tp K P) (om w) = P.hi w := funext fun x => by
  unfold Par.coef Par.hi Par.cut; split_ifs with m
  · rw [tp, Crit.of_top two, om_mul_y_eq_mats m, AffinoidPoint.mul_w, weightPoint_w]
  · simp

theorem integralCoef_add : cf P w (f + g) x = cf P w f x + cf P w g x := inj (by simp only [map_add, map_integralCoef_eq_coef, Par.coef, Crit.add_apply, mul_add])
theorem integralCoef_smul (Q : (NormalClosureIntegers K)[X]) : cf P w (Q • f) x = Q.eval ↑w * cf P w f x :=
  inj (by simp only [map_mul, map_integralCoef_eq_coef, Par.coef, Crit.smul_apply, AffinoidPoint.mul_w, weightPoint_w, aeval_nat, mul_left_comm])

theorem pow_dvd_cf_sub_of_norm_sub_le (h : ∀ x ∈ iwahoriSubgroup₈ K N, ‖f ((om w).mul x) - g ((om w').mul x)‖ ≤ (p : ℝ)⁻¹ ^ e) (x) : (p : NormalClosureIntegers K) ^ e ∣ cf P w f x - cf P w' g x := by
  rw [dvd_iff, map_sub, map_integralCoef_eq_coef, map_integralCoef_eq_coef, Par.coef, Par.coef, ← mul_sub, norm_mul]
  by_cases m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  · exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le P)).trans (h _ m)
  · simp [Par.cut, m]

theorem lipschitz_pow_dvd_cf_sub_of_modEq {φ : ℂ_[p] → Mats K N → ℂ_[p]} (h : ∀ ω, f ω = φ ω.w ω.y) (k : ∀ y, ∃ b, ∀ w, φ w y = pw w (∏ σ ∈ cmType K !P.s, y σ 0 0) * b)
    (c : w' ≡ w [MOD p ^ e]) : ∀ x, (p : NormalClosureIntegers K) ^ e ∣ cf P w f x - cf P w' f x := pow_dvd_cf_sub_of_norm_sub_le fun x m => by
  obtain ⟨b, k⟩ := k (mats x.val)
  have l := le_one f ((om 0).mul x)
  have i := ((om 0).mul x).isPw_prod_entry_zero_zero !P.s
  simp only [h, om_mul_y_eq_mats m, AffinoidPoint.mul_w, weightPoint_w, k, Nat.cast_zero, CritCl.pw0, one_mul, ← sub_mul, norm_mul] at l i ⊢
  have n := IsUltrametricDist.norm_natCast_le_one ℂ_[p]
  refine (mul_le_of_le_one_right (norm_nonneg _) l).trans ((norm_weightPow_sub_le two (n _) (n _) i).trans ((div_le_self (norm_nonneg _) (mod_cast NeZero.one_le)).trans ?_))
  simpa only [map_sub, map_natCast] using (dvd_iff (a := (w - w' : NormalClosureIntegers K))).1 (by simpa using Int.cast_dvd_cast (α := NormalClosureIntegers K) _ _ c.dvd)

theorem lipschitz_pow_dvd_cf_tp_sub_of_modEq (c : w' ≡ w [MOD p ^ e]) : ∀ x, (p : NormalClosureIntegers K) ^ e ∣ cf P w (tp K P) x - cf P w' (tp K P) x :=
  lipschitz_pow_dvd_cf_sub_of_modEq (φ := top P.s P.𝒱) (fun _ => Crit.of_top two) (fun _ => ⟨_, fun _ => rfl⟩) c

structure Nice (L : ℕ → Crit K P.s P.𝒱 → ℂ_[p]) : Prop where
  add : ∀ w f g, L w (f + g) = L w f + L w g
  smul : ∀ (w : ℕ) (Q : (NormalClosureIntegers K)[X]) f, L w (Q • f) = 𝔦 (Q.eval w) * L w f
  lim : ∀ {w f} {v : ℕ → ℕ} {g : ℕ → _}, (∀ n, v n ≡ w [MOD p ^ n]) → (∀ n x, (p : NormalClosureIntegers K) ^ n ∣ cf P w f x - cf P (v n) (g n) x) →
    Tendsto (fun n => L (v n) (g n)) atTop (𝓝 (L w f))

variable {A B A' B' : ℕ → Crit K P.s P.𝒱 → ℂ_[p]}

def IsGen (w : ℕ) (f : Crit K P.s P.𝒱) : Prop :=
  ∃ (u : _) (m : _ → Fin N → ℕ), (∀ σ ∉ cmType K !P.s, m σ = 0) ∧ (∀ σ, ∑ i, m σ i ≤ w) ∧ f = .of _ _ (gen P.s P.𝒱 u m)

theorem Nice.ext (a : Nice A) (b : Nice B) {c d} (h : ∀ f, (∀ᶠ v in atTop, IsGen v f) → A w f * c = d * B w f) : ∀ f, A w f * c = d * B w f := by
  refine crit_ind _ (fun u m k => h _ ((eventually_all.2 fun _ => eventually_ge_atTop _).mono fun _ l => ⟨u, m, k, l, rfl⟩)) ?_
    (fun f g e k => by rw [a.add, b.add, add_mul, mul_add, e, k]) (fun Q f e => by rw [a.smul, b.smul, mul_assoc, e, mul_left_comm]) (fun k f e => ?_) fun f g e l => ?_
  · rw [← zero_smul (NormalClosureIntegers K)[X] (0 : Crit K P.s P.𝒱), a.smul, b.smul]; simp
  · rw [a.smul, b.smul, mul_assoc, mul_left_comm d] at e
    exact mul_left_cancel₀ (by simp [NeZero.ne p]) e
  · have k := fun n => pow_dvd_cf_sub_of_norm_sub_le (w := w) (w' := w) fun _ _ => l n _
    exact tendsto_nhds_unique (((a.lim (fun _ => .refl w) k).mul_const c).congr e) ((b.lim (fun _ => .refl w) k).const_mul d)

theorem dense (a : Nice A) (b : Nice B) (a' : Nice A') (b' : Nice B')
    (h : ∀ w : ℕ, (p : ℤ) ^ 2 - 1 ∣ (w : ℤ) → ∀ f g, IsGen w f → IsGen w g → A w f * B' w g = A' w g * B w f) (w f g) : A w f * B' w g = A' w g * B w f := by
  refine a.ext b (fun f hf => (a'.ext b' (fun g hg => .symm ?_) g).symm) f
  have ex (n) : ∃ v, v ≡ w [MOD p ^ n] ∧ A v f * B' v g = A' v g * B v f := by
    have lt : 1 < p ^ 2 := one_lt_pow₀ (Fact.out : p.Prime).one_lt two_ne_zero
    obtain ⟨v₀, c, d⟩ := Nat.chineseRemainder ((((Nat.coprime_self_sub_right lt.le).2 (Nat.coprime_one_right _)).coprime_dvd_left (dvd_pow_self p two_ne_zero)).pow_left n) w 0
    obtain ⟨v, e, hf, hg⟩ := ((Nat.frequently_modEq (mul_ne_zero (NeZero.ne (p ^ n)) (Nat.sub_ne_zero_of_lt lt)) v₀).and_eventually (hf.and hg)).exists
    exact ⟨v, (e.of_mul_right _).trans c, h v (by simpa [Nat.cast_sub lt.le] using ((e.of_mul_left _).trans d).dvd) f g hf hg⟩
  choose v c e using ex
  have k {f : Crit K P.s P.𝒱} (h : ∀ᶠ v in atTop, IsGen v f) (n) : ∀ x, (p : NormalClosureIntegers K) ^ n ∣ cf P w f x - cf P (v n) f x := by
    obtain ⟨_, u, m, rig, -, rfl⟩ := h.exists
    exact lipschitz_pow_dvd_cf_sub_of_modEq (of_gen u rig) (fun _ => ⟨_, fun _ => rfl⟩) (c n)
  exact tendsto_nhds_unique (((a.lim c (k hf)).mul (b'.lim c (k hg))).congr e) ((a'.lim c (k hg)).mul (b.lim c (k hf)))

end ArtinAllFields.EF.An.BoundaryVector
