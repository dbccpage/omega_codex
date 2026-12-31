import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Module
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem linearIndependent_of_relation_dvd_prime {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [IsTorsionFree ℤ_[p] M] {n : ℕ} (v : Fin n → M) (h : ∀ c : Fin n → ℤ_[p], ∑ i, c i • v i = 0 → ∀ i, (p : ℤ_[p]) ∣ c i) : LinearIndependent ℤ_[p] v := by
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have cl : ∀ (m : ℕ) (c : Fin n → ℤ_[p]), ∑ i, c i • v i = 0 → ∀ i, (p : ℤ_[p]) ^ m ∣ c i := fun m => by
    induction m with
    | zero => intro c _ i; simp
    | succ m ih =>
      intro c e i
      choose μ hμ using h c e
      have e' : ∑ i, μ i • v i = 0 := by
        have : (p : ℤ_[p]) • ∑ i, μ i • v i = 0 := by rw [Finset.smul_sum, ← e]; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← hμ i]
        exact (smul_eq_zero.1 this).resolve_left p0
      rw [hμ i, pow_succ']
      exact mul_dvd_mul_left _ (ih μ e' i)
  exact Fintype.linearIndependent_iff.2 fun c e i => o3_z0 fun m => cl m c e i
theorem prime_dvd_of_padicInt_dvd_natCast {n : ℕ} (h : (p : ℤ_[p]) ∣ (n : ℤ_[p])) : p ∣ n := PadicInt.norm_natCast_lt_one_iff.1 ((PadicInt.norm_lt_one_iff_dvd _).2 h)
theorem o3_div {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (u : ∀ α β, ∃! E : Q → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β) {E : Q → ℤ_[p]} (hE : E ∈ HomClassModule p) (h : ∀ d, (p : ℤ_[p]) ∣ E d) :
    ∃ F ∈ HomClassModule p, E = (p : ℤ_[p]) • F := by
  choose α hα using fun j => h (a j)
  choose β hβ using fun j => h (b j)
  obtain ⟨F, ⟨hF, fa, fb⟩, -⟩ := u α β
  exact ⟨F, hF, (u (E ∘ a) (E ∘ b)).unique ⟨hE, rfl, rfl⟩ ⟨(HomClassModule p).smul_mem _ hF, funext fun j => by
    show (p : ℤ_[p]) * F (a j) = E (a j)
    rw [show F (a j) = α j from congrFun fa j, hα j], funext fun j => by
    show (p : ℤ_[p]) * F (b j) = E (b j)
    rw [show F (b j) = β j from congrFun fb j, hβ j]⟩⟩
variable {X : Fr p} {H : Subgroup X.P} {ζ : Qb p}
theorem mem_fixedField_of_pow_prime_eq (z : IsPrimitiveRoot ζ p) {B c : X.T.KK} (B0 : B ≠ 0) (cL : c ∈ fx (Qb p) X.T.af H) (e : B ^ p = c ^ p) : B ∈ fx (Qb p) X.T.af H := by
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have c0 : c ≠ 0 := fun q => pow_ne_zero p B0 (by rw [e, q, zero_pow hp.1.ne_zero])
  obtain ⟨n, -, hn⟩ := (z.map_of_injective (algebraMap (Qb p) X.T.KK).injective).eq_pow_of_pow_eq_one (ξ := B / c) (by rw [div_pow, e, div_self (pow_ne_zero _ c0)])
  rw [← div_mul_cancel₀ B c0, ← hn, ← map_pow]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) cL
theorem o3_chr (z : IsPrimitiveRoot ζ p) {n : ℕ} (e : Fin n → H → ℤ_[p]) (y : Fin n → X.T.KK) (kr : ∀ i, ∀ d : H, X.T.af d (y i) = ζ ^ (e i d).appr 1 • y i) (c : Fin n → ℕ) (d : H) :
    X.T.af d (∏ i, y i ^ c i) = ζ ^ (∑ i, (c i : ℤ_[p]) * e i d).appr 1 • ∏ i, y i ^ c i := by
  have h1 : ζ ^ p ^ 1 = 1 := by rw [pow_one]; exact z.1
  have st : ∀ i ∈ Finset.univ, X.T.af d (y i ^ c i) = algebraMap _ _ (g2c h1 (ofAdd (e i d) ^ c i)) * y i ^ c i := fun i _ => by
    rw [map_pow, kr, Algebra.smul_def, mul_pow, ← map_pow, map_pow (g2c h1)]; rfl
  have hs : ∏ i, ofAdd (e i d) ^ c i = ofAdd (∑ i, (c i : ℤ_[p]) * e i d) := by
    rw [ofAdd_sum]; exact Finset.prod_congr rfl fun i _ => by rw [← ofAdd_nsmul, nsmul_eq_mul]
  rw [map_prod, Finset.prod_congr rfl st, Finset.prod_mul_distrib, ← map_prod, ← map_prod, hs, Algebra.smul_def]; rfl
theorem prod_roots_eq_pow_iff_prime_dvd_sum (z : IsPrimitiveRoot ζ p) {n : ℕ} (e : Fin n → H → ℤ_[p]) (y : Fin n → X.T.KK) (y0 : ∀ i, y i ≠ 0) (kr : ∀ i, ∀ d : H, X.T.af d (y i) = ζ ^ (e i d).appr 1 • y i) (c : Fin n → ℕ) :
    (∃ b ∈ fx (Qb p) X.T.af H, ∏ i, (y i ^ p) ^ c i = b ^ p) ↔ ∀ d, (p : ℤ_[p]) ∣ ∑ i, (c i : ℤ_[p]) * e i d := by
  have z1 : IsPrimitiveRoot ζ (p ^ 1) := by rwa [pow_one]
  have B0 : ∏ i, y i ^ c i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (y0 i)
  have ep : ∏ i, (y i ^ p) ^ c i = (∏ i, y i ^ c i) ^ p := by rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  have key : ∏ i, y i ^ c i ∈ fx (Qb p) X.T.af H ↔ ∀ d, (p : ℤ_[p]) ∣ ∑ i, (c i : ℤ_[p]) * e i d := by
    rw [tower_mem_fixedField_iff]
    refine ⟨fun h d => ?_, fun h d hd => ?_⟩
    · have := (o3_chr z e y kr c d).symm.trans (h d d.2)
      rw [Algebra.smul_def, mul_eq_right₀ B0, map_eq_one_iff _ (algebraMap (Qb p) X.T.KK).injective] at this
      simpa using (g2_c1 z1 _).1 this
    · rw [o3_chr z e y kr c ⟨d, hd⟩, (g2_c1 z1 _).2 (by simpa using h ⟨d, hd⟩), one_smul]
  rw [← key]
  exact ⟨fun ⟨b, bL, q⟩ => mem_fixedField_of_pow_prime_eq z B0 bL (ep.symm.trans q), fun h => ⟨_, h, ep⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
