import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.Lipschitz
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.DiagonalAction
noncomputable section
open scoped Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Crit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
variable {p N : ℕ} [Fact p.Prime] (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (s : Bool) (𝒱 : Weight N) (hp : 2 < p)
include hp

theorem X_dvd_iff {f : Crit K s 𝒱} : (∃ g, f = (.X : (NormalClosureIntegers K)[X]) • g) ↔ ∀ ω : AffinoidPoint K N, ω.w = 0 → f ω = 0 :=
  ⟨fun ⟨g, e⟩ ω h => by rw [e, smul_apply, Polynomial.aeval_X, h, zero_mul], RatioSeries.X_dvd hp⟩

theorem exists_basis : ∃ (ι : Type) (b : ι → Crit K s 𝒱), ∀ (R : Type) [CommRing R] [Algebra (NormalClosureIntegers K)[X] R], IsNilpotent (p : R) →
    ∃ B : Module.Basis ι R (R ⊗[(NormalClosureIntegers K)[X]] Crit K s 𝒱), ∀ i, B i = 1 ⊗ₜ b i := by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  obtain ⟨ι, b, h⟩ := RatioSeries.bijMod K s 𝒱 hp ir.ne_zero (PrincipalIdealRing.isMaximal_of_irreducible ir)
  refine ⟨ι, b, fun R _ _ ⟨e, z⟩ => ?_⟩
  obtain ⟨n, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (p : NormalClosureIntegers K) ^ e) (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) ir
  obtain ⟨c, hc⟩ := a.dvd
  refine (h n).basis R ?_
  rw [← Polynomial.C_pow, hc]
  simp only [map_mul, map_pow, map_natCast, z, zero_mul]

theorem smooth : ∃ c : ℕ, ∀ e, ∀ x ∈ lev K N (e + c), ∀ f : Crit K s 𝒱, ∃ g, act s 𝒱 x f = f + p ^ e • g := by
  refine (RatioSeries.lipschitz K s 𝒱 hp).imp fun c h e x hx f => ?_
  simp only [← sub_eq_iff_eq_add', pow_dvd_iff, sub_apply, act_apply hp (RatioSeries.lev_mon hx)]
  exact h e x hx f

theorem compact {z : Kˣ} (hz : ‖(z : K)‖ ≤ (p : ℝ)⁻¹) (e : ℕ) :
    ∃ M : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱), M.FG ∧ ∀ f, ∃ g, act s 𝒱 (dg N 1 z) f - p ^ e • g ∈ M := by
  obtain ⟨W, fg, h⟩ := RatioSeries.near_fg K s 𝒱 hp hz e
  simp only [← act_apply hp (stepDiagonal_mem_monoid (N := N) (j := 1) (hz.trans CritCl.p1.le))] at h
  let Z : Submodule (NormalClosureIntegers K)[X] (Fn K N) :=
    { carrier := {f | ∀ ω, ‖f ω‖ ≤ (p : ℝ)⁻¹ ^ e}
      zero_mem' := fun _ => norm_zero.trans_le (RatioSeries.inv_prime_pow_pos₂ p e).le
      add_mem' := fun a b ω => RatioSeries.norm_add_le_of_le₉ (a ω) (b ω)
      smul_mem' := fun Q _ a ω => WeightCharacter.mul_le (CritCl.norm_aeval Q ω.le) (a ω) }
  let L : Crit K s 𝒱 →ₗ[(NormalClosureIntegers K)[X]] Fn K N := ⟨⟨fn, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨P, fg, k⟩ := RatioSeries.fg_lift (L ∘ₗ act s 𝒱 (dg N 1 z)) W Z fg h
  refine ⟨_, fg.map (act s 𝒱 (dg N 1 z)), fun f => ?_⟩
  obtain ⟨f', m, l⟩ := k f
  obtain ⟨g, eq⟩ := (pow_dvd_iff (e := e) (f := act s 𝒱 (dg N 1 z) f - act s 𝒱 (dg N 1 z) f')).2 l
  exact ⟨g, f', m, by rw [← eq, sub_sub_cancel]⟩

theorem slope : ∃ C : ℝ, ∀ (z : Kˣ) (a : NormalClosureIntegers K), ‖(z : K)‖ ≤ 1 → C * ‖(z : K)‖ ^ (Module.finrank ℚ_[p] K * ∑ i with i ≠ 0, 𝒱.hw i + 1) ≤ ‖a.1‖ →
    ∀ f : Crit K s 𝒱, ∃ g, act s 𝒱 (dg N 1 z) f - Polynomial.C a • g ∈ fil s 𝒱 ∅ := by
  refine (RatioSeries.near_alg K s 𝒱 hp).imp fun C h z a hz le f => ?_
  have a1 := (WeightCharacter.mem_OK_iff.1 a.2).2
  obtain ⟨φ, cl, l⟩ := h z _ hz le a1 f
  obtain ⟨f', rfl⟩ := (exists_iff (s := s) (𝒱 := 𝒱) (φ := φ)).2 ⟨fun ω => RatioSeries.norm_le_of_norm_sub_le (RatioSeries.crit_le f _) ((l ω).trans a1),
    fun ε pos => (cl _ (fun _ => True) ε pos).imp fun g h => ⟨h.1, fun ω => h.2 ω trivial⟩⟩
  obtain ⟨g, eq⟩ := (dvd_iff (a := a) (f := act s 𝒱 (dg N 1 z) f - f')).2 fun ω => by rw [sub_apply, act_apply hp (stepDiagonal_mem_monoid hz)]; exact l ω
  exact ⟨g, by rw [← eq, sub_sub_cancel]; exact mem_fil.2 (cl _ _)⟩

theorem ofRow_mem (r) : ofRow s 𝒱 r ∈ fil (K := K) s 𝒱 ∅ :=
  Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ <| mem_fil.2 <|
    (CritCl.cl_gen (m := 0) u fun _ _ => rfl).congr fun _ _ => (of_gen hp u (m := 0) fun _ _ => rfl).symm
theorem ofRow_inj {r} (h : ∀ ω : AffinoidPoint K N, ω.w = 0 → ofRow s 𝒱 r ω = 0) : r = 0 := by
  obtain ⟨k, l⟩ := (RatioSeries.row_le K 𝒱 0).exists
  refine funext fun u => Subtype.ext <| norm_eq_zero.1 <| (CritCl.norm_algebraMap_OK _).symm.trans <| norm_eq_zero.2 <|
    (mul_eq_zero_iff_left (RatioSeries.prime_pow_ne_zero₅ k)).1 <| norm_le_zero_iff.1 <| l u (fun u => algebraMap _ ℂ_[p] (r u)) 0 fun x hx => ?_
  obtain ⟨ω, w, y⟩ : ∃ ω : AffinoidPoint K N, ω.w = 0 ∧ ω.y = 1 := ⟨RatioSeries.Lam.zero.pt (w := 0) (by simp), rfl, add_zero _⟩
  have := h (ω.mul x) ((ω.mul_w x).trans w)
  simp only [RatioSeries.ofRow_eq hp, RatioSeries.gen_zero_eq_weightPow_mul, AffinoidPoint.mul_w, w, CritCl.pw0, one_mul, ω.mul_y (RatioSeries.lev_mon hx), y, mul_one] at this
  exact norm_le_zero_iff.2 this
theorem ofRow_onto : ∃ e : ℕ, ∀ f ∈ fil (K := K) s 𝒱 ∅, ∃ r g, p ^ e • f = ofRow s 𝒱 r + (.X : (NormalClosureIntegers K)[X]) • g := by
  refine (RatioSeries.fil_row K s 𝒱 hp).imp fun k h f hf => (h f hf).imp fun r e => ?_
  simp only [← sub_eq_iff_eq_add']
  refine RatioSeries.X_dvd hp fun ω z => ?_
  rw [sub_apply, ← e ω z, ← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X], smul_apply, map_natCast, Nat.cast_pow, sub_self]

end ArtinAllFields.EF.An.Crit
