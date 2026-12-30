import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Factorisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.SeriesRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Op.Ker
set_option linter.unusedSectionVars false
open C.Rec Loc
open Z.K (cob herm Frac gauss push)
variable {p : ℕ} [hp : Fact p.Prime] {k J I : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J]
  {𝔈 : Curve p} (Q : Quad p k 𝔈) {c : k}

def lat (c : k) : AddSubgroup k := ((AddMonoidHom.mulLeft c).comp (algebraMap (NumberField.RingOfIntegers k) k).toAddMonoidHom).range

theorem mem_lat (hc : c ≠ 0) {x : k} : x ∈ lat c ↔ IsIntegral ℤ (x / c) :=
  ⟨by rintro ⟨y, rfl⟩; simpa [hc] using y.isIntegral_coe, fun h => ⟨⟨_, h⟩, mul_div_cancel₀ x hc⟩⟩

theorem isLattice_lat (hc : c ≠ 0) : IsLattice (lat c) := by
  have : AddGroup.FG (NumberField.RingOfIntegers k) := Module.Finite.iff_addGroup_fg.1 inferInstance
  refine ⟨(AddGroup.fg_iff_addSubgroup_fg _).1 (AddGroup.fg_range _), fun x => ?_⟩
  obtain ⟨n, n0, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2 (.of_finite ℚ (x / c))).exists_integral_multiple
  rw [← smul_div_assoc, ← mem_lat hc] at h
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> exact ⟨m, by omega, by simpa using h⟩

theorem nsmul_mem_of_dvd {V : Type} [AddCommGroup V] {L : AddSubgroup V} {x : V} {m n : ℕ} (h : m • x ∈ L) (d : m ∣ n) : n • x ∈ L := by
  obtain ⟨r, rfl⟩ := d
  rw [mul_nsmul]; exact nsmul_mem h r

theorem prod_smul_mem {L : AddSubgroup k} {x : J → k} {n : J → ℕ} (h : ∀ i, n i • x i ∈ L) :
    (∏ i, n i) • x ∈ AddSubgroup.pi .univ fun _ : J => L := fun i _ => nsmul_mem_of_dvd (h i) (Finset.dvd_prod_of_mem n (Finset.mem_univ i))

theorem isLattice_pi {L : AddSubgroup k} (h : IsLattice L) : IsLattice (AddSubgroup.pi .univ fun _ : J => L) := by
  choose n n0 hn using h.full
  exact ⟨.pi fun _ => h.fg, fun x => ⟨_, Finset.prod_ne_zero_iff.2 fun _ _ => n0 _, prod_smul_mem fun i => hn (x i)⟩⟩

theorem exists_small {r : ℝ} (hr : 0 < r) : ∃ c : k, c ≠ 0 ∧ ‖Q.e c‖ ≤ r := by
  have : ‖(p : Q2 p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] (Q2 p)), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one hr this
  exact ⟨(p : k) ^ n, by simp [hp.out.ne_zero], by rw [map_pow, map_natCast, norm_pow]; exact h.le⟩

theorem thetaAdmissible_mul_component {𝒰 : Set (Submodule k (J → k))} {φ : (J → k) → ℤ} (h : IsThetaAdmissible p 𝒰 φ) {Ψ : (J → Q2 p) → ℂ} (hΨ : IsCc Ψ) :
    IsThetaAdmissible 1 𝒰 fun l => (φ l : ℂ) * Ψ (Q.e ∘ l) := by
  have key {c x : k} (hc : c ≠ 0) : ‖Q.e x‖ ≤ ‖Q.e c‖ ↔ ∃ n : ℕ, ¬ p ∣ n ∧ n • x ∈ lat c := by
    simp only [mem_lat hc, nsmul_eq_mul, mul_div_assoc]
    rw [← EllipticFunctions.norm_e_le_iff Q, map_div₀, norm_div, div_le_one (norm_pos_iff.2 ((map_ne_zero _).2 hc))]
  obtain ⟨r, hr, per⟩ := exists_radius hΨ
  obtain ⟨B, hB, supp⟩ := hΨ.compact.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨c, c0, hc⟩ := exists_small Q hr
  obtain ⟨b, b0, hb⟩ := exists_small Q (inv_pos.2 hB)
  rw [le_inv_comm₀ (norm_pos_iff.2 ((map_ne_zero _).2 b0)) hB, ← norm_inv, ← map_inv₀] at hb
  refine (h.map (Int.castAddHom ℂ)).mul (Ψ := fun l => Ψ (Q.e ∘ l)) (isLattice_pi (isLattice_lat (inv_ne_zero b0)))
    (isLattice_pi (isLattice_lat c0)) (fun x n => ?_) fun a n hn m x => per _ _ ((dist_pi_le_iff hr.le).2 fun i => ?_)
  · choose n h1 h2 using fun i => (key (inv_ne_zero b0)).1 ((norm_le_pi_norm (Q.e ∘ x) i).trans ((supp _ (subset_closure n)).trans hb))
    exact ⟨_, hp.out.prime.not_dvd_finset_prod fun i _ => h1 i, prod_smul_mem h2⟩
  · simpa using ((key c0).2 ⟨n, hn, m i trivial⟩).trans hc

theorem isDiv {φ : k → ℤ} (h : IsDiv p φ) {Ψ : Q2 p → ℂ} (hΨ : IsCc Ψ) : IsDiv 1 fun l => (φ l : ℂ) * Ψ (Q.e l) := by
  let e := Homeomorph.funUnique Unit (Q2 p)
  have := (thetaAdmissible_mul_component Q (h.comp (.funUnique Unit k k)) ⟨hΨ.smooth.comp_continuous e.continuous, hΨ.compact.comp_homeomorph e⟩).comp
    (LinearEquiv.funUnique Unit k k).symm
  rwa [Set.image_empty, Set.image_empty] at this

theorem eventually_periodic {φ : (J → k) → ℤ} (h : IsTame p φ) {Λ : AddSubgroup k} (hΛ : Λ.FG) :
    ∀ᶠ n : ℕ in atTop, ∀ a : J → k, (∀ i, a i ∈ away p Λ) → Function.Periodic φ (n.factorial • a) := by
  obtain ⟨L, hL, per⟩ := h.per
  obtain ⟨S, rfl⟩ := hΛ
  have this (x) : ∀ᶠ n : ℕ in atTop, n.factorial • x ∈ L := (hL.full x).elim fun m h =>
    (eventually_ge_atTop m).mono fun n l => nsmul_mem_of_dvd h.2 (Nat.dvd_factorial h.1.bot_lt l)
  filter_upwards [eventually_all.2 fun i : J => S.eventually_all.2 fun x _ => this (Pi.single i x)] with n H a ha
  rw [← Finset.univ_sum_single a, Finset.smul_sum]
  refine per _ (sum_mem fun i _ => (ha i).imp fun m h => ?_)
  have := (AddSubgroup.closure_le (L.comap (n.factorial • AddMonoidHom.single (fun _ => k) i))).2 (H i) h
  rwa [AddSubgroup.mem_comap, map_nsmul] at this

theorem exists_box (t : Finset I) {φ : I → (J → k) → ℤ} (h : ∀ a, IsTame p (φ a)) (l : J → k) {y : J → Q2 p} {N} (hN : N ∈ 𝓝 y) :
    ∃ S : J → Set k, (∀ i, (S i).Infinite) ∧ ∀ x : J → k, (∀ i, x i ∈ S i) → Q.e ∘ x ∈ N ∧ ∀ a ∈ t, φ a x = φ a l := by
  have hΛ := isLattice_lat (one_ne_zero' k)
  obtain ⟨n, hn⟩ := (t.eventually_all.2 fun a _ => eventually_periodic (h a) hΛ.fg).exists
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨fun i => {x | dist (Q.e x) (y i) < ε ∧ ∃ a ∈ away p (lat 1), l i + n.factorial • a = x}, fun i fin => ?_, fun x hx => ?_⟩
  · have := Module.punctured_nhds_neBot ℚ_[p] (Q2 p)
    let e := (Homeomorph.mulLeft₀ (n.factorial : Q2 p) (Nat.cast_ne_zero.2 n.factorial_ne_zero)).trans (.addLeft (Q.e (l i)))
    obtain ⟨_, ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, no⟩, d⟩ :=
      ((e.surjective.denseRange.dense_image e.continuous (EllipticFunctions.dense_away Q hΛ)).diff_finite (fin.image Q.e)).exists_dist_lt (y i) hε
    have eq : Q.e (l i + n.factorial • a) = e (Q.e a) := by simp [e]
    exact no ⟨_, ⟨by rwa [eq, dist_comm], a, ha, rfl⟩, eq⟩
  · choose d a ha e using hx
    exact ⟨sub ((dist_pi_lt_iff hε).2 d), fun b hb => (congrArg _ (funext e)).symm.trans (hn b hb a ha l)⟩

end ArtinSoluble.L.Op.Ker
