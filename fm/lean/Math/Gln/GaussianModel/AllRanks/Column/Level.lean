import Gln.GaussianModel.AllRanks.Column.Defs
import Gln.GaussianModel.AllRanks.Column.Approximation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Column
open Matrix 𝔸 Filter Topology
open GaussianFoundations.Ideles (Adele Idele arch withArch)
open RamanujanBound.Cusp (GA global compArch)
open RamanujanBound.Cusp.Spectrum (archGL principal)
open Test (turn LevelSeminormBound)
open scoped Classical

variable {n j N M D D' : ℕ} [HasField n] {κ μ E : Type} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {γ δ : GA j (Fld n)}

theorem fst_adeleMulMatrix (a i l) : (adeleMulMatrix n a i l).1 = (Restriction.arch n).scal (arch a) i l := by rw [(Restriction.hom_arch n).scal, scal_eq]; rfl

theorem snd_adeleMulMatrix {a b : Adele (Fld n)} (h : ∀ v, GaussianFoundations.Ideles.ev v a = GaussianFoundations.Ideles.ev v b) (i l) : (adeleMulMatrix n a i l).2 = (adeleMulMatrix n b i l).2 := by
  have : adeleInclusion n (0, 1) * a = adeleInclusion n (0, 1) * b := Adele.ext (by simp only [map_mul, arch_adeleInclusion, map_zero, zero_mul]) (by simp [h])
  simpa using congr((adeleMulMatrix n $this i l).2)

theorem finiteGL_adelicColumnGL_congr (h : ∀ v, RamanujanBound.Cusp.comp v γ = RamanujanBound.Cusp.comp v δ) : finiteGL (adelicColumnGL n γ) = finiteGL (adelicColumnGL n δ) :=
  inv_injective <| Units.ext <| Matrix.ext fun p q => by
    change ((adelicColumnGL n γ)⁻¹.1 p q).2 = ((adelicColumnGL n δ)⁻¹.1 p q).2
    rw [inv_adelicColumnGL_apply, inv_adelicColumnGL_apply]; exact snd_adeleMulMatrix (fun v => congr($(h v).1 q.2 p.2)) ..

@[simp] theorem finiteGL_adelicColumnGL_archGL (y) : finiteGL (adelicColumnGL n (j := j) (archGL y)) = 1 := (finiteGL_adelicColumnGL_congr (δ := 1) (by simp)).trans (by simp)
@[simp] theorem finiteGL_adelicColumnGL_infPart (γ : GA j (Fld n)) : finiteGL (adelicColumnGL n (infPart γ)) = 1 := by simp [infPart_eq]
theorem realGL_adelicColumnGL_eq_one (r : compArch γ = 1) : realGL (adelicColumnGL n γ) = 1 := by rw [realGL_adelicColumnGL, r, map_one]
theorem adelicColumnGL_infPart (γ : GA j (Fld n)) : adelicColumnGL n (infPart γ) = joinGL (realGL (adelicColumnGL n γ)) 1 := eq_of_realGL_eq_of_finiteGL_eq (by simp [realGL_adelicColumnGL]) (by simp)

theorem adelicColumnGL_finPart (γ : GA j (Fld n)) : adelicColumnGL n (finPart γ) = joinGL 1 (finiteGL (adelicColumnGL n γ)) :=
  eq_of_realGL_eq_of_finiteGL_eq (by simp [realGL_adelicColumnGL]) (finiteGL_adelicColumnGL_congr (δ := γ) (by simp))

theorem turn_vec (γ : GA j (Fld n)) (Ψ : Test (Fin n × Fin j) E) (u y) :
    turn γ Ψ (𝔸.vec u y) = Ψ (𝔸.vec (.toLp 2 ((realGL (adelicColumnGL n γ))⁻¹.1 *ᵥ u.ofLp)) ((finiteGL (adelicColumnGL n γ))⁻¹.1 *ᵥ y)) := by
  rw [Test.turn_eq, Test.act_apply, mulVec_vec]; rfl

theorem slice_turn (r : compArch γ = 1) (Ψ : Test (Fin n × Fin j) E) (y) : (turn γ Ψ).slice y = Ψ.slice ((finiteGL (adelicColumnGL n γ))⁻¹.1 *ᵥ y) :=
  SchwartzMap.ext fun u => by rw [Test.slice_apply, turn_vec, realGL_adelicColumnGL_eq_one r, inv_one, Units.val_one, one_mulVec]; rfl

theorem fst_rmul_finite (r : compArch γ = 1) (X : Matrix (Fin n) (Fin j) 𝔸) : (X *ᶠ γ.1).map Prod.fst = X.map Prod.fst := by
  rw [fst_rmul, show γ.1.map arch = 1 from congrArg Units.val r, Restriction.rmul_one]

theorem fst_rmul_apply (X : Matrix (Fin n) κ 𝔸) (A : Matrix κ μ _) (i c) : ((X *ᶠ A) i c).1 = ∑ a, ∑ l, (adeleMulMatrix n (A a c) i l).1 * (X l a).1 := by
  simp only [rmul_apply, Prod.fst_sum, Prod.fst_mul]

theorem snd_rmul_apply (X : Matrix (Fin n) κ 𝔸) (A : Matrix κ μ _) (i c) : ((X *ᶠ A) i c).2 = ∑ a, ∑ l, (adeleMulMatrix n (A a c) i l).2 * (X l a).2 := by
  simp only [rmul_apply, Prod.snd_sum, Prod.snd_mul]

variable (n) in
theorem exists_adeleMulMatrix_le : ∃ C > 0, ∀ a i l, |(adeleMulMatrix n a i l).1| ≤ C * ‖arch a‖ := by
  let L : NumberField.mixedEmbedding.mixedSpace (Fld n) →ₗ[ℝ] Fin n → Fin n → ℝ := ⟨⟨fun y i l => (Restriction.arch n).scal y i l, fun _ _ => by ext; simp⟩, fun r y => by
    ext i l
    change (Restriction.arch n).scal (r • y) i l = _
    rw [Algebra.smul_def, map_mul, show (Restriction.arch n).scal (algebraMap ℝ _ r) = _ from (Restriction.arch n).scal_lift r]; simp⟩
  obtain ⟨C, p, h⟩ := L.toContinuousLinearMap.bound
  exact ⟨C, p, fun a i l => fst_adeleMulMatrix a i l ▸ ((norm_le_pi_norm (L (arch a) i) l).trans (norm_le_pi_norm _ i)).trans (h _)⟩

variable (n) in
theorem exists_adeleMulMatrix_mem (m : M ≠ 0) : ∃ N ≠ 0, ∀ a ∈ GaussianFoundations.Ideles.multiples (Fld n) N, ∀ i l, (adeleMulMatrix n a i l).2 ∈ multiples M := by
  obtain ⟨N, ne, s⟩ := GaussianFoundations.Ideles.exists_small_subset (eventually_all.2 fun i => eventually_all.2 fun l =>
    (((continuous_adeleMulMatrix n).matrix_elem i l).snd.tendsto' 0 0 (by simp)).eventually_mem ((isOpen_multiples (q := M) (mod_cast m)).mem_nhds (zero_mem _)))
  exact ⟨N, ne, fun a h i l => snd_adeleMulMatrix (a := withArch 0 a) (b := a) (by simp) i l ▸ s ⟨by simp, fun v => by simpa using h v⟩ i l⟩

variable (n) in
theorem exists_adeleMulMatrix_den (m : N ≠ 0) : ∃ D : ℕ, D ≠ 0 ∧ ∀ a : Adele (Fld n), N * a ∈ GaussianFoundations.Ideles.integral (Fld n) → ∀ i l, (adeleMulMatrix n a i l).2 ∈ multiples (D : ℚ)⁻¹ := by
  obtain ⟨D, ne, h⟩ := exists_adeleMulMatrix_mem n one_ne_zero
  refine ⟨D * N, by positivity, fun a k i l => (mem_multiples_inv (by positivity)).2 ?_⟩
  have := h ((D * N) • a) (fun v => by
    rw [nsmul_eq_mul, Nat.cast_mul, mul_assoc, map_mul, norm_mul, map_natCast]; exact mul_le_of_le_one_right (norm_nonneg _) (k v)) i l
  rwa [map_nsmul, Matrix.smul_apply, Prod.smul_snd, nsmul_eq_mul, Nat.cast_one, mem_multiples_one] at this

structure HasDen (D : ℕ) (γ : GA j (Fld n)) : Prop where
  ne_zero : D ≠ 0
  mem (a c i l) : (adeleMulMatrix n (γ.1 a c) i l).2 ∈ multiples (D : ℚ)⁻¹
  inv_mem (a c i l) : (adeleMulMatrix n (γ⁻¹.1 a c) i l).2 ∈ multiples (D : ℚ)⁻¹

theorem eventually_hasDen (γ : GA j (Fld n)) : ∀ᶠ D in divisible, HasDen D γ := by
  have h (γ : GA j (Fld n)) : ∀ᶠ D : ℕ in divisible, ∀ a c i l, (adeleMulMatrix n (γ.1 a c) i l).2 ∈ multiples (D : ℚ)⁻¹ := by
    simp only [eventually_all, eventually_mem_multiples, implies_true]
  filter_upwards [divisible_ne_zero, h γ, h γ⁻¹] with D using .mk

variable (n j) in
theorem exists_hasDen (m : N ≠ 0) : ∃ D ≠ 0, ∀ γ : GA j (Fld n),
    (∀ a c, N * γ.1 a c ∈ GaussianFoundations.Ideles.integral (Fld n) ∧ N * γ⁻¹.1 a c ∈ GaussianFoundations.Ideles.integral (Fld n)) → HasDen D γ :=
  have ⟨D, ne, h⟩ := exists_adeleMulMatrix_den n m
  ⟨D, ne, fun _ k => ⟨ne, fun a c => h _ (k a c).1, fun a c => h _ (k a c).2⟩⟩

theorem hasDen_one : HasDen 1 γ ↔ finiteGL (adelicColumnGL n γ) ∈ integralGL _ := by
  rw [mem_integralGL]
  change _ ↔ (∀ p q, ((adelicColumnGL n γ).1 p q).2 ∈ Zhat) ∧ ∀ p q, ((adelicColumnGL n γ)⁻¹.1 p q).2 ∈ Zhat
  have e {y} : y ∈ multiples ((1 : ℕ) : ℚ)⁻¹ ↔ y ∈ Zhat := by simp
  simp only [adelicColumnGL_apply, inv_adelicColumnGL_apply, ← e]
  exact ⟨fun h => ⟨fun _ _ => h.inv_mem .., fun _ _ => h.mem ..⟩, fun h => ⟨one_ne_zero, fun a c i l => h.2 (i, c) (l, a), fun a c i l => h.1 (i, c) (l, a)⟩⟩

theorem hasDen_archGL (y) : HasDen 1 (archGL y : GA j (Fld n)) := hasDen_one.2 (by simp)
theorem hasDen_infPart (γ : GA j (Fld n)) : HasDen 1 (infPart γ) := hasDen_one.2 (by simp)

theorem isOpen_hasDen (D) : IsOpen {γ : GA j (Fld n) | HasDen D γ} := isOpen_iff_eventually.2 fun γ h => by
  have {A : GA j (Fld n) → Matrix (Fin j) (Fin j) _} (k : Continuous A) (h : ∀ a c i l, (adeleMulMatrix n (A γ a c) i l).2 ∈ multiples (D : ℚ)⁻¹) (ne : D ≠ 0) :
      ∀ᶠ δ in 𝓝 γ, ∀ a c i l, (adeleMulMatrix n (A δ a c) i l).2 ∈ multiples (D : ℚ)⁻¹ := by
    simp only [eventually_all]
    exact fun a c i l => (((continuous_adeleMulMatrix n).comp (k.matrix_elem a c)).matrix_elem i l).snd.continuousAt.eventually_mem
      ((isOpen_multiples (by simpa)).mem_nhds (h a c i l))
  filter_upwards [this Units.continuous_val h.2 h.1, this Units.continuous_coe_inv h.3 h.1] with δ using .mk h.1

namespace HasDen

theorem one : HasDen 1 (1 : GA j (Fld n)) := hasDen_one.2 (by simp)
theorem inv (h : HasDen D γ) : HasDen D γ⁻¹ := ⟨h.1, h.3, h.2⟩

theorem mono (h : HasDen D γ) (d : D ∣ D') (m : D' ≠ 0) : HasDen D' γ :=
  ⟨m, fun _ _ _ _ => multiples_inv_le d m (h.2 ..), fun _ _ _ _ => multiples_inv_le d m (h.3 ..)⟩

theorem mul (h : HasDen D γ) (k : HasDen D' δ) : HasDen (D * D') (γ * δ) := by
  have {D D'} {γ δ : GA j (Fld n)} (h : HasDen D γ) (k : HasDen D' δ) (a c i l) : (adeleMulMatrix n ((γ * δ).1 a c) i l).2 ∈ multiples ((D * D' : ℕ) : ℚ)⁻¹ := by
    simp only [Units.val_mul, mul_apply, map_sum, map_mul, Matrix.sum_apply, Prod.snd_sum, Nat.cast_mul, mul_inv]
    exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem_multiples (h.2 ..) (k.2 ..)
  exact ⟨mul_ne_zero h.1 k.1, this h k, by rw [mul_comm D, _root_.mul_inv_rev]; exact this k.inv h.inv⟩

theorem finPart (h : HasDen D γ) : HasDen D (finPart γ) := by simpa [finPart_eq] using (hasDen_archGL (compArch γ)).inv.mul h

theorem rmul_mem (h : HasDen D γ) {X : Matrix (Fin n) (Fin j) 𝔸} {q : ℚ} (m : ∀ i c, (X i c).2 ∈ multiples q) (i c) :
    ((X *ᶠ γ.1) i c).2 ∈ multiples ((D : ℚ)⁻¹ * q) := by
  rw [snd_rmul_apply]; exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem_multiples (h.2 ..) (m ..)

variable (n j) in
theorem distorts : ∃ C > 0, ∀ {D} {γ : GA j (Fld n)} {R}, HasDen D γ → (∀ a c, ‖arch (γ.1 a c)‖ ≤ R ∧ ‖arch (γ⁻¹.1 a c)‖ ≤ R) →
    LevelSeminormBound ((adelicColumnGL n γ)⁻¹.1 *ᵥ ·) D (max 1 (n * j * (n * j) * (C * R)) ^ 2) := by
  obtain ⟨C, p, l⟩ := exists_adeleMulMatrix_le n
  refine ⟨C, p, fun {D γ R} h b => ?_⟩
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using LevelSeminormBound.of_entries (P := (adelicColumnGL n γ)⁻¹.1) (Q := (adelicColumnGL n γ).1) (A := C * R)
    (fun x => by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]) h.1 (fun _ _ => by rw [inv_adelicColumnGL_apply]; exact ⟨h.2 .., by grw [l, (b ..).1]⟩)
    fun _ _ => by rw [adelicColumnGL_apply]; exact ⟨h.3 .., by grw [l, (b ..).2]⟩

theorem level (h : HasDen D γ) {Ψ : Test (Fin n × Fin j) E} (l : Ψ.level ∣ N) : (turn γ Ψ).level ∣ D * N := by
  obtain ⟨C, -, d⟩ := distorts n j
  obtain ⟨R, b⟩ := (eventually_all.2 fun a => eventually_all.2 fun c => (eventually_ge_atTop ‖arch (γ.1 a c)‖).and (eventually_ge_atTop ‖arch (γ⁻¹.1 a c)‖)).exists
  exact ((d h b).dvd fun x => by rw [Test.turn_eq, Test.act_apply]).trans (mul_dvd_mul_left D l)

theorem level_one (h : HasDen 1 γ) {Ψ : Test (Fin n × Fin j) E} (l : Ψ.level ∣ N) : (turn γ Ψ).level ∣ N := one_mul N ▸ h.level l

end HasDen

variable (n j) in
theorem exists_principal (m : M ≠ 0) : ∃ N ≠ 0, ∀ u ∈ principal j N (Fld n), HasDen 1 u ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : Test (Fin n × Fin j) E), Ψ.level ∣ M → turn u Ψ = Ψ := by
  obtain ⟨N, ne, h⟩ := exists_adeleMulMatrix_mem n (mul_ne_zero m m)
  have k {u} (p : u ∈ principal j N (Fld n)) (a c) := h ((u.1 - 1) a c) (p.1 a c).2
  have o {u} (p : u ∈ principal j N (Fld n)) (a c i l) : (adeleMulMatrix n (u.1 a c) i l).2 ∈ multiples ((1 : ℕ) : ℚ)⁻¹ := by
    convert add_mem (multiples_le (q := ((1 : ℕ) : ℚ)⁻¹) (M * M) (by simp) (k p a c i l)) ((HasDen.one (n := n)).2 a c i l) using 1
    simp
  refine ⟨N, ne, fun u p => ?_⟩
  have d : HasDen 1 u := ⟨one_ne_zero, o p, o (inv_mem p)⟩
  refine ⟨d, fun Ψ l => Test.mat_ext fun X => ?_⟩
  have L := Test.hasLevel_iff.2 ⟨m, l⟩
  have key {u} (p : u ∈ principal j N (Fld n)) {X} (z : Ψ.mat X ≠ 0) : Ψ.mat (X *ᶠ u.1) = Ψ.mat X := by
    refine L.periodic (PiLp.ext fun q => congrFun₂ (fst_rmul_finite (RamanujanBound.Cusp.Spectrum.mem_principal.1 p).1 X) q.1 q.2) (mem_lattice.2 fun q => ?_)
    change ((X *ᶠ u.1 - X) q.1 q.2).2 ∈ _
    rw [show X *ᶠ u.1 - X = X *ᶠ (u.1 - 1) by rw [rmul_sub, rmul_one], snd_rmul_apply, show (M : ℚ) = (M * M : ℕ) * (M : ℚ)⁻¹ by simp]
    exact sum_mem fun a _ => sum_mem fun i _ => mul_mem_multiples (k p ..) (mem_lattice.1 (L.support z) (i, a))
  by_contra ne
  obtain z | z := Ne.ne_or_ne 0 ne
  · exact ne ((key (X := X *ᶠ u.1) (inv_mem p) z).symm.trans (by rw [rmul_rmul, u.mul_inv, rmul_one]))
  · exact ne (key p z)

theorem exists_decompose (i : Fin j) (m : M ≠ 0) (r : compArch γ = 1) : ∃ δ u, γ = finPart (global δ) * RamanujanBound.Cusp.Volume.corner i γ.det * u ∧
    compArch u = 1 ∧ HasDen 1 u ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : Test (Fin n × Fin j) E), Ψ.level ∣ M → turn u Ψ = Ψ :=
  have ⟨_, ne, h⟩ := exists_principal n j m
  have ⟨δ, u, p, e⟩ := exists_corner i ne r
  ⟨δ, u, e, (RamanujanBound.Cusp.Spectrum.mem_principal.1 p).1, h u p⟩

end Grand.Column
