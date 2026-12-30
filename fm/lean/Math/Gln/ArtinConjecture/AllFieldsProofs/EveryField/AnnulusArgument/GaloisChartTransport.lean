import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Rescaling
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.ModuleLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open ArtinSoluble ArtinAllFields.EF IsLocalRing

section Ent
variable {R : Type} [CommRing R] {n : ℕ}

def EntIn (I : Ideal R) (M : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) : Prop := ∀ i k, M i k ∈ I

theorem EntIn.add {I : Ideal R} {A B : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) (b : EntIn I B) : EntIn I (A + B) :=
  fun i k => I.add_mem (a i k) (b i k)
theorem EntIn.sub {I : Ideal R} {A B : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) (b : EntIn I B) : EntIn I (A - B) :=
  fun i k => I.sub_mem (a i k) (b i k)
theorem EntIn.mul {I J : Ideal R} {A B : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) (b : EntIn J B) : EntIn (I * J) (A * B) :=
  fun i k => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (a i l) (b l k)
theorem EntIn.mul_right {I : Ideal R} {A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) (B : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) : EntIn I (A * B) :=
  fun i k => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun l _ => I.mul_mem_right _ (a i l)
theorem EntIn.mul_left {I : Ideal R} {A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) (B : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) : EntIn I (B * A) :=
  fun i k => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun l _ => I.mul_mem_left _ (a l k)
theorem EntIn.smul {I J : Ideal R} {A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) {r : R} (hr : r ∈ J) : EntIn (J * I) (r • A) :=
  fun i k => by rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_mul hr (a i k)
theorem EntIn.mono {I J : Ideal R} (h : I ≤ J) {A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) : EntIn J A := fun i k => h (a i k)
theorem EntIn.pow {I : Ideal R} {A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) (j : ℕ) (hj : 0 < j) : EntIn I (A ^ j) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [zero_add, pow_succ]; exact a.mul_left _

theorem entIn_iff (I : Ideal R) (M : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) : EntIn I M ↔ M ∈ I • (⊤ : Submodule R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) := by
  constructor
  · intro h
    rw [Matrix.matrix_eq_sum_single M]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro k _
    rw [show Matrix.single i k (M i k) = M i k • Matrix.single i k 1 by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem_smul (h i k) Submodule.mem_top
  · intro h
    refine Submodule.smul_induction_on h (fun r hr m _ => ?_) (fun a b ha hb => ha.add hb)
    exact fun i k => by rw [Matrix.smul_apply, smul_eq_mul]; exact I.mul_mem_right _ hr

theorem entIn_pow_p [IsLocalRing R] {p : ℕ} [hp : Fact p.Prime] (hpm : (p : R) ∈ maximalIdeal R) {M : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)}
    (hM : EntIn (maximalIdeal R) (M - 1)) (N : ℕ) : EntIn (maximalIdeal R ^ (N + 1)) (M ^ p ^ N - 1) := by
  induction N with
  | zero => simpa using hM
  | succ N ih =>
    set E := M ^ p ^ N - 1
    have hE : M ^ p ^ (N + 1) = (E + 1) ^ p := by
      simp only [E, sub_add_cancel, pow_succ, pow_mul]
    rw [hE, (Commute.one_right E).add_pow, Finset.sum_range_succ', one_pow, mul_one, pow_zero, one_mul,
      Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
    refine Finset.sum_induction _ (EntIn (maximalIdeal R ^ (N + 1 + 1))) (fun _ _ a b => a.add b)
      (fun i k => by simp) fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [one_pow, mul_one]
    have hEj : EntIn (maximalIdeal R ^ (N + 1)) (E ^ (j + 1)) := ih.pow _ (Nat.succ_pos j)
    by_cases hjp : j + 1 = p
    · rw [hjp, Nat.choose_self, Nat.cast_one, mul_one]
      obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
      have h3 : E ^ p = E ^ r * (E * E) := by rw [hr, pow_add, pow_two]
      rw [h3]
      refine ((ih.mul ih).mul_left (E ^ r)).mono ?_
      rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)
    · have hdvd : p ∣ p.choose (j + 1) := hp.out.dvd_choose_self (Nat.succ_ne_zero j) (by omega)
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, show ((p * c : ℕ) : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) = ((p * c : ℕ) : R) • (1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) by
        rw [Nat.cast_smul_eq_nsmul, nsmul_one], Matrix.mul_smul, mul_one]
      have hm : ((p * c : ℕ) : R) ∈ maximalIdeal R := by
        rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hpm
      refine (hEj.smul hm).mono (le_of_eq ?_)
      rw [← pow_succ']

end Ent

section Pow
variable {R : Type} [CommRing R] {n : ℕ}

theorem EntIn.pow_pow {I : Ideal R} {A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (a : EntIn I A) (j : ℕ) : EntIn (I ^ j) (A ^ j) := by
  induction j with
  | zero => intro i k; simp
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul a

theorem entIn_max_iff [IsLocalRing R] (M : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) : EntIn (maximalIdeal R) (M - 1) ↔ M.map (residue R) = 1 := by
  constructor
  · intro h; ext i k
    have := h i k
    rw [← residue_eq_zero_iff, Matrix.sub_apply, map_sub, Matrix.one_apply] at this
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs at this ⊢ <;> simp_all [sub_eq_zero]
  · intro h i k
    rw [← residue_eq_zero_iff]
    have := congrFun (congrFun h i) k
    rw [Matrix.map_apply] at this
    simp only [Matrix.sub_apply, map_sub, this, Matrix.one_apply]
    split_ifs <;> simp

theorem pow_of {G : Type} [Monoid G] (ρ : G → (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) (H : Submonoid G) (hmul : ∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h)
    (h1 : ρ 1 = 1) {g : G} (hg : g ∈ H) (m : ℕ) : ρ (g ^ m) = ρ g ^ m := by
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [pow_succ, hmul _ (pow_mem hg m) _ hg, ih, pow_succ]

theorem one_of_idem [IsLocalRing R] {A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (hA : A.map (residue R) = 1) (h : A * A = A) : A = 1 := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_det_of_map (c := 1) one_ne_zero (by rw [hA, one_smul]))
  have := congrArg (hu.unit⁻¹.1 * ·) h
  simp only [← mul_assoc, IsUnit.val_inv_mul, one_mul] at this
  exact this

end Pow

section Gal
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem exists_pow_mem_L₀ (D : Setting p) : ∃ m : ℕ, ¬ p ∣ m ∧ ∀ g ∈ D.k, g ^ m ∈ D.L₀ := by
  set H := (D.L₀ : Subgroup (𝔾 p)).subgroupOf (D.k : Subgroup (𝔾 p))
  haveI : H.Normal := ⟨fun x hx g => by
    simp only [H, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hx ⊢
    exact D.galois.conj_mem _ (D.k_le_F g.2) _ hx⟩
  refine ⟨H.index, fun h => D.coprime ?_, fun g hg => ?_⟩
  · rw [← Subgroup.relIndex_mul_relIndex _ _ _ (show (D.L₀ : Subgroup (𝔾 p)) ≤ D.k from D.L₀_le_k)
      (show (D.k : Subgroup (𝔾 p)) ≤ D.F from D.k_le_F)]
    exact dvd_mul_of_dvd_left h _
  · have := Subgroup.pow_index_mem H ⟨g, hg⟩
    simpa [H, Subgroup.mem_subgroupOf] using this

theorem unr_k {O : Type} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) p] {n : ℕ}
    (ρ : 𝔾 p → Matrix (Fin (n + 1)) (Fin (n + 1)) O)
    (hmul : ∀ g ∈ D.k, ∀ h ∈ D.k, ρ (g * h) = ρ g * ρ h) (h1 : ρ 1 = 1)
    (hres : ∀ g ∈ D.k, (ρ g).map (residue O) = 1) {w : Place p} (hw : w ∉ pPlaces p)
    (hK : ∀ g ∈ w.I, g ∈ D.K.G → ρ g = 1) {g : 𝔾 p} (hg : g ∈ w.I) (hgk : g ∈ D.k) : ρ g = 1 := by
  obtain ⟨m, hpm, hm⟩ := exists_pow_mem_L₀ D
  have hgm : g ^ m ∈ D.Γ := D.mem_Γ.2 ⟨hm g hgk, by rw [map_pow, Place.eps_eq_one_of_mem_I hw hg, one_pow]⟩
  have h2 : ρ (g ^ m) = 1 := hK _ (pow_mem hg m) (D.Γ_le_K hgm)
  rw [pow_of ρ (D.k : Subgroup (𝔾 p)).toSubmonoid hmul h1 hgk m] at h2
  exact eq_one_of_pow (hres g hgk) (fun h => hpm ((CharP.cast_eq_zero_iff (ResidueField O) p m).1 h)) h2

theorem y_one_of_tau {n : ℕ} (y : 𝔾 p → Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))
    {u : Place p} (hu : u.IsMoving) (hε : ∀ x ∈ u.I, eps p x = 1) {τ₀ : 𝔾 p} (hτ : τ₀ ∈ u.I)
    (ht : u.tame τ₀ = 1) (hmul : ∀ g ∈ u.I, ∀ h ∈ u.I, y (g * h) = y g * y h) (hy1 : y 1 = 1)
    (hres : ∀ g ∈ u.I, EntIn (Ideal.span {PowerSeries.X}) (y g - 1)) (h1 : y τ₀ = 1)
    {σ : 𝔾 p} (hσ : σ ∈ u.I) : y σ = 1 := by
  rw [← sub_eq_zero]
  ext i k d
  rw [Matrix.zero_apply, map_zero]
  obtain ⟨m, k₀, hk₀, -, e⟩ := G.Can.KuriharaRescaling.isPow_tame hu hτ hσ ht hε d
  rw [e, hmul _ (pow_mem hτ m) _ (pow_mem hk₀ _), pow_of y u.I.toSubmonoid hmul hy1 hτ,
    pow_of y u.I.toSubmonoid hmul hy1 hk₀, h1, one_pow, one_mul]
  set E := y k₀ - 1
  have hE : y k₀ = E + 1 := by simp [E]
  haveI : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PowerSeries (ZMod p))).injective p
  haveI : CharP (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))) p := inferInstance
  rw [hE, add_pow_char_pow_of_commute p d (Commute.one_right E), one_pow, add_sub_cancel_right]
  have h2 := (hres k₀ hk₀).pow_pow (p ^ d) i k
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  exact PowerSeries.X_pow_dvd_iff.1 h2 d (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)

end Gal

section Transport
variable {R : Type} [CommRing R] {n : ℕ}

theorem smul_adj_mul_right (I : Ideal R) (S : Subalgebra R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) {a b : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (ha : a ∈ I • S.toSubmodule)
    (hb : b ∈ S) : a * b ∈ I • S.toSubmodule := by
  refine Submodule.smul_induction_on ha (fun r hr s hs => ?_) (fun x y hx hy => ?_)
  · rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr (S.mul_mem hs hb)
  · rw [add_mul]; exact Submodule.add_mem _ hx hy

theorem smul_adj_mul_left (I : Ideal R) (S : Subalgebra R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) {a b : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (ha : a ∈ I • S.toSubmodule)
    (hb : b ∈ S) : b * a ∈ I • S.toSubmodule := by
  refine Submodule.smul_induction_on ha (fun r hr s hs => ?_) (fun x y hx hy => ?_)
  · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr (S.mul_mem hb hs)
  · rw [mul_add]; exact Submodule.add_mem _ hx hy

theorem one_add_mul (I : Ideal R) (S : Subalgebra R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) {a b : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (ha : a - 1 ∈ I • S.toSubmodule)
    (hb : b - 1 ∈ I • S.toSubmodule) : a * b - 1 ∈ I • S.toSubmodule := by
  have hbS : b - 1 ∈ S := Submodule.smul_le_right hb
  rw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by noncomm_ring]
  exact Submodule.add_mem _ (Submodule.add_mem _ (smul_adj_mul_right I S ha hbS) ha) hb

theorem one_add_pow (I : Ideal R) (S : Subalgebra R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) {a : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (ha : a - 1 ∈ I • S.toSubmodule) (m : ℕ) :
    a ^ m - 1 ∈ I • S.toSubmodule := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact one_add_mul I S ih ha

end Transport

section Chart
variable {p : ℕ} [Fact p.Prime]

theorem chart_transport {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (hp : (p : O) ∈ maximalIdeal O) {n : ℕ} (ρ : 𝔾 p → Matrix (Fin (n + 1)) (Fin (n + 1)) O)
    {u : Place p} (hu : u.IsMoving) (hε : ∀ x ∈ u.I, eps p x = 1) {τ₀ : 𝔾 p} (hτ : τ₀ ∈ u.I)
    (ht : u.tame τ₀ = 1) (hmul : ∀ g ∈ u.D, ∀ h ∈ u.D, ρ (g * h) = ρ g * ρ h) (h1 : ρ 1 = 1)
    (hres : ∀ g ∈ u.D, (ρ g).map (residue O) = 1) (hcomm : ∀ g ∈ u.D, ∀ h ∈ u.D, g * h = h * g)
    {φ₀ : 𝔾 p} (hφ₀ : φ₀ ∈ u.D)
    (comp_eq_chart : ρ τ₀ - 1 ∈ maximalIdeal O • (Algebra.adjoin O {ρ φ₀}).toSubmodule)
    {σ φ : 𝔾 p} (hσ : σ ∈ u.I) (hφ : φ ∈ u.D) (hφφ : φ₀⁻¹ * φ ∈ u.I) :
    ρ σ - 1 ∈ maximalIdeal O • (Algebra.adjoin O {ρ φ}).toSubmodule := by
  set S := Algebra.adjoin O {ρ φ₀}
  set Mo := maximalIdeal O • S.toSubmodule
  have hID : u.I ≤ u.D := u.I_le_D
  have C1 : ∀ σ ∈ u.I, ρ σ - 1 ∈ Mo := by
    intro σ hσ
    refine mem_of_forall_sup Mo _ fun N => ?_
    obtain ⟨m, k₀, hk₀, -, e⟩ := G.Can.KuriharaRescaling.isPow_tame hu hτ hσ ht hε N
    have hm : ρ (τ₀ ^ m) - 1 ∈ Mo := by
      rw [pow_of ρ u.D.toSubmonoid hmul h1 (hID hτ) m]; exact one_add_pow _ S comp_eq_chart m
    have hk : EntIn (maximalIdeal O ^ (N + 1)) (ρ k₀ ^ p ^ N - 1) :=
      entIn_pow_p hp ((entIn_max_iff _).2 (hres k₀ (hID hk₀))) N
    rw [e, hmul _ (pow_mem (hID hτ) m) _ (pow_mem (hID hk₀) _), pow_of ρ u.D.toSubmonoid hmul h1 (hID hk₀)]
    rw [show ρ (τ₀ ^ m) * ρ k₀ ^ p ^ N - 1 = (ρ (τ₀ ^ m) - 1) + ρ (τ₀ ^ m) * (ρ k₀ ^ p ^ N - 1) by noncomm_ring]
    refine Submodule.add_mem_sup hm ?_
    have := (entIn_iff _ _).1 ((hk.mul_left (ρ (τ₀ ^ m))).mono (Ideal.pow_le_pow_right (Nat.le_succ N)))
    exact this
  set σ' := φ₀⁻¹ * φ
  have hφe : φ = φ₀ * σ' := by simp [σ']
  have hU := C1 σ' hφφ
  have hcomm' : ρ φ₀ * ρ σ' = ρ σ' * ρ φ₀ := by
    rw [← hmul _ hφ₀ _ (hID hφφ), ← hmul _ (hID hφφ) _ hφ₀, hcomm _ hφ₀ _ (hID hφφ)]
  have hle : S.toSubmodule ≤ (Algebra.adjoin O {ρ φ}).toSubmodule := by
    refine adjoin_le_of_near (ρ φ₀) (ρ φ) fun i => ?_
    rw [hφe, hmul _ hφ₀ _ (hID hφφ), (Commute.mul_pow hcomm' i),
      show ρ φ₀ ^ i - ρ φ₀ ^ i * ρ σ' ^ i = -(ρ φ₀ ^ i * (ρ σ' ^ i - 1)) by noncomm_ring]
    refine Submodule.neg_mem _ (smul_adj_mul_left _ S (one_add_pow _ S hU i) ?_)
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) i
  exact Submodule.smul_mono le_rfl hle (C1 σ hσ)

end Chart
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
