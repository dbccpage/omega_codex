import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EmbeddingsAndPrimes
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationLFunction
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EulerProductHolomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinFormalism
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.BaseChangeInduction
section
open NumberField IsDedekindDomain Module
open scoped Pointwise Classical
noncomputable section
namespace SolubleTowers.EulerFactorInduction₂
set_option linter.all false

theorem exists_eig {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : End ℂ V) (n : ℕ)
    (hn : n ≠ 0) (hT : T ^ n = 1) : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℂ V) (a : ι → ℂ),
      ∀ i, T (b i) = a i • b i := by
  have hs : T.IsSemisimple := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ n - Polynomial.C 1)
      (Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.2 hn) one_ne_zero).squarefree ?_
    simp [hT]
  let S : Set V := {v | ∃ a : ℂ, T v = a • v}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    rw [← hs.iSup_eigenspace_eq_top]
    refine iSup_le fun μ v hv => Submodule.subset_span ⟨μ, End.mem_eigenspace_iff.1 hv⟩
  obtain ⟨B, hB, hsp, hli⟩ := exists_linearIndependent ℂ S
  let b : Basis B ℂ V := Basis.mk hli (by rw [Subtype.range_coe_subtype]; exact hsp ▸ hS)
  have : Finite B := Module.Finite.finite_basis b
  choose a ha using fun i : B => hB i.2
  exact ⟨B, Fintype.ofFinite _, b, a, fun i => by simpa [b] using ha i⟩

theorem det_exp {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : End ℂ V) (n : ℕ)
    (hn : n ≠ 0) (hT : T ^ n = 1) (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) : ∃ L : ℂ,
      HasSum (fun m : ℕ => LinearMap.trace ℂ V (T ^ m) * x ^ m / m) L ∧
      (LinearMap.det (1 - x • T))⁻¹ = Complex.exp L ∧ ‖L‖ ≤ finrank ℂ V * (3 / 2 * ‖x‖) := by
  obtain ⟨ι, _, b, a, ha⟩ := exists_eig T n hn hT
  have hp : ∀ m i, (T ^ m) (b i) = a i ^ m • b i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', End.mul_apply, ih, map_smul, ha, smul_smul, pow_succ]
  have ha1 : ∀ i, ‖a i‖ = 1 := by
    intro i
    have h := hp n i
    rw [hT, End.one_apply] at h
    have h2 : a i ^ n = 1 := by
      have h3 : (a i ^ n - 1) • b i = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (b.ne_zero i))
    exact Complex.norm_eq_one_of_pow_eq_one h2 hn
  have hd : ∀ (A : End ℂ V) (c : ι → ℂ), (∀ i, A (b i) = c i • b i) →
      LinearMap.toMatrix b b A = Matrix.diagonal c := by
    intro A c h
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_smul, b.repr_self]
    by_cases e : i = j
    · subst e; simp
    · simp [e, Finsupp.single_apply, Ne.symm e]
  have hx' : ∀ i, ‖a i * x‖ ≤ 1 / 2 := fun i => by rw [norm_mul, ha1, one_mul]; exact hx
  refine ⟨∑ i, -Complex.log (1 - a i * x), ?_, ?_, ?_⟩
  · have h := hasSum_sum (s := Finset.univ) fun i _ =>
      Complex.hasSum_taylorSeries_neg_log (z := a i * x) (by linarith [hx' i])
    convert h using 2 with m
    rw [LinearMap.trace_eq_matrix_trace ℂ b, hd _ _ (hp m), Matrix.trace_diagonal, Finset.sum_mul,
      Finset.sum_div]
    simp [mul_pow]
  · rw [← LinearMap.det_toMatrix b, hd _ (fun i => 1 - a i * x), Matrix.det_diagonal, Complex.exp_sum,
      ← Finset.prod_inv_distrib]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.exp_neg, Complex.exp_log]
      intro h
      have h1 : a i * x = 1 := (sub_eq_zero.1 h).symm
      have := hx' i
      rw [h1] at this
      norm_num at this
    · intro i
      simp [ha, sub_smul, smul_smul, mul_comm]
  · refine (norm_sum_le _ _).trans ?_
    rw [finrank_eq_card_basis b]
    refine (Finset.sum_le_card_nsmul _ _ (3 / 2 * ‖x‖) fun i _ => ?_).trans (by simp)
    have := Complex.norm_log_one_add_half_le_self (z := -(a i * x)) (by simpa using hx' i)
    rw [norm_neg (a i * x), norm_mul, ha1, one_mul, ← sub_eq_add_neg] at this
    rwa [norm_neg]

def el {G : Type} [Group G] [Fintype G] (J : Subgroup G) : Finset G := Finset.univ.filter (· ∈ J)

@[simp] theorem mem_subgroupFinset_iff {G : Type} [Group G] [Fintype G] {J : Subgroup G} {g : G} : g ∈ el J ↔ g ∈ J := by
  simp [el]

theorem card_subgroupFinset_ne_zero {G : Type} [Group G] [Fintype G] (J : Subgroup G) : ((el J).card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨1, mem_subgroupFinset_iff.2 J.one_mem⟩).ne'

def tI {G : Type} [Group G] [Fintype G] (c : G → ℂ) (J : Subgroup G) (y : G) : ℂ :=
  ((el J).card : ℂ)⁻¹ * ∑ i ∈ el J, c (y * i)

theorem trace_inv {D V : Type} [Group D] [Fintype D] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ D V) (I : Subgroup D) [I.Normal] (d : D) :
    LinearMap.trace ℂ _ (ρ.toInvariants I d) = tI (fun g => LinearMap.trace ℂ V (ρ g)) I d := by
  let U := Representation.invariants (ρ.comp I.subtype)
  let p : End ℂ V := ((el I).card : ℂ)⁻¹ • ∑ i ∈ el I, ρ i
  have hp : ∀ v, p v ∈ U := by
    intro v j
    change ρ j (p v) = p v
    simp only [p, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
    congr 1
    refine Finset.sum_equiv (Equiv.mulLeft (j : D)) (fun i => ?_) (fun i _ => ?_)
    · simp [I.mul_mem_cancel_left j.2]
    · simp
  have hq : ∀ u : U, p u = u := by
    intro u
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl (g := fun _ => (u : V)) fun i hi => u.2 ⟨i, mem_subgroupFinset_iff.1 hi⟩, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (card_subgroupFinset_ne_zero I), one_smul]
  have h1 : ρ.toInvariants I d = (ρ.toInvariants I d ∘ₗ p.codRestrict U hp) ∘ₗ U.subtype := by
    ext u
    have : p.codRestrict U hp (u : V) = u := Subtype.ext (hq u)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [this]
  have h2 : U.subtype ∘ₗ (ρ.toInvariants I d ∘ₗ p.codRestrict U hp) = ρ d * p := by
    ext v; rfl
  rw [h1, LinearMap.trace_comp_comm', h2]
  simp only [p, tI, mul_smul_comm, Finset.mul_sum, map_smul, map_sum, map_mul, smul_eq_mul]

theorem tI_restrict_subgroup_eq {G : Type} [Group G] [Fintype G] (c : G → ℂ) (D : Subgroup G) (I : Subgroup D) (J : Subgroup G)
    (hJ : J ≤ D) (h : ∀ i : D, (i : G) ∈ J ↔ i ∈ I) (d : D) : tI (fun g : D => c g) I d = tI c J d := by
  have key : ∀ φ : G → ℂ, ∑ i ∈ el I, φ i = ∑ i ∈ el J, φ i := fun φ =>
    Finset.sum_bij (fun i _ => (i : G)) (fun i hi => by simpa [h] using hi)
      (fun a _ b _ e => Subtype.ext e)
      (fun g hg => ⟨⟨g, hJ (mem_subgroupFinset_iff.1 hg)⟩, mem_subgroupFinset_iff.2 ((h _).1 (mem_subgroupFinset_iff.1 hg)), rfl⟩) (fun _ _ => rfl)
  have k1 := key fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at k1
  unfold tI
  rw [k1, ← key fun i => c (d * i)]
  rfl

theorem euler_exp {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [Fintype Gal(L/F)]
    {v : ArtinSatoTate.Pl F} (Φ : ArtinSatoTate.FrobAt L v) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ Gal(L/F) V) (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) : ∃ A : ℂ,
      HasSum (fun m : ℕ => tI (fun g => LinearMap.trace ℂ V (τ g)) (Φ.P.inertia Gal(L/F))
        ((Φ.σ : Gal(L/F)) ^ m) * x ^ m / m) A ∧
      (Φ.eulerR τ x)⁻¹ = Complex.exp A ∧ ‖A‖ ≤ finrank ℂ V * (3 / 2 * ‖x‖) := by
  let D := MulAction.stabilizer Gal(L/F) Φ.P
  let ρ : Representation ℂ D V := τ.comp D.subtype
  obtain ⟨A, h1, h2, h3⟩ := det_exp (ρ.toInvariants (Φ.P.inertia D) Φ.σ) (orderOf Φ.σ)
    (orderOf_pos _).ne' (by rw [← map_pow, pow_orderOf_eq_one, map_one]) x hx
  refine ⟨A, ?_, h2, h3.trans ?_⟩
  · convert h1 using 4 with m
    rw [← map_pow, trace_inv]
    exact (tI_restrict_subgroup_eq (fun g => LinearMap.trace ℂ V (τ g)) D _ _ (Ideal.inertia_le_stabilizer _)
      (fun i => Ideal.coe_mem_inertia) (Φ.σ ^ m)).symm
  · gcongr
    exact Submodule.finrank_le _
end SolubleTowers.EulerFactorInduction₂
end
end
section
open Module
open scoped Pointwise Classical
noncomputable section
namespace SolubleTowers.EulerFactorInduction₂
set_option linter.all false

structure Dat (G H X : Type) [Group G] [Group H] [MulAction G X] where
  ι : H →* G
  inj : Function.Injective ι
  x₀ : X
  rg : ∀ g : G, g • x₀ = x₀ ↔ ∃ h, ι h = g
  s : X → G
  hs : ∀ j, s j • x₀ = j

variable {G H X : Type} [Group G] [Group H] [MulAction G X] (d : Dat G H X)

theorem Dat.fix_iff (y : G) (j k : X) : ((d.s j)⁻¹ * y * d.s k) • d.x₀ = d.x₀ ↔ y • k = j := by
  rw [mul_smul, mul_smul, d.hs, inv_smul_eq_iff, d.hs]

def Dat.c (g : G) (j : X) : H := ((d.rg _).1 ((d.fix_iff g j (g⁻¹ • j)).2 (smul_inv_smul g j))).choose

theorem Dat.hc (g : G) (j : X) : d.ι (d.c g j) = (d.s j)⁻¹ * g * d.s (g⁻¹ • j) :=
  ((d.rg _).1 ((d.fix_iff g j (g⁻¹ • j)).2 (smul_inv_smul g j))).choose_spec

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Dat.ind (τ : Representation ℂ H V) : Representation ℂ G (X → V) where
  toFun g := LinearMap.pi fun j => τ (d.c g j) ∘ₗ LinearMap.proj (g⁻¹ • j)
  map_one' := by
    refine LinearMap.ext fun φ => funext fun j => ?_
    have : d.c 1 j = 1 := d.inj (by simp [d.hc])
    simp [this]
  map_mul' a b := by
    refine LinearMap.ext fun φ => funext fun j => ?_
    have : d.c (a * b) j = d.c a j * d.c b (a⁻¹ • j) := d.inj (by simp [d.hc, mul_smul, mul_assoc])
    simp [this, mul_smul]

theorem Dat.ind_apply (τ : Representation ℂ H V) (g : G) (φ : X → V) (j : X) :
    d.ind τ g φ j = τ (d.c g j) (φ (g⁻¹ • j)) := rfl

theorem Dat.ind_inv (τ : Representation ℂ H V) (h : τ.invariants = ⊥) : (d.ind τ).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => funext fun j => ?_
  refine (Submodule.eq_bot_iff _).1 h (φ j) fun t => ?_
  have h1 := congrFun (hφ (d.s j * d.ι t * (d.s j)⁻¹)) j
  have h2 : (d.s j * d.ι t * (d.s j)⁻¹)⁻¹ • j = j := by
    rw [inv_smul_eq_iff, eq_comm, ← d.fix_iff, d.rg]
    exact ⟨t, by simp [mul_assoc]⟩
  have h3 : d.c (d.s j * d.ι t * (d.s j)⁻¹) j = t := d.inj (by rw [d.hc, h2]; simp [mul_assoc])
  rwa [d.ind_apply, h2, h3] at h1

def Dat.ex (χ : H → ℂ) : G → ℂ := Function.extend d.ι χ 0

theorem Dat.ex_ι (χ : H → ℂ) (h : H) : d.ex χ (d.ι h) = χ h := d.inj.extend_apply _ _ _
theorem Dat.ex_zero (χ : H → ℂ) {g : G} (hg : g • d.x₀ ≠ d.x₀) : d.ex χ g = 0 :=
  Function.extend_apply' _ _ _ fun h => hg ((d.rg g).2 h)

theorem Dat.ex_conj {χ : H → ℂ} (hχ : ∀ a b, χ (a⁻¹ * b * a) = χ b) (h : H) (g : G) :
    d.ex χ ((d.ι h)⁻¹ * g * d.ι h) = d.ex χ g := by
  by_cases hg : g • d.x₀ = d.x₀
  · obtain ⟨t, rfl⟩ := (d.rg g).1 hg
    rw [← map_inv, ← map_mul, ← map_mul, d.ex_ι, d.ex_ι, hχ]
  · rw [d.ex_zero _ hg, d.ex_zero]
    have := (d.rg _).2 ⟨h, rfl⟩
    rwa [Ne, mul_smul, mul_smul, inv_smul_eq_iff, this]

theorem Dat.trace_ind [Fintype X] [FiniteDimensional ℂ V] (τ : Representation ℂ H V) (y : G) :
    LinearMap.trace ℂ _ (d.ind τ y) =
      ∑ j, d.ex (fun h => LinearMap.trace ℂ V (τ h)) ((d.s j)⁻¹ * y * d.s j) := by
  have h1 : d.ind τ y = ∑ j, (d.ind τ y ∘ₗ LinearMap.single ℂ (fun _ : X => V) j) ∘ₗ LinearMap.proj j := by
    refine LinearMap.ext fun φ => ?_
    conv_lhs => rw [← Finset.univ_sum_single φ]
    simp
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.trace_comp_comm']
  by_cases hj : y⁻¹ • j = j
  · have h2 := d.hc y j
    rw [hj] at h2
    rw [← h2, d.ex_ι]
    congr 1
    ext v
    simp [d.ind_apply, hj]
  · rw [d.ex_zero]
    · have : LinearMap.proj j ∘ₗ d.ind τ y ∘ₗ LinearMap.single ℂ (fun _ : X => V) j = 0 := by
        ext v
        simp [d.ind_apply, hj]
      rw [this, map_zero]
    · rw [Ne, d.fix_iff]
      exact fun e => hj (inv_smul_eq_iff.2 e.symm)

variable [Fintype G] [Fintype H] [Fintype X]

theorem sum_shift (J : Subgroup G) (a b : G) (h : ∀ i, i ∈ J ↔ a * i * b ∈ J) (φ : G → ℂ) :
    ∑ i ∈ el J, φ (a * i * b) = ∑ i ∈ el J, φ i :=
  Finset.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight b)) (fun i => by simpa using h i) (fun i _ => rfl)

def IsNormalInSubgroup (D J : Subgroup G) : Prop := ∀ e ∈ D, ∀ i ∈ J, e⁻¹ * i * e ∈ J

theorem IsNormalInSubgroup.iff {D J : Subgroup G} (h : IsNormalInSubgroup D J) {e : G} (he : e ∈ D) (i : G) : i ∈ J ↔ e⁻¹ * i * e ∈ J :=
  ⟨h e he i, fun hi => by simpa [mul_assoc] using h e⁻¹ (D.inv_mem he) _ hi⟩

def Dat.A (χ : H → ℂ) (J : Subgroup G) (y : G) (j : X) : ℂ := ∑ i ∈ el J, d.ex χ ((d.s j)⁻¹ * (y * i) * d.s j)

theorem Dat.A_inv {χ : H → ℂ} (hχ : ∀ a b, χ (a⁻¹ * b * a) = χ b) {D J : Subgroup G} (hN : IsNormalInSubgroup D J) (hJ : J ≤ D)
    {σ : G} (hσ : σ ∈ D) (m n : ℕ) {u : G} (hu : u ∈ J) (j : X) :
    d.A χ J (σ ^ m) ((σ ^ n * u) • j) = d.A χ J (σ ^ m) j := by
  set e := σ ^ n * u with he
  have heD : e ∈ D := D.mul_mem (D.pow_mem hσ n) (hJ hu)
  obtain ⟨h, hh⟩ := (d.rg _).1 ((d.fix_iff e⁻¹ j (e • j)).2 (inv_smul_smul e j))
  have hs : d.s (e • j) = e * d.s j * d.ι h := by rw [hh]; simp [mul_assoc]
  have hw : (σ ^ m)⁻¹ * e⁻¹ * σ ^ m * e ∈ J := by
    have : (σ ^ m)⁻¹ * e⁻¹ * σ ^ m * e = (σ ^ m)⁻¹ * u⁻¹ * σ ^ m * u := by
      rw [he]; group
    rw [this]
    exact J.mul_mem (hN _ (D.pow_mem hσ m) _ (J.inv_mem hu)) hu
  unfold Dat.A
  rw [← sum_shift J ((σ ^ m)⁻¹ * e⁻¹ * σ ^ m) e (fun i => ?_)
    (fun i => d.ex χ ((d.s j)⁻¹ * (σ ^ m * i) * d.s j))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs, ← d.ex_conj hχ h ((d.s j)⁻¹ * (σ ^ m * ((σ ^ m)⁻¹ * e⁻¹ * σ ^ m * i * e)) * d.s j)]
    congr 1
    group
  · rw [hN.iff heD i, ← J.mul_mem_cancel_left hw]
    congr! 1
    group

theorem pow_form {D J : Subgroup G} (hN : IsNormalInSubgroup D J) {y : G} (hy : y ∈ D) {u : G} (hu : u ∈ J) (k : ℕ) :
    ∃ u' ∈ J, (y * u) ^ k = y ^ k * u' := by
  induction k with
  | zero => exact ⟨1, J.one_mem, by simp⟩
  | succ k ih =>
    obtain ⟨u', h1, h2⟩ := ih
    exact ⟨y⁻¹ * u' * y * u, J.mul_mem (hN y hy _ h1) hu, by rw [pow_succ, h2, pow_succ]; group⟩

theorem Dat.A_eq (χ : H → ℂ) {D J : Subgroup G} (hN : IsNormalInSubgroup D J) {y : G} (hy : y ∈ D) (j : X) (J' : Subgroup H)
    (hJ' : ∀ t, t ∈ J' ↔ d.s j * d.ι t * (d.s j)⁻¹ ∈ J) (h : H) {u : G} (hu : u ∈ J)
    (hh : d.s j * d.ι h * (d.s j)⁻¹ = y * u) (k : ℕ) :
    d.A χ J (y ^ k) j = ∑ t ∈ el J', χ (h ^ k * t) := by
  obtain ⟨u', h1, h2⟩ := pow_form hN hy hu k
  rw [← hh, conj_pow, ← map_pow] at h2
  unfold Dat.A
  rw [← sum_shift J u' 1 (fun i => by simp [J.mul_mem_cancel_left h1])
    (fun i => d.ex χ ((d.s j)⁻¹ * (y ^ k * i) * d.s j))]
  have h3 : ∀ i, (d.s j)⁻¹ * (y ^ k * (u' * i * 1)) * d.s j = d.ι (h ^ k) * ((d.s j)⁻¹ * i * d.s j) := by
    intro i
    rw [mul_one, ← mul_assoc (y ^ k), ← h2]; group
  simp only [h3]
  symm
  refine Finset.sum_of_injOn (fun t => d.s j * d.ι t * (d.s j)⁻¹) ?_ ?_ ?_ ?_
  · intro a _ b _ e
    exact d.inj (by simpa using e)
  · intro t ht
    simpa [hJ'] using ht
  · intro i hi hn
    refine d.ex_zero _ fun e => hn ?_
    obtain ⟨t, ht⟩ := (d.rg _).1 e
    have h4 : d.s j * d.ι ((h ^ k)⁻¹ * t) * (d.s j)⁻¹ = i := by
      rw [map_mul, map_inv, ht]; group
    exact ⟨_, by simpa [hJ', ← h4] using hi, h4⟩
  · intro t _
    rw [← d.ex_ι χ, map_mul]
    congr 1
    group

theorem Dat.count {D J : Subgroup G} (hN : IsNormalInSubgroup D J) {σ : G} (hσ : σ ∈ D) (j : X) (J' : Subgroup H)
    (hJ' : ∀ t, t ∈ J' ↔ d.s j * d.ι t * (d.s j)⁻¹ ∈ J) (O : Finset X)
    (hO : ∀ k, k ∈ O ↔ ∃ (m : ℕ) (i : G), i ∈ J ∧ k = (σ ^ m * i) • j) (f : ℕ) (hf0 : 0 < f)
    (hf : ∀ m : ℕ, (∃ i ∈ J, (σ ^ m * i) • j = j) ↔ f ∣ m) :
    f * (el J).card = O.card * (el J').card := by
  have aux : ∀ (n n' : ℕ) (i i' : G), i ∈ J → i' ∈ J → n' ≤ n → n < f →
      (σ ^ n * i) • j = (σ ^ n' * i') • j → n = n' := by
    intro n n' i i' hi hi' hle hlt e
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : f ∣ r := by
      refine (hf r).1 ⟨(σ ^ r)⁻¹ * i'⁻¹ * σ ^ r * i, J.mul_mem (hN _ (D.pow_mem hσ r) _ (J.inv_mem hi')) hi, ?_⟩
      have : σ ^ r * ((σ ^ r)⁻¹ * i'⁻¹ * σ ^ r * i) = (σ ^ n' * i')⁻¹ * (σ ^ (n' + r) * i) := by group
      rw [this, mul_smul, e, inv_smul_smul]
    have := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.range f ×ˢ el J) (t := O)
    (f := fun p => (σ ^ p.1 * p.2) • j) (fun p hp => by
      have := Finset.mem_product.1 hp
      exact (hO _).2 ⟨p.1, p.2, mem_subgroupFinset_iff.1 this.2, rfl⟩)
  rw [Finset.card_product, Finset.card_range] at h
  rw [h]
  refine Finset.sum_const_nat fun k hk => ?_
  obtain ⟨m, i, hi, rfl⟩ := (hO k).1 hk
  obtain ⟨u, hu, hu'⟩ := (hf (f * (m / f))).2 (dvd_mul_right _ _)
  set y := σ ^ (f * (m / f)) with hy
  have hi0 : y * (i * u⁻¹) * y⁻¹ ∈ J := by
    simpa using hN y⁻¹ (D.inv_mem (D.pow_mem hσ _)) _ (J.mul_mem hi (J.inv_mem hu))
  set i0 := y * (i * u⁻¹) * y⁻¹ with hi0'
  have e0 : (σ ^ m * i) • j = (σ ^ (m % f) * i0) • j := by
    conv_rhs => rw [← hu', ← mul_smul]
    congr 1
    conv_lhs => rw [← Nat.mod_add_div m f, pow_add, ← hy]
    rw [hi0']; group
  rw [e0]
  symm
  refine Finset.card_bij (fun t _ => (m % f, i0 * (d.s j * d.ι t * (d.s j)⁻¹))) ?_ ?_ ?_
  · intro t ht
    have h1 : (d.s j * d.ι t * (d.s j)⁻¹) • j = j := by
      rw [← d.fix_iff, d.rg]; exact ⟨t, by group⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hf0),
      mem_subgroupFinset_iff.2 (J.mul_mem hi0 ((hJ' t).1 (mem_subgroupFinset_iff.1 ht)))⟩, ?_⟩
    simp only []
    rw [← mul_assoc, mul_smul _ _ j, h1]
  · intro a _ b _ e
    exact d.inj (by simpa using e)
  · rintro ⟨n, i1⟩ hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨hn0, hi10⟩ := Finset.mem_product.1 hp1
    have hn : n < f := Finset.mem_range.1 hn0
    have hi1 : i1 ∈ J := mem_subgroupFinset_iff.1 hi10
    clear hn0 hi10
    simp only [] at hp2
    have hnn : n = m % f := by
      rcases le_total (m % f) n with h' | h'
      · exact aux _ _ _ _ hi1 hi0 h' hn hp2
      · exact (aux _ _ _ _ hi0 hi1 h' (Nat.mod_lt _ hf0) hp2.symm).symm
    subst hnn
    have h1 : (i0⁻¹ * i1) • j = j := by
      rw [mul_smul, mul_smul, smul_left_cancel_iff] at hp2
      rw [mul_smul, hp2, inv_smul_smul]
    obtain ⟨t, ht⟩ := (d.rg _).1 ((d.fix_iff _ j j).2 h1)
    have h2 : d.s j * d.ι t * (d.s j)⁻¹ = i0⁻¹ * i1 := by rw [ht]; group
    exact ⟨t, mem_subgroupFinset_iff.2 ((hJ' t).2 (h2 ▸ J.mul_mem (J.inv_mem hi0) hi1)), by simp [h2]⟩
end SolubleTowers.EulerFactorInduction₂
end
end
section
open NumberField IsDedekindDomain Module ArtinSatoTate
open scoped Pointwise Classical
noncomputable section
namespace SolubleTowers.EulerFactorInduction₂
set_option linter.all false

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] [IsGalois F M]

def x0 : K →ₐ[F] M := IsScalarTower.toAlgHom F K M

variable (F K M) in
def dat : Dat Gal(M/F) Gal(M/K) (K →ₐ[F] M) where
  ι := AlgEquiv.restrictScalarsHom F
  inj := AlgEquiv.restrictScalars_injective F
  x₀ := x0
  rg g := ⟨fun hg => ⟨{ g.toRingEquiv with commutes' := fun a => DFunLike.congr_fun hg a },
      AlgEquiv.ext fun _ => rfl⟩,
    by rintro ⟨h, rfl⟩; exact AlgHom.ext fun a => h.commutes a⟩
  s j := (EmbeddingsAndPrimes.exists_smul_emb x0 j).choose
  hs j := (EmbeddingsAndPrimes.exists_smul_emb x0 j).choose_spec.symm

theorem smul_eq_inclusion_smul (t : Gal(M/K)) (x : 𝓞 M) : t • x = (dat F K M).ι t • x := rfl

theorem smul_id (t : Gal(M/K)) (I : Ideal (𝓞 M)) : t • I = (dat F K M).ι t • I := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

theorem conj_frobenius_eq_pow_mul_inertia (hp : ProfiniteHilbertTheory) {v : Pl F} (Φ : FrobAt M v) (g : Gal(M/F)) (w : Pl K)
    (hw : pb (g • (x0 : K →ₐ[F] M)) Φ.P = w.asIdeal) (f : ℕ)
    (hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f) :
    ∃ Ψ : FrobAt M w, (∀ t : Gal(M/K), t ∈ Ψ.P.inertia Gal(M/K) ↔
        g * (dat F K M).ι t * g⁻¹ ∈ Φ.P.inertia Gal(M/F)) ∧
      ∃ u ∈ Φ.P.inertia Gal(M/F), g * (dat F K M).ι Ψ.σ * g⁻¹ = (Φ.σ : Gal(M/F)) ^ f * u := by
  obtain ⟨u, hu, hfix⟩ := ((permAr hp F K M v Φ).2.2.2 (g • x0) f (hw ▸ hN) f).2 dvd_rfl
  have hy : (g⁻¹ * ((Φ.σ : Gal(M/F)) ^ f * u) * g) • (x0 : K →ₐ[F] M) = x0 := by
    rw [mul_smul, mul_smul, hfix, inv_smul_smul]
  obtain ⟨h, hh⟩ := ((dat F K M).rg _).1 hy
  have memQ : ∀ y, y ∈ g⁻¹ • Φ.P ↔ g • y ∈ Φ.P := fun y => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  have hst : (Φ.σ : Gal(M/F)) ^ f * u ∈ MulAction.stabilizer Gal(M/F) Φ.P :=
    mul_mem (EmbeddingsAndPrimes.pow_mem_stab Φ f) (Ideal.inertia_le_stabilizer _ hu)
  haveI := Φ.prime
  let Ψ : FrobAt M w :=
    { P := g⁻¹ • Φ.P
      prime := by rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isPrime _ _
      lies := ⟨by
        rw [← hw, EmbeddingsAndPrimes.pullbackIdeal_smul_embedding]
        ext a
        exact Iff.rfl⟩
      σ := ⟨h, by
        rw [MulAction.mem_stabilizer_iff, smul_id (F := F), hh, mul_smul, mul_smul, smul_inv_smul,
          MulAction.mem_stabilizer_iff.1 hst]⟩
      frob := fun x => by
        rw [memQ, smul_sub, smul_pow', smul_eq_inclusion_smul (F := F)]
        change g • (((dat F K M).ι h) • x) - (g • x) ^ _ ∈ Φ.P
        rw [hh, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul, mul_smul, hN]
        apply Ideal.Quotient.eq.1
        rw [EmbeddingsAndPrimes.frob_pow_mk, map_pow, Ideal.Quotient.eq.2 (hu (g • x))] }
  refine ⟨Ψ, fun t => ⟨fun ht z => ?_, fun ht x => ?_⟩, u, hu, ?_⟩
  · have e : (g * (dat F K M).ι t * g⁻¹) • z - z = g • (t • (g⁻¹ • z) - g⁻¹ • z) := by
      rw [smul_sub, smul_inv_smul, mul_smul, mul_smul]; rfl
    rw [e]
    exact (memQ _).1 (ht _)
  · apply (memQ _).2
    have e : g • (t • x - x) = (g * (dat F K M).ι t * g⁻¹) • (g • x) - g • x := by
      rw [smul_sub, mul_smul, mul_smul, inv_smul_smul]; rfl
    rw [e]
    exact ht _
  · change g * (dat F K M).ι h * g⁻¹ = _
    rw [hh]; group
end SolubleTowers.EulerFactorInduction₂
end
end
section
open NumberField IsDedekindDomain Module ArtinSatoTate
open scoped Pointwise Classical
noncomputable section
namespace SolubleTowers.EulerFactorInduction₂
set_option linter.all false

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] [IsGalois F M]

theorem loc (hp : ProfiniteHilbertTheory) [Fintype Gal(M/F)] [Fintype Gal(M/K)] [Fintype (K →ₐ[F] M)] {v : Pl F}
    (Φ : FrobAt M v) (Ψ : ∀ w : Pl K, FrobAt M w) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(M/K) V) (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) :
    ∃ (_ : Fintype {w : Pl K // Pl.dn w = v}) (f : {w : Pl K // Pl.dn w = v} → ℕ),
      (∀ w, Ideal.absNorm w.1.asIdeal = Ideal.absNorm v.asIdeal ^ f w) ∧
      (Φ.eulerR ((dat F K M).ind τ) x)⁻¹ = ∏ w, ((Ψ w.1).eulerR τ (x ^ f w))⁻¹ := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  have hN : IsNormalInSubgroup (MulAction.stabilizer Gal(M/F) Φ.P) (Φ.P.inertia Gal(M/F)) := fun e he i hi y =>
    FrobeniusIndependence.conj_inert (MulAction.mem_stabilizer_iff.1 he).symm (fun z => hi z) y
  have hJD : Φ.P.inertia Gal(M/F) ≤ MulAction.stabilizer Gal(M/F) Φ.P := Ideal.inertia_le_stabilizer _
  have hσ : (Φ.σ : Gal(M/F)) ∈ MulAction.stabilizer Gal(M/F) Φ.P := Φ.σ.2
  have hχ : ∀ a b : Gal(M/K), LinearMap.trace ℂ V (τ (a⁻¹ * b * a)) = LinearMap.trace ℂ V (τ b) := by
    intro a b
    rw [map_mul τ, map_mul τ, LinearMap.trace_mul_comm ℂ (τ a⁻¹ * τ b) (τ a), ← mul_assoc, ← map_mul τ,
      mul_inv_cancel, map_one, one_mul]
  obtain ⟨a1, a2, a3, a4⟩ := permAr hp F K M v Φ
  choose w₀ hw₀ using a2
  have hmem : ∀ j, Pl.dn (F := F) (w₀ j) = v := fun j => (Pl.dn_eq _ _).2 ((a1 _).2 ⟨j, hw₀ j⟩)
  let π : (K →ₐ[F] M) → {w : Pl K // Pl.dn w = v} := fun j => ⟨w₀ j, hmem j⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨w, hw⟩
    obtain ⟨j, hj⟩ := (a1 w).1 ((Pl.dn_eq _ _).1 hw)
    exact ⟨j, Subtype.ext (HeightOneSpectrum.ext ((hw₀ j).symm.trans hj))⟩
  have hπ : ∀ x y, π x = π y ↔ pb x Φ.P = pb y Φ.P := by
    intro x y
    rw [hw₀ x, hw₀ y]
    exact ⟨fun h => congrArg (fun u => u.1.asIdeal) h, fun h => Subtype.ext (HeightOneSpectrum.ext h)⟩
  haveI : Finite {w : Pl K // Pl.dn w = v} := Finite.of_surjective π hsurj
  letI : Fintype {w : Pl K // Pl.dn w = v} := Fintype.ofFinite _
  choose jw hjw using hsurj
  have hpb : ∀ w, pb (jw w) Φ.P = w.1.asIdeal := fun w =>
    (hw₀ _).trans (congrArg (fun u => u.1.asIdeal) (hjw w))
  choose f hf using fun w : {w : Pl K // Pl.dn w = v} => Pl.norm_pow w.1 v ((Pl.dn_eq _ _).1 w.2)
  have hf0 : ∀ w, 0 < f w := by
    intro w
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := EmbeddingsAndPrimes.two_le w.1
    rw [hf w, h0, pow_zero] at this
    omega
  choose Ψ' hΨ1 u hu hΨ2 using fun w => conj_frobenius_eq_pow_mul_inertia hp Φ ((dat F K M).s (jw w)) w.1
    (by have := (dat F K M).hs (jw w); change _ • (x0 : K →ₐ[F] M) = _ at this; rw [this]; exact hpb w)
    (f w) (hf w)
  obtain ⟨AW, hAW, eW, -⟩ := euler_exp Φ ((dat F K M).ind τ) x hx
  have hxf : ∀ w, ‖x ^ f w‖ ≤ 1 / 2 := fun w => by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (by linarith) (hf0 w).ne').trans hx
  choose Aw hAw ew _hb using fun w => euler_exp (Ψ' w) τ (x ^ f w) (hxf w)
  have key : ∀ m : ℕ, tI (fun g => LinearMap.trace ℂ _ ((dat F K M).ind τ g)) (Φ.P.inertia Gal(M/F))
      ((Φ.σ : Gal(M/F)) ^ m) * x ^ m / m = ∑ w, (if f w ∣ m then
        tI (fun h => LinearMap.trace ℂ V (τ h)) ((Ψ' w).P.inertia Gal(M/K))
          (((Ψ' w).σ : Gal(M/K)) ^ (m / f w)) * (x ^ f w) ^ (m / f w) / ↑(m / f w) else 0) := by
    intro m
    have h1 : tI (fun g => LinearMap.trace ℂ _ ((dat F K M).ind τ g)) (Φ.P.inertia Gal(M/F))
        ((Φ.σ : Gal(M/F)) ^ m) = ((el (Φ.P.inertia Gal(M/F))).card : ℂ)⁻¹ *
        ∑ j, (dat F K M).A (fun h => LinearMap.trace ℂ V (τ h)) (Φ.P.inertia Gal(M/F)) ((Φ.σ : Gal(M/F)) ^ m) j := by
      simp only [tI, Dat.A, Dat.trace_ind]
      rw [Finset.sum_comm]
    rw [h1, ← Finset.sum_fiberwise Finset.univ π, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hO : ∀ k, k ∈ Finset.univ.filter (fun j => π j = w) ↔ ∃ (n : ℕ) (i : Gal(M/F)),
        i ∈ Φ.P.inertia Gal(M/F) ∧ k = ((Φ.σ : Gal(M/F)) ^ n * i) • jw w := by
      intro k
      have e : π k = w ↔ pb (jw w) Φ.P = pb k Φ.P := by rw [← hπ, hjw w, eq_comm]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e, a3]
    have hc : ∀ k ∈ Finset.univ.filter (fun j => π j = w),
        (dat F K M).A (fun h => LinearMap.trace ℂ V (τ h)) (Φ.P.inertia Gal(M/F)) ((Φ.σ : Gal(M/F)) ^ m) k =
        (dat F K M).A (fun h => LinearMap.trace ℂ V (τ h)) (Φ.P.inertia Gal(M/F)) ((Φ.σ : Gal(M/F)) ^ m) (jw w) := by
      intro k hk
      obtain ⟨n, i, hi, rfl⟩ := (hO k).1 hk
      exact (dat F K M).A_inv hχ hN hJD hσ m n hi _
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hcount := (dat F K M).count hN hσ (jw w) _ (hΨ1 w) _ hO (f w) (hf0 w)
      (fun m => a4 (jw w) (f w) (by rw [hpb]; exact hf w) m)
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ (hf0 w), pow_mul, pow_mul,
        (dat F K M).A_eq _ hN (Subgroup.pow_mem _ hσ (f w)) (jw w) _ (hΨ1 w) _ (hu w) (hΨ2 w) k]
      unfold tI
      have hJ := card_subgroupFinset_ne_zero (Φ.P.inertia Gal(M/F))
      have hJ' := card_subgroupFinset_ne_zero ((Ψ' w).P.inertia Gal(M/K))
      have e : ((Finset.univ.filter (fun j => π j = w)).card : ℂ) =
          f w * (el (Φ.P.inertia Gal(M/F))).card / (el ((Ψ' w).P.inertia Gal(M/K))).card := by
        rw [eq_div_iff hJ']
        exact_mod_cast hcount.symm
      rw [e]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      have hfc : (f w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hf0 w).ne'
      have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      push_cast
      field_simp
    · have h0 : (dat F K M).A (fun h => LinearMap.trace ℂ V (τ h)) (Φ.P.inertia Gal(M/F))
          ((Φ.σ : Gal(M/F)) ^ m) (jw w) = 0 := by
        refine Finset.sum_eq_zero fun i hi => (dat F K M).ex_zero _ ?_
        rw [Ne, Dat.fix_iff]
        exact fun e => hdvd ((a4 (jw w) (f w) (by rw [hpb]; exact hf w) m).1 ⟨i, mem_subgroupFinset_iff.1 hi, e⟩)
      rw [h0]
      simp
  have hsum : HasSum (fun m : ℕ => ∑ w, (if f w ∣ m then
        tI (fun h => LinearMap.trace ℂ V (τ h)) ((Ψ' w).P.inertia Gal(M/K))
          (((Ψ' w).σ : Gal(M/K)) ^ (m / f w)) * (x ^ f w) ^ (m / f w) / ↑(m / f w) else 0)) (∑ w, Aw w) := by
    refine hasSum_sum fun w _ => ?_
    rw [← (Function.Injective.hasSum_iff (g := fun k : ℕ => f w * k) (mul_right_injective₀ (hf0 w).ne') ?_)]
    · convert hAw w using 1
      funext k
      simp [Nat.mul_div_cancel_left _ (hf0 w)]
    · intro m hm
      rw [if_neg]
      rintro ⟨k, rfl⟩
      exact hm ⟨k, rfl⟩
  have hA : AW = ∑ w, Aw w := hAW.unique (by convert hsum using 1; funext m; exact key m)
  refine ⟨inferInstance, f, hf, ?_⟩
  rw [eW, hA, Complex.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← ew, indep hp K M V τ w.1 (Ψ' w) (Ψ w.1)]
end SolubleTowers.EulerFactorInduction₂
end
end
section
open NumberField IsDedekindDomain Module
open scoped Pointwise Classical
noncomputable section
namespace SolubleTowers
namespace EulerFactorInduction₂
set_option linter.all false

theorem half {n : ℕ} (hn : 2 ≤ n) {s : ℂ} (hs : 1 < s.re) : ‖(n : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have h1 : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
  rw [Real.rpow_neg_one] at h1
  refine h1.trans ?_
  rw [one_div]
  exact inv_anti₀ two_pos (by exact_mod_cast hn)

end EulerFactorInduction₂

theorem indL : ArtinLFunctionInduction := by
  intro F K M _ _ _ _ _ _ _ _ _ _ _ V _ _ _ τ
  haveI : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  haveI : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  letI : Fintype Gal(M/F) := Fintype.ofFinite _
  letI : Fintype Gal(M/K) := Fintype.ofFinite _
  haveI : Finite (K →ₐ[F] M) := ArtinSatoTate.Pl.fin_emb
  letI : Fintype (K →ₐ[F] M) := Fintype.ofFinite _
  refine ⟨(K →ₐ[F] M) → V, inferInstance, inferInstance, inferInstance, (EulerFactorInduction₂.dat F K M).ind τ,
    (EulerFactorInduction₂.dat F K M).ind_inv τ, ?_⟩
  intro Λ hΛ Ψ s hs
  let Φ : ∀ v : ArtinSatoTate.Pl F, ArtinSatoTate.FrobAt M v := fun v => Classical.choice (ArtinSatoTate.sanFrob F M v)
  choose ft f hf hloc using fun v => EulerFactorInduction₂.loc ArtinSatoTate.profiniteHilbertTheory_holds (Φ v) Ψ τ _ (EulerFactorInduction₂.half (ArtinSatoTate.EmbeddingsAndPrimes.two_le v) hs)
  choose A hA eA bA using fun w : ArtinSatoTate.Pl K => EulerFactorInduction₂.euler_exp (Ψ w) τ _ (EulerFactorInduction₂.half (ArtinSatoTate.EmbeddingsAndPrimes.two_le w) hs)
  have hsA : Summable A := by
    refine Summable.of_norm_bounded (ArtinSatoTate.EulerProductHolomorphy.summable_u (F := K) hs (finrank ℂ V * (3 / 2)))
      fun w => (bA w).trans (le_of_eq ?_)
    rw [Complex.norm_natCast_cpow_of_pos (by have := ArtinSatoTate.EmbeddingsAndPrimes.two_le w; omega), Complex.neg_re]
    ring
  have hsig : HasSum (fun p : (Σ v : ArtinSatoTate.Pl F, {w : ArtinSatoTate.Pl K // ArtinSatoTate.Pl.dn w = v}) => A p.2.1) (∑' w, A w) :=
    (Equiv.sigmaFiberEquiv (ArtinSatoTate.Pl.dn (F := F) (K := K))).hasSum_iff.2 hsA.hasSum
  have hv : HasSum (fun v : ArtinSatoTate.Pl F => ∑' c : {w : ArtinSatoTate.Pl K // ArtinSatoTate.Pl.dn w = v}, A c.1) (∑' w, A w) :=
    hsig.sigma fun v => by
      let _ := ft v
      rw [tsum_fintype]
      exact hasSum_fintype _
  have hL : Λ s = Complex.exp (∑' w, A w) := by
    refine (hΛ Φ s hs).unique ?_
    convert hv.cexp using 1
    funext v
    simp only [Function.comp]
    let _ := ft v
    rw [tsum_fintype, hloc v, Complex.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← eA, hf v w, ArtinSatoTate.Pl.pow_cpow]
  rw [hL]
  convert hsA.hasSum.cexp using 1
  funext w
  exact eA w

end SolubleTowers
end
end
section
namespace SolubleTowers
theorem artinIn : ArtinInside := artinInside (noInvR radical') indL
theorem dedekindIn : DedekindInside := dedekindInside (noInvR radical') indL
theorem main : BaseChange ∧ Towers ∧ Radical ∧ ArtinInside ∧ DedekindInside := ⟨baseChange, towers, radical', artinIn, dedekindIn⟩
end SolubleTowers
end
