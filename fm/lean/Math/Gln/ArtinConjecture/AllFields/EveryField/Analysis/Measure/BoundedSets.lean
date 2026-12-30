import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.SmallLattice
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.UltrametricEstimates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N h h' : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {X Y ι V V' A : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [NormedAddCommGroup V'] [NormedSpace ℂ_[p] V'] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] {c c' : ℝ} {s : Bool}

section
variable {𝔅 𝔅' : Set (X → ℂ_[p])} {f g : X → V}

theorem BoundedFunctionSets.intro (h : ∀ (S : Finset X) (a : X → ℂ_[p]) (r : ℝ), 0 ≤ r → (∀ g ∈ 𝔅, ‖∑ x ∈ S, a x * g x‖ ≤ r) → ‖∑ x ∈ S, a x • f x‖ ≤ c * r) : Under 𝔅 c f :=
  fun d => h d.support d
theorem BoundedFunctionSets.elim (h : Under 𝔅 c f) (S : Finset ι) (a : ι → ℂ_[p]) (x : ι → X) {r : ℝ} (r0 : 0 ≤ r) :
    (∀ g ∈ 𝔅, ‖∑ i ∈ S, a i * g (x i)‖ ≤ r) → ‖∑ i ∈ S, a i • f (x i)‖ ≤ c * r := by
  simpa only [map_sum, Finsupp.linearCombination_single, smul_eq_mul] using h (∑ i ∈ S, .single (x i) (a i)) r r0
theorem BoundedFunctionSets.of_eq (h : Under 𝔅 c f) (e : ∀ x, f x = g x) : Under 𝔅 c g := funext e ▸ h
theorem BoundedFunctionSets.zero (h : 0 ≤ c) : Under 𝔅 c (0 : X → V) := BoundedFunctionSets.intro fun S a r r0 _ => by simpa using mul_nonneg h r0
theorem BoundedFunctionSets.smul_comp {𝔅' : Set (Y → ℂ_[p])} (h : Under 𝔅 c f) (u : Y → ℂ_[p]) (π : Y → X) (h0 : 0 ≤ c') (k : ∀ g ∈ 𝔅, Under 𝔅' c' fun y => u y * g (π y)) :
    Under 𝔅' (c * c') fun y => u y • f (π y) := BoundedFunctionSets.intro fun S a r r0 le => by
  simp only [smul_smul, mul_assoc]
  exact BoundedFunctionSets.elim h S _ π (by positivity) fun g m => by simpa only [mul_assoc, smul_eq_mul] using BoundedFunctionSets.elim (k g m) S a (·) r0 le
theorem BoundedFunctionSets.const_smul (h : Under 𝔅 c f) (t : ℂ_[p]) : Under 𝔅 (‖t‖ * c) (t • f) := BoundedFunctionSets.intro fun S a r r0 le => by
  simp only [Pi.smul_apply, smul_comm (a _) t, ← Finset.smul_sum]
  grw [norm_smul, BoundedFunctionSets.elim h S a (·) r0 le, mul_assoc]
theorem BoundedFunctionSets.smul_const {u : X → ℂ_[p]} (h : Under 𝔅 1 u) (v : V) : Under 𝔅 ‖v‖ (u · • v) := BoundedFunctionSets.intro fun S a r r0 le => by
  simp only [← smul_assoc, ← Finset.sum_smul]
  grw [norm_smul, BoundedFunctionSets.elim h S a (·) r0 le, one_mul, mul_comm]
theorem BoundedFunctionSets.fibres [IsUltrametricDist V] (π : X → Y) (c0 : 0 ≤ c) (h : ∀ a, f a ≠ 0 → Under 𝔅 c ({x | π x = π a}.indicator f)) : Under 𝔅 c f := BoundedFunctionSets.intro fun S a r r0 le => by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem π]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun y _ => ?_
  by_cases! z : ∀ x, π x = y → f x = 0
  · rw [Finset.sum_eq_zero fun x m => by rw [z x (Finset.mem_filter.1 m).2, smul_zero], norm_zero]; positivity
  obtain ⟨x, rfl, ne⟩ := z
  simpa [Set.indicator_apply, Finset.sum_filter] using BoundedFunctionSets.elim (h x ne) S a (·) r0 le

variable (p) in
theorem BoundedFunctionSets.one_lt : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
variable (p) in
theorem BoundedFunctionSets.le_pow (M : ℝ) : ∀ᶠ h : ℕ in atTop, M ≤ (p : ℝ) ^ h := (tendsto_pow_atTop_atTop_of_one_lt (BoundedFunctionSets.one_lt p)).eventually_ge_atTop M
variable (p) in
theorem BoundedFunctionSets.pow_lt {ε : ℝ} (e : 0 < ε) : ∀ᶠ h : ℕ in atTop, (p : ℝ)⁻¹ ^ h < ε :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Pow.inv_p_lt p)).eventually_lt_const e
theorem BoundedFunctionSets.norm_pow_mul {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] {z : C} (k : ‖z‖ ≤ (p : ℝ) ^ h) : ‖(p : C) ^ h * z‖ ≤ 1 := by
  rw [norm_mul, norm_pow, LocalModelProperties.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ k (by positivity)

theorem BoundedFunctionSets.of_field [IsUltrametricDist V] (L : PField p) [FiniteDimensional ℚ_[p] L] (c0 : 0 ≤ c) (rat : ∀ g ∈ 𝔅, ∀ x, ∃ a : L, algebraMap _ _ a = g x)
    (h : ∀ (S : Finset X) (a : X → L) (r : ℝ), 0 ≤ r → (∀ g ∈ 𝔅, ‖∑ x ∈ S, algebraMap _ ℂ_[p] (a x) * g x‖ ≤ r) → ‖∑ x ∈ S, algebraMap _ ℂ_[p] (a x) • f x‖ ≤ c * r) :
    Under 𝔅 c f := BoundedFunctionSets.intro fun S a r r0 le => by
  have up (a : L) : ‖algebraMap _ ℂ_[p] a‖ = ‖a‖ := WeightCharacter.norm_up a.1
  have := FiniteDimensional.complete ℚ_[p] L
  let _ : NormedSpace L ℂ_[p] := ⟨fun a b => by rw [Algebra.smul_def, norm_mul, up]⟩
  let _ : NontriviallyNormedField L := ⟨(p : L)⁻¹, by rw [norm_inv, LocalModelProperties.norm_p, inv_inv]; exact BoundedFunctionSets.one_lt p⟩
  have sm (a : L) (z : ℂ_[p]) : a • z = z * algebraMap _ _ a := (Algebra.smul_def a z).trans (mul_comm _ _)
  refine BoundedFunctionSets.tensor (L := L) {g | (fun x => algebraMap _ _ (g x)) ∈ 𝔅} (fun x => .mk' (fun z : ℂ_[p] => z • f x) fun _ _ => add_smul ..) c0
    (fun e a r r0 le => ?_) a r0 fun g m => by simpa only [sm] using le _ m
  simp only [AddMonoidHom.mk'_apply, sm, mul_smul, ← Finset.smul_sum, norm_smul]
  refine mul_le_mul_of_nonneg_left (h S a r r0 fun g m => ?_) (norm_nonneg _)
  choose k hk using rat g m
  obtain rfl := funext hk
  simpa only [← map_mul, ← map_sum, up] using le k m

theorem BoundedFunctionSets.of_normalClosureIntegers_sharp [IsUltrametricDist V] (rat : ∀ g ∈ 𝔅, ∀ x, ∃ (a : NormalClosureIntegers K) (e : ℕ), p ^ e * g x = algebraMap _ ℂ_[p] a)
    (h : ∀ (d : X →₀ NormalClosureIntegers K) (r : ℝ), 0 ≤ r → (∀ g ∈ 𝔅, ‖d.sum fun x a => algebraMap _ ℂ_[p] a * g x‖ ≤ r) →
      ‖d.sum fun x a => algebraMap _ ℂ_[p] a • f x‖ ≤ c * r) : Under 𝔅 c f := by
  have ne (e : ℕ) : (p : ℂ_[p]) ^ e ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  refine BoundedFunctionSets.of_field (.normalClosure ℚ_[p] K (PadicAlgCl p)) (by simpa using h 0 1) (fun g m x => ?_) fun S a r r0 le => ?_
  · obtain ⟨a, e, k⟩ := rat g m x
    exact ⟨⟨a.1, (WeightCharacter.mem_OK_iff.1 a.2).1⟩ / p ^ e, by rw [map_div₀, map_pow, map_natCast, div_eq_iff (ne e), mul_comm, k]; rfl⟩
  obtain ⟨e, he⟩ := (S.eventually_all.2 fun x _ => BoundedFunctionSets.le_pow p ‖(a x).1‖).exists
  have (x) (m : x ∈ S) : ∃ b : NormalClosureIntegers K, algebraMap _ ℂ_[p] b = p ^ e * algebraMap _ ℂ_[p] (a x) :=
    ⟨⟨_, WeightCharacter.mem_OK_iff.2 ⟨mul_mem (pow_mem (natCast_mem _ p) e) (a x).2, BoundedFunctionSets.norm_pow_mul (he x m)⟩⟩,
      (map_mul (algebraMap (PadicAlgCl p) ℂ_[p]) _ _).trans (by rw [map_pow, map_natCast]; rfl)⟩
  choose! b hb using this
  have eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] (f : X → V) :
      ‖(∑ x ∈ S, Finsupp.single x (b x)).sum fun x a => algebraMap _ ℂ_[p] a • f x‖ = ‖(p : ℂ_[p]) ^ e‖ * ‖∑ x ∈ S, algebraMap _ ℂ_[p] (a x) • f x‖ := by
    rw [← norm_smul, Finset.smul_sum, ← Finsupp.sum_finsetSum_index (fun _ => by rw [map_zero, zero_smul]) fun _ _ _ => by rw [map_add, add_smul]]
    exact congrArg _ (Finset.sum_congr rfl fun x m => by rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), hb x m, mul_smul])
  have := h _ (‖(p : ℂ_[p]) ^ e‖ * r) (by positivity) fun g m => (eq g).trans_le (mul_le_mul_of_nonneg_left (le g m) (norm_nonneg _))
  rw [eq, mul_left_comm] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 (ne e))
end

namespace Under
variable {𝔅 𝔅' : Set (X → ℂ_[p])} {f g : X → V}
theorem of_mem {f} (h : f ∈ 𝔅) : Under 𝔅 1 f := fun _ r _ k => (k f h).trans (one_mul r).ge
theorem nonneg (h : Under 𝔅 c f) : 0 ≤ c := by simpa using h 0 1
theorem mono (h : Under 𝔅 c f) (e : c ≤ c') : Under 𝔅 c' f := fun d r r0 k => (h d r r0 k).trans (mul_le_mul_of_nonneg_right e r0)
theorem add [IsUltrametricDist V] (h : Under 𝔅 c f) (k : Under 𝔅 c g) : Under 𝔅 c (f + g) := fun d r r0 le =>
  BoundedFunctionSets.add_le (h d r r0 le) (k d r r0 le) (by simp [Finsupp.linearCombination_apply])
theorem map (h : Under 𝔅 c f) (L : V →L[ℂ_[p]] V') : Under 𝔅 (‖L‖ * c) (L ∘ f) := BoundedFunctionSets.intro fun S a r r0 le => by
  simpa [mul_assoc] using L.le_opNorm_of_le (BoundedFunctionSets.elim h S a (·) r0 le)
theorem of_tendsto {l : Filter ι} [l.NeBot] {φ : ι → X → V} (h : ∀ᶠ i in l, Under 𝔅 c (φ i)) (k : ∀ x, Tendsto (φ · x) l (𝓝 (f x))) : Under 𝔅 c f :=
  BoundedFunctionSets.intro fun S a _ r0 le => le_of_tendsto (tendsto_finsetSum S fun x _ => (k x).const_smul (a x)).norm (h.mono fun _ h => BoundedFunctionSets.elim h S a (·) r0 le)
theorem comp {𝔅' : Set (Y → ℂ_[p])} (h : Under 𝔅 c f) (π : Y → X) (h0 : 0 ≤ c') (k : ∀ g ∈ 𝔅, Under 𝔅' c' (g ∘ π)) : Under 𝔅' (c * c') (f ∘ π) :=
  BoundedFunctionSets.of_eq (BoundedFunctionSets.smul_comp h 1 π h0 fun g m => BoundedFunctionSets.of_eq (k g m) (by simp)) (by simp)
theorem mul [IsUltrametricDist A] {f g : X → A} (h : Under 𝔅 c f) (k : Under 𝔅' c' g) : Under (.image2 (· * ·) 𝔅 𝔅') (c * c') (f * g) := BoundedFunctionSets.intro fun S a r r0 le => by
  have := BoundedFunctionSets.tensor (S := S) 𝔅 (fun x => .mulRight (f x)) h.nonneg (fun e a r r0 le => ?_) (fun x => a x • g x) (mul_nonneg k.nonneg r0) fun u m => ?_
  · simpa [mul_assoc, mul_comm (g _)] using this
  · simpa [Finset.mul_sum] using norm_mul_le_of_le (le_refl ‖e‖) (BoundedFunctionSets.elim h S a (·) r0 le)
  · simp only [smul_smul, mul_comm (u _)]
    exact BoundedFunctionSets.elim k S _ (·) r0 fun v n => by simpa [mul_assoc] using le _ (Set.mem_image2_of_mem m n)
theorem of_normalClosureIntegers [IsUltrametricDist V] (rat : ∀ g ∈ 𝔅, ∀ x, ∃ (a : NormalClosureIntegers K) (e : ℕ), p ^ e * g x = algebraMap _ ℂ_[p] a)
    (h : ∀ (d : X →₀ NormalClosureIntegers K) (r : ℝ), 0 ≤ r → (∀ g ∈ 𝔅, ‖d.sum fun x a => algebraMap _ ℂ_[p] a * g x‖ ≤ r) →
      ‖d.sum fun x a => algebraMap _ ℂ_[p] a • f x‖ ≤ c * r) : Under 𝔅 (p * c) f :=
  have k := BoundedFunctionSets.of_normalClosureIntegers_sharp rat h
  k.mono (le_mul_of_one_le_left k.nonneg (BoundedFunctionSets.one_lt p).le)
end Under

theorem BoundedFunctionSets.trans {𝔅 𝔅' : Set (X → ℂ_[p])} {f : X → V} (h : Under 𝔅 c f) (k : ∀ g ∈ 𝔅, Under 𝔅' 1 g) : Under 𝔅' c f := (h.comp id zero_le_one k).mono (mul_one c).le
theorem BoundedFunctionSets.smul {𝔅 𝔅' : Set (X → ℂ_[p])} {u : X → ℂ_[p]} {f : X → V} (h : Under 𝔅 c u) (k : Under 𝔅' c' f) : Under (.image2 (· * ·) 𝔅 𝔅') (c * c') fun x => u x • f x :=
  (BoundedFunctionSets.smul_comp k u id h.nonneg fun _ m => (h.mul (.of_mem m)).mono (mul_one c).le).mono (mul_comm _ _).le

namespace BoundedFunctionSets
variable {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] {a : Matrix (Fin N) (Fin N) K} {σ : Emb p K} {x₀ : GL (Fin N) K}

def ball (h : ℕ) (a : Matrix (Fin N) (Fin N) K) : Set (GL (Fin N) K) := {x | ∀ i j, ‖x i j - a i j‖ ≤ (p : ℝ)⁻¹ ^ h}
def rescaledCoordinate (h : ℕ) (a : Matrix (Fin N) (Fin N) K) (σ : Emb p K) (i j : Fin N) (x : GL (Fin N) K) : ℂ_[p] := embIn ℂ_[p] σ (x i j - a i j) * p / p ^ h
def mn (s : Bool) (y : Emb p K → Fin N → Fin N → X → ℂ_[p]) (m : Emb p K → Fin N → Fin N → ℕ) (x : X) : ℂ_[p] := ∏ σ ∈ cmType K s, ∏ i, ∏ j, y σ i j x ^ m σ i j

def mons (s : Bool) (y : Emb p K → Fin N → Fin N → X → ℂ_[p]) : Submonoid (X → ℂ_[p]) where
  carrier := .range (mn s y)
  one_mem' := ⟨0, by ext; simp [mn]⟩
  mul_mem' := by rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m + n, by ext; simp only [mn, Pi.add_apply, Pi.mul_apply, pow_add, Finset.prod_mul_distrib]⟩

theorem entry_mem_monomials (y : Emb p K → Fin N → Fin N → X → ℂ_[p]) (m : σ ∈ cmType K s) (i j) : y σ i j ∈ mons s y :=
  ⟨fun τ k l => if l = j then if k = i then if τ = σ then 1 else 0 else 0 else 0, by ext; simp [mn, m]⟩
theorem monomial_mem_subring {y : Emb p K → Fin N → Fin N → X → ℂ_[p]} (R : Subring (X → ℂ_[p])) (k : ∀ σ ∈ cmType K s, ∀ i j, y σ i j ∈ R) (m) : mn s y m ∈ R := by
  rw [show mn s y m = ∏ σ ∈ cmType K s, ∏ i, ∏ j, y σ i j ^ m σ i j by ext; simp [mn]]
  exact R.prod_mem fun σ n => R.prod_mem fun i _ => R.prod_mem fun j _ => R.pow_mem (k σ n i j) _

theorem const (v : V) : Under ((ball h a).indicator '' mons (!s) (rescaledCoordinate h a) : Set (_ → ℂ_[p])) ‖v‖ ((ball h a).indicator fun _ => v) :=
  of_eq (smul_const (.of_mem (Set.mem_image_of_mem _ (mons _ _).one_mem)) v) fun x => by by_cases m : x ∈ ball h a <;> simp [m]

variable (C s h a) in
def ring : Subring (GL (Fin N) K → C) where
  carrier := {f | Under ((ball h a).indicator '' mons (!s) (rescaledCoordinate h a) : Set (_ → ℂ_[p])) 1 ((ball h a).indicator f)}
  zero_mem' := (const (0 : C)).mono (by simp)
  one_mem' := (const (1 : C)).mono (by simp)
  add_mem' k l := of_eq (Under.add k l) fun x => by rw [Set.indicator_add']
  neg_mem' k := of_eq ((const_smul k (-1)).mono (by simp)) fun x => by simp [Set.indicator_neg']
  mul_mem' k l := by
    refine of_eq (BoundedFunctionSets.trans ((Under.mul k l).mono (by simp)) ?_) fun x => by by_cases m : x ∈ ball h a <;> simp [m]
    rintro _ ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
    exact .of_mem ⟨_, (mons _ _).mul_mem hf hg, Set.indicator_mul ..⟩

variable {f g : GL (Fin N) K → C}

theorem ring_congr (k : f ∈ ring h s C a) (e : ∀ x ∈ ball h a, f x = g x) : g ∈ ring h s C a := of_eq k (congrFun (Set.indicator_congr e))
theorem const_mem {z : C} (k : ‖z‖ ≤ 1) : (fun _ => z) ∈ ring h s C a := (const z).mono k
theorem coordinate_mem_ring (m : σ ∈ cmType K !s) (i j) : rescaledCoordinate h a σ i j ∈ ring h s ℂ_[p] a := Under.of_mem ⟨_, entry_mem_monomials _ m i j, rfl⟩
theorem smul_mem {u} (k : u ∈ ring h s ℂ_[p] a) {z : C} (le : ‖z‖ ≤ 1) : (u · • z) ∈ ring h s C a :=
  of_eq ((smul_const k z).mono le) fun x => by by_cases m : x ∈ ball h a <;> simp [m]
theorem lim_mem {φ : ℕ → GL (Fin N) K → C} (k : ∀ n, φ n ∈ ring h s C a) (e : ∀ x ∈ ball h a, Tendsto (φ · x) atTop (𝓝 (f x))) : f ∈ ring h s C a :=
  Under.of_tendsto (l := atTop) (.of_forall k) fun x => by by_cases m : x ∈ ball h a <;> simp [m, e x]

theorem glue' [IsUltrametricDist V] {f : GL (Fin N) K → V} (c0 : 0 ≤ c) (k : ∀ a, f a ≠ 0 → (∀ i j, ‖a i j‖ ≤ (p : ℝ) ^ h) ∧
    Under ((ball h a.1).indicator '' mons (!s) (rescaledCoordinate h a.1) : Set (_ → ℂ_[p])) c ((ball h a.1).indicator f)) : Under (movingMonomials N K s h) c f := by
  refine fibres (fun a => ball h a.1) c0 fun a ne => ?_
  rw [show {x : GL (Fin N) K | ball h x.1 = ball h a.1} = ball h a.1 from Set.ext fun x => ⟨fun e => e.out ▸ fun i j => by simp,
    fun m => Set.ext fun y => ⟨fun n i j => add_le (n i j) (m i j), fun n i j => sub_le (n i j) (m i j)⟩⟩]
  refine BoundedFunctionSets.trans (k a ne).2 ?_
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  exact .of_mem ⟨a, m, (k a ne).1, fun x => by split_ifs with n; exacts [Set.indicator_of_mem (s := ball h a.1) n _, Set.indicator_of_notMem (s := ball h a.1) n _]⟩

theorem glue (k : ∀ a, f a ≠ 0 → (∀ i j, ‖a i j‖ ≤ (p : ℝ) ^ h) ∧ f ∈ ring h s C a.1) : Under (movingMonomials N K s h) 1 f := glue' zero_le_one k

variable (p h) in
theorem le_one : (p : ℝ)⁻¹ ^ h ≤ 1 := pow_le_one₀ (by positivity) (Pow.inv_p_lt p).le
theorem norm_quot {z : K} (k : ‖z‖ * (p : ℝ)⁻¹ ^ h' ≤ (p : ℝ)⁻¹ ^ h) (σ) : ‖embIn ℂ_[p] σ z * p ^ h' / p ^ h‖ ≤ 1 := by
  rw [norm_div, norm_mul, norm_pow, norm_pow, LocalModelProperties.norm_p, WeightCharacter.norm_embIn]; exact div_le_one_of_le₀ k (by positivity)

theorem affine {g} (hg : g ∈ movingMonomials N K s h) {a b : GL (Fin N) K} {e : ℕ} (bd : ∀ i j k l, ‖a i k * b l j‖ ≤ (p : ℝ) ^ e) (ne : g (a * x₀ * b) ≠ 0) :
    (∀ i j, ‖(a * x₀ * b) i j‖ ≤ (p : ℝ) ^ h) ∧ (fun x => g (a * x * b)) ∈ ring (e + h) s ℂ_[p] x₀.1 := by
  obtain ⟨z, m, hz, hg⟩ := hg
  rw [hg] at ne
  have near := (ite_ne_right_iff.1 ne).1
  have eq : (p : ℝ) ^ e * (p : ℝ)⁻¹ ^ (e + h) = (p : ℝ)⁻¹ ^ h := by rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (NeZero.ne _)]; simp
  have df (x : GL (Fin N) K) (i j) : (a * x * b) i j - z i j = (a * x₀ * b) i j - z i j + (a.1 * (x.1 - x₀.1) * b.1) i j := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Units.val_mul]; abel
  refine ⟨fun i j => add_le (hz i j) ((near i j).trans ((le_one p h).trans (one_le_pow₀ (one_lt p).le))),
    ring_congr (monomial_mem_subring (s := !s) (y := fun σ i j x => rescaledCoordinate h z σ i j (a * x * b)) _ (fun σ n i j => ?_) m) fun x n => ?_⟩
  · refine ring_congr (Subring.add_mem _ (const_mem (norm_quot ((mul_le_of_le_one_right (norm_nonneg _) (le_one p 1)).trans (near i j)) σ))
      (Subring.sum_mem _ (t := .univ) fun l _ => Subring.sum_mem _ (t := .univ) fun k _ => Subring.mul_mem _
        (const_mem (norm_quot ((mul_le_mul_of_nonneg_right (bd i j k l) (by positivity)).trans eq.le) σ)) (coordinate_mem_ring n k l))) fun x _ => ?_
    have := NeZero.ne (p : ℂ_[p])
    rw [rescaledCoordinate, df x, mul_mul a.1 (x.1 - x₀.1)]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, rescaledCoordinate, map_add, map_sum, add_mul, add_div, Finset.sum_mul, Finset.sum_div, pow_one, map_mul]
    exact congrArg _ (Fintype.sum_congr _ _ fun l => Fintype.sum_congr _ _ fun k => by rw [Matrix.sub_apply]; field_simp)
  · rw [hg, if_pos fun i j => add_le (near i j) ((norm_mul_mul (x := x.1 - x₀.1) bd n i j).trans eq.le) (df x i j)]; rfl

theorem movingMonomials_mem {g} (hg : g ∈ movingMonomials N K s h) (le : h ≤ h') (ne : g x₀ ≠ 0) : (∀ i j, ‖x₀ i j‖ ≤ (p : ℝ) ^ h') ∧ g ∈ ring h' s ℂ_[p] x₀.1 := by
  have := affine (x₀ := x₀) hg (a := 1) (b := 1) (e := h' - h) fun i j k l =>
    le_trans (by rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp) (one_le_pow₀ (one_lt p).le)
  simp only [one_mul, mul_one, Nat.sub_add_cancel le] at this
  exact (this ne).imp_left fun k i j => (k i j).trans (pow_le_pow_right₀ (one_lt p).le le)

theorem movingMonomials_translate (s h) (a b : GL (Fin N) K) : ∀ᶠ h' in atTop, ∀ g ∈ movingMonomials N K s h, Under (movingMonomials N K s h') 1 fun x => g (a * x * b) := by
  have bd (a b : GL (Fin N) K) : ∀ᶠ e : ℕ in atTop, ∀ i j k l, ‖a i k * b l j‖ ≤ (p : ℝ) ^ e := by
    simp only [eventually_all]; exact fun _ _ _ _ => le_pow p _
  rw [← map_add_atTop_eq_nat h, eventually_map]
  filter_upwards [bd a b, bd a⁻¹ b⁻¹] with e k l g hg
  refine glue fun x ne => (affine hg k ne).imp_left fun le => ?_
  have := norm_mul_mul l le
  rwa [← Units.val_mul, ← Units.val_mul, show a⁻¹ * (a * x * b) * b⁻¹ = x by group, ← pow_add] at this

variable (N K s) in
def rig : Subalgebra ℂ_[p] (GL (Fin N) K → ℂ_[p]) := Algebra.adjoin _ (mons s fun σ i j (x : GL (Fin N) K) => embIn ℂ_[p] σ (x⁻¹ i j))

theorem mem_rig (m : σ ∈ cmType K s) (i j) : (fun x => embIn ℂ_[p] σ (x⁻¹ i j)) ∈ rig N K s :=
  Algebra.subset_adjoin (entry_mem_monomials (fun σ i j (x : GL (Fin N) K) => embIn ℂ_[p] σ (x⁻¹ i j)) m i j)

theorem under_rig {f} (k : f ∈ rig N K s) : ∀ᶠ h : ℕ in atTop, Under (rigidMonomials N K s h) h fun x => f x / ∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.det ^ N := by
  suffices ∃ c, ∀ᶠ h : ℕ in atTop, Under (rigidMonomials N K s h) c fun x => f x / ∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.det ^ N from
    this.elim fun c k => (k.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop c)).mono fun _ k => k.1.mono k.2
  rw [← Subalgebra.mem_toSubmodule, rig, Algebra.adjoin_eq_span, Submonoid.closure_eq] at k
  induction k using Submodule.span_induction with
  | mem _ k =>
    obtain ⟨m, rfl⟩ := k
    have : ∀ᶠ h in atTop, ∀ σ i j, m σ i j ≤ h := by simp only [eventually_all]; exact fun _ _ _ => eventually_ge_atTop _
    exact ⟨1, this.mono fun h k => .of_mem ⟨m, k, fun x => (Finset.prod_div_distrib ..).symm⟩⟩
  | zero => exact ⟨0, .of_forall fun _ => of_eq (zero le_rfl) fun _ => (zero_div _).symm⟩
  | add _ _ _ _ k l =>
    obtain ⟨⟨c, k⟩, d, l⟩ := And.intro k l
    exact ⟨max c d, (k.and l).mono fun _ k => of_eq ((k.1.mono le_sup_left).add (k.2.mono le_sup_right)) fun _ => (add_div ..).symm⟩
  | smul t _ _ k => exact k.elim fun c k => ⟨‖t‖ * c, k.mono fun _ k => of_eq (const_smul k t) fun _ => (mul_div_assoc ..).symm⟩

theorem eventually_under_rigs_translate (s h) (a b : GL (Fin N) K) : ∀ᶠ h' : ℕ in atTop, ∀ g ∈ rigidMonomials N K s h, Under (rigidMonomials N K s h') h' fun x => g (a * x * b) := by
  have := monomial_mem_subring (s := s) (y := fun σ i j x => embIn ℂ_[p] σ ((a * x * b)⁻¹ i j)) (rig N K s).toSubring fun σ m i j => by
    refine Set.mem_of_eq_of_mem (s := (rig N K s : Set (GL (Fin N) K → ℂ_[p]))) (funext fun x => ?_) ((rig N K s).sum_mem (t := .univ) fun l _ => (rig N K s).sum_mem (t := .univ) fun k _ =>
      (rig N K s).smul_mem (mem_rig m k l) (embIn ℂ_[p] σ (b⁻¹ i k * a⁻¹ l j)))
    rw [show (a * x * b)⁻¹ = b⁻¹ * x⁻¹ * a⁻¹ by group, Units.val_mul, Units.val_mul, mul_mul]
    simp only [map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  filter_upwards [(Set.finite_Iic fun _ _ _ => h).eventually_all.2 fun m _ =>
    under_rig ((rig N K s).smul_mem (this m) (∏ σ ∈ cmType K s, embIn ℂ_[p] σ (a * b).det ^ N)⁻¹)] with h' k g ⟨m, le, e⟩
  refine of_eq (k m le) fun x => ?_
  rw [e, Finset.prod_div_distrib, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_div, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun σ _ => by simp only [map_mul, Units.val_mul]; ring)

theorem det_near (k : x₀ ∈ Vec.cpt K N) {x} (m : x ∈ ball (h + 1) x₀.1) : x ∈ Vec.cpt K N ∧ ‖(x.det / x₀.det).val - 1‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) := by
  have le (i j) : ‖x i j‖ ≤ 1 := add_le (k.1 i j) ((m i j).trans (le_one p _))
  have : ‖(x.det / x₀.det).val - 1‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) := by
    rw [Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div, k.2, div_one]
    exact norm_det_sub (by positivity) le k.1 m
  have one := (HasLog.of_lt p (this.trans_lt (pow_lt_one₀ (by positivity) (Pow.inv_p_lt p) h.succ_ne_zero))).norm_eq
  rw [Units.val_div_eq_div_val, norm_div, k.2, div_one] at one
  exact ⟨⟨le, one⟩, this⟩

theorem det_pow {R : Type} [CommRing R] (ev : X → R →+* ℂ_[p]) (A B : Matrix (Fin N) (Fin N) R) (d : R) (e : A.det * d = 1) (h n : ℕ) :
    ∃ z, ∀ x, ev x z = ((((ev x).mapMatrix (A + (p : R) ^ (h + 1) • B)).det * ev x d) ^ p ^ n - 1) / p ^ n / p ^ (h + 1) := by
  have k := (det_add A B (p ^ (h + 1))).mul_right d
  rw [sub_mul, e] at k
  obtain ⟨z, hz⟩ := (mul_dvd_mul_left _ k).trans (dvd_pow ((dvd_pow_self _ h.succ_ne_zero).trans k) n)
  refine ⟨z, fun x => ?_⟩
  have := congrArg (ev x) hz
  simp only [map_sub, map_pow, map_mul, map_one, map_natCast] at this
  rw [← RingHom.map_det, this, div_div, mul_div_cancel_left₀ _ (by simp [NeZero.ne p])]

theorem log_mem (k : x₀ ∈ Vec.cpt K N) (m : σ ∈ cmType K !s) (h : ℕ) :
    (fun x => embIn ℂ_[p] σ (P.padicLogarithm (x.det / x₀.det).val) / p ^ (h + 1)) ∈ ring (h + 2) s ℂ_[p] x₀.1 := by
  have ct : Continuous (embIn ℂ_[p] σ) := (cEmb σ).toLinearMap.continuous_of_finiteDimensional
  refine lim_mem (fun n => ?_) fun x n => ((ct.tendsto _).comp (HasLog.tendsto_pow_prime_pow_padicLog p
    ((det_near k n).2.trans_lt (pow_lt_one₀ (by positivity) (Pow.inv_p_lt p) (Nat.succ_ne_zero _))))).div_const _
  let R := ring (h + 2) s ℂ_[p] x₀.1
  let ev (x) : R →+* ℂ_[p] := (Pi.evalRingHom _ x).comp R.subtype
  let cs (z : K) (le : ‖z‖ ≤ 1) : R := ⟨_, const_mem ((WeightCharacter.norm_embIn σ z).trans_le le)⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ R, ∀ x i j, ev x (A i j) = embIn ℂ_[p] σ (x₀ i j) := ⟨fun i j => cs _ (k.1 i j), fun _ _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix _ _ R, ∀ x i j, ev x (B i j) = rescaledCoordinate (h + 2) x₀.1 σ i j x := ⟨fun i j => ⟨_, coordinate_mem_ring m i j⟩, fun _ _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ x, ev x d = embIn ℂ_[p] σ x₀.det.val⁻¹ := ⟨cs x₀.det.val⁻¹ (by rw [norm_inv, k.2, inv_one]), fun _ => rfl⟩
  have dt {x} (y : GL (Fin N) K) {M : Matrix _ _ R} (e : ∀ i j, ev x (M i j) = embIn ℂ_[p] σ (y i j)) :
      ((ev x).mapMatrix M).det * ev x d = embIn ℂ_[p] σ (y.det / x₀.det).val := by
    rw [show (ev x).mapMatrix M = (embIn ℂ_[p] σ).mapMatrix y.1 from Matrix.ext e, ← RingHom.map_det, hd, ← map_mul, Units.val_div_eq_div_val, div_eq_mul_inv]; rfl
  obtain ⟨z, hz⟩ := det_pow ev A B d (Subtype.ext (funext fun x => show ev x (A.det * d) = 1 by
    rw [(ev x).map_mul, RingHom.map_det, dt x₀ (hA x), div_self', Units.val_one, map_one])) h n
  refine ring_congr z.2 fun x _ => (hz x).trans ?_
  rw [dt x fun i j => ?_]
  · simp only [Function.comp_apply, map_div₀, map_sub, map_pow, map_one, map_natCast]
  have := NeZero.ne (p : ℂ_[p])
  change ev x (A i j + p ^ (h + 1) * B i j) = _
  rw [(ev x).map_add, (ev x).map_mul, (ev x).map_pow, map_natCast, hA, hB, rescaledCoordinate, map_sub]; field_simp; ring

end BoundedFunctionSets

variable {f : GL (Fin N) K → V} {φ ψ : GL (Fin N) K → A} {Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]}

theorem exists_pow_mul_eq_algebraMap_of_mem_doms : ∀ g ∈ doms N K s h, ∀ x, ∃ (a : NormalClosureIntegers K) (e : ℕ), p ^ e * g x = algebraMap _ ℂ_[p] a := by
  rintro _ ⟨f, ⟨a, m, -, hf⟩, g, ⟨n, -, hg⟩, rfl⟩ x
  have (S : Subfield ℂ_[p]) (k : ∀ σ (z : K), embIn ℂ_[p] σ z ∈ S) : f x * g x ∈ S := by
    rw [hf, hg]
    refine S.mul_mem ?_ (S.prod_mem fun _ _ => S.div_mem (S.prod_mem fun _ _ => S.prod_mem fun _ _ => S.pow_mem (k _ _) _) (S.pow_mem (k _ _) _))
    split_ifs
    exacts [S.prod_mem fun _ _ => S.prod_mem fun _ _ => S.prod_mem fun _ _ =>
      S.pow_mem (S.div_mem (S.mul_mem (k _ _) (natCast_mem S p)) (S.pow_mem (natCast_mem S p) _)) _, S.zero_mem]
  obtain ⟨z, hz, eq⟩ := this ((IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p)).toSubfield.map (algebraMap _ _)) fun σ z =>
    ⟨σ z, σ.fieldRange_le_normalClosure ⟨z, rfl⟩, rfl⟩
  obtain ⟨e, he⟩ := (BoundedFunctionSets.le_pow p ‖z‖).exists
  exact ⟨⟨p ^ e * z, WeightCharacter.mem_OK_iff.2 ⟨mul_mem (pow_mem (natCast_mem _ p) e) hz, BoundedFunctionSets.norm_pow_mul he⟩⟩, e,
    .symm <| (map_mul (algebraMap (PadicAlgCl p) ℂ_[p]) _ _).trans (by rw [map_pow, map_natCast, eq]; rfl)⟩

theorem Under.movingMonomials_mono (k : Under (movingMonomials N K s h) c f) (e : h ≤ h') : Under (movingMonomials N K s h') c f := BoundedFunctionSets.trans k fun _ m => BoundedFunctionSets.glue fun _ => BoundedFunctionSets.movingMonomials_mem m e

theorem Under.under_doms_mono (k : Under (doms N K s h) c f) (e : h ≤ h') : Under (doms N K s h') c f := BoundedFunctionSets.trans k <| by
  rintro _ ⟨f, hf, g, ⟨m, le, hg⟩, rfl⟩
  exact (((of_mem hf).movingMonomials_mono e).mul (of_mem (𝔅 := rigidMonomials N K s h') ⟨m, fun σ i j => (le σ i j).trans e, hg⟩)).mono (by simp)

theorem Under.movingMonomials_mul [IsUltrametricDist A] (k : Under (movingMonomials N K s h) c φ) (k' : Under (movingMonomials N K s h) c' ψ) : Under (movingMonomials N K s h) (c * c') (φ * ψ) := BoundedFunctionSets.trans (k.mul k') <| by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact BoundedFunctionSets.glue fun x (ne : f x * g x ≠ 0) => (BoundedFunctionSets.movingMonomials_mem hf le_rfl (left_ne_zero_of_mul ne)).imp_right fun m =>
    Subring.mul_mem _ m (BoundedFunctionSets.movingMonomials_mem hg le_rfl (right_ne_zero_of_mul ne)).2

theorem Under.under_doms_mul [IsUltrametricDist A] (k : Under (movingMonomials N K s h) c φ) (k' : Under (doms N K s h) c' ψ) : Under (doms N K s h) (c * c') (φ * ψ) := BoundedFunctionSets.trans (k.mul k') <| by
  rintro _ ⟨f, hf, _, ⟨g, hg, u, hu, rfl⟩, rfl⟩
  exact BoundedFunctionSets.of_eq ((((of_mem hf).movingMonomials_mul (of_mem hg)).mul (of_mem hu)).mono (by simp)) fun x => mul_assoc ..

theorem BoundedFunctionSets.under_doms_smul {u : GL (Fin N) K → ℂ_[p]} (k : Under (movingMonomials N K s h) c u) (k' : Under (doms N K s h) c' f) : Under (doms N K s h) (c * c') fun x => u x • f x :=
  BoundedFunctionSets.trans (BoundedFunctionSets.smul k k') <| Set.forall_mem_image2.2 fun _ m _ n => ((Under.of_mem m).under_doms_mul (.of_mem n)).mono (by simp)

theorem exists_under_doms_translate (s h) (a b : GL (Fin N) K) : ∃ h' c, ∀ g ∈ doms N K s h, Under (doms N K s h') c fun x => g (a * x * b) := by
  obtain ⟨h', k, l⟩ := ((BoundedFunctionSets.movingMonomials_translate s h a b).and (BoundedFunctionSets.eventually_under_rigs_translate s h a b)).exists
  exact ⟨h', 1 * h', by rintro _ ⟨f, hf, g, hg, rfl⟩; exact (k f hf).mul (l g hg)⟩

theorem under_cc (hΨ : IsCc Ψ) (le : ∀ x, ‖Ψ x‖ ≤ c) : ∀ᶠ h in atTop, Under (movingMonomials N K s h) c fun x => Ψ x := by
  obtain ⟨M, ε, e0, k⟩ := BoundedFunctionSets.exists_radius (K := K) (n := Fin N) hΨ.1 hΨ.2
  filter_upwards [BoundedFunctionSets.le_pow p M, BoundedFunctionSets.pow_lt p e0] with h h1 h2
  exact BoundedFunctionSets.glue' ((norm_nonneg _).trans (le 0)) fun a ne => ⟨fun i j => ((k _ ne).1 i j).trans h1, BoundedFunctionSets.of_eq ((BoundedFunctionSets.const _).mono (le a))
    (congrFun (Set.indicator_congr fun x m => ((k _ ne).2 x.1 fun i j => (m i j).trans_lt h2).symm))⟩

theorem BoundedFunctionSets.under_entry {σ} (m : σ ∈ cmType K !s) (h : ℕ) (i j) :
    Under (movingMonomials N K s h) 1 ({x : GL (Fin N) K | ∀ i j, ‖x i j‖ ≤ (p : ℝ) ^ h}.indicator fun x => p ^ (h + 1) * embIn ℂ_[p] σ (x i j)) := glue fun a ne => by
  have le := Set.mem_of_indicator_ne_zero ne
  refine ⟨le, ring_congr (Subring.add_mem _ (Subring.mul_mem _ (natCast_mem _ p) (const_mem (norm_pow_mul ((WeightCharacter.norm_embIn σ _).trans_le (le i j)))))
    (Subring.mul_mem _ (natCast_mem _ (p ^ (2 * h))) (coordinate_mem_ring m i j))) fun x n => ?_⟩
  have := NeZero.ne (p : ℂ_[p])
  rw [Set.indicator_of_mem (by exact fun i j => add_le (le i j) ((n i j).trans ((le_one p h).trans (one_le_pow₀ (one_lt p).le))))]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, rescaledCoordinate, map_sub]; push_cast; field_simp; ring

theorem exists_under_doms_cfn (F : Model 𝔈 K) (s) (hΨ : IsCc Ψ) (g Q) : ∃ h c, Under (doms N K s h) c (cfn F s Ψ g Q) := by
  have mem (s i) : F.emb (s, i) ∈ cmType K s := by simp [cmType]
  have rig : (fun x => Q.eval fun i => embIn ℂ_[p] (F.emb (s, i.1)) (x⁻¹ i.2.2 i.2.1)) ∈ BoundedFunctionSets.rig N K s := by
    induction Q using MvPolynomial.induction_on with simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, map_add, map_mul]
    | C a => exact (BoundedFunctionSets.rig N K s).algebraMap_mem a
    | add _ _ k l => exact (BoundedFunctionSets.rig N K s).add_mem k l
    | mul_X _ i k => exact (BoundedFunctionSets.rig N K s).mul_mem k (BoundedFunctionSets.mem_rig (mem _ _) _ _)
  obtain ⟨M, ε, -, hM⟩ := BoundedFunctionSets.exists_radius (K := K) (n := Fin N) hΨ.1 hΨ.2
  obtain ⟨c, le⟩ := hΨ.2.exists_bound_of_continuous hΨ.1.continuous
  obtain ⟨h, h1, h2, h3⟩ := ((BoundedFunctionSets.le_pow p M).and ((under_cc (s := s) hΨ le).and (BoundedFunctionSets.under_rig rig))).exists
  suffices ∃ c, Under (movingMonomials N K s h) c fun x => Ψ x * g.eval fun i => embIn ℂ_[p] (F.emb (!s, i.1)) (x i.2.1 i.2.2) from
    this.elim fun c k => ⟨h, _, BoundedFunctionSets.of_eq (k.mul h3) fun x => (mul_div_assoc ..).symm⟩
  induction g using MvPolynomial.induction_on with simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, map_add, map_mul]
  | C a => exact ⟨_, BoundedFunctionSets.of_eq (BoundedFunctionSets.const_smul h2 a) fun x => mul_comm ..⟩
  | add _ _ k l =>
    obtain ⟨⟨c, k⟩, d, l⟩ := And.intro k l
    exact ⟨max c d, BoundedFunctionSets.of_eq ((k.mono le_sup_left).add (l.mono le_sup_right)) fun _ => (mul_add ..).symm⟩
  | mul_X _ i k =>
    refine k.elim fun c k => ⟨_, BoundedFunctionSets.of_eq (k.movingMonomials_mul (BoundedFunctionSets.const_smul (BoundedFunctionSets.under_entry (mem _ i.1) h i.2.1 i.2.2) (p ^ (h + 1))⁻¹)) fun x => ?_⟩
    rw [Pi.mul_apply, mul_assoc]
    by_cases z : Ψ x = 0
    · rw [z, zero_mul, zero_mul]
    rw [Pi.smul_apply, Set.indicator_of_mem (by exact fun i j => ((hM _ z).1 i j).trans h1), smul_eq_mul, inv_mul_cancel_left₀ (NeZero.ne _)]

theorem under_char {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
    [CompleteSpace C] {U : Set (Chars Kˣ C)} (hU : Chars.Affinoid U) (h0 : ∀ χ ∈ U, ∀ σ ∈ cmType K s, wt χ σ = 0) :
    ∀ᶠ h in atTop, ∀ χ ∈ U, Under (movingMonomials N K s h) 1 ((Vec.cpt K N).indicator fun x => (χ x.det : C)) := by
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have p0 : (p : C) ≠ 0 := norm_pos_iff.1 ((Pow.inv_p_pos p).trans_eq (LocalModelProperties.norm_p C).symm)
  have near : ∀ᶠ u in 𝓝 1, ∀ χ ∈ U, ‖(χ u : C) - 1‖ < (p : ℝ)⁻¹ :=
    (hU.equi _ (half_pos (Pow.inv_p_pos p))).mono fun u k χ m => (k χ m).trans_lt (half_lt_self (Pow.inv_p_pos p))
  have bd (σ : Emb p K) : ∀ᶠ h : ℕ in atTop, ∀ χ ∈ U, ‖wt χ σ‖ ≤ (p : ℝ) ^ h := by
    obtain ⟨c, k, e⟩ := exists_logForm_wt C near σ
    filter_upwards [BoundedFunctionSets.le_pow p (∑ u ∈ c.support, ‖c u‖ * (p : ℝ)⁻¹)] with h le χ m
    rw [e]
    exact le_trans (norm_sum_le_of_le _ fun u n => norm_mul_le_of_le le_rfl ((HasLog.norm_padicLog_eq₂ ((k u n).1 χ m)).trans_le ((k u n).1 χ m).le)) le
  rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at near
  obtain ⟨ε, e0, near⟩ := Metric.eventually_nhds_iff.1 near
  rw [← map_add_atTop_eq_nat 2, eventually_map]
  filter_upwards [eventually_all.2 bd, (tendsto_add_atTop_nat 2).eventually (BoundedFunctionSets.pow_lt p e0)] with h bd lt χ m
  refine BoundedFunctionSets.glue fun a ne => ?_
  have k := Set.mem_of_indicator_ne_zero ne
  have log : (fun x => P.padicLogarithm (χ (x.det / a.det) : C) / p) ∈ BoundedFunctionSets.ring (h + 2) s C a.1 := by
    refine BoundedFunctionSets.ring_congr (Subring.sum_mem _ (t := cmType K !s) fun σ n => BoundedFunctionSets.smul_mem (BoundedFunctionSets.log_mem k n h) (BoundedFunctionSets.norm_pow_mul (bd σ χ m))) fun x n => ?_
    rw [← algebraLog_eq_padicLog (C := C), alog_eq_sum_padicLog_smul_wt p χ (by rw [Units.val_div_eq_div_val, norm_div, k.2, (BoundedFunctionSets.det_near k n).1.2, div_one]), Finset.sum_apply,
      ← Finset.sum_subset (cmType K !s).subset_univ fun σ _ n => by rw [h0 χ m σ (by simpa [cmType] using n), smul_zero], Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_div₀, map_pow, map_natCast, embIn, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, pow_succ]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; field_simp
  have exp : (fun x => (χ (x.det / a.det) : C)) ∈ BoundedFunctionSets.ring (h + 2) s C a.1 := by
    refine BoundedFunctionSets.lim_mem (fun n => ?_) fun x n => (HasLog.hasSum_exp_padicLog (near ((dist_eq_norm _ _).trans_lt ((BoundedFunctionSets.det_near k n).2.trans_lt lt)) _ rfl χ m)).tendsto_sum_nat
    rw [← Finset.sum_fn]
    refine Subring.sum_mem _ fun i _ => BoundedFunctionSets.ring_congr (Subring.mul_mem _ (Subring.pow_mem _ log i)
      (BoundedFunctionSets.const_mem (BoundedFunctionSets.norm_pow_mul (p := p) (h := i) (z := (i.factorial : C)⁻¹) ?_))) fun x _ => ?_
    · rw [← map_natCast (algebraMap ℚ_[p] C), ← map_inv₀, norm_algebraMap']
      exact (HasLog.norm_inv_factorial p i).trans (pow_le_pow_right₀ (BoundedFunctionSets.one_lt p).le (i.sub_le 1))
    · simp only [Pi.mul_apply, Pi.pow_apply, div_pow]; field_simp
  refine ⟨fun i j => (k.1 i j).trans (one_le_pow₀ (BoundedFunctionSets.one_lt p).le),
    BoundedFunctionSets.ring_congr (Subring.mul_mem _ exp (BoundedFunctionSets.const_mem (LocalCharacterWeights.hasLog p χ k.2).norm_eq.le)) fun x n => ?_⟩
  rw [Set.indicator_of_mem (BoundedFunctionSets.det_near k n).1, Pi.mul_apply, ← Units.val_mul, ← map_mul, div_mul_cancel]

end ArtinAllFields.EF.An
