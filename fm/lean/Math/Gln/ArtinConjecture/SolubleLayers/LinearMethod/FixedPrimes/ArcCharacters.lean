import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
namespace ArtinSoluble.L.Fix.AA
open Filter
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T P : Set (Place p)}

def ram (F : K.toSubgroup →ₜ* Multiplicative ℤ_[p]) : Set (Place p) := {w | ¬ ∀ x : K.toSubgroup, ↑x ∈ w.I → F x = 1}

def Nice (𝒞 : Set (Cl K.toSubgroup S)) (w : Place p) : Prop := w.IsDeep K ∧ ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ toCl _ S φ ∈ 𝒞

structure IsUnramifiedIndicator (𝒞 : Set (Cl K.toSubgroup S)) (T P : Set (Place p)) (F : K.toSubgroup →ₜ* Multiplicative ℤ_[p]) : Prop where
  primeSet : IsPrimeSet K (ram F)
  ne : (ram F).Nonempty
  nice : ∀ w ∈ ram F, w ∉ T ∧ Nice 𝒞 w
  one : ∀ w ∈ P, ∀ φ : K.toSubgroup, w.IsFrob K φ → F φ = .ofAdd 1
  zero : ∀ w ∈ T, w ∉ P → ∀ φ : K.toSubgroup, w.IsFrob K φ → F φ = 1

theorem exists_indic (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) {𝒞 : Set (Cl K.toSubgroup S)}
    (rich : ∀ g : K.toSubgroup, ∃ a : K.toSubgroup, eps p a = 1 ∧ toCl _ S a ∈ 𝒞 ∧ toCl _ S (g * a) ∈ 𝒞)
    (hT : IsLevel K T) (le : S ⊆ T) (hP : IsPrimeSet K P) (PT : P ⊆ T) : ∃ F, IsUnramifiedIndicator 𝒞 T P F := by
  obtain ⟨a, ε, ha, -⟩ := rich 1
  obtain ⟨q, ov, -, -, new, fr, e, -⟩ := chebotarev hT.1 a.2 Set.countable_empty
  have qT : ∀ w ∈ q.w.prime K, w ∉ T := fun _ ⟨g, _, e⟩ => e ▸ new g
  have qn : ∀ w ∈ q.w.prime K, Nice 𝒞 w := by
    rintro _ ⟨g, hg, rfl⟩
    have f := ov.isFrob.smul hg
    refine ⟨(f.isDeep_iff fun h => new g (hT.2 h)).2 (by simp [e, ε]), ⟨g, hg⟩ * ⟨_, ov.isFrob.mem⟩ * ⟨g, hg⟩⁻¹, f, ?_⟩
    have : toCl _ S (a⁻¹ * ⟨_, ov.isFrob.mem⟩) = 1 := mem_of_mem_ramKer hT.stable (H := (toCl K.toSubgroup S).ker)
      (isClosed_eq (toCl _ S).continuous continuous_const) (fun x ⟨w, n, h⟩ => (cl_coe x).symm.trans <| cl_eq_one_of_mem_I (fun k => n (le k)) h) fr
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← this]
  obtain ⟨Q, aux, deep, onto⟩ := Aux.exists_onto (𝒜 := cl K S ⁻¹' 𝒞) hp hK (hT.union (q.w.isPrimeSet_prime K)) (.of_mul fun g hg => by
    obtain ⟨a, ε, h⟩ := rich ⟨g, hg.1⟩
    simp only [← cl_coe] at h; exact ⟨a, ⟨a.2, ε⟩, h⟩)
  obtain ⟨t, ht⟩ := Aux.AuxiliaryPrimeExistence₃.exists_tau_char (K := K) (q := q) ⟨ov, (qn _ (Place.mem_prime_self _ _)).1⟩
  obtain ⟨n, v, hv⟩ := hP.exists_reps
  choose u u0 u1 using fun i => Cheb.exists_unramChar K (v i)
  obtain ⟨F, f1, f2, f3⟩ := onto v (fun i => .inl (PT (hv.mem i))) hv.inj u
  obtain ⟨G, g1, g2, g3⟩ := onto (fun _ : Unit => q.w) (fun _ => .inr (Place.mem_prime_self _ _)) (by simp) fun _ => t
  replace f2 := fun w a (b : w ∉ P) => f2 w a fun i ⟨g, h, e⟩ => b (e ▸ hP.stable g h _ (hv.mem i))
  have eq : ∀ w ∈ T, ∀ x : K.toSubgroup, ↑x ∈ w.D → (F * G) x = F x := fun w h x k => mul_eq_left.2 (g2 w (.inl h) (fun _ m => qT w m h) x k)
  have sub : ram (F * G) ⊆ q.w.prime K ∪ Q := fun w => Not.imp_symm fun n => by
    by_cases h : w ∈ P
    · obtain ⟨i, m⟩ := hv.surj w h
      exact Aux.unram_of_mem_prime _ m fun x k => by rw [eq _ (PT (hv.mem i)) x (Place.I_le_D _ k), f1 i x (Place.I_le_D _ k), u0 _ _ k]
    intro x k
    by_cases m : w ∈ T
    · rw [eq w m x (w.I_le_D k), f2 w (.inl m) h x (w.I_le_D k)]
    have : w ∉ T ∪ q.w.prime K ∪ Q := by rw [Set.union_assoc]; exact not_or_intro m n
    change F x * G x = 1
    rw [f3 w this x k, g3 w this x k, one_mul]
  refine ⟨F * G, ⟨fun g hg w h k => h (Aux.unram_of_mem_prime _ ⟨g⁻¹, inv_mem hg, by simp⟩ k),
    ((q.w.isPrimeSet_prime K).union aux.primeSet).finite.subset (Set.image_mono sub)⟩, ⟨q.w, fun h => ?_⟩,
    fun w h => (sub h).elim (fun h => ⟨qT w h, qn w h⟩) fun h => ⟨fun k => aux.disjoint.notMem_of_mem_right h (.inl k), deep w h, ?_⟩, fun w h φ f => ?_,
    fun w m h φ f => (eq w m φ f.mem_D).trans (f2 w (.inl m) h φ f.mem_D)⟩
  · have τ := ov.isTau.1
    have s := Place.mem_prime_self K.toSubgroup q.w
    have : F _ * G _ = 1 := h ⟨_, τ.2⟩ τ.1
    rw [f2 q.w (.inr s) (fun k => qT _ s (PT k)) _ (q.w.I_le_D τ.1), g1 () _ (q.w.I_le_D τ.1), one_mul] at this
    simpa using (ht _).symm.trans this
  · obtain ⟨φ, f⟩ := w.exists_isFrob K
    obtain ⟨a, ha, -, e⟩ := aux.cl_frob h f
    exact ⟨⟨φ, f.mem⟩, f, by rwa [← cl_coe, e S (le.trans Set.subset_union_left)]⟩
  obtain ⟨i, g, hg, rfl⟩ := hv.surj w h
  have f' := f.smul (inv_mem hg)
  rw [inv_smul_smul] at f'
  rw [eq _ (PT h) φ f.mem_D, ← (f1 i (⟨g, hg⟩⁻¹ * φ * ⟨g, hg⟩⁻¹⁻¹) f'.mem_D).trans (u1 i _ f'), map_mul, map_mul, map_inv F _⁻¹, mul_inv_cancel_comm]

theorem avoid {G : Type} [Group G] (M A B : Subgroup G) (a : ∀ g (n : ℕ), n ≠ 0 → g ^ n ∈ A → g ∈ A) (b : ∀ g (n : ℕ), n ≠ 0 → g ^ n ∈ B → g ∈ B)
    (hA : ¬ M ≤ A) (hB : ¬ M ≤ B) (g : G) : ∃ x ∈ M, (x ∉ A ∧ x ∉ B) ∧ g * x ∉ A ∧ g * x ∉ B := by
  obtain ⟨y, m, n⟩ := Set.not_subset.1 (SubgroupClass.subset_union.not.2 (not_or_intro hA hB))
  have key : ∀ A : Subgroup G, (∀ g (n : ℕ), n ≠ 0 → g ^ n ∈ A → g ∈ A) → y ∉ A → ∀ g, ∀ᶠ n : ℕ in atTop, g * y ^ n ∉ A := fun A a n g => by
    obtain ⟨k, h⟩ | h := exists_or_forall_not fun k : ℕ => g * y ^ k ∈ A
    · filter_upwards [eventually_gt_atTop k] with j lt m
      exact n (a y (j - k) (by omega) (by rwa [← mul_mem_cancel_left h, mul_assoc, pow_mul_pow_sub _ lt.le]))
    exact .of_forall h
  have := fun g => (key A a (n ∘ .inl) g).and (key B b (n ∘ .inr) g)
  obtain ⟨k, h⟩ := ((this 1).and (this g)).exists
  exact ⟨_, pow_mem m k, by simpa using h⟩

end ArtinSoluble.L.Fix.AA
