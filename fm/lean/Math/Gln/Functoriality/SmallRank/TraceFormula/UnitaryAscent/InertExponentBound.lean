import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.PositiveForms
import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.DensityAndComplements
section
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace UQ
theorem antitone_mu3 {n i : ℕ} (h : i ≤ n) : Antitone (μ3 n i 1 1) := by
  intro a b hab
  have hab' : (a : ℕ) ≤ b := hab
  simp only [μ3]
  split_ifs <;> first | omega | simp
theorem sum_abs_mu3 {n i : ℕ} (h : i ≤ n) : ∑ a, |(μ3 n i 1 1 a : ℝ)| = 2 * i := by
  have e : ∀ a : Fin (2 * n + 1), |(μ3 n i 1 1 a : ℝ)| =
      (if (a : ℕ) < i then 1 else 0) + (if 2 * n < (a : ℕ) + i then 1 else 0) := fun a => by
    have := a.2
    simp only [μ3]
    split_ifs <;> first | omega | simp
  simp only [e]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun p => if p < i then (1 : ℝ) else 0),
    Fin.sum_univ_eq_sum_range (fun p => if 2 * n < p + i then (1 : ℝ) else 0)]
  have a1 : ∑ p ∈ Finset.range (2 * n + 1), (if p < i then (1 : ℝ) else 0) = i := by
    rw [Finset.sum_boole, show (Finset.range (2 * n + 1)).filter (· < i) = Finset.range i from ?_]
    · simp
    · ext p; simp; omega
  have a2 : ∑ p ∈ Finset.range (2 * n + 1), (if 2 * n < p + i then (1 : ℝ) else 0) = i := by
    rw [← Finset.sum_range_reflect, ← a1]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.1 hp
    have e : 2 * n < 2 * n + 1 - 1 - p + i ↔ p < i := by omega
    simp only [e]
  rw [a1, a2]; ring
variable {K : Type} [Field K] [NumberField K] {w : Pl K} {N : ℕ}
theorem exp_bound {ρ : Rp (GLv (Fin N) w)} {θ : ℝ} (hE : UnitaryLift.HasJacquetExponentsBoundedBy ρ θ) {μ : Fin N → ℤ} (hμ : Antitone μ) {i : ℕ}
    (hS : ∑ a, |(μ a : ℝ)| = 2 * i) {c lam : ℂ} {δ : ℝ} (δ0 : 0 < δ) (hδ : SymplecticTransfer.δnh w μ = δ ^ 2)
    (hJ : UnitaryLift.IsJacquetModuleEigenvalue ρ (SymplecticTransfer.unipotentRadicalGL μ _) (SymplecticTransfer.tμ _ _ μ) (c * (SymplecticTransfer.δnh w μ : ℂ) ^ 2)) (hc : ‖c‖ = (‖lam‖ / δ ^ 2) ^ 2) :
    ‖lam‖ ≤ δ * SymplecticTransfer.qv w ^ (i * θ) := by
  have h := hE μ _ hμ hJ
  have q0 : 0 < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  have Q0 : 0 < SymplecticTransfer.qv w ^ ((i : ℝ) * θ) := Real.rpow_pos_of_pos q0 _
  have Q : SymplecticTransfer.qv w ^ (θ * ∑ a, |(μ a : ℝ)|) = (SymplecticTransfer.qv w ^ ((i : ℝ) * θ)) ^ 2 := by
    rw [hS, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]
    congr 1; push_cast; ring
  rw [Q, hδ, norm_mul, hc, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  have d2 : (0 : ℝ) < δ ^ 2 := by positivity
  have e : (‖lam‖ / δ ^ 2) ^ 2 * (δ ^ 2) ^ 2 = ‖lam‖ ^ 2 := by field_simp
  rw [e] at h
  have : ‖lam‖ ^ 2 ≤ (δ * SymplecticTransfer.qv w ^ ((i : ℝ) * θ)) ^ 2 := by
    rw [mul_pow]; exact h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 this
end UQ
end UnitaryBaseChange
end
end
section
open Classical
noncomputable section
namespace UnitaryBaseChange.SatakeMultisetInversion
open UnitaryLift (ixE uEig OddUnitaryIndex)
theorem exists_pair {S : Multiset ℂ} (h0 : (0 : ℂ) ∉ S) (hi : S.map (·⁻¹) = S) (hc : 3 ≤ S.card) :
    ∃ x ∈ S, x⁻¹ ∈ S.erase x := by
  by_contra! h
  have inv_mem : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx => by
    rw [← hi]; exact Multiset.mem_map_of_mem _ hx
  have fix : ∀ x ∈ S, x⁻¹ = x := fun x hx => by
    by_contra e
    exact h x hx ((Multiset.mem_erase_of_ne e).2 (inv_mem x hx))
  have nd : S.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
    by_contra c
    have hx : x ∈ S := Multiset.count_pos.1 (by omega)
    refine h x hx ?_
    rw [fix x hx]
    exact Multiset.count_pos.1 (by rw [Multiset.count_erase_self]; omega)
  have sub : S.toFinset ⊆ ({1, -1} : Finset ℂ) := fun x hx => by
    have hx := Multiset.mem_toFinset.1 hx
    have x0 : x ≠ 0 := fun e => h0 (e ▸ hx)
    have : x * x = 1 := by
      have := fix x hx
      field_simp at this
      rw [this]; ring
    simpa using mul_self_eq_one_iff.1 this
  have := Finset.card_le_card sub
  rw [Multiset.toFinset_card_of_nodup nd] at this
  have : ({1, -1} : Finset ℂ).card ≤ 2 := Finset.card_le_two
  omega
theorem exists_T (n : ℕ) : ∀ S : Multiset ℂ, (0 : ℂ) ∉ S → S.map (·⁻¹) = S → S.prod = 1 → S.card = 2 * n + 1 →
    ∃ T : Multiset ℂˣ, T.card = n ∧ (∀ t ∈ T, 1 ≤ ‖(t : ℂ)‖) ∧
      S = T.map (fun t : ℂˣ => (t : ℂ)) + {1} + T.map (fun t : ℂˣ => ((t⁻¹ : ℂˣ) : ℂ)) := by
  induction n with
  | zero =>
    intro S _ _ hp hc
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 (by simpa using hc)
    exact ⟨0, rfl, by simp, by simpa using hp⟩
  | succ n ih =>
    intro S h0 hi hp hc
    obtain ⟨x, hx, hx'⟩ := exists_pair h0 hi (by omega)
    have x0 : x ≠ 0 := fun e => h0 (e ▸ hx)
    obtain ⟨S', e⟩ : ∃ S', S = x ::ₘ x⁻¹ ::ₘ S' :=
      ⟨(S.erase x).erase x⁻¹, by rw [Multiset.cons_erase hx', Multiset.cons_erase hx]⟩
    subst e
    have h0' : (0 : ℂ) ∉ S' := fun h => h0 (by simp [h])
    have hi' : S'.map (·⁻¹) = S' := by
      simp only [Multiset.map_cons, inv_inv] at hi
      rw [Multiset.cons_swap] at hi
      exact Multiset.cons_inj_right _ |>.1 (Multiset.cons_inj_right _ |>.1 hi)
    have hp' : S'.prod = 1 := by
      simp only [Multiset.prod_cons] at hp
      rwa [← mul_assoc, mul_inv_cancel₀ x0, one_mul] at hp
    obtain ⟨T, t1, t2, t3⟩ := ih S' h0' hi' hp' (by simp at hc; omega)
    have ex : ∃ u : ℂˣ, 1 ≤ ‖(u : ℂ)‖ ∧ x ::ₘ x⁻¹ ::ₘ S' = (u : ℂ) ::ₘ ((u⁻¹ : ℂˣ) : ℂ) ::ₘ S' := by
      rcases le_total 1 ‖x‖ with l | l
      · exact ⟨Units.mk0 x x0, l, by simp⟩
      · refine ⟨(Units.mk0 x x0)⁻¹, by simpa using (one_le_inv₀ (norm_pos_iff.2 x0)).2 l, ?_⟩
        simp [Multiset.cons_swap]
    obtain ⟨u, u1, u2⟩ := ex
    refine ⟨u ::ₘ T, by simp [t1], fun t ht => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 ht with rfl | h
      exacts [u1, t2 t h]
    · rw [u2, t3]
      simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add]
      simp only [← Multiset.singleton_add]
      abel
theorem ixE_inl_inl (n : ℕ) (i : Fin n) : ((ixE n (.inl (.inl i)) : Fin (2 * n + 1)) : ℕ) = i := by simp [ixE]
theorem ixE_inl_inr (n : ℕ) (i : Fin n) : ((ixE n (.inl (.inr i)) : Fin (2 * n + 1)) : ℕ) = 2 * n - i := by simp [ixE]
theorem ixE_inr (n : ℕ) (u) : ((ixE n (.inr u) : Fin (2 * n + 1)) : ℕ) = n := by simp [ixE]
theorem uEig_ixE_inl_inl {n} (z : Fin n → ℂˣ) (i) : uEig z (ixE n (.inl (.inl i))) = z i := by simp [uEig, UnitaryLift.symplecticEigenvalues]
theorem uEig_lr {n} (z : Fin n → ℂˣ) (i) : uEig z (ixE n (.inl (.inr i))) = ((z i)⁻¹ : ℂˣ) := by simp [uEig, UnitaryLift.symplecticEigenvalues]
theorem uEig_r {n} (z : Fin n → ℂˣ) (u) : uEig z (ixE n (.inr u)) = 1 := by simp [uEig]
theorem neg_of {n} {z : Fin n → ℂˣ} (h1 : ∀ i, 1 ≤ ‖(z i : ℂ)‖) (h2 : Antitone fun i => ‖(z i : ℂ)‖) : UnitaryBaseChange.Neg z := by
  intro a b hab
  obtain ⟨a, rfl⟩ := (ixE n).surjective a
  obtain ⟨b, rfl⟩ := (ixE n).surjective b
  have hab' : ((ixE n a : Fin (2 * n + 1)) : ℕ) ≤ (ixE n b : Fin (2 * n + 1)) := hab
  have inv1 : ∀ i, ‖(((z i)⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := fun i => by
    simpa using inv_le_one_of_one_le₀ (h1 i)
  rcases a with (i | i) | u <;> rcases b with (j | j) | u' <;>
    simp only [ixE_inl_inl, ixE_inl_inr, ixE_inr] at hab' <;> simp only [uEig_ixE_inl_inl, uEig_lr, uEig_r, norm_one]
  · exact h2 (Fin.le_def.2 hab')
  · exact (inv1 j).trans (h1 i)
  · exact h1 i
  · have := i.2; have := j.2; omega
  · have hji : j ≤ i := Fin.le_def.2 (by have := i.2; have := j.2; omega)
    have := h2 hji
    simp only [Units.val_inv_eq_inv_val, norm_inv]
    exact inv_anti₀ (lt_of_lt_of_le one_pos (h1 i)) this
  · have := i.2; omega
  · have := j.2; omega
  · exact inv1 j
  · exact le_rfl
theorem map_eqv {α β γ : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ.val.map fun a => f (e a)) = Finset.univ.val.map f := by
  conv_rhs => rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
  rfl
theorem map_sum {α β γ : Type} [Fintype α] [Fintype β] (f : α ⊕ β → γ) : Finset.univ.val.map f =
    (Finset.univ.val.map fun a => f (.inl a)) + Finset.univ.val.map fun b => f (.inr b) := by
  rw [← Finset.univ_disjSum_univ]
  show (Multiset.disjSum _ _).map f = _
  simp [Multiset.disjSum, Multiset.map_add, Multiset.map_map]
theorem ms_uEig_eq_map_add_one_add_map_inv {n} (z : Fin n → ℂˣ) : AutomorphicRepresentationsGL.ms (uEig z) = (Finset.univ.val.map fun i => (z i : ℂ)) + {1} +
    Finset.univ.val.map fun i => (((z i)⁻¹ : ℂˣ) : ℂ) := by
  rw [AutomorphicRepresentationsGL.ms, ← map_eqv (ixE n), map_sum, map_sum]
  simp only [uEig_ixE_inl_inl, uEig_lr, uEig_r]
  rw [add_right_comm]
  rfl
theorem exists_z {n : ℕ} {S : Multiset ℂ} (h0 : (0 : ℂ) ∉ S) (hi : S.map (·⁻¹) = S) (hp : S.prod = 1)
    (hc : S.card = 2 * n + 1) : ∃ z : Fin n → ℂˣ, UnitaryBaseChange.Neg z ∧ AutomorphicRepresentationsGL.ms (uEig z) = S := by
  obtain ⟨T, t1, t2, t3⟩ := exists_T n S h0 hi hp hc
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℂˣ, Finset.univ.val.map g = T := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep T
    obtain rfl : l.length = n := t1
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  let f : Fin n → ℝ := fun i => -‖(g i : ℂ)‖
  let σ := Tuple.sort f
  have mono := Tuple.monotone_sort f
  have e : (Finset.univ.val.map fun i => g (σ i)) = T := by
    rw [← hg]
    exact map_eqv σ g
  refine ⟨g ∘ σ, neg_of (fun i => t2 _ (by rw [← hg]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))) fun a b h => ?_, ?_⟩
  · have := mono h
    simpa [f] using this
  · rw [ms_uEig_eq_map_add_one_add_map_inv, t3, ← e]
    simp [Function.comp_def]
end UnitaryBaseChange.SatakeMultisetInversion
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {V U : Submodule ℂ Y} {A B P : Module.End ℂ Y}
def PreservesSubmodule (V : Submodule ℂ Y) (A : Module.End ℂ Y) : Prop := ∀ y ∈ V, A y ∈ V
theorem PreservesSubmodule.mul (a : PreservesSubmodule V A) (b : PreservesSubmodule V B) : PreservesSubmodule V (A * B) := fun y h => a _ (b y h)
theorem PreservesSubmodule.one : PreservesSubmodule V 1 := fun y h => h
theorem PreservesSubmodule.add (a : PreservesSubmodule V A) (b : PreservesSubmodule V B) : PreservesSubmodule V (A + B) := fun y h => V.add_mem (a y h) (b y h)
theorem PreservesSubmodule.smul (a : PreservesSubmodule V A) (c : ℂ) : PreservesSubmodule V (c • A) := fun y h => V.smul_mem c (a y h)
theorem PreservesSubmodule.inf (a : PreservesSubmodule V A) (b : PreservesSubmodule U A) : PreservesSubmodule (V ⊓ U) A := fun y h => ⟨a y h.1, b y h.2⟩
def res (V : Submodule ℂ Y) (A : Module.End ℂ Y) : Module.End ℂ V := if h : PreservesSubmodule V A then A.restrict h else 0
theorem res_val (a : PreservesSubmodule V A) (y : V) : (res V A y).1 = A y := by rw [res, dif_pos a]; rfl
theorem trOn_res : trOn V A = LinearMap.trace ℂ V (res V A) := by
  unfold trOn res PreservesSubmodule; split_ifs <;> simp
theorem res_mul (a : PreservesSubmodule V A) (b : PreservesSubmodule V B) : res V (A * B) = res V A * res V B := by
  ext y; simp [res_val, a, b, a.mul b]
theorem res_one : res V 1 = 1 := by ext y; simp [res_val PreservesSubmodule.one]
theorem res_add (a : PreservesSubmodule V A) (b : PreservesSubmodule V B) : res V (A + B) = res V A + res V B := by
  ext y; simp [res_val, a, b, a.add b]
theorem res_smul (a : PreservesSubmodule V A) (c : ℂ) : res V (c • A) = c • res V A := by
  ext y; simp [res_val, a, a.smul c]
theorem res_congr (h : ∀ y ∈ V, A y = B y) : res V A = res V B := by
  by_cases a : PreservesSubmodule V A
  · have b : PreservesSubmodule V B := fun y hy => h y hy ▸ a y hy
    ext y; rw [res_val a, res_val b, h _ y.2]
  · have b : ¬ PreservesSubmodule V B := fun b => a fun y hy => (h y hy).symm ▸ b y hy
    rw [res, res, dif_neg a, dif_neg b]
theorem trOn_congr (h : ∀ y ∈ V, A y = B y) : trOn V A = trOn V B := by rw [trOn_res, trOn_res, res_congr h]
theorem trOn_zero (h : ∀ y ∈ V, A y = 0) : trOn V A = 0 := by
  rw [trOn_congr (B := 0) h, trOn_res, show res V 0 = 0 by ext y; simp [res_val (A := 0) fun y _ => V.zero_mem], map_zero]
theorem trOn_smul (a : PreservesSubmodule V A) (c : ℂ) : trOn V (c • A) = c * trOn V A := by
  rw [trOn_res, trOn_res, res_smul a, map_smul, smul_eq_mul]
theorem trOn_comm (a : PreservesSubmodule V A) (b : PreservesSubmodule V B) : trOn V (A * B) = trOn V (B * A) := by
  rw [trOn_res, trOn_res, res_mul a b, res_mul b a, LinearMap.trace_mul_comm]
theorem trOn_sum {ι : Type} (s : Finset ι) (f : ι → Module.End ℂ Y) (h : ∀ i ∈ s, PreservesSubmodule V (f i)) :
    PreservesSubmodule V (∑ i ∈ s, f i) ∧ trOn V (∑ i ∈ s, f i) = ∑ i ∈ s, trOn V (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun y _ => by simp, by simpa using trOn_zero (V := V) (A := 0) fun _ _ => rfl⟩
  | insert i s hi ih =>
    have := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have a := h i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨a.add this.1, by rw [trOn_res, res_add a this.1, map_add, ← trOn_res, ← trOn_res, this.2]⟩
theorem trOn_one [FiniteDimensional ℂ V] : trOn V 1 = Module.finrank ℂ V := by
  rw [trOn_res, res_one, LinearMap.trace_one]
theorem trOn_le [FiniteDimensional ℂ V] (hU : U ≤ V) (h : ∀ y ∈ V, A y ∈ U) : trOn V A = trOn U A := by
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hU
  have a : PreservesSubmodule V A := fun y hy => hU (h y hy)
  have b : PreservesSubmodule U A := fun y hy => h y (hU hy)
  let q : V →ₗ[ℂ] U := A.restrict h
  rw [trOn_res, trOn_res, show res V A = Submodule.inclusion hU ∘ₗ q by ext y; simp [res_val a, q],
    LinearMap.trace_comp_comm', show q ∘ₗ Submodule.inclusion hU = res U A by ext y; simp [res_val b, q]]
theorem trOn_idem [FiniteDimensional ℂ V] (hU : U ≤ V) (hP : ∀ y ∈ V, P y ∈ U) (hP' : ∀ y ∈ U, P y = y) (b : PreservesSubmodule U B) :
    trOn V (B * P) = trOn U B := by
  rw [trOn_le (A := B * P) hU fun y hy => b (P y) (hP y hy)]
  exact trOn_congr fun y hy => by simp [hP' y hy]
theorem trOn_disj (hd : Disjoint V U) (h : ∀ y ∈ V, A y ∈ U) : trOn V A = 0 := by
  by_cases a : PreservesSubmodule V A
  · exact trOn_zero fun y hy => Submodule.disjoint_def.1 hd _ (a y hy) (h y hy)
  · exact dif_neg a
theorem trOn_map {Y' : Type} [AddCommGroup Y'] [Module ℂ Y'] (j : Y →ₗ[ℂ] Y') (hj : ∀ y ∈ V, j y = 0 → y = 0)
    {A' : Module.End ℂ Y'} (a : PreservesSubmodule V A) (h : ∀ y ∈ V, A' (j y) = j (A y)) : trOn (V.map j) A' = trOn V A := by
  have a' : PreservesSubmodule (V.map j) A' := by rintro _ ⟨y, hy, rfl⟩; exact ⟨_, a y hy, (h y hy).symm⟩
  let e : V ≃ₗ[ℂ] V.map j := .ofBijective (j.restrict (q := V.map j) fun y hy => Submodule.mem_map_of_mem hy) ⟨(injective_iff_map_eq_zero _).2
    fun y hy => Subtype.ext (hj _ y.2 (congrArg Subtype.val hy)), by rintro ⟨_, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩⟩
  rw [trOn_res, trOn_res, ← LinearMap.trace_conj' (res V A) e]
  congr 1
  ext z
  obtain ⟨y, rfl⟩ := e.surjective z
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, res_val a']
  show A' (j y) = j (res V A y)
  rw [res_val a, h _ y.2]
section multi
variable {R : Type} [Ring R] [Algebra ℂ R]
def TF (𝒜 : Set R) (a ε : R) (τ : ℂ) : Prop := a ∈ 𝒜 ∧ ε ∈ 𝒜 ∧
  ∀ f : R →ₗ[ℂ] ℂ, (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, f (x * y) = f (y * x)) → f a = τ * f ε
theorem multi {P : Type} (𝒜 : P → Set R) (a ε : P → R) (τ : P → ℂ) (𝒵 : Set R) (f : R →ₗ[ℂ] ℂ)
    (hZ : ∀ x ∈ 𝒵, ∀ y ∈ 𝒵, x * y ∈ 𝒵) (l : List P) (nd : l.Nodup) (h : ∀ p ∈ l, TF (𝒜 p) (a p) (ε p) (τ p) ∧ 𝒜 p ⊆ 𝒵)
    (hf : ∀ p ∈ l, ∀ x ∈ 𝒜 p, ∀ y ∈ 𝒵, f (x * y) = f (y * x))
    (hc : ∀ p ∈ l, ∀ q ∈ l, p ≠ q → ∀ x ∈ 𝒜 p, ∀ y ∈ 𝒜 q, Commute x y) :
    ∀ C ∈ 𝒵, (∀ p ∈ l, ∀ x ∈ 𝒜 p, Commute x C) →
      f ((l.map a).prod * C) = (l.map τ).prod * f ((l.map ε).prod * C) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro C hC cC
    have hp := h p List.mem_cons_self
    have nd' := List.nodup_cons.1 nd
    have m : ∀ {q}, q ∈ l → q ∈ p :: l := List.mem_cons_of_mem _
    have cm : ∀ b : P → R, (∀ q ∈ l, b q ∈ 𝒜 q) → ∀ x ∈ 𝒜 p, Commute x (l.map b).prod := fun b hb x hx =>
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact hc p List.mem_cons_self q (m hq) (fun e => nd'.1 (e ▸ hq)) x hx _ (hb q hq)
    have mz : ∀ b : P → R, (∀ q ∈ l, b q ∈ 𝒜 q) → (l.map b).prod * C ∈ 𝒵 := fun b hb => by
      have : ∀ l' : List P, (∀ q ∈ l', q ∈ l) → (l'.map b).prod * C ∈ 𝒵 := fun l' hl => by
        induction l' with
        | nil => simpa using hC
        | cons q l' i =>
          rw [List.map_cons, List.prod_cons, mul_assoc]
          have hq := hl q List.mem_cons_self
          exact hZ _ ((h q (m hq)).2 (hb q hq)) _ (i fun r hr => hl r (List.mem_cons_of_mem _ hr))
      exact this l fun _ h => h
    have ha : ∀ q ∈ l, a q ∈ 𝒜 q := fun q hq => (h q (m hq)).1.1
    have he : ∀ q ∈ l, ε q ∈ 𝒜 q := fun q hq => (h q (m hq)).1.2.1
    set D := (l.map a).prod * C
    have cD : ∀ x ∈ 𝒜 p, Commute x D := fun x hx => (cm a ha x hx).mul_right (cC p List.mem_cons_self x hx)
    have k := hp.1.2.2 (f ∘ₗ LinearMap.mulRight ℂ D) fun x hx y hy => by
      show f (x * y * D) = f (y * x * D)
      rw [mul_assoc, hf p List.mem_cons_self x hx _ (hZ _ (hp.2 hy) _ (mz a ha)), mul_assoc, ← (cD x hx).eq, mul_assoc]
    have k' : f (a p * D) = τ p * f (ε p * D) := k
    have i := ih nd'.2 (fun q hq => h q (m hq)) (fun q hq => hf q (m hq)) (fun q hq r hr => hc q (m hq) r (m hr))
      (ε p * C) (hZ _ (hp.2 hp.1.2.1) _ hC) fun q hq x hx =>
        (hc q (m hq) p List.mem_cons_self (fun e => nd'.1 (e ▸ hq)) x hx _ hp.1.2.1).mul_right (cC q (m hq) x hx)
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [k', ← mul_assoc (ε p), (cm a ha _ hp.1.2.1).eq, mul_assoc, i, ← mul_assoc _ (ε p), ← (cm ε he _ hp.1.2.1).eq,
      mul_assoc]
theorem TF_of_end_lift {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (Λ : Module.End ℂ D →ₗ[ℂ] R)
    (hΛ : ∀ x y, Λ (x * y) = Λ x * Λ y) (a ε : Module.End ℂ D) (hε : LinearMap.trace ℂ D ε = 1) :
    TF (Set.range Λ) (Λ a) (Λ ε) (LinearMap.trace ℂ D a) := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun f hf => by
  obtain ⟨c, hc⟩ := SimpleTraceFormula.SmoothConvolutionOperator.tau (f ∘ₗ Λ) fun x y => by
    simp only [LinearMap.comp_apply, hΛ]; exact hf _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  have h1 : f (Λ a) = _ := hc a
  have h2 : f (Λ ε) = _ := hc ε
  rw [h1, h2, hε]; ring⟩
end multi
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
variable {G : Type} [Group G] {M : Rp G}
def Eqv (M : Rp G) (f : Module.End ℂ M.Y) : Prop := ∀ g y, f (M.π g y) = M.π g (f y)
def IsInvariantSubmodule (M : Rp G) (Y : Submodule ℂ M.Y) : Prop := ∀ g, ∀ y ∈ Y, M.π g y ∈ Y
def Fn (M : Rp G) (D : Submodule ℂ M.Y) : Prop := ∀ f, Eqv M f → PreservesSubmodule D f
def Prj (M : Rp G) : Prop := ∀ Y, IsInvariantSubmodule M Y → ∃ p, Eqv M p ∧ (∀ y, p y ∈ Y) ∧ ∀ y ∈ Y, p y = y
def IsSemisimpleRepresentation₂ (M : Rp G) : Prop := Prj M ∧ ∀ Y, IsInvariantSubmodule M Y → Y ≠ ⊥ → ∃ N ≤ Y, IsIrreducibleSubrepresentation M N
variable {N N' Y D : Submodule ℂ M.Y} {f f' : Module.End ℂ M.Y}
theorem Eqv.mul (a : Eqv M f) (b : Eqv M f') : Eqv M (f * f') := fun g y => by simp [a g, b g]
theorem Eqv.one : Eqv M 1 := fun _ _ => rfl
theorem Eqv.equivariant_one_sub (a : Eqv M f) : Eqv M (1 - f) := fun g y => by simp [a g]
theorem IsInvariantSubmodule.map (h : IsInvariantSubmodule M Y) (a : Eqv M f) : IsInvariantSubmodule M (Y.map f) := by
  rintro g _ ⟨y, hy, rfl⟩; exact ⟨_, h g y hy, a g y⟩
theorem IsInvariantSubmodule.iSup {ι : Sort*} {Y : ι → Submodule ℂ M.Y} (h : ∀ i, IsInvariantSubmodule M (Y i)) : IsInvariantSubmodule M (⨆ i, Y i) := fun g y hy =>
  (iSup_le (a := (⨆ i, Y i).comap (M.π g)) fun i z hz => le_iSup Y i (h i g z hz)) hy
theorem mem_fx_iff₂ {J : Subgroup G} {y : M.Y} : y ∈ fx M J ↔ ∀ k ∈ J, M.π k y = y :=
  ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.1 k.2⟩
theorem finiteCondition_fixedVectors (J : Subgroup G) : Fn M (fx M J) := fun f a y hy => mem_fx_iff₂.2 fun k hk => by rw [← a, mem_fx_iff₂.1 hy k hk]
theorem irr_inj (h : IsIrreducibleSubrepresentation M N) (a : Eqv M f) (n : N.map f ≠ ⊥) : ∀ y ∈ N, f y = 0 → y = 0 := by
  rcases h.2.2 (N ⊓ LinearMap.ker f) inf_le_left (fun g y hy => ⟨h.2.1 g y hy.1, by
    have : f y = 0 := hy.2
    simp [a g, this]⟩) with e | e
  · exact fun y hy z => (Submodule.eq_bot_iff _).1 e y ⟨hy, z⟩
  · exact (n (LinearMap.le_ker_iff_map.1 (inf_eq_left.1 e))).elim
theorem irr_map (h : IsIrreducibleSubrepresentation M N) (a : Eqv M f) (n : N.map f ≠ ⊥) : IsIrreducibleSubrepresentation M (N.map f) :=
  ⟨n, IsInvariantSubmodule.map h.2.1 a, fun X hX iX => by
    rcases h.2.2 (N ⊓ X.comap f) inf_le_left (fun g y hy => ⟨h.2.1 g y hy.1, by
      have : f y ∈ X := hy.2
      show f _ ∈ X
      rw [a]; exact iX g _ this⟩) with e | e
    · refine .inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
      obtain ⟨y, hy, rfl⟩ := hX hx
      rw [(Submodule.eq_bot_iff _).1 e y ⟨hy, hx⟩, map_zero]
    · exact .inr (le_antisymm hX (Submodule.map_le_iff_le_comap.2 (inf_eq_left.1 e)))⟩
section top
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem finiteDimensional_fx_of_admissible (hM : SymplecticTransfer.Admis M.π) {J : Subgroup G} (hJ : IsOpen (J : Set G)) : FiniteDimensional ℂ (fx M J) := by
  obtain ⟨W, w, h⟩ := hM.2 J hJ
  exact Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => h y (mem_fx_iff₂.1 hy)
theorem prj (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hM : IsSmoothAdmissibleUnitarisable M) : Prj M := fun Y hY => by
  obtain ⟨ip, p1, p2, p3⟩ := hM.2.2
  have pd : LocalHarmonicAnalysis.PD ip := ⟨p1, p2⟩
  let Z : Submodule ℂ M.Y := ⨅ w ∈ Y, LinearMap.ker (ip w)
  have mZ : ∀ x, x ∈ Z ↔ ∀ w ∈ Y, ip w x = 0 := fun x => by simp [Z]
  have iZ : IsInvariantSubmodule M Z := fun g x hx => (mZ _).2 fun w hw => by
    rw [← LocalHarmonicAnalysis.rep_apply_rep_inv_apply (π := M.π) g w, p3]; exact (mZ _).1 hx _ (hY _ _ hw)
  have cp : IsCompl Y Z := ⟨Submodule.disjoint_def.2 fun x a b => pd.zero ((mZ _).1 b x a),
    codisjoint_iff_le_sup.2 fun x _ => by
      obtain ⟨J, ho, hc, hJ⟩ := lg.fix hM.1 x
      have := SymplecticTransfer.LB.fd_adm hM.2.1 ho
      have : FiniteDimensional ℂ (Y ⊓ SymplecticTransfer.LB.fx M.π J : Submodule ℂ M.Y) := Submodule.finiteDimensional_of_le inf_le_right
      obtain ⟨w, hw, e⟩ := LocalHarmonicAnalysis.compl hM.1 pd p3 hc hY hJ
      exact Submodule.mem_sup.2 ⟨w, hw.1, x - w, (mZ _).2 fun w' h => by rw [p2, e w' h, map_zero], by simp⟩⟩
  refine ⟨Y.subtype ∘ₗ Y.projectionOnto Z cp, fun g y => ?_, fun y => Subtype.prop _, fun y hy => by
    simpa using congrArg Subtype.val (Submodule.projectionOnto_apply_left cp ⟨y, hy⟩)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (codisjoint_iff_le_sup.1 cp.2 (Submodule.mem_top (x := y)))
  have l : ∀ y ∈ Y, (Y.projectionOnto Z cp y).1 = y := fun y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left cp ⟨y, hy⟩)
  have r : ∀ y ∈ Z, Y.projectionOnto Z cp y = 0 := fun y hy => Submodule.projectionOnto_apply_right cp ⟨y, hy⟩
  simp [l a ha, l _ (hY g a ha), r b hb, r _ (iZ g b hb)]
theorem ss (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hM : IsSmoothAdmissibleUnitarisable M) : IsSemisimpleRepresentation₂ M := ⟨prj lg hM, fun Y hY ne => by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨J, ho, -, hJ⟩ := lg.fix hM.1 y
  have := finiteDimensional_fx_of_admissible hM.2.1 ho
  let s : Set (Submodule ℂ M.Y) := {X | X ≤ Y ∧ IsInvariantSubmodule M X ∧ X ⊓ fx M J ≠ ⊥}
  obtain ⟨X, hX, mn⟩ := (measure fun X : Submodule ℂ M.Y => Module.finrank ℂ (X ⊓ fx M J : Submodule ℂ M.Y)).wf.has_min s
    ⟨Y, le_rfl, hY, (Submodule.ne_bot_iff _).2 ⟨y, ⟨hy, mem_fx_iff₂.2 hJ⟩, y0⟩⟩
  let N := sInf {X' | IsInvariantSubmodule M X' ∧ X ⊓ fx M J ≤ X'}
  have h1 : X ⊓ fx M J ≤ N := le_sInf fun _ h => h.2
  have h2 : N ≤ X := sInf_le ⟨hX.2.1, inf_le_left⟩
  refine ⟨N, h2.trans hX.1, fun e => hX.2.2 (le_bot_iff.1 (e ▸ h1)),
    fun g z hz => Submodule.mem_sInf.2 fun X' h => h.1 g z (Submodule.mem_sInf.1 hz X' h), fun N' le iN => ?_⟩
  by_cases e : N' ⊓ fx M J = ⊥
  · obtain ⟨p, a, b, c⟩ := prj lg hM N' iN
    have : N ≤ LinearMap.ker p := sInf_le ⟨fun g z hz => by
      have : p z = 0 := hz
      simp [a g, this], fun z hz => (Submodule.eq_bot_iff _).1 e _ ⟨b z, finiteCondition_fixedVectors J p a z hz.2⟩⟩
    exact .inl ((Submodule.eq_bot_iff _).2 fun z hz => (c z hz).symm.trans (this (le hz)))
  · have l : N' ⊓ fx M J ≤ X ⊓ fx M J := inf_le_inf_right _ (le.trans h2)
    have : FiniteDimensional ℂ (X ⊓ fx M J : Submodule ℂ M.Y) := Submodule.finiteDimensional_of_le inf_le_right
    have := Submodule.eq_of_le_of_finrank_le l (not_lt.1 (mn N' ⟨le.trans (h2.trans hX.1), iN, e⟩))
    exact .inr (le_antisymm le (sInf_le ⟨iN, this ▸ inf_le_left⟩))⟩
end top
theorem IsSemisimpleRepresentation₂.span (h : IsSemisimpleRepresentation₂ M) (hY : IsInvariantSubmodule M Y) : Y ≤ ⨆ N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ Y}, N.1 := by
  obtain ⟨p, a, b, c⟩ := h.1 _ (IsInvariantSubmodule.iSup fun N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ Y} => N.2.1.2.1)
  have l : (⨆ N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ Y}, N.1) ≤ Y := iSup_le fun N => N.2.2
  by_cases e : Y.map (1 - p) = ⊥
  · intro y hy
    have := (Submodule.eq_bot_iff _).1 e _ ⟨y, hy, rfl⟩
    rw [LinearMap.sub_apply, sub_eq_zero] at this
    exact (show y = p y from this) ▸ b y
  · obtain ⟨N, hN, iN⟩ := h.2 _ (hY.map a.equivariant_one_sub) e
    have l' : N ≤ Y := hN.trans (by rintro _ ⟨y, hy, rfl⟩; exact Y.sub_mem hy (l (b y)))
    refine (iN.1 ((Submodule.eq_bot_iff _).2 fun z hz => ?_)).elim
    obtain ⟨y, -, rfl⟩ := hN hz
    rw [← c _ (le_iSup (fun N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ Y} => N.1) ⟨N, iN, l'⟩ hz)]
    simp [c _ (b y)]
theorem IsSemisimpleRepresentation₂.span_fn (h : IsSemisimpleRepresentation₂ M) (hY : IsInvariantSubmodule M Y) (hD : Fn M D) : Y ⊓ D ≤ ⨆ N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ Y}, N.1 ⊓ D := by
  rintro y ⟨hy, hd⟩
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 (h.span hY hy)
  clear hy
  induction s using Finset.induction_on generalizing y with
  | empty => simp at hs; simp [hs]
  | insert N s _ ih =>
    rw [Finset.iSup_insert] at hs
    obtain ⟨p, a, b, c⟩ := h.1 _ (IsInvariantSubmodule.iSup fun N => IsInvariantSubmodule.iSup fun _ : N ∈ s => N.2.1.2.1)
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 hs
    have l : (⨆ N ∈ s, N.1) ≤ Y := iSup₂_le fun N _ => N.2.2
    have e : x + z = p (x + z) + (1 - p) x := by simp only [map_add, c z hz, LinearMap.sub_apply, Module.End.one_apply]; abel
    have d : (1 - p) x ∈ D := by simpa [c z hz] using hD _ a.equivariant_one_sub _ hd
    rw [e]
    refine Submodule.add_mem _ (ih (hD p a _ hd) (b _)) ?_
    by_cases n : N.1.map (1 - p) = ⊥
    · rw [(Submodule.eq_bot_iff _).1 n _ ⟨x, hx, rfl⟩]; exact Submodule.zero_mem _
    · exact le_iSup (fun N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ Y} => N.1 ⊓ D) ⟨_, irr_map N.2.1 a.equivariant_one_sub n, by
        rintro _ ⟨y, hy, rfl⟩; exact Y.sub_mem (N.2.2 hy) (l (b y))⟩ ⟨⟨x, hx, rfl⟩, d⟩
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
variable {G : Type} [Group G] {M : Rp G} {N N' N₀ Y D V : Submodule ℂ M.Y} {f f' B : Module.End ℂ M.Y}
def Cl (M : Rp G) (N : Submodule ℂ M.Y) : Submodule ℂ M.Y := ⨆ f : {f // Eqv M f}, N.map f.1
theorem le_cl : N ≤ Cl M N := le_iSup_of_le ⟨1, Eqv.one⟩ fun y hy => ⟨y, hy, rfl⟩
theorem cl_inv (h : IsInvariantSubmodule M N) : IsInvariantSubmodule M (Cl M N) := IsInvariantSubmodule.iSup fun f => h.map f.2
theorem cl_fn : Fn M (Cl M N) := fun f a y hy => (iSup_le (a := (Cl M N).comap f) fun f' => by
  rintro _ ⟨z, hz, rfl⟩
  exact le_iSup (fun f : {f // Eqv M f} => N.map f.1) ⟨f * f'.1, a.mul f'.2⟩ ⟨z, hz, rfl⟩) hy
theorem cl_le (h : N' ≤ Cl M N) : Cl M N' ≤ Cl M N := iSup_le fun f => by
  rintro _ ⟨z, hz, rfl⟩; exact cl_fn f.1 f.2 z (h hz)
theorem Fn.inf (a : Fn M D) (b : Fn M V) : Fn M (D ⊓ V) := fun f h => (a f h).inf (b f h)
theorem Prj.ext (h : Prj M) (hN : IsInvariantSubmodule M N) (e : Module.End ℂ M.Y) (he : ∀ g, ∀ y ∈ N, e (M.π g y) = M.π g (e y)) :
    ∃ f, Eqv M f ∧ ∀ y ∈ N, f y = e y := by
  obtain ⟨p, a, b, c⟩ := h N hN
  exact ⟨e * p, fun g y => by simp [a g, he g _ (b y)], fun y hy => by simp [c y hy]⟩
theorem Prj.inv (h : Prj M) (hN : IsIrreducibleSubrepresentation M N) (a : Eqv M f) (n : N.map f ≠ ⊥) : ∃ f', Eqv M f' ∧ ∀ y ∈ N, f' (f y) = y := by
  obtain ⟨l, hl⟩ := (f ∘ₗ N.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun y e =>
    Subtype.ext (irr_inj hN a n _ y.2 e))
  have k : ∀ y ∈ N, (l (f y)).1 = y := fun y hy => congrArg Subtype.val (LinearMap.congr_fun hl ⟨y, hy⟩)
  obtain ⟨f', a', e⟩ := h.ext (IsInvariantSubmodule.map hN.2.1 a) (N.subtype ∘ₗ l) (by
    rintro g _ ⟨y, hy, rfl⟩
    show (l _).1 = M.π g (l _).1
    rw [← a, k _ (hN.2.1 g y hy), k y hy])
  exact ⟨f', a', fun y hy => (e _ ⟨y, hy, rfl⟩).trans (k y hy)⟩
theorem Prj.of_le (h : Prj M) (hN : IsInvariantSubmodule M N) (hN' : IsIrreducibleSubrepresentation M N') (le : N' ≤ Cl M N) : ∃ f, Eqv M f ∧ N.map f = N' := by
  obtain ⟨p, a, b, c⟩ := h N' hN'.2.1
  by_contra! e
  have : Cl M N ≤ LinearMap.ker p := iSup_le fun f => by
    have := (hN'.2.2 _ (by rintro _ ⟨y, -, rfl⟩; exact b _) (hN.map (a.mul f.2))).resolve_right (e _ (a.mul f.2))
    rintro _ ⟨y, hy, rfl⟩
    exact (Submodule.eq_bot_iff _).1 this _ ⟨y, hy, rfl⟩
  exact hN'.1 ((Submodule.eq_bot_iff _).2 fun y hy => (c y hy).symm.trans (this (le hy)))
theorem Prj.cl_eq (h : Prj M) (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (le : N' ≤ Cl M N) : Cl M N' = Cl M N := by
  obtain ⟨f, a, rfl⟩ := h.of_le hN.2.1 hN' le
  obtain ⟨f', a', e⟩ := h.inv hN a hN'.1
  exact le_antisymm (cl_le le) (cl_le fun y hy => e y hy ▸ cl_fn f' a' _ (le_cl ⟨y, hy, rfl⟩))
theorem IsSemisimpleRepresentation₂.disj (h : IsSemisimpleRepresentation₂ M) (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (ne : Cl M N ≠ Cl M N') : Disjoint (Cl M N) (Cl M N') := by
  by_contra e
  obtain ⟨X, le, hX⟩ := h.2 (Cl M N ⊓ Cl M N') (fun g y hy => ⟨cl_inv hN.2.1 g y hy.1, cl_inv hN'.2.1 g y hy.2⟩)
    (fun z => e (disjoint_iff.2 z))
  exact ne ((h.1.cl_eq hN hX (le.trans inf_le_left)).symm.trans (h.1.cl_eq hN' hX (le.trans inf_le_right)))
theorem IsSemisimpleRepresentation₂.cover (h : IsSemisimpleRepresentation₂ M) (V : Submodule ℂ M.Y) [FiniteDimensional ℂ V] : ∃ C : Finset (Submodule ℂ M.Y),
    (∀ c ∈ C, ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N) ∧ V ≤ ⨆ c ∈ C, c := by
  have cp : IsCompactElement V := (Submodule.fg_iff_compact _).1 ((Submodule.fg_iff_finiteDimensional _).2 inferInstance)
  obtain ⟨t, ht, le⟩ := (CompleteLattice.isCompactElement_iff_exists_le_sSup_of_le_sSup _ _).1 cp
    {c | ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N} (le_top.trans ((h.span (Y := ⊤) fun _ _ _ => trivial).trans
      (iSup_le fun N => le_cl.trans (le_sSup ⟨_, N.2.1, rfl⟩))))
  exact ⟨t, fun c hc => ht hc, by simpa [Finset.sup_eq_iSup] using le⟩
theorem IsSemisimpleRepresentation₂.fin (h : IsSemisimpleRepresentation₂ M) (V : Submodule ℂ M.Y) [FiniteDimensional ℂ V] :
    {c | ∃ N, IsIrreducibleSubrepresentation M N ∧ N ⊓ V ≠ ⊥ ∧ c = Cl M N}.Finite := by
  obtain ⟨C, h1, h2⟩ := h.cover V
  refine C.finite_toSet.subset ?_
  rintro _ ⟨N, hN, ne, rfl⟩
  by_contra e
  obtain ⟨p, a, b, c⟩ := h.1 _ (cl_inv hN.2.1)
  have : (⨆ c ∈ C, c) ≤ LinearMap.ker p := iSup₂_le fun c hc y hy => by
    obtain ⟨N', hN', rfl⟩ := h1 c hc
    exact Submodule.disjoint_def.1 (h.disj hN hN' fun z => e (z ▸ hc)) _ (b y) (cl_fn p a y hy)
  exact ne ((Submodule.eq_bot_iff _).2 fun y hy => (c y (le_cl hy.1)).symm.trans (this (h2 hy.2)))
theorem IsSemisimpleRepresentation₂.split (h : IsSemisimpleRepresentation₂ M) (hV : Fn M V) [FiniteDimensional ℂ V] (hB : PreservesSubmodule V B)
    (m : ∀ N, IsIrreducibleSubrepresentation M N → ∃ N', IsIrreducibleSubrepresentation M N' ∧ ∀ y ∈ Cl M N ⊓ V, B y ∈ Cl M N') (C : Finset (Submodule ℂ M.Y))
    (h1 : ∀ c ∈ C, ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N) (h2 : V ≤ ⨆ c ∈ C, c) : trOn V B = ∑ c ∈ C, trOn (c ⊓ V) B := by
  have : ∀ c, ∃ p, c ∈ C → Eqv M p ∧ (∀ y, p y ∈ c) ∧ ∀ y ∈ c, p y = y := fun c => by
    by_cases hc : c ∈ C
    · obtain ⟨N, hN, rfl⟩ := h1 c hc
      exact (h.1 _ (cl_inv hN.2.1)).imp fun _ h _ => h
    · exact ⟨0, fun h => (hc h).elim⟩
  choose p hp using this
  have z : ∀ c ∈ C, ∀ N, IsIrreducibleSubrepresentation M N → c ≠ Cl M N → ∀ y ∈ Cl M N, p c y = 0 := fun c hc N hN ne y hy => by
    obtain ⟨N', hN', rfl⟩ := h1 c hc
    exact Submodule.disjoint_def.1 (h.disj hN' hN ne) _ ((hp _ hc).2.1 y) (cl_fn _ (hp _ hc).1 y hy)
  have s : (⨆ c ∈ C, c) ≤ LinearMap.eqLocus (∑ c ∈ C, p c) 1 := iSup₂_le fun c hc y hy => by
    show (∑ c ∈ C, p c) y = y
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem c hc, (hp c hc).2.2 y hy]
    intro c' hc' ne
    obtain ⟨N, hN, rfl⟩ := h1 c hc
    exact z c' hc' N hN ne y hy
  rw [trOn_congr (B := ∑ c ∈ C, B * p c) fun y hy => by
      rw [← Finset.mul_sum]; exact congrArg B (show _ = y from s (h2 hy)).symm,
    (trOn_sum C _ fun c hc => hB.mul (hV _ (hp c hc).1)).2]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨a, b, e⟩ := hp c hc
  obtain ⟨N, hN, rfl⟩ := h1 c hc
  obtain ⟨N', hN', k⟩ := m N hN
  by_cases q : Cl M N = Cl M N'
  · exact trOn_idem inf_le_right (fun y hy => ⟨b y, hV _ a y hy⟩) (fun y hy => e y hy.1) fun y hy => ⟨q ▸ k y hy, hB y hy.2⟩
  · rw [trOn_disj ((h.disj hN hN' q).mono_left inf_le_left) k,
      trOn_congr (B := (B * p (Cl M N)) * p (Cl M N)) fun y hy => by simp [e _ (b y)],
      trOn_comm (hB.mul (hV _ a)) (hV _ a)]
    exact trOn_zero fun y hy => z _ hc N' hN' q _ (k _ ⟨b y, hV _ a y hy⟩)
theorem IsSemisimpleRepresentation₂.split0 (h : IsSemisimpleRepresentation₂ M) (hV : Fn M V) [FiniteDimensional ℂ V] (hB : PreservesSubmodule V B)
    (m : ∀ N, IsIrreducibleSubrepresentation M N → ∃ N', IsIrreducibleSubrepresentation M N' ∧ ∀ y ∈ Cl M N ⊓ V, B y ∈ Cl M N')
    (z : ∀ N, IsIrreducibleSubrepresentation M N → trOn (Cl M N ⊓ V) B = 0) : trOn V B = 0 := by
  obtain ⟨C, h1, h2⟩ := h.cover V
  rw [h.split hV hB m C h1 h2]
  exact Finset.sum_eq_zero fun c hc => by obtain ⟨N, hN, rfl⟩ := h1 c hc; exact z N hN
theorem IsSemisimpleRepresentation₂.split1 (h : IsSemisimpleRepresentation₂ M) (hV : Fn M V) [FiniteDimensional ℂ V] (hB : PreservesSubmodule V B)
    (m : ∀ N, IsIrreducibleSubrepresentation M N → ∃ N', IsIrreducibleSubrepresentation M N' ∧ ∀ y ∈ Cl M N ⊓ V, B y ∈ Cl M N') (h0 : IsIrreducibleSubrepresentation M N₀)
    (z : ∀ N, IsIrreducibleSubrepresentation M N → Cl M N ≠ Cl M N₀ → trOn (Cl M N ⊓ V) B = 0) : trOn V B = trOn (Cl M N₀ ⊓ V) B := by
  obtain ⟨C, h1, h2⟩ := h.cover V
  have h1' : ∀ c ∈ insert (Cl M N₀) C, ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N := fun c hc => by
    rcases Finset.mem_insert.1 hc with e | e
    exacts [⟨_, h0, e⟩, h1 c e]
  rw [h.split hV hB m _ h1' (h2.trans (biSup_mono fun c hc => Finset.mem_insert_of_mem hc))]
  exact Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _) fun c hc ne => by
    obtain ⟨N, hN, rfl⟩ := h1' c hc; exact z N hN ne
theorem IsSemisimpleRepresentation₂.cl_span (h : IsSemisimpleRepresentation₂ M) (hV : Fn M V) (hN : IsIrreducibleSubrepresentation M N) {X : Submodule ℂ M.Y}
    (k : ∀ N', IsIrreducibleSubrepresentation M N' → Cl M N' = Cl M N → N' ⊓ V ≤ X) : Cl M N ⊓ V ≤ X :=
  (h.span_fn (cl_inv hN.2.1) hV).trans (iSup_le fun N' => k _ N'.2.1 (h.1.cl_eq hN N'.2.1 N'.2.2))
section tw
variable {I : Module.End ℂ M.Y} {θ : G → G} (hθ : ∀ g, θ (θ g) = g) (hI : ∀ g y, I (M.π g y) = M.π (θ g) (I y))
  (hII : ∀ y, I (I y) = y)
include hθ hI hII
theorem tw_irr (hN : IsIrreducibleSubrepresentation M N) : IsIrreducibleSubrepresentation M (N.map I) := by
  have iv : ∀ X, IsInvariantSubmodule M X → IsInvariantSubmodule M (X.map I) := by
    rintro X hX g _ ⟨y, hy, rfl⟩; exact ⟨_, hX (θ g) y hy, by rw [hI, hθ]⟩
  have mm : ∀ X : Submodule ℂ M.Y, (X.map I).map I = X := fun X => by
    rw [← Submodule.map_comp, show I ∘ₗ I = LinearMap.id from LinearMap.ext hII, Submodule.map_id]
  refine ⟨fun e => hN.1 (by rw [← mm N, e, Submodule.map_bot]), iv _ hN.2.1, fun X le hX => ?_⟩
  refine (hN.2.2 (X.map I) (mm N ▸ Submodule.map_mono le) (iv X hX)).imp (fun e => ?_) fun e => ?_
  · rw [← mm X, e, Submodule.map_bot]
  · rw [← mm X, e]
theorem tw_cl : ∀ y ∈ Cl M N, I y ∈ Cl M (N.map I) := fun y hy => (iSup_le (a := (Cl M (N.map I)).comap I) fun f => by
  rintro _ ⟨z, hz, rfl⟩
  have := cl_fn (N := N.map I) (I * f.1 * I) (fun g y => by simp [hI, f.2 _, hθ]) _ (le_cl ⟨z, hz, rfl⟩)
  simpa [hII] using this) hy
theorem tw_stable (h : IsSemisimpleRepresentation₂ M) (hN : IsIrreducibleSubrepresentation M N) {A : Module.End ℂ M.Y} (hA : ∀ y ∈ Cl M N ⊓ V, A y ∈ Cl M N)
    (ne : trOn (Cl M N ⊓ V) (I * A) ≠ 0) : ∃ k : Module.End ℂ M.Y,
    (∀ y ∈ N, k y ∈ N ∧ ∀ x, k (M.π x y) = M.π (θ x) (k y)) ∧ ∃ y ∈ N, k y ≠ 0 := by
  have i := tw_irr hθ hI hII hN
  have q : Cl M N = Cl M (N.map I) := by
    by_contra q
    exact ne (trOn_disj ((h.disj hN i q).mono_left inf_le_left) fun y hy => tw_cl hθ hI hII _ (hA y hy))
  obtain ⟨f, a, e⟩ := h.1.of_le i.2.1 hN (q ▸ le_cl)
  refine ⟨f * I, fun y hy => ⟨e ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩, fun x => by simp [hI, a _]⟩, ?_⟩
  by_contra! z
  refine hN.1 (e ▸ (Submodule.eq_bot_iff _).2 ?_)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact z y hy
end tw
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical TensorProduct
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
variable {Γ G : Type} [Group Γ] [Group G] {ρ : Rp Γ} {M : Rp G} {i : Γ →* G}
variable (ρ M i) in
def IntertwinersAlong : Submodule ℂ (ρ.Y →ₗ[ℂ] M.Y) where
  carrier := {j | ∀ a y, j (ρ.π a y) = M.π (i a) (j y)}
  zero_mem' a y := by simp
  add_mem' h h' a y := by simp [h a y, h' a y]
  smul_mem' c _ h a y := by simp [h a y]
variable (M i) in
def up (D : Submodule ℂ ρ.Y) : Submodule ℂ M.Y := ⨆ j : IntertwinersAlong ρ M i, D.map j.1
theorem mem_up {D : Submodule ℂ ρ.Y} {j} (hj : j ∈ IntertwinersAlong ρ M i) {u} (hu : u ∈ D) : j u ∈ up M i D :=
  le_iSup (fun j : IntertwinersAlong ρ M i => D.map j.1) ⟨j, hj⟩ ⟨u, hu, rfl⟩
theorem up_le {D : Submodule ℂ ρ.Y} {X : Submodule ℂ M.Y} (h : ∀ j ∈ IntertwinersAlong ρ M i, ∀ u ∈ D, j u ∈ X) : up M i D ≤ X :=
  iSup_le fun j => by rintro _ ⟨u, hu, rfl⟩; exact h _ j.2 u hu
theorem up_ext {D : Submodule ℂ ρ.Y} {Z : Type} [AddCommGroup Z] [Module ℂ Z] {f g : M.Y →ₗ[ℂ] Z}
    (h : ∀ j ∈ IntertwinersAlong ρ M i, ∀ u ∈ D, f (j u) = g (j u)) : ∀ y ∈ up M i D, f y = g y :=
  fun _ hy => up_le (X := LinearMap.eqLocus f g) h hy
theorem up_mono {D D' : Submodule ℂ ρ.Y} (h : D ≤ D') : up M i D ≤ up M i D' := up_le fun _ hj _ hu => mem_up hj (h hu)
def IsSchurIrreducible (ρ : Rp Γ) : Prop := SymplecticTransfer.Irred ρ.π ∧ ∀ T : Module.End ℂ ρ.Y, (∀ h x, T (ρ.π h x) = ρ.π h (T x)) → ∃ c : ℂ, ∀ x, T x = c • x
variable (ρ M i) in
structure Lift (Λ : Module.End ℂ ρ.Y →ₗ[ℂ] Module.End ℂ M.Y) : Prop where
  app : ∀ j ∈ IntertwinersAlong ρ M i, ∀ A u, Λ A (j u) = j (A u)
  mul : ∀ A B, Λ (A * B) = Λ A * Λ B
  ann : ∀ y ∈ up M i (⊤ : Submodule ℂ ρ.Y), ∃ U, y ∈ up M i U ∧ ∀ A, Λ A y = 0 → ∀ u ∈ U, A u = 0
theorem lift (h : IsSchurIrreducible ρ) : ∃ Λ, Lift ρ M i Λ := by
  let ev : IntertwinersAlong ρ M i ⊗[ℂ] ρ.Y →ₗ[ℂ] M.Y := TensorProduct.lift (IntertwinersAlong ρ M i).subtype
  let b := Module.Basis.ofVectorSpace ℂ (IntertwinersAlong ρ M i)
  have inj : LinearMap.ker ev = ⊥ := LinearMap.ker_eq_bot'.2 fun t ht => by
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b t
    have : ∀ a, c a = 0 := fun a => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
      have : ∑ a ∈ c.support, φ (c a) • b a = 0 := Subtype.ext (LinearMap.ext fun u => by
        obtain ⟨r, hr, e⟩ := SymplecticTransfer.GenericIrreducibility.dens ρ.π h.1.1 h.1.2 h.2 (φ.smulRight u) (c.support.image c)
        obtain ⟨r', hr'⟩ : ∃ r' : Module.End ℂ M.Y, ∀ j ∈ IntertwinersAlong ρ M i, ∀ u, r' (j u) = j (r u) := by
          clear e
          induction hr using Submodule.span_induction with
          | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨M.π (i g), fun j hj u => (hj g u).symm⟩
          | zero => exact ⟨0, by simp⟩
          | add _ _ _ _ a b => obtain ⟨x, a⟩ := a; obtain ⟨y, b⟩ := b; exact ⟨x + y, fun j hj u => by simp [a j hj, b j hj]⟩
          | smul c _ _ a => obtain ⟨x, a⟩ := a; exact ⟨c • x, fun j hj u => by simp [a j hj]⟩
        have := congrArg r' ht
        simp only [Finsupp.sum, map_sum, map_zero, ev, TensorProduct.lift.tmul, Submodule.subtype_apply] at this
        rw [Finset.sum_congr rfl fun a ha => by
          rw [hr' _ (b a).2, ← e _ (Finset.mem_image_of_mem c ha), LinearMap.smulRight_apply, map_smul]] at this
        simpa using this)
      by_cases ha : a ∈ c.support
      · exact linearIndependent_iff'.1 b.linearIndependent _ _ this a ha
      · rw [Finsupp.notMem_support_iff.1 ha, map_zero]
    rw [show c = 0 from Finsupp.ext this]; simp
  obtain ⟨s, hs⟩ : ∃ s : M.Y →ₗ[ℂ] IntertwinersAlong ρ M i ⊗[ℂ] ρ.Y, s ∘ₗ ev = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (K := ℂ) (V := IntertwinersAlong ρ M i ⊗[ℂ] ρ.Y) (V' := M.Y) ev (by exact inj)
  have hs' : ∀ t, s (ev t) = t := LinearMap.congr_fun hs
  let Λ : Module.End ℂ ρ.Y →ₗ[ℂ] Module.End ℂ M.Y :=
    { toFun A := ev ∘ₗ A.lTensor _ ∘ₗ s
      map_add' A B := by ext; simp
      map_smul' c A := by ext; simp }
  have hΛ : ∀ A t, Λ A (ev t) = ev (A.lTensor _ t) := fun A t => by simp [Λ, hs']
  refine ⟨Λ, fun j hj A u => hΛ A (⟨j, hj⟩ ⊗ₜ u), fun A B => LinearMap.ext fun y => ?_, fun y hy => ?_⟩
  · show ev _ = Λ A (ev _)
    rw [hΛ]; simp [LinearMap.lTensor_mul]
  · obtain ⟨t, rfl⟩ := up_le (X := LinearMap.range ev) (fun j hj u _ => ⟨⟨j, hj⟩ ⊗ₜ u, rfl⟩) hy
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b t
    refine ⟨Submodule.span ℂ (Set.range c), ?_, fun A hA u hu => ?_⟩
    · simp only [Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun a _ => mem_up (b a).2 (Submodule.subset_span ⟨a, rfl⟩)
    · rw [hΛ] at hA
      have e := LinearMap.ker_eq_bot'.1 inj _ hA
      have := TensorProduct.sum_tmul_basis_left_eq_zero b (c.mapRange A (map_zero A)) (by
        rw [Finsupp.sum_mapRange_index (by simp), ← e]; simp [Finsupp.sum])
      refine (Submodule.span_le (p := LinearMap.ker A)).2 ?_ hu
      rintro _ ⟨a, rfl⟩
      simpa using DFunLike.congr_fun this a
variable {Λ : Module.End ℂ ρ.Y →ₗ[ℂ] Module.End ℂ M.Y} (L : Lift ρ M i Λ)
include L
theorem Lift.act (g) : ∀ y ∈ up M i (⊤ : Submodule ℂ ρ.Y), Λ (ρ.π g) y = M.π (i g) y :=
  up_ext fun j hj u _ => by rw [L.app j hj, hj]
theorem Lift.one : ∀ y ∈ up M i (⊤ : Submodule ℂ ρ.Y), Λ 1 y = y :=
  up_ext (g := LinearMap.id) fun j hj u _ => L.app j hj _ _
theorem Lift.maps {A} {D D' : Submodule ℂ ρ.Y} (h : ∀ u ∈ D, A u ∈ D') : ∀ y ∈ up M i D, Λ A y ∈ up M i D' := fun _ hy =>
  up_le (X := (up M i D').comap (Λ A)) (fun j hj u hu => by
    show Λ A _ ∈ up M i D'
    rw [L.app j hj]; exact mem_up hj (h u hu)) hy
theorem Lift.congr {A B} {D : Submodule ℂ ρ.Y} (h : ∀ u ∈ D, A u = B u) : ∀ y ∈ up M i D, Λ A y = Λ B y :=
  up_ext fun j hj u hu => by rw [L.app j hj, L.app j hj, h u hu]
theorem Lift.comm {X : Module.End ℂ M.Y} (hX : ∀ g y, X (M.π (i g) y) = M.π (i g) (X y)) (A) :
    ∀ y ∈ up M i (⊤ : Submodule ℂ ρ.Y), X (Λ A y) = Λ A (X y) :=
  up_ext (f := X * Λ A) (g := Λ A * X) fun j hj u _ => by
    have := L.app (X ∘ₗ j) (fun a y => by simp [hj a y, hX]) A u
    simp only [Module.End.mul_apply, L.app j hj]; exact this.symm
theorem Lift.tw {X : Module.End ℂ M.Y} {θ : Γ → Γ} (hX : ∀ g y, X (M.π (i g) y) = M.π (i (θ g)) (X y))
    {κ : Module.End ℂ ρ.Y} (hκ : ∀ g y, κ (ρ.π (θ g) y) = ρ.π g (κ y)) (hθ : ∀ g, θ (θ g) = g) (kk : ∀ y, κ (κ y) = y) (A) :
    ∀ y ∈ up M i (⊤ : Submodule ℂ ρ.Y), X (Λ A y) = Λ (κ * A * κ) (X y) :=
  up_ext (f := X * Λ A) (g := Λ (κ * A * κ) * X) fun j hj u _ => by
    have := L.app (X ∘ₗ j ∘ₗ κ) (fun a y => by
      have := hκ (θ a) y
      rw [hθ] at this
      simp [this, hj _ _, hX, hθ]) (κ * A * κ) (κ u)
    simp only [LinearMap.comp_apply, kk, Module.End.mul_apply] at this
    simp only [Module.End.mul_apply, L.app j hj, this]
theorem Lift.mem_up {y} (hy : y ∈ up M i (⊤ : Submodule ℂ ρ.Y)) {D : Submodule ℂ ρ.Y}
    (h : ∀ u, (∀ A, Λ A y = 0 → A u = 0) → u ∈ D) : y ∈ up M i D := by
  obtain ⟨U, h1, h2⟩ := L.ann y hy
  exact up_mono (fun u hu => h u fun A hA => h2 A hA u hu) h1
theorem Lift.fx {J : Subgroup Γ} {y} (hy : y ∈ up M i (⊤ : Submodule ℂ ρ.Y)) :
    y ∈ up M i (fx ρ J) ↔ ∀ k ∈ J, M.π (i k) y = y := ⟨fun h k hk =>
  up_ext (f := M.π (i k)) (g := LinearMap.id) (fun j hj u hu => by rw [← hj, mem_fx_iff₂.1 hu k hk]; rfl) y h, fun h =>
  L.mem_up hy fun u hu => mem_fx_iff₂.2 fun k hk => sub_eq_zero.1 (hu (ρ.π k - 1) (by
    rw [map_sub, LinearMap.sub_apply, L.act _ _ hy, L.one _ hy, h k hk, sub_self]))⟩
theorem Lift.ne {y} (hy : y ∈ up M i (⊤ : Submodule ℂ ρ.Y)) (y0 : y ≠ 0) {u₀ : ρ.Y} (h0 : u₀ ≠ 0) :
    ∃ φ : ρ.Y →ₗ[ℂ] ℂ, Λ (φ.smulRight u₀) y ≠ 0 := by
  by_contra! e
  have := L.mem_up hy (D := ⊥) fun u hu => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
    simpa [h0] using hu _ (e φ)
  exact y0 (up_le (X := ⊥) (fun j _ u hu => by simp [show u = 0 from hu]) this)
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
variable {Γ G : Type} [Group Γ] [Group G]
def hkL (ρ : Rp G) (J : Subgroup G) (t : G) : Module.End ℂ ρ.Y := ∑ᶠ c ∈ dc J t, ρ.π c.out
def Fin' (J : Subgroup G) : Prop := ∀ t, (dc J t).Finite
variable {ρ ρ' M : Rp G} {J : Subgroup G} (hJ : Fin' J) {X : Type} {Λ : Set X} {t : X → G} {χ : X → ℂ}
section
include hJ
theorem hk_eq (g y) : hk ρ J g y = hkL ρ J g y := by
  rw [hk, hkL, finsum_mem_eq_finite_toFinset_sum _ (hJ g), finsum_mem_eq_finite_toFinset_sum _ (hJ g), LinearMap.sum_apply]
theorem hkL_stable_fx (g) : PreservesSubmodule (fx ρ J) (hkL ρ J g) := fun y hy => hk_eq hJ g y ▸ InertHeckeOperators.hecke_mem_fx ρ hy (hJ g)
theorem map_hkL_of_intertwines (j : ρ.Y →ₗ[ℂ] ρ'.Y) {y} (g) (h : ∀ a, j (ρ.π a y) = ρ'.π a (j y)) : j (hkL ρ J g y) = hkL ρ' J g (j y) := by
  simp only [hkL, finsum_mem_eq_finite_toFinset_sum _ (hJ g), LinearMap.sum_apply, map_sum, h]
theorem hkL_stable_of_isInvariantSubmodule {Y : Submodule ℂ ρ.Y} (h : IsInvariantSubmodule ρ Y) (g) : PreservesSubmodule Y (hkL ρ J g) := fun y hy => by
  simp only [hkL, finsum_mem_eq_finite_toFinset_sum _ (hJ g), LinearMap.sum_apply]
  exact Y.sum_mem fun c _ => h _ y hy
theorem mem_gen {y} : y ∈ gen ρ J Λ t χ ↔ y ∈ fx ρ J ∧ ∀ x ∈ Λ, ∃ m : ℕ, ((hkL ρ J (t x) - χ x • 1) ^ m) y = 0 := by
  have e : ∀ x m y, (fun y => hk ρ J (t x) y - χ x • y)^[m] y = ((hkL ρ J (t x) - χ x • 1) ^ m) y := fun x m y => by
    rw [Module.End.pow_apply]; congr 1; ext y; simp [hk_eq hJ]
  have a : ∀ x, χ x • (1 : Module.End ℂ ρ.Y) = algebraMap ℂ _ (χ x) := fun x => (Algebra.algebraMap_eq_smul_one _).symm
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨h.1, by simpa only [e] using h.2⟩⟩
  have := (Submodule.span_le (p := fx ρ J ⊓ ⨅ x ∈ Λ, (hkL ρ J (t x)).maxGenEigenspace (χ x))).2 (fun y hy => ⟨hy.1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
    simpa only [e] using hy.2⟩) h
  exact ⟨this.1, by simpa only [SetLike.mem_coe, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace] using this.2⟩
theorem gen_le : gen ρ J Λ t χ ≤ fx ρ J := fun _ h => ((mem_gen hJ).1 h).1
end
theorem pow_map {Y Y' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y'] (j : Y →ₗ[ℂ] Y')
    {V : Submodule ℂ Y} {A : Module.End ℂ Y} {A' : Module.End ℂ Y'} (hV : PreservesSubmodule V A) (h : ∀ y ∈ V, j (A y) = A' (j y)) (c : ℂ)
    (m : ℕ) : ∀ y ∈ V, j (((A - c • 1) ^ m) y) = ((A' - c • 1) ^ m) (j y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro y hy
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih ((A - c • 1) y) (V.sub_mem (hV y hy) (V.smul_mem _ hy))]
    simp [h y hy]
include hJ
theorem gen_map (j : ρ.Y →ₗ[ℂ] ρ'.Y) (h : ∀ a y, j (ρ.π a y) = ρ'.π a (j y)) {y} (hy : y ∈ gen ρ J Λ t χ) :
    j y ∈ gen ρ' J Λ t χ := by
  rw [mem_gen hJ] at hy ⊢
  refine ⟨mem_fx_iff₂.2 fun k hk => by rw [← h, mem_fx_iff₂.1 hy.1 k hk], fun x hx => (hy.2 x hx).imp fun m e => ?_⟩
  rw [← pow_map j (V := ⊤) (fun _ _ => trivial) (fun y _ => map_hkL_of_intertwines hJ j _ fun a => h a y) _ _ _ trivial, e, map_zero]
theorem gen_inj (j : ρ.Y →ₗ[ℂ] ρ'.Y) (h : ∀ a y, j (ρ.π a y) = ρ'.π a (j y)) (hj : Function.Injective j) {y}
    (hy : j y ∈ gen ρ' J Λ t χ) : y ∈ gen ρ J Λ t χ := by
  rw [mem_gen hJ] at hy ⊢
  refine ⟨mem_fx_iff₂.2 fun k hk => hj (by rw [h, mem_fx_iff₂.1 hy.1 k hk]), fun x hx => (hy.2 x hx).imp fun m e => hj ?_⟩
  rw [pow_map j (V := ⊤) (fun _ _ => trivial) (fun y _ => map_hkL_of_intertwines hJ j _ fun a => h a y) _ _ _ trivial, e, map_zero]
theorem fn_gen : Fn M (gen M J Λ t χ) := fun f a y hy => gen_map hJ f a hy
theorem st_gen {A : Module.End ℂ ρ.Y} (a : PreservesSubmodule (fx ρ J) A)
    (h : ∀ x ∈ Λ, ∀ y ∈ fx ρ J, A (hkL ρ J (t x) y) = hkL ρ J (t x) (A y)) : PreservesSubmodule (gen ρ J Λ t χ) A := fun y hy => by
  rw [mem_gen hJ] at hy ⊢
  refine ⟨a y hy.1, fun x hx => (hy.2 x hx).imp fun m e => ?_⟩
  rw [← pow_map A (hkL_stable_fx hJ _) (h x hx) _ _ _ hy.1, e, map_zero]
omit hJ
theorem hkL_twist_automorphism (hJ : Fin' J) (θ : G →* G) (hθ : ∀ g, θ (θ g) = g) (θJ : ∀ g ∈ J, θ g ∈ J) {k : Module.End ℂ ρ.Y}
    (hk : ∀ g y, k (ρ.π g y) = ρ.π (θ g) (k y)) : PreservesSubmodule (fx ρ J) k ∧
    ∀ g, ∀ y ∈ fx ρ J, k (hkL ρ J g y) = hkL ρ J (θ g) (k y) := by
  have s : PreservesSubmodule (fx ρ J) k := fun y hy => mem_fx_iff₂.2 fun g hg => by rw [← hθ g, ← hk, mem_fx_iff₂.1 hy _ (θJ g hg)]
  refine ⟨s, fun g y hy => ?_⟩
  have iff : ∀ a, θ a ∈ J ↔ a ∈ J := fun a => ⟨fun h => hθ a ▸ θJ _ h, θJ a⟩
  have := (hJ g).to_subtype
  have := Fintype.ofFinite (dc J g)
  rw [← hk_eq hJ, ← hk_eq hJ, InertHeckeOperators.hk_eq ρ (θ g) (fun c : dc J g => θ c.1.out) _ _ (s y hy), UnitaryBaseChange.hk,
    ← finsum_set_coe_eq_finsum_mem]
  · simp only [finsum_eq_sum_of_fintype, map_sum, hk]
  · intro a b h
    simp only [QuotientGroup.eq, ← map_inv, ← map_mul, iff] at h
    exact Subtype.ext (by simpa using QuotientGroup.eq.2 h)
  · ext c; constructor
    · rintro ⟨⟨_, u, hu, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (u * g)
      exact ⟨θ u, θJ u hu, by simp only [hk, QuotientGroup.eq, ← map_inv, ← map_mul, iff]; simp [mul_assoc]⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (θ u * g)
      refine ⟨⟨_, θ u, θJ u hu, rfl⟩, ?_⟩
      conv_rhs => rw [← hθ u]
      simp only [hk, QuotientGroup.eq, ← map_inv, ← map_mul, iff]; simp [mul_assoc]
section lift
variable {σ : Rp Γ} {i : Γ →* G} {Λ₀ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ M.Y} (L : Lift σ M i Λ₀) {Jv : Subgroup Γ}
abbrev rs (M : Rp G) (i : Γ →* G) : Rp Γ := ⟨M.Y, M.π.comp i⟩
include L
theorem Lift.hk (hv : Fin' Jv) (g) : ∀ y ∈ up M i (⊤ : Submodule ℂ σ.Y), Λ₀ (hkL σ Jv g) y = hkL (rs M i) Jv g y :=
  up_ext fun j hj u _ => by rw [L.app j hj]; exact map_hkL_of_intertwines (ρ' := rs M i) hv j g fun a => hj a u
theorem Lift.pow (A : Module.End ℂ σ.Y) (c : ℂ) (m : ℕ) : ∀ y ∈ up M i (⊤ : Submodule ℂ σ.Y),
    Λ₀ ((A - c • 1) ^ m) y = ((Λ₀ A - c • 1) ^ m) y := up_ext fun j hj u _ => by
  rw [L.app j hj]
  exact pow_map j (V := ⊤) (fun _ _ => trivial) (fun y _ => (L.app j hj A y).symm) _ _ _ trivial
omit L in
def restrictedGenHeckeEigenspace (M : Rp G) (i : Γ →* G) (Jv : Subgroup Γ) (Λ : Set X) (s : X → Γ) (χ : X → ℂ) : Submodule ℂ M.Y :=
  gen (rs M i) Jv Λ s χ
omit L in
def hkR (M : Rp G) (i : Γ →* G) (Jv : Subgroup Γ) (g : Γ) : Module.End ℂ M.Y := hkL (rs M i) Jv g
omit L in
theorem mem_restrictedGenHeckeEigenspace (hv : Fin' Jv) {s : X → Γ} {y} : y ∈ restrictedGenHeckeEigenspace M i Jv Λ s χ ↔ (∀ k ∈ Jv, M.π (i k) y = y) ∧
    ∀ x ∈ Λ, ∃ m : ℕ, ((hkR M i Jv (s x) - χ x • 1) ^ m) y = 0 :=
  (mem_gen (ρ := rs M i) hv).trans (and_congr_left' (mem_fx_iff₂ (M := rs M i)))
theorem Lift.gen (hv : Fin' Jv) {s : X → Γ} {y} (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y)) :
    y ∈ up M i (UnitaryBaseChange.gen σ Jv Λ s χ) ↔ y ∈ restrictedGenHeckeEigenspace M i Jv Λ s χ := by
  have k : ∀ j ∈ IntertwinersAlong σ M i, ∀ u ∈ UnitaryBaseChange.gen σ Jv Λ s χ, j u ∈ restrictedGenHeckeEigenspace M i Jv Λ s χ := fun j hj u hu =>
    gen_map (ρ := σ) (ρ' := rs M i) hv j hj hu
  refine ⟨fun h => up_le k h, fun h' => ?_⟩
  have h := (mem_restrictedGenHeckeEigenspace hv).1 h'
  refine L.mem_up hy fun u hu => (mem_gen hv).2 ⟨mem_fx_iff₂.2 fun k hk => sub_eq_zero.1 (hu (σ.π k - 1) (by
    rw [map_sub, LinearMap.sub_apply, L.act _ _ hy, L.one _ hy, h.1 k hk, sub_self])),
    fun x hx => (h.2 x hx).imp fun m e => hu _ ?_⟩
  rw [L.pow _ _ _ _ hy]
  have := pow_map (LinearMap.id : M.Y →ₗ[ℂ] M.Y) (V := up M i (⊤ : Submodule ℂ σ.Y)) (A := Λ₀ (hkL σ Jv (s x)))
    (A' := hkR M i Jv (s x)) (L.maps fun _ _ => trivial) (L.hk hv _) (χ x) m y hy
  exact this.trans e
end lift
end UnitaryBaseChange.UnitaryDescentAscent
end
end
