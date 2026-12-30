import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GluingCocyclesOnGraphOfGroups
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedSurfaceGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Function
open AnabelianReciprocityLaw (surfaceWord)

variable {p g n : ℕ} [Fact p.Prime] {D I J X B : Type} [Group D] [MulAction D X] [AddCommGroup B] [Module ℤ_[p] B]
  {c : D → X → ℤ_[p]} {μ : (X → ℤ_[p]) →ₗ[ℤ_[p]] B}

variable (D) in
def IsBalanced [Fintype J] [Fintype X] (m : J → X → ℤ_[p]) : Prop :=
  ∀ f : X → ℤ_[p], (∀ (x : D) ξ, f (x • ξ) = f ξ) → ∑ j, ∑ ξ, f ξ * m j ξ = 0

namespace FoxCalculus₄

variable (D μ) in
def stabilizer : Subgroup D where
  carrier := {x | ∀ m : X → ℤ_[p], μ (fun ξ => m (x • ξ)) = μ m}
  one_mem' := by simp
  mul_mem' {x y} hx hy m := by simpa [mul_smul] using (hy fun ξ => m (x • ξ)).trans (hx m)
  inv_mem' {x} hx m := by simpa using (hx fun ξ => m (x⁻¹ • ξ)).symm

theorem sum_eq_zero [Fintype J] [Fintype X] {m : J → X → ℤ_[p]} (hm : IsBalanced D m) (h : ∀ x, x ∈ stabilizer D μ) :
    ∑ j, μ (m j) = 0 := by
  classical
  let f (ξ : X) := μ fun η => if ξ = η then 1 else 0
  have hf (x : D) (ξ) : f (x • ξ) = f ξ := (h x _).symm.trans (by simp [f])
  rw [← map_sum, μ.pi_apply_eq_sum_univ, ← Finset.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem f]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := hm (fun ξ => if f ξ = b then 1 else 0) (by simp [hf])
  rw [Finset.sum_comm] at this
  rw [← zero_smul ℤ_[p] b, ← this, Finset.sum_smul, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ξ _ => by by_cases e : f ξ = b <;> simp_all [f]

variable [TopologicalSpace D]

section
variable (hc : IsCocycle c)
include hc

theorem apply_mul {x y : D} (h : c x = 0 ∨ y ∈ stabilizer D μ) : μ (c (x * y)) = μ (c x) + μ (c y) := by
  rw [show c (x * y) = (fun ξ => c x (y • ξ)) + c y from funext (hc.map_mul x y), map_add, add_left_inj]
  exact h.elim (fun h => by rw [h]; rfl) (· _)

theorem apply_prod {l : List D} (h : l.Pairwise fun x y => c x = 0 ∨ y ∈ stabilizer D μ) :
    μ (c l.prod) = (l.map fun x => μ (c x)).sum := by
  induction h with
  | nil => simpa using apply_mul hc (μ := μ) (x := 1) (.inr (one_mem _))
  | cons h _ ih =>
    rw [List.prod_cons, apply_mul hc (or_iff_not_imp_left.2 fun ne => list_prod_mem fun y hy => (h y hy).resolve_left ne), ih]
    rfl

theorem apply_commutator (x y : D) : c (x * y * x⁻¹ * y⁻¹) =
    (fun ξ => c x (y • x⁻¹ • y⁻¹ • ξ) + c y (x⁻¹ • y⁻¹ • ξ)) - fun ξ => c x (x⁻¹ • y⁻¹ • ξ) + c y (y⁻¹ • ξ) := by
  ext ξ
  simp only [hc.map_mul, hc.apply_inv, Pi.sub_apply]
  ring

theorem relation {w : Fin g → D} {d : Fin n → D} (h : (List.ofFn w).prod * (List.ofFn d).prod = 1)
    (hw : ∀ i j, i < j → c (w i) = 0 ∨ w j ∈ stabilizer D μ) (hd : ∀ i j, i < j → c (d i) = 0 ∨ d j ∈ stabilizer D μ)
    (hwd : ∀ i j, c (w i) = 0 ∨ d j ∈ stabilizer D μ) : ∑ i, μ (c (w i)) + ∑ i, μ (c (d i)) = 0 := by
  have := apply_prod hc (List.pairwise_append.2 ⟨List.pairwise_ofFn.2 hw, List.pairwise_ofFn.2 hd, by simpa using hwd⟩)
  rw [List.prod_append, h] at this
  simpa [List.sum_ofFn] using this.symm.trans (apply_prod hc .nil)

end

variable [Finite X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul D X]

theorem isClosed_stabilizer : IsClosed (stabilizer D μ : Set D) :=
  have : Continuous fun (x : D) (ξ : X) => x • ξ := by fun_prop
  ((isClosed_discrete {s : X → X | ∀ m, μ (m ∘ s) = μ m}).preimage this :)

variable [IsTopologicalGroup D]

theorem exists_translate {power : Multiplicative ℤ_[p] →* D} (cont : Continuous power) {u : ℤ_[p]} {d : D}
    (conj : IsConj (power (.ofAdd u)) d) (h : power (.ofAdd 1) ∈ stabilizer D μ) :
    ∃ ν : (X → ℤ_[p]) →ₗ[ℤ_[p]] B, (∃ γ : D, ∀ m, ν m = μ fun ξ => m (γ • ξ)) ∧ d ∈ stabilizer D ν ∧
      ∀ c : D → X → ℤ_[p], IsCocycle c → ν (c d) = u • μ (c (power (.ofAdd 1))) := by
  obtain ⟨γ, rfl⟩ := isConj_iff.1 conj
  have mem := procyclicSubgroup_le isClosed_stabilizer h (power_mem_procyclicSubgroup cont (one_dvd u))
  refine ⟨μ ∘ₗ .funLeft _ _ (γ • ·), ⟨γ, fun _ => rfl⟩, fun m => ?_, fun c hc => ?_⟩
  · simpa [LinearMap.funLeft, comp_def, mul_smul] using mem fun ξ => m (γ • ξ)
  trans μ (c (γ * power (.ofAdd u)) - c γ)
  · exact congrArg μ (funext fun ξ => by simp [hc.map_mul, hc.apply_inv, sub_eq_add_neg])
  rw [map_sub, apply_mul hc (.inr mem), add_sub_cancel_left, ← map_smul, ← LinearMap.sub_mem_ker_iff]
  refine PadicInt.denseRange_natCast.induction_on u
    ((Submodule.isCompact_of_fg (IsNoetherian.noetherian (LinearMap.ker μ))).isClosed.preimage
      ((hc.continuous.comp (cont.comp continuous_ofAdd)).sub (continuous_id.smul continuous_const))) fun k => ?_
  rw [LinearMap.sub_mem_ker_iff, map_smul, Nat.cast_smul_eq_nsmul, ← nsmul_one, ofAdd_nsmul, map_pow]
  simpa using apply_prod hc (μ := μ) (List.pairwise_replicate (n := k).2 (.inr (.inr h)))

variable [CompactSpace D] [TotallyDisconnectedSpace D]

omit [Finite X] in
theorem exists_values {x : I → D} (h : IsFreeBasis p x) (m : I → X → ℤ_[p]) :
    ∃ c : D → X → ℤ_[p], IsCocycle c ∧ ∀ i, c (x i) = m i := by
  obtain ⟨f, hf⟩ := h.exists_lift (Wreath.isProPGroup (X := X) h.1 fun a : ℤ_[p] => by
    simpa using (ProP.Generic.tendsto_pow p).mul_const a) fun i => ⟨m i, x i⟩
  have right : ∀ γ, (f γ).right = γ := h.mem_of_isClosed ((Wreath.rightHom.comp f.toMonoidHom).eqLocus (.id D))
    (isClosed_eq (Wreath.continuous_right.comp (map_continuous f)) continuous_id) fun i => congrArg Wreath.right (congrFun hf i)
  exact ⟨fun γ => (f γ).left, ⟨Wreath.continuous_left.comp (map_continuous f), by simp [right]⟩,
    fun i => congrArg (·.left) (congrFun hf i)⟩

theorem eq_of_relation {a b : Fin g → D} {d : Fin (n + 1) → D} (h : IsProSurfacePresentation p a b d)
    {ν : Fin (n + 1) → (X → ℤ_[p]) →ₗ[ℤ_[p]] B} (mem : ∀ i, d i ∈ stabilizer D (ν i))
    (sum : ∀ c : D → X → ℤ_[p], IsCocycle c → ∑ i, ν i (c (d i)) = 0) :
    ∃ μ, (∀ i, ν i = μ) ∧ ∀ x, x ∈ stabilizer D μ := by
  have free := Punctured.isFreeBasis h
  have values (u v : Fin g → X → ℤ_[p]) (w : Fin (n + 1) → X → ℤ_[p]) : ∃ c : D → X → ℤ_[p], IsCocycle c ∧
      (∀ i, c (a i) = u i) ∧ (∀ i, c (b i) = v i) ∧ ∀ i ≠ .last n, c (d i) = w i :=
    (exists_values free (Sum.elim u (Sum.elim v (Fin.init w)))).imp fun c ⟨hc, e⟩ =>
      ⟨hc, fun i => e (.inl i), fun i => e (.inr (.inl i)), fun i hi => e (.inr (.inr (i.castPred hi)))⟩
  obtain ⟨μ, last⟩ : ∃ μ, ν (.last n) = μ := ⟨_, rfl⟩
  have eq (i) : ν i = μ := by
    induction i using WellFoundedGT.induction with | ind i ih =>
    obtain rfl | ne := eq_or_ne i (.last n)
    · exact last
    refine LinearMap.ext fun m => ?_
    obtain ⟨c, hc, ha, hb, hd⟩ := values 0 0 (Pi.single i m)
    have zero (j) : c (a j * b j * (a j)⁻¹ * (b j)⁻¹) = 0 := by simp [apply_commutator hc, ha, hb]
    have := relation hc (μ := μ) h.2.1 (fun j _ _ => .inl (zero j)) (fun j k lt => (ne_or_eq j i).imp
      (fun e => by simp [hd j (Fin.ne_last_of_lt lt), e]) fun e : j = i => ih k (e ▸ lt) ▸ mem k) fun j _ => .inl (zero j)
    have : ∑ j, (ν j (c (d j)) - μ (c (d j))) = 0 := by simpa [zero, sum c hc] using this
    rwa [Fintype.sum_eq_single i fun j e => ?_, hd i ne, Pi.single_eq_same, sub_eq_zero] at this
    obtain rfl | ne := eq_or_ne j (.last n)
    exacts [by rw [last, sub_self], by simp [hd j ne, e]]
  simp only [eq] at mem sum
  have handle (i) : a i ∈ stabilizer D μ ∧ b i ∈ stabilizer D μ := by
    induction i using WellFoundedGT.induction with | ind i ih =>
    have key (u v : X → ℤ_[p]) : μ (fun ξ => u (b i • (a i)⁻¹ • (b i)⁻¹ • ξ) + v ((a i)⁻¹ • (b i)⁻¹ • ξ)) =
        μ fun ξ => u ((a i)⁻¹ • (b i)⁻¹ • ξ) + v ((b i)⁻¹ • ξ) := by
      obtain ⟨c, hc, ha, hb, -⟩ := values (Pi.single i u) (Pi.single i v) 0
      have zero (j) (e : j ≠ i) : c (a j * b j * (a j)⁻¹ * (b j)⁻¹) = 0 := by simp [apply_commutator hc, ha, hb, e]
      have := relation hc (μ := μ) h.2.1 (fun j k lt => (ne_or_eq j i).imp (zero j) fun e : j = i =>
        have ⟨ha, hb⟩ := ih k (e ▸ lt); mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb))
        (fun _ k _ => .inr (mem k)) fun _ k => .inr (mem k)
      rw [Fintype.sum_eq_single i fun j e => by rw [zero j e, map_zero]] at this
      simpa [sum c hc, apply_commutator hc, ha, hb, sub_eq_zero] using this
    have h₁ : b i * (a i)⁻¹ * (b i)⁻¹ ∈ stabilizer D μ := fun m => by simpa [mul_smul] using key 0 fun ξ => m (b i • ξ)
    have h₂ : b i * a i * b i * (a i)⁻¹ * (b i)⁻¹ ∈ stabilizer D μ := fun m => by
      simpa [mul_smul] using key (fun ξ => m (b i • a i • ξ)) 0
    have hb : b i ∈ stabilizer D μ := by simpa [mul_assoc] using mul_mem (mul_mem h₁ h₂) (inv_mem h₁)
    exact ⟨by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hb) h₁) hb, hb⟩
  exact ⟨μ, eq, free.mem_of_isClosed _ isClosed_stabilizer (by simp [handle, Fin.init, mem])⟩

end FoxCalculus₄

variable [TopologicalSpace D] [IsTopologicalGroup D] [Fintype J] [Fintype X] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul D X] {z : J → D} {m : J → X → ℤ_[p]}

theorem IsCocycle.isBalanced (hc : IsCocycle c) (h : IsPuncturedGroup p z) : IsBalanced D fun j => c (z j) := by
  intro f hf
  obtain ⟨-, g, n, a, b, d, e, -, -, word, ⟨u, hu⟩, -⟩ := h
  obtain ⟨μ, hμ⟩ : ∃ μ : (X → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ m, μ m = ∑ ξ, f ξ * m ξ := ⟨dotProductBilin ℤ_[p] ℤ_[p] f, fun _ => rfl⟩
  have mem (x : D) : x ∈ FoxCalculus₄.stabilizer D μ := fun m => by
    simpa [hμ, hf] using Equiv.sum_comp (MulAction.toPerm x) fun ξ => f ξ * m ξ
  have value (i) : μ (c (d i)) = u * μ (c (z (e i))) := by
    obtain ⟨power, cont, one, conj⟩ := hu i
    obtain ⟨ν, ⟨γ, hγ⟩, -, h⟩ := FoxCalculus₄.exists_translate cont conj (mem _)
    rw [← mem γ, ← hγ, h c hc, one, smul_eq_mul]
  have zero (x y : D) : μ (c (x * y * x⁻¹ * y⁻¹)) = 0 := by
    have := congrArg (fun x => μ (c x)) (show x * y * x⁻¹ * y⁻¹ * y * x = x * y by group)
    simp only [FoxCalculus₄.apply_mul hc (.inr (mem _))] at this ⊢
    linear_combination this
  have := FoxCalculus₄.relation hc word (fun _ _ _ => .inr (mem _)) (fun _ _ _ => .inr (mem _)) fun _ _ => .inr (mem _)
  simpa [zero, value, ← Finset.mul_sum, ← hμ, ← e.sum_comp] using this

theorem IsBalanced.exists_isCocycle [CompactSpace D] [TotallyDisconnectedSpace D] (hm : IsBalanced D m)
    (h : IsPuncturedGroup p z) :
    ∃ c : D → X → ℤ_[p], IsCocycle c ∧ ∀ j, ∃ n : X → ℤ_[p], ∀ ξ, c (z j) ξ = m j ξ + (n (z j • ξ) - n ξ) := by
  classical
  let N : Submodule ℤ_[p] (J → X → ℤ_[p]) :=
    { carrier := {m | ∃ (c : D → X → ℤ_[p]) (n : J → X → ℤ_[p]), IsCocycle c ∧
        ∀ j ξ, c (z j) ξ = m j ξ + (n j (z j • ξ) - n j ξ)}
      zero_mem' := ⟨0, 0, .zero, by simp⟩
      add_mem' := fun ⟨c, n, hc, h⟩ ⟨c', n', hc', h'⟩ => ⟨c + c', n + n', hc.add hc', fun j ξ => by simp [h, h']; ring⟩
      smul_mem' := fun r _ ⟨c, n, hc, h⟩ => ⟨r • c, r • n, ⟨hc.continuous.const_smul r, by simp [hc.map_mul, mul_add]⟩,
        by simp [h, mul_add, mul_sub]⟩ }
  suffices m ∈ N from this.imp fun c ⟨n, hc, h⟩ => ⟨hc, fun j => ⟨n j, h j⟩⟩
  let l (j) := N.mkQ ∘ₗ .single _ _ j
  have sum (m : J → X → ℤ_[p]) : ∑ j, l j (m j) = 0 ↔ m ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply]
    simp only [l, LinearMap.comp_apply, ← map_sum, LinearMap.coe_single, Finset.univ_sum_single]
  have mem (j) : z j ∈ FoxCalculus₄.stabilizer D (l j) := fun n => (Submodule.Quotient.eq N).2
    ⟨0, -Pi.single j n, .zero, fun k ξ => by by_cases e : k = j <;> simp [e]⟩
  obtain ⟨hD, g, _ | n, a, b, d, e, pos, -, word, ⟨u, hu⟩, lift⟩ := h
  · omega
  choose power cont one conj using hu
  choose ν translate hd value using fun i => FoxCalculus₄.exists_translate (μ := l (e i)) (cont i) (conj i) (one i ▸ mem _)
  obtain ⟨μ, eq, top⟩ := FoxCalculus₄.eq_of_relation ⟨hD, word, lift⟩ hd fun c hc => by
    simp only [value _ c hc, one, ← Finset.smul_sum, e.sum_comp fun j => l j (c (z j)),
      (sum fun j => c (z j)).2 ⟨c, 0, hc, by simp⟩, smul_zero]
  refine (sum m).1 ((Fintype.sum_congr _ _ (e.surjective.forall.2 fun i => ?_)).trans (FoxCalculus₄.sum_eq_zero hm top))
  obtain ⟨γ, hγ⟩ := translate i
  rw [← top γ⁻¹, ← eq i, hγ]
  simp

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
