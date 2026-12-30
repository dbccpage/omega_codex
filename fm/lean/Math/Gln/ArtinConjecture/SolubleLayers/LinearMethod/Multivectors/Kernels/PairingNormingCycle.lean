import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMap
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Multivectors.KernelPairing
open Op
open Z.K (cob)
variable {k : Type} [NormedField k]

theorem gauss {V I : Type} [AddCommGroup V] [Module k V] [TopologicalSpace V] (W : Submodule k V) (η : V) (P : (V →L[k] k) → Prop) (P0 : P 0)
    (sub : ∀ x y (a : k), P x → P y → ‖a‖ ≤ 1 → P (x + a • y)) (T : Finset I) (c : I → V →L[k] k) (hc : ∀ i ∈ T, P (c i)) :
    ∃ w ∈ W, ∃ z, P z ∧ (∀ u ∈ W, z u = 0) ∧ ∀ i ∈ T, ‖c i (η + w)‖ ≤ ‖z η‖ := by
  classical
  induction T using Finset.eraseInduction generalizing c with | H T ih =>
  obtain rfl | ne := T.eq_empty_or_nonempty
  · exact ⟨0, W.zero_mem, 0, P0, by simp⟩
  by_cases! h : ∀ i ∈ T, ∀ u ∈ W, c i u = 0
  · obtain ⟨i, hi, m⟩ := T.exists_max_image (‖c · η‖) ne
    exact ⟨0, W.zero_mem, _, hc i hi, h i hi, by simpa⟩
  obtain ⟨j, hj, u, hu, n⟩ := h
  obtain ⟨i, hi, m⟩ := T.exists_max_image (‖c · u‖) ne
  replace n := norm_pos_iff.1 ((norm_pos_iff.2 n).trans_le (m j hj))
  obtain ⟨w, hw, z, z1, z2, z3⟩ := ih i hi (fun j => c j + (-c j u / c i u) • c i) fun j h =>
    sub _ _ _ (hc j (T.erase_subset i h)) (hc i hi) (by rw [norm_div, norm_neg]; exact div_le_one_of_le₀ (m j (T.erase_subset i h)) (norm_nonneg _))
  refine ⟨_, W.sub_mem hw (W.smul_mem (c i (η + w) / c i u) hu), z, z1, z2, fun j hj => ?_⟩
  obtain rfl | e := eq_or_ne j i
  · simp [n]
  · exact le_of_eq_of_le (congrArg _ (by simp; ring)) (z3 j (by simp [e, hj]))

variable [IsUltrametricDist k] {K δ : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K] [Fintype δ] [DecidableEq δ] {N : ℕ}

theorem norm_vecMul {x : δ → k} {A : Matrix δ δ k} {a b : ℝ} (h : ∀ i, ‖x i‖ ≤ a) (l : ∀ i j, ‖A i j‖ ≤ b) (j) : ‖(x ᵥ* A) j‖ ≤ a * b :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨j, Finset.mem_univ j⟩ fun i _ => norm_mul_le_of_le (h i) (l i j)
theorem norm_comb {I : Type} {s : Finset I} {m : I → ℤ} {x : I → δ → k} {r : ℝ} {j} (r0 : 0 ≤ r) (h : ∀ i ∈ s, ‖x i j‖ ≤ r) : ‖(∑ i ∈ s, m i • x i) j‖ ≤ r := by
  rw [Finset.sum_apply]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun i hi => (IsUltrametricDist.norm_zsmul_le (x i j) (m i)).trans (h i hi)

def bd (L : Level K N k δ) : Submodule k (AdelicCochain K N k δ) where
  carrier := {η | Exact L.IsCo η}
  zero_mem' := ⟨0, by constructor <;> simp, funext fun _ => Z.K.cob_zero⟩
  add_mem' := by
    rintro _ _ ⟨a, h, rfl⟩ ⟨b, l, rfl⟩
    exact ⟨a + b, ⟨by simp [h.nil, l.nil], by simp [h.left, l.left], fun u => by simp [h.right, l.right, add_vecMul]⟩, funext fun _ => Z.K.cob_add⟩
  smul_mem' := by
    rintro r _ ⟨a, h, rfl⟩
    exact ⟨r • a, ⟨by simp [h.nil], by simp [h.left], fun u => by simp [h.right, smul_vecMul]⟩, funext fun _ => Z.K.cob_smul r⟩

theorem exists_cycle {L : Level K N k δ} (int : ∀ u i j, ‖L.σ u i j‖ ≤ 1) {η} (hη : L.IsCo η) (cl : cob η = 0) : ∃ w ∈ bd L, ∃ z : AdelicCochain K N k δ →L[k] k,
    (∀ (ξ : AdelicCochain K N k δ) r, 0 ≤ r → (∀ s a i, ‖ξ s a i‖ ≤ r) → ‖z ξ‖ ≤ r) ∧ (∀ u ∈ bd L, z u = 0) ∧ ∀ s a i, ‖(η + w) s a i‖ ≤ ‖z η‖ := by
  obtain ⟨T, P, H, H0, -, eqv, sup, e⟩ := L.neat.exists_dominate
  obtain ⟨_, ⟨θ, hθ, rfl⟩, z, z1, z2, z3⟩ := gauss (bd L) η (fun z => ∀ (ξ : AdelicCochain K N k δ) r, 0 ≤ r → (∀ s a i, ‖ξ s a i‖ ≤ r) → ‖z ξ‖ ≤ r) (by simp +contextual)
    (fun x y a hx hy ha ξ r r0 h => (IsUltrametricDist.norm_add_le_max (x ξ) (a * y ξ)).trans
      (max_le (hx ξ r r0 h) ((norm_mul_le_of_le ha (hy ξ r r0 h)).trans (one_mul r).le))) (T ×ˢ (.univ : Finset δ))
    (fun x => ⟨⟨⟨fun ξ => ξ x.1.1 x.1.2 x.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩) fun _ _ _ _ _ h => h _ _ _
  obtain ⟨c, hc⟩ : ∃ c, η + cob θ = c := ⟨_, rfl⟩
  have co : L.IsCo c := hc ▸ ⟨by simp [hη.nil], by simp [hη.left, Z.K.cob_map, Z.K.cob_apply, hθ.left], fun u s a => by
    simp only [Pi.add_apply, add_vecMul, hη.right, Z.K.cob_apply, hθ.right]; exact congrArg _ (Z.K.map_cob (L.σ u).vecMulLinear _ s).symm⟩
  have cl : cob c = 0 := hc ▸ funext fun s => Z.K.cob_add.trans (by simp [cl])
  refine ⟨_, (bd L).sub_mem ⟨θ, hθ, rfl⟩ ⟨fun s a => integ (H s a) c, ⟨?_, fun γ s a => ?_, fun u s a => ?_⟩, rfl⟩, z, z1, z2, fun s a i => ?_⟩
  · ext1; simp [H0, integ]
  · have := eqv γ s a 1 L.U.one_mem
    simp only [mul_one] at this
    rw [this, integ, Finsupp.sum_mapDomain_index (by simp) (by simp only [add_smul, implies_true])]; simp only [co.left, integ]
  · have := eqv 1 s a u u.2
    simp only [map_one, one_mul, List.map_id'] at this
    rw [this, integ, Finsupp.sum_mapDomain_index (by simp) (by simp only [add_smul, implies_true])]; simp only [co.right, integ, Finsupp.sum, sum_vecMul, smul_vecMul]
  rw [← add_sub_assoc, hc, Pi.sub_apply, Pi.sub_apply, sub_eq_of_eq_add (e _ c co.nil s a), cl, add_eq_left.2 (by simp [integ])]
  refine norm_comb (norm_nonneg _) fun x hx => ?_
  obtain ⟨y, hy, γ, u, hu, rfl⟩ := sup s a x hx
  rw [co.right ⟨u, hu⟩, co.left, ← hc, ← mul_one ‖z η‖]
  exact norm_vecMul (fun i => z3 (y, i) (by simp [hy])) (int _) i

theorem norm_char {G : Type} [Group G] (f : G →* k) (b : BddAbove (Set.range (‖f ·‖))) (g) : ‖f g‖ ≤ 1 := not_lt.1 fun h =>
  b.elim fun r hr => (pow_unbounded_of_one_lt r h).elim fun n l => l.not_ge (hr ⟨g ^ n, by simp⟩)

theorem exists_char {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {f : G → X} (lc : IsLocallyConstant f)
    (comm : ∀ g a b, f (g * (a * b)) = f (g * (b * a))) : ∃ (A : Type) (_ : CommMonoid A) (_ : TopologicalSpace A) (_ : DiscreteTopology A) (χ : G →* A),
      Continuous χ ∧ ∀ a b, χ a = χ b ↔ ∀ g, f (g * a) = f (g * b) := by
  let c : Con G := ⟨⟨fun a b => ∀ g, f (g * a) = f (g * b), fun _ _ => rfl, fun h g => (h g).symm, fun h l g => (h g).trans (l g)⟩,
    fun {a b x y} h l g => by rw [← mul_assoc, l _, mul_assoc, comm, ← mul_assoc, h _, mul_assoc, comm]⟩
  let _ : TopologicalSpace c.Quotient := ⊥
  refine ⟨c.Quotient, ⟨fun a b => Con.induction_on₂ a b fun a b => c.eq.2 (comm · a b)⟩, ⊥, ⟨rfl⟩, c.mk', IsLocallyConstant.continuous ?_, fun _ _ => c.eq⟩
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => (isCompact_univ.eventually_forall_of_forall_eventually (P := fun b g => f (g * b) = f (g * a))
    fun g _ => ?_).mono fun b h => c.eq.2 (h · trivial)
  filter_upwards [(lc.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (a, g),
    (lc.comp_continuous (continuous_snd.mul_const a)).eventually_eq (a, g)] with _ h l using h.trans l.symm

end ArtinSoluble.L.Multivectors.KernelPairing
