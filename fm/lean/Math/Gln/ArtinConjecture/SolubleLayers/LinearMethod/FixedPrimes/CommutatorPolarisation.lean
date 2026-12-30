import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginClassDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.DimensionCount
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.LinesDual
noncomputable section
namespace ArtinSoluble.L.Fix.CommutatorPolarisation
open Lines Matrix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Z : Set (Place p)} {𝒞 : Set (Marked p)}
  {A k ν ι J V : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype ι] [Fintype J]
  [AddCommGroup V] [Module k V] {W W' : MatRep K.toSubgroup ν k} {z : K.toSubgroup} {c : k} {a : K.toSubgroup → ν → k}

theorem select [FiniteDimensional k V] (hS : IsLevel K S) (X : Marked p → Submodule k V) (d : ∀ q ∈ 𝒞, q.IsDeep K)
    (h : ∀ T, IsPrimeSet K.toSubgroup T → ∀ v, (∀ q ∈ 𝒞, q.w ∉ T → v ∈ X q) → v = 0) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ IsNew K S Q ∧ ∀ v, (∀ i, v ∈ X (Q i)) → v = 0 := by
  obtain ⟨_, ⟨n, Q, m, new, rfl⟩, min⟩ := exists_minimal_of_wellFoundedLT
    (fun Y => ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ IsNew K S Q ∧ Y = ⨅ i, X (Q i))
    ⟨_, 0, Fin.elim0, (·.elim0), ⟨(·.elim0), (·.elim0), (·.elim0)⟩, rfl⟩
  have lv := Bundle.level hS Q
  refine ⟨n, Q, m, new, fun v hv => h _ lv.toIsPrimeSet v fun q hq nq => ?_⟩
  have mem : ∀ i, (Q i).w ∈ S ∪ primes K Q := fun i => .inr (Bundle.mem_primes _ Q i)
  refine (Submodule.mem_iInf _).1 (min ⟨n + 1, Fin.cons q Q, Fin.cases hq m, ⟨Fin.cases (d q hq) new.deep, Fin.cases (mt .inl nq) new.not_mem, ?_⟩, rfl⟩
    (le_iInf fun i => iInf_le_of_le i.succ le_rfl) ((Submodule.mem_iInf _).2 hv)) 0
  intro i j g hg e
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] at e
  exacts [rfl, (nq ((lv.stable.smul_mem_iff hg).1 (e ▸ mem _))).elim, (nq (e ▸ lv.stable g hg _ (mem _))).elim, congrArg _ (new.inj _ _ g hg e)]

theorem factor (m : ι → J → k) (x : ι → V) (h : ∀ v : ι → k, (∀ j, ∑ i, v i * m i j = 0) → ∑ i, v i • x i = 0) :
    ∃ a : J → V, ∀ i, x i = ∑ j, m i j • a j := by
  classical
  let f := Fintype.linearCombination k m
  obtain ⟨r, hr⟩ := (f.ker.liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let g := f.ker.liftQ (Fintype.linearCombination k x) fun v hv => h v fun j => by
    simpa [f, Fintype.linearCombination_apply] using congrFun (LinearMap.mem_ker.1 hv) j
  refine ⟨_, fun i => .trans ?_ ((g ∘ₗ r).pi_apply_eq_sum_univ (m i))⟩
  rw [show x i = g (Submodule.Quotient.mk (Pi.single i 1)) from show _ = Fintype.linearCombination k x _ by simp]
  simpa [f] using congrArg g (LinearMap.congr_fun hr (Submodule.Quotient.mk (Pi.single i 1))).symm

theorem of_span (h : Submodule.span k (Set.range W) = ⊤) {x y : ν → k} (e : ∀ g, x ⬝ᵥ W g *ᵥ y = 0) : x = 0 ∨ y = 0 := by
  have : ∀ M ∈ Submodule.span k (Set.range W), x ⬝ᵥ M *ᵥ y = 0 := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem _ m => obtain ⟨g, rfl⟩ := m; exact e g
    | zero => simp
    | add _ _ _ _ a b => simp [add_mulVec, a, b]
    | smul _ _ _ a => simp [smul_mulVec, a]
  by_contra! n
  obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 n.1
  obtain ⟨j, hj : y j ≠ 0⟩ := Function.ne_iff.1 n.2
  simpa [single_mulVec_eq, hi, hj] using this (single i j 1) (h.ge trivial)

theorem mul (h : a ∈ W.cocycles A S) (x y) : a (x * y) = a x + W x *ᵥ a y := h.mul x y
theorem cobd_eq (x g) : cobd W.lin x g = W g *ᵥ x - x := rfl

theorem cont (h : a ∈ W.cocycles A S) (l : ν → k) : IsCont A fun g => l ⬝ᵥ a g := .sum _ fun i _ => .mul (.const _) (h.cont.apply i)

variable (A S W z) in
def NormalisedCocycles : Submodule k (K.toSubgroup → ν → k) := W.cocycles A S ⊓ LinearMap.ker (.proj z)

theorem exists_eq_add_coboundary_of_mem_cocycles (hW : W.IsRep A S) (hc : W z = c • 1) (c1 : c ≠ 1) (h : a ∈ W.cocycles A S) : ∃ (b : NormalisedCocycles S A W z) (x : _), a = b + cobd W.lin x := by
  obtain ⟨x, hx⟩ : ∃ x, (c - 1) • x = a z := ⟨_, smul_inv_smul₀ (sub_ne_zero.2 c1) _⟩
  exact ⟨⟨a - cobd W.lin x, (W.cocycles A S).sub_mem h (hW.cobd x), by simp [cobd_eq, hc, ← hx, sub_smul, smul_mulVec]⟩, x, by simp⟩

def cm (z : K.toSubgroup) (n : ℕ) (g : K.toSubgroup) := z ^ n * g * (z ^ n)⁻¹ * g⁻¹

theorem apply_cm (hc : W z = c • 1) (a : NormalisedCocycles S A W z) (n g y) : a.1 (cm z n g * y) = (c ^ n - 1) • a.1 g + a.1 y := by
  have w : W (z ^ n) = c ^ n • 1 := by rw [map_pow, hc, _root_.smul_pow, one_pow]
  have z0 : ∀ n : ℕ, a.1 (z ^ n) = 0 := Nat.rec (by rw [pow_zero]; exact IsContCocycle.one a.2.1) fun n ih => by
    simp [pow_succ, mul a.2.1, ih, show a.1 z = 0 from a.2.2]
  have e : cm z n g * (g * z ^ n) = z ^ n * g := by simp [cm, mul_assoc]
  have w1 : W (cm z n g) = 1 := ((Group.isUnit (g * z ^ n)).map W).mul_right_cancel (by rw [← map_mul, e, map_mul, map_mul, w]; simp)
  have := congrArg a.1 e
  simp only [mul a.2.1, w, w1, z0, smul_mulVec, one_mulVec, mulVec_zero, add_zero, zero_add] at this ⊢
  simp [sub_smul, ← this]

theorem vanish {N} (ht : Thick K N 𝒞) (hN : z.1 ∈ N) (d : ∀ q ∈ 𝒞, q.IsDeep K) (hT : IsPrimeSet K.toSubgroup T) {F : K.toSubgroup → k} (hF : IsCont A F)
    (h : ∀ q ∈ 𝒞, q.w ∉ T → F (inK K q.φ) = 0) : ∃ n > 0, ∃ Y : Set K.toSubgroup, Y.Nonempty ∧ (∀ y ∈ Y, F y = 0) ∧ ∀ m g, ∀ y ∈ Y, cm z (n * m) g * y ∈ Y := by
  obtain ⟨γ, U, hU⟩ := ht
  have key : acc K 𝒞 ⊆ Subtype.val '' {g | F g = 0} := fun g hg => closure_minimal
    (Set.image_subset_iff.2 fun q hq => by exact ⟨_, h q hq.1 hq.2, Bundle.coe_φ (d q hq.1)⟩) (K.isClosed.isClosedMap_subtype_val _ hF.isClosed_zero) (hg T hT)
  obtain ⟨γ, -, rfl⟩ := key (one_mul γ ▸ hU 1 (one_mem _) (one_mem _))
  obtain ⟨n, n0, -, hn⟩ := U.toSubgroup.normalCore.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero z.1
  refine ⟨n, n0, {y | y.1 * γ.1⁻¹ ∈ ⁅N, K.toSubgroup⁆ ⊓ U.toSubgroup}, ⟨γ, by simp⟩, fun y hy => ?_, fun m g y hy => ?_⟩
  · have := key (hU _ hy.1 hy.2)
    rwa [inv_mul_cancel_right, Subtype.val_injective.mem_set_image] at this
  · rw [Set.mem_setOf, Subgroup.coe_mul, mul_assoc]
    exact mul_mem ⟨Subgroup.commutator_mem_commutator (pow_mem hN (n * m)) g.2, U.toSubgroup.normalCore_le
      (Subgroup.commutator_le_left _ _ (Subgroup.commutator_mem_commutator (g₁ := z.1 ^ (n * m)) (by rw [pow_mul]; exact pow_mem hn m) g.2))⟩ hy

theorem polarise {N} (ht : Thick K N 𝒞) (hN : z.1 ∈ N) (d : ∀ q ∈ 𝒞, q.IsDeep K) (hT : IsPrimeSet K.toSubgroup T) (c0 : c ≠ 0)
    (hinf : ∀ n : ℕ, 0 < n → c ^ n ≠ 1) (hc : W z = c • 1) (hc' : W' z = c⁻¹ • 1) (a : J → NormalisedCocycles S A W z) (b : J → NormalisedCocycles S A W' z) {l e : ν → k}
    (h : ∀ q ∈ 𝒞, q.w ∉ T → ∑ j, (l ⬝ᵥ (a j).1 (inK K q.φ)) * (e ⬝ᵥ (b j).1 (inK K q.φ)) = 0) (g g') :
    ∑ j, (l ⬝ᵥ (a j).1 g) * (e ⬝ᵥ (b j).1 g') = 0 := by
  let B := fun g g' => ∑ j, (l ⬝ᵥ (a j).1 g) * (e ⬝ᵥ (b j).1 g')
  obtain ⟨n, n0, Y, ⟨y, hy⟩, F, st⟩ := vanish (A := A) ht hN d hT (F := fun g => B g g) (.sum _ fun j _ => (cont (a j).2.1 l).mul (cont (b j).2.1 e)) h
  have B1 : ∀ n g x y, B (cm z n g * x) y = (c ^ n - 1) * B g y + B x y := by
    simp [B, apply_cm hc, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have B2 : ∀ n g x y, B y (cm z n g * x) = (c⁻¹ ^ n - 1) * B y g + B y x := by
    simp [B, apply_cm hc', mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  change B g g' = 0
  clear_value B
  have ne := fun n h => sub_ne_zero.2 (hinf n h)
  have key : ∀ m > 0, c ^ n * B g g' + c ^ (n * m) * B g' g = 0 := fun m m0 => by
    have h1 := F _ (st 1 g _ (st m g' y hy))
    have h2 := F _ (st 1 g y hy)
    have h3 := F _ (st m g' y hy)
    simp only [B1, B2, mul_one, inv_pow] at h1 h2 h3
    have : (c ^ n - 1) * ((c ^ (n * m))⁻¹ - 1) * B g g' + (c ^ (n * m) - 1) * ((c ^ n)⁻¹ - 1) * B g' g = 0 := by
      linear_combination h1 - h2 - h3 + F y hy
    field_simp at this
    exact mul_left_cancel₀ (mul_ne_zero (ne n n0) (ne _ (mul_pos n0 m0))) (by linear_combination -this)
  exact mul_left_cancel₀ (mul_ne_zero (ne n n0) (pow_ne_zero n c0)) (by linear_combination c ^ n * key 1 one_pos - key 2 two_pos)

attribute [local irreducible] Tate.pair

open C.Gal.LineConditions (τ_loc φ_loc reps_new) in
theorem exists_strict {E} {Q : ι → Marked p} {ℓ e : ι → ν → k} (hL : W.Lined A E S Z Q ℓ) (hu : ∀ i, (Q i).w.I ≤ K)
    (he : ∀ i, ℓ i ⬝ᵥ e i = 1 ∧ W (inK K (Q i).φ) *ᵥ e i = e i) : ∃ t : ι → k, (∀ i, t i ≠ 0) ∧ ∀ v : ι → k,
      (∀ b ∈ (W.tate A).cocycles A S, ∑ i, v i * (e i ⬝ᵥ b (inK K (Q i).φ)) = 0) →
      ∃ h ∈ W.selmerCocyclesTrivialOn A (S ∪ primes K Q) S, ∀ i, sf K.toSubgroup Q ℓ h (.inl i) = v i * t i := by
  have hp : (p : A) ∈ IsLocalRing.maximalIdeal A := hL.rep.1
  obtain ⟨ψ⟩ : Nonempty (ℤ_[p] →+* A) := padicHom_nonempty hp
  have d := hL.new.deep
  let j := (algebraMap A k).comp ψ
  let t := fun i => j ((Q i).w.tame (Q i).τ)
  have t0 : ∀ i, t i ≠ 0 := fun i => ((Bundle.isUnit_tame (d i) (hu i)).map j).ne_zero
  refine ⟨t, t0, fun v hv => ?_⟩
  have hL' := Bundle.lined_tate hL he
  let s := fun i => LinearMap.proj i ∘ₗ sf K.toSubgroup Q e ∘ₗ ((W.tate A).cocycles A (S ∪ primes K Q)).subtype
  obtain ⟨u, eu⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (mem_span_of_iInf_ker_le_ker (L := fun i => s (.inl i))
    (K := ∑ i, v i • s (.inr i)) fun b hb => by
      rw [LinearMap.mem_ker, LinearMap.sum_apply]; exact hv b (Bundle.mem_cocycles_of_s hL' b.2 ((Submodule.mem_iInf _).1 hb)))
  have ex : ∀ i (α β : k), ∃ x : W.localOneCocycles A (Q i).w, x.1 ⟨_, τ_loc (d i)⟩ = α • e i ∧ x.1 ⟨_, φ_loc (d i)⟩ = β • e i := fun i α β => by
    obtain ⟨f, f1, f2, -⟩ := (d i).exists_coords
    have cf := continuous_toAdd.comp f.continuous
    have inv : ∀ (r : k) g, (W.loc (Q i).w).lin g (r • e i) = r • e i := fun r =>
      ((Tate.invariants_loc _).trans (Bundle.localInv_line hL i (he i))).ge (Submodule.mem_span_singleton.2 ⟨r, rfl⟩)
    refine ⟨⟨fun g => (j (f g).toAdd.1 * α + j (f g).toAdd.2 * β) • e i, fun a b => ?_,
      .smul (.add (.mul ((IsCont.padic hp ψ cf.fst).map (Algebra.linearMap A k)) (.const _))
        (.mul ((IsCont.padic hp ψ cf.snd).map (Algebra.linearMap A k)) (.const _))) (.const _), by simp⟩, ?_, ?_⟩
    · simp only [inv, map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, map_add]; module
    · simp [f1 ⟨_, τ_loc (d i)⟩ rfl]
    · simp [f2 ⟨_, φ_loc (d i)⟩ rfl]
  choose x xτ xφ using fun i => ex i (v i * t i) (u i * t i)
  obtain ⟨m, w, hw⟩ := hL.bal.level.toIsPrimeSet.exists_reps
  have eτ : ∀ i, Tate.toK (⟨_, τ_loc (d i)⟩ : Tate.Loc K.toSubgroup (Q i).w) = inK K (Q i).τ := fun i => (inK_of_mem _).symm
  have eφ : ∀ i, Tate.toK (⟨_, φ_loc (d i)⟩ : Tate.Loc K.toSubgroup (Q i).w) = inK K (Q i).φ := fun i => (inK_of_mem _).symm
  have pr : ∀ (b : (W.tate A).cocycles A (S ∪ primes K Q)) i, Tate.pair A (x i).1 (Tate.loc (Q i).w b.1) = v i * s (.inr i) b - u i * s (.inl i) b := fun b i => by
    have := (hL.rep.isTate (Q i).w).pair_deep (M := k) (x i).2 (Tate.loc_mem b.2 _) (τ := ⟨_, τ_loc (d i)⟩) (φ := ⟨_, φ_loc (d i)⟩) (d i) (hu i) ψ
    have md : ∀ (y : ν → k) g g', Tate.md A y (((W.tate A).loc (Q i).w).lin g (Tate.loc (Q i).w b.1 g')) = y ⬝ᵥ W.tate A (Tate.toK g) *ᵥ b.1 (Tate.toK g') :=
      fun y g g' => dotProduct_comm (W.tate A (Tate.toK g) *ᵥ b.1 (Tate.toK g')) y
    rw [md, md, xτ, xφ, eτ, eφ, Bundle.ρ_τ hL', one_mulVec, smul_dotProduct, smul_dotProduct, dotProduct_mulVec,
      Bundle.vecMul_tate (d i) (he i).2, Algebra.smul_def] at this
    refine mul_left_cancel₀ (t0 i) (this.trans ?_)
    change v i * t i * s (.inr i) b - u i * t i * s (.inl i) b = _
    ring
  obtain ⟨h, hh, lc⟩ := Tate.exists_global (hK := E.complex.mono hL.bal.le) (hS := Bundle.level hL.bal.level Q)
    (hv := reps_new hL.bal.level.stable hw hL.new) (hρ := hL.rep.mono Set.subset_union_left) (x := fun i => Sum.rec (fun _ => 0) x i) fun b hb => by
      have := LinearMap.congr_fun eu ⟨b, hb⟩
      rw [LinearMap.sum_apply, LinearMap.sum_apply] at this
      rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (Fintype.sum_eq_zero _ fun i => ?_) (Fintype.sum_congr _ _ (pr ⟨b, hb⟩))).trans ?_
      · exact ((hL.rep.isTate (w i)).form k).map_zero₂ ⟨_, Tate.loc_mem hb _⟩
      · rw [zero_add, Finset.sum_sub_distrib]; exact sub_eq_zero.2 this.symm
  refine ⟨h, ⟨hh, (Tate.mem_trivialOn_iff hh hw).2 fun i => (Submodule.sub_mem_iff_right _ (zero_mem _)).1 (lc (.inl i))⟩, fun i => ?_⟩
  obtain ⟨y, hy⟩ := lc (.inr i)
  have : W (Tate.toK (⟨_, τ_loc (d i)⟩ : Tate.Loc K.toSubgroup (Q i).w)) *ᵥ y - y =
    (x i).1 ⟨_, τ_loc (d i)⟩ - h (Tate.toK (⟨_, τ_loc (d i)⟩ : Tate.Loc K.toSubgroup (Q i).w)) := congrFun hy ⟨_, τ_loc (d i)⟩
  rw [eτ, Bundle.ρ_τ hL, one_mulVec, sub_self, xτ, eq_comm, sub_eq_zero] at this
  simp [sf, ← this, (he i).1]

end ArtinSoluble.L.Fix.CommutatorPolarisation
