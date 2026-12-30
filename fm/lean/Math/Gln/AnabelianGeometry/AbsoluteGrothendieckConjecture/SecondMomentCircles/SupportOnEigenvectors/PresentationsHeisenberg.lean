import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

variable (p : ℕ) [Fact p.Prime]

@[ext] structure heisenbergZModPow₂ (k : ℕ) where
  a : ZMod (p ^ k)
  b : ZMod (p ^ k)
  c : ZMod (p ^ k)

variable {p} in
instance instMulHeisenbergZModPow (k : ℕ) : Mul (heisenbergZModPow₂ p k) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
variable {p} in
instance instOneHeisenbergZModPow (k : ℕ) : One (heisenbergZModPow₂ p k) := ⟨⟨0, 0, 0⟩⟩
variable {p} in
instance instInvHeisenbergZModPow (k : ℕ) : _root_.Inv (heisenbergZModPow₂ p k) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

section
variable {p} {k : ℕ}
@[simp] theorem Hs_mul_a (x y : heisenbergZModPow₂ p k) : (x * y).a = x.a + y.a := rfl
@[simp] theorem Hs_mul_b (x y : heisenbergZModPow₂ p k) : (x * y).b = x.b + y.b := rfl
@[simp] theorem Hs_mul_c (x y : heisenbergZModPow₂ p k) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] theorem Hs_one_a : (1 : heisenbergZModPow₂ p k).a = 0 := rfl
@[simp] theorem Hs_one_b : (1 : heisenbergZModPow₂ p k).b = 0 := rfl
@[simp] theorem Hs_one_c : (1 : heisenbergZModPow₂ p k).c = 0 := rfl
@[simp] theorem Hs_inv_a (x : heisenbergZModPow₂ p k) : x⁻¹.a = -x.a := rfl
@[simp] theorem Hs_inv_b (x : heisenbergZModPow₂ p k) : x⁻¹.b = -x.b := rfl
@[simp] theorem Hs_inv_c (x : heisenbergZModPow₂ p k) : x⁻¹.c = -x.c + x.a * x.b := rfl
end

instance instGroupHeisenbergZModPow (k : ℕ) : Group (heisenbergZModPow₂ p k) where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp <;> ring

def heisenbergZModPowEquiv (k : ℕ) : heisenbergZModPow₂ p k ≃ ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) where
  toFun x := (x.a, x.b, x.c)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteHeisenbergZModPow (k : ℕ) : Finite (heisenbergZModPow₂ p k) := Finite.of_equiv _ (heisenbergZModPowEquiv p k).symm

theorem Hs_pgroup (k : ℕ) : IsPGroup p (heisenbergZModPow₂ p k) := by
  apply IsPGroup.of_card (n := 3 * k)
  rw [Nat.card_congr (heisenbergZModPowEquiv p k), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

def heisenbergZModPowFst (k : ℕ) : heisenbergZModPow₂ p k →* Multiplicative (ZMod (p ^ k)) where
  toFun x := Multiplicative.ofAdd x.a
  map_one' := rfl
  map_mul' x y := rfl

def heisenbergZModPowSnd (k : ℕ) : heisenbergZModPow₂ p k →* Multiplicative (ZMod (p ^ k)) where
  toFun x := Multiplicative.ofAdd x.b
  map_one' := rfl
  map_mul' x y := rfl

theorem heisenbergZModPow_commutator {k : ℕ} (x y : heisenbergZModPow₂ p k) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  ext <;> simp <;> ring

theorem heisenbergZModPow_prod_central {k : ℕ} (n : ℕ) : ∀ f : Fin n → ZMod (p ^ k),
    (List.ofFn fun i => (⟨0, 0, f i⟩ : heisenbergZModPow₂ p k)).prod = ⟨0, 0, ∑ i, f i⟩ := by
  induction n with
  | zero => intro f; simp; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
    ext <;> simp

variable {F : Type} [Group F] [TopologicalSpace F]

theorem gen_of_free {h : ℕ} {V : Subgroup F} {a : Fin h → V} (hF : FreeSys p V h a) :
    isAbelianPPowerBasis p V a := fun m α =>
  hF (Multiplicative (ZMod (p ^ m))) (isPGroup_multiplicative_zmod_pow₃ p m) (fun i => Multiplicative.ofAdd (α i))

theorem gen_of_surf {g : ℕ} {V : Subgroup F} {a b : Fin g → V} (hS : SurfSys p V g a b) :
    isAbelianPPowerBasis p V (Sum.elim a b) := by
  intro m α
  obtain ⟨t, ⟨htl, hta, htb⟩, hu⟩ := hS.2.2 (Multiplicative (ZMod (p ^ m))) (isPGroup_multiplicative_zmod_pow₃ p m)
    (fun i => Multiplicative.ofAdd (α (.inl i))) (fun i => Multiplicative.ofAdd (α (.inr i)))
    (by simp)
  refine ⟨t, ⟨htl, fun i => ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (.inl i),
    fun i => ht'.2 (.inr i)⟩⟩
  cases i with
  | inl i => exact hta i
  | inr i => exact htb i

theorem false_of_heisenberg_hom [IsTopologicalGroup F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {e : ι → V} (hG : isAbelianPPowerBasis p V e)
    (π : ι → F → ℤ_[p]) (hπ : ∀ i, IsHom p V (π i))
    (he : ∀ i j, π i (e j) = if j = i then 1 else 0)
    (hrep : ∀ lam, IsHom p V lam → ∀ x ∈ V, lam x = ∑ i, lam (e i) * π i x)
    (hAbW : ∀ W : Subgroup F, IsOpen (W : Set F) → HasAbelianisationCoordinates p W)
    (k : ℕ) (x : F) (hx : x ∈ V) (g : F) (hg : g ∈ V)
    (hyp : ∀ lam, IsHom p (Subgroup.closure ({x} ∪ NN p k V)) lam → lam (g * x * g⁻¹) = lam x)
    (α β : ι → ℤ_[p]) (hαz : ∑ i, α i * π i x = 0) (hβz : ∑ i, β i * π i x = 1)
    (hαg : ¬ ‖∑ i, α i * π i g‖ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (Θ : V →* heisenbergZModPow₂ p k) (hΘ : IsLocallyConstant Θ)
    (hΘe : ∀ i, Θ (e i) = ⟨PadicInt.toZModPow k (α i), PadicInt.toZModPow k (β i), 0⟩) :
    False := by
  set r : ℝ := (p : ℝ) ^ (-(k : ℤ)) with hr
  have hr0 : 0 ≤ r := (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
  have hLα := isHom_comb p π hπ α
  have hLβ := isHom_comb p π hπ β
  have hcoef : ∀ (c : ι → ℤ_[p]) j, ∑ i, c i * π i (e j) = c j := by
    intro c j; simp [he]
  have hA : ∀ y : V, (Θ y).a = PadicInt.toZModPow k (∑ i, α i * π i y) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := (heisenbergZModPowFst p k).comp Θ) (by exact hΘ.comp (heisenbergZModPowFst p k)) (red_lc p hLα k)
      (fun j => by
        rw [homReductionModPow_apply, hcoef α j, MonoidHom.comp_apply, hΘe j]; rfl)
    intro y
    have h1 := DFunLike.congr_fun this y
    rw [homReductionModPow_apply, MonoidHom.comp_apply] at h1
    exact Multiplicative.ofAdd.injective h1
  have hB : ∀ y : V, (Θ y).b = PadicInt.toZModPow k (∑ i, β i * π i y) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := (heisenbergZModPowSnd p k).comp Θ) (by exact hΘ.comp (heisenbergZModPowSnd p k)) (red_lc p hLβ k)
      (fun j => by
        rw [homReductionModPow_apply, hcoef β j, MonoidHom.comp_apply, hΘe j]; rfl)
    intro y
    have h1 := DFunLike.congr_fun this y
    rw [homReductionModPow_apply, MonoidHom.comp_apply] at h1
    exact Multiplicative.ofAdd.injective h1
  set W := Subgroup.closure ({x} ∪ NN p k V) with hW
  have hNV : NN p k V ⊆ V := fun y hy => hy.1
  have hWV : W ≤ V := (Subgroup.closure_le V).mpr
    (Set.union_subset (Set.singleton_subset_iff.mpr hx) hNV)
  have hNNof : ∀ y ∈ V, (∀ i, ‖π i y‖ ≤ r) → y ∈ NN p k V := by
    intro y hy hyi
    refine ⟨hy, fun lam hlam => ?_⟩
    rw [hrep lam hlam y hy]
    refine padicInt_norm_sum_le p _ _ hr0 fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hyi i)
  have hNW : NN p k V ⊆ W := fun y hy => Subgroup.subset_closure (Or.inr hy)
  have hxW : x ∈ W := Subgroup.subset_closure (Or.inl rfl)
  have hWo : IsOpen (W : Set F) := by
    apply Subgroup.isOpen_of_mem_nhds W (g := 1)
    have hV1 : (V : Set F) ∈ nhds (1 : F) := hV.mem_nhds V.one_mem
    have hev : ∀ᶠ y in nhds (1 : F), y ∈ V ∧ ∀ i, ‖π i y‖ ≤ r := by
      refine (Filter.eventually_mem_set.mpr hV1).and (Filter.eventually_all.mpr fun i => ?_)
      have hca : ContinuousAt (π i) 1 := (hπ i).1.continuousAt hV1
      have h0 : π i 1 = 0 := isHom_map_one₂ p (hπ i)
      have hball : Metric.closedBall (π i 1) r ∈ nhds (π i 1) :=
        Metric.closedBall_mem_nhds _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
      filter_upwards [hca.preimage_mem_nhds hball] with y hy
      rw [Set.mem_preimage, Metric.mem_closedBall, h0, dist_zero_right] at hy
      exact hy
    filter_upwards [hev] with y hy
    exact hNW (hNNof y hy.1 hy.2)
  have hcV : g * x * g⁻¹ * x⁻¹ ∈ V :=
    V.mul_mem (V.mul_mem (V.mul_mem hg hx) (V.inv_mem hg)) (V.inv_mem hx)
  have hcN : g * x * g⁻¹ * x⁻¹ ∈ NN p k V := by
    refine ⟨hcV, fun lam hlam => ?_⟩
    have : lam (g * x * g⁻¹ * x⁻¹) = 0 := by
      rw [hlam.2 _ (V.mul_mem (V.mul_mem hg hx) (V.inv_mem hg)) _ (V.inv_mem hx),
        hlam.2 _ (V.mul_mem hg hx) _ (V.inv_mem hg), hlam.2 _ hg _ hx,
        isHom_map_inv₃ p hlam hg, isHom_map_inv₃ p hlam hx]
      ring
    rw [this, norm_zero]; exact hr0
  have hcW : g * x * g⁻¹ * x⁻¹ ∈ W := hNW hcN
  have hgxW : g * x * g⁻¹ ∈ W := by
    have := W.mul_mem hcW hxW
    simpa using this
  have hcNW : g * x * g⁻¹ * x⁻¹ ∈ NN p k W := by
    refine ⟨hcW, fun lam hlam => ?_⟩
    have : lam (g * x * g⁻¹ * x⁻¹) = 0 := by
      rw [hlam.2 _ hgxW _ (W.inv_mem hxW), hyp lam hlam, isHom_map_inv₃ p hlam hxW]
      ring
    rw [this, norm_zero]; exact hr0
  have hAW : ∀ w (hw : w ∈ W), (Θ ⟨w, hWV hw⟩).a = 0 := by
    intro w hw
    rw [hA]
    induction hw using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        simp [hαz]
      · rw [toZModPow_eq_zero_iff_norm_le]; exact hy.2 _ hLα
    | one => simp [isHom_map_one₂ p (hπ _)]
    | mul y y' hy hy' ih ih' =>
      simp only [(hπ _).2 y (hWV hy) y' (hWV hy'), mul_add, Finset.sum_add_distrib, map_add]
      rw [ih, ih', add_zero]
    | inv y hy ih =>
      simp only [isHom_map_inv₃ p (hπ _) (hWV hy), mul_neg, Finset.sum_neg_distrib, map_neg]
      rw [ih, neg_zero]
  let T : W →* Multiplicative (ZMod (p ^ k)) :=
    { toFun := fun w => Multiplicative.ofAdd (Θ ⟨w, hWV w.2⟩).c
      map_one' := by
        rw [show (⟨((1 : W) : F), hWV (1 : W).2⟩ : V) = 1 from rfl, map_one]; rfl
      map_mul' := fun w w' => by
        rw [show (⟨((w * w' : W) : F), hWV (w * w').2⟩ : V) = ⟨w, hWV w.2⟩ * ⟨w', hWV w'.2⟩
          from rfl, map_mul, Hs_mul_c, hAW w w.2, zero_mul, add_zero, ofAdd_add] }
  have hTlc : IsLocallyConstant T := by
    have h1 : IsLocallyConstant (fun v : V => Multiplicative.ofAdd (Θ v).c) :=
      hΘ.comp (fun z : heisenbergZModPow₂ p k => Multiplicative.ofAdd z.c)
    exact h1.comp_continuous (continuous_inclusion hWV)
  have hT := (hAbW W hWo).2 k T hTlc ⟨_, hcW⟩ hcNW
  have hT' : (Θ ⟨g * x * g⁻¹ * x⁻¹, hcV⟩).c = 0 := by
    have := congrArg Multiplicative.toAdd hT
    exact this
  rw [show (⟨g * x * g⁻¹ * x⁻¹, hcV⟩ : V) = ⟨g, hg⟩ * ⟨x, hx⟩ * ⟨g, hg⟩⁻¹ * ⟨x, hx⟩⁻¹ from rfl,
    map_mul, map_mul, map_mul, map_inv, map_inv, heisenbergZModPow_commutator] at hT'
  simp only at hT'
  rw [hA, hA, hB, hαz, hβz, map_zero, map_one, mul_one, zero_mul, sub_zero,
    toZModPow_eq_zero_iff_norm_le] at hT'
  exact hαg hT'

end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
