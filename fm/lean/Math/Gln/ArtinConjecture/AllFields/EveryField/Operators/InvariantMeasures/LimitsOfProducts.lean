import Gln.ArtinConjecture.AllFieldsProofs.Operators.WildBoundarySums.AllWildPlaces
import Gln.ForMathlib.Compatibility.MemLp
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.InvariantMeasures₂
open TestVectors₂.PartialKernel ArtinAllFieldsProofs.WildPlaceContraction
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Loc (Curve Model)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {ι P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ]
  [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A]

theorem pi_ind {β : P → Type} (X Y : ∀ v, Set (β v)) (Z : (∀ v, β v) → Prop) (le : ∀ v, X v ⊆ Y v) (h : ∀ w, (∀ v, w v ∈ X v) → Z w)
    (step : ∀ w, (∀ v, w v ∈ Y v) → ∀ u, (∀ x ∈ X u, Z (update w u x)) → Z w) (w) (hw : ∀ v, w v ∈ Y v) : Z w := by
  suffices ∀ (s : Finset P) w, (∀ v, w v ∈ Y v) → (∀ v ∉ s, w v ∈ X v) → Z w from this .univ w hw (by simp)
  intro s
  induction s using Finset.induction with
  | empty => exact fun w _ k => h w (by simpa using k)
  | insert u s _ ih =>
    exact fun w a b => step w a u fun x m => ih _ ((forall_update_iff w fun v y => y ∈ Y v).2 ⟨le u m, fun v _ => a v⟩)
      ((forall_update_iff w fun v y => v ∉ s → y ∈ X v).2 ⟨fun _ => m, fun v c d => b v (by simp [c, d])⟩)

def hull (X : Set (ι → ℂ_[p])) : Submodule ℂ_[p] (ι → ℂ_[p]) where
  carrier := {x | Tendsto x cofinite (𝓝 0) ∧ ∀ (r : ι → ℂ_[p]) (C : NNReal), (∀ i, ‖r i‖ ≤ C) → (∀ t ∈ X, HasSum (fun i => r i * t i) 0) → HasSum (fun i => r i * x i) 0}
  zero_mem' := ⟨tendsto_const_nhds, fun _ _ _ _ => by simp⟩
  add_mem' h k := ⟨by simpa [Pi.add_def] using h.1.add k.1, fun r C a b => by simpa [mul_add] using (h.2 r C a b).add (k.2 r C a b)⟩
  smul_mem' c _ h := ⟨by simpa [Pi.smul_def] using h.1.const_mul c, fun r C a b => by simpa [mul_left_comm c] using (h.2 r C a b).mul_left c⟩

theorem summable_mul_prod_poleAt (D : Dual F N) {w : ∀ v, Pole p ((F v).Idx N) → ℂ_[p]} (h : ∀ v, Tendsto (w v) cofinite (𝓝 0)) :
    Summable fun α => (D α : ℂ_[p]) * ∏ v, w v (poleAt v α) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm (fun _ => (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (WittRing.norm_le _))) (tendsto_zero_iff_norm_tendsto_zero.1 ((hasSum_pi_prod fun v =>
      (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (h v)).hasSum).summable.tendsto_cofinite_zero.comp (poles F N).injective.tendsto_cofinite))

variable {X : ∀ v, Set (Pole p ((F v).Idx N) → ℂ_[p])} {D : Dual F N}

theorem kills_hull (nul : ∀ v, ∀ x ∈ X v, Tendsto x cofinite (𝓝 0))
    (h : ∀ w : ∀ v, _, (∀ v, w v ∈ X v) → ∑' α, (D α : ℂ_[p]) * ∏ v, w v (poleAt v α) = 0) :
    ∀ w : ∀ v, _, (∀ v, w v ∈ hull (X v)) → ∑' α, (D α : ℂ_[p]) * ∏ v, w v (poleAt v α) = 0 := by
  refine pi_ind X (fun v => hull (X v)) _ (fun v x m => ⟨nul v x m, fun _ _ _ k => k x m⟩) h fun w hw u k => ?_
  let r a := ∑' α : poleAt u ⁻¹' {a}, (D α.1 : ℂ_[p]) * ∏ v ∈ {u}ᶜ, w v (poleAt v α.1)
  have e x (n : Tendsto x cofinite (𝓝 0)) : HasSum (fun a => r a * x a) (∑' α, (D α : ℂ_[p]) * ∏ v, update w u x v (poleAt v α)) := by
    refine ((summable_mul_prod_poleAt D ((forall_update_iff w fun v y => Tendsto y cofinite (𝓝 0)).2 ⟨n, fun v _ => (hw v).1⟩)).hasSum.tsum_fiberwise
      (poleAt u)).congr_fun fun a => tsum_mul_right.symm.trans (tsum_congr fun α => ?_)
    rw [prod_update_poleAt, show poleAt u α.1 = a from α.2]; ring
  choose C C1 hC using fun v => exists_bound (hw v).1
  have C0 : 0 ≤ ∏ v ∈ {u}ᶜ, C v := Finset.prod_nonneg fun v _ => zero_le_one.trans (C1 v)
  rw [← update_eq_self u w]
  refine (e _ (hw u).1).unique ((hw u).2 r ⟨_, C0⟩ (fun a => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg C0 fun α => ?_)
    fun t m => k t m ▸ e t (nul u t m))
  rw [norm_mul, norm_prod]
  exact (mul_le_of_le_one_left (by positivity) (WittRing.norm_le _)).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hC v _)

variable (Λ) in
def wittHullVectors (X : Set (ι → ℂ_[p])) : Set (ι → Λ) := (fun (x : ι → Witt p) i => algebraMap (Witt p) Λ (x i)) '' {x | (fun i => (x i : ℂ_[p])) ∈ hull X}

variable (A) in
def lims (X : Set (ι → Λ)) : Submodule A (ι → A) where
  carrier := {w | TendsToZeroInFinite Λ cofinite w ∧ ∀ r : ι → A, TestVectors₂.PartialKernel.Bdd Λ r → (∀ x ∈ X, fs Λ (fun i => algebraMap Λ A (x i) * r i) = 0) → fs Λ (fun i => w i * r i) = 0}
  zero_mem' := ⟨.zero (by simp), fun _ _ _ => by simp⟩
  add_mem' h k := ⟨h.1.add k.1, fun r a b => by simpa [add_mul, h.2 r a b, k.2 r a b] using fs_add (h.1.mul a) (k.1.mul a)⟩
  smul_mem' c _ h := ⟨h.1.const_mul c, fun r a b => by simpa [mul_assoc, h.2 r a b] using fs_mul (h.1.mul a) c⟩

theorem span_lims {X : Set (ι → ℂ_[p])} {w} (h : w ∈ Submodule.span Λ (wittHullVectors Λ X)) :
    TendsToZeroInFinite Λ cofinite w ∧ (fun i => algebraMap Λ A (w i)) ∈ lims A (wittHullVectors Λ X) := by
  induction h using Submodule.span_induction with
  | mem x m =>
    have n : TendsToZeroInFinite Λ cofinite x := by obtain ⟨x, m, rfl⟩ := m; exact nul_algebraMap_witt_of_tendsto_zero Λ m.1
    exact ⟨n, n.map (Algebra.linearMap Λ A), fun _ _ k => k x m⟩
  | zero => exact ⟨.zero (by simp), by simp only [Pi.zero_apply, map_zero]; exact zero_mem _⟩
  | add x y _ _ h k => exact ⟨h.1.add k.1, by simpa [Pi.add_def] using add_mem h.2 k.2⟩
  | smul c x _ h => exact ⟨h.1.smul fun _ => c, by simpa only [Pi.smul_def, smul_eq_mul, map_mul] using Submodule.smul_mem _ (algebraMap Λ A c) h.2⟩

theorem mem_lims {X : Set (ι → ℂ_[p])} {w : ι → Λ} (h : ∀ j : ℕ, w ∈ Submodule.span Λ (wittHullVectors Λ X) ⊔ .pi .univ fun _ => maximalIdeal Λ ^ j) :
    (fun i => algebraMap Λ A (w i)) ∈ lims A (wittHullVectors Λ X) := by
  choose x hx y hy e using fun j => Submodule.mem_sup.1 (h j)
  replace hx j := span_lims (A := A) (hx j)
  have n : TendsToZeroInFinite Λ cofinite w := ⟨⊤, Module.Finite.fg_top, fun j => ((hx j).1.mem j).mono fun i m => by
    rw [← e j, smul_eq_mul, Ideal.mul_top]; exact add_mem m (hy j i trivial)⟩
  refine ⟨n.map (Algebra.linearMap Λ A), fun r b k => ?_⟩
  have ⟨B, fg, m⟩ := b
  refine TendsToZeroInFinite.unique (Λ := Λ) (l := (⊤ : Filter Unit)) (x := 0) ⟨B, fg, fun j => .of_forall fun _ => ?_⟩ (.zero (by simp))
  have ny : TendsToZeroInFinite Λ cofinite fun i => algebraMap Λ A (y j i) :=
    ((n.add ((hx j).1.smul fun _ => -1)).map (Algebra.linearMap Λ A)).of_eq (by simp [← e j])
  simp only [Pi.zero_apply, sub_zero, ← e j, Pi.add_apply, map_add, add_mul]
  rw [fs_add ((hx j).2.1.mul b) (ny.mul b), (hx j).2.2 r b k, zero_add]
  exact fs_closed (ny.mul b) fun i => Algebra.smul_def (y j i) (r i) ▸ Submodule.smul_mem_smul (hy j i trivial) (m i)

theorem kills_lims (nul : ∀ v, ∀ x ∈ X v, Tendsto x cofinite (𝓝 0))
    (h : ∀ w : ∀ v, _, (∀ v, w v ∈ X v) → ∑' α, (D α : ℂ_[p]) * ∏ v, w v (poleAt v α) = 0) :
    ∀ w : ∀ v, _, (∀ v, w v ∈ lims A (wittHullVectors Λ (X v))) → tn Λ D w = 0 := by
  have le v x (m : x ∈ wittHullVectors Λ (X v)) := (span_lims (A := A) (Submodule.subset_span m)).2
  refine pi_ind (β := fun v => Pole p ((F v).Idx N) → A) (fun v => (fun x i => algebraMap Λ A (x i)) '' wittHullVectors Λ (X v)) (fun v => lims A (wittHullVectors Λ (X v))) _
    (by rintro v _ ⟨x, m, rfl⟩; exact le v x m) (fun w m => ?_) fun w hw u k => ?_
  · simp only [wittHullVectors, Set.image_image] at m
    choose x hx e using m
    have := (summable_mul_prod_poleAt D fun v => (hx v).1).hasSum
    rw [kills_hull nul h _ hx] at this
    simpa [tn, ← e] using fs_witt (Λ := Λ) (A := A) (x := D) (z := fun α => ∏ v, x v (poleAt v α)) (y := 0) (by simpa [mul_comm] using this)
  have n v := (hw v).1
  rw [← update_eq_self u w, tn_update_eq_fs_mul_tn_del n D (n u)]
  exact (hw u).2 _ (bdd_tn_update_del n D u) fun x m => (tn_update_eq_fs_mul_tn_del n D (le u x m).1).symm.trans (k _ ⟨x, m, rfl⟩)

end ArtinAllFields.EF.Op.InvariantMeasures₂
