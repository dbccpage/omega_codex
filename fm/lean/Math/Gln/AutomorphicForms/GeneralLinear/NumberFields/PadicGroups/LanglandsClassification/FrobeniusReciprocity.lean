import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.InducedSpace

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {h : m + m' = n} {τ : Irr v m} {τ' : Irr v m'} {e : Level v} {I : Adm v n} {x x' : I.V}
  {φ φ' : (Blk n m' → kv v) → ℂ}

section
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {ℓ : I.V →ₗ[ℂ] Y} {y y' : Y}
theorem isSection_iff : IsSection I h ℓ φ y x ↔ (∀ g, cornerRank m m' g < m' → ℓ (I.ρ g x) = 0) ∧ ∀ z, ℓ (I.ρ (swapUnit v h * uni z) x) = φ z • y :=
  and_congr_right fun _ => ⟨fun H z => H _ z (swapUnit_val h), fun H _ z c => eq_shuf_of_val_eq_shuffle m.zero_le h.le c ▸ H z⟩
namespace IsSection
theorem value (S : IsSection I h ℓ φ y x) (z) : ℓ (I.ρ (swapUnit v h * uni z) x) = φ z • y := (isSection_iff.1 S).2 z
theorem congr (S : IsSection I h ℓ φ y x) (H : ∀ z, φ z • y = φ' z • y') : IsSection I h ℓ φ' y' x := ⟨S.1, fun w z c => H z ▸ S.2 w z c⟩
theorem zero (H : ∀ z, φ z • y = 0) : IsSection I h ℓ φ y 0 := ⟨fun _ _ => by simp, fun _ z _ => by simp [H z]⟩
theorem add_left (S : IsSection I h ℓ φ y x) (S' : IsSection I h ℓ φ' y x') : IsSection I h ℓ (φ + φ') y (x + x') :=
  ⟨fun g c => by rw [map_add, map_add, S.1 g c, S'.1 g c, add_zero], fun w z c => by rw [map_add, map_add, S.2 w z c, S'.2 w z c, Pi.add_apply, add_smul]⟩
theorem add_right (S : IsSection I h ℓ φ y x) (S' : IsSection I h ℓ φ y' x') : IsSection I h ℓ φ (y + y') (x + x') :=
  ⟨fun g c => by rw [map_add, map_add, S.1 g c, S'.1 g c, add_zero], fun w z c => by rw [map_add, map_add, S.2 w z c, S'.2 w z c, smul_add]⟩
theorem smul_right (S : IsSection I h ℓ φ y x) (c : ℂ) : IsSection I h ℓ φ (c • y) (c • x) :=
  ⟨fun g d => by rw [map_smul, map_smul, S.1 g d, smul_zero], fun w z d => by rw [map_smul, map_smul, S.2 w z d, smul_comm]⟩
theorem smul_left (S : IsSection I h ℓ φ y x) (c : ℂ) : IsSection I h ℓ (c • φ) y (c • x) := (S.smul_right c).congr fun z => by rw [Pi.smul_apply, smul_assoc, smul_comm]
theorem sum_left {ι : Type} {s : Finset ι} {φ : ι → (Blk n m' → kv v) → ℂ} {x : ι → I.V} (S : ∀ i ∈ s, IsSection I h ℓ (φ i) y (x i)) : IsSection I h ℓ (∑ i ∈ s, φ i) y (∑ i ∈ s, x i) :=
  ⟨fun g c => by rw [map_sum, map_sum]; exact Finset.sum_eq_zero fun i a => (S i a).1 g c,
    fun w z c => by rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_congr rfl fun i a => (S i a).2 w z c⟩
theorem off (S : IsSection I h ℓ φ y x) {p} (hp : p ∈ parab m') (g) (c : cornerRank m m' g < m') : ℓ (I.ρ g (I.ρ p x)) = 0 := by
  rw [← rep_mul]; exact S.1 _ (by rwa [cornerRank_right hp])
theorem translate (S : IsSection I h ℓ φ y x) (z₀ : Blk n m' → kv v) : IsSection I h ℓ (fun z => φ (z + z₀)) y (I.ρ (uni z₀) x) :=
  ⟨S.off (parab_of_upper _ (uni_mem_upper z₀)), fun w z c => by rw [← rep_mul, mul_assoc, ← uni_add, S.2 w _ c]⟩
end IsSection
end

variable {ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {y : τ.V ⊗[ℂ] τ'.V}
namespace Adm.IsInduced
open ParabolicInducedRepresentation
variable (H : I.IsInduced h τ τ' ℓ)
include H
theorem equivariant_functional_comp_action (x : I.V) : IsParabolicEquivariant h τ τ' fun g => ℓ (I.ρ g x) := (H.mapsTo (Set.mem_univ x)).1
theorem jacquet : I.IsJacquet h τ τ' ℓ := fun g a b x c => by simpa using H.equivariant_functional_comp_action x g a b 1 c
theorem ext (c : ∀ g, ℓ (I.ρ g x) = ℓ (I.ρ g x')) : x = x' := H.injOn trivial trivial (funext c)
theorem exists_ne (c : x ≠ 0) : ∃ g, ℓ (I.ρ g x) ≠ 0 := not_forall.1 fun d => c (H.ext fun g => by simp [d g])
theorem exists_vector {f} (a : IsParabolicEquivariant h τ τ' f) (b : ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g) : ∃ x, ∀ g, ℓ (I.ρ g x) = f g :=
  (H.surjOn ⟨a, e, b⟩).imp fun _ c => congrFun c.2
theorem fixed_iff {C} : Fixed I.ρ C x ↔ ∀ κ ∈ C, ∀ g, ℓ (I.ρ (g * κ) x) = ℓ (I.ρ g x) :=
  forall₂_congr fun κ _ => ⟨fun c g => by rw [rep_mul, c], fun c => H.ext fun g => by rw [← rep_mul, c]⟩
theorem value_mem (c : Fixed I.ρ (e.grp n) x) {o} (ho : o ∈ KO v n) : ℓ (I.ρ o x) ∈ leviFixed τ τ' e := (H.equivariant_functional_comp_action x).value (H.fixed_iff.1 c) ho
theorem frobenius (π : Adm v n) (ℓ') (J : π.IsJacquet h τ τ' ℓ') : ∃ f : π.ρ.IntertwiningMap I.ρ, ∀ x, ℓ (f x) = ℓ' x := by
  have k (x : π.V) : ∃ x', ∀ g, ℓ (I.ρ g x') = ℓ' (π.ρ g x) := have ⟨_, c⟩ := π.exists_level x
    H.exists_vector (fun y a b g d => by rw [rep_mul, J _ _ _ _ d]) fun κ d g => by rw [rep_mul, c κ d]
  choose f hf using k
  refine ⟨⟨⟨⟨f, fun a b => H.ext fun g => by simp [hf]⟩, fun a b => H.ext fun g => by simp [hf]⟩, fun y => LinearMap.ext fun x => H.ext fun g => ?_⟩, fun x => by simpa using hf x 1⟩
  change ℓ (I.ρ g (f (π.ρ y x))) = ℓ (I.ρ g (I.ρ y (f x)))
  rw [hf, ← rep_mul, ← rep_mul, hf]
theorem section_unique (S : IsSection I h ℓ φ y x) (S' : IsSection I h ℓ φ y x') : x = x' := H.ext fun g => by
  rcases (cornerRank_le (k := m') (g := g) h).lt_or_eq with d | d
  · rw [S.1 g d, S'.1 g d]
  · obtain ⟨p, hp, t, rfl⟩ := (openCell h).1 d
    obtain ⟨a, b, c⟩ := exists_blocks h hp
    rw [rep_mul, rep_mul p, H.jacquet _ _ _ _ c, H.jacquet _ _ _ _ c, S.value, S'.value]
theorem exists_section (a : IsLocallyConstant φ) (b : HasCompactSupport φ) (y) : ∃ x, IsSection I h ℓ φ y x := by
  obtain ⟨f, c, c0, c1⟩ := exists_fun h φ y
  have i : ∀ᶠ z' in 𝓝 (0 : Blk n m' → kv v), ∀ z ∈ tsupport φ, φ (z' + z) = φ z := b.isCompact.eventually_forall_of_forall_eventually fun z _ =>
    (((a.comp_continuous continuous_add).eventually_eq (0, z)).and ((a.comp_continuous continuous_snd).eventually_eq (0, z))).mono fun p d => by simp_all
  obtain ⟨ε, p, i⟩ := Metric.eventually_nhds_iff.1 i
  obtain ⟨e', p⟩ := Level.exists_lt (v := v) p
  obtain ⟨e, p', hy⟩ := exists_level_levi τ τ' e' y
  have j : ∀ᶠ κ in 𝓝 (1 : GLv v n), ∀ z ∈ tsupport φ, uni z * κ * (uni z)⁻¹ ∈ e.grp n := b.isCompact.eventually_forall_of_forall_eventually fun z _ =>
    (((continuous_uni.comp continuous_snd).mul continuous_fst).mul (continuous_uni.comp continuous_snd).inv).continuousAt.preimage_mem_nhds ((e.isOpen n).mem_nhds (by simpa using e.one_mem))
  obtain ⟨d, j⟩ := Level.exists_grp_subset j
  obtain ⟨x, hx⟩ := H.exists_vector (e := d) c (c.right c0 c1 ((mem_leviFixed τ τ').2 hy)
    (fun z z' s t => i (by rw [dist_zero_right]; exact (t.trans p').trans_lt p) z (subset_tsupport _ s)) (D := d.sub n) fun κ s z t => j s z (subset_tsupport _ t))
  exact ⟨x, isSection_iff.2 ⟨fun g s => (hx g).trans (c0 g s), fun z => (hx _).trans (c1 z)⟩⟩
omit H in
theorem _root_.GeneralLinearForms.LocalBijection.ParabolicInducedRepresentation.IsParabolicEquivariant.right_ball {f} (c : IsParabolicEquivariant h τ τ' f) (c0 : ∀ g, cornerRank m m' g < m' → f g = 0)
    (c1 : ∀ z : Blk n m' → kv v, f (swapUnit v h * uni z) = (if ‖z‖ ≤ ‖e.1‖ then 1 else 0 : ℂ) • y) (hy : y ∈ leviFixed τ τ' e) : ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g :=
  have k {z : Blk n m' → kv v} (s : (if ‖z‖ ≤ ‖e.1‖ then 1 else 0 : ℂ) ≠ 0) : ‖z‖ ≤ ‖e.1‖ := by simpa using s
  c.right c0 c1 hy (fun z z' s t => by rw [ite_eq_left (k s), ite_eq_left ((IsUltrametricDist.norm_add_le_max ..).trans (max_le t (k s)))]) (D := e.sub n)
    fun κ s z t => (Level.conj_iff (Level.mem_maximalCompact₃ (uni_mem_grp.2 (k t)))).1 s
theorem fixed_ball (S : IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x) (hy : y ∈ leviFixed τ τ' e) : Fixed I.ρ (e.grp n) x :=
  H.fixed_iff.2 ((H.equivariant_functional_comp_action x).right_ball S.1 S.value hy)
theorem exists_ball (hy : y ∈ leviFixed τ τ' e) : ∃ x, IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x :=
  have ⟨_, c, c0, c1⟩ := exists_fun h (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y
  (H.exists_vector c (c.right_ball c0 c1 hy)).imp fun _ hx => isSection_iff.2 ⟨fun g s => (hx g).trans (c0 g s), fun z => (hx _).trans (c1 z)⟩
theorem surjective : Function.Surjective ℓ := fun y => (Level.nonempty v).elim fun e =>
  have ⟨_, _, a⟩ := exists_level_levi τ τ' e y; have ⟨_, S⟩ := H.exists_ball ((mem_leviFixed τ τ').2 a); ⟨_, (S.value 0).trans (by simp)⟩
theorem section_levi (h' : m' + m = n) (S : IsSection I h ℓ φ y x) (a : GLv v m) (b : GLv v m') :
    IsSection I h ℓ (fun z => φ ((upperRightBlockEquiv h').symm (b⁻¹.val * upperRightBlockEquiv h' z * a.val))) (levi τ τ' a b y) (I.ρ (bd h' (b, a)) x) :=
  isSection_iff.2 ⟨S.off (blocks_bd h' b a).parab, fun z => by
    have c := bd_uni h' b⁻¹ a⁻¹ z
    rw [inv_inv] at c
    rw [← map_smul, ← S.value, ← H.jacquet _ _ _ _ (blocks_bd h a b), ← c, ← swapUnit_bd h h', ← rep_mul, ← rep_mul, ← Prod.inv_mk, map_inv]
    congr 3; group⟩
theorem generate (S : Subrepresentation I.ρ) (hS : ∀ (e : Level v), ∀ y ∈ leviFixed τ τ' e, ∀ x, IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x → x ∈ S.toSubmodule) : S = ⊤ := by
  refine sub_eq_top.2 fun x => ?_
  obtain ⟨e, hx⟩ := I.exists_level x
  obtain ⟨R, a, b⟩ := exists_points h τ τ' e
  have k (T : Finset (GLv v n)) : (∀ s ∈ T, s ∈ KO v n) → ∀ x, Fixed I.ρ (e.grp n) x → (∀ s ∈ R, s ∉ T → ℓ (I.ρ s x) = 0) → x ∈ S.toSubmodule := by
    induction T using Finset.induction_on with
    | empty => exact fun _ x c d => H.ext (x' := 0) (fun g => by simpa using congrFun (b _ (H.equivariant_functional_comp_action x) (H.fixed_iff.1 c) fun s i => d s i (by simp)) g) ▸ zero_mem _
    | insert s T _ ih =>
      intro t x c d
      have hs := t s (by simp)
      have hy := H.value_mem c hs
      obtain ⟨x', Sx⟩ := H.exists_ball hy
      have o := mul_mem (inv_mem hs) (swapUnit_mem_maximalCompact h)
      have c' : Fixed I.ρ (e.grp n) (x - I.ρ (s⁻¹ * swapUnit v h) x') := (I.fixed e).sub_mem c (move_mem_fixed o (H.fixed_ball Sx hy))
      have z : ℓ (I.ρ s (x - I.ρ (s⁻¹ * swapUnit v h) x')) = 0 := by
        rw [map_sub, map_sub, ← rep_mul, mul_inv_cancel_left, sub_eq_zero]; simpa [uni_zero] using (Sx.value 0).symm
      refine (S.toSubmodule.sub_mem_iff_left (S.apply_mem_toSubmodule (s⁻¹ * swapUnit v h) (hS e _ hy _ Sx))).1 (ih (fun r i => t r (by simp [i])) _ c' fun r i j => ?_)
      by_cases u : ℓ (I.ρ (r * (s⁻¹ * swapUnit v h)) x') = 0
      · obtain rfl | w := eq_or_ne r s
        · exact z
        · rw [map_sub, map_sub, ← rep_mul, u, d r i (by simp [w, j]), sub_zero]
      · obtain ⟨p, hp, t, w⟩ := (openCell h).1 ((cornerRank_le h).eq_of_not_lt fun c => u (Sx.1 _ c))
        have ht : ‖t‖ ≤ ‖e.1‖ := by_contra fun c => u (w ▸ (H.equivariant_functional_comp_action x').zero hp ((Sx.value t).trans (by rw [ite_eq_right c, zero_smul])))
        rw [eq_mul_inv_of_mul_eq w, mul_assoc]
        refine (H.equivariant_functional_comp_action _).zero hp ?_
        rw [← z, ← H.fixed_iff.1 c' _ ((Level.conj_iff o).1 (uni_mem_grp.2 ht)) s]
        congr 3; group
  exact k R a x hx fun s i j => (j i).elim
end Adm.IsInduced

end GeneralLinearForms.LocalBijection
