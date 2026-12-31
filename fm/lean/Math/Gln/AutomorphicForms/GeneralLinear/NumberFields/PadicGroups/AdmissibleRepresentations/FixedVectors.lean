import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.CompactGroupMeans

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

section
variable {H H' V W : Type} [Group H] [Group H'] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ H V} {σ : Representation ℂ H W} {σ' : Representation ℂ H' W} {x : V}

variable (ρ) in
def fixedBy (C : Set H) : Submodule ℂ V where
  carrier := {x | Fixed ρ C x}
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c _ ha g hg := by rw [map_smul, ha g hg]
@[simp] theorem mem_fixedBy {C : Set H} : x ∈ fixedBy ρ C ↔ Fixed ρ C x := Iff.rfl
theorem Fixed.mono {A C : Set H} (h : Fixed ρ C x) (le : A ⊆ C) : Fixed ρ A x := fun g hg => h g (le hg)
theorem Fixed.map {C : Set H} (h : Fixed ρ C x) (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) : Fixed σ C (f x) := fun g hg => by rw [← hf, h g hg]
theorem rep_mul (g h : H) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by rw [map_mul]; rfl
theorem Fixed.move {A C : Set H} (h : Fixed ρ C x) {g : H} (hg : ∀ a ∈ A, g⁻¹ * a * g ∈ C) : Fixed ρ A (ρ g x) := fun a ha => by
  rw [← rep_mul, show a * g = g * (g⁻¹ * a * g) by group, rep_mul, h _ (hg a ha)]
theorem rep_ne_zero (g : H) (hx : x ≠ 0) : ρ g x ≠ 0 := fun e => hx ((ρ.apply_bijective g).1 (e.trans (map_zero _).symm))
theorem fixed_dual {C : Subgroup H} {l : Module.Dual ℂ V} : Fixed ρ.dual C l ↔ ∀ κ ∈ C, ∀ x, l (ρ κ x) = l x :=
  ⟨fun h κ hκ x => by have : l (ρ κ⁻¹⁻¹ x) = l x := congr($(h _ (C.inv_mem hκ)) x); rwa [inv_inv] at this, fun h κ hκ => LinearMap.ext fun x => h _ (C.inv_mem hκ) x⟩

theorem comb_apply (ν : H →₀ ℂ) (x : V) : comb ρ ν x = ν.sum fun g c => c • ρ g x := by simp [comb, Finsupp.sum, LinearMap.sum_apply]
@[simp] theorem comb_zero : comb ρ 0 = 0 := rfl
@[simp] theorem comb_single (g : H) (c : ℂ) : comb ρ (Finsupp.single g c) = c • ρ g := Finsupp.sum_single_index (zero_smul _ _)
theorem comb_add (ν ν' : H →₀ ℂ) : comb ρ (ν + ν') = comb ρ ν + comb ρ ν' := Finsupp.sum_add_index' (by simp) (by simp [add_smul])
theorem comb_smul (a : ℂ) (ν : H →₀ ℂ) : comb ρ (a • ν) = a • comb ρ ν := by
  rw [comb, Finsupp.sum_smul_index (by simp), comb, Finsupp.smul_sum]; simp only [mul_smul]
variable (ρ) in
def translationSumLinearMap : (H →₀ ℂ) →ₗ[ℂ] Module.End ℂ V := ⟨⟨comb ρ, comb_add⟩, comb_smul⟩
@[simp] theorem translationSumLinearMap_apply (ν : H →₀ ℂ) : translationSumLinearMap ρ ν = comb ρ ν := rfl
theorem comb_sub (ν ν' : H →₀ ℂ) : comb ρ (ν - ν') = comb ρ ν - comb ρ ν' := map_sub (translationSumLinearMap ρ) ν ν'
theorem comb_sum {ι : Type} (s : Finset ι) (ν : ι → H →₀ ℂ) : comb ρ (∑ i ∈ s, ν i) = ∑ i ∈ s, comb ρ (ν i) := map_sum (translationSumLinearMap ρ) ν s
theorem comb_mapDomain {ι : Type} (j : ι → H) (ν : ι →₀ ℂ) : comb ρ (ν.mapDomain j) = ν.sum fun i c => c • ρ (j i) := Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])
theorem comb_left (g : H) (ν : H →₀ ℂ) : comb ρ (ν.mapDomain (g * ·)) = ρ g * comb ρ ν := by simp only [comb_mapDomain, map_mul]; simp [comb, Finsupp.mul_sum]
theorem comb_right (g : H) (ν : H →₀ ℂ) : comb ρ (ν.mapDomain (· * g)) = comb ρ ν * ρ g := by simp only [comb_mapDomain, map_mul]; simp [comb, Finsupp.sum_mul]
def conv (ν ν' : H →₀ ℂ) : H →₀ ℂ := ν.sum fun g c => c • ν'.mapDomain (g * ·)
theorem comb_conv (ν ν' : H →₀ ℂ) : comb ρ (conv ν ν') = comb ρ ν * comb ρ ν' := by
  rw [conv, Finsupp.sum, comb_sum]; simp only [comb_smul, comb_left]; simp [comb, Finsupp.sum, Finset.sum_mul]
theorem apply_comb (ℓ : V →ₗ[ℂ] W) (ν : H →₀ ℂ) (x : V) : ℓ (comb ρ ν x) = ν.sum fun g c => c • ℓ (ρ g x) := by simp [comb_apply, Finsupp.sum]
theorem map_comb (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (ν : H →₀ ℂ) (x : V) : f (comb ρ ν x) = comb σ ν (f x) := by simp only [apply_comb, hf, comb_apply (ρ := σ)]
theorem comb_mem {S : Submodule ℂ V} {ν : H →₀ ℂ} (h : ∀ g ∈ ν.support, ρ g x ∈ S) : comb ρ ν x ∈ S := by
  rw [comb_apply]; exact S.sum_mem fun g hg => S.smul_mem _ (h g hg)
theorem apply_comb_const {ℓ : V →ₗ[ℂ] W} {ν : H →₀ ℂ} {y : W} (h1 : (ν.sum fun _ c => c) = 1) (h : ∀ g ∈ ν.support, ℓ (ρ g x) = y) : ℓ (comb ρ ν x) = y := by
  rw [apply_comb, Finsupp.sum, Finset.sum_congr rfl fun g hg => by rw [h g hg], ← Finset.sum_smul]; exact (congrArg (· • y) h1).trans (one_smul _ _)
theorem coef_comb (l : Module.Dual ℂ V) (ν : H →₀ ℂ) (x : V) : (fun g => l (ρ g (comb ρ ν x))) = WhittakerRays.act ν fun g => l (ρ g x) := funext fun g => by
  simp only [rep_mul, WhittakerRays.act]; exact apply_comb (ρ := ρ) (l ∘ₗ ρ g) ν x

theorem sub_eq_bot {S : Subrepresentation ρ} : S = ⊥ ↔ ∀ x ∈ S.toSubmodule, x = 0 := Subrepresentation.toSubmodule_injective.eq_iff.symm.trans (Submodule.eq_bot_iff _)
theorem sub_eq_top {S : Subrepresentation ρ} : S = ⊤ ↔ ∀ x, x ∈ S.toSubmodule := Subrepresentation.toSubmodule_injective.eq_iff.symm.trans Submodule.eq_top_iff'
theorem sub_ne_bot {S : Subrepresentation ρ} : S ≠ ⊥ ↔ ∃ x ∈ S.toSubmodule, x ≠ 0 := by simp [sub_eq_bot]
variable (ρ) in
def generated (s : Set V) : Subrepresentation ρ where
  toSubmodule := Submodule.span ℂ {y | ∃ g, ∃ x ∈ s, ρ g x = y}
  apply_mem_toSubmodule g _ hy := by
    refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (ρ g))).2 ?_ hy
    rintro _ ⟨h, x, hx, rfl⟩
    exact Submodule.subset_span ⟨g * h, x, hx, rep_mul g h x⟩
theorem mem_generated {s : Set V} (hx : x ∈ s) : x ∈ (generated ρ s).toSubmodule := Submodule.subset_span ⟨1, x, hx, by simp⟩
theorem generated_le {s : Set V} {S : Subrepresentation ρ} : generated ρ s ≤ S ↔ ∀ x ∈ s, x ∈ S.toSubmodule :=
  ⟨fun h _ hx => h (mem_generated hx), fun h => (Submodule.span_le (p := S.toSubmodule)).2 fun _ ⟨g, x, hx, e⟩ => e ▸ S.apply_mem_toSubmodule g (h x hx)⟩
theorem comb_mem_sub {S : Subrepresentation ρ} (hx : x ∈ S.toSubmodule) (ν : H →₀ ℂ) : comb ρ ν x ∈ S.toSubmodule := comb_mem fun g _ => S.apply_mem_toSubmodule g hx
theorem mem_generated_singleton {y : V} : y ∈ (generated ρ {x}).toSubmodule ↔ ∃ ν, comb ρ ν x = y := by
  refine ⟨fun h => ?_, fun ⟨ν, e⟩ => e ▸ comb_mem_sub (mem_generated (Set.mem_singleton x)) ν⟩
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨g, _, rfl, rfl⟩ := h; exact ⟨Finsupp.single g 1, by simp⟩
  | zero => exact ⟨0, rfl⟩
  | add _ _ _ _ a b => obtain ⟨ν, rfl⟩ := a; obtain ⟨ν', rfl⟩ := b; exact ⟨ν + ν', by simp [comb_add]⟩
  | smul c _ _ a => obtain ⟨ν, rfl⟩ := a; exact ⟨c • ν, by simp [comb_smul]⟩
theorem isIrreducible_iff : ρ.IsIrreducible ↔ Nontrivial V ∧ ∀ S : Subrepresentation ρ, S ≠ ⊥ → S = ⊤ := by
  refine ⟨fun h => ⟨?_, fun S => (eq_bot_or_eq_top S).resolve_left⟩, fun ⟨_, h⟩ => ?_⟩
  · obtain ⟨x, -, hx⟩ := sub_ne_bot.1 (top_ne_bot (α := Subrepresentation ρ))
    exact nontrivial_of_ne x 0 hx
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact isSimpleOrder_iff_isAtom_top.2 ⟨sub_ne_bot.2 ⟨x, trivial, hx⟩, fun S hS => by_contra fun c => hS.ne (h S c)⟩
theorem isIrreducible_iff_comb : ρ.IsIrreducible ↔ Nontrivial V ∧ ∀ x ≠ 0, ∀ y, ∃ ν, comb ρ ν x = y := isIrreducible_iff.trans <| and_congr_right fun _ =>
  ⟨fun h x hx y => mem_generated_singleton.1 (sub_eq_top.1 (h _ (sub_ne_bot.2 ⟨x, mem_generated (Set.mem_singleton x), hx⟩)) y), fun h _ hS =>
    have ⟨x, a, b⟩ := sub_ne_bot.1 hS; sub_eq_top.2 fun y => have ⟨ν, e⟩ := h x b y; e ▸ comb_mem_sub a ν⟩
theorem isIrreducible_of_surjective (h : ρ.IsIrreducible) [Nontrivial W] (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (hs : Function.Surjective f) : σ.IsIrreducible := by
  refine isIrreducible_iff_comb.2 ⟨inferInstance, hs.forall.2 fun x hx => hs.forall.2 fun y => ?_⟩
  obtain ⟨ν, e⟩ := (isIrreducible_iff_comb.1 h).2 x (fun c => hx (by simp [c])) y
  exact ⟨ν, by rw [← map_comb f hf, e]⟩
end

end GeneralLinearForms.LocalBijection
