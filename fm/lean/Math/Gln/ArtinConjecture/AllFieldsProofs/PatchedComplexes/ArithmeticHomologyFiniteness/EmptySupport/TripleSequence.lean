import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.EmptySupport.LongExactSequence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) (π : Submodule R (GA K N → W))

def pSys (ok bd : List (SubspaceFlagVertex K N) → Prop) : Sys R (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → W) :=
  { X.sys (coef S (cong p K N) π) .univ with
    sub := fun s => if ok s then coef S (cong p K N) π else ⊥
    null := fun s => if bd s then ⊤ else ⊥ }

structure IsPair (ok bd : List (SubspaceFlagVertex K N) → Prop) : Prop where
  admissibleAnti : ∀ ⦃t s : List (SubspaceFlagVertex K N)⦄, t ≠ [] → t ⊆ s → ok s → ok t
  bd_anti : ∀ ⦃t s : List (SubspaceFlagVertex K N)⦄, t ≠ [] → t ⊆ s → bd s → bd t
  admissibleSmul : ∀ (γ : GeneralLinearOver K N) s, ok s → ok (s.map (γ • ·))
  bd_act : ∀ (γ : GeneralLinearOver K N) s, bd s → bd (s.map (γ • ·))

variable {X S π}

omit [Fact p.Prime] in
theorem mem_sub_pSys {ok bd : List (SubspaceFlagVertex K N) → Prop} {s} {a : GA K N → W} :
    a ∈ (pSys X S π ok bd).sub s ↔ if ok s then a ∈ coef S (cong p K N) π else a = 0 := by
  simp only [pSys]; split_ifs <;> simp

omit [Fact p.Prime] in
theorem mem_null_pSys {ok bd : List (SubspaceFlagVertex K N) → Prop} {s} {a : GA K N → W} :
    a ∈ (pSys X S π ok bd).null s ↔ bd s ∨ a = 0 := by
  simp only [pSys]; split_ifs with h <;> simp [h]

theorem valid_pSys {ok bd : List (SubspaceFlagVertex K N) → Prop} (hp : IsPair ok bd) : (pSys X S π ok bd).Valid := by
  have v₀ := X.valid_sys (S := S) (U := cong p K N) (π := π) (A := .univ)
  refine ⟨v₀.act_one, v₀.act_mul, v₀.free, v₀.lin, v₀.ρ_one, v₀.ρ_mul, ?_, ?_, ?_, ?_⟩
  · intro t s ne ts a ha
    rw [mem_sub_pSys] at ha ⊢
    by_cases hs : ok s
    · rw [if_pos hs] at ha; rw [if_pos (hp.admissibleAnti ne ts hs)]; exact ha
    · rw [if_neg hs] at ha; split_ifs <;> simp [ha]
  · intro t s ne ts a ha
    rw [mem_null_pSys] at ha ⊢
    exact ha.imp_left (hp.bd_anti ne ts)
  · intro γ s a ha
    rw [mem_sub_pSys] at ha ⊢
    by_cases hs : ok s
    · rw [if_pos hs] at ha
      rw [if_pos (show ok (s.map ((pSys X S π ok bd).act γ)) from hp.admissibleSmul γ s hs)]
      exact v₀.sub_act γ s a ha
    · rw [if_neg hs] at ha; subst ha
      have := (v₀.lin γ).map_zero
      split_ifs <;> simp [pSys, this]
  · intro γ s a ha
    rw [mem_null_pSys] at ha ⊢
    rcases ha with ha | ha
    · exact .inl (hp.bd_act γ s ha)
    · rw [ha]; exact .inr (v₀.lin γ).map_zero

omit [Fact p.Prime] in
theorem isMap_pSys {ok bd ok' bd' : List (SubspaceFlagVertex K N) → Prop} (hok : ∀ s, s ≠ [] → ok s → ok' s)
    (hbd : ∀ s, s ≠ [] → ok s → bd s → bd' s) : (pSys X S π ok bd).IsMap (pSys X S π ok' bd') id id id := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun s ne a m => ?_,
    fun s ne a m z => ?_⟩
  · rw [List.map_id, id, mem_sub_pSys]
    rw [mem_sub_pSys] at m
    by_cases h : ok s
    · rw [if_pos h] at m; rw [if_pos (hok s ne h)]; exact m
    · rw [if_neg h] at m; split_ifs <;> simp [m]
  · rw [List.map_id, id, mem_null_pSys]
    rw [mem_sub_pSys] at m
    rw [mem_null_pSys] at z
    split_ifs at m with h
    · exact z.imp_left (hbd s ne h)
    · exact .inr m

theorem triple {Z Y Y' : List (SubspaceFlagVertex K N) → Prop} (v₁ : (pSys X S π Y Z).Valid) (v₂ : (pSys X S π Y' Z).Valid)
    (v₃ : (pSys X S π Y' Y).Valid) (zy : ∀ s, Z s → Y s) (yy : ∀ s, Y s → Y' s) :
    let i := (pSys X S π Y Z).map (pSys X S π Y' Z) id id
    let r := (pSys X S π Y' Z).map (pSys X S π Y' Y) id id
    IsHom 0 i ∧ IsHom 0 r ∧ Function.Injective i ∧ Function.Exact i r ∧ Function.Surjective r := by
  intro i r
  have hi : (pSys X S π Y Z).IsMap (pSys X S π Y' Z) id id id := isMap_pSys (fun s _ => yy s) fun _ _ _ z => z
  have hr : (pSys X S π Y' Z).IsMap (pSys X S π Y' Y) id id id := isMap_pSys (fun _ _ y => y) fun s _ _ z => zy s z
  have ei {s f} (m : f ∈ (pSys X S π Y Z).sub s) : i (Sys.of _ s f) = Sys.of _ s f := (hi.map_of m).trans (by simp)
  have er {s f} (m : f ∈ (pSys X S π Y' Z).sub s) : r (Sys.of _ s f) = Sys.of _ s f := (hr.map_of m).trans (by simp)
  refine ⟨hi.isHom v₁ v₂, hr.isHom v₂ v₃, ?_, LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    (Sys.hom_ext fun s ne f m => ?_) ?_, fun y => ?_⟩
  · rw [← LinearMap.ker_eq_bot, hi.ker v₁ v₂, Submodule.span_eq_bot]
    rintro _ ⟨s, f, -, z, rfl⟩
    exact Sys.of_null z
  · have m' : f ∈ (pSys X S π Y' Z).sub s := by
      have := hi.sub s ne f m
      rwa [List.map_id] at this
    rw [LinearMap.comp_apply, ei m, er m', LinearMap.zero_apply]
    refine Sys.of_null (mem_null_pSys.2 ?_)
    rw [mem_sub_pSys] at m
    split_ifs at m with h
    · exact .inl h
    · exact .inr m
  · rw [hr.ker v₂ v₃, Submodule.span_le]
    rintro _ ⟨s, f, m, z, rfl⟩
    refine ⟨_, ei (mem_sub_pSys.2 ?_)⟩
    rw [mem_sub_pSys] at m
    rw [id, mem_null_pSys] at z
    split_ifs with h
    · rwa [if_pos (yy s h)] at m
    · exact z.resolve_left h
  · induction y using Sys.Ch.ind with
    | of s f m => exact ⟨_, er m⟩
    | add _ _ a b => exact (LinearMap.range r).add_mem a b

end ArtinAllFieldsProofs.NeatLevelResolution
