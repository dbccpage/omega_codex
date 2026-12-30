import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.PermutationModules.FundamentalDomain
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
open Finset Function Ch
open scoped Classical
variable {p : ℕ} {R Γ Γ₀ I I₀ M M₀ P : Type} [CommRing R] [Group Γ] [Group Γ₀] [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup P] [Module R P] {Φ : Sys R Γ I M} {Φ₀ : Sys R Γ₀ I₀ M₀} {𝒮 : Submodule R M} {𝒮₀ : Submodule R M₀} {B : Set I} {bd : List I → Prop}
  {τ : I → I} {j : I₀ → I} {σ : M → M} {r : M → M₀} {σS : Module.End R 𝒮} {rS : 𝒮 →ₗ[R] 𝒮₀}

variable (Φ 𝒮 B bd) in
structure Plain : Prop where
  valid : Φ.Valid
  sub : ∀ s, Φ.sub s = 𝒮
  null : ∀ s a, a ∈ Φ.null s ↔ bd s ∨ a = 0
  rep : ∀ x, ∃! γ, Φ.act γ x ∈ B

def Starts (B : Set I) : List I → Prop
  | [] => False
  | x :: _ => x ∈ B

theorem starts_map (t : List I₀) : Starts B (t.map j) ↔ Starts (j ⁻¹' B) t := by cases t <;> rfl

namespace Plain
variable (h : Plain Φ 𝒮 B bd)

def gen (s : List I) : 𝒮 →ₗ[R] Φ.Ch := LinOn.lm (f := Φ.of s) (h.sub s ▸ Φ.isCo_of.lin s)

theorem gen_bd {s} (b : bd s) : h.gen s = 0 := LinearMap.ext fun _ => Sys.of_null ((h.null _ _).2 (.inl b))

include h

theorem starts : ∀ s : List I, s ≠ [] → ∃! γ, Starts B (s.map (Φ.act γ))
  | x :: _, _ => h.rep x

theorem mem (γ) {s a} (m : a ∈ Φ.sub s) : Φ.ρ γ a ∈ 𝒮 := (h.sub _).le (h.valid.sub_act γ s a m)

theorem ext {f g : Φ.Ch →ₗ[R] P} (e : ∀ s, Starts B s → ∀ a, f (h.gen s a) = g (h.gen s a)) : f = g := Sys.hom_ext fun s ne a m => by
  obtain ⟨γ, hγ, -⟩ := h.starts s ne
  rw [← h.valid.of_act γ m]; exact e _ hγ ⟨_, h.mem γ m⟩

theorem exists_lift (F : List I → 𝒮 →ₗ[R] P) (z : ∀ s, bd s → F s = 0) :
    ∃ G : Φ.Ch →ₗ[R] P, ∀ s, Starts B s → ∀ a, G (h.gen s a) = F s a := by
  obtain ⟨E, hE⟩ := h.valid.exists_equiv {s | Starts B s} id h.starts
  let F' (s : {s | Starts B s}) : Φ.Stalk s →ₗ[R] P := Submodule.liftQ _ (F s ∘ₗ Submodule.inclusion (h.sub s).le) fun a ha => by
    obtain b | b := (h.null _ _).1 ha
    · simp [z s b]
    · simp [show a = 0 from Subtype.ext b]
  refine ⟨DirectSum.toModule R _ P F' ∘ₗ E.symm.toLinearMap, fun s hs a => ?_⟩
  have : E _ = h.gen s a := hE ⟨s, hs⟩ ⟨a, (h.sub s).ge a.2⟩
  rw [← this, LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl

end Plain

variable (Φ Φ₀ B bd τ j σ r σS rS) in
structure Setup : Prop where
  up : Plain Φ 𝒮 B bd
  low : Plain Φ₀ 𝒮₀ (j ⁻¹' B) fun t => bd (t.map j)
  isMap : ∃ q, Φ.IsMap Φ q τ σ
  stable : Set.MapsTo τ B B
  inj : Injective j
  fixed : ∀ x, x ∈ Set.range j ↔ τ x = x
  eqv : ∀ γ₀, ∃ γ, j ∘ Φ₀.act γ₀ = Φ.act γ ∘ j ∧ ∀ a, r (Φ.ρ γ a) = Φ₀.ρ γ₀ (r a)
  coe_σ : ∀ a, σS a = σ a
  coe_r : ∀ a, rS a = r a

namespace Setup
variable (h : Setup Φ Φ₀ B bd τ j σ r σS rS)
include h

theorem fixed_list (s : List I) : (∃ t : List I₀, t.map j = s) ↔ s.map τ = s := by
  change s ∈ Set.range (List.map j) ↔ _
  rw [Set.range_list_map]
  simpa only [h.fixed, List.map_id] using! (List.map_inj_left (l := s) (f := τ) (g := id)).symm

theorem map_gen (s a) : Φ.map Φ τ σ (h.up.gen s a) = h.up.gen (s.map τ) (σS a) :=
  (h.isMap.choose_spec.map_of ((h.up.sub s).ge a.2)).trans (congrArg _ (h.coe_σ a).symm)

theorem map_fixed (t : List I₀) (a) : Φ.map Φ τ σ (h.up.gen (t.map j) a) = h.up.gen (t.map j) (σS a) := by
  rw [h.map_gen, (h.fixed_list _).1 ⟨t, rfl⟩]

theorem pow_gen (k : ℕ) (s a) : (Φ.map Φ τ σ ^ k) (h.up.gen s a) = h.up.gen ((List.map τ)^[k] s) ((σS ^ k) a) := by
  induction k generalizing s a with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, h.map_gen, ih]; rfl

theorem starts {s} (hs : Starts B s) (k : ℕ) : Starts B ((List.map τ)^[k] s) :=
  Set.MapsTo.iterate (s := {s | Starts B s}) (f := List.map τ) (fun | _ :: _, m => h.stable m) k hs

theorem br_gen_map_and_br_gen_eq_zero : (∀ (t : List I₀) a, br Φ Φ₀ j r (h.up.gen (t.map j) a) = h.low.gen t (rS a)) ∧
    ∀ s, Starts B s → s.map τ ≠ s → ∀ a, br Φ Φ₀ j r (h.up.gen s a) = 0 := by
  obtain ⟨G, hG⟩ := h.up.exists_lift (extend (List.map j) (h.low.gen · ∘ₗ rS) 0) fun s b => by
    obtain ⟨t, rfl⟩ | n := em (∃ t : List I₀, t.map j = s)
    · rw [h.inj.list_map.extend_apply, h.low.gen_bd b]; rfl
    · exact extend_apply' _ _ _ n
  have A (t : List I₀) (a) (m : a ∈ 𝒮) : G (Φ.of (t.map j) a) = Φ₀.of t (r a) := by
    obtain rfl | ne := eq_or_ne t []
    · simp
    obtain ⟨γ₀, st, -⟩ := h.low.starts t ne
    obtain ⟨γ, e, e'⟩ := h.eqv γ₀
    have m₀ : r a ∈ 𝒮₀ := h.coe_r ⟨a, m⟩ ▸ (rS _).2
    have m := (h.up.sub (t.map j)).ge m
    rw [← h.up.valid.of_act γ m, ← h.low.valid.of_act γ₀ ((h.low.sub t).ge m₀), List.map_map, ← e, ← List.map_map, ← e']
    refine (hG _ ((starts_map _).2 st) ⟨_, h.up.mem γ m⟩).trans ?_
    rw [h.inj.list_map.extend_apply]; exact congrArg (Φ₀.of _) (h.coe_r _)
  have Z (s) (hs : Starts B s) (n : ¬∃ t : List I₀, t.map j = s) (a) : G (h.up.gen s a) = 0 := by rw [hG s hs, extend_apply' _ _ _ n]; rfl
  have D (η : List I → M → Φ₀.Ch) (e : ∀ s, ∀ a ∈ Φ.sub s, G (Φ.of s a) = η s a) : Φ.desc η = G := by
    have ex : ∃ G : Φ.Ch →ₗ[R] Φ₀.Ch, ∀ s, ∀ a ∈ Φ.sub s, G (Φ.of s a) = η s a := ⟨G, e⟩
    rw [Sys.desc, dif_pos ex]
    exact Sys.hom_ext fun s _ a m => (ex.choose_spec s a m).trans (e s a m).symm
  rw [br, D]
  · exact ⟨fun t a => (A t a a.2).trans (congrArg _ (h.coe_r a).symm), fun s hs n => Z s hs (mt (h.fixed_list s).1 n)⟩
  intro s a m
  split_ifs with e
  · rw [← A _ _ (h.up.mem _ m), ← e.choose_spec, h.up.valid.of_act _ m]
  · obtain ⟨γ, st, -⟩ := h.up.starts s (by rintro rfl; exact e ⟨(1, []), rfl⟩)
    rw [← h.up.valid.of_act γ m]
    exact Z _ st (fun ⟨t, ht⟩ => e ⟨(γ, t), ht.symm⟩) ⟨_, h.up.mem γ m⟩

theorem cases (s : List I) : (∃ t : List I₀, t.map j = s) ∨ s.map τ ≠ s := (em _).imp_left (h.fixed_list s).2

variable [Fact p.Prime] (per : τ^[p] = id) (sp : IsSplit p σS rS)
include per sp

theorem isSplit : IsSplit p (Φ.map Φ τ σ) (br Φ Φ₀ j r) := by
  have pl (s : List I) : IsPeriodicPt (List.map τ) p s := by
    have (k : ℕ) : (List.map τ)^[k] s = s.map τ^[k] := by induction k generalizing s <;> simp [*]
    exact (this p).trans (by rw [per, List.map_id])
  obtain ⟨c, u, hc, hr, e⟩ := sp.split
  obtain ⟨φ, hφ⟩ := exists_domain R pl
  obtain ⟨J, hJ⟩ := h.low.exists_lift (fun t => h.up.gen (t.map j) ∘ₗ c) fun t b => by simp [h.up.gen_bd b]
  obtain ⟨U, hU⟩ := h.up.exists_lift (fun s => if s.map τ = s then h.up.gen s ∘ₗ u else φ s • h.up.gen s) fun t b => by simp [h.up.gen_bd b]
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply] at hc hr e hJ
  refine ⟨sp.char, h.up.ext fun s _ a => by rw [h.pow_gen, (pl s).eq, sp.pow]; rfl, h.up.ext fun s hs a => ?_, J, U,
    h.low.ext fun t ht a => ?_, h.low.ext fun t ht a => ?_, h.up.ext fun s hs a => ?_⟩ <;>
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply]
  · obtain ⟨t, rfl⟩ | n := h.cases s
    · rw [h.map_fixed, h.br_gen_map_and_br_gen_eq_zero.1, h.br_gen_map_and_br_gen_eq_zero.1, sp.isBrauerQuotient.inv]
    · rw [h.map_gen, h.br_gen_map_and_br_gen_eq_zero.2 s hs n]; exact h.br_gen_map_and_br_gen_eq_zero.2 _ (h.starts hs 1) (iterate_moved pl n 1) _
  · rw [hJ t ht, h.map_fixed, hc]
  · rw [hJ t ht, h.br_gen_map_and_br_gen_eq_zero.1, hr]; rfl
  · obtain ⟨t, rfl⟩ | n := h.cases s
    · have f := (h.fixed_list _).1 ⟨t, rfl⟩
      simp only [h.br_gen_map_and_br_gen_eq_zero.1, hJ t ((starts_map t).1 hs), h.pow_gen, iterate_fixed f, hU _ hs, if_pos f, LinearMap.comp_apply]
      rw [← map_sum, ← map_add, e]; rfl
    · rw [h.br_gen_map_and_br_gen_eq_zero.2 s hs n, map_zero, zero_add]
      refine Eq.trans ?_ (one_smul R (h.up.gen s a))
      rw [← hφ s n, sum_smul]
      refine sum_congr rfl fun k hk => ?_
      rw [h.pow_gen, hU _ (h.starts hs _), if_neg (iterate_moved pl n _), LinearMap.smul_apply, map_smul, h.pow_gen, ← iterate_add_apply,
        ← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' (mem_range.1 hk).le, (pl s).eq, sp.pow]; rfl

theorem induces (f : Φ.Ch →ₗ[R] P) (f₀ : Φ₀.Ch →ₗ[R] P) (inv : ∀ x, f (Φ.map Φ τ σ x) = f x)
    (e : ∀ (t : List I₀) a, σS a = a → f (Φ.of (t.map j) a) = f₀ (Φ₀.of t (rS a))) : ∀ x, Φ.map Φ τ σ x = x → f x = f₀ (br Φ Φ₀ j r x) := by
  refine (h.isSplit per sp).isBrauerQuotient.induces (r' := .id) (f := f) (f₀ := f₀) inv fun y => ?_
  induction y using Sys.Ch.ind with
  | of t b m =>
    obtain ⟨a, ha, hb⟩ := sp.isBrauerQuotient.surj ⟨b, (h.low.sub t).le m⟩
    exact ⟨h.up.gen (t.map j) a, by rw [h.map_fixed, ha], by rw [h.br_gen_map_and_br_gen_eq_zero.1, hb]; rfl, (e t a ha).trans (by rw [hb])⟩
  | add y y' a b =>
    obtain ⟨x, a⟩ := a
    obtain ⟨x', b⟩ := b
    exact ⟨x + x', by simp only [map_add, a, b, and_self]⟩

theorem isPerm : IsPerm p (Φ.map Φ τ σ) (br Φ Φ₀ j r) := by
  have hom := h.isMap.choose_spec.isHom h.up.valid h.up.valid
  refine ⟨h.isSplit per sp, h.up.valid.isDifferentialGraded₂, h.low.valid.isDifferentialGraded₂, hom, fun n x => Sys.mem_of_deg _ fun s a m l => ?_,
    h.induces per sp (br Φ Φ₀ j r ∘ₗ Φ.D) Φ₀.D (by simp [hom.comm, (h.isSplit per sp).isBrauerQuotient.inv]) fun t a _ => ?_⟩
  · obtain rfl | ne := eq_or_ne s []
    · simp
    obtain ⟨γ, st, -⟩ := h.up.starts s ne
    rw [show Φ.of s a = h.up.gen (s.map (Φ.act γ)) ⟨_, h.up.mem γ m⟩ from (h.up.valid.of_act γ m).symm]
    obtain ⟨t, ht⟩ | n := h.cases (s.map (Φ.act γ))
    · rw [← ht, h.br_gen_map_and_br_gen_eq_zero.1]
      exact Sys.of_mem (by have := congrArg List.length ht; simp at this; omega)
    · rw [h.br_gen_map_and_br_gen_eq_zero.2 _ st n]; exact zero_mem _
  · rw [LinearMap.comp_apply, Sys.D_apply, Sys.D_apply, h.up.valid.d_of ((h.up.sub _).ge a.2), h.low.valid.d_of ((h.low.sub _).ge (rS a).2),
      ArtinSoluble.Z.K.map_cob, ArtinSoluble.Z.K.cob_map]
    exact congrArg (cob · t) (funext fun t => h.br_gen_map_and_br_gen_eq_zero.1 t a)

end Setup
end ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
