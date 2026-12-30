import Mathlib
namespace ArtinSoluble.R.Lift
open Function

variable {C : Type} [CommRing C]

def Kills (J : Ideal C) (E : Type) [AddCommGroup E] [Module C E] : Prop :=
  ∀ a ∈ J, ∀ x : E, a • x = 0

section
variable {J 𝔫 : Ideal C} {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
theorem Kills.anti (h : Kills 𝔫 E) (l : J ≤ 𝔫) : Kills J E := fun a ha => h a (l ha)
theorem Kills.of_injective (h : Kills J E) (f : E' →ₗ[C] E) (hf : Injective f) : Kills J E' :=
  fun a ha x => hf (by simp [h a ha])
theorem Kills.of_surjective (h : Kills J E) (f : E →ₗ[C] E') (hf : Surjective f) : Kills J E' :=
  fun a ha x => by obtain ⟨y, rfl⟩ := hf x; rw [← map_smul, h a ha, map_zero]
theorem Kills.sub (h : Kills J E) (N : Submodule C E) : Kills J N :=
  h.of_injective _ N.injective_subtype
theorem kills_quot (J : Ideal C) : Kills J (C ⧸ J) := fun a ha x => by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_mul]
theorem Kills.finsupp (h : Kills J E) (ι : Type) : Kills J (ι →₀ E) :=
  fun a ha x => Finsupp.ext fun i => h a ha (x i)

def Kills.point (h : Kills J E) : E →ₗ[C] (C ⧸ J) →ₗ[C] E where
  toFun x := Submodule.liftQ J (LinearMap.toSpanSingleton C E x) fun a ha => h a ha x
  map_add' x y := by ext; exact smul_add _ _ _
  map_smul' a x := by ext; exact smul_comm _ _ _
@[simp] theorem Kills.point_mk (h : Kills J E) (x : E) (a : C) :
    h.point x (Ideal.Quotient.mk J a) = a • x := rfl
@[simp] theorem Kills.point_one (h : Kills J E) (x : E) : h.point x 1 = x := one_smul C x
end

theorem devissage {J 𝔫 : Ideal C} {n : ℕ} (hn : 𝔫 ^ n ≤ J)
    (P : ∀ (E : Type) [AddCommGroup E] [Module C E], Prop) (free : ∀ ι : Type, P (ι →₀ C ⧸ 𝔫))
    (quot : ∀ (E E' : Type) [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
      (f : E →ₗ[C] E'), Surjective f → Kills 𝔫 E → P E → P E')
    (ext : ∀ (E : Type) [AddCommGroup E] [Module C E] (N : Submodule C E), Kills J E → P N →
      P (E ⧸ N) → P E) (E : Type) [AddCommGroup E] [Module C E] (hE : Kills J E) : P E := by
  have one : ∀ (E : Type) [AddCommGroup E] [Module C E], Kills 𝔫 E → P E := fun E _ _ h =>
    quot _ _ (Finsupp.lsum C fun x : E => h.point x) (fun x => ⟨Finsupp.single x 1, by simp⟩)
      ((kills_quot 𝔫).finsupp E) (free E)
  have h := hE.anti hn
  clear hn
  induction n generalizing E with
  | zero => exact one E (h.anti (by simp))
  | succ n ih =>
    refine ext E (Submodule.torsionBySet C E 𝔫) hE (one _ fun a ha x => ?_)
      (ih _ (hE.of_surjective _ (Submodule.mkQ_surjective _)) fun a ha x => ?_)
    · exact Subtype.ext ((Submodule.mem_torsionBySet_iff _ _).1 x.2 ⟨a, ha⟩)
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_torsionBySet_iff]
      intro b
      rw [smul_smul]; exact h _ (by rw [pow_succ']; exact Ideal.mul_mem_mul b.2 ha) x

structure Fn (C : Type) [CommRing C] where
  obj : ∀ (E : Type) [AddCommGroup E] [Module C E], ModuleCat.{0} C
  map {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E'] :
    (E →ₗ[C] E') →ₗ[C] obj E →ₗ[C] obj E'
  map_id {E : Type} [AddCommGroup E] [Module C E] (x : obj E) : map LinearMap.id x = x
  map_map {E E' E'' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
    [AddCommGroup E''] [Module C E''] (f : E →ₗ[C] E') (g : E' →ₗ[C] E'') (x : obj E) :
    map g (map f x) = map (g ∘ₗ f) x

namespace Fn
variable (F G : Fn C) (J 𝔫 : Ideal C)

def HalfExact : Prop := ∀ {E' E E'' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E']
  [Module C E'] [AddCommGroup E''] [Module C E''] (f : E' →ₗ[C] E) (g : E →ₗ[C] E''),
  Kills J E → Injective f → Surjective g → Exact f g → ∀ x, F.map g x = 0 → ∃ y, F.map f y = x

def Epi : Prop := ∀ {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
  (f : E →ₗ[C] E'), Kills J E → Surjective f → Surjective (F.map f)

def Mono : Prop := ∀ {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
  (f : E →ₗ[C] E'), Kills J E' → Injective f → Injective (F.map f)

def Finitary : Prop := ∀ (ι : Type) (x : F.obj (ι →₀ C ⧸ 𝔫)), ∃ s : Finset ι,
  ∑ i ∈ s, F.map (Finsupp.lsingle i) (F.map (Finsupp.lapply i) x) = x

structure IsExact : Prop where
  half : F.HalfExact J
  epi : F.Epi J
  mono : F.Mono J
  finitary : F.Finitary 𝔫

structure Hom where
  app (E : Type) [AddCommGroup E] [Module C E] : F.obj E →ₗ[C] G.obj E
  nat {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
    (f : E →ₗ[C] E') (x : F.obj E) : app E' (F.map f x) = G.map f (app E x)

variable {F G J 𝔫} {n : ℕ}

theorem vanish (hn : 𝔫 ^ n ≤ J) (hJ : J ≤ 𝔫) (half : F.HalfExact J) (epi : F.Epi J)
    (fin : F.Finitary 𝔫) (h : ∀ x : F.obj (C ⧸ 𝔫), x = 0) (E : Type) [AddCommGroup E] [Module C E]
    (hE : Kills J E) : ∀ x : F.obj E, x = 0 := by
  refine devissage hn (fun E _ _ => ∀ x : F.obj E, x = 0) (fun ι x => ?_)
    (fun E E' _ _ _ _ f hf k H x => ?_) (fun E _ _ N k H H' x => ?_) E hE
  · obtain ⟨s, hs⟩ := fin ι x
    rw [← hs]; exact Finset.sum_eq_zero fun i _ => by rw [h (F.map _ x), map_zero]
  · obtain ⟨y, rfl⟩ := epi f (k.anti hJ) hf x
    rw [H y, map_zero]
  · obtain ⟨y, rfl⟩ := half _ _ k N.injective_subtype N.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N) x (H' _)
    rw [H y, map_zero]

theorem bijective (hn : 𝔫 ^ n ≤ J) (hJ : J ≤ 𝔫) (hF : F.IsExact J 𝔫) (hG : G.IsExact J 𝔫)
    (α : ∀ {E : Type} [AddCommGroup E] [Module C E], Kills J E → F.obj E →ₗ[C] G.obj E)
    (nat : ∀ {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
      (k : Kills J E) (k' : Kills J E') (f : E →ₗ[C] E') (x : F.obj E),
      α k' (F.map f x) = G.map f (α k x))
    (h : Bijective (α ((kills_quot 𝔫).anti hJ))) {E : Type} [AddCommGroup E] [Module C E]
    (hE : Kills J E) : Bijective (α hE) := by
  have k₁ := (kills_quot 𝔫).anti hJ
  have surj := devissage hn (fun E _ _ => ∀ k : Kills J E, Surjective (α k))
    (fun ι k x => by
      obtain ⟨s, hs⟩ := hG.finitary ι x
      rw [← hs]
      refine (LinearMap.range (α k)).sum_mem fun i _ => ?_
      obtain ⟨y, hy⟩ := h.2 (G.map (Finsupp.lapply i) x)
      exact ⟨F.map (Finsupp.lsingle i) y, by rw [nat k₁, hy]⟩)
    (fun E E' _ _ _ _ f hf k H k' x => by
      obtain ⟨y, rfl⟩ := hG.epi f (k.anti hJ) hf x
      obtain ⟨z, rfl⟩ := H (k.anti hJ) y
      exact ⟨_, nat _ _ _ _⟩)
    (fun E _ _ N k H H' _ x => by
      have k' := k.of_surjective _ N.mkQ_surjective
      obtain ⟨y, hy⟩ := H' k' (G.map N.mkQ x)
      obtain ⟨y, rfl⟩ := hF.epi _ k N.mkQ_surjective y
      obtain ⟨z, hz⟩ := hG.half _ _ k N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N) (x - α k y) (by rw [map_sub, ← nat k k', hy, sub_self])
      obtain ⟨z, rfl⟩ := H (k.sub N) z
      exact ⟨F.map N.subtype z + y, by rw [map_add, nat (k.sub N), hz, sub_add_cancel]⟩)
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, surj E hE hE⟩
  refine devissage hn (fun E _ _ => ∀ (k : Kills J E) x, α k x = 0 → x = 0) (fun ι k x hx => ?_)
    (fun E E' _ _ _ _ f hf k H k' x hx => ?_) (fun E _ _ N k H H' _ x hx => ?_) E hE hE
  · obtain ⟨s, hs⟩ := hF.finitary ι x
    rw [← hs]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show F.map (Finsupp.lapply i) x = 0 from h.1 (by rw [nat k, hx, map_zero, map_zero]),
      map_zero]
  · replace k := k.anti hJ
    obtain ⟨y, rfl⟩ := hF.epi f k hf x
    obtain ⟨z, hz⟩ := hG.half _ _ k (LinearMap.ker f).injective_subtype hf
      (LinearMap.exact_subtype_ker_map f) (α k y) (by rw [← nat k k', hx])
    obtain ⟨z, rfl⟩ := surj _ (k.sub _) (k.sub _) z
    have := H k (y - F.map (LinearMap.ker f).subtype z) (by rw [map_sub, nat (k.sub _), hz, sub_self])
    rw [sub_eq_zero.1 this, F.map_map, LinearMap.comp_ker_subtype]; simp
  · have k' := k.of_surjective _ N.mkQ_surjective
    obtain ⟨y, rfl⟩ := hF.half _ _ k N.injective_subtype N.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N) x (H' k' _ (by rw [nat k, hx, map_zero]))
    rw [H (k.sub N) y (hG.mono _ k N.injective_subtype (by rw [← nat _ k, hx, map_zero])), map_zero]

end Fn
end ArtinSoluble.R.Lift
