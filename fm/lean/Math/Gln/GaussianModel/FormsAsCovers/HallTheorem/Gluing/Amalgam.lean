import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits RamanujanBound Glue Filter Topology ZeroObject

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {K : Type} [Field K] {A C C' : LenCat K}

theorem exists_amalgam₂ {c : ℝ} (Φ : LenFunctor K A C c) (Φ' : LenFunctor K A C' c) :
    ∃ (D : LenCat K) (J : LenFunctor K C D 1) (J' : LenFunctor K C' D 1), Nonempty (Φ.toFunctor ⋙ J.toFunctor ≅ Φ'.toFunctor ⋙ J'.toFunctor) := by
  obtain ⟨g, h⟩ := exists_generic K Φ.toFunctor Φ'.toFunctor
  have := h.isIso fun f => by rw [rank_map Φ.toFunctor, rank_map Φ'.toFunctor]
  exact ⟨.of g.D, g.J, g.J', ⟨NatIso.ofComponents (fun V => asIso (g.app V)) g.naturality⟩⟩

theorem exists_amalgam {I : Type} {C : I → LenCat K} (Φ : ∀ i, LenFunctor K A (C i) 1) :
    ∃ (D : LenCat K) (Ψ : LenFunctor K A D 1), ∀ i, ∃ J : LenFunctor K (C i) D 1, Nonempty ((Φ i).toFunctor ⋙ J.toFunctor ≅ Ψ.toFunctor) := by
  classical
  have stage (s : Finset I) : ∃ (D : LenCat K) (Ψ : LenFunctor K A D 1), ∀ i ∈ s, ∃ J : LenFunctor K (C i) D 1,
      Nonempty ((Φ i).toFunctor ⋙ J.toFunctor ≅ Ψ.toFunctor) := by
    induction s using Finset.induction with
    | empty => exact ⟨A, .id K A, by simp⟩
    | insert i s _ h =>
      obtain ⟨D, Ψ, h⟩ := h
      obtain ⟨E, J, J', e⟩ := exists_amalgam₂ (Φ i) Ψ
      refine ⟨E, Ψ.trans J', (Finset.forall_mem_insert ..).2 ⟨⟨J, e⟩, fun j m => ?_⟩⟩
      obtain ⟨G, ⟨e⟩⟩ := h j m
      exact ⟨G.trans J', ⟨Functor.isoWhiskerRight e J'.toFunctor⟩⟩
  choose D Ψ h using stage
  let 𝒰 : Ultrafilter (Finset I) := .of atTop
  refine ⟨.ultra 𝒰 D, .ulim 𝒰 Ψ tendsto_const_nhds, fun i => ?_⟩
  have late : ∀ᶠ s : Finset I in 𝒰, i ∈ s := Ultrafilter.of_le _ ((eventually_ge_atTop {i}).mono (by simp))
  have part (s) : ∃ (c : ℝ) (J : LenFunctor K (C i) (D s) c) (τ : (Φ i).toFunctor ⋙ J.toFunctor ⟶ (Ψ s).toFunctor), i ∈ s → c = 1 ∧ IsIso τ := by
    by_cases m : i ∈ s
    · obtain ⟨J, ⟨e⟩⟩ := h s i m
      exact ⟨1, J, e.hom, fun _ => ⟨rfl, inferInstance⟩⟩
    have : ((Functor.const (C i)).obj (0 : D s)).Additive := ⟨(isZero_zero _).eq_of_src ..⟩
    have : ((Functor.const (C i)).obj (0 : D s)).Linear K := ⟨fun _ _ => (isZero_zero _).eq_of_src ..⟩
    exact ⟨0, .ofRank ((Functor.const _).obj 0) (by simp), 0, (absurd · m)⟩
  choose c J τ k using part
  have one : Tendsto c 𝒰 (𝓝 1) := tendsto_const_nhds.congr' (late.mono fun s m => (k s m).1.symm)
  let t : (Φ i).toFunctor ⋙ (LenFunctor.toFamily 𝒰 J one).toFunctor ⟶ (LenFunctor.toFamily 𝒰 Ψ tendsto_const_nhds).toFunctor :=
    ⟨fun V => BddFamily.homMk fun s => (τ s).app V, fun _ _ f => BddFamily.hom_ext fun s => (τ s).naturality f⟩
  have iso (V) : IsIso ((Functor.whiskerRight t (NullSerreQuotient.Q _)).app V) := Ultra.isIso_iff.2 <| tendsto_const_nhds.congr' <| late.mono fun s m => by
    have := (k s m).2
    change 0 = isoError ((τ s).app V)
    rw [isoError_eq, rank_of_mono, len_congr (asIso ((τ s).app V))]; ring
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight t (NullSerreQuotient.Q _))
  exact ⟨.ulim 𝒰 J one, ⟨asIso (Functor.whiskerRight t (NullSerreQuotient.Q _))⟩⟩

end

universe u u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [SemiLength C]

theorem Gluing.IsGeneric.descend {K P : Type*} [Ring K] [Linear K C] [Category P] {F : P ⥤ C} {g : Gluing K F F} (h : g.IsGeneric) {V : P} {X : C}
    (p : X ⟶ F.obj V) (k : g.J.obj X ⟶ g.J'.obj X) (w : g.J.map p ≫ g.app V = k ≫ g.J'.map p) {ε : ℝ} (pos : 0 < ε) :
    ∃ (N Z : P) (a : N ⟶ V) (b : N ⟶ Z), rank (p ≫ cokernel.π (subformula F a b)) + rank (subformula F a b ≫ cokernel.π p) < ε := by
  by_contra! n
  have := h p (cokernel.π p) (n _ _)
  rw [reassoc_of% w, ← Functor.map_comp, cokernel.condition] at this
  exact pos.not_ge (by simpa using this)

theorem IsGenericMap.splits {B D : Type*} [Ring B] [Category D] [Abelian D] [Length D] {J : C ⥤ D} [PreservesFiniteLimits J] [PreservesFiniteColimits J] [Scales J 1]
    {X Y : C} {ρ : B →+* End X} {ρ' : B →+* End Y} {τ} (h : IsGenericMap ρ' ρ J J τ)
    (regular : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι B), ∃ n : Matrix ι κ B, b * n * b = b) (f : X ⟶ Y) [Epi f]
    (comm : ∀ b, act ρ b ≫ f = f ≫ act ρ' b) : ∃ s, s ≫ J.map f = 𝟙 _ ∧ ∀ b, J.map (act ρ' b) ≫ s = s ≫ J.map (act ρ b) := by
  classical
  have : len Y ≤ rank (τ ≫ J.map f) := by
    refine (h.le_rank (𝟙 _) f fun {ι κ} _ _ a b => ?_).trans (by simp)
    obtain ⟨n, e⟩ := regular b
    have k {μ ν : Type} [Fintype μ] [Fintype ν] (m : Matrix μ ν B) : (mat ρ m ≫ biproduct.map fun _ => f) = (biproduct.map fun _ => f) ≫ mat ρ' m := by
      ext; simp [mat, comm]
    have d : (biproduct.desc fun i => act ρ (a i)) ≫ f = (biproduct.map fun _ => f) ≫ biproduct.desc fun i => act ρ' (a i) := by ext; simp [comm]
    have x := rank_comp_le_right (kernel.lift (mat ρ b) (𝟙 _ - mat ρ b ≫ mat ρ n) (by simp [← mat_mul, ← Matrix.mul_assoc, e])) (solved ρ a b ≫ f)
    have y := rank_comp_le_right (kernel.ι (mat ρ' b)) ((𝟙 _ - mat ρ' b ≫ mat ρ' n) ≫ biproduct.desc fun i => act ρ' (a i))
    rw [show _ ≫ solved ρ a b ≫ f = (biproduct.map fun _ => f) ≫ (𝟙 _ - mat ρ' b ≫ mat ρ' n) ≫ biproduct.desc fun i => act ρ' (a i) by
      simp only [solved, Category.assoc, kernel.lift_ι_assoc, d, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, reassoc_of% k], rank_epi_comp] at x
    rw [show kernel.ι (mat ρ' b) ≫ _ = solved ρ' a b by simp [solved]] at y
    rw [Category.id_comp, rank_of_epi, len_cokernel]; linarith
  have e := (rank_le_src (τ ≫ J.map f)).antisymm (by rwa [len_obj J, one_mul])
  have := (isIso_iff_rank _).2 ⟨e, e⟩
  refine ⟨inv (τ ≫ J.map f) ≫ τ, by simp, fun b => ?_⟩
  rw [Category.assoc, IsIso.eq_inv_comp, Category.assoc, ← J.map_comp_assoc, ← comm, J.map_comp_assoc, ← reassoc_of% h.comm, ← Category.assoc τ,
    IsIso.hom_inv_id_assoc, h.comm]

end FormsAsCovers.Hall
