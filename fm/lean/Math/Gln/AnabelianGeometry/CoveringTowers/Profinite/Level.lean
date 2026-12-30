import Gln.AnabelianGeometry.CoveringTowers.Profinite.Completion
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Frattini
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Layer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix Function

namespace Profinite

variable {H E : Type*} [Group H] [TopologicalSpace H] [Group E] [TopologicalSpace E] {P : Subgroup E}
  (φ : H →ₜ* E) (hφ : φ.toMonoidHom.range = P)

def ontoRange : H →ₜ* P :=
  ⟨φ.toMonoidHom.codRestrict P fun x => hφ.le ⟨x, rfl⟩, φ.continuous.subtype_mk _⟩

@[simp]
theorem coe_ontoRange (x : H) : (ontoRange φ hφ x : E) = φ x := rfl

theorem ontoRange_surjective : Surjective (ontoRange φ hφ) :=
  fun y => (hφ.ge y.2).imp fun _ => Subtype.ext

theorem ker_ontoRange : (ontoRange φ hφ).toMonoidHom.ker = φ.toMonoidHom.ker :=
  MonoidHom.ker_codRestrict ..

variable [IsTopologicalGroup H] [IsTopologicalGroup E] [CompactSpace H]

include hφ in
theorem map_derived_top_of_range [T2Space E] (n : ℕ) :
    (derived ⊤ n).map φ.toMonoidHom = derived P n := by
  rw [map_derived, ← MonoidHom.range_eq_map, hφ]

omit [IsTopologicalGroup H] in
theorem ker_eq_of_ker_le [CompactSpace E] [TotallyDisconnectedSpace E] [IsTopologicallyFG E]
    {a b : H →ₜ* E} (ha : Surjective a) (hb : Surjective b)
    (h : a.toMonoidHom.ker ≤ b.toMonoidHom.ker) : b.toMonoidHom.ker = a.toMonoidHom.ker := by
  refine le_antisymm (fun x hx => ?_) h
  refine IsTopologicallyFG.injective_of_surjective (descend a ha b h)
    (hb.forall.2 fun y => ⟨a y, descend_apply ..⟩) (a₁ := a x) (a₂ := 1) ?_
  rw [descend_apply, map_one]
  exact hx

end Profinite

open Tower.Profinite

variable {p g j k : ℕ} {G : ProfiniteGrp.{0}} {Δ Δ' Δ'' : Type} [Group Δ] [TopologicalSpace Δ]
  [Group Δ'] [TopologicalSpace Δ'] [Group Δ''] [TopologicalSpace Δ'']

namespace Extension

variable (X : Extension Δ G)

theorem mem_kernel {x : X.group} : x ∈ X.kernel ↔ X.proj x = 1 := Iff.rfl

theorem isClosed_kernel : IsClosed (X.kernel : Set X.group) := isClosed_ker X.proj

instance compactSpace_kernel : CompactSpace X.kernel := compactSpace_of_isClosed X.isClosed_kernel

theorem exists_embedding : ∃ φ : Δ →ₜ* X.group, Injective φ ∧ φ.toMonoidHom.range = X.kernel := by
  obtain ⟨e⟩ := X.nonempty_equiv
  refine ⟨⟨X.kernel.subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp e.symm.continuous⟩,
    Subtype.val_injective.comp e.symm.injective, le_antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (e.symm x).2
  · exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩

def embedding : Δ →ₜ* X.group := X.exists_embedding.choose

theorem embedding_injective : Injective X.embedding := X.exists_embedding.choose_spec.1

theorem range_embedding : X.embedding.toMonoidHom.range = X.kernel := X.exists_embedding.choose_spec.2

namespace Surjection

variable {X} {Y : Extension Δ' G} {Z : Extension Δ'' G} (f : Y.Surjection X)

def comp (f' : Z.Surjection Y) : Z.Surjection X :=
  ⟨f.hom.comp f'.hom, f.surjective.comp f'.surjective, fun z => (f.proj_hom _).trans (f'.proj_hom z)⟩

@[simp]
theorem comp_apply (f' : Z.Surjection Y) (z : Z.group) : (f.comp f').hom z = f.hom (f'.hom z) := rfl

theorem apply_mem_kernel {y : Y.group} : f.hom y ∈ X.kernel ↔ y ∈ Y.kernel := by
  rw [mem_kernel, mem_kernel, f.proj_hom]

theorem comap_kernel : X.kernel.comap f.hom.toMonoidHom = Y.kernel :=
  Subgroup.ext fun _ => f.apply_mem_kernel

theorem map_kernel : Y.kernel.map f.hom.toMonoidHom = X.kernel := by
  rw [← f.comap_kernel]
  exact Subgroup.map_comap_eq_self_of_surjective f.surjective _

theorem ker_le_kernel : f.hom.toMonoidHom.ker ≤ Y.kernel :=
  (Subgroup.ker_le_comap _ _).trans f.comap_kernel.le

def kernelMap : Y.kernel →ₜ* X.kernel := Profinite.restrict f.hom fun _ => f.apply_mem_kernel.2

@[simp]
theorem coe_kernelMap (y : Y.kernel) : (f.kernelMap y : X.group) = f.hom y := rfl

theorem kernelMap_surjective : Surjective f.kernelMap := fun x =>
  have ⟨y, hy, h⟩ := f.map_kernel.ge x.2
  ⟨⟨y, hy⟩, Subtype.ext h⟩

theorem kernelMap_conjNormal (e : Y.group) (y : Y.kernel) :
    f.kernelMap (MulAut.conjNormal e y) = MulAut.conjNormal (f.hom e) (f.kernelMap y) :=
  Subtype.ext (by simp only [coe_kernelMap, MulAut.conjNormal_apply, map_mul, map_inv])

theorem map_derived_kernel (n : ℕ) :
    (derived Y.kernel n).map f.hom.toMonoidHom = derived X.kernel n := by
  rw [map_derived, f.map_kernel]

theorem isOpenIn_comap {U : Subgroup X.group} (h : IsOpenIn U X.kernel) :
    IsOpenIn (U.comap f.hom.toMonoidHom) Y.kernel :=
  f.comap_kernel ▸ h.comap f.hom

theorem isOpenIn_map {U : Subgroup Y.group} (h : IsOpenIn U Y.kernel) :
    IsOpenIn (U.map f.hom.toMonoidHom) X.kernel :=
  f.map_kernel ▸ h.map Y.isClosed_kernel f.hom

theorem exists_factor (a : Z.Surjection Y) (b : Z.Surjection X)
    (h : a.hom.toMonoidHom.ker ≤ b.hom.toMonoidHom.ker) :
    ∃ d : Y.Surjection X, ∀ z, d.hom (a.hom z) = b.hom z :=
  ⟨⟨descend a.hom a.surjective b.hom h, b.surjective.forall.2 fun z => ⟨a.hom z, descend_apply ..⟩,
    a.surjective.forall.2 fun z => by rw [descend_apply, a.proj_hom, b.proj_hom]⟩,
    fun _ => descend_apply ..⟩

include f in
theorem liesOver [Fact p.Prime] {ρ : FullRepresentation p g G} (h : X.LiesOver ρ) : Y.LiesOver ρ := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a.comp f.kernelMap, ha.comp f.kernelMap_surjective, fun e y => ?_⟩
  simpa only [← kernelMap_conjNormal, f.proj_hom, ContinuousMonoidHom.comp_toFun]
    using h (f.hom e) (f.kernelMap y)

end Surjection

end Extension

def FullRepresentation.comap [Fact p.Prime] (ρ : FullRepresentation p g G) {E : ProfiniteGrp.{0}}
    (f : E →ₜ* G) (hf : Surjective f) : FullRepresentation p g E where
  hom := ρ.hom.comp f
  multiplier := ρ.multiplier.comp f
  similitude e := ρ.similitude (f e)
  full A hA := hf.exists.1 (ρ.full A hA)

namespace Level

def ofMarking (E : ProfiniteGrp.{0}) (π : E →ₜ* G) (hπ : Surjective π)
    (φ : SurfaceGroup p g →ₜ* E) (hrange : φ.toMonoidHom.range = π.toMonoidHom.ker)
    (hker : φ.toMonoidHom.ker = derived ⊤ k) : Level p g k G where
  group := E
  proj := π
  proj_surjective := hπ
  nonempty_equiv :=
    ⟨(quotientEquiv _ (ontoRange_surjective φ hrange) _ ((ker_ontoRange φ hrange).trans hker)).symm⟩

variable (X : Level p g k G)

theorem exists_marking : ∃ φ : SurfaceGroup p g →ₜ* X.group,
    φ.toMonoidHom.range = X.kernel ∧ φ.toMonoidHom.ker = derived ⊤ k := by
  refine ⟨X.embedding.comp (quotientMap _), .trans ?_ X.range_embedding, Subgroup.ext fun x => ?_⟩
  · exact SetLike.coe_injective (QuotientGroup.mk_surjective.range_comp X.embedding)
  · exact (map_eq_one_iff _ X.embedding_injective).trans (QuotientGroup.eq_one_iff x)

def marking : SurfaceGroup p g →ₜ* X.group := X.exists_marking.choose

theorem range_marking : X.marking.toMonoidHom.range = X.kernel := X.exists_marking.choose_spec.1

theorem marking_mem (x : SurfaceGroup p g) : X.marking x ∈ X.kernel := X.range_marking.le ⟨x, rfl⟩

theorem ker_marking : X.marking.toMonoidHom.ker = derived ⊤ k := X.exists_marking.choose_spec.2

instance isProP_kernel : IsProP p X.kernel :=
  .of_surjective p _ (ontoRange_surjective _ X.range_marking)

instance isTopologicallyFG_kernel : IsTopologicallyFG X.kernel :=
  .of_surjective _ (ontoRange_surjective _ X.range_marking)

theorem derived_kernel_eq_bot : derived X.kernel k = ⊥ := by
  rw [← map_derived_top_of_range _ X.range_marking, Subgroup.map_eq_bot_iff, ker_marking]

theorem ker_eq_derived (φ : SurfaceGroup p g →ₜ* X.group) (hφ : φ.toMonoidHom.range = X.kernel) :
    φ.toMonoidHom.ker = derived ⊤ k := by
  have := ker_eq_of_ker_le (ontoRange_surjective _ X.range_marking) (ontoRange_surjective φ hφ)
  rw [ker_ontoRange, ker_ontoRange, ker_marking] at this
  refine this ?_
  rw [← Subgroup.map_eq_bot_iff, map_derived_top_of_range φ hφ, derived_kernel_eq_bot]

variable {X} [Fact p.Prime]

theorem mem_derived_of_apply_eq_one {f : X.kernel →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])}
    (hf : Surjective f) (x : X.kernel) (hx : f x = 1) : (x : X.group) ∈ derived X.kernel 1 := by
  have hs := ontoRange_surjective _ X.range_marking
  have hd := map_derived_top_of_range _ X.range_marking 1
  have h := ker_eq_of_ker_le (b := f.comp (ontoRange _ X.range_marking))
    (SurfaceGroup.abelianize_surjective p g) (hf.comp hs)
  rw [SurfaceGroup.ker_abelianize] at h
  obtain ⟨y, rfl⟩ := hs x
  exact hd.le ⟨y, (h fun z hz => Layer.apply_eq_one f (hd.le ⟨z, hz, rfl⟩)).le hx, rfl⟩

theorem exists_layerEquiv {ρ : FullRepresentation p g G} (h : X.LiesOver ρ) :
    ∃ b : Layer X.kernel ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]),
      ∀ (e : X.group) (he : ∀ x ∈ X.kernel, e * x * e⁻¹ ∈ X.kernel) (x : Layer X.kernel),
        (b (Layer.conjugate e he x)).toAdd = ρ.hom (X.proj e) *ᵥ (b x).toAdd := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨equivOfBijective (Layer.lift f)
    ⟨Layer.lift_injective (mem_derived_of_apply_eq_one hf), Layer.lift_surjective hf⟩,
    fun e _ => (Layer.mk_surjective _).forall.2 (h e)⟩

end Level

theorem Extension.exists_level_of_ker_le (Y : Extension Δ G) (φ : SurfaceGroup p g →ₜ* Y.group)
    (hφ : φ.toMonoidHom.range = Y.kernel) (hk : φ.toMonoidHom.ker ≤ derived ⊤ k) :
    ∃ X : Level p g k G, Nonempty (Y.Surjection X) := by
  obtain ⟨E, q, hq, hker⟩ : ∃ (E : ProfiniteGrp.{0}) (q : Y.group →ₜ* E),
      Surjective q ∧ q.toMonoidHom.ker = derived Y.kernel k :=
    have := totallyDisconnectedSpace_quotient _ (isClosed_derived Y.isClosed_kernel k)
    ⟨.of (Y.group ⧸ derived Y.kernel k), quotientMap _, QuotientGroup.mk_surjective,
      QuotientGroup.ker_mk' _⟩
  obtain ⟨π, hπ⟩ : ∃ π : E →ₜ* G, ∀ y, π (q y) = Y.proj y :=
    ⟨descend q hq Y.proj (hker.le.trans (derived_le Y.isClosed_kernel k)), fun _ => descend_apply ..⟩
  have hcomap : π.toMonoidHom.ker.comap q.toMonoidHom = Y.kernel :=
    Subgroup.ext fun y => (hπ y).congr_left
  refine ⟨.ofMarking E π (Y.proj_surjective.forall.2 fun y => ⟨_, hπ y⟩) (q.comp φ) ?_ ?_, ⟨q, hq, hπ⟩⟩
  · refine (MonoidHom.range_comp q.toMonoidHom φ.toMonoidHom).trans ?_
    rw [hφ, ← hcomap]
    exact Subgroup.map_comap_eq_self_of_surjective hq _
  · change q.toMonoidHom.ker.comap φ.toMonoidHom = _
    rw [hker, ← map_derived_top_of_range φ hφ, Subgroup.comap_map_eq_self hk]

theorem Extension.exists_level (Φ : Extension (SurfaceGroup p g) G) (k : ℕ) :
    ∃ X : Level p g k G, Nonempty (Φ.Surjection X) :=
  Φ.exists_level_of_ker_le _ Φ.range_embedding
    (((MonoidHom.ker_eq_bot_iff _).2 Φ.embedding_injective).le.trans bot_le)

theorem Level.exists_truncation (X : Level p g k G) (h : j ≤ k) :
    ∃ Y : Level p g j G, Nonempty (X.Surjection Y) :=
  X.exists_level_of_ker_le _ X.range_marking (X.ker_marking.le.trans (derived_antitone isClosed_univ h))

variable {X : Level p g k G} {Y : Level p g j G}

namespace Extension.Surjection

theorem ker_eq_derived_of_range {Z : Extension Δ G} (f : Z.Surjection X)
    (φ : SurfaceGroup p g →ₜ* Z.group) (hφ : φ.toMonoidHom.range = Z.kernel) :
    f.hom.toMonoidHom.ker = derived Z.kernel k := by
  have h : f.hom.toMonoidHom.ker.comap φ.toMonoidHom = derived ⊤ k := X.ker_eq_derived (f.hom.comp φ)
    ((MonoidHom.range_comp f.hom.toMonoidHom φ.toMonoidHom).trans (by rw [hφ, f.map_kernel]))
  rw [← Subgroup.map_comap_eq_self (f.ker_le_kernel.trans hφ.ge), h, map_derived_top_of_range φ hφ]

theorem ker_eq_derived (f : Y.Surjection X) : f.hom.toMonoidHom.ker = derived Y.kernel k :=
  f.ker_eq_derived_of_range _ Y.range_marking

theorem ker_eq_derived_of_surface {Φ : Extension (SurfaceGroup p g) G} (f : Φ.Surjection X) :
    f.hom.toMonoidHom.ker = derived Φ.kernel k :=
  f.ker_eq_derived_of_range _ Φ.range_embedding

theorem ker_le_derived (f : Y.Surjection X) {n : ℕ} (hn : n ≤ k) :
    f.hom.toMonoidHom.ker ≤ derived Y.kernel n :=
  f.ker_eq_derived.le.trans (derived_antitone Y.isClosed_kernel hn)

end Extension.Surjection

namespace Lift

theorem ker_down (L : Lift X) : L.down.hom.toMonoidHom.ker = derived L.level.kernel k :=
  L.down.ker_eq_derived

theorem Isomorphic.symm {L L' : Lift X} (h : L.Isomorphic L') : L'.Isomorphic L :=
  have ⟨f, hf⟩ := h
  ⟨f.symm, fun y => by rw [← hf, f.apply_symm_apply]⟩

theorem Isomorphic.trans {L L' L'' : Lift X} (h : L.Isomorphic L') (h' : L'.Isomorphic L'') :
    L.Isomorphic L'' :=
  have ⟨f, hf⟩ := h
  have ⟨f', hf'⟩ := h'
  ⟨f.trans f', fun y => (hf' _).trans (hf y)⟩

theorem isomorphic_of_hom [Fact p.Prime] {L L' : Lift X} (hk : 1 ≤ k)
    (f : L.level.group →ₜ* L'.level.group) (hf : ∀ y, L'.down.hom (f y) = L.down.hom y) :
    L.Isomorphic L' := by
  have hproj (y) : L'.level.proj (f y) = L.level.proj y := by
    rw [← L'.down.proj_hom, hf, L.down.proj_hom]
  have hker {y z} (h : L.down.hom y = L'.down.hom z) : (f y)⁻¹ * z ∈ L'.down.hom.toMonoidHom.ker :=
    (MonoidHom.eq_iff _).1 ((hf y).trans h).symm
  let f₀ : L.level.kernel →ₜ* L'.level.kernel := Profinite.restrict f fun y => (hproj y).trans
  have h₀ : Surjective f₀ := IsProP.surjective_of_surjective_mod_proPFrattini p f₀ fun z => by
    obtain ⟨y, hy⟩ := L.down.kernelMap_surjective (L'.down.kernelMap z)
    exact ⟨y, derived_one_le_proPFrattini _ ((mem_derived_top_iff L'.level.isClosed_kernel).2
      (L'.down.ker_le_derived hk (hker (congrArg Subtype.val hy))))⟩
  have hs : Surjective f := fun z => by
    obtain ⟨y, hy⟩ := L.down.surjective (L'.down.hom z)
    obtain ⟨x, hx⟩ := h₀ ⟨_, L'.down.ker_le_kernel (hker hy)⟩
    exact ⟨y * x, by rw [map_mul, show f x = (f y)⁻¹ * z from congrArg Subtype.val hx, mul_inv_cancel_left]⟩
  exact ⟨equivOfBijective f ⟨(MonoidHom.ker_eq_bot_iff _).1
    ((Extension.Surjection.ker_eq_derived ⟨f, hs, hproj⟩).trans L.level.derived_kernel_eq_bot), hs⟩, hf⟩

end Lift

end MainClauses.AnabelianReciprocity.Tower
