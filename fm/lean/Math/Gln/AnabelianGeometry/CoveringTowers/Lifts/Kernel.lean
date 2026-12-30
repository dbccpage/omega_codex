import Gln.AnabelianGeometry.CoveringTowers.Lifts.Universal
import Gln.AnabelianGeometry.CoveringTowers.Surface.Alexander

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {N : Cover X} [N.subgroup.Normal] {Y : ProfiniteGrp.{0}}

theorem exists_isAlexanderMap (h : Standing ρ X)
    (ψ : SurfaceGroup p g →ₜ* X.group ⧸ derived N.subgroup 1)
    (hψ : ψ.toMonoidHom.range = X.kernel.map (QuotientGroup.mk' _)) :
    (∀ x, ψ x = 1 ↔ x ∈ derived (above ψ N.subgroup) 1) ∧
      ∃ (τ : above ψ N.subgroup →ₜ* Layer N.subgroup) (K : Crowell p (Layer N.subgroup))
        (q : derived (above ψ N.subgroup) 1 →ₜ* Multiplicative K.module), K.IsAlexanderMap τ q ∧
          ∀ x (u : N.subgroup), τ x = Layer.mk _ u ↔ ψ x = u.1 := by
  have := isClosed_derived_succ N.subgroup 0
  have hg := h.genus
  have hle := derived_le N.isClosed 1
  set W := above ψ N.subgroup
  have hopen : IsOpen (W : Set (SurfaceGroup p g)) :=
    (N.isOpenIn.map (Cover.top X).isClosed (Profinite.quotientMap (derived N.subgroup 1))).isOpen_comap ψ
      fun x => hψ.le ⟨x, rfl⟩
  have hclosed := W.isClosed_of_isOpen hopen
  have hindex : W.index = N.subgroup.relIndex X.kernel := by
    refine (Subgroup.index_comap _ _).trans ?_
    rw [hψ, Subgroup.relIndex_map_map, QuotientGroup.ker_mk', sup_of_le_left hle,
      sup_of_le_left (hle.trans N.le_kernel)]
  obtain ⟨τ, hτ⟩ := exists_layerHom N.isClosed ψ
  have hsurj : Function.Surjective τ := (Layer.mk_surjective _).forall.2 fun u => by
    obtain ⟨x, hx⟩ := hψ.ge ⟨u, N.le_kernel u.2, rfl⟩
    exact ⟨⟨x, u, u.2, hx.symm⟩, (hτ _ _).2 hx⟩
  have hθ := SurfaceGroup.exists_embedding (by omega) hopen
  rw [hindex] at hθ
  obtain ⟨θ, hinj, hθ⟩ := hθ
  have hker (n) : θ.toMonoidHom.ker ≤ derived ⊤ n := fun x hx =>
    hinj (hx.trans (map_one θ).symm) ▸ one_mem _
  obtain ⟨θ', hθ', hker'⟩ := X.exists_presentation (n := 1) (by omega) N.isOpenIn N.derived_le
    (Nat.sub_add_cancel h.depth).le
  obtain ⟨b, -⟩ := SurfaceGroup.isBasis_layer hθ (hker 1)
  obtain ⟨b', -⟩ := SurfaceGroup.isBasis_layer hθ' hker'
  have hlift : Function.Injective (Layer.lift τ) :=
    .of_comp_right (g := b'.trans b.symm) (IsTopologicallyFG.injective_of_surjective
      ((Layer.lift τ).comp (b'.trans b.symm : Layer N.subgroup →ₜ* Layer W))
      ((Layer.lift_surjective hsurj).comp (b'.trans b.symm).surjective)) (b'.trans b.symm).surjective
  have hone (w : W) : τ w = 1 ↔ w.1 ∈ derived W 1 := by
    rw [← Layer.lift_mk, map_eq_one_iff _ hlift, Layer.mk_eq_one_iff]
  obtain ⟨K, q, -, hq⟩ := SurfaceGroup.exists_isAlexanderMap
    (Nat.succ_le_succ (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero N.relIndex_ne_zero))) θ hθ (hker 2)
    τ hsurj hone
  exact ⟨fun x => ⟨fun hx => (hone ⟨x, 1, one_mem _, hx.symm⟩).1 ((hτ _ 1).2 hx),
    fun hx => (hτ ⟨x, derived_le hclosed 1 hx⟩ 1).1 ((hone _).2 hx)⟩, τ, K, q, hq, hτ⟩

theorem coord_bijective (h : Standing ρ X) {K : Crowell p (Layer N.subgroup)}
    (π : Y →ₜ* X.group ⧸ derived N.subgroup 1) (hπ : Function.Surjective π)
    (φ : SurfaceGroup p g →ₜ* Y) (hφ : φ.toMonoidHom.range = above π X.kernel) (c : Y → K.module)
    (cont : ContinuousOn c {x | π x = 1}) (mul : ∀ x y, π x = 1 → π y = 1 → c (x * y) = c x + c y)
    (conj : ∀ y (u : N.subgroup), π y = u.1 → ∀ x, π x = 1 →
      c (y * x * y⁻¹) = Iwasawa.of p (Layer.mk _ u) • c x)
    (B : Submodule ℤ_[p] K.module) [Module.Finite ℤ_[p] (K.module ⧸ B)]
    (hB : ∀ v ∈ B, ∃ x, π x = 1 ∧ c x = v) :
    (∀ y, π y = 1 ↔ y ∈ derived (above π N.subgroup) 1) ∧ (∀ v, ∃ x, π x = 1 ∧ c x = v) ∧
      ∀ z, π (φ z) = 1 ∧ c (φ z) = 0 ↔ z ∈ derived ((above π N.subgroup).comap φ.toMonoidHom) 2 := by
  obtain ⟨hone, τ, K', q, hq, hτ⟩ := exists_isAlexanderMap h (π.comp φ)
    ((MonoidHom.range_comp _ _).trans (by rw [hφ]; exact Subgroup.map_comap_eq_self_of_surjective hπ _))
  have hrange {x} (hx : π x = 1) : ∃ z, φ z = x := hφ.ge ⟨1, one_mem _, hx.symm⟩
  obtain ⟨l, hl⟩ := exists_linearEquiv hq (fun z => c (φ z))
    (cont.comp (map_continuous φ).continuousOn fun x hx => (hone x).2 hx)
    (fun x hx y hy => by rw [map_mul]; exact mul _ _ ((hone x).2 hx) ((hone y).2 hy))
    (fun w x hx => by
      obtain ⟨u, hu⟩ := Layer.mk_surjective _ (τ w)
      rw [map_mul, map_mul, map_inv, ← hu]
      exact conj _ u ((hτ w u).1 hu.symm) _ ((hone x).2 hx)) B
    (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := hB v hv
      obtain ⟨z, rfl⟩ := hrange hx
      exact ⟨z, (hone z).1 hx, rfl⟩)
  refine ⟨fun y => ?_, fun v => ?_, fun z => ?_⟩
  · have hle : above π N.subgroup ≤ φ.toMonoidHom.range :=
      hφ ▸ Subgroup.comap_mono (Subgroup.map_mono N.le_kernel)
    rw [← Subgroup.map_comap_eq_self hle, ← map_derived]
    refine ⟨fun hy => ?_, fun ⟨z, hz, e⟩ => e ▸ (hone z).2 hz⟩
    obtain ⟨z, rfl⟩ := hrange hy
    exact ⟨z, (hone z).1 hy, rfl⟩
  · obtain ⟨x, rfl⟩ := (l.surjective.comp (Multiplicative.toAdd.surjective.comp hq.surjective)) v
    exact ⟨φ x, (hone x).2 x.2, (hl x).symm⟩
  · have key (x) : c (φ x.1) = 0 ↔ q x = 1 := by rw [← hl, l.map_eq_zero_iff]; rfl
    refine ⟨fun hz => (hq.eq_one_iff ⟨z, (hone z).1 hz.1⟩).1 ((key _).1 hz.2), fun hz => ?_⟩
    have hz₁ := derived_le (isClosed_derived_succ (above (π.comp φ) N.subgroup) 0) 1 hz
    exact ⟨(hone z).2 hz₁, (key ⟨z, hz₁⟩).2 ((hq.eq_one_iff _).2 hz)⟩

theorem Stage.ker_eq (h : Standing ρ X) {S : System X} (s : Stage S N Y) (hs : s.Faithful)
    (φ : SurfaceGroup p g →ₜ* Y) (hφ : φ.toMonoidHom.range = above s.proj X.kernel) :
    φ.toMonoidHom.ker = derived ((above s.proj N.subgroup).comap φ.toMonoidHom) 2 := by
  obtain ⟨-, -, key⟩ := coord_bijective h s.proj s.proj_surjective φ hφ s.coord s.continuousOn
    s.coord_mul (fun y u hy x hx => by
      obtain ⟨c, hc, e⟩ := s.coord_conj y ⟨u, Subgroup.le_normalizer u.2⟩ hy
      rw [e x hx, hc u.2, S.inner, Units.val_one, one_smul]) ⊤ fun v _ => s.coord_surjective v
  ext z
  rw [← key]
  refine ⟨fun (hz : φ z = 1) => ?_, fun hz => hs _ hz.1 hz.2⟩
  simpa [hz] using s.coord_mul 1 1

end Lifts

end MainClauses.AnabelianReciprocity.Tower
