import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Free
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover
import Gln.AnabelianGeometry.CoveringTowers.Steps
import Gln.AnabelianGeometry.CoveringTowers.Surface.Covers

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Schreier

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}}

namespace SurfaceGroup

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]

theorem isBasis_layer {W : Subgroup E} {θ : SurfaceGroup p g →ₜ* E} (hθ : θ.toMonoidHom.range = W)
    (hker : θ.toMonoidHom.ker ≤ derived ⊤ 1) :
    IsBasis p fun i => Layer.mk W ⟨θ (gen p g i), hθ.le ⟨_, rfl⟩⟩ := by
  let θ' : SurfaceGroup p g →ₜ* W :=
    ⟨θ.toMonoidHom.codRestrict W fun u => hθ.le ⟨u, rfl⟩, θ.continuous.subtype_mk _⟩
  have hθ' : Function.Surjective θ' := fun w => (hθ.ge w.2).imp fun _ => Subtype.ext
  have : CompactSpace W := hθ'.compactSpace θ'.continuous
  obtain ⟨f, hf⟩ : ∃ f : W →ₜ* _, ∀ u, f (θ' u) = abelianize p g u :=
    ⟨_, Profinite.descend_apply θ' hθ' _ fun u hu =>
      (ker_abelianize p g).ge (hker (congrArg Subtype.val hu))⟩
  refine ⟨Profinite.equivOfBijective (Layer.lift f) ⟨Layer.lift_injective ?_, Layer.lift_surjective ?_⟩,
    fun i => (hf _).trans (abelianize_gen p g i)⟩
  · exact hθ'.forall.2 fun u hu => map_mem_derived θ (fun v _ => (θ' v).2)
      ((ker_abelianize p g).le ((hf u).symm.trans hu))
  · exact (abelianize_surjective p g).forall.2 fun u => ⟨_, hf u⟩

theorem exists_cyclicCover {n : ℕ} {θ : SurfaceGroup p (n + 1) →ₜ* E} {U U₀ : Subgroup E} (h : U ≤ U₀)
    (hN : U₀ ≤ .normalizer (U : Set E))
    (h₀ : θ.toMonoidHom.range = U₀ ∧ θ.toMonoidHom.ker ≤ derived ⊤ 1)
    (h₁ : (θ.comp (cyclicCover p n)).toMonoidHom.range = U ∧
      (θ.comp (cyclicCover p n)).toMonoidHom.ker ≤ derived ⊤ 1) :
    ∃ (ξ : U₀) (hξ : ξ.1 ∈ Subgroup.normalizer (U : Set E))
      (c : CyclicCover p (n + n) (Layer.inclusion h) (Layer.act U ⟨ξ, hξ⟩)),
      c.down (.inl 0) = Layer.mk _ ξ := by
  obtain ⟨x, hx, hxθ⟩ : ∃ x : _ → U₀, IsBasis p (fun i => Layer.mk _ (x i)) ∧ ∀ i, x i = θ (gen p _ i) :=
    ⟨_, isBasis_layer h₀.1 h₀.2, fun _ => rfl⟩
  obtain ⟨y, hy, hyx⟩ : ∃ y : _ → U, IsBasis p (fun i => Layer.mk _ (y i)) ∧
      ∀ i, y i = schreierGen p (fun i => (x i : E)) i :=
    ⟨_, isBasis_layer h₁.1 h₁.2, fun i => by simp [map_schreierGen, hxθ]⟩
  have hrel : (surfaceRelator fun i => (x i : E)) = 1 := by
    simp only [hxθ, ← map_surfaceRelator, surfaceRelator_gen, map_one]
  have hmap (i) : Layer.inclusion h (Layer.mk _ (y i)) = schreierGen p (fun i => Layer.mk _ (x i)) i := by
    rw [← map_schreierGen, Layer.inclusion_mk]
    exact congrArg _ (Subtype.ext ((hyx i).trans (map_schreierGen U₀.subtype p x i).symm))
  have hact {u : U} (v : U) (hv : (x (.inl 0) : E) * u * (x (.inl 0) : E)⁻¹ = v) :
      Layer.act U ⟨_, hN (x (.inl 0)).2⟩ (Layer.mk _ u) = Layer.mk _ v :=
    congrArg (Layer.mk U) (Subtype.ext hv)
  let down : Fin 2 ⊕ Fin (n + n) → Fin (n + 1) ⊕ Fin (n + 1) :=
    Sum.elim ![.inl 0, .inr 0] fun l => rest (finSumFinEquiv.symm l)
  let up : Fin 2 ⊕ Fin (n + n) × ZMod p → Fin (p * n + 1) ⊕ Fin (p * n + 1) :=
    Sum.elim ![.inl 0, .inr 0] fun z => sheet ⟨z.2.val, z.2.val_lt⟩ (finSumFinEquiv.symm z.1)
  have hdown : down.Bijective := (Fintype.bijective_iff_surjective_and_card _).2
    ⟨rest_cases ⟨.inl 0, rfl⟩ ⟨.inl 1, rfl⟩ fun l => ⟨.inr (finSumFinEquiv l), by simp [down]⟩,
      by simp; ring⟩
  have hup : up.Bijective := (Fintype.bijective_iff_surjective_and_card _).2
    ⟨sheet_cases ⟨.inl 0, rfl⟩ ⟨.inl 1, rfl⟩ fun j l =>
      ⟨.inr (finSumFinEquiv l, j.1), by simp [up, Nat.mod_eq_of_lt j.2]⟩, by simp; ring⟩
  refine ⟨x (.inl 0), hN (x _).2, ⟨fun i => Layer.mk _ (y (up i)), fun i => Layer.mk _ (x (down i)),
    hy.reindex (.ofBijective _ hup), hx.reindex (.ofBijective _ hdown), Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    fun l i => ?_, hmap _, hmap _, fun l i => (hmap _).trans (by simp [up, down])⟩, rfl⟩
  · refine hact _ ?_
    rw [hyx]
    exact (Commute.self_pow _ p).mul_inv_cancel
  · refine (hact (u := y (.inr 0)) ((surfaceRelator fun l => y (sheet 0 l))⁻¹ * y (.inr 0)) ?_).trans ?_
    · rw [Subgroup.coe_mul, Subgroup.coe_inv, ← U.subtype_apply (surfaceRelator _), map_surfaceRelator]
      simpa [hyx] using conj_inr hrel
    · rw [map_mul, map_inv, map_surfaceRelator, surfaceRelator_eq_one, inv_one, one_mul]
      rfl
  · obtain ⟨q, hq⟩ : ∃ q, i.val + 1 = p * q + (i + 1).val :=
      ⟨(i.val + 1) / p, by rw [ZMod.val_add, ZMod.val_one, Nat.div_add_mod]⟩
    refine (hact (y (.inl 0) ^ q * y (up (.inr (l, i + 1))) * (y (.inl 0) ^ q)⁻¹) ?_).trans (by simp)
    have := congrArg (fun j => MulAut.conj ((x (.inl 0) : E) ^ j) (x (rest (finSumFinEquiv.symm l)) : E)) hq
    simp only [pow_succ', MulAut.conj_apply] at this
    simpa [up, hyx, pow_add, pow_mul, mul_assoc] using this

end SurfaceGroup

namespace Level

variable (X : Level p g k G) {W : Subgroup X.group} {j n : ℕ}

omit [Fact p.Prime] in
theorem range_eq_and_ker_le (hW : W ≤ X.kernel) (hj : derived X.kernel j ≤ W) (hn : j + n ≤ k) {g' : ℕ}
    {ψ : SurfaceGroup p g' →ₜ* SurfaceGroup p g} (hψ : Function.Injective ψ)
    (hrange : ψ.toMonoidHom.range = W.comap X.marking.toMonoidHom) :
    (X.marking.comp ψ).toMonoidHom.range = W ∧ (X.marking.comp ψ).toMonoidHom.ker ≤ derived ⊤ n := by
  refine ⟨(MonoidHom.range_comp X.marking.toMonoidHom ψ.toMonoidHom).trans ?_, fun u hu => ?_⟩
  · rw [hrange, Subgroup.map_comap_eq_self (hW.trans X.range_marking.ge)]
  have hu : ψ u ∈ derived ⊤ (j + n) := derived_antitone isClosed_univ hn (X.ker_marking.le hu)
  rw [← Subgroup.mem_map_iff_mem (f := ψ.toMonoidHom) hψ, map_derived, ← MonoidHom.range_eq_map, hrange]
  rw [← derived_derived] at hu
  have hle : derived ⊤ j ≤ W.comap X.marking.toMonoidHom := fun v hv =>
    hj (map_mem_derived X.marking (fun v _ => X.marking_mem v) hv)
  exact derived_mono hle n hu

theorem exists_embedding_comap (hg : 1 ≤ g) (hW : IsOpenIn W X.kernel) :
    ∃ ψ : SurfaceGroup p ((g - 1) * W.relIndex X.kernel + 1) →ₜ* SurfaceGroup p g,
      Function.Injective ψ ∧ ψ.toMonoidHom.range = W.comap X.marking.toMonoidHom := by
  have := SurfaceGroup.exists_embedding hg (hW.isOpen_comap X.marking X.marking_mem)
  rwa [Subgroup.index_comap, X.range_marking] at this

theorem exists_presentation (hg : 1 ≤ g) {W : Subgroup X.group} (hW : IsOpenIn W X.kernel) {j n : ℕ}
    (hj : derived X.kernel j ≤ W) (hn : j + n ≤ k) :
    ∃ θ : SurfaceGroup p ((g - 1) * W.relIndex X.kernel + 1) →ₜ* X.group,
      θ.toMonoidHom.range = W ∧ θ.toMonoidHom.ker ≤ derived ⊤ n :=
  have ⟨_, hψ, hrange⟩ := X.exists_embedding_comap hg hW
  ⟨_, X.range_eq_and_ker_le hW.le hj hn hψ hrange⟩

end Level

variable {X : Level p g k G}

private theorem sub_mul_eq_add (g d : ℕ) : (2 * g - 2) * d = (g - 1) * d + (g - 1) * d := by
  rw [← add_mul]
  congr 1
  omega

theorem Cover.exists_isBasis (hg : 1 ≤ g) (hk : 1 ≤ k) (U : Cover X) :
    ∃ x : Fin ((2 * g - 2) * U.subgroup.relIndex X.kernel + 2) → Layer U.subgroup, IsBasis p x := by
  obtain ⟨θ, hθ, hker⟩ := X.exists_presentation hg U.isOpenIn U.derived_le (n := 1) (by omega)
  refine ⟨_, (SurfaceGroup.isBasis_layer hθ hker).reindex ((finCongr ?_).trans finSumFinEquiv.symm)⟩
  rw [sub_mul_eq_add]
  ring

instance Cover.isFree_layer (U : Cover X) : IsFree p (Layer U.subgroup) := by
  by_cases h : 1 ≤ g ∧ 1 ≤ k
  · exact ⟨_, U.exists_isBasis h.1 h.2⟩
  have hbot : X.kernel ≤ ⊥ := by
    obtain rfl | rfl : g = 0 ∨ k = 0 := by omega
    · exact X.range_marking.ge.trans (SurfaceGroup.range_le_of_gen_mem _ isClosed_singleton isEmptyElim)
    · exact X.derived_kernel_eq_bot.le
  exact (SurfaceGroup.isBasis_layer (p := p) (g := 0) (θ := 1)
    (MonoidHom.range_one.trans (le_bot_iff.1 (U.le_kernel.trans hbot)).symm)
    fun u _ => (SurfaceGroup.ker_abelianize p 0).le (Subsingleton.elim _ 1)).isFree

instance Level.isFree_layer (X : Level p g k G) : IsFree p (Layer X.kernel) := (Cover.top X).isFree_layer

theorem Level.layerStep (X : Level p g k G) (hg : 1 ≤ g) (hk : 1 ≤ k) : LayerStep X := by
  refine ⟨Cover.exists_isBasis hg hk, fun U U₀ h hp => ?_⟩
  have hn : k - 1 + 1 ≤ k := by omega
  obtain ⟨ψ, hψ, hψU⟩ := X.exists_embedding_comap hg U₀.isOpenIn
  obtain ⟨φ, hφ, hφU⟩ := SurfaceGroup.exists_range_cyclicCover
    (U := (U.subgroup.comap X.marking.toMonoidHom).comap ψ.toMonoidHom)
    ((U.isOpenIn.isOpen_comap _ X.marking_mem).preimage ψ.continuous) <| by
      rw [Subgroup.index_comap, hψU, Subgroup.relIndex_comap,
        Subgroup.map_comap_eq_self (U₀.le_kernel.trans X.range_marking.ge), hp]
  rw [sub_mul_eq_add]
  refine SurfaceGroup.exists_cyclicCover (θ := X.marking.comp (ψ.comp φ)) h
    (Cover.le_normalizer_of_relIndex_eq h hp)
    (X.range_eq_and_ker_le U₀.le_kernel U₀.derived_le hn (hψ.comp hφ.1) ?_)
    (X.range_eq_and_ker_le U.le_kernel U.derived_le hn (ψ := ψ.comp (φ.comp _))
      (hψ.comp (hφ.1.comp (SurfaceGroup.cyclicCover_injective p _))) ?_)
  · exact (SetLike.coe_injective (hφ.2.range_comp ψ)).trans hψU
  · refine (MonoidHom.range_comp ψ.toMonoidHom (φ.comp _).toMonoidHom).trans ?_
    rw [hφU, Subgroup.map_comap_eq_self ((Subgroup.comap_mono h).trans hψU.ge)]

end MainClauses.AnabelianReciprocity.Tower
