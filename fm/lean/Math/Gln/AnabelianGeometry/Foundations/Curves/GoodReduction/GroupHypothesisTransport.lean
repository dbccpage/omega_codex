import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesis
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspsFinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

namespace CyclicQuotientCountsTransferProof

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem trans (W W' : towerPlace k L A l S)
    (h : W.1.comap (algebraMap L _) = W'.1.comap (algebraMap L _)) :
    ∃ g : towerGaloisGroup₂ k L A l S, W' = ptCuspA_act g W := by
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main L (twT k L A l S) (tower_isGalois k L A l S) W.1 W'.1 (fun a => by
    have h1 : algebraMap L _ a ∈ W.1 ↔ a ∈ W.1.comap (algebraMap L _) := Iff.rfl
    have h2 : algebraMap L _ a ∈ W'.1 ↔ a ∈ W'.1.comap (algebraMap L _) := Iff.rfl
    rw [h1, h2, h])
  refine ⟨σ, Subtype.ext (SetLike.ext fun a => ?_)⟩
  rw [ptCuspA_mem_act, ← hσ (σ.symm a), AlgEquiv.apply_symm_apply]

theorem act_one (W : towerPlace k L A l S) : ptCuspA_act 1 W = W :=
  Subtype.ext (SetLike.ext fun a => by rw [ptCuspA_mem_act]; rfl)

theorem mem_stab_of_act (σ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (h : ptCuspA_act σ W = W) :
    σ ∈ twStab W := by
  intro a
  have h1 : σ a ∈ (ptCuspA_act σ W).1 ↔ σ a ∈ W.1 := by rw [h]
  rw [ptCuspA_mem_act, AlgEquiv.symm_apply_apply] at h1
  exact h1.symm

theorem act_of_mem_stab (σ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (h : σ ∈ twStab W) :
    ptCuspA_act σ W = W :=
  Subtype.ext (SetLike.ext fun a => by
    rw [ptCuspA_mem_act, ← h (σ.symm a), AlgEquiv.apply_symm_apply])

theorem comap_act (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    (ptCuspA_act g W).1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
  ext x
  show g.symm (algebraMap L _ x) ∈ W.1 ↔ algebraMap L _ x ∈ W.1
  rw [AlgEquiv.commutes]

theorem stab_act (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    twStab (ptCuspA_act g W) = (twStab W).map (MulAut.conj g).toMonoidHom := by
  ext τ
  constructor
  · intro h
    refine ⟨g⁻¹ * τ * g, ptCuspA_stab_act_inv g τ W h, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  · rintro ⟨σ, hσ, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ptCuspA_stab_act g σ W hσ

end CyclicQuotientCountsTransferProof
end G
end PadicSections

namespace PadicSections
namespace G
namespace CyclicQuotientCountsTransferProof

theorem count {G G' M : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    [Group M] (e : G ≃ₜ* G') (F : ℕ → ℕ)
    (h : ∀ H : Subgroup G, IsOpen (H : Set G) →
      Nat.card {f : H →* M | IsOpen (f.ker : Set H)} = F H.index) :
    ∀ H : Subgroup G', IsOpen (H : Set G') →
      Nat.card {f : H →* M | IsOpen (f.ker : Set H)} = F H.index := by
  intro H' hH'
  set H : Subgroup G := H'.comap e.toMulEquiv.toMonoidHom with hHdef
  have hHo : IsOpen (H : Set G) := hH'.preimage e.continuous
  have hidx : H.index = H'.index := Subgroup.index_comap_of_surjective _ e.toMulEquiv.surjective
  rw [← hidx, ← h H hHo]
  symm
  let ψ : H ≃* H' :=
    { toFun := fun x => ⟨e x, x.2⟩
      invFun := fun y => ⟨e.symm y, by
        show e (e.symm y.1) ∈ H'
        rw [ContinuousMulEquiv.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
  have hψ : Continuous ψ := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hψ' : Continuous ψ.symm := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  apply Nat.card_congr
  refine Equiv.subtypeEquiv
    { toFun := fun f => f.comp ψ.symm.toMonoidHom
      invFun := fun f => f.comp ψ.toMonoidHom
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp } ?_
  intro f
  show IsOpen (f.ker : Set H) ↔ IsOpen ((f.comp ψ.symm.toMonoidHom).ker : Set H')
  have hk1 : ((f.comp ψ.symm.toMonoidHom).ker : Set H') = ψ.symm ⁻¹' (f.ker : Set H) := by
    ext y; exact Iff.rfl
  rw [hk1]
  refine ⟨fun o => o.preimage hψ', fun o => ?_⟩
  have := o.preimage hψ
  simpa [← Set.preimage_comp] using this

end CyclicQuotientCountsTransferProof
end G
end PadicSections

namespace PadicSections
namespace G

open B CyclicQuotientCountsTransferProof

theorem cyclicQuotientCountsTransfer_holds : CyclicQuotientCountsTransfer := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l n g S S' hC _ e hmatch hok
  obtain ⟨ha, hb, hc⟩ := hok
  have hinj : Function.Injective S := hC.2.2.1
  choose W0 hW0 W0' hW0' hmap using hmatch
  have c0 : ∀ i, (W0 i).1.comap (algebraMap L _) = (S i).1 := fun i => by
    obtain ⟨V, hV, hVe⟩ := hW0 i
    rw [Set.mem_singleton_iff.1 hV] at hVe
    exact hVe
  have c0' : ∀ i, (W0' i).1.comap (algebraMap L' _) = (S' i).1 := fun i => by
    obtain ⟨V, hV, hVe⟩ := hW0' i
    rw [Set.mem_singleton_iff.1 hV] at hVe
    exact hVe
  set E := e.toMulEquiv.toMonoidHom with hE
  have einj : Function.Injective E := e.toMulEquiv.injective
  have key : ∀ (u : towerGaloisGroup₂ k L A l (Set.range S)) (W : towerPlace k L A l (Set.range S)),
      (twStab (ptCuspA_act u W)).map E = ((twStab W).map E).map (MulAut.conj (e u)).toMonoidHom := by
    intro u W
    rw [stab_act, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x
    simp [hE, MulAut.conj_apply, map_mul, map_inv]
    rfl
  have pb : ∀ i (W' : towerPlace k' L' A' l (Set.range S')), W'.1.comap (algebraMap L' _) = (S' i).1 →
      ∃ u : towerGaloisGroup₂ k L A l (Set.range S),
        twStab W' = (twStab (ptCuspA_act u (W0 i))).map E ∧ W' = ptCuspA_act (e u) (W0' i) := by
    intro i W' hW'
    obtain ⟨h, hh⟩ := trans (W0' i) W' (by rw [c0' i, hW'])
    have he : e (e.symm h) = h := e.apply_symm_apply h
    refine ⟨e.symm h, ?_, by rw [he]; exact hh⟩
    rw [key, he, hmap i, hh, stab_act]
  have hinfS : ∀ i, (twStab (W0 i) : Set (towerGaloisGroup₂ k L A l (Set.range S))).Infinite :=
    fun i => hb (W0 i) ⟨S i, ⟨i, rfl⟩, c0 i⟩
  refine ⟨?_, ?_, ?_⟩
  · exact count e (fun m => l ^ (((if n = 0 then 2 else 1 : ℤ) + (m : ℤ) * (2 * (g : ℤ) - 2 + n)).toNat)) ha
  · rintro W' ⟨V, ⟨i, rfl⟩, hV⟩
    obtain ⟨u, hu, -⟩ := pb i W' hV
    rw [hu, Subgroup.coe_map]
    exact ((hb _ ((ptCuspA_overS_act u (W0 i)).2 ⟨S i, ⟨i, rfl⟩, c0 i⟩))).image einj.injOn
  · rintro W1 W2 ⟨V1, ⟨i, rfl⟩, hV1⟩ ⟨V2, ⟨j, rfl⟩, hV2⟩ hne
    obtain ⟨u1, hu1, hw1⟩ := pb i W1 hV1
    obtain ⟨u2, hu2, hw2⟩ := pb j W2 hV2
    have hU1 : twOverSet k L (Set.range S) _ (ptCuspA_act u1 (W0 i)).1 :=
      (ptCuspA_overS_act u1 (W0 i)).2 ⟨S i, ⟨i, rfl⟩, c0 i⟩
    have hU2 : twOverSet k L (Set.range S) _ (ptCuspA_act u2 (W0 j)).1 :=
      (ptCuspA_overS_act u2 (W0 j)).2 ⟨S j, ⟨j, rfl⟩, c0 j⟩
    by_cases hUU : ptCuspA_act u1 (W0 i) = ptCuspA_act u2 (W0 j)
    · exfalso
      have hij : i = j := by
        apply hinj
        apply Subtype.ext
        rw [← c0 i, ← c0 j, ← comap_act u1 (W0 i), ← comap_act u2 (W0 j), hUU]
      subst hij
      have h1 : ptCuspA_act (u2⁻¹ * u1) (W0 i) = W0 i := by
        rw [ptCuspC_act_mul, hUU, ← ptCuspC_act_mul, inv_mul_cancel, act_one]
      have h2 : E (u2⁻¹ * u1) ∈ twStab (W0' i) := by
        rw [← hmap i]
        exact Subgroup.mem_map_of_mem _ (mem_stab_of_act _ _ h1)
      have h3 : E (u2⁻¹ * u1) = (e u2)⁻¹ * e u1 := by
        rw [map_mul, map_inv]; rfl
      rw [h3] at h2
      have h4 := act_of_mem_stab _ _ h2
      apply hne
      rw [hw1, hw2]
      calc ptCuspA_act (e u1) (W0' i)
          = ptCuspA_act (e u2 * ((e u2)⁻¹ * e u1)) (W0' i) := by rw [mul_inv_cancel_left]
        _ = ptCuspA_act (e u2) (ptCuspA_act ((e u2)⁻¹ * e u1) (W0' i)) := ptCuspC_act_mul _ _ _
        _ = ptCuspA_act (e u2) (W0' i) := by rw [h4]
    · rw [hu1, hu2, ← Subgroup.map_inf_eq _ _ E einj, hc _ _ hU1 hU2 hUU, Subgroup.map_bot]

end G
end PadicSections

end
