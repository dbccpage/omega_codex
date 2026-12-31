import Mathlib

namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Module
variable {K A H : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup H] [Module K H] [Module A H] [IsScalarTower K A H] [FaithfulSMul A H] [Module.Finite K H] [Module.Finite K A] [Nontrivial H] {G : Set (H ≃+ H)}
  (nm : ∀ g ∈ G, ∃ e : A ≃+* A, ∀ a v, e a • g v = g (a • v)) (sm : ∀ W : Submodule A H, (∀ g ∈ G, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤)
include nm sm
variable (K) in include K in
theorem invariantTensors_lemma1 : IsSemisimpleRing A := by
  have := IsArtinianRing.of_finite K A
  have := isArtinian_of_tower K (S := A) (M := H) inferInstance
  obtain ⟨S, s, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule A H)).resolve_left top_ne_bot
  have := isSimpleModule_iff_isAtom.2 s
  let W : Submodule A H := ⟨⟨⟨{v | ∀ a ∈ Ring.jacobson A, a • v = 0}, fun i j a o => by rw [smul_add, i a o, j a o, add_zero]⟩, fun a _ => smul_zero a⟩, fun c v i a o => (smul_smul ..).trans (i _ (Ideal.mul_mem_right _ _ o))⟩
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun a o => eq_of_smul_eq_smul (α := H) fun v => (((sm W fun g i v j a o => ?_).resolve_left fun z => s.1 (eq_bot_iff.2 (z ▸ fun v i a o => ?_))).ge trivial a o).trans (zero_smul ..).symm)
  · obtain ⟨e, q⟩ := nm g i
    have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
    rw [← e.apply_symm_apply a, q, j (e.symm a) (Ring.le_comap_jacobson (f := e.symm.toRingHom) o), map_zero]
  exact congrArg Subtype.val (Module.mem_annihilator.1 (IsSemisimpleModule.jacobson_le_annihilator A S o) ⟨v, i⟩)
theorem hf_top (sl : ∀ g ∈ G, ∃ σ : K ≃+* K, ∀ c v, g (c • v) = σ c • g v) (l : finrank K H ^ 2 < 2 * finrank K A) (f : End K H) : ∃ a : A, ∀ v, a • v = f v := by
  classical
  have := invariantTensors_lemma1 K nm sm
  have := Module.Finite.of_restrictScalars_finite K A H
  have fd (S : Submodule A H) : Module.Finite K S := .of_injective (S.subtype.restrictScalars K) Subtype.val_injective
  obtain ⟨n, S, e, s⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A H
  let e' := e ≪≫ₗ DFinsupp.linearEquivFunOnFintype
  have c := (e'.restrictScalars K).finrank_eq.trans (finrank_pi_fintype ..)
  have c' := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun i => (Algebra.lsmul K K (S i) : A →ₐ[K] _).toLinearMap) fun a b o => eq_of_smul_eq_smul (α := H) fun v => e'.injective (by
    rw [map_smul, map_smul]; exact funext fun i => DFunLike.congr_fun (congrFun o i) _)
  simp only [finrank_pi_fintype, finrank_linearMap] at c'
  obtain ⟨i, o⟩ : ∃ i, finrank K H < 2 * finrank K (S i) := by
    by_contra! z
    refine l.not_ge ((Nat.mul_le_mul_left _ c').trans ?_)
    conv_rhs => rw [sq]; enter [2]; rw [c]
    simp only [Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (z i)
  have t := isSimpleModule_iff_isAtom.1 (s i)
  have : S i = ⊤ := (sm _ fun g j => by
    obtain ⟨e, q⟩ := nm g j
    let W : Submodule A H := ⟨((S i).toAddSubgroup.comap g.toAddMonoidHom).toAddSubmonoid, fun c v o => show g (c • v) ∈ S i from q c v ▸ (S i).smul_mem _ o⟩
    obtain ⟨σ, w⟩ := sl g j
    refine fun v m => ((t.le_iff.1 (inf_le_left (b := W))).resolve_left fun z => o.not_ge ?_).ge m |>.2
    have := finrank_le_finrank_of_rank_le_rank (lift_rank_le_of_injective_injective (R := K) (R' := K) (M := S i) (M' := W) σ ((g.symm.toAddMonoidHom.comp (S i).subtype.toAddMonoidHom).codRestrict W fun x => show g (g.symm x) ∈ S i by simp) (fun _ => σ.map_eq_zero_iff.1)
      (fun x y e => Subtype.ext (g.symm.injective (congrArg Subtype.val e))) fun r x => Subtype.ext (g.symm_apply_eq.2 ((w r (g.symm x)).trans (by simp)).symm)) (rank_lt_aleph0 ..)
    exact (two_mul _).trans_le ((Nat.add_le_add_left this _).trans (Submodule.finrank_add_finrank_le_of_disjoint (s := (S i).restrictScalars K) (t := W.restrictScalars K) (Submodule.disjoint_def.2 fun x a b => z.le ⟨a, b⟩)))).resolve_left t.1
  have : IsSimpleModule A H := .congr (LinearEquiv.ofTop _ this).symm
  have := Module.Finite.of_restrictScalars_finite K (End A H) H
  let b := finBasis (End A H) H
  have d := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun i => (LinearMap.toSpanSingleton A H (b i)).restrictScalars K) fun x y o => eq_of_smul_eq_smul (α := H)
    (DFunLike.congr_fun (b.ext (f₁ := toModuleEnd (End A H) H x) (f₂ := toModuleEnd (End A H) H y) (congrFun o)))
  have m := finrank_mul_finrank K (End A H) H
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul] at d
  have p := finrank_pos (R := K) (M := H)
  have : finrank K (End A H) ≤ 1 := by_contra fun z => by nlinarith
  have : Module.Finite K (End A H) := .of_injective (LinearMap.restrictScalarsₗ K A H H K) (LinearMap.restrictScalars_injective K)
  have u := (finrank_eq_one_iff_of_nonzero' (1 : End A H) one_ne_zero).1 (le_antisymm ‹_› finrank_pos)
  exact (Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := H) ⟨f.toAddHom, fun x v => by obtain ⟨c, rfl⟩ := u x; exact f.map_smul c v⟩).imp fun a => DFunLike.congr_fun
end ProPGrothendieck.MonodromyTensorLemmas.K
