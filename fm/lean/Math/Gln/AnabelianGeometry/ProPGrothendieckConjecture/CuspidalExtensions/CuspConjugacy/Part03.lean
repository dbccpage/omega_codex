import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.PullbackAlongSection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.LocallyConstantCurrying
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.ActionOnStableSubmodule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.QuotientRelation

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)
  (R : Type) [CommRing R] (W : Subgroup F)

private def rightInvariantLocallyConstant : Submodule R ((Fin 1 → F) → R) where
  carrier := {z | IsLocallyConstant z ∧ ∀ u ∈ W, ∀ t, z (t * fun _ => u) = z t}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun u h t => by simp only [Pi.add_apply, ha.2 u h, hb.2 u h]⟩
  zero_mem' := ⟨IsLocallyConstant.zero, fun _ _ _ => rfl⟩
  smul_mem' := fun r a ha => ⟨ha.1.comp (r • ·), fun u h t => by simp only [Pi.smul_apply, ha.2 u h]⟩

private def rightInvariantTranslationRep : P →* Module.End R (rightInvariantLocallyConstant R W) where
  toFun h :=
    { toFun := fun z => ⟨fun t => z.1 ((A.φ h)⁻¹ • t), z.2.1.comp_continuous (f := fun t => (A.φ h)⁻¹ • t) (by fun_prop), fun u hu t => by
        beta_reduce
        rw [← z.2.2 u hu ((A.φ h)⁻¹ • t), smul_mul_assoc]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun z => Subtype.ext (funext fun t => congrArg z.1 (by simp))
  map_mul' a b := LinearMap.ext fun z => Subtype.ext (funext fun t => congrArg z.1 (by simp [mul_smul]))

private theorem rightInvariantTranslationRep_apply (x : P) (z : rightInvariantLocallyConstant R W) (t) : (rightInvariantTranslationRep A R W x z).1 t = z.1 ((A.φ x)⁻¹ • t) := rfl

private theorem isOpen_stabiliser_rightInvariantTranslationRep (z : rightInvariantLocallyConstant R W) : IsOpen {x | rightInvariantTranslationRep A R W x z = z} := by
  have := isLocallyConstant_curry_of_compactSpace (fun (x : P) (t : Fin 1 → F) => z.1 ((A.φ x)⁻¹ • t))
    (z.2.1.comp_continuous (f := fun w : P × (Fin 1 → F) => (A.φ w.1)⁻¹ • w.2) (by fun_prop)) {z.1}
  convert this using 1
  ext x
  exact Subtype.ext_iff

private theorem last_cusp_one_mem_kernel : A.c 1 ∈ A.N := by
  have : A.c 1 ∈ (A.φ.toMonoidHom.ker : Set P) := by
    rw [A.ker]
    exact subset_closure (Subgroup.subset_normalClosure rfl)
  exact this

private theorem leadingMeasure_one_conj_last_cusp (Λ : KernelMeasureFiltration A) (k : ℕ) (ψ : LocallyConstant (Fin 1 → F) (ZMod (p ^ k))) (q : P) :
    Λ.pr 1 (q * A.c 1 * q⁻¹) k ψ = ψ (A.φ q • 1) := by
  have := (Λ.en (MulAut.conj q).toMonoidHom 1 (A.φ q * ·) ⟨by change Continuous fun x => q * x * q⁻¹; fun_prop,
    fun x => ⟨q * x, map_mul _ _ _, by change q * _ * q⁻¹ = _; group⟩⟩ 1 (A.c 1) (Λ.one ▸ last_cusp_one_mem_kernel A)).2 k ψ
    (ψ.comap ⟨fun t => A.φ q • t, by fun_prop⟩) (fun t => by simp; rfl)
  rw [Λ.pt] at this
  simpa using this

private theorem exists_character_extending_leadingMeasure_one (Λ : KernelMeasureFiltration A) (k : ℕ) (ψ : LocallyConstant (Fin 1 → F) (ZMod (p ^ k))) (o : P → rightInvariantLocallyConstant (ZMod (p ^ k)) W)
    (o1 : IsLocallyConstant o) (o2 : ∀ x y, o (x * y) = o x + rightInvariantTranslationRep A _ W x (o y)) (o3 : ∀ t, (o (A.c 1)).1 t = ψ t⁻¹)
    (U : Subgroup F) (hU : ∀ u ∈ U, ∀ y, (o y).1 (u • 1) = (o y).1 1) :
    ∃ l : U.comap A.φ.toMonoidHom →* Multiplicative (ZMod (p ^ k)), IsLocallyConstant l ∧
      ∀ f : U.comap A.φ.toMonoidHom, f.1 ∈ A.N → (l f).toAdd = Λ.pr 1 f k ψ := by
  have add : ∀ x y, A.φ x ∈ U → (o (x * y)).1 1 = (o x).1 1 + (o y).1 1 := fun x y hx => by
    rw [o2, Submodule.coe_add, Pi.add_apply, rightInvariantTranslationRep_apply, hU _ (inv_mem hx)]
  have lc : IsLocallyConstant fun x => (o x).1 1 := o1.comp fun v => v.1 1
  refine ⟨MonoidHom.mk' (fun f => ofAdd ((o f.1).1 1)) fun a b => congrArg ofAdd (add _ _ a.2),
    lc.comp_continuous continuous_subtype_val, fun f hf => ?_⟩
  have hN : ∀ x ∈ A.N, A.φ x ∈ U := fun x hx => by
    have : A.φ x = 1 := hx
    rw [this]; exact one_mem _
  have pm : ∀ x ∈ A.N, ∀ y ∈ A.N, Λ.pr 1 (x * y) k ψ = Λ.pr 1 x k ψ + Λ.pr 1 y k ψ := fun x hx y hy =>
    Λ.mul 1 k ψ x (Λ.one ▸ hx) y (Λ.one ▸ hy)
  have e1 : (o 1).1 1 = Λ.pr 1 1 k ψ := by
    have h1 := add 1 1 (hN _ (one_mem _))
    have h2 := pm 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h1 h2
    rw [left_eq_add.1 h1, left_eq_add.1 h2]
  let K : Subgroup P :=
    { carrier := {x | x ∈ A.N ∧ (o x).1 1 = Λ.pr 1 x k ψ}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [add _ _ (hN _ ha.1), pm _ ha.1 _ hb.1, ha.2, hb.2]⟩
      one_mem' := ⟨one_mem _, e1⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have h1 := add a a⁻¹ (hN _ ha.1)
        have h2 := pm a ha.1 _ (inv_mem ha.1)
        rw [mul_inv_cancel] at h1 h2
        rw [e1, h2, ha.2] at h1
        exact (add_left_cancel h1).symm⟩ }
  have c1 : A.φ (A.c 1) = 1 := last_cusp_one_mem_kernel A
  have hK : Subgroup.normalClosure {A.c 1} ≤ K := by
    refine (Subgroup.closure_le K).2 fun x hx => ?_
    obtain ⟨_, rfl, hx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨q, rfl⟩ := isConj_iff.1 hx
    refine ⟨(MonoidHom.normal_ker _).conj_mem _ (last_cusp_one_mem_kernel A) q, ?_⟩
    rw [leadingMeasure_one_conj_last_cusp, o2, o2, crossedHom_map_inv₂ (π := MonoidHom.id P) o2, map_neg, rep_apply_rep_apply]
    simp only [Submodule.coe_add, Submodule.coe_neg, Pi.add_apply, Pi.neg_apply, rightInvariantTranslationRep_apply, o3, MonoidHom.id_apply, map_mul A.φ, map_inv A.φ, c1]
    have : ((A.φ q)⁻¹ • (1 : Fin 1 → F))⁻¹ = A.φ q • 1 := by funext i; simp
    rw [this]
    simp
  have hc : IsClosed {x | (o x).1 1 = Λ.pr 1 x k ψ} :=
    ⟨lc.prodMk (Λ.lc 1 k ψ) {z | z.1 = z.2}ᶜ⟩
  have : f.1 ∈ (A.φ.toMonoidHom.ker : Set P) := hf
  rw [A.ker] at this
  exact closure_minimal (fun x hx => (hK hx).2) hc this
end

theorem cuspConjugacy_LX_of_CU : HyperbolicSurfaceCuspLemma → SurfaceGroupPairLemma := by
  intro hC p _ g n P F _ _ _ _ _ _ A Λ k ψ
  have c1 : A.φ (A.T.c (Fin.last n) (ofAdd 1)) = 1 := last_cusp_one_mem_kernel A
  have hl : IsLocallyConstant fun t : Fin 1 → F => ψ t⁻¹ := ψ.2.comp_continuous continuous_inv
  refine ⟨_, ?_, ?_, fun U h => h⟩
  · obtain ⟨S, ha, hb, hc⟩ := quotientRelation_QS_holds p g n P F A
    have := infinite_of_hyperbolic_proPSurfaceGroup hC S A.hyp
    obtain ⟨M, G, hM, hG, ga, gb, gc⟩ := SCa_main zx_holds₂ A.T k _ (rightInvariantTranslationRep A (ZMod (p ^ k)) ⊥) (isOpen_stabiliser_rightInvariantTranslationRep _ _ _)
    let y : (Fin g ⊕ Fin g) ⊕ Fin n → P := Sum.elim (Sum.elim A.T.a A.T.b) fun i => A.T.c i.castSucc (ofAdd 1)
    have hy : ∀ i, y i ∈ G := by
      rintro ((i | i) | i)
      exacts [ga i, gb i, gc i]
    have ey : (fun i => A.φ (y i)) = Sum.elim (Sum.elim S.a S.b) fun i => S.c i (ofAdd 1) := by
      funext i
      rcases i with ((i | i) | i)
      exacts [(ha i).symm, (hb i).symm, (hc i _).symm]
    obtain ⟨ξ, hξ⟩ := measures_SJ_holds p F _ (fun i => A.φ (y i)) 0 k ⟨_, hl.neg⟩ S.pro (by
      rw [ey, Set.Sum.elim_range, Set.Sum.elim_range]
      exact (hC p g n F S A.hyp).2.1)
    obtain ⟨o, o1, o2, o3⟩ := hM _ (sum_mem (t := Finset.univ) fun i _ => hG _ (inv_mem (hy i))
      ⟨ξ i, (ξ i).2, fun u hu t => by rw [Subgroup.mem_bot.1 hu]; exact congrArg _ (mul_one t)⟩)
    have h1 := isLocallyConstant_curry_of_compactSpace (fun (u : F) (x : P) => (o x).1 (u • 1)) (by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      filter_upwards [(o1.comp_continuous continuous_snd).eventually_eq z,
        ((o z.2).2.1.comp_continuous (f := fun w : F × P => w.1 • (1 : Fin 1 → F)) (by fun_prop)).eventually_eq z] with w e e'
      exact (congrArg (fun v => v.1 (w.1 • 1)) e).trans e') {fun x => (o x).1 1}
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h1 (by simp)
    refine ⟨U.toSubgroup, exists_character_extending_leadingMeasure_one A _ Λ k ψ o o1 o2 (fun t => ?_) _ fun u hu x => congrFun (hU hu) x, U.isOpen, inferInstance⟩
    have h2 : - ψ t⁻¹ = _ := hξ t
    rw [FilledCuspSurfaceGroup.c, o3, neg_eq_iff_eq_neg.1 h2, Submodule.coe_neg, Pi.neg_apply, rightInvariantTranslationRep_apply, c1, Submodule.coe_sum, Finset.sum_apply]
    simp [rightInvariantTranslationRep_apply]
  · intro hn U _ _ hU
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let z : rightInvariantLocallyConstant (ZMod (p ^ k)) U := ⟨_, hl, fun u hu t => by
      rw [← hU _ (inv_mem hu) t⁻¹]; exact congrArg ψ (funext fun i => by simp)⟩
    obtain ⟨o, o1, o2, -, -, o3⟩ := zx_holds₂ p g _ P A.T k _ (rightInvariantTranslationRep A (ZMod (p ^ k)) U) 0 0 (Fin.snoc (α := fun _ => rightInvariantLocallyConstant (ZMod (p ^ k)) U)
      (Fin.snoc (α := fun _ => rightInvariantLocallyConstant (ZMod (p ^ k)) U) 0 (- rightInvariantTranslationRep A _ U (A.T.c (Fin.last m).castSucc (ofAdd 1)) z)) z) (isOpen_stabiliser_rightInvariantTranslationRep _ _ _) (by
      intro D _ π o a b c h ha hb hc
      have e2 : o (rel a b fun i : Fin m => c i.castSucc.castSucc) = 0 := by
        rw [rel, h, crossedHom_prod_ofFn h, crossedHom_prod_ofFn h]
        simp [crossedHom_commutator h, (ha _).2, (hb _).2, (hc _).2]
      rw [relator_snoc, relator_snoc, mul_assoc, h, h, e2, (hc _).2, (hc _).2, (hc _).1]
      simp)
    refine exists_character_extending_leadingMeasure_one A _ Λ k ψ o o1 o2 (fun t => ?_) U fun u hu x => ?_
    · rw [FilledCuspSurfaceGroup.c, o3, Fin.snoc_last]
    · rw [← (o x).2.2 u hu 1]; exact congrArg _ (funext fun i => by simp)
end ProPGrothendieck.CuspidalExtension
