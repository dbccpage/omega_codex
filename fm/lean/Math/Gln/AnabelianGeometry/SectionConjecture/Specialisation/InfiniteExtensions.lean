import Gln.AnabelianGeometry.SectionConjecture.Specialisation.ValuationRingsInTowers

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.ValuationRingExtensionInTowers
open Module

section limit
variable {κ F F' L L' : Type} [Field κ] [Field F] [Field F'] [Field L] [Field L'] [Algebra κ F'] [Algebra F L] [Algebra F' L']
  (R : Red F F') (η : ValuationSubring F) (x : ValuationSubring F')

variable (κ) in
def Concl (M : Type) [Field M] [Algebra F M] : Prop :=
  ∃ (M' : Type) (_ : Field M') (_ : Algebra F' M') (S : Red M M') (e : _),
    Lifts R M M' S e ∧ UnramifiedOff κ M' {x} ∧ Subgroup.map e.toMonoidHom '' cusps {η} = cusps {x}

variable (T : Red L L') (e : (L ≃ₐ[F] L) →* (L' ≃ₐ[F'] L'))

def From (M : IntermediateField F L) (y : L') : Prop := ∃ a ∈ M, T.Sends a y

variable (κ) in
structure Level (M : IntermediateField F L) : Prop where
  sep (y) : From T M y → IsSeparable F' y ∧ ((minpoly F' y).map (algebraMap F' L')).Splits
  inj (σ) : (∀ y, From T M y → e σ y = y) → σ ∈ M.fixingSubgroup
  surj (τ : L' ≃ₐ[F'] L') : ∃ σ, ∀ y, From T M y → e σ y = τ y
  unr (w : ValuationSubring L') : IsPlace κ (w.comap (algebraMap F' L')) → w.comap (algebraMap F' L') ≠ x →
    ∀ τ ∈ stab F' w, ∀ y, From T M y → τ y = y
  cusp : Normal F' L' → Function.Surjective e → ∀ (c : ValuationSubring L) (c' : ValuationSubring L'),
    c.comap (algebraMap F L) = η → c'.comap (algebraMap F' L') = x →
    ∃ g, stab F c ⊔ M.fixingSubgroup = (stab F' (c'.comap (e g : L' →+* L'))).comap e ⊔ M.fixingSubgroup

variable {R η x T e}

theorem level (hc : Conj) [Normal F L] (hR : Function.Surjective R.r) (hab : T.Over R (algebraMap F L) (algebraMap F' L'))
    (he : ∀ σ a y, T.Sends a y → T.Sends (σ a) (e σ y)) (M : IntermediateField F L) [Normal F M] (h : Concl κ R η x M) :
    Level κ η x T e M := by
  obtain ⟨M', _, _, S, f, hL, hun, hcu⟩ := h
  obtain ⟨j, hj⟩ := exists_over S T (algebraMap M L) hL.onto (hL.unique _ (by rw [comap_tower, hab.1]))
  let _ : Algebra M' L' := j.toAlgebra
  replace hj : T.Over S (algebraMap M L) (algebraMap M' L') := hj
  have : IsScalarTower F' M' L' := IsScalarTower.of_algebraMap_eq fun b => by
    obtain ⟨a, ha⟩ := exists_sends hR b
    exact sends_unique (hab.2 a b ha) (hj.2 _ _ (hL.above.2 a b ha))
  have := hL.galois
  have hfrom : ∀ y, From T M y ↔ ∃ z, algebraMap M' L' z = y := fun y => by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hy⟩
      have h1 : (⟨a, ha⟩ : M) ∈ S.W := hj.1.le hy.1
      exact ⟨_, sends_unique (hj.2 _ _ ⟨h1, rfl⟩) hy⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨a, ha⟩ := exists_sends hL.onto z
      exact ⟨a.1, a.2, hj.2 _ _ ha⟩
  have hcomm : ∀ σ, AlgEquiv.restrictNormalHom M' (e σ) = f (AlgEquiv.restrictNormalHom M σ) := fun σ =>
    AlgEquiv.ext fun z => (algebraMap M' L').injective (by
      obtain ⟨a, ha⟩ := exists_sends hL.onto z
      have h1 := hj.2 _ _ (hL.act (AlgEquiv.restrictNormalHom M σ) _ _ ha)
      rw [res_apply] at h1 ⊢
      exact sends_unique (he σ _ _ (hj.2 _ _ ha)) h1)
  have hlift : ∀ τ : M' ≃ₐ[F'] M', ∃ σ, AlgEquiv.restrictNormalHom M' (e σ) = τ := fun τ => by
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective L (f.symm τ)
    exact ⟨σ, by rw [hcomm, hσ, f.apply_symm_apply]⟩
  refine ⟨fun y hy => ?_, fun σ hσ => ?_, fun τ => ?_, fun w h1 h2 τ hτ y hy => ?_, fun _ hs c c' h1 h2 => ?_⟩
  · obtain ⟨z, rfl⟩ := (hfrom y).1 hy
    unfold IsSeparable
    rw [minpoly.algebraMap_eq (algebraMap M' L').injective]
    refine ⟨Algebra.IsSeparable.isSeparable F' z, ?_⟩
    rw [IsScalarTower.algebraMap_eq F' M' L', ← Polynomial.map_map]
    exact (Normal.splits inferInstance z).map _
  · rw [← M.restrictNormalHom_ker, MonoidHom.mem_ker, ← f.map_eq_one_iff, ← hcomm]
    exact AlgEquiv.ext fun z => (algebraMap M' L').injective ((res_apply _ _).trans (hσ _ ((hfrom _).2 ⟨z, rfl⟩)))
  · obtain ⟨σ, hσ⟩ := hlift (AlgEquiv.restrictNormalHom M' τ)
    refine ⟨σ, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := (hfrom y).1 hy
    rw [← res_apply, hσ, res_apply]
  · obtain ⟨z, rfl⟩ := (hfrom y).1 hy
    have h3 := res_mem_stab (M := M') hτ
    rw [hun _ (by rwa [comap_tower]) (by rwa [comap_tower]), Subgroup.mem_bot] at h3
    rw [← res_apply, h3, AlgEquiv.one_apply]
  · obtain ⟨d, hd, hd'⟩ := hcu.le ⟨_, ⟨c.comap (algebraMap M L), by rwa [comap_tower], rfl⟩, rfl⟩
    obtain ⟨τ, hτ⟩ := hc F' M' d (c'.comap (algebraMap M' L')) (by rw [comap_tower, h2]; exact hd)
    obtain ⟨g, rfl⟩ := hlift τ
    have h3 : (c'.comap (e g : L' →+* L')).comap (algebraMap M' L') = d := by
      ext z
      rw [← hτ, ValuationSubring.mem_comap (f := algebraMap M' L') (A := c'), res_apply]
      rfl
    refine ⟨g, ?_⟩
    rw [← M.restrictNormalHom_ker, ← Subgroup.comap_map_eq, ← Subgroup.comap_map_eq]
    congr 1
    apply Subgroup.map_injective (f := f.toMonoidHom) f.injective
    have h4 : f.toMonoidHom.comp (AlgEquiv.restrictNormalHom M) = (AlgEquiv.restrictNormalHom M').comp e :=
      MonoidHom.ext fun σ => (hcomm σ).symm
    rw [map_stab hc, hd', Subgroup.map_map, h4, ← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective hs, map_stab hc, h3]

theorem exists_mem [IsGalois F L] (a : L) : ∃ M : FiniteGaloisIntermediateField F L, a ∈ M.1 :=
  ⟨.adjoin F {a}, FiniteGaloisIntermediateField.subset_adjoin F {a} rfl⟩

theorem concl (hc : Conj) [IsGalois F L] (hR : Function.Surjective R.r)
    (h : ∀ M : FiniteGaloisIntermediateField F L, Concl κ R η x M.1) : Concl κ R η x L := by
  obtain ⟨W, hW⟩ := exists_comap (algebraMap F L) R.W
  have hu : ∀ W' : ValuationSubring L, W'.comap (algebraMap F L) = R.W → W' = W := fun W' hW' => by
    ext a
    obtain ⟨M, hM⟩ := exists_mem (F := F) a
    obtain ⟨M', _, _, S, f, hL, -⟩ := h M
    have h1 := (hL.unique (W'.comap (algebraMap M.1 L)) (by rwa [comap_tower])).trans
      (hL.unique (W.comap (algebraMap M.1 L)) (by rwa [comap_tower])).symm
    exact SetLike.ext_iff.1 h1 ⟨a, hM⟩
  obtain ⟨L', _, T, rfl, hT⟩ : ∃ (L' : Type) (_ : Field L') (T : Red L L'), T.W = W ∧ Function.Surjective T.r :=
    ⟨_, _, resRed W, rfl, IsLocalRing.residue_surjective⟩
  obtain ⟨j, hj⟩ := exists_over R T _ hR hW
  let _ : Algebra F' L' := j.toAlgebra
  replace hj : T.Over R (algebraMap F L) (algebraMap F' L') := hj
  obtain ⟨e, he⟩ := exists_act R T hR hT hj hu
  have lv : ∀ M : FiniteGaloisIntermediateField F L, Level κ η x T e M.1 := fun M => level hc hR hj he M.1 (h M)
  have hfrom : ∀ y, ∃ M : FiniteGaloisIntermediateField F L, From T M.1 y := fun y => by
    obtain ⟨a, ha⟩ := exists_sends hT y
    obtain ⟨M, hM⟩ := exists_mem (F := F) a
    exact ⟨M, a, hM, ha⟩
  have hfix : ∀ (M : IntermediateField F L) y, From T M y → ∀ u ∈ M.fixingSubgroup, e u y = y := by
    rintro M y ⟨a, ha, hy⟩ u hu
    have h1 := he u a y hy
    rw [(M.mem_fixingSubgroup_iff u).1 hu a ha] at h1
    exact sends_unique h1 hy
  have hsep : Algebra.IsSeparable F' L' := ⟨fun y => (hfrom y).elim fun M hM => ((lv M).sep y hM).1⟩
  have hnor : Normal F' L' := normal_iff.2 fun y => (hfrom y).elim fun M hM =>
    ⟨((lv M).sep y hM).1.isIntegral, ((lv M).sep y hM).2⟩
  have hgal : IsGalois F' L' := {}
  have : Nonempty (FiniteGaloisIntermediateField F L) := ⟨⊥⟩
  have hopen : ∀ M : FiniteGaloisIntermediateField F L, IsOpen (M.1.fixingSubgroup : Set (L ≃ₐ[F] L)) := fun M =>
    M.1.fixingSubgroup_isOpen
  have hinj : Function.Injective e := (injective_iff_map_eq_one e).2 fun σ hσ => AlgEquiv.ext fun a => by
    obtain ⟨M, hM⟩ := exists_mem (F := F) a
    exact (M.1.mem_fixingSubgroup_iff σ).1 ((lv M).inj σ fun y _ => by rw [hσ]; rfl) a hM
  have hsurj : Function.Surjective e := fun τ => by
    obtain ⟨σ, hσ⟩ := compact_all _ hopen (fun M σ => ∀ y, From T M.1 y → e σ y = τ y)
      (fun M g u hu hg y hy => by rw [map_mul, AlgEquiv.mul_apply, hfix _ y hy u hu, hg y hy])
      (fun M N => ⟨M ⊔ N, fun g hg =>
        ⟨fun y ⟨a, ha, hy⟩ => hg y ⟨a, (le_sup_left : M.1 ≤ M.1 ⊔ N.1) ha, hy⟩,
          fun y ⟨a, ha, hy⟩ => hg y ⟨a, (le_sup_right : N.1 ≤ M.1 ⊔ N.1) ha, hy⟩⟩⟩)
      fun M => (lv M).surj τ
    exact ⟨σ, AlgEquiv.ext fun y => (hfrom y).elim fun M hM => hσ M y hM⟩
  have hcont : Continuous e := by
    refine continuous_of_continuousAt_one e fun s hs => ?_
    rw [map_one] at hs
    obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
    let b := Module.finBasis F' N
    choose M hM using hfrom
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (Filter.iInter_mem.2 fun i => (hopen (M (b i).1)).mem_nhds (one_mem _)) fun σ hσ => hs ?_
    refine (N.mem_fixingSubgroup_iff _).2 fun y hy => ?_
    have h1 : (e σ).toLinearMap.comp N.val.toLinearMap = N.val.toLinearMap :=
      b.ext fun i => hfix _ _ (hM _) σ (Set.mem_iInter.1 hσ i)
    exact LinearMap.congr_fun h1 ⟨y, hy⟩
  have := krullTopology_t2 (K := F') (L := L')
  let E := MulEquiv.ofBijective e ⟨hinj, hsurj⟩
  have hE : E.toMonoidHom = e := rfl
  have hB : ∀ (c' : ValuationSubring L') g σ, σ ∈ (stab F' (c'.comap (e g : L' →+* L'))).comap e ↔
      g * σ * g⁻¹ ∈ (stab F' c').comap e := fun c' g σ => by
    simp only [Subgroup.mem_comap, mem_stab_comap, map_mul, map_inv]
  have key : ∀ (c : ValuationSubring L) (c' : ValuationSubring L'), c.comap (algebraMap F L) = η →
      c'.comap (algebraMap F' L') = x → ∃ g, stab F c = (stab F' (c'.comap (e g : L' →+* L'))).comap e := fun c c' h1 h2 => by
    have hmono : ∀ (A B : Subgroup (L ≃ₐ[F] L)) (M N : IntermediateField F L), M ≤ N →
        A ⊔ N.fixingSubgroup = B ⊔ N.fixingSubgroup → A ⊔ M.fixingSubgroup = B ⊔ M.fixingSubgroup := fun A B M N hle hAB => by
      rw [← sup_eq_right.2 (IntermediateField.fixingSubgroup_antitone hle), ← sup_assoc, hAB, sup_assoc]
    obtain ⟨g, hg⟩ := compact_all _ hopen (fun M g => stab F c ⊔ M.1.fixingSubgroup =
        (stab F' (c'.comap (e g : L' →+* L'))).comap e ⊔ M.1.fixingSubgroup)
      (fun M g u hu hg => hg.trans (conj_sup _ _ (hB c') _ g u hu).symm)
      (fun M N => ⟨M ⊔ N, fun g hg => ⟨hmono _ _ _ _ (le_sup_left : M.1 ≤ M.1 ⊔ N.1) hg,
        hmono _ _ _ _ (le_sup_right : N.1 ≤ M.1 ⊔ N.1) hg⟩⟩)
      fun M => (lv M).cusp hnor hsurj c c' h1 h2
    have hn : ∀ M : FiniteGaloisIntermediateField F L, M.1.fixingSubgroup.Normal := fun M => by
      rw [← M.1.restrictNormalHom_ker]; infer_instance
    refine ⟨g, le_antisymm (fun σ hσ => ?_) fun σ hσ => ?_⟩
    · exact mem_stab_of_sup e _ _ hn (fun y => (hfrom y).imp fun M hM => hfix _ y hM) fun M => (hg M).le (Subgroup.mem_sup_left hσ)
    · exact mem_stab_of_sup (.id _) c _ hn
        (fun a => (exists_mem a).imp fun M hM u hu => (M.1.mem_fixingSubgroup_iff u).1 hu a hM)
        fun M => (hg M).ge (Subgroup.mem_sup_left hσ)
  refine ⟨L', _, _, T, E, ⟨hT, hj, hu, hgal, he, hcont, (Continuous.homeoOfEquivCompactToT2 (f := E.toEquiv) hcont).symm.continuous⟩,
    fun w h1 h2 => eq_bot_iff.2 fun τ hτ => AlgEquiv.ext fun y => (hfrom y).elim fun M hM => (lv M).unr w h1 h2 τ hτ y hM, ?_⟩
  rw [hE]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨c, h1, rfl⟩, rfl⟩
    obtain ⟨c', h2⟩ := exists_comap (algebraMap F' L') x
    obtain ⟨g, hg⟩ := key c c' h1 h2
    exact ⟨_, (comap_equiv c' (e g)).trans h2, by rw [hg, Subgroup.map_comap_eq_self_of_surjective hsurj]⟩
  · rintro _ ⟨c', h2, rfl⟩
    obtain ⟨c, h1⟩ := exists_comap (algebraMap F L) η
    obtain ⟨g, hg⟩ := key c c' h1 h2
    refine ⟨_, ⟨_, (comap_equiv c g⁻¹).trans h1, rfl⟩, ?_⟩
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj (stab F' c')]
    congr 1
    ext σ
    rw [mem_stab_comap, hg, hB]
    simp [mul_assoc]
end limit

end SectionsAndComplements.FunctionField₂.ValuationRingExtensionInTowers

namespace SectionsAndComplements.FunctionField₂

theorem specialisation_infinite_of_finite (hB : Basics) (h : R2) : R3 := by
  intro Ω κ F F' L _ _ _ _ _ _ _ _ _ _ _ _ ρ R t t' η x _ h1 h2 h3 h4 h5 h6
  refine ValuationRingExtensionInTowers.concl hB.conj h2.onto fun M => h Ω κ F F' M.1 ρ R t t' η x M.finiteDimensional h1 h2 h3 h4 (fun N _ => ?_)
    (ValuationRingExtensionInTowers.unramifiedOff_tower hB.conj h6)
  have E := (N.equivMap M.1.val).toLinearEquiv
  rw [E.finrank_eq]
  exact h5 _ E.finiteDimensional

end SectionsAndComplements.FunctionField₂
