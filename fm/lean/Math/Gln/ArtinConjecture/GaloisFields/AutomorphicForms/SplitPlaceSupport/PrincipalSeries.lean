import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaceSupport.OrbitSum
open NumberField Filter
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.AutomorphicInductionSupport
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction (Chr ov ch IsSplitCompletionIso pull cjI cN cU)
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem isobaricSupport_finset_sum₂ {K : Fld} [NumberField K] {ι : Type} (t : Finset ι) (F : ι → Isob K) (v : AutomorphicTensorProduct.Pl K) :
    isobaricSupport (∑ i ∈ t, F i) v = ∑ i ∈ t, isobaricSupport (F i) v := by
  induction t using Finset.induction_on with
  | empty => simp [isobaricSupport]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [isobaricSupport, Multiset.add_bind]

theorem isobaricSupport_twistOrbit_of_split (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} (sv : SplitIn C.le v) (A : Isob k) :
    isobaricSupport (BaseChangeAndInduction.twistOrbitSum η d A) v = d • isobaricSupport A v := by
  have l1 : BaseChangeAndInduction.lch η v = 1 := (BaseChangeAndInduction.splitIn_iff AutomorphicTensorProduct.places C hd v).1 sv
  rw [BaseChangeAndInduction.twistOrbitSum, isobaricSupport_finset_sum₂]
  have e : ∀ j ∈ Finset.range d, isobaricSupport (twI (η.pow j) A) v = isobaricSupport A v := fun j _ => by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_isobaricTwist, BaseChangeAndInduction.localCharacter_npow, l1, one_pow (M := Chr (ptV k v)) j]
    exact (Multiset.map_congr rfl fun a _ => BaseChangeAndInduction.tw_one a).trans (Multiset.map_id _)
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range]

theorem split_of (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v)
    (hne : ov C.le v ≠ {w}) : SplitIn C.le v := by
  by_contra hns
  obtain ⟨w0, h0⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 hns
  have hm : w ∈ ov C.le v := BaseChangeAndInduction.mem_placesOver₆.2 hw
  rw [h0, Finset.mem_singleton] at hm
  rw [hm] at hne
  exact hne h0

theorem key (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v)
    (sv : SplitIn C.le v) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A')
    (μ : Chr (ptV k v)) (hμ : Continuous μ) :
    (isobaricSupport A v).count (ch μ) = (isobaricSupport A' w).count (ch (cN C.le w μ)) := by
  obtain ⟨hcj, -, -, -, hwai⟩ := (BaseChangeAndInduction.Main.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').1 hW
  have uO : AutomorphicTensorProduct.Unit (BaseChangeAndInduction.twistOrbitSum η d A) := BaseChangeAndInduction.LocalBaseChange₃.unitary_twistOrbit₂ BaseChangeAndInduction.Main.glob (BaseChangeAndInduction.LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero) d uA
  have h1 := count_character_isobaricSupport uO uA' (eulerPoly_of_weakAutomorphicInduction hwai) v μ hμ
  have h2 := orbit_sum C hd sv (fun y => (isobaricSupport A' y).count (ch (cN C.le y μ)))
    (fun y hy => inv_step C hcj (BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd (BaseChangeAndInduction.mem_placesOver₆.1 hy) sv)
      (BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd (BaseChangeAndInduction.mem_placesOver₆.1 (BaseChangeAndInduction.below_mem_placesOver C hy)) sv) μ) (BaseChangeAndInduction.mem_placesOver₆.2 hw)
  rw [isobaricSupport_twistOrbit_of_split C hd sv, Multiset.count_nsmul, h2] at h1
  exact Nat.eq_of_mul_eq_mul_left hd.pos h1

theorem multiset_eq_of_le_of_rank_eq₂ {x : WeilDeligneTheory.Pt} {M S : Multiset (Cl x)} (le : M ≤ S) (hS : ∀ c ∈ S, 0 < dm c)
    (e : BaseChangeAndInduction.rk S = BaseChangeAndInduction.rk M) : S = M := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 le
  rcases Multiset.empty_or_exists_mem D with h | ⟨c, hc⟩
  · simp [h]
  · obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hc
    have := hS c (Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_self c D')))
    rw [BaseChangeAndInduction.rk, BaseChangeAndInduction.rk, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons] at e
    omega

theorem rk_ones {x : WeilDeligneTheory.Pt} {M : Multiset (Cl x)} (h : ∀ a ∈ M, dm a = 1) : BaseChangeAndInduction.rk M = M.card := by
  rw [BaseChangeAndInduction.rk, Multiset.map_congr rfl h, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]

theorem injective_ch_cN {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) : Function.Injective fun χ : Chr (ptV k v) => ch (cN h w χ) := by
  intro χ χ' hq
  have h1 : cN h w χ = cN h w χ' := BaseChangeAndInduction.charClass_injective hq
  rw [BaseChangeAndInduction.CompositumBaseChange.cN_eq_cU_symm_of_split hs, BaseChangeAndInduction.CompositumBaseChange.cN_eq_cU_symm_of_split hs] at h1
  refine MonoidHom.ext fun b => ?_
  have := DFunLike.congr_fun h1 (Units.map e.toRingHom.toMonoidHom b)
  simp only [BaseChangeAndInduction.cU, MonoidHom.comp_apply] at this
  convert this using 2 <;> (apply Units.ext; simp)

theorem clause1 (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v)
    (sv : SplitIn C.le v) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A')
    (hPS : BaseChangeAndInduction.PS (isobaricSupport A v)) : BaseChangeAndInduction.IsLocalCharacterBaseChange C.le (isobaricSupport A v) (isobaricSupport A' w) := by
  obtain ⟨e, he⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hw sv
  obtain ⟨X, hX, hSX⟩ : ∃ X : Multiset (Chr (ptV k v)), (∀ χ ∈ X, Continuous χ) ∧ isobaricSupport A v = X.map ch := by
    choose f hf using fun a (ha : a ∈ isobaricSupport A v) => BaseChangeAndInduction.exists_charClass_of_dim_eq_one (hPS a ha)
    refine ⟨(isobaricSupport A v).attach.map fun a => f a.1 a.2, fun χ hχ => ?_, ?_⟩
    · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hχ; exact (hf a.1 a.2).1
    · rw [Multiset.map_map]
      conv_lhs => rw [← Multiset.attach_map_val (isobaricSupport A v)]
      exact Multiset.map_congr rfl fun a _ => (hf a.1 a.2).2.symm
  refine ⟨X, hX, hSX, multiset_eq_of_le_of_rank_eq₂ (Multiset.le_iff_count.2 fun c => ?_)
    (fun c hc => (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global BaseChangeAndInduction.Main.glob A' w c hc).pos) ?_⟩
  · by_cases hc : c ∈ X.map fun χ => ch (cN C.le w χ)
    · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hc
      rw [Multiset.count_map_eq_count' _ _ (injective_ch_cN he), ← key C hd hw sv uA uA' hW χ (hX χ hχ), hSX,
        Multiset.count_map_eq_count' _ _ BaseChangeAndInduction.charClass_injective]
    · rw [Multiset.count_eq_zero.2 hc]; exact Nat.zero_le _
  · have o1 : ∀ a ∈ isobaricSupport A v, dm a = 1 := hPS
    have r1 : BaseChangeAndInduction.rk (X.map fun χ => ch (cN C.le w χ)) = X.card := by
      rw [rk_ones (fun a ha => by
        obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 ha; exact BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.continuous_compNorm hw (hX χ hχ))), Multiset.card_map]
    rw [r1, BaseChangeAndInduction.LocalBaseChange₃.rank_isobaricSupport_eq_rank BaseChangeAndInduction.Main.glob, BaseChangeAndInduction.rank_eq_of_weakBaseChange BaseChangeAndInduction.Main.glob hW, ← BaseChangeAndInduction.LocalBaseChange₃.rank_isobaricSupport_eq_rank BaseChangeAndInduction.Main.glob A v, rk_ones o1, hSX,
      Multiset.card_map]

theorem clause2 (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v)
    (sv : SplitIn C.le v) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A')
    (hyp : ∀ a ∈ isobaricSupport A' w, ∃ χ : Chr (ptV k v), Continuous χ ∧ a = ch (cN C.le w χ)) : BaseChangeAndInduction.PS (isobaricSupport A v) := by
  obtain ⟨e, he⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hw sv
  obtain ⟨X, hX, hTX⟩ : ∃ X : Multiset (Chr (ptV k v)), (∀ χ ∈ X, Continuous χ) ∧
      isobaricSupport A' w = X.map fun χ => ch (cN C.le w χ) := by
    choose f hf using hyp
    refine ⟨(isobaricSupport A' w).attach.map fun a => f a.1 a.2, fun χ hχ => ?_, ?_⟩
    · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hχ; exact (hf a.1 a.2).1
    · rw [Multiset.map_map]
      conv_lhs => rw [← Multiset.attach_map_val (isobaricSupport A' w)]
      exact Multiset.map_congr rfl fun a _ => (hf a.1 a.2).2
  have hS : isobaricSupport A v = X.map ch := by
    refine multiset_eq_of_le_of_rank_eq₂ (Multiset.le_iff_count.2 fun c => ?_) (fun c hc => (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global BaseChangeAndInduction.Main.glob A v c hc).pos) ?_
    · by_cases hc : c ∈ X.map ch
      · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hc
        rw [Multiset.count_map_eq_count' _ _ BaseChangeAndInduction.charClass_injective, key C hd hw sv uA uA' hW χ (hX χ hχ), hTX,
          Multiset.count_map_eq_count' _ _ (injective_ch_cN he)]
      · rw [Multiset.count_eq_zero.2 hc]; exact Nat.zero_le _
    · have o2 : ∀ a ∈ isobaricSupport A' w, dm a = 1 := fun a ha => by
        rw [hTX] at ha
        obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 ha; exact BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.continuous_compNorm hw (hX χ hχ))
      have r2 : BaseChangeAndInduction.rk (X.map ch) = X.card := by
        rw [rk_ones (fun a ha => by obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 ha; exact BaseChangeAndInduction.dim_charClass (hX χ hχ)),
          Multiset.card_map]
      rw [r2, BaseChangeAndInduction.LocalBaseChange₃.rank_isobaricSupport_eq_rank BaseChangeAndInduction.Main.glob, ← BaseChangeAndInduction.rank_eq_of_weakBaseChange BaseChangeAndInduction.Main.glob hW, ← BaseChangeAndInduction.LocalBaseChange₃.rank_isobaricSupport_eq_rank BaseChangeAndInduction.Main.glob A' w, rk_ones o2,
        hTX, Multiset.card_map]
  intro a ha
  rw [hS] at ha
  obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 ha
  exact BaseChangeAndInduction.dim_charClass (hX χ hχ)

end ArtinGaloisProofs.AutomorphicInductionSupport
end
