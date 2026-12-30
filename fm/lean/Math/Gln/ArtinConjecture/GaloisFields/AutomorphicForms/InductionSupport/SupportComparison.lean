import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.CharacterMultiplicities
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.ArtinMapTransfer
open NumberField IsDedekindDomain DworkFamily.St
open AutomorphicTensorProduct (CF localComponentClass isobaricSupport)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open BaseChangeAndInduction (Chr ov ch)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.l3b

theorem multiset_eq_of_le_of_rank_eq {x : WeilDeligneTheory.Pt} {M S : Multiset (Cl x)} (le : M ≤ S) (hS : ∀ c ∈ S, 0 < dm c)
    (e : BaseChangeAndInduction.rk S = BaseChangeAndInduction.rk M) : S = M := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 le
  rcases Multiset.empty_or_exists_mem D with h | ⟨c, hc⟩
  · simp [h]
  · obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hc
    have := hS c (Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_self c D')))
    rw [BaseChangeAndInduction.rk, BaseChangeAndInduction.rk, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons] at e
    omega

theorem card_le_aux {α β : Type} [Fintype α] [Fintype β] {p p' : α → Prop} {q q' : β → Prop}
    (h : Nat.card {x // p x} ≤ Nat.card {y // q y}) (hp : ∀ x, p' x → p x) (hq : ∀ y, q y → q' y) :
    (Finset.univ.filter p').card ≤ (Finset.univ.filter q').card := by
  rw [Nat.subtype_card (Finset.univ.filter p) (by simp), Nat.subtype_card (Finset.univ.filter q) (by simp)] at h
  refine le_trans (Finset.card_le_card ?_) (h.trans (Finset.card_le_card ?_))
  · intro x hx; simpa using hp x (by simpa using hx)
  · intro x hx; simpa using hq x (by simpa using hx)

theorem core {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hn : 0 < n)
    (p : AutomorphicRepresentationsGL.Cusp k' (Fin 1)) (u : π.Unitary) (u' : p.Unitary)
    (he : ∀ᶠ v in Filter.cofinite, ∏ w ∈ ov h v, Polynomial.expand ℂ (AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf p one_pos} w)) =
      AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} v))
    (v : RamanujanSelberg.Pl k) {ι : Type} [Fintype ι]
    (wv : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; ι ≃ {w : RamanujanSelberg.Pl k' // w.under (𝓞 k) = v})
    (e : ∀ i, LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf (wv i).1))
    (hov : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; ∀ i, (e i).Over)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (P : ∀ i, LocalCorrespondence.WD (LocalCorrespondence.lf (wv i).1) 1)
    (hP : ∀ i, ∃ η : Chr (WeilDeligneTheory.ptV k' (wv i).1), Continuous η ∧ localComponentClass p (wv i).1 = ch η ∧
      ∀ w', sc (P i) w' = η (a _ w'))
    {Vi : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} (hI : LocalCorrespondence.WD.IsInd e P Vi) {U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1} (hU : LocalCorrespondence.WD.IsSum U 0 Vi) :
    ∃ μ : Fin n → Chr (WeilDeligneTheory.ptV k v), (∀ i, Continuous (μ i)) ∧ (∀ i w, sc (U i) w = μ i (a _ w)) ∧
      (∀ i z, ‖(μ i z : ℂ)‖ = 1) ∧ isobaricSupport {AutomorphicTensorProduct.cf π hn} v = (Finset.univ : Finset (Fin n)).val.map fun i => ch (μ i) := by
  choose η hη hc hs using hP
  have hμ : ∀ i, ∃ μ : Chr (WeilDeligneTheory.ptV k v), Continuous μ ∧ ∀ w, sc (U i) w = μ (a _ w) := fun i => by
    obtain ⟨σ, hσ⟩ := hL.2.2.surj _ 1 (U i)
    obtain ⟨μ, hm, -, -, hcc⟩ := one_of σ
    exact ⟨μ, hm, fun w => par_chr hL hσ hcc w⟩
  choose μ hm hsc using hμ
  have hη1 : ∀ i z, ‖(η i z : ℂ)‖ = 1 := fun i => (AutomorphicTensorProduct.hasCentralExponent_char_zero_iff (hη i)).1 (hc i ▸ AutomorphicTensorProduct.cc_unit u' _)
  have hsup : ∀ i, isobaricSupport {AutomorphicTensorProduct.cf p one_pos} (wv i).1 = {ch (η i)} := fun i => by
    rw [isobaricSupport, Multiset.singleton_bind]
    show supp (localComponentClass p _) = _
    rw [hc, (BaseChangeAndInduction.cuspidal_charClass (hη i)).supp]
  have hcount : ∀ i, (isobaricSupport {AutomorphicTensorProduct.cf π hn} v).count (ch (μ i)) =
      (Finset.univ.filter fun j => η j = BaseChangeAndInduction.cN h (wv j).1 (μ i)).card := fun i => by
    rw [cnt (AutomorphicTensorProduct.cf π hn) (AutomorphicTensorProduct.cf p one_pos) u u' he v (μ i) (hm i), Finset.card_filter]
    refine (Finset.sum_bij (fun j _ => (wv j).1) (fun j _ => ?_) (fun j _ j' _ q => wv.injective (Subtype.ext q))
      (fun w hw => ?_) (fun j _ => ?_)).symm
    · rw [AutomorphicTensorProduct.mem_placesOver₅, AutomorphicTensorProduct.placeBelow_eq_iff₃]
      exact congrArg HeightOneSpectrum.asIdeal (wv j).2
    · rw [AutomorphicTensorProduct.mem_placesOver₅, AutomorphicTensorProduct.placeBelow_eq_iff₃] at hw
      exact ⟨wv.symm ⟨w, HeightOneSpectrum.ext hw⟩, Finset.mem_univ _, by rw [Equiv.apply_symm_apply]⟩
    · rw [hsup, Multiset.count_singleton, BaseChangeAndInduction.charClass_injective.eq_iff]
      exact if_congr eq_comm rfl rfl
  have hle : ∀ i, (Finset.univ.filter fun i' => μ i' = μ i).card ≤
      (Finset.univ.filter fun j => η j = BaseChangeAndInduction.cN h (wv j).1 (μ i)).card := fun i => by
    have h1 := recip hI hU fun w => (μ i (a _ w) : ℂ)
    refine card_le_aux h1 (fun i' hi' w => by rw [hsc, hi']) fun j hj => ?_
    refine (comp_norm_iff_artin hL (e j) (hov j) (μ i) (η j)).1 fun w' u hu => ?_
    rw [← hs]; exact hj w' u hu
  refine ⟨μ, hm, hsc, fun i z => ?_, multiset_eq_of_le_of_rank_eq (Multiset.le_iff_count.2 fun c => ?_) ?_ ?_⟩
  · have hpos : 0 < (Finset.univ.filter fun j => η j = BaseChangeAndInduction.cN h (wv j).1 (μ i)).card :=
      lt_of_lt_of_le (Finset.card_pos.2 ⟨i, by simp⟩) (hle i)
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
    have h2 := hη1 j (Units.map ((e j).f : (LocalCorrespondence.lf v).K →* (LocalCorrespondence.lf (wv j).1).K) z)
    rw [(Finset.mem_filter.1 hj).2, norm_embedding_localExtension (e j) (hov j), Units.val_pow_eq_pow_val, norm_pow] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (deg_pos (e j) (hov j)).ne').1 h2
  · by_cases hmem : c ∈ (Finset.univ : Finset (Fin n)).val.map fun i => ch (μ i)
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hmem
      rw [hcount, Multiset.count_map]
      refine le_trans (le_of_eq ?_) (hle i)
      exact congrArg Multiset.card (Multiset.filter_congr fun i' _ => ⟨fun q => (BaseChangeAndInduction.charClass_injective q).symm, fun q => by rw [q]⟩)
    · rw [Multiset.count_eq_zero.2 hmem]; exact Nat.zero_le _
  · intro c hc'
    rw [isobaricSupport, Multiset.singleton_bind] at hc'
    refine (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp ?_ c hc').pos
    rw [(BaseChangeAndInduction.Main.glob k n π v hn).2.2.2.1]; exact hn
  · rw [BaseChangeAndInduction.LocalBaseChange₃.rank_isobaricSupport_eq_rank BaseChangeAndInduction.Main.glob]
    simp [BaseChangeAndInduction.rk, AutomorphicTensorProduct.rank, BaseChangeAndInduction.dim_charClass (hm _), Function.comp_def]

end ArtinGaloisProofs.l3b
