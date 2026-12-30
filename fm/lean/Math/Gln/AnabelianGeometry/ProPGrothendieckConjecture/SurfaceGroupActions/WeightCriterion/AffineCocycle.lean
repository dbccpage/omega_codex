import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.AffineMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ConjugationCosetSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_padicComplex_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem continuous_zC : Continuous (zC p) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val

theorem norm_sub_one_lt_one_of_pow_prime_pow {z : ℂ_[p]} {m : ℕ} (hz : z ^ p ^ m = 1) : ‖z - 1‖ < 1 := by
  have hp : p.Prime := Fact.out
  have hm : p ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
  let B : Subring ℂ_[p] :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun ha hb => by simpa using norm_mul_le_mul_of_le_of_le ha hb
      one_mem' := by simp
      add_mem' := fun ha hb => ultrametric_norm_add_le_of_le_of_le ha hb
      zero_mem' := by simp
      neg_mem' := fun ha => by simpa using ha }
  have h1 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 (by rw [← norm_pow, hz, norm_one])
  have h2 : ‖z - 1‖ ≤ 1 := ultrametric_norm_sub_le_of_le_of_le h1.le (by simp)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (⟨z - 1, h2⟩ : B) 1 m
  have h3 := congrArg Subtype.val hr
  push_cast at h3
  rw [sub_add_cancel, hz] at h3
  have h4 : (z - 1) ^ p ^ m = -(p * ((z - 1) * r)) := by linear_combination -h3
  have h5 : ‖z - 1‖ ^ p ^ m < 1 := by
    rw [← norm_pow, h4, norm_neg]
    exact (norm_mul_le_mul_of_le_of_le le_rfl (norm_mul_le_mul_of_le_of_le h2 r.2)).trans_lt (by simpa using norm_p_padicComplex_lt_one)
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hm).1 h5

section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem exists_affineHom_of_zc {ψ c : Q → ℂ_[p]} (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : ∃ F : O →* kzG ℂ_[p], ∀ a, (F a).u = ψ a ∧ (F a).c = c a := by
  obtain ⟨-, -, h1, h2⟩ := H
  refine ⟨MonoidHom.mk' (fun a => ⟨⟨ψ a, ψ (a : Q)⁻¹, ?_, ?_⟩, c a⟩) fun a b => ?_, fun a => ⟨rfl, rfl⟩⟩
  · rw [← (h2 _ a.2 _ (inv_mem a.2)).1, mul_inv_cancel, h1]
  · rw [← (h2 _ (inv_mem a.2) _ a.2).1, inv_mul_cancel, h1]
  · exact kzG.ext (Units.ext (h2 _ a.2 _ b.2).1) (h2 _ a.2 _ b.2).2

theorem eqOn_of_zc_of_eq_on_generators {I : Type} {z : I → O} (hD : Dense (Subgroup.closure (Set.range z) : Set O)) {ψ c ψ' c' : Q → ℂ_[p]}
    (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (H' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c') (e : ∀ i, ψ (z i) = ψ' (z i) ∧ c (z i) = c' (z i)) :
    Set.EqOn ψ ψ' O ∧ Set.EqOn c c' O := by
  obtain ⟨F, hF⟩ := exists_affineHom_of_zc H
  obtain ⟨F', hF'⟩ := exists_affineHom_of_zc H'
  have k : Set.EqOn F F' (Subgroup.closure (Set.range z) : Set O) := MonoidHom.eqOn_closure (by
    rintro _ ⟨i, rfl⟩
    exact kzG.ext (Units.ext (by rw [(hF _).1, (hF' _).1, (e i).1])) (by rw [(hF _).2, (hF' _).2, (e i).2]))
  have g : ∀ f f' : Q → ℂ_[p], ContinuousOn f O → ContinuousOn f' O →
      (∀ a : O, F a = F' a → f a = f' a) → Set.EqOn f f' O := fun f f' hf hf' hh a ha =>
    congrFun (Continuous.ext_on hD (f := fun a : O => f a) (g := fun a : O => f' a) hf.restrict hf'.restrict fun a ha => hh a (k ha)) ⟨a, ha⟩
  exact ⟨g _ _ H.1 H'.1 fun a ha => by rw [← (hF _).1, ← (hF' _).1, ha],
    g _ _ H.2.1 H'.2.1 fun a ha => by rw [← (hF _).2, ← (hF' _).2, ha]⟩

theorem zc_of_extends_cocycle (ψ c : O → ℂ_[p]) (h1 : Continuous ψ) (h2 : Continuous c) (h3 : ψ 1 = 1)
    (h4 : ∀ a b, ψ (a * b) = ψ a * ψ b ∧ c (a * b) = c a + ψ a * c b) (ψ' c' : Q → ℂ_[p]) (e : ∀ a : O, ψ' a = ψ a ∧ c' a = c a) :
    NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c' := by
  refine ⟨continuousOn_iff_continuous_restrict.2 (h1.congr fun a => (e a).1.symm),
    continuousOn_iff_continuous_restrict.2 (h2.congr fun a => (e a).2.symm), (e 1).1.trans h3, fun a ha b hb => ?_⟩
  have := h4 ⟨a, ha⟩ ⟨b, hb⟩
  rwa [← (e _).1, ← (e _).1, ← (e _).1, ← (e _).2, ← (e _).2, ← (e _).2] at this

theorem surfSys_iff_sf {h : ℕ} (a b : Fin h → O) : SurfSys p O h a b ↔ IsProPSurfaceGroup p a b := by
  simp only [SurfSys, IsProPSurfaceGroup, rel, funext_iff, Function.comp_apply]
end

theorem rel_c_eq_sy {R : Type} [CommRing R] {h : ℕ} (g : Ix h → kzG R) (d w : Ix h → R) (hu : ∀ i, (g i).u = d i + 1) (hc : ∀ i, (g i).c = w i) :
    (rel (g ∘ .inl) (g ∘ .inr)).c = sy d w := by
  have : rel (g ∘ .inl) (g ∘ .inr) = affineTranslationHom (.ofAdd (sy d w)) := by
    rw [sy, ofAdd_sum, ← Fin.prod_ofFn, map_list_prod, List.map_ofFn, rel]
    congr 2
    funext i
    rw [affineMap_commutator]
    simp [affineTranslationHom, hu, hc]
  rw [this]; rfl

theorem exists_index_eq_prime_pow_of_isOpen (Y : ClosedProPSurfaceGroup p) (O : Subgroup Y.Q) (hO : IsOpen (O : Set Y.Q)) (U : OpenSubgroup O) : ∃ e, U.toSubgroup.index = p ^ e := by
  obtain ⟨e, he⟩ := Y.pro ⟨U.toSubgroup.map O.subtype, hO.isOpenMap_subtype_val _ U.isOpen⟩
  have : U.toSubgroup.index ∣ p ^ e := by
    rw [← he]; exact Subgroup.dvd_index_map _ (by simp)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 this
  exact ⟨k, hk⟩

theorem systemsCocyclesSecondHomology_holds : SystemsCocyclesSecondHomology := by
  classical
  intro p _ Y O
  have hP : ProP p Y.Q := fun N hN _ => Y.pro ⟨N, hN⟩
  have hG := ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p hP _ _ (isProPSurfaceGroup_surfaceSystem_top Y.sf) O
  refine ⟨fun hO => ?_, ?_⟩
  · obtain ⟨h, a, b, hS, -⟩ := hG hO
    exact ⟨h, fun i => (Sum.elim a b i : O), hO, Sum.elim a b, fun _ => rfl, (surfSys_iff_sf a b).1 hS⟩
  rintro h x ⟨hO, z, hx, hz⟩
  obtain rfl : x = fun i => (z i : Y.Q) := funext hx
  haveI : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO).isCompact
  have hp := exists_index_eq_prime_pow_of_isOpen Y O hO
  have hD := dense_closure_of_isProPSurfaceGroup z hp hz
  refine ⟨?_, fun ζ m hζ w => ⟨fun hs => ?_, ?_⟩, fun ψ c ψ' c' H H' e => ⟨?_, fun e' => ?_⟩, fun u hu => ?_⟩
  · obtain ⟨h', a, b, hS, he⟩ := hG hO
    have := (ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p O hO a b hS).symm.trans (ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p O hO _ _ ((surfSys_iff_sf _ _).2 hz))
    have hg : 2 ≤ Y.g := Y.sf.1
    have e : O.index * (Y.g - 1) = O.index * Y.g - O.index := Nat.mul_sub_one _ _
    have h3 : O.index ≤ O.index * Y.g := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hd : ‖ζ - 1‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => norm_sub_one_lt_one_of_pow_prime_pow (hζ i)
    obtain ⟨-, ψ, c, h1, h2, h3, h4, h5⟩ := cocyclesWithGivenValues_holds p h O ℂ_[p] z _ w hp hz (by simp) norm_p_padicComplex_lt_one hd hs
    have h6 : ψ 1 = 1 := by
      have h0 : ψ 1 ≠ 0 := fun e => by simpa [e] using (h5 1).1.trans_lt hd
      have := ((h5 1).2.2 1).1
      rw [mul_one] at this
      exact (mul_eq_left₀ h0).1 this.symm
    refine ⟨fun a => if ha : a ∈ O then ψ ⟨a, ha⟩ else 0, fun a => if ha : a ∈ O then c ⟨a, ha⟩ else 0,
      zc_of_extends_cocycle ψ c h1 h2 h6 (fun a => (h5 a).2.2) _ _ fun a => ⟨dif_pos a.2, dif_pos a.2⟩, funext fun i => ?_, funext fun i => ?_⟩
    · simpa using congrFun h3 i
    · simpa using congrFun h4 i
  · rintro ⟨ψ, c, H, rfl, rfl⟩
    obtain ⟨F, hF⟩ := exists_affineHom_of_zc H
    refine (rel_c_eq_sy (F ∘ z) _ _ (fun i => by simp [hF]) (fun i => (hF _).2)).symm.trans ?_
    have := map_surface_relator₃ F (z ∘ .inl) (z ∘ .inr)
    rw [hz.2.1, map_one] at this
    exact congrArg kzG.c this.symm
  · exact (eqOn_of_zc_of_eq_on_generators hD (c := 0) (c' := 0) ⟨H.1, continuousOn_const, H.2.2.1, fun a ha b hb => ⟨(H.2.2.2 a ha b hb).1, by simp⟩⟩
      ⟨H'.1, continuousOn_const, H'.2.2.1, fun a ha b hb => ⟨(H'.2.2.2 a ha b hb).1, by simp⟩⟩ fun i => ⟨congrFun e i, rfl⟩).1
  · exact (eqOn_of_zc_of_eq_on_generators hD H H' fun i => ⟨congrFun e i, congrFun e' i⟩).2
  · choose ψ c h1 h2 h3 h4 h5 using fun i => (cocyclesWithGivenValues_holds p h O ℤ_[p] z 0 (Pi.single i 1) hp hz (by simp) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)
      (by simp) (by simp [sy])).2
    have h6 : ∀ i a, ψ i a = 1 := fun i a => by simpa [sub_eq_zero] using (h5 i a).1
    refine ⟨fun i => c i ⟨u, hu⟩, fun l H => ?_⟩
    let L : O → ℂ_[p] := fun a => ∑ i, zC p (c i a) * l (z i)
    have H' := zc_of_extends_cocycle 1 L continuous_const (continuous_finset_sum _ fun i _ => (continuous_zC.comp (h2 i)).mul continuous_const) rfl
      (fun a b => ⟨by simp, by simp [L, ((h5 _ a).2.2 b).2, h6, add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type]⟩) 1
      (fun a => if ha : a ∈ O then L ⟨a, ha⟩ else 0) fun a => ⟨rfl, dif_pos a.2⟩
    refine ((eqOn_of_zc_of_eq_on_generators hD H H' fun j => ⟨rfl, ?_⟩).2 hu).trans (dif_pos hu)
    have : ∀ i, c i (z j) = (Pi.single i 1 : Ix h → ℤ_[p]) j := fun i => congrFun (h4 i) j
    simp [L, this, Pi.single_apply, apply_ite (zC p), -Fintype.sum_sum_type]
end ProPGrothendieck.SurfaceActionWeightCriterion
