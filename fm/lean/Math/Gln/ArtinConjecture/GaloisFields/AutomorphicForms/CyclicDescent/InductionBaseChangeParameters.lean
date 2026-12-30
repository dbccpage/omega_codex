import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.PlacesAbove
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement

variable {F E : Fld} [NumberField F] [NumberField E] {e : ℕ}

theorem pow_gal (he : e.Prime) (hc : CycExt e F E) : ∀ g ∈ Gal F, g ^ e ∈ Gal E := fun g hg => by
  obtain ⟨χ, hχ, hp⟩ := exists_char he hc
  exact (hχ (⟨g, hg⟩ ^ e)).1 (by rw [map_pow]; exact hp _)

theorem fin_over (h : F ≤ E) (v : RamanujanSelberg.Pl F) :
    letI := ArtinGalois.alg h; {w : RamanujanSelberg.Pl E | w.under (𝓞 F) = v}.Finite := by
  letI := ArtinGalois.alg h
  have hI : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal ≠ 0 := fun x =>
    v.ne_bot ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))).1 x)
  refine (Ideal.finite_factors hI).subset fun w hw => ?_
  refine Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 ?_)
  rw [← show w.under (𝓞 F) = v from hw]
  rfl

theorem finrank_cyc (hc : CycExt e F E) : letI := ArtinGalois.alg hc.1; Module.finrank F E = e := by
  letI := ArtinGalois.alg hc.1
  have h1 : Module.finrank ℚ F * Module.finrank F E = Module.finrank ℚ E := Module.finrank_mul_finrank ℚ F E
  rw [hc.2.2.1, mul_comm e] at h1
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1

theorem exists_automorphicInduction_class (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E) (c : Cl E) :
    ∃ M : Multiset (Cl F), letI := ArtinGalois.alg hc.1; ∀ v : RamanujanSelberg.Pl F,
      (∀ w : RamanujanSelberg.Pl E, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ Good c w) →
      GoodM M v ∧ P M v = (∑ᶠ w ∈ {w : RamanujanSelberg.Pl E | w.under (𝓞 F) = v},
        (par c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) ∧ (P M v).card = c.n * e := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨S, hw, hS⟩ := hai F E hc.1 hF ⟨e, he, hc⟩ c.rep.1 c.rep.2
  obtain ⟨-, hU, hr, -⟩ := hw
  obtain ⟨B, hB⟩ := ev_off (good_ae c)
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  have hs : ∀ i, Sph (S.f i).φ := sph_of_eventually_sat (off_ev (B ∪ B') fun P hP o =>
    ⟨_, hS (pl F P hP) (par c) fun w hw => by
      obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F P
      obtain ⟨hr1, -, h, -, hQ, rfl, -, -⟩ :=
        places_over_place he hc (pow_gal he hc) hP (hB' P hP fun l hl => o l (Finset.mem_union_right _ hl)) hg w hw
      refine ⟨hr1, satakeParams_sat (hB _ hQ fun l hl hlp hm => o l (Finset.mem_union_left _ hl) hlp ?_)⟩
      have := Ideal.smul_mem_pointwise_smul h⁻¹ _ _ hm
      rw [inv_smul_smul] at this
      rw [show h⁻¹ • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb h⁻¹) l] at this
      exact this⟩)
  refine ⟨cls S hs, fun v hv => ?_⟩
  have hsat := hS v (par c) fun w hw => ⟨(hv w hw).1, satakeParams_sat (hv w hw).2⟩
  obtain ⟨hg, hP⟩ := cls_sat hU hs hsat
  refine ⟨hg, hP, ?_⟩
  rw [hP]
  obtain ⟨b, hb, e'⟩ := hsat
  rw [e', uni_zero S hU, Multiset.card_sum]
  refine (Finset.sum_congr rfl fun i _ => (hb i).1).trans ?_
  exact hr.trans (congrArg _ (finrank_cyc hc))

def ai (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E) (M : Multiset (Cl E)) :
    Multiset (Cl F) := M.bind fun c => (exists_automorphicInduction_class hai hF he hc c).choose

def bc (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E) (M : Multiset (Cl F)) :
    Multiset (Cl E) := M.bind fun c => (exists_baseChange_class hbc hF he hc c).choose

theorem bind_map_pow (M : Multiset (Cl F)) (v : RamanujanSelberg.Pl F) (k : ℕ) :
    (M.bind fun c => (par c v).map (· ^ k)) = (P M v).map (· ^ k) := by
  rw [P_eq_bind, Multiset.map_bind]

theorem baseChange_param (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E) (M : Multiset (Cl F))
    (w : RamanujanSelberg.Pl E) : letI := ArtinGalois.alg hc.1; GoodM M (w.under (𝓞 F)) → GoodM (bc hbc hF he hc M) w ∧
      P (bc hbc hF he hc M) w = (P M (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
  letI := ArtinGalois.alg hc.1
  intro h
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨c, hc', hd⟩ := Multiset.mem_bind.1 hd
    exact ((exists_baseChange_class hbc hF he hc c).choose_spec w (h c hc')).1 d hd
  · rw [← bind_map_pow, bc, P_bind]
    exact Multiset.bind_congr fun c hc' => ((exists_baseChange_class hbc hF he hc c).choose_spec w (h c hc')).2

theorem bind_sum_comm {α β γ : Type} (M : Multiset α) (s : Finset β) (f : α → β → Multiset γ) :
    (M.bind fun c => ∑ w ∈ s, f c w) = ∑ w ∈ s, M.bind fun c => f c w := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Multiset.cons_bind, Finset.sum_add_distrib, ih]

theorem induction_parameters_of_powers (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E) (M : Multiset (Cl E))
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (u : IsUnramifiedExtensionAt F E Q) {g : G} (hg : IsFrob F Q g) (X : Multiset ℂ) :
    letI := ArtinGalois.alg hc.1; (∀ w : RamanujanSelberg.Pl E, w.under (𝓞 F) = pl F Q hQ →
      GoodM M w ∧ P M w = X.map (· ^ dg E e g)) →
      GoodM (ai hai hF he hc M) (pl F Q hQ) ∧ P (ai hai hF he hc M) (pl F Q hQ) = multisetPairwiseMul X (CyclicCharacterFrobeniusParams E e g) := by
  letI := ArtinGalois.alg hc.1
  intro h
  have hov := places_over_place he hc (pow_gal he hc) hQ u hg
  have hsp : ∀ c ∈ M, _ := fun c hc' => (exists_automorphicInduction_class hai hF he hc c).choose_spec (pl F Q hQ)
    fun w hw => ⟨(hov w hw).1, (h w hw).1 c hc'⟩
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨c, hc', hd⟩ := Multiset.mem_bind.1 hd
    exact (hsp c hc').1 d hd
  let s := (fin_over hc.1 (pl F Q hQ)).toFinset
  have hs : ∀ {w}, w ∈ s → w.under (𝓞 F) = pl F Q hQ := fun hw => (fin_over hc.1 (pl F Q hQ)).mem_toFinset.1 hw
  have hne : 0 < dg E e g := by unfold dg; split_ifs; exacts [one_pos, he.pos]
  have hc1 : ∀ c ∈ M, P (exists_automorphicInduction_class hai hF he hc c).choose (pl F Q hQ) =
      ∑ w ∈ s, (par c w).bind (Polynomial.nthRoots (dg E e g)) := fun c hc' => by
    rw [(hsp c hc').2.1, finsum_mem_eq_finite_toFinset_sum _ (fin_over hc.1 _)]
    exact Finset.sum_congr rfl fun w hw => by rw [(hov w (hs hw)).2.1]
  have hz : ∀ x : ℂ, (Polynomial.nthRoots (dg E e g) x).card = dg E e g := fun x => by
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq x hne
    rw [(Complex.isPrimitiveRoot_exp _ hne.ne').nthRoots_eq hα]
    simp
  have hN : ∀ c ∈ M, s.card * dg E e g = e := fun c hc' => by
    have := (hsp c hc').2.2
    rw [hc1 c hc', Multiset.card_sum, Finset.sum_congr rfl (g := fun _ => c.n * dg E e g) fun w hw => by
      rw [Multiset.card_bind, Multiset.map_congr rfl (g := fun _ => dg E e g) (fun x _ => show (Multiset.card ∘ Polynomial.nthRoots (dg E e g)) x = _ from hz x)]
      simp [par_card ((h w (hs hw)).1 c hc')], Finset.sum_const, smul_eq_mul] at this
    exact Nat.eq_of_mul_eq_mul_left (cl_n_pos c) (by rw [← this]; ring)
  have hP : P (ai hai hF he hc M) (pl F Q hQ) = ∑ w ∈ s, (P M w).bind (Polynomial.nthRoots (dg E e g)) := by
    rw [ai, P_bind, Multiset.bind_congr hc1]
    simp only [P_eq_bind, Multiset.bind_assoc]
    exact bind_sum_comm M s _
  rw [hP, Finset.sum_congr rfl fun w hw => by rw [(h w (hs hw)).2, pow_bind X hne], Finset.sum_const]
  rcases M.empty_or_exists_mem with rfl | ⟨c, hc'⟩
  · have hw0 := under_place₂ hc.1 hQ
    have : X.map (· ^ dg E e g) = 0 := by simpa [P] using (h _ hw0).2.symm
    rw [Multiset.map_eq_zero.1 this]
    simp [multisetPairwiseMul]
  · have := hN c hc'
    unfold CyclicCharacterFrobeniusParams dg at *
    split_ifs at this ⊢ with m
    · rw [mul_one] at this
      rw [this, multisetPairwiseMul_replicate_one, show Polynomial.nthRoots 1 (1 : ℂ) = Multiset.replicate 1 1 by
        rw [(IsPrimitiveRoot.one : IsPrimitiveRoot (1 : ℂ) 1).nthRoots_eq (α := 1) (one_pow 1)]; simp,
        multisetPairwiseMul_replicate_one, one_nsmul]
    · rw [Nat.eq_of_mul_eq_mul_right he.pos (this.trans (one_mul e).symm), one_nsmul]

theorem tw_ex (he : e.Prime) (hc : CycExt e F E) :
    ∃ T : ℕ → Cl F → Cl F, ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), IsUnramifiedExtensionAt F E Q → ∀ g, IsFrob F Q g →
      ∃ z : ℂ, z ^ e = 1 ∧ (z = 1 ↔ g ∈ Gal E) ∧ ∀ c, Good c (pl F Q hQ) → ∀ k,
        Good (T k c) (pl F Q hQ) ∧ par (T k c) (pl F Q hQ) = (par c (pl F Q hQ)).map (z ^ k * ·) := by
  obtain ⟨χ, ψ, hχ, hp, ⟨hc1, hc2⟩, hs⟩ := exists_hecke he hc
  have hH : ∀ k : ℕ, ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (ψ ^ k) := fun k => ⟨hc1.pow k, fun y => by
    rw [MonoidHom.pow_apply, hc2, one_pow]⟩
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  let fm : ℕ → Cl F → RamanujanSelberg.Form F := fun k c =>
    ⟨c.rep.1.n, c.rep.1.pos, ArtinGaloisProofs.e_tw.twist (ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (hH k)) c.rep.1.φ,
      ArtinGaloisProofs.e_tw.cusp_twist (ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (hH k)) c.rep.1.cusp⟩
  have val : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), IsUnramifiedExtensionAt F E Q → ∀ g (hg : IsFrob F Q g), ∀ c, Good c (pl F Q hQ) → ∀ k,
      RamanujanSelberg.Sat (pl F Q hQ) (fm k c).φ ((par c (pl F Q hQ)).map ((((χ ⟨g, hg.1⟩ : Circle) : ℂ) ^ k) * ·)) :=
    fun Q hQ u g hg c hgd k =>
      ArtinGaloisProofs.e_tw.sat_twist (ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (hH k)) (satakeParams_sat hgd) (hs Q _ hQ rfl u g hg k)
  have sph : ∀ k c, Sph (fm k c).φ := fun k c => by
    obtain ⟨B, hB⟩ := ev_off (good_ae c)
    refine off_ev (B ∪ B') fun Q hQ o => ?_
    obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
    exact ⟨_, val Q hQ (hB' Q hQ fun l hl => o l (Finset.mem_union_right _ hl)) g hg c
      (hB Q hQ fun l hl => o l (Finset.mem_union_left _ hl)) k⟩
  refine ⟨fun k c => mk (fm k c) (sph k c), fun Q hQ u g hg => ⟨((χ ⟨g, hg.1⟩ : Circle) : ℂ), ?_, ?_, ?_⟩⟩
  · rw [← Circle.coe_pow, hp, Circle.coe_one]
  · rw [← Circle.coe_one, Circle.coe_inj]
    exact hχ _
  · exact fun c hgd k => mk_sat (sph k c) (val Q hQ u g hg c hgd k)

theorem wt_range (he : e.Prime) {g : G} {z : ℂ} (hz : z ^ e = 1) (h1 : z = 1 ↔ g ∈ Gal E) :
    (Multiset.range e).map (z ^ ·) = CyclicCharacterFrobeniusParams E e g := by
  unfold CyclicCharacterFrobeniusParams
  split_ifs with m
  · rw [h1.2 m]
    simp [Multiset.map_const']
  · have hp : IsPrimitiveRoot z e := IsPrimitiveRoot.iff_orderOf.2
      (haveI := Fact.mk he; orderOf_eq_prime hz (mt h1.1 m))
    rw [hp.nthRoots_eq (α := 1) (one_pow e)]
    simp

end ArtinGaloisProofs.b1_b91
