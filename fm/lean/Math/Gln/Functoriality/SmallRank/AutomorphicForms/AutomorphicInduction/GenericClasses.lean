import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.EulerFactors
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.SplitIsomorphisms
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SplitOrInert
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
theorem rk_finset_sum {x : Pt} {ι : Type*} (T : Finset ι) (F : ι → Multiset (Cl x)) : rk (∑ i ∈ T, F i) = ∑ i ∈ T, rk (F i) := by
  simp only [rk, multiset_map_finset_sum₆, Multiset.sum_sum]
theorem rk_chars {x : Pt} (Z : Multiset ℂ) (f : ℂ → Chr x) (hf : ∀ z, Continuous (f z)) :
    rk (Z.map fun z => ch (f z)) = Z.card := by
  simp [rk, Multiset.map_map, Function.comp_def, dim_charClass (hf _)]
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem support_eq_map_classUnramifiedExponents (glob : Glob) (b : CF k') (w : AutomorphicTensorProduct.Pl k') (hsph : (b.f.loc w).Sph) :
    supp (localComponentClass b.f w) = (Zs (localComponentClass b.f w)).map fun z => ch (nu _ z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := glob k' b.rk b.f w b.2
  obtain ⟨Z, -, hZ⟩ := (hs hsph).2
  exact supp_eq_map_Zs ⟨Z, hZ⟩
theorem card_classUnramifiedExponents (glob : Glob) (b : CF k') (w : AutomorphicTensorProduct.Pl k') (hsph : (b.f.loc w).Sph) : (Zs (localComponentClass b.f w)).card = b.rk := by
  obtain ⟨-, -, -, hdm, -⟩ := glob k' b.rk b.f w b.2
  have e := rk_supp (x := ptV k' w) (a := localComponentClass b.f w) (by rw [hdm]; exact b.2)
  rw [support_eq_map_classUnramifiedExponents glob b w hsph, rk_chars _ _ fun z => nu_cont z, hdm] at e
  exact e
section dg
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem psi_pull_eq {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (he : IsSplitCompletionIso (incl h) v w e) : AutomorphicRepresentationsGL.Ld.pψ e (ψv w) = ψv v :=
  AddChar.ext _ _ fun x => addChar_isSplitCompletionIso_incl he x
theorem exists_mem_of_mem_finset_sum {x : Pt} {ι : Type*} {T : Finset ι} {F : ι → Multiset (Cl x)} {a : Cl x} (h : a ∈ ∑ i ∈ T, F i) :
    ∃ i ∈ T, a ∈ F i := by
  induction T using Finset.induction_on with
  | empty => simp at h
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨j, hj, h⟩ := ih h; exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
theorem dat_gen (P : AutomorphicTensorProduct.Places) (glob : Glob) (C : CycExt k k' d s σ η) (hd : d.Prime) (b : CF k') (v : AutomorphicTensorProduct.Pl k)
    (hv : SplitIn C.le v ∨ ∀ w ∈ ov C.le v, (b.f.loc w).Sph) :
    (∀ a ∈ Dat C.le η d b v, 0 < dm a ∧ IsGenericClass (ψv v) a) ∧ rk (Dat C.le η d b v) = d * b.rk := by
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v
  have hw : ∀ w ∈ ov C.le v, (∀ a ∈ InductionLocalDatum C.le η d b v w, 0 < dm a ∧ IsGenericClass (ψv v) a) ∧
      rk (InductionLocalDatum C.le η d b v w) = (if SplitIn C.le v then 1 else d) * b.rk := by
    intro w hw
    have hu := mem_placesOver₆.1 hw
    unfold InductionLocalDatum
    by_cases hs : SplitIn C.le v
    · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn P C hd hu hs
      have tp := splE_incl he (fd_split P C hd hu hs)
      rw [if_pos hs, if_pos hs, one_mul]
      by_cases hsph : (b.f.loc w).Sph
      · rw [if_pos hsph]
        refine ⟨fun a ha => ?_, by rw [rk_chars _ _ (fun z => nu_cont z), card_classUnramifiedExponents glob b w hsph]⟩
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 ha
        exact ⟨by rw [dim_charClass (nu_cont z)]; norm_num, GP_ch_of_continuous G (nu_cont z)⟩
      · have hx : ∃ e, IsSplitCompletionIso (incl C.le) v w e := ⟨e, he⟩
        rw [if_neg hsph, dif_pos hx, isSplitCompletionIso_unique hx.choose_spec he]
        obtain ⟨-, -, -, hdm, hgp, -⟩ := glob k' b.rk b.f w b.2
        refine ⟨fun a ha => ?_, ?_⟩
        · rw [Multiset.mem_singleton.1 ha]
          refine ⟨by rw [rank_pull_class tp, hdm]; exact b.2, ?_⟩
          have := generic_pull_class tp hgp
          rwa [psi_pull_eq he] at this
        · rw [rk, Multiset.map_singleton, Multiset.sum_singleton, rank_pull_class tp, hdm]
    · have hsph : (b.f.loc w).Sph := (hv.resolve_left hs) w hw
      rw [if_neg hs, if_neg hs, if_pos hsph]
      have hc : ∀ (z : ℂ) (j : ℕ), Continuous ⇑(nu (ptV k v) z * lch η v ^ j) := fun z j => by
        refine (continuous_congr fun x => ?_).1 ((nu_cont z).mul ((continuous_heckeChar_localChar η v).pow j))
        simp
      refine ⟨fun a ha => ?_, ?_⟩
      · obtain ⟨z, _, ha⟩ := Multiset.mem_bind.1 ha
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 ha
        exact ⟨by rw [dim_charClass (hc z j)]; norm_num, GP_ch_of_continuous G (hc z j)⟩
      · simp only [rk, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, dim_charClass (hc _ _)]
        simp [card_classUnramifiedExponents glob b w hsph, mul_comm]
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨w, hw', ha'⟩ := exists_mem_of_mem_finset_sum ha
    exact (hw w hw').1 a ha'
  · rw [Dat, rk_finset_sum, Finset.sum_congr rfl fun w hw' => (hw w hw').2]
    by_cases hs : SplitIn C.le v
    · rw [Finset.sum_const, BaseChangeAndInduction.UnitarityOfLifts.card_split C hd v hs, if_pos hs, smul_eq_mul, one_mul]
    · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P C hd v).1 hs
      rw [hw, Finset.sum_singleton, if_neg hs]
end dg
section du
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem unr_nu {v : AutomorphicTensorProduct.Pl k} {χ : Chr (ptV k v)} (h : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar χ) : ∃ z, χ = nu (ptV k v) z := by
  refine BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 fun u hu => h u ?_
  have h1 : Valued.v (u : (ptV k v).K) = 1 := WeilDeligneTheory.F.mem_completionUnits_iff_valued.1 hu
  have h2 : Valued.v ((u⁻¹ : (ptV k v).Kˣ) : (ptV k v).K) = 1 := WeilDeligneTheory.F.mem_completionUnits_iff_valued.1 (inv_mem hu)
  have a1 : ¬ ‖(u : (ptV k v).K)‖ < 1 := fun e => by
    have := (norm_lt_one_iff' (v := v) (u : (ptV k v).K)).1 e; erw [h1] at this; exact lt_irrefl _ this
  have a2 : ¬ ‖((u⁻¹ : (ptV k v).Kˣ) : (ptV k v).K)‖ < 1 := fun e => by
    have := (norm_lt_one_iff' (v := v) _).1 e; erw [h2] at this; exact lt_irrefl _ this
  have hu0 : ‖(u : (ptV k v).K)‖ ≠ 0 := norm_ne_zero_iff.2 u.ne_zero
  rw [Units.val_inv_eq_inv_val, norm_inv] at a2
  rw [not_lt] at a1 a2
  have : ‖(u : (ptV k v).K)‖ ≤ 1 := by
    by_contra hc; rw [not_le] at hc
    exact absurd a2 (not_le.2 (inv_lt_one_of_one_lt₀ hc))
  exact le_antisymm this a1
theorem re_zero {x : Pt} {z : ℂ} {n : ℕ} (hn : 0 < n) (h : nu x z ^ n = 1) : z.re = 0 := by
  rw [nu_pow, BaseChangeAndInduction.QuadraticCharacterInduction.nu_eq_one] at h
  have hq := SymplecticTransfer.one_lt_residueCard₇ x.v
  have e : ‖((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-((n : ℂ) * z))‖ = ‖(1 : ℂ)‖ := by rw [h]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), norm_one] at e
  have h0 : (-((n : ℂ) * z)).re = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd e (Real.rpow_lt_one_of_one_lt_of_neg hq h1).ne
    · exact absurd e (Real.one_lt_rpow hq h1).ne'
  simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    neg_eq_zero, mul_eq_zero] at h0
  rcases h0 with h1 | h1
  · exact absurd h1 (by exact_mod_cast hn.ne')
  · exact h1
end du
section dun
theorem mem_fsum' {α ι : Type*} {T : Finset ι} {F : ι → Multiset α} {a : α} (h : a ∈ ∑ i ∈ T, F i) :
    ∃ i ∈ T, a ∈ F i := by
  induction T using Finset.induction_on with
  | empty => simp at h
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨j, hj, h⟩ := ih h; exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem re_bd {q : ℝ} (hq : 1 < q) {z : ℂ} (h1 : ‖(q : ℂ) ^ (-z)‖ ^ 2 < q) (h2 : ‖((q : ℂ) ^ (-z))⁻¹‖ ^ 2 < q) :
    |z.re| ≤ 1 / 2 := by
  have hq0 : (0 : ℝ) < q := by linarith
  rw [norm_inv] at h2
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re] at h1 h2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le] at h1
  rw [← Real.rpow_neg hq0.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le] at h2
  have a1 := (Real.rpow_lt_rpow_left_iff hq).1 (h1.trans_eq (Real.rpow_one q).symm)
  have a2 := (Real.rpow_lt_rpow_left_iff hq).1 (h2.trans_eq (Real.rpow_one q).symm)
  push_cast at a1 a2
  rw [abs_le]; constructor <;> linarith
theorem dat_unr (glob : Glob) (expF : LocalExponentBounds) (C : CycExt k k' d s σ η) (hd : d.Prime) (b : CF k') (hb : b.f.Unitary) :
    ∃ B : ℝ, ∀ᶠ v in cofinite, ∀ a ∈ Dat C.le η d b v, ∃ z : ℂ, |z.re| ≤ B ∧ a = ch (nu _ z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hae⟩ := glob k' b.rk b.f (Classical.arbitrary _) b.2
  refine ⟨1 / 2, ?_⟩
  filter_upwards [eventually_iff_forall_placesOver.1 hae, LocalCoefficients.BaseChangeRankOne.unr_ae η] with v hsph hur
  have hs : ∀ w ∈ ov C.le v, ∃ Z : Multiset ℂ, supp (localComponentClass b.f w) = Z.map fun z => ch (nu _ z) :=
    fun w hw => ⟨_, support_eq_map_classUnramifiedExponents glob b w (hsph w hw)⟩
  have hbd : ∀ w ∈ ov C.le v, ∀ z ∈ Zs (localComponentClass b.f w), |z.re| ≤ 1 / 2 := fun w hw z hz => by
    have e := satake_eq_map_qv_cpow glob b w (hsph w hw)
    rw [show satI {b} w = sat (b.f.loc w) by simp [satI]] at e
    have hα : (SymplecticTransfer.qv w : ℂ) ^ (-z) ∈ sat (b.f.loc w) := by rw [e]; exact Multiset.mem_map_of_mem _ hz
    have := ((expF k' b.rk b.f w b.2 hb).1 (hsph w hw)).1 _ hα
    exact re_bd (SymplecticTransfer.one_lt_residueCard₇ w) this.1 this.2
  intro a ha
  rw [Dat_eq C.le η d b v hs hsph fun _ => unr_nu hur] at ha
  obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 ha
  refine ⟨z', ?_, rfl⟩
  obtain ⟨w, hw, hz'⟩ := mem_fsum' hz'
  by_cases hsp : SplitIn C.le v
  · rw [if_pos hsp] at hz'; exact hbd w hw z' hz'
  · rw [if_neg hsp] at hz'
    obtain ⟨z, hz, hz'⟩ := Multiset.mem_bind.1 hz'
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hz'
    have hη : lch η v = nu _ (zη η v) := Classical.epsilon_spec (unr_nu hur)
    have h0 : (zη η v).re = 0 := re_zero hd.pos (by rw [← hη]; exact localCharacter_pow_degree_eq_one AutomorphicTensorProduct.places C hd v)
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, h0, mul_zero, zero_mul,
      sub_zero, add_zero]
    exact hbd w hw z hz
end dun
end Ai
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
section out
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem bind_supp_chars {x : Pt} (Z : Multiset ℂ) :
    (Z.map fun z => ch (nu x z)).bind supp = Z.map fun z => ch (nu x z) := by
  rw [Multiset.bind_map]
  have : ∀ z, supp (ch (nu x z)) = {ch (nu x z)} := fun z => (cuspidal_charClass (nu_cont z)).supp
  simp only [Function.comp_def, this, Multiset.bind_singleton]
theorem out_sat (P : AutomorphicTensorProduct.Places) (glob : Glob) (C : CycExt k k' d s σ η) (hd : d.Prime) (b : CF k') (A : Isob k)
    (S : Finset (AutomorphicTensorProduct.Pl k)) (hA : ∀ v ∉ S, isobaricSupport A v = (Dat C.le η d b v).bind supp ∧ (UnrS (Dat C.le η d b v) → SphI A v)) :
    ∀ᶠ v in cofinite, satI A v = (InductionDatumUnramifiedExponents C.le η d b v).map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧
      (∀ w ∈ ov C.le v, (b.f.loc w).Sph) ∧ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hae⟩ := glob k' b.rk b.f (Classical.arbitrary _) b.2
  have h1 : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  have h2 : ∀ᶠ v in cofinite, ∀ w ∈ ov C.le v, (b.f.loc w).Sph := eventually_iff_forall_placesOver.1 hae
  filter_upwards [h1, h2, LocalCoefficients.BaseChangeRankOne.unr_ae η] with v hv hsph hur
  refine ⟨?_, hsph, hur⟩
  have hs : ∀ w ∈ ov C.le v, ∃ Z : Multiset ℂ, supp (localComponentClass b.f w) = Z.map fun z => ch (nu _ z) :=
    fun w hw => ⟨_, support_eq_map_classUnramifiedExponents glob b w (hsph w hw)⟩
  have e := Dat_eq C.le η d b v hs hsph fun _ => unr_nu hur
  obtain ⟨e1, e2⟩ := hA v hv
  rw [e, bind_supp_chars] at e1
  rw [e] at e2
  exact satakeParams_eq_of_support_eq_unramified glob A v (e2 fun a ha => by obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 ha; exact ⟨z, rfl⟩) _ e1
end out
section ow
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem character_unif_eq_qv_cpow_neg {v : AutomorphicTensorProduct.Pl k} {χ : Chr (ptV k v)} {z : ℂ} (h : χ = nu _ z) :
    (χ (SymplecticTransfer.unif v) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  rw [h]; exact BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k v) z
theorem isWeakInduction_of_datum (P : AutomorphicTensorProduct.Places) (glob : Glob) (C : CycExt k k' d s σ η) (hd : d.Prime) (b : CF k') (A : Isob k)
    (S : Finset (AutomorphicTensorProduct.Pl k)) (hA : ∀ v ∉ S, isobaricSupport A v = (Dat C.le η d b v).bind supp ∧ (UnrS (Dat C.le η d b v) → SphI A v)) :
    IsWeakAutomorphicInduction C.le {b} A := by
  filter_upwards [out_sat P glob C hd b A S hA] with v ⟨hsat, hsph, hur⟩
  rcases BaseChangeAndInduction.UnitarityOfLifts.place_cases P C hd v hur with ⟨h1, -, -, hfd⟩ | ⟨w0, hv, hfd, hζ⟩
  · have hs : SplitIn C.le v := (splitIn_iff P C hd v).2 h1
    exact eulerFactor_eq_finprod_expand_split C.le glob η d b A v hs hsph hfd hsat
  · have hns : ¬ SplitIn C.le v := fun hs => by
      have e : (η.loc v (SymplecticTransfer.unif v) : ℂ) = 1 := by
        rw [show η.loc v = 1 from (splitIn_iff P C hd v).1 hs]; rfl
      rw [e] at hζ
      exact hd.one_lt.ne' (hζ.eq_orderOf.trans orderOf_one)
    have hz : lch η v = nu _ (zη η v) := Classical.epsilon_spec (unr_nu hur)
    rw [show (η.loc v (SymplecticTransfer.unif v) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-zη η v) from character_unif_eq_qv_cpow_neg hz] at hζ
    exact eulerFactor_eq_finprod_expand_nonsplit C.le glob η b A v w0 hv hns (hsph w0 (by rw [hv]; exact Finset.mem_singleton_self _)) hfd hd.pos hζ hsat
end ow
section oe
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem multiset_bind_finset_sum₂ {α β ι : Type*} (T : Finset ι) (F : ι → Multiset α) (g : α → Multiset β) :
    (∑ i ∈ T, F i).bind g = ∑ i ∈ T, (F i).bind g := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.add_bind, ih]
theorem out_ex (glob : Glob) (C : CycExt k k' d s σ η) (hd : d.Prime) (b : CF k') (A : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k))
    (hA : ∀ v ∉ S, isobaricSupport A v = (Dat C.le η d b v).bind supp ∧ (UnrS (Dat C.le η d b v) → SphI A v))
    (v : AutomorphicTensorProduct.Pl k) (hv : v ∉ S) (hs : SplitIn C.le v) (p : ∀ w, Cl (ptV k' w) → Cl (ptV k v))
    (hp : ∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧ p w = pull e.toRingHom) :
    isobaricSupport A v = ∑ w ∈ ov C.le v, (isobaricSupport {b} w).map (p w) := by
  rw [(hA v hv).1, Dat, multiset_bind_finset_sum₂]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨e, he, hpw⟩ := hp w hw
  have tp := splE_incl he (fd_split AutomorphicTensorProduct.places C hd (mem_placesOver₆.1 hw) hs)
  rw [hpw, show isobaricSupport {b} w = supp (localComponentClass b.f w) by simp [isobaricSupport]]
  unfold InductionLocalDatum
  rw [if_pos hs]
  by_cases hsph : (b.f.loc w).Sph
  · rw [if_pos hsph, bind_supp_chars, support_eq_map_classUnramifiedExponents glob b w hsph, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    rw [pull_character_class, nu_pull tp]
  · have hx : ∃ e, IsSplitCompletionIso (incl C.le) v w e := ⟨e, he⟩
    obtain ⟨-, -, -, hdm, -⟩ := glob k' b.rk b.f w b.2
    rw [if_neg hsph, dif_pos hx, isSplitCompletionIso_unique hx.choose_spec he, Multiset.singleton_bind,
      supp_pull tp (by rw [hdm]; exact b.2)]
end oe
end Ai
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k']
def AdmissibleTypes {d : ℕ} {s σ η} (C : CycExt k k' d s σ η) (b : CF k') {m : ℕ} (T : Types k (2 * m + 1)) (u₀ : AutomorphicTensorProduct.Pl k)
    (t : SimpleTraceFormula.SimpleSupercuspidalType u₀ (2 * m + 1)) (ρ₀ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * m + 1)) u₀)) (l₀ : ℂ) : Prop :=
  (2 * m + 1).Prime ∧ 1 ≤ d * b.rk ∧ d * b.rk ≤ m ∧ u₀ ∈ T.S1 ∧ SplitIn C.le u₀ ∧ ρ₀.Good ∧ t.In ρ₀ l₀ ∧
  T.τ0 u₀ = cl (x := ptV k u₀) ρ₀ ∧ (∀ v ∈ T.S, SplitIn C.le v → v = u₀ ∨ v = cv u₀) ∧
  ∀ v ∉ T.S, SplitIn C.le v ∨ ∀ w ∈ ov C.le v, (b.f.loc w).Sph
def TypeSelectionAvoidingSplit : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ d _ _ _ C => IsUnramifiedCMField k → IsUnramifiedCMField k' → ∀ (b : CF k') (X : Finset (AutomorphicTensorProduct.Pl k)),
  b.f.Unitary → (∀ v w, ov C.le v = {w} → Split v ∨ (b.f.loc w).Sph) →
  ∃ (m : ℕ) (T : Types k (2 * m + 1)) (u₀ : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType u₀ (2 * m + 1)) (ρ₀ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * m + 1)) u₀))
    (l₀ : ℂ), AdmissibleTypes C b T u₀ t ρ₀ l₀ ∧ u₀ ∉ X ∧ cv u₀ ∉ X
def Lift {d : ℕ} {s σ η} (C : CycExt k k' d s σ η) {N : ℕ} (hN : 0 < N) (τ : Cusp k (Fin N)) (Tk : Cusp k' (Fin N)) : Prop :=
  Tk.Unitary ∧ WBC C.le {cf τ hN} {cf Tk hN} ∧ IsExactAtSplitPlaces C.le {cf τ hN} {cf Tk hN}
def LocalIdentitiesOutsideS : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ d _ _ η C => IsUnramifiedCMField k → IsUnramifiedCMField k' → ∀ (b : CF k') (m : ℕ) (T : Types k (2 * m + 1))
  (u₀ t ρ₀ l₀), b.f.Unitary → (∀ v w, ov C.le v = {w} → Split v ∨ (b.f.loc w).Sph) → AdmissibleTypes C b T u₀ t ρ₀ l₀ →
  ∀ (φ : CD T.S (d * b.rk)), (∀ v, φ.D v = Dat C.le η d b v) → ∀ l : ArithProgressionWeights k, ∃ C₀ : ℂ,
  ∀ τ z, TwZ T l τ z → ∀ Tk, Lift C (Nat.succ_pos _) τ Tk → ∀ PK PdK εK, RankinSelbergTheory.AreFiniteLocalFactors Tk b.f PK PdK εK →
  ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧ {v | c v ≠ 1}.Finite ∧ (∏ᶠ v : {v // v ∉ T.S}, c v) = C₀ ∧
    ∀ P Pd ε, φ.LE τ P Pd ε → ∀ v ∉ T.S, ∀ s,
      ((φ.D v).map fun a => evq v (P v a) s).prod = ∏ w ∈ ov C.le v, evq w (PK w) s ∧
      ((φ.D v).map fun a => evq v (Pd v a) s).prod = ∏ w ∈ ov C.le v, evq w (PdK w) s ∧
      ((φ.D v).map fun a => ε v a s).prod = c v * ∏ w ∈ ov C.le v, εK w s
def GammaFactorShiftOverS : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ d _ _ η C => IsUnramifiedCMField k → IsUnramifiedCMField k' → ∀ (b : CF k') (m : ℕ) (T : Types k (2 * m + 1))
  (u₀ t ρ₀ l₀), b.f.Unitary → (∀ v w, ov C.le v = {w} → Split v ∨ (b.f.loc w).Sph) → AdmissibleTypes C b T u₀ t ρ₀ l₀ →
  ∀ l : ArithProgressionWeights k, ∃ (f : AutomorphicTensorProduct.Pl k' → ℤ) (z₀ : AutomorphicTensorProduct.Pl k → ℂ) (γ₀ : AutomorphicTensorProduct.Pl k' → ℂ → ℂ),
  ∀ τ z, TwZ T l τ z → ∀ Tk, Lift C (Nat.succ_pos _) τ Tk → ∀ PK PdK εK, RankinSelbergTheory.AreFiniteLocalFactors Tk b.f PK PdK εK →
  ∃ Δ : AutomorphicTensorProduct.Pl k' → ℂ, (∀ w, und C.le w ∈ T.S1 → Δ w = z (und C.le w) - z₀ (und C.le w)) ∧
    (∀ w, cv (und C.le w) ∈ T.S1 → Δ w = -(z (cv (und C.le w)) - z₀ (cv (und C.le w)))) ∧
    ∀ w ∈ T.S.biUnion (ov C.le), MeromorphicEq (fun t => εK w t * evq w (PK w) t / evq w (PdK w) (1 - t))
      fun t => γ₀ w t * (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ w))
end Ai
end BaseChangeAndInduction
end
end
