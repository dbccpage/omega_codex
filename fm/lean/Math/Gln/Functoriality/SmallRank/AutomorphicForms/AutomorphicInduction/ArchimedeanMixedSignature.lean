import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.MixedSignaturePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TateFactorIdentities
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.Statement
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction TotallyRealFunctoriality.InductionCentralCharacter
open BaseChangeAndInduction.QuadraticCharacterInduction (ovE mem_embeddingsAbove)
open UnitaryWhittaker.ArchimedeanExponentAgreement (eB kB realPlaceHalfIndexParameter hf ev od eB_even_index_eq_natAbs_add_one eB_odd_index_eq_zero blockParameter_evenIndex bp_odd_index_eq_sub_half_natAbs prod_pairs realTateFactor_pair_eq_complexTateFactor ev_half)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n : ℕ}
theorem mix_ix' (C : CycExt k k' 2 s σ η) : ∃ (a : RP k → (k' →+* ℂ)) (t : CP k → Fin 2 → (k' →+* ℂ)),
    (∀ u, (letI := (incl C.le).toAlgebra; ovE k' u.1.embedding) = {a u, conjugation₂ (a u)}) ∧ (∀ u, t u 0 ≠ t u 1) ∧
    (∀ u, (letI := (incl C.le).toAlgebra; ovE k' u.1.embedding) = {t u 0, t u 1}) ∧
    (∀ u, (a u).comp (incl C.le) = u.1.embedding) ∧ (∀ u i, (t u i).comp (incl C.le) = u.1.embedding) ∧
    Function.Bijective (Sum.elim (fun u => pl (a u)) fun p : CP k × Fin 2 => pl (t p.1 p.2)) := by
  letI := (incl C.le).toAlgebra
  obtain ⟨a, t, ha, hne, ht, bij⟩ := exists_indexing_places_mixed_signature (K := k) (L := k') (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
  refine ⟨a, t, ha, hne, ht, fun u => mem_embeddingsAbove.1 (by rw [ha]; exact Finset.mem_insert_self _ _), fun u i => mem_embeddingsAbove.1 (by
    rw [ht]; fin_cases i <;> simp), bij⟩
theorem split_prod {a : RP k → (k' →+* ℂ)} {t : CP k → Fin 2 → (k' →+* ℂ)}
    (bij : Function.Bijective (Sum.elim (fun u => pl (a u)) fun p : CP k × Fin 2 => pl (t p.1 p.2))) (f : CP k' → ℂ) :
    ∏ w, f w = (∏ v, f (pl (a v))) * ∏ u, ∏ i, f (pl (t u i)) := by
  rw [← bij.prod_comp f, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl
theorem pE_qE_sign_mul_eq {I : Type} [Fintype I] {e : ℤ} (he : e = 1 ∨ e = -1) {A : I → ℤ} {B : I → ℂ} {l : I → ℤ} {z : I → ℂ}
    (hp : pE A B = pE l z) (hq : parametersMinusHalfWeight A B = parametersMinusHalfWeight l z) :
    pE (fun i => e * A i) B = pE (fun i => e * l i) z ∧ parametersMinusHalfWeight (fun i => e * A i) B = parametersMinusHalfWeight (fun i => e * l i) z := by
  rcases he with rfl | rfl
  · simpa using And.intro hp hq
  · have e1 : ∀ {J : I → ℤ}, (fun i => (-1 : ℤ) * J i) = fun i => -J i := fun {J} => by simp
    rw [e1, e1, pE_neg_eq_qE, pE_neg_eq_qE, qE_neg_eq_pE, qE_neg_eq_pE]
    exact ⟨hq, hp⟩
theorem t_all {h : k ≤ k'} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} (hi : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl h)))
    {a : RP k → (k' →+* ℂ)} {t : CP k → Fin 2 → (k' →+* ℂ)} (ma : ∀ u, (a u).comp (incl h) = u.1.embedding)
    (mt : ∀ u i, (t u i).comp (incl h) = u.1.embedding)
    (bij : Function.Bijective (Sum.elim (fun u => pl (a u)) fun p : CP k × Fin 2 => pl (t p.1 p.2)))
    {AT : CP k' → Fin n → ℤ × ℂ} (pT : ∀ w, T.parC w = Finset.univ.val.map (AT w)) (sm : ∀ w i, |(AT w i).2.re| < 1 / 2)
    {e u l z} (iρ : RankinSelbergTheory.Ind ρ e u l z) :
    (∀ v, pE (fun i => (AT (pl (a v)) i).1) (fun i => (AT (pl (a v)) i).2) = Finset.univ.val.map (u v) ∧
      parametersMinusHalfWeight (fun i => (AT (pl (a v)) i).1) (fun i => (AT (pl (a v)) i).2) = Finset.univ.val.map (u v)) ∧
    (∀ v i, pE (fun j => (AT (pl (t v i)) j).1) (fun j => (AT (pl (t v i)) j).2) = pE (fun j => TotallyRealFunctoriality.InductionCentralCharacter.sg (t v i) (pl (t v i)) * l v j) (z v) ∧
      parametersMinusHalfWeight (fun j => (AT (pl (t v i)) j).1) (fun j => (AT (pl (t v i)) j).2) = parametersMinusHalfWeight (fun j => TotallyRealFunctoriality.InductionCentralCharacter.sg (t v i) (pl (t v i)) * l v j) (z v)) ∧
    (TotallyRealFunctoriality.TpA ρ → ∀ w i, (AT w i).2.re = 0) := by
  have R := fun v => rel_r hi v (a v) (ma v) _ (pT _)
  have D := fun v => re_data ρ v iρ
  refine ⟨fun v => ?_, fun v i => ?_, fun hT w i => ?_⟩
  · rw [(R v).1, (R v).2, (D v).1]; exact ⟨rfl, rfl⟩
  · obtain ⟨A, pA, hp, hq⟩ := exists_complexParameter_enumeration ρ v iρ
    obtain ⟨r1, r2⟩ := rel_c' hi v (t v i) (mt v i) _ A (pT _) pA
    obtain ⟨s1, s2⟩ := pE_qE_sign_mul_eq (embeddingSign_eq_one_or_neg_one (t v i) (pl (t v i))) hp hq
    exact ⟨r1.trans s1, r2.trans s2⟩
  · obtain ⟨x | ⟨v, j⟩, rfl⟩ := bij.2 w
    · refine re_eq_zero_of_halfIntegral_exponents (lT := fun i => (AT _ i).1) (zT := fun i => (AT _ i).2) (sm _) (R x).1 (fun y hy => ?_) i
      rw [(D x).1] at hy
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
      exact (D x).2 hT j
    · obtain ⟨A, pA, -, -⟩ := exists_complexParameter_enumeration ρ v iρ
      refine re_eq_zero_of_halfIntegral_exponents (lT := fun i => (AT _ i).1) (zT := fun i => (AT _ i).2) (sm _) (rel_c' hi v (t v j) (mt v j) _ A (pT _) pA).1
        (fun y hy => ?_) i
      obtain ⟨j', -, rfl⟩ := Multiset.mem_map.1 hy
      have r0 : (A j').2.re = 0 := hT.2 v _ ((LocalHarmonicAnalysis.parC_jC_iff_eq ρ v _).2 rfl) (A j') (by
        rw [pA]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j'))
      exact ⟨_, half_re r0 _⟩
end
theorem term_r {I J : Type} [Fintype I] [Fintype J] (lB : I → ℤ) (zB : I → ℂ) (lT : J → ℤ) (zT u : J → ℂ)
    (hp : pE lT zT = Finset.univ.val.map u) (hq : parametersMinusHalfWeight lT zT = Finset.univ.val.map u) :
    MeromorphicEq (fun s => ∏ i, ∏ j, gC (lB i) (zB i + u j) s) fun s => ∏ j, ∏ i, gC (lT j + lB i) (zT j + zB i) s := by
  have r := prod_complexGamma_eq_of_exponents_eq lB zB (l₁ := fun _ => 0) (z₁ := u) (l₂ := lT) (z₂ := zT) ((shiftedParameters_zero_weight _).trans hp.symm) ((normPower_zero _).trans hq.symm)
  refine (MeromorphicEq.of_eq fun s => ?_).trans (r.trans (MeromorphicEq.of_eq fun s => ?_))
  · simp
  · rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (lB _), add_comm (zB _)]
theorem term_c {I J : Type} [Fintype I] [Fintype J] {e : ℤ} (he : e = 1 ∨ e = -1) (lB : I → ℤ) (zB : I → ℂ) (l₂ : J → ℤ) (z₂ : J → ℂ)
    (lT : J → ℤ) (zT : J → ℂ) (hp : pE (fun j => e * l₂ j) z₂ = pE lT zT) (hq : parametersMinusHalfWeight (fun j => e * l₂ j) z₂ = parametersMinusHalfWeight lT zT) :
    MeromorphicEq (fun s => ∏ i, ∏ j, gC (e * lB i + l₂ j) (zB i + z₂ j) s) fun s => ∏ j, ∏ i, gC (lT j + lB i) (zT j + zB i) s := by
  have r := prod_complexGamma_eq_of_exponents_eq lB zB hp hq
  refine (MeromorphicEq.of_eq fun s => ?_).trans (r.trans (MeromorphicEq.of_eq fun s => ?_))
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← complexGamma_sign_mul he (e * lB i + l₂ j)]
    congr 1
    rcases he with q | q <;> simp [q] <;> ring
  · rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (lB _), add_comm (zB _)]
section
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} (hm : n + 1 = 2 * m)
theorem gammaFactor_blockDatum_mixed_signature (lR : RP K → Fin m → ℤ) (zR : RP K → Fin m → ℂ) (l₀ : CP K → Fin (n + 1) → ℤ) (z₀ : CP K → Fin (n + 1) → ℂ)
    {r : ℕ} (e₂ : RP K → Fin r → ℕ) (u₂ : RP K → Fin r → ℂ) (l₂ : CP K → Fin r → ℤ) (z₂ : CP K → Fin r → ℂ) :
    MeromorphicEq (ArchimedeanWhittakerTheory.TateGammaProduct (eB hm lR) l₀ (ArchimedeanWhittakerTheory.R.bp (kB hm lR) ((realPlaceHalfIndexParameter hm zR).1, z₀)) e₂ l₂ (u₂, z₂)) fun s =>
      ((∏ _w : RP K, ∏ _h : Fin m, ∏ _j : Fin r, I) * ∏ w, ∏ h, ∏ j, gC (lR w h) (zR w h + u₂ w j) s) *
        ∏ w, ∏ i, ∏ j, gC (l₀ w i + l₂ w j) (z₀ w i + z₂ w j) s := by
  have ev' : ∀ᶠ s in codiscrete ℂ, ∀ w h j, ∀ t : ℤ, 2 * (s + (zR w h + u₂ w j)) ≠ t :=
    eventually_all.2 fun w => eventually_all.2 fun h => eventually_all.2 fun j => ev_half _
  filter_upwards [ev'] with s hs
  simp only [ArchimedeanWhittakerTheory.TateGammaProduct]
  congr 1
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [prod_pairs hm]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have b1 : (ArchimedeanWhittakerTheory.R.bp (kB hm lR) ((realPlaceHalfIndexParameter hm zR).1, z₀)).1 w (ev hm h) = zR w h + ((lR w h).natAbs : ℂ) / 2 := blockParameter_evenIndex hm lR zR w h
  have b2 : (ArchimedeanWhittakerTheory.R.bp (kB hm lR) ((realPlaceHalfIndexParameter hm zR).1, z₀)).1 w (od hm h) = zR w h - ((lR w h).natAbs : ℂ) / 2 := bp_odd_index_eq_sub_half_natAbs hm lR zR w h
  rw [eB_even_index_eq_natAbs_add_one, eB_odd_index_eq_zero, b1, b2, zero_add, ← realTateFactor_pair_eq_complexTateFactor (lR w h) (e₂ w j) (zR w h + u₂ w j) s (hs w h j)]
  congr 2 <;> ring
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicTensorProduct.ComplexGammaQuotient (heckeCharCompNorm_one)
open RankinSelbergTheory.CuspFormTwists (ind_tw)
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n : ℕ}
theorem gam_data' (C : CycExt k k' 2 s σ η) {hn : 0 < n} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} {c} (h : IsCyclicBaseChangePair C.le η 2 hn ρ T c) :
    ∃ (x y : ℂ → ℂ) (x' y' : ℕ → ℂ → ℂ), (∀ j : ℕ, (ρ.tw (η.pow j)).Unitary) ∧ RankinSelbergTheory.Gam T (Hecke.one k').cusp x y ∧ (∀ j : ℕ, RankinSelbergTheory.Gam (ρ.tw (η.pow j)) (Hecke.one k).cusp (x' j) (y' j)) ∧
      ∀ s, (∏ᶠ v, c v) * x s * ∏ j ∈ Finset.range 2, y' j s = (∏ j ∈ Finset.range 2, x' j s) * y s := by
  have uρ := h.1
  have uT := h.2.1
  have FE := RankinSelbergTheory.Main.fe
  obtain ⟨x, y, hab⟩ := FE k' n 1 T (Hecke.one k').cusp hn one_pos uT BaseChangeAndInduction.Ar.one_unitary
  have hxy := hab T (Hecke.one k').cusp uT BaseChangeAndInduction.Ar.one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have ut : ∀ j : ℕ, (ρ.tw (η.pow j)).Unitary := fun j => uρ.tw ((Hecke.unitary_iff _).2 fun a => by
    show ‖((η.χ a ^ (j : ℤ) : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, quadraticChar_unitary C, one_zpow])
  have ex : ∀ j : ℕ, ∃ x' y' : ℂ → ℂ, RankinSelbergTheory.Gam (ρ.tw (η.pow j)) (Hecke.one k).cusp x' y' := fun j => by
    obtain ⟨a₀, b₀, h'⟩ := FE k n 1 (ρ.tw (η.pow j)) (Hecke.one k).cusp hn one_pos (ut j) BaseChangeAndInduction.Ar.one_unitary
    exact ⟨a₀, b₀, h' _ _ (ut j) BaseChangeAndInduction.Ar.one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
  choose x' y' hG using ex
  refine ⟨x, y, x', y', ut, hxy, hG, h.2.2.2.2.2.2.2 x y x' y' (by rw [heckeCharCompNorm_one, Hecke.one_cusp_twist]; exact hxy) fun j _ => ?_⟩
  rw [Hecke.one_cusp_twist]; exact hG j
theorem ind_eta' (C : CycExt k k' 2 s σ η) (b : Bool) : RankinSelbergTheory.Ind (η.pow b.toNat).cusp (fun _ _ => b.toNat) 0 0 0 := by
  refine ind_gen _ b (fun w y => ?_) fun w z => ?_
  · have e2 : (η.pow b.toNat).re w y = η.re w y ^ (b.toNat : ℤ) := by simp [Hecke.re, Hecke.pow]
    rw [e2]
    cases b
    · simp [chR]
    · simpa using QuadraticCharacterInduction.eta_re C w y
  · show η.co w z ^ (b.toNat : ℤ) = 1
    rw [eta_co C, one_zpow]
theorem ind_one : RankinSelbergTheory.Ind (Hecke.one k).cusp (fun _ _ => (false).toNat) 0 0 0 :=
  ind_gen _ false (fun w y => by simp [Hecke.re, Hecke.one, chR]) fun w z => by simp [Hecke.co, Hecke.one]
theorem prodc (hx : TotallyRealFunctoriality.MbX) (C : CycExt k k' 2 s σ η) {hn : 0 < n} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} {c}
    (h : IsCyclicBaseChangePair C.le η 2 hn ρ T c) (hi : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl C.le))) {e u l z} (iρ : RankinSelbergTheory.Ind ρ e u l z) :
    ∏ᶠ v, c v = I ^ (Fintype.card (RP k) * n) := by
  have uT := h.2.1
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
  obtain ⟨a, t, -, -, -, ma, mt, bij⟩ := mix_ix' C
  have sm := abs_re_complexParameter_lt_half RankinSelbergTheory.Main.ms hn T uT AT pT
  obtain ⟨R, Cx, -⟩ := t_all hi ma mt bij pT sm iρ
  obtain ⟨x, y, x', y', ut, hxy, hG, H⟩ := gam_data' C h
  have : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have i1' : RankinSelbergTheory.Ind (Hecke.one k').cusp _ _ _ _ := AutomorphicTensorProduct.Ar.sgn_one (k := k')
  have ET := hx k' n 1 T (Hecke.one k').cusp _ _ _ _ _ _ _ _ x y hn one_pos uT BaseChangeAndInduction.Ar.one_unitary iT i1' hxy
  have E0 := hx k n 1 _ (Hecke.one k).cusp _ _ _ _ _ _ _ _ (x' 0) (y' 0) hn one_pos (ut 0) BaseChangeAndInduction.Ar.one_unitary
    (ind_tw iρ (ind_eta' C false)) ind_one (hG 0)
  have E1 := hx k n 1 _ (Hecke.one k).cusp _ _ _ _ _ _ _ _ (x' 1) (y' 1) hn one_pos (ut 1) BaseChangeAndInduction.Ar.one_unitary
    (ind_tw iρ (ind_eta' C true)) ind_one (hG 1)
  let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
  let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
  refine const_eq (GT := fun s => ∏ w, ∏ i, gC (lT w i) (zT w i) s)
    (G0 := fun s => (∏ w, ∏ i, gR (e w i) (u w i) s) * ∏ w, ∏ i, gC (l w i) (z w i) s)
    (G1 := fun s => (∏ w, ∏ i, gR (e w i + 1) (u w i) s) * ∏ w, ∏ i, gC (l w i) (z w i) s) hxy.2.1 hxy.2.2.2.1 (fun j => (hG j).2.1)
    (fun j => (hG j).2.2.2.1) (ET.trans (MeromorphicEq.of_eq fun s => ?_)) (E0.trans (MeromorphicEq.of_eq fun s => ?_)) (E1.trans (MeromorphicEq.of_eq fun s => ?_))
    (IsMeromorphicNowhereLocallyZero.prod _ fun w _ => IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_complexGammaFactor _ _) ?_ H
  · simp [TotallyRealFunctoriality.gP, lT, zT]
  · simp [TotallyRealFunctoriality.gP]
  · simp [TotallyRealFunctoriality.gP]
  · have s1 : ∀ s, ((∏ w, ∏ i, gR (e w i) (u w i) s) * ∏ w, ∏ i, gC (l w i) (z w i) s) *
        ((∏ w, ∏ i, gR (e w i + 1) (u w i) s) * ∏ w, ∏ i, gC (l w i) (z w i) s) =
        I ^ (Fintype.card (RP k) * n) * ((∏ w, ∏ i, gC 0 (u w i) s) * ∏ w, ∏ j : Fin 2, ∏ i, gC (l w i) (z w i) s) := fun s => by
      have a1 : (∏ w, ∏ i, gR (e w i) (u w i) s) * ∏ w, ∏ i, gR (e w i + 1) (u w i) s =
          I ^ (Fintype.card (RP k) * n) * ∏ w, ∏ i, gC 0 (u w i) s := by
        simp only [← Finset.prod_mul_distrib, realGamma_mul_succ_eq_I_mul_complexGamma]
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        rw [mul_comm n]
      have a2 : ∏ w, ∏ j : Fin 2, ∏ i, gC (l w i) (z w i) s = (∏ w, ∏ i, gC (l w i) (z w i) s) * ∏ w, ∏ i, gC (l w i) (z w i) s := by
        simp only [Fin.prod_univ_two, Finset.prod_mul_distrib]
      rw [a2]
      linear_combination (∏ w, ∏ i, gC (l w i) (z w i) s) * (∏ w, ∏ i, gC (l w i) (z w i) s) * a1
    refine (MeromorphicEq.of_eq s1).trans (MeromorphicEq.mul MeromorphicEq.rfl ?_)
    refine MeromorphicEq.trans ?_ (MeromorphicEq.of_eq fun s => (split_prod bij fun w => ∏ i, gC (lT w i) (zT w i) s).symm)
    refine MeromorphicEq.mul (MeromorphicEq.prod _ fun v _ => ?_) (MeromorphicEq.prod _ fun w _ => MeromorphicEq.prod _ fun j _ => ?_)
    · refine rel_F ((shiftedParameters_zero_weight _).trans (R v).1.symm) ((normPower_zero _).trans (R v).2.symm)
    · have so := embeddingSign_eq_one_or_neg_one (t w j) (pl (t w j))
      refine (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun i _ => (complexGamma_sign_mul so _ _ s).symm).trans ?_
      exact rel_F (Cx w j).1.symm (Cx w j).2.symm
end UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction TotallyRealFunctoriality.InductionCentralCharacter MixedSignatureInduction
open UnitaryWhittaker.ArchimedeanExponentAgreement (eB kB realPlaceHalfIndexParameter blockData_blockWeight parity_blockWeight cen_of sum_blockSign sum_blockParameter blockCenter_eq_apply_halfIndex)
theorem archOm (hx : TotallyRealFunctoriality.MbX) (hB : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation) (hi : UnitaryWhittaker.InfinitesimalCharacterBaseChange) : QuadraticArchimedeanCompatibility := by
  intro k k' _ _ d s σ η C hp hd hc
  subst hd
  have := hc
  intro b n hn ub hrk
  have : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨AB, iB, pB⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 b.f
  let lB : CP k' → Fin b.rk → ℤ := fun w i => (AB w i).1
  let zB : CP k' → Fin b.rk → ℂ := fun w i => (AB w i).2
  have msB := abs_re_complexParameter_lt_half RankinSelbergTheory.Main.ms b.2 b.f ub AB pB
  obtain ⟨α, a0, a1, aB⟩ := ex_alpha (fun p : CP k' × Fin b.rk => (AB p.1 p.2).2.re) fun p => msB p.1 p.2
  have aB' : ∀ w i, |(zB w i).re| ≤ α := fun w i => aB (w, i)
  have ccg := fun v hv => cc_good BaseChangeAndInduction.Main.glob AutomorphicTensorProduct.places C b v hv
  obtain ⟨a, t, ha, hne, ht, ma, mt, bij⟩ := mix_ix' C
  let lR : RP k → Fin b.rk → ℤ := fun v i => lB (pl (a v)) i
  let zR : RP k → Fin b.rk → ℂ := fun v i => zB (pl (a v)) i
  let e₁ : Fin (n + 1) ≃ Fin 2 × Fin b.rk := (finCongr hrk).trans finProdFinEquiv.symm
  let W : CP k → Fin 2 → CP k' := fun u i => pl (t u i)
  let l₀ : CP k → Fin (n + 1) → ℤ := fun u x => TotallyRealFunctoriality.InductionCentralCharacter.sg (t u (e₁ x).1) (W u (e₁ x).1) * lB (W u (e₁ x).1) (e₁ x).2
  let z₀ : CP k → Fin (n + 1) → ℂ := fun u x => zB (W u (e₁ x).1) (e₁ x).2
  let c₀ : ArchimedeanWhittakerTheory.Par k (n + 1) := ((realPlaceHalfIndexParameter hrk zR).1, z₀)
  have cnb : ∀ w i, (ArchimedeanWhittakerTheory.R.cn (kB hrk lR) c₀).1 w i = zR w (UnitaryWhittaker.ArchimedeanExponentAgreement.hf hrk i) := fun w i => blockCenter_eq_apply_halfIndex hrk lR zR w i
  have sbp : ∀ w, ∑ i, (ArchimedeanWhittakerTheory.R.bp (kB hrk lR) c₀).1 w i = 2 * ∑ h, zR w h := fun w => sum_blockParameter hrk lR zR w
  obtain ⟨𝒲, fam, H⟩ := hB k n (eB hrk lR) l₀ (kB hrk lR) c₀ α (datumCentralCharacter₂ C.le η b) hn (datumCentralCharacter_unitary C b ub) (blockData_blockWeight hrk lR) (parity_blockWeight hrk lR)
    (fun i => ⟨fun w => by rw [cnb]; exact aB' _ _, fun w => aB' _ _⟩) a1
    (cen_of _ _ _ _ (fun w x => by
      rw [sum_blockSign hrk lR w, sbp w]
      exact datumCentralCharacter_realComponent_of_parC C b AB pB w (a w) (ha w) x) fun w x => datumCentralCharacter_complexComponent_of_parC C b AB pB w (t w) (hne w) (ht w) e₁ x)
  refine ⟨datumCentralCharacter₂ C.le η b, 𝒲, α, 1, datumCentralCharacter_unitary C b ub, fam, a0, a1, one_ne_zero, ccg, fun ρ T cc x y hGB hT hxy => ?_⟩
  have uρ := hGB.1
  have uT := hGB.2.1
  have hW := hGB.2.2.1
  obtain ⟨e₂, u₂, l₂, z₂, g, iρ, hg, fe⟩ := H ρ uρ hT
  have hinf : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl C.le)) := fun φ => by
    have uA : AutomorphicTensorProduct.Unit {cf ρ hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uρ
    have uB : AutomorphicTensorProduct.Unit {cf T hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uT
    simpa [isobaricInfinitesimalCharacter] using hi k k' 2 s σ η C hp rfl hc _ _ uA uB hW φ
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
  obtain ⟨R, Cx, Tm⟩ := t_all hinf ma mt bij pT (abs_re_complexParameter_lt_half RankinSelbergTheory.Main.ms hn T uT AT pT) iρ
  let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
  let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
  have exy : MeromorphicEq (x / y) fun s => ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s :=
    (hx k' n b.rk T b.f _ _ _ _ _ _ _ _ x y hn b.2 uT ub iT iB hxy).trans (MeromorphicEq.of_eq fun s => gP_eq_prod_gC _ _ _ _ _ _ _ _ s)
  refine finish (κ := ∏ _w : RP k, ∏ _h : Fin b.rk, ∏ _j : Fin n, I) fe (fun s h1 h2 => G_cont lT zT lB zB (Tm hT) aB' s h1 h2) ?_
    hxy.1 hxy.2.1 hxy.2.2.2.1 exy ?_
  · refine hg.trans ((gammaFactor_blockDatum_mixed_signature hrk lR zR l₀ z₀ e₂ u₂ l₂ z₂).trans ?_)
    have s1 : ∀ s u, ∏ i, ∏ j, gC (l₀ u i + l₂ u j) (z₀ u i + z₂ u j) s =
        ∏ q : Fin 2, ∏ i, ∏ j, gC (TotallyRealFunctoriality.InductionCentralCharacter.sg (t u q) (W u q) * lB (W u q) i + l₂ u j) (zB (W u q) i + z₂ u j) s := fun s u => by
      refine (Equiv.prod_comp e₁ fun p : Fin 2 × Fin b.rk =>
        ∏ j, gC (TotallyRealFunctoriality.InductionCentralCharacter.sg (t u p.1) (W u p.1) * lB (W u p.1) p.2 + l₂ u j) (zB (W u p.1) p.2 + z₂ u j) s).trans ?_
      exact Fintype.prod_prod_type _
    have A : MeromorphicEq (fun s => ∏ w, ∏ h, ∏ j, gC (lR w h) (zR w h + u₂ w j) s)
        fun s => ∏ v, ∏ j, ∏ i, gC (lT (pl (a v)) j + lB (pl (a v)) i) (zT (pl (a v)) j + zB (pl (a v)) i) s :=
      MeromorphicEq.prod _ fun v _ => term_r _ _ _ _ _ (R v).1 (R v).2
    have B : MeromorphicEq (fun s => ∏ w, ∏ i, ∏ j, gC (l₀ w i + l₂ w j) (z₀ w i + z₂ w j) s)
        fun s => ∏ u, ∏ q, ∏ j, ∏ i, gC (lT (W u q) j + lB (W u q) i) (zT (W u q) j + zB (W u q) i) s := by
      refine (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun u _ => s1 s u).trans ?_
      exact MeromorphicEq.prod _ fun u _ => MeromorphicEq.prod _ fun q _ =>
        term_c (embeddingSign_eq_one_or_neg_one (t u q) (W u q)) _ _ _ _ _ _ (Cx u q).1.symm (Cx u q).2.symm
    refine ((MeromorphicEq.mul MeromorphicEq.rfl A).mul B).trans (MeromorphicEq.of_eq fun s => ?_)
    rw [split_prod bij fun w => ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s, mul_assoc]
  · rw [prodc hx C hGB hinf iρ, one_mul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    ring
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
