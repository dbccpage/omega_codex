import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem eulerPoly_tensor_sum_left {ι : Type*} (s : Finset ι) (X : ι → Multiset ℂ) (Y : Multiset ℂ) :
    eulerPolynomial₂ (tens (∑ i ∈ s, X i) Y) = ∏ i ∈ s, eulerPolynomial₂ (tens (X i) Y) := by
  induction s using Finset.induction_on with
  | empty => simp [tens, eulerPolynomial₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, tens, Multiset.add_bind, eulerPoly_multiset_add, ← ih]; rfl
theorem eulerPoly_tensor_sum_right {ι : Type*} (s : Finset ι) (X : Multiset ℂ) (Y : ι → Multiset ℂ) :
    eulerPolynomial₂ (tens X (∑ i ∈ s, Y i)) = ∏ i ∈ s, eulerPolynomial₂ (tens X (Y i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tens, eulerPolynomial₂]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, ← eulerPoly_multiset_add]
    congr 1; simp only [tens, Multiset.map_add, Multiset.bind_add]
theorem map_sum' {ι : Type*} (s : Finset ι) (X : ι → Multiset ℂ) (f : ℂ → ℂ) :
    (∑ i ∈ s, X i).map f = ∑ i ∈ s, (X i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]
theorem prod_sum' {ι : Type*} (s : Finset ι) (X : ι → Multiset ℂ) : (∑ i ∈ s, X i).prod = ∏ i ∈ s, (X i).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.prod_add, ih]
theorem nthRoots_one' (a : ℂ) : nthRoots 1 a = {a} := by
  simp [nthRoots, pow_one, roots_X_sub_C]
theorem bind_one (T : Multiset ℂ) : T.bind (nthRoots 1) = T := by
  simp only [nthRoots_one']; rw [Multiset.bind_singleton, Multiset.map_id']
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem isobaricSatake_ne_zero (hG : Glob) {K : Fld} [NumberField K] (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (h : ∀ π ∈ A, (π.f.loc v).Sph) :
    ∀ a ∈ satI A v, a ≠ 0 := fun a ha => by
  obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 ha
  exact SupportCharacterSeparation.sat_ne hG π.f π.2 (h π hπ) a ha
theorem S_formula (hG : Glob) (C : CycExt k k' d s σ η) (A : Isob k) (A' : Isob k') (v : AutomorphicTensorProduct.Pl k)
    (hW : eulerPolynomial₂ (satI A v) = ∏ᶠ w ∈ {w | und C.le w = v}, expand ℂ (fd C.le w) (eulerPolynomial₂ (satI A' w)))
    (h1 : ∀ w ∈ ov C.le v, ∀ β ∈ A', (β.f.loc w).Sph) (h2 : ∀ π ∈ A, (π.f.loc v).Sph) :
    satI A v = ∑ w ∈ ov C.le v, (satI A' w).bind (nthRoots (fd C.le w)) := by
  have hS : {w | und C.le w = v} = ((ov C.le v : Finset (AutomorphicTensorProduct.Pl k')) : Set (AutomorphicTensorProduct.Pl k')) := by ext w; simp [mem_placesOver₇]
  rw [hS, finprod_mem_coe_finset] at hW
  simp only [expand_eulerPoly (BaseChangeAndInduction.fd_pos C.le _)] at hW
  rw [← eulerPoly_finset_sum₂] at hW
  refine SupportCharacterSeparation.eul_inj (isobaricSatake_ne_zero hG A v h2) (fun a ha => ?_) hW
  obtain ⟨w, hw, ha⟩ := Multiset.mem_sum.1 ha
  obtain ⟨t, ht, ha⟩ := Multiset.mem_bind.1 ha
  exact roots_ne (BaseChangeAndInduction.fd_pos C.le _) (isobaricSatake_ne_zero hG A' w (h1 w hw) t ht) ha
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem all_sph (hG : Glob) {K : Fld} [NumberField K] (A : Isob K) : ∀ᶠ u in cofinite, ∀ π ∈ A, (π.f.loc u).Sph :=
  ((Filter.eventually_all_finset A.toFinset).2 fun π _ => glob_sph hG π).mono fun v hv π hπ =>
    hv π (Multiset.mem_toFinset.2 hπ)
theorem unitary_weakInduction (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (A : Isob k) (A' : Isob k') (uA' : AutomorphicTensorProduct.Unit A') (hW : IsWeakAutomorphicInduction C.le A' A) : AutomorphicTensorProduct.Unit A := by
  have g1 : ∀ᶠ v in cofinite, ∀ w ∈ ov C.le v, ∀ β ∈ A', (β.f.loc w).Sph := eventually_forall_placesOver₂ C.le (all_sph hG A')
  refine isobaricUnitarityCriterion_of_bounds hP hG hE k A _ (extensionFieldPairs C A' uA') ?_ ?_
  · filter_upwards [g1, all_sph hG A, LocalCoefficients.BaseChangeRankOne.unr_ae η, hW] with v h1 h2 h3 h4
    rw [eul_eq_expand_eulerPolynomial_conjugates hG hE C A' uA' v h1, S_formula hG C A A' v h4 h1 h2]
    rcases place_cases hPl C hd v h3 with ⟨e1, -, -, hf⟩ | ⟨w, hw, hf, -⟩
    · have hs : SplitIn C.le v := (hPl k k' d s σ η C hd v).2.1.2 e1
      have hf' : ∀ j, ∀ w ∈ ov C.le v, fd C.le (below (σ ^ j).toRingHom w) = 1 := fun j w hw =>
        hf _ (mem_placesOver₇.2 ((placeUnder_below_generator_pow C j w).trans (mem_placesOver₇.1 hw)))
      have eS : ∑ w ∈ ov C.le v, (satI A' w).bind (nthRoots (fd C.le w)) = ∑ w ∈ ov C.le v, satI A' w :=
        Finset.sum_congr rfl fun w hw => by rw [hf w hw, bind_one]
      have eL : eulerPolynomial₂ (tens (∑ w ∈ ov C.le v, satI A' w) ((∑ w ∈ ov C.le v, satI A' w).map (starRingEnd ℂ))) =
          ∏ w ∈ ov C.le v, ∏ w' ∈ ov C.le v, eulerPolynomial₂ (tens (satI A' w) ((satI A' w').map (starRingEnd ℂ))) := by
        rw [map_sum', eulerPoly_tensor_sum_left]; exact Finset.prod_congr rfl fun w _ => eulerPoly_tensor_sum_right _ _ _
      have eR : ∏ j ∈ Finset.range d, ∏ w ∈ ov C.le v, expand ℂ (fd C.le (below (σ ^ j).toRingHom w))
          (eulerPolynomial₂ (tens (satI A' (below (σ ^ j).toRingHom w)) ((satI A' w).map (starRingEnd ℂ)))) =
          ∏ w' ∈ ov C.le v, ∏ w ∈ ov C.le v, eulerPolynomial₂ (tens (satI A' w') ((satI A' w).map (starRingEnd ℂ))) := by
        rw [Finset.prod_comm]
        refine (Finset.prod_congr rfl fun w hw => ?_).trans Finset.prod_comm
        rw [← prod_orbit C hd v hs w hw (fun w' => eulerPolynomial₂ (tens (satI A' w') ((satI A' w).map (starRingEnd ℂ))))]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hf' j w hw, expand_one]
      rw [eS, eL, eR]
    · rw [hw, Finset.sum_singleton, hf]
      have eR : ∏ j ∈ Finset.range d, ∏ w' ∈ ({w} : Finset (AutomorphicTensorProduct.Pl k')), expand ℂ (fd C.le (below (σ ^ j).toRingHom w'))
          (eulerPolynomial₂ (tens (satI A' (below (σ ^ j).toRingHom w')) ((satI A' w').map (starRingEnd ℂ)))) =
          (expand ℂ d (eulerPolynomial₂ (tens (satI A' w) ((satI A' w).map (starRingEnd ℂ))))) ^ d := by
        calc _ = ∏ j ∈ Finset.range d, expand ℂ d (eulerPolynomial₂ (tens (satI A' w) ((satI A' w).map (starRingEnd ℂ)))) :=
              Finset.prod_congr rfl fun j _ => by rw [Finset.prod_singleton, below_inert C v w hw j, hf]
          _ = _ := by rw [Finset.prod_const, Finset.card_range]
      rw [eR]
      apply Polynomial.funext; intro x
      rw [inert_roots hd.pos, eval_pow, expand_eval]
  · filter_upwards [g1, all_sph hG A, hW] with v h1 h2 h4
    rw [S_formula hG C A A' v h4 h1 h2, prod_sum', norm_prod]
    exact Finset.prod_eq_one fun w hw => by rw [norm_bind (BaseChangeAndInduction.fd_pos C.le w), norm_unit hG hE A' uA' w (h1 w hw)]
end BaseChangeAndInduction.UnitarityOfLifts
namespace BaseChangeAndInduction
theorem weakLiftUnitarity_of_exponentBounds (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) : WeakLiftUnitarity := by
  intro k k' _ _ d s σ η C hd A A'
  exact ⟨fun uA hW => UnitarityOfLifts.unitary_weakBaseChange hP hG hE hPl C hd A A' uA hW, fun uA' hW => UnitarityOfLifts.unitary_weakInduction hP hG hE hPl C hd A A' uA' hW⟩
end BaseChangeAndInduction
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem inert_roots2 {d : ℕ} (hd : 0 < d) (T U : Multiset ℂ) (x : ℂ) :
    (eulerPolynomial₂ (tens (T.bind (nthRoots d)) ((U.bind (nthRoots d)).map (starRingEnd ℂ)))).eval x =
      ((eulerPolynomial₂ (tens T (U.map (starRingEnd ℂ)))).eval (x ^ d)) ^ d := by
  simp only [eulerPoly_tensor, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_one, eval_mul, eval_C,
    eval_X, Multiset.map_bind, Multiset.prod_bind]
  rw [← Multiset.prod_map_pow]
  congr 1; refine Multiset.map_congr rfl fun t _ => ?_
  rw [Multiset.prod_map_prod_map, ← Multiset.prod_map_pow]
  congr 1; refine Multiset.map_congr rfl fun u _ => ?_
  rw [← roots_pair hd t u x, Multiset.prod_map_prod_map]
theorem roots_one {d : ℕ} (hd : 0 < d) (t b x : ℂ) :
    ((nthRoots d t).map fun a => 1 - a * b * x).prod = 1 - t * b ^ d * x ^ d := by
  obtain ⟨ζ, α, hζ, hα, e⟩ := SupportCharacterSeparation.roots_ex hd t
  rw [e, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  have e2 : ∀ i, (fun a => 1 - a * b * x) ((fun x => ζ ^ x * α) i) = 1 - ζ ^ i * (α * b * x) := fun i => by simp; ring
  simp only [Function.comp_def, e2]
  rw [prim_prod hζ hd, mul_pow, mul_pow, hα]
theorem roots_left {d : ℕ} (hd : 0 < d) (T U : Multiset ℂ) (x : ℂ) :
    (eulerPolynomial₂ (tens (T.bind (nthRoots d)) U)).eval x = (eulerPolynomial₂ (tens T (U.map (· ^ d)))).eval (x ^ d) := by
  simp only [eulerPoly_tensor, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_one, eval_mul, eval_C,
    eval_X, Multiset.map_bind, Multiset.prod_bind]
  congr 1; refine Multiset.map_congr rfl fun t _ => ?_
  rw [Multiset.prod_map_prod_map]
  congr 1; refine Multiset.map_congr rfl fun b _ => ?_
  exact roots_one hd t b x
theorem single_id {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (S : Multiset ℂ) :
    ∏ j ∈ Finset.range d, eulerPolynomial₂ (S.map (· * ζ ^ j)) = expand ℂ d (eulerPolynomial₂ (S.map (· ^ d))) := by
  apply Polynomial.funext; intro x
  rw [eval_prod, expand_eval]
  simp only [eval_eulerPoly, Multiset.map_map, Function.comp_def]
  rw [Finset.prod_eq_multiset_prod, Multiset.prod_map_prod_map]
  congr 1; refine Multiset.map_congr rfl fun a _ => ?_
  rw [← Finset.prod_eq_multiset_prod]
  have e : ∀ j, 1 - a * ζ ^ j * x = 1 - ζ ^ j * (a * x) := fun j => by ring
  simp only [e]
  rw [prim_prod hζ hd, mul_pow]
theorem eulerPoly_nsmul₂ (n : ℕ) (T : Multiset ℂ) : eulerPolynomial₂ (n • T) = eulerPolynomial₂ T ^ n := by
  induction n with
  | zero => simp [eulerPolynomial₂]
  | succ n ih => rw [succ_nsmul, eulerPoly_multiset_add, ih, pow_succ]
theorem sum_const_range (d : ℕ) (T : Multiset ℂ) : ∑ _j ∈ Finset.range d, T = d • T := by
  rw [Finset.sum_const, Finset.card_range]
theorem poly_root {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (p q : ℂ[X]) (h : p ^ d = q ^ d)
    (hp : p.eval 0 = 1) (hq : q.eval 0 = 1) : p = q := by
  have hC : IsPrimitiveRoot (C ζ) d := hζ.map_of_injective (Polynomial.C_injective)
  have e := congrArg (Polynomial.eval p) (X_pow_sub_C_eq_prod hC hd (rfl : q ^ d = q ^ d))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at e
  rw [h, sub_self] at e
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 e.symm
  have hpi : p = C ζ ^ i * q := sub_eq_zero.1 hi
  have h0 := congrArg (Polynomial.eval 0) hpi
  rw [eval_mul, eval_pow, eval_C, hp, hq, mul_one] at h0
  rw [hpi, ← map_pow, ← h0, map_one, one_mul]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k K : Fld} [NumberField k] [NumberField K]
def isobaricPairFamily (h : k ≤ K) (X Y : Isob K) (hX : AutomorphicTensorProduct.Unit X) (hY : AutomorphicTensorProduct.Unit Y) : X.toEnumFinset × Y.toEnumFinset → UnitaryCuspFormPair k :=
  fun i => @UnitaryCuspFormPair.mk k K _ h i.1.1.1 i.2.1.1 (hX _ (Multiset.mem_of_mem_toEnumFinset i.1.2))
    (hY _ (Multiset.mem_of_mem_toEnumFinset i.2.2))
theorem prod_eulerFactor_isobaricPairFamily (h : k ≤ K) (X Y : Isob K) hX hY (v : AutomorphicTensorProduct.Pl k) :
    ∏ i, (isobaricPairFamily h X Y hX hY i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI X w) (satI Y w))) := by
  have e : ∀ i, (isobaricPairFamily h X Y hX hY i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w)
      (eulerPolynomial₂ (tens (sat (i.1.1.1.f.loc w)) (sat (i.2.1.1.f.loc w)))) := fun i => rfl
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← map_prod, Fintype.prod_prod_type, satI, satI, eulerPoly_tensor_bind, ← enum_prod X]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  exact enum_prod Y (fun y => eulerPolynomial₂ (tens (sat (x.1.1.f.loc w)) (sat (y.f.loc w))))
theorem card_pole_isobaricPairFamily (h : k ≤ K) (X Y : Isob K) hX hY :
    (Finset.univ.filter fun i => (isobaricPairFamily h X Y hX hY i).Pole).card = N X Y := by
  rw [Finset.card_filter, Fintype.sum_prod_type, N]
  rw [← enum_sum X (fun x => (Y.map fun y => if dualI {x} = {y} then 1 else 0).sum)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← enum_sum Y (fun y => if dualI {x.1.1} = {y} then 1 else 0)]
  exact Finset.sum_congr rfl fun y _ => if_congr Iff.rfl rfl rfl
theorem isobaricInner_sum_right {ι : Type*} (s : Finset ι) (X : Isob K) (Y : ι → Isob K) : ipI X (∑ i ∈ s, Y i) = ∑ i ∈ s, ipI X (Y i) := by
  simp only [ipI, Multiset.count_sum']
  rw [Multiset.sum_map_sum]
theorem isobaric_map_finset_sum {ι : Type*} (s : Finset ι) (Y : ι → Isob K) (f : CF K → CF K) :
    (∑ i ∈ s, Y i).map f = ∑ i ∈ s, (Y i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]
theorem isobaricSatake_sum₂ {ι : Type*} (s : Finset ι) (Y : ι → Isob K) (w : AutomorphicTensorProduct.Pl K) :
    satI (∑ i ∈ s, Y i) w = ∑ i ∈ s, satI (Y i) w := by
  induction s using Finset.induction_on with
  | empty => simp [satI]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, satI, Multiset.add_bind, ← satI, ← satI, ih]
theorem isobaricSatake_map_dual (hG : Glob) (hE : LocalExponentBounds) (X : Isob K) (hX : AutomorphicTensorProduct.Unit X) (w : AutomorphicTensorProduct.Pl K) (hs : ∀ π ∈ X, (π.f.loc w).Sph) :
    satI (X.map D) w = (satI X w).map (starRingEnd ℂ) := by
  rw [satI, satI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π hπ => ?_
  show sat (π.f.dual.loc w) = _
  rw [(sat_dual hG hE π.f π.2 (hX π hπ) w (hs π hπ)).2, sat_conj hE π.f π.2 (hX π hπ) w (hs π hπ)]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem isobaricSatake_twist_pow (hG : Glob) (A : Isob k) (j : ℕ) (v : AutomorphicTensorProduct.Pl k) (h1 : ∀ π ∈ A, (π.f.loc v).Sph)
    (h2 : ∀ π ∈ twI (η.pow (j : ℤ)) A, (π.f.loc v).Sph) :
    satI (twI (η.pow (j : ℤ)) A) v = (satI A v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) := by
  rw [satI, satI, twI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π hπ => ?_
  have s2 := h2 _ (Multiset.mem_map_of_mem _ hπ)
  show sat ((π.f.tw (η.pow (j : ℤ))).loc v) = _
  rw [SupportCharacterSeparation.sat_tw hG π.f π.2 (η.pow (j : ℤ)) (h1 π hπ) s2]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [loc_pow]
theorem sph_tw (hG : Glob) (A : Isob k) (d : ℕ) :
    ∀ᶠ v in cofinite, ∀ j ∈ Finset.range d, ∀ π ∈ twI (η.pow (j : ℤ)) A, (π.f.loc v).Sph :=
  (Filter.eventually_all_finset _).2 fun j _ => all_sph hG _
theorem isobaricSatake_twistOrbitSum (hG : Glob) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (h1 : ∀ π ∈ A, (π.f.loc v).Sph)
    (h2 : ∀ j ∈ Finset.range d, ∀ π ∈ twI (η.pow (j : ℤ)) A, (π.f.loc v).Sph) :
    satI (twistOrbitSum η d A) v = ∑ j ∈ Finset.range d, (satI A v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) := by
  rw [twistOrbitSum, isobaricSatake_sum₂]
  exact Finset.sum_congr rfl fun j hj => isobaricSatake_twist_pow hG A j v h1 (h2 j hj)
theorem below_id' (w : AutomorphicTensorProduct.Pl k') : below (RingHom.id k') w = w :=
  BaseChangeAndInduction.below_eq.2 (Ideal.ext fun x => Iff.rfl)
theorem sig_pow_d (C : CycExt k k' d s σ η) (hd : d.Prime) : σ ^ d = 1 := by
  rw [← (AutomorphicTensorProduct.cycN' C hd).ord]; exact pow_orderOf_eq_one σ
theorem below_back (C : CycExt k k' d s σ η) (hd : d.Prime) (j : ℕ) (hj : j ≤ d) (w : AutomorphicTensorProduct.Pl k') :
    below (σ ^ j).toRingHom (below (σ ^ (d - j)).toRingHom w) = w := by
  rw [← BaseChangeAndInduction.below_comp]
  have : (σ ^ (d - j)).toRingHom.comp (σ ^ j).toRingHom = RingHom.id k' := RingHom.ext fun x => by
    show (σ ^ (d - j)) ((σ ^ j) x) = x
    rw [show (σ ^ (d - j)) ((σ ^ j) x) = (σ ^ (d - j) * σ ^ j) x from rfl, ← pow_add, Nat.sub_add_cancel hj,
      sig_pow_d C hd]; rfl
  rw [this, below_id']
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem isobaricSatake_conj_below (hG : Glob) (hE : LocalExponentBounds) (τ : k' ≃+* k') (B' : Isob k') (uB' : AutomorphicTensorProduct.Unit B') (x : AutomorphicTensorProduct.Pl k')
    (hs : ∀ β ∈ B', (β.f.loc x).Sph) : satI (cjI τ B') (below τ.toRingHom x) = satI B' x := by
  rw [satI, satI, cjI, Multiset.bind_map]
  exact Multiset.bind_congr fun β hβ => (spherical_and_satake_conj_below hG hE β.f β.2 (uB' β hβ) τ x (hs β hβ)).2
theorem sum_shift {M : Type*} [AddCancelCommMonoid M] (f : ℕ → M) (d : ℕ) (h : f d = f 0) :
    ∑ j ∈ Finset.range d, f (d - j) = ∑ j ∈ Finset.range d, f j := by
  have e1 : ∑ j ∈ Finset.range d, f (d - j) = ∑ j ∈ Finset.range d, f (d - 1 - j + 1) :=
    Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hj; congr 1; omega
  rw [e1, Finset.sum_range_reflect (fun i => f (i + 1)) d]
  have a := Finset.sum_range_succ f d
  have b := Finset.sum_range_succ' f d
  rw [h] at a
  exact add_right_cancel (b.symm.trans a)
theorem isobaricSatake_galoisOrbit (hG : Glob) (hE : LocalExponentBounds) (C : CycExt k k' d s σ η) (hd : d.Prime) (B' : Isob k') (uB' : AutomorphicTensorProduct.Unit B')
    (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') (hw : w ∈ ov C.le v) (hs : ∀ w' ∈ ov C.le v, ∀ β ∈ B', (β.f.loc w').Sph) :
    satI (orb σ d B') w = ∑ j ∈ Finset.range d, satI B' (below (σ ^ j).toRingHom w) := by
  rw [orb, isobaricSatake_sum₂]
  have e : ∀ j ∈ Finset.range d, satI (cjI (σ ^ j) B') w = satI B' (below (σ ^ (d - j)).toRingHom w) := fun j hj => by
    have hj' : j ≤ d := (Finset.mem_range.1 hj).le
    have hx : below (σ ^ (d - j)).toRingHom w ∈ ov C.le v := mem_placesOver₇.2 ((placeUnder_below_generator_pow C _ w).trans (mem_placesOver₇.1 hw))
    conv_lhs => rw [← below_back C hd j hj' w]
    exact isobaricSatake_conj_below hG hE (σ ^ j) B' uB' _ (hs _ hx)
  rw [Finset.sum_congr rfl e]
  refine sum_shift (fun j => satI B' (below (σ ^ j).toRingHom w)) d ?_
  simp only [sig_pow_d C hd, pow_zero]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem isobaricSatake_twist (hG : Glob) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (h1 : ∀ π ∈ A, (π.f.loc v).Sph)
    (h2 : ∀ π ∈ twI η A, (π.f.loc v).Sph) : satI (twI η A) v = (satI A v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ)) := by
  rw [satI, satI, twI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π hπ => SupportCharacterSeparation.sat_tw hG π.f π.2 η (h1 π hπ) (h2 _ (Multiset.mem_map_of_mem _ hπ))
theorem cl_tw (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (A : Isob k) (A' : Isob k')
    (hW : WBC C.le A A') : WBC C.le (twI η A) A' := by
  have g : ∀ᶠ v in cofinite, (∀ π ∈ A, (π.f.loc v).Sph) ∧ (∀ π ∈ twI η A, (π.f.loc v).Sph) ∧ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc v) :=
    (all_sph hG A).and ((all_sph hG _).and (LocalCoefficients.BaseChangeRankOne.unr_ae η))
  filter_upwards [hW, eventually_placeUnder₂ C.le g] with w hw ⟨h1, h2, h3⟩
  rw [hw, isobaricSatake_twist hG A _ h1 h2, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  have hwv : w ∈ ov C.le (und C.le w) := mem_placesOver₇.2 rfl
  rcases place_cases hPl C hd (und C.le w) h3 with ⟨-, hζ, -, hf⟩ | ⟨w0, hw0, hf, hζ⟩
  · simp only [Function.comp, hζ, mul_one]
  · rw [hw0, Finset.mem_singleton] at hwv
    subst hwv
    simp only [Function.comp, hf, mul_pow, hζ.pow_eq_one, mul_one]
theorem finprod_placeUnder_eq_prod_placesOver {M : Type*} [CommMonoid M] (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) (f : AutomorphicTensorProduct.Pl k' → M) :
    (∏ᶠ (w) (_ : und h w = v), f w) = ∏ w ∈ ov h v, f w := by
  rw [← finprod_mem_coe_finset]
  refine finprod_congr fun w => finprod_congr_Prop (by simp [mem_placesOver₇]) fun _ => rfl
theorem isWeakInduction_twistOrbitSum_of_weakBaseChange (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (A : Isob k) (A' : Isob k')
    (hW : WBC C.le A A') : IsWeakAutomorphicInduction C.le A' (twistOrbitSum η d A) := by
  filter_upwards [all_sph hG A, sph_tw (η := η) hG A d, LocalCoefficients.BaseChangeRankOne.unr_ae η, eventually_forall_placesOver₂ C.le hW] with v h1 h2 h3 h4
  show _ = ∏ᶠ (w) (_ : und C.le w = v), _
  rw [isobaricSatake_twistOrbitSum hG A v h1 h2, finprod_placeUnder_eq_prod_placesOver, eulerPoly_finset_sum₂]
  rcases place_cases hPl C hd v h3 with ⟨-, hζ, hc, hf⟩ | ⟨w, hw, hf, hζ⟩
  · have eR : ∏ w ∈ ov C.le v, expand ℂ (fd C.le w) (eulerPolynomial₂ (satI A' w)) = eulerPolynomial₂ (satI A v) ^ d := by
      rw [Finset.prod_congr rfl fun w hw => by rw [h4 w hw, mem_placesOver₇.1 hw, hf w hw, expand_one]]
      simp only [pow_one, Multiset.map_id']
      rw [Finset.prod_const, hc]
    rw [eR]
    simp only [hζ, one_pow, mul_one, Multiset.map_id']
    rw [Finset.prod_const, Finset.card_range]
  · have hw' : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    rw [hw, Finset.prod_singleton, h4 w hw', mem_placesOver₇.1 hw', hf]
    exact single_id hζ hd.pos _
theorem qv_below_ringEquiv (hG : Glob) {K : Fld} [NumberField K] (π : CF K) (τ : K ≃+* K) (w : AutomorphicTensorProduct.Pl K) :
    SymplecticTransfer.qv (below τ.toRingHom w) = SymplecticTransfer.qv w := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hG K π.rk π.f w π.2
  obtain ⟨⟨e, he⟩, -⟩ := h9 τ
  have := BaseChangeAndInduction.q_pull (BaseChangeAndInduction.splE_aut he)
  rw [BaseChangeAndInduction.residueCard_eq_absNorm₇, BaseChangeAndInduction.residueCard_eq_absNorm₇] at this
  simp only [SymplecticTransfer.qv]; exact_mod_cast this.symm
theorem fd_below (hG : Glob) (C : CycExt k k' d s σ η) (π : CF k') (w : AutomorphicTensorProduct.Pl k') :
    fd C.le (below σ.toRingHom w) = fd C.le w := by
  have hq := qv_below_ringEquiv hG π σ w
  simp only [SymplecticTransfer.qv] at hq
  have hn : Ideal.absNorm (below σ.toRingHom w).asIdeal = Ideal.absNorm w.asIdeal := by exact_mod_cast hq
  rw [fd, fd, hn, BaseChangeAndInduction.placeUnder_below_generator C w]
theorem conj_eq_self_of_weakBaseChange₂ (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (C : CycExt k k' d s σ η) (hd : d.Prime) (A : Isob k)
    (A' : Isob k') (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A') : cjI σ A' = A' := by
  by_cases h0 : A' = 0
  · subst h0; rfl
  obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero h0
  refine isobaricStrongMultiplicityOne_of_partialL hP hG k' (cjI σ A') A' (fun β hβ => ?_) uA' ?_
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hβ
    exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (uA' b hb) σ
  have Q : ∀ᶠ w in cofinite, (satI A' w = (satI A (und C.le w)).map (· ^ fd C.le w)) ∧ ∀ β ∈ A', (β.f.loc w).Sph :=
    hW.and (all_sph hG A')
  have Q2 : ∀ᶠ w in cofinite, (satI A' (below σ.toRingHom w) =
      (satI A (und C.le (below σ.toRingHom w))).map (· ^ fd C.le (below σ.toRingHom w))) := by
    have hb := Filter.eventually_cofinite.1 hW
    exact Filter.eventually_cofinite.2 (hb.preimage fun a _ b _ e => BaseChangeAndInduction.below_aut_inj σ e)
  have R : ∀ᶠ w in cofinite, satI (cjI σ A') (below σ.toRingHom w) = satI A' (below σ.toRingHom w) := by
    filter_upwards [Q, Q2] with w ⟨q1, q2⟩ q3
    rw [isobaricSatake_conj_below hG hE σ A' uA' w q2, q3, q1, BaseChangeAndInduction.placeUnder_below_generator C w, fd_below hG C π w]
  have hb := Filter.eventually_cofinite.1 R
  refine Filter.eventually_cofinite.2 ((hb.image (below σ.toRingHom)).subset fun u hu => ?_)
  refine ⟨below (σ ^ (d - 1)).toRingHom u, ?_, ?_⟩
  · have e := below_back C hd 1 hd.one_le u
    rw [pow_one] at e
    simp only [Set.mem_setOf_eq, e]; exact hu
  · have e := below_back C hd 1 hd.one_le u
    rwa [pow_one] at e
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem unitary_isobaricTwist₂ (hG : Glob) {χ : Hecke k} (hχ : UH χ) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (twI χ A) := by
  intro π hπ
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hπ
  exact unitary_twist_of_isUnitaryHeckeCharacter hG a.f a.2 χ hχ (uA a ha)
theorem unitary_twistOrbitSum (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (A : Isob k)
    (uA : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (twistOrbitSum η d A) := by
  intro π hπ
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hπ
  exact unitary_isobaricTwist₂ hG (isUnitaryHeckeCharacter_pow_of_cyclic hPl C hd j) A uA π hj
theorem spherical_of_mem_twistOrbitSum (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (h2 : ∀ j ∈ Finset.range d, ∀ π ∈ twI (η.pow (j : ℤ)) A, (π.f.loc v).Sph) :
    ∀ π ∈ twistOrbitSum η d A, (π.f.loc v).Sph := fun π hπ => by
  obtain ⟨j, hj, hπ'⟩ := Multiset.mem_sum.1 hπ
  exact h2 j hj π hπ'
theorem eulerPoly_sum_map_mul_pow {d : ℕ} (S : Multiset ℂ) (ζ : ℂ) :
    eulerPolynomial₂ (∑ j ∈ Finset.range d, S.map (· * ζ ^ j)) = ∏ j ∈ Finset.range d, eulerPolynomial₂ (S.map (· * ζ ^ j)) := eulerPoly_finset_sum₂ _ _
theorem twistOrbitSum_eq_of_weakBaseChange (hP : RankinSelbergTheory.Part) (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (A B : Isob k) (A' : Isob k') (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (hA : WBC C.le A A') (hB : WBC C.le B A') :
    twistOrbitSum η d A = twistOrbitSum η d B := by
  refine isobaricStrongMultiplicityOne_of_partialL hP hG k _ _ (unitary_twistOrbitSum hG hPl C hd A uA) (unitary_twistOrbitSum hG hPl C hd B uB) ?_
  filter_upwards [all_sph hG A, all_sph hG B, sph_tw (η := η) hG A d, sph_tw (η := η) hG B d, LocalCoefficients.BaseChangeRankOne.unr_ae η,
    eventually_forall_placesOver₂ C.le hA, eventually_forall_placesOver₂ C.le hB] with v a1 b1 a2 b2 h3 ha hb
  refine SupportCharacterSeparation.eul_inj (isobaricSatake_ne_zero hG _ v (spherical_of_mem_twistOrbitSum A v a2)) (isobaricSatake_ne_zero hG _ v (spherical_of_mem_twistOrbitSum B v b2)) ?_
  rw [isobaricSatake_twistOrbitSum hG A v a1 a2, isobaricSatake_twistOrbitSum hG B v b1 b2, eulerPoly_finset_sum₂, eulerPoly_finset_sum₂]
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty C.le v
  have e := (ha w hw).symm.trans (hb w hw)
  rw [mem_placesOver₇.1 hw] at e
  rcases place_cases hPl C hd v h3 with ⟨-, -, -, hf⟩ | ⟨w0, hw0, hf, hζ⟩
  · rw [hf w hw] at e; simp only [pow_one, Multiset.map_id'] at e; rw [e]
  · have : w = w0 := by rw [hw0, Finset.mem_singleton] at hw; exact hw
    subst this
    rw [single_id hζ hd.pos, single_id hζ hd.pos, ← hf, e]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem roots_pow_single {d : ℕ} (hd : 0 < d) (t : ℂ) : (nthRoots d t).map (· ^ d) = d • {t} := by
  obtain ⟨ζ, α, hζ, hα, e⟩ := SupportCharacterSeparation.roots_ex hd t
  rw [e, Multiset.map_map]
  have : ∀ i ∈ (Finset.range d).val, ((· ^ d) ∘ fun x => ζ ^ x * α) i = t := fun i _ => by
    show (ζ ^ i * α) ^ d = t
    rw [mul_pow, hα, ← pow_mul, mul_comm i d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [Multiset.map_congr rfl this, Multiset.map_const', Finset.card_val, Finset.card_range, Multiset.nsmul_singleton]
theorem bind_roots_pow {d : ℕ} (hd : 0 < d) (T : Multiset ℂ) : (T.bind (nthRoots d)).map (· ^ d) = d • T := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih => rw [Multiset.cons_bind, Multiset.map_add, ih, roots_pow_single hd, ← Multiset.singleton_add, nsmul_add]
theorem eval_eulerPoly_map_mul (S : Multiset ℂ) (c x : ℂ) : (eulerPolynomial₂ (S.map (· * c))).eval x = (eulerPolynomial₂ S).eval (c * x) := by
  rw [eval_eulerPoly, eval_eulerPoly, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]; ring
theorem eval_eulerPoly_zero (S : Multiset ℂ) : (eulerPolynomial₂ S).eval 0 = 1 := by
  rw [eval_eulerPoly]; simp
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem sum_orbit {M : Type*} [AddCommMonoid M] (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k)
    (hs : SplitIn C.le v) (w : AutomorphicTensorProduct.Pl k') (hw : w ∈ ov C.le v) (f : AutomorphicTensorProduct.Pl k' → M) :
    ∑ j ∈ Finset.range d, f (below (σ ^ j).toRingHom w) = ∑ w' ∈ ov C.le v, f w' := by
  obtain ⟨e, i⟩ := orbit_split C hd v hs w hw
  rw [← e, Finset.sum_image i]
theorem isUnitaryHeckeCharacter_of_cyclic_prime_degree (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) : UH η := fun a =>
  eta_norm hd.pos (eta_pow hPl C hd) a
theorem weakBaseChange_orbit_of_isWeakInduction (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (A : Isob k) (A' : Isob k') (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hW : IsWeakAutomorphicInduction C.le A' A) :
    WBC C.le A (orb σ d A') ∧ twI η A = A := by
  have g1 : ∀ᶠ v in cofinite, ∀ w ∈ ov C.le v, ∀ β ∈ A', (β.f.loc w).Sph := eventually_forall_placesOver₂ C.le (all_sph hG A')
  constructor
  · have gv := (((hW.and g1).and (all_sph hG A)).and (LocalCoefficients.BaseChangeRankOne.unr_ae η))
    filter_upwards [eventually_placeUnder₂ C.le gv] with w ⟨⟨⟨h4, h1⟩, h2⟩, h3⟩
    have hw : w ∈ ov C.le (und C.le w) := mem_placesOver₇.2 rfl
    rw [isobaricSatake_galoisOrbit hG hE C hd A' uA' _ w hw h1, S_formula hG C A A' _ h4 h1 h2]
    rcases place_cases hPl C hd (und C.le w) h3 with ⟨e1, -, -, hf⟩ | ⟨w0, hw0, hf, -⟩
    · have hs : SplitIn C.le (und C.le w) := (hPl k k' d s σ η C hd _).2.1.2 e1
      rw [sum_orbit C hd _ hs w hw (fun w' => satI A' w'), hf w hw]
      simp only [pow_one, Multiset.map_id']
      exact Finset.sum_congr rfl fun w' hw' => by rw [hf w' hw', bind_one]
    · have : w = w0 := by rw [hw0, Finset.mem_singleton] at hw; exact hw
      subst this
      rw [hw0, Finset.sum_singleton, hf, bind_roots_pow hd.pos, ← sum_const_range]
      exact Finset.sum_congr rfl fun j _ => by rw [below_inert C _ w hw0 j]
  · refine isobaricStrongMultiplicityOne_of_partialL hP hG k _ _ (unitary_isobaricTwist₂ hG (isUnitaryHeckeCharacter_of_cyclic_prime_degree hPl C hd) A uA) uA ?_
    filter_upwards [hW, g1, all_sph hG A, all_sph hG (twI η A), LocalCoefficients.BaseChangeRankOne.unr_ae η] with v h4 h1 h2 h2' h3
    rw [isobaricSatake_twist hG A v h2 h2']
    rcases place_cases hPl C hd v h3 with ⟨-, hζ, -, -⟩ | ⟨w, hw, hf, hζ⟩
    · rw [hζ]; simp
    · refine SupportCharacterSeparation.eul_inj (fun a ha => ?_) (isobaricSatake_ne_zero hG A v h2) (Polynomial.funext fun x => ?_)
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
        exact mul_ne_zero (isobaricSatake_ne_zero hG A v h2 b hb) (hζ.ne_zero hd.ne_zero)
      rw [eval_eulerPoly_map_mul, S_formula hG C A A' v h4 h1 h2, hw, Finset.sum_singleton, hf, ← expand_eulerPoly hd.pos,
        expand_eval, expand_eval, mul_pow, hζ.pow_eq_one, one_mul]
theorem isWeakInduction_of_weakBaseChange_orbit (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (A : Isob k) (A' : Isob k') (uA' : AutomorphicTensorProduct.Unit A') (hB : WBC C.le A (orb σ d A')) (ht : twI η A = A) :
    IsWeakAutomorphicInduction C.le A' A := by
  filter_upwards [all_sph hG A, eventually_forall_placesOver₂ C.le (all_sph hG A'), LocalCoefficients.BaseChangeRankOne.unr_ae η, eventually_forall_placesOver₂ C.le hB] with v h2 h1 h3 h4
  show _ = ∏ᶠ (w) (_ : und C.le w = v), _
  rw [finprod_placeUnder_eq_prod_placesOver]
  rcases place_cases hPl C hd v h3 with ⟨e1, -, -, hf⟩ | ⟨w, hw, hf, hζ⟩
  · have hs : SplitIn C.le v := (hPl k k' d s σ η C hd v).2.1.2 e1
    obtain ⟨w0, hw0⟩ := BaseChangeAndInduction.placesOver_nonempty C.le v
    have e := h4 w0 hw0
    rw [isobaricSatake_galoisOrbit hG hE C hd A' uA' v w0 hw0 h1, mem_placesOver₇.1 hw0, hf w0 hw0, sum_orbit C hd v hs w0 hw0] at e
    simp only [pow_one, Multiset.map_id'] at e
    rw [← e, eulerPoly_finset_sum₂]
    exact Finset.prod_congr rfl fun w' hw' => by rw [hf w' hw', expand_one]
  · have hw' : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    rw [hw, Finset.prod_singleton, hf]
    have e := h4 w hw'
    rw [isobaricSatake_galoisOrbit hG hE C hd A' uA' v w hw' h1, mem_placesOver₇.1 hw', hf] at e
    have eT : ∑ j ∈ Finset.range d, satI A' (below (σ ^ j).toRingHom w) = d • satI A' w := by
      rw [← sum_const_range]; exact Finset.sum_congr rfl fun j _ => by rw [below_inert C v w hw j]
    rw [eT] at e
    have hinv : (satI A v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ)) = satI A v := by
      rw [← isobaricSatake_twist hG A v h2 (by rw [ht]; exact h2), ht]
    have hinvj : ∀ j : ℕ, (satI A v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) = satI A v := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have ef : (fun a : ℂ => a * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ (j + 1)) =
            (fun a : ℂ => a * (η.loc v (SymplecticTransfer.unif v) : ℂ)) ∘ (fun a : ℂ => a * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) :=
          funext fun a => by simp only [Function.comp, pow_succ, mul_assoc]
        rw [ef, ← Multiset.map_map, ih, hinv]
    refine poly_root hζ hd.pos _ _ ?_ (eval_eulerPoly_zero _) (by rw [expand_eval, zero_pow hd.ne_zero, eval_eulerPoly_zero])
    calc eulerPolynomial₂ (satI A v) ^ d = ∏ j ∈ Finset.range d, eulerPolynomial₂ ((satI A v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j)) := by
          rw [Finset.prod_congr rfl fun j _ => by rw [hinvj j], Finset.prod_const, Finset.card_range]
      _ = expand ℂ d (eulerPolynomial₂ ((satI A v).map (· ^ d))) := single_id hζ hd.pos _
      _ = _ := by rw [← e, eulerPoly_nsmul₂, map_pow]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem prod_eulerFactor_isobaricPairFamily_refl (X Y : Isob k) hX hY (v : AutomorphicTensorProduct.Pl k) :
    ∏ i, (isobaricPairFamily (le_refl k) X Y hX hY i).eul v = eulerPolynomial₂ (tens (satI X v) (satI Y v)) := by
  rw [prod_eulerFactor_isobaricPairFamily, placesOver_refl_eq_singleton, Finset.prod_singleton, fd_rfl, expand_one]
theorem card_pole_dual_eq_isobaricInner (h : k ≤ k') (X Y : Isob k') hX hY :
    (Finset.univ.filter fun i => (isobaricPairFamily h X (Y.map D) hX (unit_D Y hY) i).Pole).card = ipI X Y := by
  rw [card_pole_isobaricPairFamily, N_dual]
theorem conj_pow (S : Multiset ℂ) (f : ℕ) :
    ((S.map (· ^ f)).map (starRingEnd ℂ)) = (S.map (starRingEnd ℂ)).map (· ^ f) := by
  rw [Multiset.map_map, Multiset.map_map]; exact Multiset.map_congr rfl fun a _ => by simp [map_pow]
theorem isobaricInner_weakBaseChange (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (A B : Isob k) (A' B' : Isob k') (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B')
    (hA : WBC C.le A A') (hB : WBC C.le B B') : ipI A' B' = ipI A (twistOrbitSum η d B) := by
  have uT := unitary_twistOrbitSum hG hPl C hd B uB
  rw [← card_pole_dual_eq_isobaricInner C.le A' B' uA' uB', ← card_pole_dual_eq_isobaricInner (le_refl k) A (twistOrbitSum η d B) uA uT]
  refine poleOrderAtOneComparison_holds hP hG k _ _ _ _ ?_
  filter_upwards [eventually_forall_placesOver₂ C.le (all_sph hG B'), all_sph hG B, sph_tw (η := η) hG B d, LocalCoefficients.BaseChangeRankOne.unr_ae η,
    eventually_forall_placesOver₂ C.le hA, eventually_forall_placesOver₂ C.le hB] with v h1 b1 b2 h3 ha hb
  rw [prod_eulerFactor_isobaricPairFamily, prod_eulerFactor_isobaricPairFamily_refl, isobaricSatake_map_dual hG hE _ uT v (spherical_of_mem_twistOrbitSum B v b2), isobaricSatake_twistOrbitSum hG B v b1 b2, map_sum', eulerPoly_tensor_sum_right]
  have eL : ∀ w ∈ ov C.le v, satI (B'.map D) w = ((satI B v).map (starRingEnd ℂ)).map (· ^ fd C.le w) := fun w hw => by
    rw [isobaricSatake_map_dual hG hE B' uB' w (h1 w hw), hb w hw, mem_placesOver₇.1 hw, conj_pow]
  rw [Finset.prod_congr rfl fun w hw => by rw [eL w hw, ha w hw, mem_placesOver₇.1 hw]]
  rcases place_cases hPl C hd v h3 with ⟨-, hζ, hc, hf⟩ | ⟨w, hw, hf, hζ⟩
  · rw [Finset.prod_congr rfl fun w hw => by rw [hf w hw, expand_one]]
    simp only [hζ, one_pow, mul_one, pow_one, Multiset.map_id']
    rw [Finset.prod_const, Finset.prod_const, hc, Finset.card_range]
  · rw [hw, Finset.prod_singleton, hf]
    have hc : IsPrimitiveRoot ((starRingEnd ℂ) (η.loc v (SymplecticTransfer.unif v) : ℂ)) d :=
      hζ.map_of_injective (starRingEnd ℂ).injective
    rw [inert_id hc hd.pos]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun a _ => by simp [map_pow]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem unit_orb (d : ℕ) (B' : Isob k') (uB' : AutomorphicTensorProduct.Unit B') : AutomorphicTensorProduct.Unit (orb σ d B') := by
  intro π hπ
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hπ
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hj
  exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (uB' b hb) _
theorem tens_nsmul (n : ℕ) (X Y : Multiset ℂ) : eulerPolynomial₂ (tens X (n • Y)) = eulerPolynomial₂ (tens X Y) ^ n := by
  rw [← sum_const_range, eulerPoly_tensor_sum_right, Finset.prod_const, Finset.card_range]
theorem isobaricInner_induction_baseChange_adjoint (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (A B : Isob k) (A' B' : Isob k') (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B')
    (hW : IsWeakAutomorphicInduction C.le A' A) (hB : WBC C.le B B') : ipI A B = ipI A' B' := by
  rw [← card_pole_dual_eq_isobaricInner (le_refl k) A B uA uB, ← card_pole_dual_eq_isobaricInner C.le A' B' uA' uB']
  refine poleOrderAtOneComparison_holds hP hG k _ _ _ _ ?_
  filter_upwards [hW, eventually_forall_placesOver₂ C.le (all_sph hG A'), eventually_forall_placesOver₂ C.le (all_sph hG B'), all_sph hG A, all_sph hG B,
    LocalCoefficients.BaseChangeRankOne.unr_ae η, eventually_forall_placesOver₂ C.le hB] with v h4 h1 hb1 h2 b2 h3 hb
  rw [prod_eulerFactor_isobaricPairFamily_refl, prod_eulerFactor_isobaricPairFamily, isobaricSatake_map_dual hG hE B uB v b2, S_formula hG C A A' v h4 h1 h2]
  have eL : ∀ w ∈ ov C.le v, satI (B'.map D) w = ((satI B v).map (starRingEnd ℂ)).map (· ^ fd C.le w) := fun w hw => by
    rw [isobaricSatake_map_dual hG hE B' uB' w (hb1 w hw), hb w hw, mem_placesOver₇.1 hw, conj_pow]
  rw [Finset.prod_congr rfl fun w hw => by rw [eL w hw]]
  rcases place_cases hPl C hd v h3 with ⟨-, -, -, hf⟩ | ⟨w, hw, hf, -⟩
  · rw [Finset.sum_congr rfl fun w hw => by rw [hf w hw, bind_one], eulerPoly_tensor_sum_left]
    exact Finset.prod_congr rfl fun w hw => by rw [hf w hw, expand_one]; simp
  · rw [hw, Finset.sum_singleton, Finset.prod_singleton, hf]
    apply Polynomial.funext; intro x
    rw [roots_left hd.pos, expand_eval]
theorem isobaricInner_isWeakInduction (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (A B : Isob k) (A' B' : Isob k') (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B')
    (hW : IsWeakAutomorphicInduction C.le A' A) (hWB : IsWeakAutomorphicInduction C.le B' B) : ipI A B = ipI A' (orb σ d B') := by
  have uO := unit_orb (σ := σ) d B' uB'
  rw [← card_pole_dual_eq_isobaricInner (le_refl k) A B uA uB, ← card_pole_dual_eq_isobaricInner C.le A' (orb σ d B') uA' uO]
  refine poleOrderAtOneComparison_holds hP hG k _ _ _ _ ?_
  filter_upwards [hW, hWB, eventually_forall_placesOver₂ C.le (all_sph hG A'), eventually_forall_placesOver₂ C.le (all_sph hG B'), all_sph hG A, all_sph hG B,
    LocalCoefficients.BaseChangeRankOne.unr_ae η, eventually_forall_placesOver₂ C.le (all_sph hG (orb σ d B'))] with v h4 h4b h1 h1b h2 h2b h3 ho
  rw [prod_eulerFactor_isobaricPairFamily_refl, prod_eulerFactor_isobaricPairFamily, isobaricSatake_map_dual hG hE B uB v h2b, S_formula hG C A A' v h4 h1 h2, S_formula hG C B B' v h4b h1b h2b]
  have eQ : ∀ w ∈ ov C.le v, satI ((orb σ d B').map D) w =
      ∑ j ∈ Finset.range d, (satI B' (below (σ ^ j).toRingHom w)).map (starRingEnd ℂ) := fun w hw => by
    rw [isobaricSatake_map_dual hG hE _ uO w (ho w hw), isobaricSatake_galoisOrbit hG hE C hd B' uB' v w hw h1b, map_sum']
  rw [Finset.prod_congr rfl fun w hw => by rw [eQ w hw]]
  rcases place_cases hPl C hd v h3 with ⟨e1, -, -, hf⟩ | ⟨w, hw, hf, -⟩
  · have hs : SplitIn C.le v := (hPl k k' d s σ η C hd v).2.1.2 e1
    have eA : ∑ w ∈ ov C.le v, (satI A' w).bind (nthRoots (fd C.le w)) = ∑ w ∈ ov C.le v, satI A' w :=
      Finset.sum_congr rfl fun w hw => by rw [hf w hw, bind_one]
    have eB : ∑ w ∈ ov C.le v, (satI B' w).bind (nthRoots (fd C.le w)) = ∑ w ∈ ov C.le v, satI B' w :=
      Finset.sum_congr rfl fun w hw => by rw [hf w hw, bind_one]
    rw [eA, eB, map_sum', eulerPoly_tensor_sum_left]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [hf w hw, expand_one, sum_orbit C hd v hs w hw (fun w' => (satI B' w').map (starRingEnd ℂ))]
  · rw [hw, Finset.sum_singleton, Finset.sum_singleton, Finset.prod_singleton, hf]
    have e : ∑ j ∈ Finset.range d, (satI B' (below (σ ^ j).toRingHom w)).map (starRingEnd ℂ) =
        d • (satI B' w).map (starRingEnd ℂ) := by
      rw [← sum_const_range]; exact Finset.sum_congr rfl fun j _ => by rw [below_inert C v w hw j]
    rw [e, tens_nsmul, map_pow]
    apply Polynomial.funext; intro x
    rw [inert_roots2 hd.pos, eval_pow, expand_eval]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem p1 (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) : P1 := by
  intro k k' _ _ d s σ η C hd A B A' B' uA uB uA' uB'
  refine ⟨fun hA => ⟨UnitarityOfLifts.conj_eq_self_of_weakBaseChange₂ hP hG hE C hd A A' uA' hA, UnitarityOfLifts.cl_tw hG hPl C hd A A' hA,
      fun hB => UnitarityOfLifts.isobaricInner_weakBaseChange hP hG hE hPl C hd A B A' B' uA uB uA' uB' hA hB,
      fun hB => UnitarityOfLifts.twistOrbitSum_eq_of_weakBaseChange hP hG hPl C hd A B A' uA uB hA hB, UnitarityOfLifts.isWeakInduction_twistOrbitSum_of_weakBaseChange hG hPl C hd A A' hA⟩,
    ⟨fun hW => UnitarityOfLifts.weakBaseChange_orbit_of_isWeakInduction hP hG hE hPl C hd A A' uA uA' hW,
      fun h => UnitarityOfLifts.isWeakInduction_of_weakBaseChange_orbit hG hE hPl C hd A A' uA' h.1 h.2⟩,
    fun hW => ⟨fun hB => UnitarityOfLifts.isobaricInner_induction_baseChange_adjoint hP hG hE hPl C hd A B A' B' uA uB uA' uB' hW hB,
      fun hWB => UnitarityOfLifts.isobaricInner_isWeakInduction hP hG hE hPl C hd A B A' B' uA uB uA' uB' hW hWB⟩⟩
end BaseChangeAndInduction
end
end
