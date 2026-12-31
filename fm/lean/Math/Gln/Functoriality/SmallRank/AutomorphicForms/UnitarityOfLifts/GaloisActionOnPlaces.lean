import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.EulerPolynomialOfTwists
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem pow_fix' (C : CycExt k k' d s σ η) (j : ℕ) (a : k) : (σ ^ j) (incl C.le a) = incl C.le a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ]
    show (σ ^ j) (σ (incl C.le a)) = _
    rw [BaseChangeAndInduction.cyc_fix C a, ih]
theorem placeUnder_below_generator_pow (C : CycExt k k' d s σ η) (j : ℕ) (w : AutomorphicTensorProduct.Pl k') :
    und C.le (below (σ ^ j).toRingHom w) = und C.le w := by
  show below (incl C.le) (below (σ ^ j).toRingHom w) = below (incl C.le) w
  rw [← BaseChangeAndInduction.below_comp]
  congr 1; exact RingHom.ext fun a => pow_fix' C j a
theorem aut_pow (C : CycExt k k' d s σ η) (hd : d.Prime) (j : ℕ) (x : k') :
    letI := (incl C.le).toAlgebra; (LocalCoefficients.BaseChangeRankOne.aut (AutomorphicTensorProduct.cycN' C hd) ^ j) x = (σ ^ j) x := by
  let _ := (incl C.le).toAlgebra
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, pow_succ]
    show (LocalCoefficients.BaseChangeRankOne.aut (AutomorphicTensorProduct.cycN' C hd) ^ j) (LocalCoefficients.BaseChangeRankOne.aut (AutomorphicTensorProduct.cycN' C hd) x) = (σ ^ j) (σ x)
    rw [ih]; rfl
theorem orbit (C : CycExt k k' d s σ η) (hd : d.Prime) (w w' : AutomorphicTensorProduct.Pl k') (h : und C.le w = und C.le w') :
    ∃ j < d, below (σ ^ j).toRingHom w = w' := by
  let _ := (incl C.le).toAlgebra
  obtain ⟨hgal, hz, ho, -⟩ := LocalCoefficients.BaseChangeRankOne.cyc_gal (AutomorphicTensorProduct.cycN' C hd)
  have hu : (und C.le w).asIdeal = w.asIdeal.under (𝓞 k) := (UnitarityOfLifts.placeUnder_eq_iff_asIdeal_eq_comap (h := C.le)).1 rfl
  have hu' : (und C.le w).asIdeal = w'.asIdeal.under (𝓞 k) := (UnitarityOfLifts.placeUnder_eq_iff_asIdeal_eq_comap (h := C.le)).1 h.symm
  have : w.asIdeal.LiesOver (und C.le w).asIdeal := ⟨hu⟩
  have : w'.asIdeal.LiesOver (und C.le w).asIdeal := ⟨hu'⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (und C.le w).asIdeal w'.asIdeal w.asIdeal (k' ≃ₐ[k] k')
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.2 (hz τ)
  refine ⟨j % d, Nat.mod_lt _ hd.pos, ?_⟩
  have hj' : LocalCoefficients.BaseChangeRankOne.aut (AutomorphicTensorProduct.cycN' C hd) ^ (j % d) = τ := by
    have e := pow_mod_orderOf (LocalCoefficients.BaseChangeRankOne.aut (AutomorphicTensorProduct.cycN' C hd)) j
    rw [ho] at e; rw [e]; exact hj
  refine (BaseChangeAndInduction.below_eq).2 (Ideal.ext fun x => ?_)
  rw [Ideal.mem_comap, ← hτ, ← Ideal.smul_mem_pointwise_smul_iff (a := τ)]
  have e : τ • x = RingOfIntegers.mapRingHom (σ ^ (j % d)).toRingHom x := by
    apply Subtype.ext
    show τ (x : k') = (σ ^ (j % d)) x
    rw [← hj', aut_pow C hd]
  rw [e]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem card_split (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k) (hs : SplitIn C.le v) : (ov C.le v).card = d := by
  have hS : {w | und C.le w = v} = ((ov C.le v : Finset (AutomorphicTensorProduct.Pl k')) : Set (AutomorphicTensorProduct.Pl k')) := by ext w; simp [mem_placesOver₇]
  have := hs
  rw [SplitIn, hS, Set.ncard_coe_finset, relfinrank_cyc C hd] at this
  exact this
theorem orbit_split (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k) (hs : SplitIn C.le v) (w : AutomorphicTensorProduct.Pl k')
    (hw : w ∈ ov C.le v) : (Finset.range d).image (fun j => below (σ ^ j).toRingHom w) = ov C.le v ∧
      Set.InjOn (fun j => below (σ ^ j).toRingHom w) (Finset.range d : Set ℕ) := by
  have e : (Finset.range d).image (fun j => below (σ ^ j).toRingHom w) = ov C.le v := by
    apply Finset.Subset.antisymm
    · intro w' hw'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw'
      exact mem_placesOver₇.2 ((placeUnder_below_generator_pow C j w).trans (mem_placesOver₇.1 hw))
    · intro w' hw'
      obtain ⟨j, hj, e⟩ := orbit C hd w w' ((mem_placesOver₇.1 hw).trans (mem_placesOver₇.1 hw').symm)
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, e⟩
  refine ⟨e, Finset.card_image_iff.1 ?_⟩
  rw [e, card_split C hd v hs, Finset.card_range]
theorem prod_orbit {M : Type*} [CommMonoid M] (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k)
    (hs : SplitIn C.le v) (w : AutomorphicTensorProduct.Pl k') (hw : w ∈ ov C.le v) (f : AutomorphicTensorProduct.Pl k' → M) :
    ∏ j ∈ Finset.range d, f (below (σ ^ j).toRingHom w) = ∏ w' ∈ ov C.le v, f w' := by
  obtain ⟨e, i⟩ := orbit_split C hd v hs w hw
  rw [← e, Finset.prod_image i]
theorem below_inert (C : CycExt k k' d s σ η) (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') (hw : ov C.le v = {w}) (j : ℕ) :
    below (σ ^ j).toRingHom w = w := by
  have : below (σ ^ j).toRingHom w ∈ ov C.le v :=
    mem_placesOver₇.2 ((placeUnder_below_generator_pow C j w).trans (mem_placesOver₇.1 (hw ▸ Finset.mem_singleton_self w)))
  rwa [hw, Finset.mem_singleton] at this
theorem prod_perm {M : Type*} [CommMonoid M] (C : CycExt k k' d s σ η) (v : AutomorphicTensorProduct.Pl k) (j : ℕ) (f : AutomorphicTensorProduct.Pl k' → M) :
    ∏ w ∈ ov C.le v, f (below (σ ^ j).toRingHom w) = ∏ w ∈ ov C.le v, f w := by
  have inj : Set.InjOn (fun w => below (σ ^ j).toRingHom w) (ov C.le v : Set (AutomorphicTensorProduct.Pl k')) :=
    fun a _ b _ e => BaseChangeAndInduction.below_aut_inj (σ ^ j) e
  have sub : (ov C.le v).image (fun w => below (σ ^ j).toRingHom w) ⊆ ov C.le v := by
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    exact mem_placesOver₇.2 ((placeUnder_below_generator_pow C j w).trans (mem_placesOver₇.1 hw))
  have e : (ov C.le v).image (fun w => below (σ ^ j).toRingHom w) = ov C.le v :=
    Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn inj])
  conv_rhs => rw [← e]
  rw [Finset.prod_image inj]
theorem spherical_and_satake_conj_below (hG : Glob) (hE : LocalExponentBounds) {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n)
    (hu : π.Unitary) (τ : K ≃+* K) (w : AutomorphicTensorProduct.Pl K) (hs : (π.loc w).Sph) :
    ((π.cj τ).loc (below τ.toRingHom w)).Sph ∧ sat ((π.cj τ).loc (below τ.toRingHom w)) = sat (π.loc w) := by
  obtain ⟨Z, h1, h2, h3⟩ := exists_satake_exponents_lt_half hG hE π hn hu w hs
  obtain ⟨-, -, -, hdm, -, -, -, -, h9, -⟩ := hG K n π w hn
  obtain ⟨⟨e, he⟩, h9'⟩ := h9 τ
  have hc := h9' _ e he
  have tp := BaseChangeAndInduction.splE_aut he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hG K n (π.cj τ) (below τ.toRingHom w) hn
  have hsupp : supp (localComponentClass (π.cj τ) (below τ.toRingHom w)) = Z.map fun z => ch (nu _ z) := by
    rw [hc, BaseChangeAndInduction.supp_pull tp (by rw [hdm]; exact hn), h2, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull tp]
  obtain ⟨hs', hsat⟩ := h11 Z hsupp (by simpa using spread Z h3 id fun z z' => Or.inl rfl)
  refine ⟨hs', ?_⟩
  have hq : SymplecticTransfer.qv (below τ.toRingHom w) = SymplecticTransfer.qv w := by
    have := BaseChangeAndInduction.q_pull tp
    rw [BaseChangeAndInduction.residueCard_eq_absNorm₇, BaseChangeAndInduction.residueCard_eq_absNorm₇] at this
    simp only [SymplecticTransfer.qv]; exact_mod_cast this.symm
  rw [hsat, h1, hq]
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
theorem expand_eulerPoly {f : ℕ} (hf : 0 < f) (T : Multiset ℂ) : expand ℂ f (eulerPolynomial₂ T) = eulerPolynomial₂ (T.bind (nthRoots f)) :=
  Polynomial.funext fun x => by rw [expand_eval, SupportCharacterSeparation.ev_eul, SupportCharacterSeparation.ev_eul, (SupportCharacterSeparation.ev_roots hf T x).1]
theorem eulerPoly_finset_sum₂ {ι : Type*} (s : Finset ι) (X : ι → Multiset ℂ) : eulerPolynomial₂ (∑ i ∈ s, X i) = ∏ i ∈ s, eulerPolynomial₂ (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eulerPoly_multiset_add, ih]
theorem roots_ne {f : ℕ} (hf : 0 < f) {t x : ℂ} (ht : t ≠ 0) (hx : x ∈ nthRoots f t) : x ≠ 0 := by
  rintro rfl
  rw [mem_nthRoots hf, zero_pow hf.ne'] at hx
  exact ht hx.symm
theorem norm_roots {f : ℕ} (hf : 0 < f) (t : ℂ) : ‖(nthRoots f t).prod‖ = ‖t‖ := by
  obtain ⟨ζ, α, hζ, hα, e⟩ := SupportCharacterSeparation.roots_ex hf t
  rw [e, ← Finset.prod_eq_multiset_prod, norm_prod]
  simp only [norm_mul, norm_pow, hζ.norm'_eq_one hf.ne', one_pow, one_mul]
  rw [Finset.prod_const, Finset.card_range, ← norm_pow, hα]
theorem norm_bind {f : ℕ} (hf : 0 < f) (T : Multiset ℂ) : ‖(T.bind (nthRoots f)).prod‖ = ‖T.prod‖ := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih => rw [Multiset.cons_bind, Multiset.prod_add, norm_mul, ih, norm_roots hf, Multiset.prod_cons, norm_mul]
theorem roots_pair {d : ℕ} (hd : 0 < d) (t u x : ℂ) :
    ((nthRoots d t).map fun a => ((nthRoots d u).map fun b => 1 - a * (starRingEnd ℂ) b * x).prod).prod =
      (1 - t * (starRingEnd ℂ) u * x ^ d) ^ d := by
  obtain ⟨ζ, α, hζ, hα, e⟩ := SupportCharacterSeparation.roots_ex hd t
  obtain ⟨ζ', β, hζ', hβ, e'⟩ := SupportCharacterSeparation.roots_ex hd u
  rw [e, e', Multiset.prod_map_prod_map]
  simp only [Multiset.map_map, Function.comp_def]
  rw [← Finset.prod_eq_multiset_prod]
  have key : ∀ i ∈ Finset.range d, ((Finset.range d).val.map fun j => 1 - ζ ^ j * α * (starRingEnd ℂ) (ζ' ^ i * β) * x).prod
      = 1 - t * (starRingEnd ℂ) u * x ^ d := by
    intro i _
    rw [← Finset.prod_eq_multiset_prod]
    have e2 : ∀ j, 1 - ζ ^ j * α * (starRingEnd ℂ) (ζ' ^ i * β) * x = 1 - ζ ^ j * (α * (starRingEnd ℂ) (ζ' ^ i * β) * x) :=
      fun j => by ring
    simp only [e2]
    rw [prim_prod hζ hd, ← hα, ← hβ]
    have hz : ((starRingEnd ℂ) ζ') ^ d = 1 := by rw [← map_pow, hζ'.pow_eq_one, map_one]
    simp only [mul_pow, map_mul, map_pow]
    rw [← pow_mul, mul_comm i d, pow_mul, hz, one_pow]; ring
  rw [Finset.prod_congr rfl key, Finset.prod_const, Finset.card_range]
theorem inert_roots {d : ℕ} (hd : 0 < d) (T : Multiset ℂ) (x : ℂ) :
    (eulerPolynomial₂ (tens (T.bind (nthRoots d)) ((T.bind (nthRoots d)).map (starRingEnd ℂ)))).eval x =
      ((eulerPolynomial₂ (tens T (T.map (starRingEnd ℂ)))).eval (x ^ d)) ^ d := by
  simp only [eulerPoly_tensor, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_one, eval_mul, eval_C,
    eval_X, Multiset.map_bind, Multiset.prod_bind]
  rw [← Multiset.prod_map_pow]
  congr 1; refine Multiset.map_congr rfl fun t _ => ?_
  rw [Multiset.prod_map_prod_map, ← Multiset.prod_map_pow]
  congr 1; refine Multiset.map_congr rfl fun u _ => ?_
  rw [← roots_pair hd t u x, Multiset.prod_map_prod_map]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def ConjugateDualForm₂ (τ : k' ≃+* k') (β : CF k') : CF k' := cf (β.f.cj τ).dual β.2
def extensionFieldPairs (C : CycExt k k' d s σ η) (A' : Isob k') (uA' : AutomorphicTensorProduct.Unit A') :
    (A'.toEnumFinset × A'.toEnumFinset) × Fin d → UnitaryCuspFormPair k := fun p =>
  @UnitaryCuspFormPair.mk k k' _ C.le p.1.1.1.1 (ConjugateDualForm₂ (σ ^ (p.2 : ℕ)) p.1.2.1.1) (uA' _ (Multiset.mem_of_mem_toEnumFinset p.1.1.2))
    (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (uA' _ (Multiset.mem_of_mem_toEnumFinset p.1.2.2)) _).dual
theorem satake_conjugateDualForm (hG : Glob) (hE : LocalExponentBounds) (τ : k' ≃+* k') (β : CF k') (u : β.f.Unitary) (w : AutomorphicTensorProduct.Pl k') (hs : (β.f.loc w).Sph) :
    sat ((ConjugateDualForm₂ τ β).f.loc (below τ.toRingHom w)) = (sat (β.f.loc w)).map (starRingEnd ℂ) := by
  obtain ⟨c1, c2⟩ := spherical_and_satake_conj_below hG hE β.f β.2 u τ w hs
  have uc := AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u τ
  have e1 := (sat_dual hG hE (β.f.cj τ) β.2 uc _ c1).2
  show sat ((β.f.cj τ).dual.loc (below τ.toRingHom w)) = _
  rw [e1, ← sat_conj hE (β.f.cj τ) β.2 uc _ c1, c2]
theorem eul_eq_expand_eulerPolynomial_conjugates (hG : Glob) (hE : LocalExponentBounds) (C : CycExt k k' d s σ η) (A' : Isob k') (uA' : AutomorphicTensorProduct.Unit A') (v : AutomorphicTensorProduct.Pl k)
    (h1 : ∀ w ∈ ov C.le v, ∀ β ∈ A', (β.f.loc w).Sph) :
    ∏ p, (extensionFieldPairs C A' uA' p).eul v = ∏ j ∈ Finset.range d, ∏ w ∈ ov C.le v,
      Polynomial.expand ℂ (fd C.le (below (σ ^ j).toRingHom w))
        (eulerPolynomial₂ (tens (satI A' (below (σ ^ j).toRingHom w)) ((satI A' w).map (starRingEnd ℂ)))) := by
  rw [Fintype.prod_prod_type, Finset.prod_comm, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : ∀ x : A'.toEnumFinset × A'.toEnumFinset, (extensionFieldPairs C A' uA' (x, j)).eul v = ∏ w ∈ ov C.le v,
      Polynomial.expand ℂ (fd C.le w) (eulerPolynomial₂ (tens (sat (x.1.1.1.f.loc w)) (sat ((ConjugateDualForm₂ (σ ^ (j : ℕ)) x.2.1.1).f.loc w)))) :=
    fun x => rfl
  rw [Finset.prod_congr rfl fun x _ => e x, Finset.prod_comm, ← prod_perm C v j]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [← map_prod, satI, satI, Multiset.map_bind, eulerPoly_tensor_bind, Fintype.prod_prod_type, ← enum_prod A']
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← enum_prod A']
  refine Finset.prod_congr rfl fun i' _ => ?_
  have m2 := Multiset.mem_of_mem_toEnumFinset i'.2
  rw [satake_conjugateDualForm hG hE _ _ (uA' _ m2) w (h1 w hw _ m2)]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
