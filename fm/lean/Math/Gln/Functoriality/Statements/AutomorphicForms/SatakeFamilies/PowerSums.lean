import Gln.Functoriality.Statements.NumberFields.Places.Fibres
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EmbeddingsAndPrimes
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.Statements.Statements.Cuspidality.ArtinMackeyStatements
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.ComplexMultisetPowerSums

def psum (k : ℕ) (m : Multiset ℂ) : ℂ := (m.map (· ^ k)).sum

theorem psum_add (k : ℕ) (a b : Multiset ℂ) : psum k (a + b) = psum k a + psum k b := by simp [psum]

theorem psum_zero (k : ℕ) : psum k 0 = 0 := by simp [psum]

theorem psum_cons (k : ℕ) (z : ℂ) (a : Multiset ℂ) : psum k (z ::ₘ a) = z ^ k + psum k a := by simp [psum]

theorem psum_sum {ι : Type} (k : ℕ) (s : Finset ι) (g : ι → Multiset ℂ) :
    psum k (∑ i ∈ s, g i) = ∑ i ∈ s, psum k (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [psum_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psum_add, ih]

theorem psum_pow (k d : ℕ) (m : Multiset ℂ) : psum k (m.map (· ^ d)) = psum (d * k) m := by
  simp [psum, pow_mul]

theorem psum_mul (k : ℕ) (z : ℂ) (m : Multiset ℂ) : psum k (m.map (z * ·)) = z ^ k * psum k m := by
  simp [psum, mul_pow, Multiset.sum_map_mul_left]

theorem psum_pairs (k : ℕ) (a b : Multiset ℂ) : psum k (pairs (· * ·) a b) = psum k a * psum k b := by
  induction a using Multiset.induction_on with
  | empty => simp [pairs, psum]
  | cons z a ih =>
    simp only [pairs] at ih ⊢
    rw [Multiset.cons_bind, psum_add, ih, psum_cons, psum_mul, add_mul]

theorem psum_count (k : ℕ) (a : Multiset ℂ) (s : Finset ℂ) (h : a.toFinset ⊆ s) :
    psum k a = ∑ z ∈ s, (a.count z : ℂ) * z ^ k := by
  rw [psum, Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset h fun z _ hz => ?_
  rw [Multiset.count_eq_zero.2 (by simpa using hz)]
  simp

theorem psum_inj {a b : Multiset ℂ} (h : ∀ k, psum k a = psum k b) : a = b := by
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (fun z : ℂ => powersHom ℂ z)
    (powersHom ℂ).injective
  have key := linearIndependent_iff'.1 li (a.toFinset ∪ b.toFinset) (fun z => (a.count z : ℂ) - b.count z) (by
    funext k
    have := h k.toAdd
    rw [psum_count _ a _ (Finset.subset_union_left (s₂ := b.toFinset)),
      psum_count _ b _ (Finset.subset_union_right (s₁ := a.toFinset))] at this
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, powersHom_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [this, sub_self])
  ext z
  by_cases hz : z ∈ a.toFinset ∪ b.toFinset
  · exact_mod_cast sub_eq_zero.1 (key z hz)
  · simp only [Finset.mem_union, Multiset.mem_toFinset, not_or] at hz
    rw [Multiset.count_eq_zero.2 hz.1, Multiset.count_eq_zero.2 hz.2]

theorem psum_roots {f : ℕ} (hf : 0 < f) (k : ℕ) (z : ℂ) :
    psum k (nthRoots f z) = if f ∣ k then (f : ℂ) * z ^ (k / f) else 0 := by
  split_ifs with h
  · obtain ⟨d, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hf, psum, Multiset.map_congr rfl (g := fun _ => z ^ d)]
    · simp [PlacesOfExtension.cardRoots]
    · intro r hr
      rw [pow_mul, (mem_nthRoots hf).1 hr]
  · have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
    generalize Complex.exp _ = ζ at hζ
    have e := PlacesOfExtension.rootsMul hf z ζ
    rw [hζ.pow_eq_one, mul_one] at e
    have e2 : psum k (nthRoots f z) = ζ ^ k * psum k (nthRoots f z) := by
      rw [← psum_mul]
      congr 1
      simpa only [mul_comm] using e
    have hne : ζ ^ k ≠ 1 := fun c => h (hζ.dvd_of_pow_eq_one k c)
    have : (ζ ^ k - 1) * psum k (nthRoots f z) = 0 := by rw [sub_mul, ← e2, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

theorem psum_bind {f : ℕ} (hf : 0 < f) (k : ℕ) (m : Multiset ℂ) :
    psum k (m.bind (nthRoots f)) = if f ∣ k then (f : ℂ) * psum (k / f) m else 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [psum]
  | cons z a ih =>
    rw [Multiset.cons_bind, psum_add, ih, psum_roots hf, psum_cons]
    split_ifs
    · ring
    · simp

theorem orbit_card {G X : Type} [Group G] [MulAction G X] [Fintype X] (φ : G) (s : X) {f : ℕ} (hf : 0 < f)
    (h : ∀ m : ℕ, φ ^ m • s = s ↔ f ∣ m) (p : X → Prop) (hp : ∀ y, p y ↔ ∃ m : ℕ, y = φ ^ m • s) :
    (Finset.univ.filter p).card = f := by
  have e : Finset.univ.filter p = (Finset.range f).image fun m => φ ^ m • s := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, hp]
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m % f, Nat.mod_lt _ hf, ?_⟩
      conv_rhs => rw [← Nat.mod_add_div m f, pow_add, mul_smul, (h _).2 (dvd_mul_right _ _)]
    · rintro ⟨m, _, rfl⟩
      exact ⟨m, rfl⟩
  have aux : ∀ a b, a < f → b < f → a ≤ b → φ ^ a • s = φ ^ b • s → a = b := by
    intro a b _ hb hab c
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_smul] at c
    have := (h d).1 (MulAction.injective _ c).symm
    have := Nat.eq_zero_of_dvd_of_lt this (by omega)
    omega
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb c
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases le_total a b with l | l
  · exact aux a b ha hb l c
  · exact (aux b a hb ha l c.symm).symm

end TransferCuspidality.ComplexMultisetPowerSums
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality.ComplexMultisetPowerSums
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] {v : Pl F}
  (Φ : ArtinSatoTate.FrobAt L v) {E : Type} [Field E] [NumberField E] [Algebra F E]

def placeUnderAlongHom (s : E →ₐ[F] L) : Pl E := ⟨ArtinSatoTate.pb s Φ.P, ArtinSatoTate.EmbeddingsAndPrimes.isPrime_pb_frobAt Φ s, ArtinSatoTate.EmbeddingsAndPrimes.pb_frobAt_ne_bot Φ s⟩

def deg (s : E →ₐ[F] L) : ℕ := (placeUnderAlongHom Φ s).asIdeal.inertiaDeg (𝓞 F)

theorem plc_under_eq (s : E →ₐ[F] L) : (placeUnderAlongHom Φ s).under (𝓞 F) = v :=
  HeightOneSpectrum.ext (ArtinSatoTate.EmbeddingsAndPrimes.under_pb_frobAt_eq_asIdeal Φ s)

theorem deg_pos (s : E →ₐ[F] L) : 0 < deg Φ s := PlacesOfExtension.degPos _

theorem exists_embedding_place_eq (e : E →ₐ[F] L) (w : Pl E) (h : w.under (𝓞 F) = v) : ∃ s, placeUnderAlongHom Φ s = w := by
  let _ : Algebra E L := e.toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  obtain ⟨s, hs⟩ := ((ArtinSatoTate.permAr ArtinSatoTate.profiniteHilbertTheory_holds F E L v Φ).1 w).1 (by rw [← h]; rfl)
  exact ⟨s, HeightOneSpectrum.ext hs⟩

theorem place_eq_iff_exists_frobenius_pow_smul (hI : Φ.P.inertia Gal(L/F) = ⊥) (s s' : E →ₐ[F] L) :
    placeUnderAlongHom Φ s' = placeUnderAlongHom Φ s ↔ ∃ m : ℕ, s' = (Φ.σ : Gal(L/F)) ^ m • s := by
  let _ : Algebra E L := s.toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (s.commutes x).symm
  have h := (ArtinSatoTate.permAr ArtinSatoTate.profiniteHilbertTheory_holds F E L v Φ).2.2.1 s s'
  rw [hI] at h
  rw [eq_comm, HeightOneSpectrum.ext_iff]
  refine h.trans ?_
  simp

theorem fix_iff (hI : Φ.P.inertia Gal(L/F) = ⊥) (s : E →ₐ[F] L) (m : ℕ) :
    (Φ.σ : Gal(L/F)) ^ m • s = s ↔ deg Φ s ∣ m := by
  let _ : Algebra E L := s.toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (s.commutes x).symm
  have := PlacesOfExtension.liesOver_of (plc_under_eq Φ s)
  have h := (ArtinSatoTate.permAr ArtinSatoTate.profiniteHilbertTheory_holds F E L v Φ).2.2.2 s (deg Φ s)
    (Ideal.absNorm_pow_inertiaDeg (R := 𝓞 F) v.asIdeal (placeUnderAlongHom Φ s).asIdeal).symm m
  rw [hI] at h
  refine Iff.trans ?_ h
  simp

def term (k : ℕ) (x : Fam E) (s : E →ₐ[F] L) : ℂ :=
  if (Φ.σ : Gal(L/F)) ^ k • s = s then psum (k / deg Φ s) (x (placeUnderAlongHom Φ s)) else 0

theorem psum_automorphicInduction (hI : Φ.P.inertia Gal(L/F) = ⊥) (e : E →ₐ[F] L) (k : ℕ) (x : Fam E) :
    psum k (automorphicInductionSatake F x v) = ∑ s : E →ₐ[F] L, term Φ k x s := by
  rw [PlacesOfExtension.aiE, psum_sum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := PlacesOfExtension.fib E v) (g := placeUnderAlongHom Φ)
    (fun s _ => PlacesOfExtension.mem_fib.2 (plc_under_eq Φ s))]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨s, rfl⟩ := exists_embedding_place_eq Φ e w (PlacesOfExtension.mem_fib.1 hw)
  have hc := orbit_card (Φ.σ : Gal(L/F)) s (deg_pos Φ s) (fix_iff Φ hI s) (fun y => placeUnderAlongHom Φ y = placeUnderAlongHom Φ s)
    (fun y => place_eq_iff_exists_frobenius_pow_smul Φ hI s y)
  rw [psum_bind (PlacesOfExtension.degPos _), Finset.sum_congr rfl
    (g := fun _ => if deg Φ s ∣ k then psum (k / deg Φ s) (x (placeUnderAlongHom Φ s)) else 0)]
  · rw [Finset.sum_const]
    have hc' : (Finset.univ.filter fun y => placeUnderAlongHom Φ y = placeUnderAlongHom Φ s).card = deg Φ s := by convert hc
    rw [hc']
    change (if deg Φ s ∣ k then (deg Φ s : ℂ) * psum (k / deg Φ s) _ else 0) = _
    split_ifs <;> simp
  · intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    have hd : deg Φ y = deg Φ s := by rw [deg, hy', deg]
    simp only [term, fix_iff Φ hI, hd, hy']

variable {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem psum_baseChange (hI : Φ.P.inertia Gal(L/F) = ⊥) (i : K →ₐ[F] E) (s : E →ₐ[F] L) (b : Fam K) (k : ℕ)
    (h : (Φ.σ : Gal(L/F)) ^ k • s = s) :
    psum (k / deg Φ s) (@bc K _ _ E _ _ i.toRingHom.toAlgebra b (placeUnderAlongHom Φ s)) =
      psum (k / deg Φ (s.comp i)) (b (placeUnderAlongHom Φ (s.comp i))) := by
  let _ : Algebra K E := i.toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have hu : (placeUnderAlongHom Φ s).under (𝓞 K) = placeUnderAlongHom Φ (s.comp i) := by
    apply HeightOneSpectrum.ext
    ext x
    rfl
  have := PlacesOfExtension.liesOver_of hu
  have ht : deg Φ s = deg Φ (s.comp i) * (placeUnderAlongHom Φ s).asIdeal.inertiaDeg (𝓞 K) :=
    Ideal.inertiaDeg_tower (placeUnderAlongHom Φ (s.comp i)).asIdeal (placeUnderAlongHom Φ s).asIdeal
  obtain ⟨c, rfl⟩ := (fix_iff Φ hI s k).1 h
  rw [bc, psum_pow, hu, Nat.mul_div_cancel_left _ (deg_pos Φ s), ht, mul_assoc,
    Nat.mul_div_cancel_left _ (deg_pos Φ _)]

variable {K' : Type} [Field K'] [NumberField K'] [Algebra F K']

theorem hom_ext (i : K →ₐ[F] E) (j : K' →ₐ[F] E) (h : i.fieldRange ⊔ j.fieldRange = ⊤) (s s' : E →ₐ[F] L)
    (h1 : s.comp i = s'.comp i) (h2 : s.comp j = s'.comp j) : s = s' := by
  let A : IntermediateField F E := (AlgHom.equalizer s s').toIntermediateField fun x hx => by
    simp only [AlgHom.mem_equalizer] at hx ⊢
    rw [map_inv₀, map_inv₀, hx]
  have : (⊤ : IntermediateField F E) ≤ A := by
    rw [← h]
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h1 x
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h2 x
  ext x
  exact this (IntermediateField.mem_top (x := x))

theorem term_tensorSatake_baseChange (hI : Φ.P.inertia Gal(L/F) = ⊥) (i : K →ₐ[F] E) (j : K' →ₐ[F] E)
    (h : i.fieldRange ⊔ j.fieldRange = ⊤) (s : E →ₐ[F] L) (b : Fam K) (b' : Fam K') (k : ℕ) :
    term Φ k (tensorSatake (@bc K _ _ E _ _ i.toRingHom.toAlgebra b) (@bc K' _ _ E _ _ j.toRingHom.toAlgebra b')) s =
      term Φ k b (s.comp i) * term Φ k b' (s.comp j) := by
  by_cases c : (Φ.σ : Gal(L/F)) ^ k • s = s
  · have c1 : (Φ.σ : Gal(L/F)) ^ k • s.comp i = s.comp i := congrArg (fun y => AlgHom.comp y i) c
    have c2 : (Φ.σ : Gal(L/F)) ^ k • s.comp j = s.comp j := congrArg (fun y => AlgHom.comp y j) c
    rw [term, term, term, if_pos c, if_pos c1, if_pos c2, tensorSatake, psum_pairs, psum_baseChange Φ hI i s b k c,
      psum_baseChange Φ hI j s b' k c]
  · rw [term, if_neg c]
    by_cases c1 : (Φ.σ : Gal(L/F)) ^ k • s.comp i = s.comp i
    · have c2 : ¬ (Φ.σ : Gal(L/F)) ^ k • s.comp j = s.comp j := fun c2 => c (hom_ext i j h _ _ c1 c2)
      rw [term, term, if_neg c2, mul_zero]
    · rw [term, if_neg c1, zero_mul]

end

theorem unr_frob (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] :
    ∀ᶠ v : Pl F in cofinite, ∃ Φ : ArtinSatoTate.FrobAt L v, Φ.P.inertia Gal(L/F) = ⊥ := by
  filter_upwards [PlacesOfExtension.unrEv (F := F) (K := L)] with v hv
  obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F L v
  refine ⟨Φ, ?_⟩
  have := Φ.lies
  have := Φ.prime
  have hb : Φ.P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _
  have he := hv ⟨Φ.P, Φ.prime, hb⟩ (HeightOneSpectrum.ext Φ.lies.over.symm)
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Φ.P.IsMaximal := Φ.prime.isMaximal hb
  rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Φ.P Gal(L/F)]
  exact he

end TransferCuspidality.ComplexMultisetPowerSums
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality.ComplexMultisetPowerSums

theorem reps (G X : Type) [Group G] [MulAction G X] [Fintype X] :
    ∃ T : Finset X, ∀ p : X, ∃! t, t ∈ T ∧ ∃ g : G, g • t = p := by
  refine ⟨Finset.univ.image fun p => (Quotient.mk (MulAction.orbitRel G X) p).out, fun p =>
    ⟨(Quotient.mk (MulAction.orbitRel G X) p).out, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p), ?_⟩, ?_⟩⟩
  · have h : (MulAction.orbitRel G X) _ _ := (MulAction.orbitRel G X).symm (Quotient.mk_out (s := MulAction.orbitRel G X) p)
    exact MulAction.orbitRel_apply.1 h
  · rintro t ⟨ht, g, rfl⟩
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 ht
    congr 1
    refine Eq.trans (Quotient.out_eq _).symm (Quotient.sound ?_)
    exact (MulAction.orbitRel G X).symm (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)

theorem exists_field (F K K' : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra F K] [Algebra F K'] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
    IsGalois F L ∧ Nonempty (K →ₐ[F] L) ∧ Nonempty (K' →ₐ[F] L) := by
  let Ω := AlgebraicClosure F
  let a : K →ₐ[F] Ω := IsAlgClosed.lift
  let a' : K' →ₐ[F] Ω := IsAlgClosed.lift
  have : Nonempty (K →ₐ[F] Ω) := ⟨a⟩
  have : Nonempty (K' →ₐ[F] Ω) := ⟨a'⟩
  let L : IntermediateField F Ω := IntermediateField.normalClosure F K Ω ⊔ IntermediateField.normalClosure F K' Ω
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_sup _ _
  have : Normal F L := IntermediateField.normal_sup F Ω _ _
  have : NumberField L := NumberField.of_module_finite F L
  refine ⟨L, inferInstance, inferInstance, inferInstance, {}, ⟨a.codRestrict L.toSubalgebra fun x => ?_⟩,
    ⟨a'.codRestrict L.toSubalgebra fun x => ?_⟩⟩
  · exact (a.fieldRange_le_normalClosure.trans le_sup_left : _ ≤ L) ⟨x, rfl⟩
  · exact (a'.fieldRange_le_normalClosure.trans le_sup_right : _ ≤ L) ⟨x, rfl⟩

theorem conj_emb {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L] [IsGalois F L]
    (e s : E →ₐ[F] L) : ∃ g : Gal(L/F), g • e = s := by
  let _ : Algebra E L := e.toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  refine ⟨AlgEquiv.ofBijective (s.liftNormal L) (AlgHom.normal_bijective F L L _), ?_⟩
  ext x
  exact s.liftNormal_commutes L x

end TransferCuspidality.ComplexMultisetPowerSums

open TransferCuspidality.ComplexMultisetPowerSums in
theorem TransferCuspidality.local_mackey_formula : TransferCuspidality.LocalMackeyFormula := by
  intro F K K' _ _ _ _ _ _ _ _
  obtain ⟨L, _, _, _, hG, ⟨a⟩, ⟨a'⟩⟩ := exists_field F K K'
  obtain ⟨T, hT⟩ := reps Gal(L/F) ((K →ₐ[F] L) × (K' →ₐ[F] L))
  refine ⟨L, inferInstance, inferInstance, inferInstance, T, hG, ⟨a⟩, ⟨a'⟩, fun p => ?_, ?_⟩
  · obtain ⟨t, ⟨h1, g, h2⟩, h3⟩ := hT p
    refine ⟨t, ⟨h1, g, congrArg Prod.fst h2, congrArg Prod.snd h2⟩, ?_⟩
    rintro t' ⟨h4, g', h5, h6⟩
    exact h3 t' ⟨h4, g', Prod.ext h5 h6⟩
  intro M _ _ _ i j e hM b b'
  let B : (Σ t : T, (M t →ₐ[F] L)) → (K →ₐ[F] L) × (K' →ₐ[F] L) := fun x => (x.2.comp (i x.1), x.2.comp (j x.1))
  have hB : ∀ (t : T) (g : Gal(L/F)), B ⟨t, g • e t⟩ = g • t.1 := fun t g =>
    Prod.ext (congrArg (fun y => g • y) (hM t).2.1) (congrArg (fun y => g • y) (hM t).2.2)
  have bij : Function.Bijective B := by
    constructor
    · rintro ⟨t, s⟩ ⟨t', s'⟩ h
      have ht : t = t' := by
        obtain ⟨g, rfl⟩ := conj_emb (e t) s
        obtain ⟨g', rfl⟩ := conj_emb (e t') s'
        rw [hB, hB] at h
        exact Subtype.ext ((hT (g' • t'.1)).unique ⟨t.2, g, h⟩ ⟨t'.2, g', rfl⟩)
      subst ht
      rw [hom_ext (i t) (j t) (hM t).1 s s' (congrArg Prod.fst h) (congrArg Prod.snd h)]
    · intro p
      obtain ⟨t, ⟨h1, g, h2⟩, _⟩ := hT p
      exact ⟨⟨⟨t, h1⟩, g • e ⟨t, h1⟩⟩, (hB _ _).trans h2⟩
  filter_upwards [unr_frob F L] with v hv
  obtain ⟨Φ, hI⟩ := hv
  refine psum_inj fun k => ?_
  rw [TransferCuspidality.tensorSatake, psum_pairs, psum_automorphicInduction Φ hI a, psum_automorphicInduction Φ hI a', Finset.sum_apply, psum_sum, Finset.sum_mul_sum,
    ← Finset.sum_product', Finset.univ_product_univ,
    ← bij.sum_comp (fun p => term Φ k b p.1 * term Φ k b' p.2), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [psum_automorphicInduction Φ hI (e t)]
  exact Finset.sum_congr rfl fun s _ => (term_tensorSatake_baseChange Φ hI (i t) (j t) (hM t).1 s b b' k).symm

end
end
