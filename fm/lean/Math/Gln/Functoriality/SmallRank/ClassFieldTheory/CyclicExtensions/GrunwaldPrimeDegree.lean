import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.B
noncomputable section
namespace AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces

lemma exT (hC : Chebotarev) (k E : Fld) [NumberField k] [FiniteDimensional ℚ E] (hE : k ≤ E)
    (S B : Finset (HeightOneSpectrum (𝓞 k))) {m : ℕ} (hm : 0 < m) {ζ : Qb} (hζ : IsPrimitiveRoot ζ m) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧
      (∀ t ∈ T, ∃ (Q : Ideal Zb) (_ : Q.IsMaximal), placeUnderMaximalIdeal₃ k Q = t ∧ SplitAt Q k E) ∧
      ∀ u : kˣ, (∀ v ∉ S, (m : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ c : k, t.valuation k (c ^ m / u - 1) < 1) →
      ∃ y : Qb, y ^ m = ((u : k) : Qb) ∧ ∀ h ∈ Gal k, h ζ = ζ → h ∈ Gal E → h y = y := by
  have := fd_adjoin ζ
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hm.ne'
  obtain ⟨U, hU⟩ := vFinite k m hm S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hm
  have hkN : k ≤ k ⊔ IntermediateField.adjoin ℚ {ζ} ⊔ E := le_sup_left.trans le_sup_left
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hC hkN B' hB (y u)
  refine ⟨U.image fun u => placeUnderMaximalIdeal₃ k (Q u), Finset.disjoint_left.2 fun v hv => ?_, fun t ht => ?_,
    fun u hu hT => ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hB' _ (hQB u)).1
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨Q u, hQ u, rfl, fun g hg => Gal_anti le_sup_right (hQs u hg)⟩
  obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
  have hyN : y u₀ ∈ k ⊔ IntermediateField.adjoin ℚ {ζ} ⊔ E := by
    by_contra hc
    obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
    obtain ⟨c, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
    refine hne (root_fixed_of_approximation₂ (hB' _ (hQB u₀)).2 u₀ (c := c / b) ?_ (hy u₀) hφ.2 hφ.1
      fun e he => NumberField.RingOfIntegers.ext ?_)
    · rw [div_pow, div_div, mul_comm]; simpa using hz
    · exact fix_mu' hm hζ (mem_Gal_adjoin.1 (Gal_anti (le_sup_right.trans le_sup_left) (hQs u₀ hφ)))
        (congrArg (fun x : Zb => (x : Qb)) he)
  refine ⟨y u₀ * ((b : k) : Qb), by rw [mul_pow, hy]; simp, fun h hh e hE' => ?_⟩
  rw [map_mul, mem_Gal.1 hh _ (b : k).2,
    mem_Gal.1 (show h ∈ Gal (k ⊔ IntermediateField.adjoin ℚ {ζ} ⊔ E) by
      rw [Gal_sup, Gal_sup]; exact ⟨⟨hh, mem_Gal_adjoin.2 e⟩, hE'⟩) _ hyN]

lemma exists_pow_or_sq_in_quadratic_extension (hC : Chebotarev) (k E : Fld) [NumberField k] [FiniteDimensional ℚ E] (hE : k ≤ E)
    (h2 : (Gal E).relIndex (Gal k) = 2) (S : Finset (HeightOneSpectrum (𝓞 k))) {r : ℕ} (hr : r.Prime) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T S ∧
      (∀ t ∈ T, ∃ (Q : Ideal Zb) (_ : Q.IsMaximal), placeUnderMaximalIdeal₃ k Q = t ∧ SplitAt Q k E) ∧ ∀ u : kˣ,
      (∀ v ∉ S, (r : ℤ) ∣ ord v u) → (∀ t ∈ T, ∃ z, loc t u = z ^ r) →
      (∃ w, u = w ^ r) ∨ (r = 2 ∧ ∃ y ∈ E, y ∉ k ∧ y ^ 2 = ((u : k) : Qb)) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  obtain ⟨T, h1, hs, h3⟩ := exT hC k E hE S S hr.pos hζ
  refine ⟨T, h1, hs, fun u hu hT => ?_⟩
  obtain ⟨y, hy, hf⟩ := h3 u hu fun t ht => (hT t ht).elim (approx t u)
  have hu0 : ((u : k) : Qb) ≠ 0 := by simp
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hr.ne_zero] at hy; exact hu0 hy.symm
  by_cases r2 : r = 2
  · subst r2
    have hz : ζ = -1 := by
      have := hζ.eq_neg_one_of_two_right; exact this
    have yE : y ∈ E := mem_of_fixed fun g hg => hf g (Gal_anti hE hg) (by rw [hz, map_neg, map_one]) hg
    by_cases yk : y ∈ k
    · left
      have h0 : (⟨y, yk⟩ : k) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
      exact ⟨Units.mk0 _ h0, Units.ext (Subtype.ext (by simpa using hy.symm))⟩
    · exact .inr ⟨rfl, y, yE, yk, hy⟩
  left
  have hf' : ∀ h ∈ Gal k, h ζ = ζ → h y = y := fun h hh e => by
    have : NumberField E := { to_finiteDimensional := inferInstance }
    have hh2 : h * h ∈ Gal E := (WeilDeligneTheory.A.mul_iff h2 hh hh).2 Iff.rfl
    have e2 : (h * h) y = y := hf _ (mul_mem hh hh) (by rw [AlgEquiv.mul_apply, e, e]) hh2
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := h y / y) (by
      rw [div_pow, ← map_pow, hy, mem_Gal.1 hh _ (u : k).2, div_self hu0])
    have e1 : h y = ζ ^ i * y := by rw [hi]; field_simp
    have e3 : (h * h) y = ζ ^ (2 * i) * y := by
      rw [AlgEquiv.mul_apply, e1, map_mul, map_pow, e, e1, pow_mul, sq, ← mul_assoc, ← pow_add]; ring_nf
    rw [e2] at e3
    have e4 : ζ ^ (2 * i) = 1 := mul_right_cancel₀ hy0 (e3.symm.trans (one_mul y).symm)
    have e5 : r ∣ i := by
      have := (hζ.pow_eq_one_iff_dvd _).1 e4
      exact (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hr Nat.prime_two).2 r2) this)
    rw [e1, (hζ.pow_eq_one_iff_dvd _).2 e5, one_mul]
  obtain ⟨d, j, e, hj, w, hw⟩ := sah_lemma_cyclotomic hr.pos hζ u hy hf'
  rcases (Nat.dvd_prime hr).1 ⟨j, e⟩ with rfl | rfl
  · exact ⟨w, by simpa using hw⟩
  · obtain rfl : j = 1 := (Nat.mul_eq_left hr.ne_zero).1 e.symm
    have : y ∈ k := mem_of_fixed fun g hg => hf' g hg (mem_Gal.1 hg _ (by simpa using hj))
    have h0 : (⟨y, this⟩ : k) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
    exact ⟨Units.mk0 _ h0, Units.ext (Subtype.ext (by simpa using hy.symm))⟩

lemma muT (hC : Chebotarev) (k E : Fld) [NumberField k] [FiniteDimensional ℚ E] (hE : k ≤ E)
    (h2 : (Gal E).relIndex (Gal k) = 2) {r : ℕ} (hr : r.Prime) (S : Finset (HeightOneSpectrum (𝓞 k)))
    (l : IdeleGroup₄ k →* Multiplicative (ZMod r)) (hl : ∀ᶠ a in 𝓝 1, l a = 1)
    (hq : r = 2 → ∀ u : kˣ, (∃ y ∈ E, y ∉ k ∧ y ^ 2 = ((u : k) : Qb)) → l (principalIdele₄ k u) = 1) :
    ∃ (μ : IdeleGroup₄ k →* Multiplicative (ZMod r)) (T : Finset (HeightOneSpectrum (𝓞 k))), Disjoint T S ∧
      (∀ t ∈ T, ∃ (Q : Ideal Zb) (_ : Q.IsMaximal), placeUnderMaximalIdeal₃ k Q = t ∧ SplitAt Q k E) ∧
      IsOpen (μ.ker : Set (IdeleGroup₄ k)) ∧ (∀ u, μ (principalIdele₄ k u) = 1) ∧
      ∀ a ∈ IdelesUnitOutside₂ (S : Set _), (∀ t ∈ T, ∃ y, y ^ r = evI t a) → μ a = l a := by
  obtain ⟨T, hd, hs, hT⟩ := exists_pow_or_sq_in_quadratic_extension hC k E hE h2 S hr
  let U : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ (S : Set _) ⊓ ⨅ t, ⨅ _ : t ∈ T, (powMonoidHom r).range.comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (S : Set _) ∧ ∀ t ∈ T, ∃ y, y ^ r = evI t a := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  obtain ⟨μ, hμ, hU⟩ := extend_U hr U (principalIdele₄ k) l fun b hb u z hz => by
    have e : ∀ v, CharactersWithLocalConditions.loc v u = evI v (principalIdele₄ k u) := fun v => (ideleComponent_principalIdele₂ v u).symm
    rcases hT u (fun v hv => by
      have := congrArg (fun a => Valued.v (evI v a : v.adicCompletion k)) hz
      simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        mem_idelesUnitOutside₂.1 ((mU b).1 hb).1 v hv, one_mul] at this
      rw [ord_eq, dvd_neg, e, this, log_pow]
      exact Dvd.intro _ rfl) (fun t ht => by
      obtain ⟨y, hy⟩ := ((mU b).1 hb).2 t ht
      refine ⟨evI t z / y, ?_⟩
      rw [div_pow, hy, ← map_pow, ← hz, e, map_mul, mul_div_cancel_left]) with ⟨w, rfl⟩ | ⟨r2, hy⟩
    · rw [map_pow, map_pow, pow_r]
    · exact hq r2 u hy
  refine ⟨μ, T, hd, hs, Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ T, ∃ y, evI v a = y ^ r := (eventually_all_finset T).2 fun v _ =>
      (continuous_ideleComponent₄ v).continuousAt.eventually (by rw [map_one]; exact pow_nhds v hr.ne_zero)
    filter_upwards [this, hl, (isOpen_idelesUnitOutside (S : Set _)).mem_nhds (one_mem _)] with a h h' ha
    show μ a = 1
    rw [hU a ((mU a).2 ⟨ha, fun t ht => (h t ht).imp fun _ => Eq.symm⟩), h']), hμ,
    fun a ha hT' => hU a ((mU a).2 ⟨ha, hT'⟩)⟩
end AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

section
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']

theorem comap_ne_bot (f : k →+* k') (w : Pl k') : w.asIdeal.comap (RingOfIntegers.mapRingHom f) ≠ ⊥ := by
  letI := f.toAlgebra
  intro e
  exact w.ne_bot (Ideal.eq_bot_of_comap_eq_bot (R := 𝓞 k) e)

def comapPlace₂ (f : k →+* k') (w : Pl k') : Pl k :=
  ⟨w.asIdeal.comap (RingOfIntegers.mapRingHom f), Ideal.comap_isPrime _ _, comap_ne_bot f w⟩

theorem below_eq_comapPlace₂ (f : k →+* k') (w : Pl k') : below f w = comapPlace₂ f w := by
  have ex : ∃ v : Pl k, ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal :=
    ⟨comapPlace₂ f w, fun x => Iff.rfl⟩
  have := Classical.epsilon_spec ex
  exact HeightOneSpectrum.ext (Ideal.ext this)

theorem below_asIdeal (f : k →+* k') (w : Pl k') :
    (below f w).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
  rw [below_eq_comapPlace₂]; rfl

theorem mem_below (f : k →+* k') (w : Pl k') (x : 𝓞 k) :
    x ∈ (below f w).asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := by
  rw [below_asIdeal]; rfl

theorem below_eq_iff (f : k →+* k') (w : Pl k') (v : Pl k) :
    below f w = v ↔ w.asIdeal.comap (RingOfIntegers.mapRingHom f) = v.asIdeal := by
  rw [below_eq_comapPlace₂]
  exact ⟨fun e => by rw [← e]; rfl, fun e => HeightOneSpectrum.ext e⟩

theorem below_comp (f : k →+* k') (g : k' →+* k'') (w : Pl k'') :
    below (g.comp f) w = below f (below g w) := by
  rw [below_eq_iff, below_asIdeal, below_asIdeal, Ideal.comap_comap]; rfl

theorem below_id (w : Pl k) : below (RingHom.id k) w = w := by
  rw [below_eq_iff]; rfl

theorem below_ext {f g : k →+* k'} (e : f = g) (w : Pl k') : below f w = below g w := by rw [e]

theorem incl_trans (h : k ≤ k') (h' : k' ≤ k'') : incl (h.trans h') = (incl h').comp (incl h) := rfl

theorem incl_refl : incl (le_refl k) = RingHom.id k := rfl

theorem placeUnder_trans (h : k ≤ k') (h' : k' ≤ k'') (w : Pl k'') : und (h.trans h') w = und h (und h' w) :=
  below_comp (incl h) (incl h') w

theorem placeUnder_refl₃ (v : Pl k) : und (le_refl k) v = v := below_id v

theorem placeBelow_asIdeal_eq (h : k ≤ k') (w : Pl k') :
    (und h w).asIdeal = (letI := (incl h).toAlgebra; w.asIdeal.under (𝓞 k)) := below_asIdeal _ _

theorem placeBelow_eq_iff₃ (h : k ≤ k') (w : Pl k') (v : Pl k) :
    und h w = v ↔ (letI := (incl h).toAlgebra; w.asIdeal.under (𝓞 k)) = v.asIdeal := below_eq_iff _ _ _

theorem mem_placesOver₅ {h : k ≤ k'} {v : Pl k} {w : Pl k'} : w ∈ BaseChangeAndInduction.ov h v ↔ und h w = v := by
  rw [placeBelow_eq_iff₃]; letI := (incl h).toAlgebra; exact AutomorphicRepresentationsGL.mem_placesOver_iff₃

theorem under_eq_placeUnder_of_under {h : k ≤ k'} {w : Pl k'} {P : Ideal Zb} (hP : P.under (𝓞 k') = w.asIdeal) :
    P.under (𝓞 k) = (und h w).asIdeal := by
  rw [placeBelow_asIdeal_eq, ← hP]; rfl

theorem exists_placeUnder_eq (h : k ≤ k') (v : Pl k) : ∃ w, und h w = v := by
  letI := (incl h).toAlgebra
  have := v.isMaximal
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 k') v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 k'))]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun e' => ?_⟩, (placeBelow_eq_iff₃ _ _ _).2 e⟩
  subst e'
  exact v.ne_bot (by rw [← e]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 k')))

theorem finite_places_above₂ (h : k ≤ k') (v : Pl k) : {w | und h w = v}.Finite := by
  convert (BaseChangeAndInduction.ov h v).finite_toSet using 1
  ext w; exact mem_placesOver₅.symm

end
section cm
variable {k : Fld} [NumberField k] [IsCMField k]

theorem conjPlace_asIdeal_eq_comap (v : Pl k) : (cv v).asIdeal =
    v.asIdeal.comap (RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom) := below_asIdeal _ _

theorem conjPlace_conjPlace₂ (v : Pl k) : cv (cv v) = v := by
  unfold cv
  rw [← below_comp]
  convert below_id v
  ext x; exact congrArg _ (IsCMField.complexConj_apply_apply _ x)

end cm
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

section
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']

theorem conj_incl [IsCMField k] [IsCMField k'] (h : k ≤ k') (x : k) :
    IsCMField.complexConj k' (incl h x) = incl h (IsCMField.complexConj k x) := by
  let ψ : k' →+* ℂ := Classical.choice inferInstance
  apply ψ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  have := IsCMField.complexEmbedding_complexConj (K := k) (ψ.comp (incl h)) x
  simp only [RingHom.comp_apply] at this
  exact this.symm

theorem placeBelow_conjPlace [IsCMField k] [IsCMField k'] (h : k ≤ k') (w : Pl k') : und h (cv w) = cv (und h w) := by
  show below (incl h) (below _ w) = below _ (below (incl h) w)
  rw [← below_comp, ← below_comp]
  exact below_ext (RingHom.ext fun x => conj_incl h x) w

theorem split_of_split_placeBelow [IsCMField k] [IsCMField k'] (h : k ≤ k') (w : Pl k') (hs : Split (und h w)) : Split w :=
  fun e => hs (by rw [← placeBelow_conjPlace, e])

theorem absNorm_eq_card (I : Ideal (𝓞 k)) : Ideal.absNorm I = Nat.card (𝓞 k ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem card_quot_comap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hs : Function.Surjective f)
    (I : Ideal S) : Nat.card (R ⧸ I.comap f) = Nat.card (S ⧸ I) := by
  exact Nat.card_eq_of_bijective _ ⟨Ideal.quotientMap_injective (I := I) (f := f),
    Ideal.quotientMap_surjective (H := le_refl _) hs⟩

theorem qv_conjPlace_eq [IsCMField k] (v : Pl k) : SymplecticTransfer.qv (cv v) = SymplecticTransfer.qv v := by
  let f := RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom
  have hs : Function.Surjective f := fun y => ⟨f y, by
    ext; exact congrArg _ (IsCMField.complexConj_apply_apply _ (y : k))⟩
  have key : Ideal.absNorm (v.asIdeal.comap f) = Ideal.absNorm v.asIdeal := by
    rw [absNorm_eq_card, absNorm_eq_card]
    exact card_quot_comap f hs v.asIdeal
  unfold SymplecticTransfer.qv
  rw [conjPlace_asIdeal_eq_comap]
  exact congrArg _ key

theorem absNorm_eq_absNorm_placeUnder_pow (h : k ≤ k') (w : Pl k') :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (und h w).asIdeal ^ fd h w ∧ 1 < Ideal.absNorm (und h w).asIdeal := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k' w
  have e' := under_eq_placeUnder_of_under (h := h) e
  haveI := hP
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
  have one := WeilDeligneTheory.one_lt_residueCard₁₃ k P
  unfold GaloisComparison.qq at hf one
  rw [e', ← absNorm_eq_card] at one
  rw [e, e', ← absNorm_eq_card, ← absNorm_eq_card] at hf
  refine ⟨?_, one⟩
  rw [fd, hf, Nat.log_pow one]

theorem fd_trans (h : k ≤ k') (h' : k' ≤ k'') (w : Pl k'') :
    fd (h.trans h') w = fd h (und h' w) * fd h' w := by
  obtain ⟨a1, o1⟩ := absNorm_eq_absNorm_placeUnder_pow h (und h' w)
  obtain ⟨a2, -⟩ := absNorm_eq_absNorm_placeUnder_pow h' w
  have u : und (h.trans h') w = und h (und h' w) := placeUnder_trans h h' w
  calc fd (h.trans h') w = Nat.log (Ideal.absNorm (und h (und h' w)).asIdeal)
        (Ideal.absNorm (und h (und h' w)).asIdeal ^ (fd h (und h' w) * fd h' w)) := by
          rw [pow_mul, ← a1, ← a2, fd, u]
    _ = _ := Nat.log_pow o1 _

theorem ncard_places_above_eq_card_ov (h : k ≤ k') (v : Pl k) : {w | und h w = v}.ncard = (BaseChangeAndInduction.ov h v).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext w; exact mem_placesOver₅.symm

theorem splitIn_trans (h : k ≤ k') (h' : k' ≤ k'') (v : Pl k) (hv : SplitIn h v)
    (hw : ∀ w, und h w = v → SplitIn h' w) : SplitIn (h.trans h') v := by
  unfold SplitIn at *
  rw [ncard_places_above_eq_card_ov] at *
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Pl k'' => und h' a) (t := BaseChangeAndInduction.ov h v) (fun a ha => by
    rw [Finset.mem_coe, mem_placesOver₅, placeUnder_trans h h'] at ha; exact Finset.mem_coe.2 (mem_placesOver₅.2 ha))]
  have : ∀ b ∈ BaseChangeAndInduction.ov h v, ((BaseChangeAndInduction.ov (h.trans h') v).filter fun a => und h' a = b).card = k'.relfinrank k'' := by
    intro b hb
    rw [← hw b (mem_placesOver₅.1 hb), ncard_places_above_eq_card_ov]
    congr 1; ext a
    simp only [Finset.mem_filter, mem_placesOver₅]
    exact ⟨fun x => x.2, fun x => ⟨by rw [placeUnder_trans h h', x]; exact mem_placesOver₅.1 hb, x⟩⟩
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hv,
    IntermediateField.relfinrank_mul_relfinrank h h']

theorem splitIn_refl (v : Pl k) : SplitIn (le_refl k) v := by
  unfold SplitIn
  rw [IntermediateField.relfinrank_self]
  convert Set.ncard_singleton v
  ext w; simp [placeUnder_refl₃]

theorem ovr_preimage_placeBelow (h : k ≤ k') (S : Set (Pl k)) : ovr {w | und h w ∈ S} = ovr S := by
  ext P
  constructor
  · rintro ⟨hP, w, hw, e⟩
    exact ⟨hP, und h w, hw, under_eq_placeUnder_of_under e⟩
  · rintro ⟨hP, v, hv, e⟩
    haveI := hP
    let w : Pl k' := ⟨P.under (𝓞 k'), inferInstance, CharactersWithLocalConditions.under_ne_bot k' P⟩
    refine ⟨hP, w, ?_, rfl⟩
    have : und h w = v := HeightOneSpectrum.ext ((under_eq_placeUnder_of_under (h := h) (w := w) rfl).symm.trans e)
    simpa [this] using hv

end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem mem_Gal_bot (g : G) : g ∈ Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem exists_cc (k : Fld) [NumberField k] [IsCMField k] :
    ∃ c : G, c ∉ Gal k ∧ ∀ x : k, c (x : Qb) = ((IsCMField.complexConj k x : k) : Qb) := by
  let ψ : k →+* ℂ := Classical.choice inferInstance
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext k ψ
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hck : ∀ x : k, c (x : Qb) = ((IsCMField.complexConj k x : k) : Qb) := fun x => by
    apply φ.injective
    rw [hc, hφ x, hφ, IsCMField.complexEmbedding_complexConj]
  refine ⟨c, fun hm => IsCMField.complexConj_ne_one (K := k) ?_, hck⟩
  ext x
  have := hck x
  rw [CharactersWithLocalConditions.mem_Gal.1 hm _ x.2] at this
  exact this.symm

theorem split_infinite (k : Fld) [NumberField k] [IsCMField k] : {v : Pl k | Split v}.Infinite := by
  have hC : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨c, hcn, hck⟩ := exists_cc k
  obtain ⟨N, hNf, hkN, hN⟩ := CharactersWithLocalConditions.exists_normal k
  haveI := hNf
  intro hfin
  have hp : ∀ v : Pl k, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    haveI := hP
    obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP⟩
  choose p hp1 hp2 using hp
  obtain ⟨P, hP, hB, hI, φ', hF, hg⟩ := hC ⊥ N hNf ⟨bot_le, fun g _ h hh => hN g h hh⟩ 1 (mem_Gal_bot 1)
    (hfin.toFinset.image p) (fun q hq => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq; exact hp1 v)
  haveI := hP
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have hφN : φ' ∈ Gal N := by simpa using hg
  have hD : Dec P ≤ Gal N := fun g hg' => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N bot_le hF (mem_Gal_bot g) hg'
    exact mul_mem (mul_mem (pow_mem hφN j) (hI hi)) hn
  let v : Pl k := ⟨P.under (𝓞 k), inferInstance, CharactersWithLocalConditions.under_ne_bot k P⟩
  have hv : Split v := by
    intro e
    have h1 : (c⁻¹ • P).under (𝓞 k) = P.under (𝓞 k) := by
      have e' := congrArg HeightOneSpectrum.asIdeal e
      rw [conjPlace_asIdeal_eq_comap] at e'
      refine Eq.trans ?_ e'
      ext x
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, Ideal.mem_comap]
      apply Iff.of_eq; congr 1
      apply Subtype.ext
      exact hck x
    obtain ⟨g, hgk, e2⟩ := CharactersWithLocalConditions.trans_primes k P (c⁻¹ • P) h1.symm
    have hd : g⁻¹ * c⁻¹ ∈ Dec P := by
      rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e2, inv_smul_smul]
    have : c⁻¹ ∈ Gal k := by
      have := mul_mem hgk (CharactersWithLocalConditions.Gal_anti hkN (hD hd))
      rwa [mul_inv_cancel_left] at this
    exact hcn (by simpa using inv_mem this)
  have hmem : v ∈ hfin.toFinset := by simpa using hv
  exact hB _ (Finset.mem_image_of_mem p hmem) ((CharactersWithLocalConditions.nat_mem_under k P _).1 (hp2 v))

end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem splitF : SplitF := by
  intro k k' k'' _ _ _ h h'
  refine ⟨fun w => ⟨placeUnder_trans h h' w, fd_trans h h' w⟩,
    fun v => ⟨finite_places_above₂ h v, exists_placeUnder_eq h v, splitIn_trans h h' v⟩,
    ovr_preimage_placeBelow h, fun v => ⟨placeUnder_refl₃ v, splitIn_refl v⟩, ?_⟩
  intro _
  exact ⟨fun v => ⟨conjPlace_conjPlace₂ v, qv_conjPlace_eq v⟩, split_infinite k, split_of_split_placeBelow h⟩

end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

variable {B : Set (Ideal Zb)}

theorem tower_le {k k' : Fld} (t : Tower B k k') : k ≤ k' := by
  induction t with
  | refl => exact le_refl _
  | @step k' k'' i1 i2 i3 i4 d s σ η C t hd hu hv ih => exact ih.trans C.le

theorem tower_trans {k k' k'' : Fld} (t1 : Tower B k k') (t2 : Tower B k' k'') : Tower B k k'' := by
  induction t2 with
  | refl => exact t1
  | @step m m' i1 i2 i3 i4 d s σ η C t hd hu hv ih => exact Tower.step _ m m' d s σ η C ih hd hu hv

theorem tower_mono {k k' : Fld} (t : Tower B k k') {B' : Set (Ideal Zb)} (hB : B' ⊆ B) : Tower B' k k' := by
  induction t with
  | refl => exact Tower.refl _
  | @step m m' i1 i2 i3 i4 d s σ η C t hd hu hv ih =>
    exact Tower.step _ m m' d s σ η C ih hd hu fun v => (hv v).imp_right (Or.imp_right fun x =>
      ⟨x.1, x.2.mono_right hB⟩)

theorem tower_base {k k' : Fld} (t : Tower B k k') [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k']
    (hb : Base k) : Base k' := by
  have hle := tower_le t
  cases t with
  | refl => exact hb
  | @step m _ i1 i2 i3 i4 d s σ η C t hd hu hv =>
    obtain ⟨-, E₀, a, b, ⟨m, x, c1, c2, c3⟩, e⟩ := hb
    exact ⟨hu, E₀, a, b.trans hle, ⟨m, x, c1, hle c2, c3⟩, e⟩

theorem galOver_sup {k k' X : Fld} (hle : k ≤ k') (hX : GalOver k X) : GalOver k' (X ⊔ k') := by
  refine ⟨le_sup_right, fun g hg h hh => ?_⟩
  rw [CharactersWithLocalConditions.Gal_sup] at hh ⊢
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
  exact Subgroup.mem_inf.2 ⟨hX.2 g (CharactersWithLocalConditions.Gal_anti hle hg) h h1,
    (Gal k').mul_mem ((Gal k').mul_mem hg h2) ((Gal k').inv_mem hg)⟩

theorem disj_trans {k k' k'' X : Fld} (hD : LinearlyDisjointFromGalois k k' X) (hD' : LinearlyDisjointFromGalois k' k'' (X ⊔ k')) : LinearlyDisjointFromGalois k k'' X := by
  intro g hg
  obtain ⟨h1, h1m, e1⟩ := hD g hg
  obtain ⟨h, hm, e⟩ := hD' h1 h1m
  refine ⟨h, hm, ?_⟩
  have e' := CharactersWithLocalConditions.Gal_anti le_sup_left e
  have := mul_mem e' e1
  rwa [mul_assoc, mul_inv_cancel_left] at this

theorem towerF : TowerF := by
  intro B k k' t
  exact ⟨tower_le t, fun k'' t' => tower_trans t t', fun B' hB => tower_mono t hB,
    fun k'' X _ _ _ hX hD => ⟨galOver_sup (tower_le t) hX, fun hD' => disj_trans hD hD'⟩,
    fun hb => tower_base t hb⟩

end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable (k : Fld) [NumberField k] [IsCMField k]

def kR : IntermediateField ℚ k := (maximalRealSubfield k).toIntermediateField fun x φ => by simp
def kp : Fld := (kR k).map k.val
theorem maximalRealSubfield_le₃ : kp k ≤ k := by rintro _ ⟨x, -, rfl⟩; exact x.2
def realSubfieldEquivImage : kR k ≃ₐ[ℚ] kp k := IntermediateField.equivMap (kR k) k.val
instance : FiniteDimensional ℚ (kp k) := (realSubfieldEquivImage k).toLinearEquiv.finiteDimensional
instance : NumberField (kp k) := { to_finiteDimensional := inferInstance }
instance : IsTotallyReal (kR k) := inferInstanceAs (IsTotallyReal (maximalRealSubfield k))
instance : IsTotallyReal (kp k) := IsTotallyReal.ofRingEquiv (realSubfieldEquivImage k).toRingEquiv
theorem relIndex_gal_realSubfield_eq_two : (Gal k).relIndex (Gal (kp k)) = 2 := by
  have := Subgroup.relIndex_mul_index (Gal_anti (maximalRealSubfield_le₃ k))
  rw [gal_index, gal_index, show Module.finrank ℚ (kp k) = Module.finrank ℚ (kR k) from
    (realSubfieldEquivImage k).toLinearEquiv.finrank_eq.symm, ← Module.finrank_mul_finrank ℚ (kR k) k,
    show Module.finrank (kR k) k = 2 from
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield k) k, mul_comm] at this
  exact mul_left_cancel₀ Module.finrank_pos.ne' this
theorem coe_maximalRealSubfield_mem (x : maximalRealSubfield k) : ((x : k) : Qb) ∈ kp k := ⟨x, x.2, rfl⟩

theorem conj_eq {s : G} (hs : s ∈ Gal (kp k)) (hk : s ∉ Gal k) (a : k) :
    s (a : Qb) = ((IsCMField.complexConj k a : k) : Qb) := by
  obtain ⟨σ, q⟩ := WeilDeligneTheory.A.exists_isQuadraticWithConj (maximalRealSubfield_le₃ k) (relIndex_gal_realSubfield_eq_two k)
  let τ : k ≃ₐ[maximalRealSubfield k] k := AlgEquiv.ofRingEquiv (f := σ) fun r => by
    obtain ⟨y, hy⟩ := q.fx (algebraMap _ k r) (by
      apply Subtype.ext
      obtain ⟨s, s1, s2⟩ := q.ex
      rw [q.res s s1 s2]
      exact mem_Gal.1 s1 _ (coe_maximalRealSubfield_mem k r))
    rw [← hy]; exact RingHom.congr_fun q.comp y
  have hc : Fintype.card (k ≃ₐ[maximalRealSubfield k] k) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact Algebra.IsQuadraticExtension.finrank_eq_two _ _
  have h1 : τ ≠ 1 := fun e => q.ne (RingHom.ext fun x => by
    have := DFunLike.congr_fun e x; exact this)
  have h2 := IsCMField.complexConj_ne_one k
  have e : τ = IsCMField.complexConj k := by
    by_contra hne
    have : ({1, τ, IsCMField.complexConj k} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm h1, Ne.symm h2]), Finset.card_pair hne]
    have := this ▸ Finset.card_le_univ ({1, τ, IsCMField.complexConj k} : Finset _)
    omega
  rw [← e, ← q.res s hs hk a]; rfl

theorem exists_s : ∃ s ∈ Gal (kp k), s ∉ Gal k := by
  by_contra! c
  have := relIndex_gal_realSubfield_eq_two k
  rw [Subgroup.relIndex_eq_one.2 c] at this; omega

theorem conjPlace_place (P : Ideal Zb) [P.IsMaximal] {s : G} (hs : s ∈ Gal (kp k)) (hk : s ∉ Gal k) :
    haveI := WeilDeligneTheory.max_smul s ‹P.IsMaximal›; cv (placeUnderMaximalIdeal₃ k P) = placeUnderMaximalIdeal₃ k (s • P) := by
  have := WeilDeligneTheory.max_smul s ‹P.IsMaximal›
  rw [cv, below_eq_iff]
  ext x
  change algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingHom _ x) ∈ P ↔ algebraMap (𝓞 k) Zb x ∈ s • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : s⁻¹ • algebraMap (𝓞 k) Zb x = algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingHom
      (IsCMField.complexConj k).toRingEquiv.toRingHom x) := by
    apply NumberField.RingOfIntegers.ext
    rw [coe_smul, coe_alg, coe_alg, conj_eq k (inv_mem hs) (fun h => hk (by simpa using inv_mem h))]
    rfl
  rw [this]

theorem split_iff (P : Ideal Zb) [P.IsMaximal] : Split (placeUnderMaximalIdeal₃ k P) ↔ SplitAt P (kp k) k := by
  obtain ⟨s, hs, hk⟩ := exists_s k
  have := WeilDeligneTheory.max_smul s ‹P.IsMaximal›
  constructor
  · intro hsp g hg
    obtain ⟨hD, hK⟩ := Subgroup.mem_inf.1 hg
    by_contra hgk
    apply hsp
    rw [conjPlace_place k P hK hgk]
    exact HeightOneSpectrum.ext (by simp only [placeUnderMaximalIdeal₃]; rw [mem_Dec.1 hD])
  · intro h e
    rw [conjPlace_place k P hs hk] at e
    obtain ⟨t, ht, et⟩ := trans_primes k P (s • P) (congrArg HeightOneSpectrum.asIdeal e).symm
    have h1 : t⁻¹ * s ∈ Dec P := by rw [mem_Dec, mul_smul, et, inv_smul_smul]
    have h2 : t⁻¹ * s ∈ Gal (kp k) := mul_mem (Gal_anti (maximalRealSubfield_le₃ k) (inv_mem ht)) hs
    exact hk (by simpa using mul_mem ht (h ⟨h1, h2⟩))

theorem le_realSubfield_of_isTotallyReal {F : Fld} [NumberField F] [IsTotallyReal F] (h : F ≤ k) : F ≤ kp k := fun x hx =>
  ⟨⟨x, h hx⟩, fun φ => RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal
    (φ.comp (IntermediateField.inclusion h).toRingHom)) ⟨x, hx⟩, rfl⟩

theorem isUnramifiedCMField_iff_inertia_le : IsUnramifiedCMField k ↔ ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal (kp k) ≤ Gal k := by
  have hA : GaloisFixingSubgroupOfAlgebra (maximalRealSubfield k) = Gal (kp k) := by
    ext g; rw [mem_Gal]
    exact ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h ⟨x, hx⟩, fun h x => h _ (coe_maximalRealSubfield_mem k x)⟩
  have key : ∀ (P : Ideal Zb) [P.IsMaximal], Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield k)) (P.under (𝓞 k)) ↔
      Ine P ⊓ Gal (kp k) ≤ Gal k := fun P _ => by
    refine (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 (maximalRealSubfield k)) (q := P.under (𝓞 k))).symm.trans ?_
    have d := CharactersWithLocalConditions.dict (maximalRealSubfield k) k P
    rw [d.1, hA, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]
  constructor
  · intro h P hP
    exact (key P).1 (h (placeUnderMaximalIdeal₃ k P))
  · intro h v
    obtain ⟨P, hP, rfl⟩ := exists_over v
    exact (key P).2 (h P hP)
end AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

def zc (d : ℕ) [NeZero d] : Multiplicative (ZMod d) →* ℂˣ := (ZMod.stdAddChar (N := d)).toMonoidHom.toHomUnits
theorem zc_injective (d : ℕ) [NeZero d] : Function.Injective (zc d) := fun a b h =>
  ZMod.injective_stdAddChar (congrArg Units.val h)

variable {k K : Fld} [NumberField k] [NumberField K] {d : ℕ} [NeZero d]

def restrictedComplexChar (hKk : K ≤ k) (ξp : Gal K →* Multiplicative (ZMod d)) : Gal k →* ℂˣ :=
  (zc d).comp (ξp.comp (Subgroup.inclusion (Gal_anti hKk)))

theorem continuous_restrictedComplexChar (hKk : K ≤ k) {ξp : Gal K →* Multiplicative (ZMod d)} {N : Fld} (hN : FiniteDimensional ℚ N)
    (h : ∀ g : Gal K, (g : G) ∈ Gal N → ξp g = 1) : Continuous (restrictedComplexChar hKk ξp) :=
  cont_fin hN fun g hg => by
    show zc d (ξp ⟨g, Gal_anti hKk g.2⟩) = 1
    rw [h ⟨g.1, Gal_anti hKk g.2⟩ hg, map_one]

abbrev dn (P : Ideal Zb) (hP : P.IsMaximal) : Pt := ⟨K, inferInstance, placeUnderMaximalIdeal₃ K P, P, hP, rfl⟩

theorem le_dn (hKk : K ≤ k) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) :
    (dn (K := K) P hP).IsLocalExtension ⟨k, inferInstance, v, P, hP, ho⟩ := ⟨hKk, rfl⟩

theorem W_le (hKk : K ≤ k) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) (w : WW k P) :
    (w : G) ∈ WW K P := by
  have := (WeilDeligneTheory.weil.sub _ _ (le_dn hKk hP ho)).1
  have h := w.2; change (w : G) ∈ Pt.W ⟨k, inferInstance, v, P, hP, ho⟩ at h
  rw [this] at h; exact h.1

theorem loc_rec (hKk : K ≤ k) {ξp : Gal K →* Multiplicative (ZMod d)} {N : Fld} (hN : FiniteDimensional ℚ N)
    (hξ : ∀ g : Gal K, (g : G) ∈ Gal N → ξp g = 1) {μ : IdeleGroup₄ K →* Multiplicative (ZMod d)}
    (h5 : ∀ v P hP ho (w : WW K P) (g : Gal K) a, (g : G) = w →
      IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ w) a → μ a = ξp g)
    (v : Pl k) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) (w : WW k P) :
    hecke k (restrictedComplexChar hKk ξp) (localIdeleEmbedding₂ v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) =
      zc d (μ (localIdeleEmbedding₂ (placeUnderMaximalIdeal₃ K P) (weilReciprocityMap (dn P hP) ⟨w, W_le hKk hP ho w⟩))) := by
  have hw : (w : G) ∈ Gal k := (weilGroup_le_loc w.2).2
  rw [F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity (continuous_restrictedComplexChar hKk hN hξ) v P hP ho w ⟨w, hw⟩ _ rfl (isConcentratedAt_localIdeleInclusion v _),
    h5 (placeUnderMaximalIdeal₃ K P) P hP rfl ⟨w, W_le hKk hP ho w⟩ ⟨w, Gal_anti hKk hw⟩ _ rfl (isConcentratedAt_localIdeleInclusion _ _)]
  rfl

theorem split_F (hKk : K ≤ k) (v : Pl k) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (hs : SplitAt P K k) : ∃ F : (dn (K := K) P hP).K ≃+* Pt.K ⟨k, inferInstance, v, P, hP, ho⟩,
    (dn (K := K) P hP).IsExt ⟨k, inferInstance, v, P, hP, ho⟩ F.toRingHom ∧
    ∀ (w : (dn (K := K) P hP).W) (w' : WW k P), (w : G) = w' →
      weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w' = WeilDeligneTheory.A.un F.toRingHom (weilReciprocityMap (dn P hP) w) := by
  have e : (Pt.D ⟨k, inferInstance, v, P, hP, ho⟩) = (dn (K := K) P hP).D :=
    le_antisymm (inf_le_inf_left _ (Gal_anti hKk)) (le_inf inf_le_left hs)
  obtain ⟨F, hF, -, -, hr⟩ := ClassFieldsTheory.D.deg1 ClassFieldsTheory.classFieldTheory_of_reciprocity (le_dn hKk hP ho) e
  exact ⟨F, hF, hr⟩

section
variable (hKk : K ≤ k) {ξp : Gal K →* Multiplicative (ZMod d)} {N : Fld} (hN : FiniteDimensional ℚ N)
    (hξ : ∀ g : Gal K, (g : G) ∈ Gal N → ξp g = 1) {μ : IdeleGroup₄ K →* Multiplicative (ZMod d)}
    (h5 : ∀ v P hP ho (w : WW K P) (g : Gal K) a, (g : G) = w →
      IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ w) a → μ a = ξp g)
    (v : Pl k) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
include hKk hN hξ h5

theorem loc_split (F : (dn (K := K) P hP).K ≃+* Pt.K ⟨k, inferInstance, v, P, hP, ho⟩)
    (hr : ∀ (w : (dn (K := K) P hP).W) (w' : WW k P), (w : G) = w' →
      weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w' = WeilDeligneTheory.A.un F.toRingHom (weilReciprocityMap (dn P hP) w))
    (b : (Pt.K ⟨k, inferInstance, v, P, hP, ho⟩)ˣ) :
    hecke k (restrictedComplexChar hKk ξp) (localIdeleEmbedding₂ v b) = zc d (μ (localIdeleEmbedding₂ (placeUnderMaximalIdeal₃ K P) (WeilDeligneTheory.A.un F.symm.toRingHom b))) := by
  obtain ⟨w, rfl⟩ := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).surj ⟨k, inferInstance, v, P, hP, ho⟩ b
  rw [loc_rec hKk hN hξ h5 v P hP ho w]
  congr 3
  have := hr ⟨w, W_le hKk hP ho w⟩ w rfl
  rw [this]; ext1; simp [WeilDeligneTheory.A.un]

theorem loc_unr (hu : ∀ y : (dn (K := K) P hP).Kˣ, Valued.v (y : (dn (K := K) P hP).K) = 1 →
    μ (localIdeleEmbedding₂ (placeUnderMaximalIdeal₃ K P) y) = 1) (b : (Pt.K ⟨k, inferInstance, v, P, hP, ho⟩)ˣ)
    (hb : Valued.v (b : Pt.K ⟨k, inferInstance, v, P, hP, ho⟩) = 1) : hecke k (restrictedComplexChar hKk ξp) (localIdeleEmbedding₂ v b) = 1 := by
  obtain ⟨w, hw⟩ := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).surj ⟨k, inferInstance, v, P, hP, ho⟩ b
  rw [← hw] at hb ⊢
  rw [loc_rec hKk hN hξ h5 v P hP ho w]
  obtain ⟨-, f, -, -, hd, -⟩ := WeilDeligneTheory.weil.sub _ _ (le_dn hKk hP ho)
  rw [(WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).val, ← WithZero.exp_zero, WithZero.exp_inj] at hb
  rw [hu _ (by rw [(WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).val]; simp [hd w w.2, show deg k P w = 0 from hb]), map_one]

theorem loc_one (hu : ∀ y : (dn (K := K) P hP).Kˣ, μ (localIdeleEmbedding₂ (placeUnderMaximalIdeal₃ K P) y) = 1)
    (b : (Pt.K ⟨k, inferInstance, v, P, hP, ho⟩)ˣ) :
    hecke k (restrictedComplexChar hKk ξp) (localIdeleEmbedding₂ v b) = 1 := by
  obtain ⟨w, rfl⟩ := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).surj ⟨k, inferInstance, v, P, hP, ho⟩ b
  rw [loc_rec hKk hN hξ h5 v P hP ho w, hu, map_one]
end
end AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.A AutomorphicRepresentationsGL

def heckeCharOfGaloisChar₃ {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} (hc : Continuous χ) : Hecke k :=
  ⟨hecke k χ, ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k ℂˣ χ hc).1, ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k ℂˣ χ hc).2.1⟩
theorem heckeCharOfGaloisChar_loc {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} (hc : Continuous χ) (v b) :
    (heckeCharOfGaloisChar₃ hc).loc v b = hecke k χ (localIdeleEmbedding₂ v b) := Hecke.loc_apply _ _ _

variable {k : Fld} [NumberField k] [IsCMField k] {d : ℕ} [hd : Fact d.Prime]
  {ξp : Gal (kp k) →* Multiplicative (ZMod d)} {N : Fld} [hN : FiniteDimensional ℚ N]
  (hξ : ∀ g : Gal (kp k), (g : G) ∈ Gal N → ξp g = 1) (hr : RealTrivial ξp)

def galoisCharKernel (ξp : Gal (kp k) →* Multiplicative (ZMod d)) : Subgroup G := ξp.ker.map (Gal (kp k)).subtype
theorem mem_galoisCharKernel {g : G} : g ∈ galoisCharKernel ξp ↔ ∃ h : g ∈ Gal (kp k), ξp ⟨g, h⟩ = 1 :=
  ⟨fun ⟨a, ha, e⟩ => e ▸ ⟨a.2, ha⟩, fun ⟨h, e⟩ => ⟨⟨g, h⟩, e, rfl⟩⟩

include hξ in
theorem exists_L : ∃ L : Fld, FiniteDimensional ℚ L ∧ Gal L = galoisCharKernel ξp :=
  fld_of_sub (N := N ⊔ kp k) _ inferInstance fun g hg => by
    rw [Gal_sup] at hg; exact mem_galoisCharKernel.2 ⟨hg.2, hξ ⟨g, hg.2⟩ hg.1⟩

section
variable {L : Fld} [FiniteDimensional ℚ L] (hL : Gal L = galoisCharKernel ξp)
include hL

theorem mem_L {g : G} : g ∈ Gal L ↔ ∃ h : g ∈ Gal (kp k), ξp ⟨g, h⟩ = 1 := by rw [hL, mem_galoisCharKernel]
theorem L_sub : Gal L ≤ Gal (kp k) := fun g hg => ((mem_L hL).1 hg).1

include hr in
theorem conj_L {j : Qb →+* ℂ} {c : G} (hc : ∀ x, j (c x) = (starRingEnd ℂ) (j x)) : c ∈ Gal L ∧ c ∉ Gal k := by
  obtain ⟨a, b⟩ := conj_mem_gal_and_not_mem (K := kp k) (L := k) hc
  exact ⟨(mem_L hL).2 ⟨a, hr j ⟨c, a⟩ hc⟩, b⟩

include hr in
theorem tr_L : IsTotallyReal L := by
  have : NumberField L := { to_finiteDimensional := inferInstance }
  refine ⟨fun w => InfinitePlace.isReal_iff.2 ?_⟩
  obtain ⟨j, hj⟩ := WeilDeligneTheory.R.ext_emb L.val.toRingHom w.embedding
  obtain ⟨c, hc⟩ := exists_conj j
  have hcL := (conj_L hr hL hc).1
  ext x
  change (starRingEnd ℂ) (w.embedding x) = w.embedding x
  rw [← hj x]
  change (starRingEnd ℂ) (j x) = j x
  rw [← hc, mem_Gal.1 hcL _ x.2]

include hr in
theorem two_L : (Gal (k ⊔ L)).relIndex (Gal L) = 2 := by
  rw [Gal_sup, Subgroup.inf_relIndex_right]
  obtain ⟨j⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := exists_conj j
  obtain ⟨c1, c2⟩ := conj_L hr hL hc
  have h1 : (Gal k).relIndex (Gal L) ≤ 2 := relIndex_gal_realSubfield_eq_two k ▸ Subgroup.relIndex_le_of_le_right (L_sub hL)
    (by rw [relIndex_gal_realSubfield_eq_two k]; omega)
  have h2 : (Gal k).relIndex (Gal L) ≠ 1 := fun e => c2 (Subgroup.relIndex_eq_one.1 e c1)
  have h3 : (Gal k).relIndex (Gal L) ≠ 0 := by
    have := gal_fi (N := k) inferInstance
    have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := Gal k) (K := Gal L)
    exact Subgroup.relIndex_ne_zero
  omega
end
end AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.A AutomorphicRepresentationsGL

variable {k : Fld} [NumberField k] [IsCMField k] {d : ℕ} [hd : Fact d.Prime]

theorem toAdd_ne {x : Multiplicative (ZMod d)} (h : x ≠ 1) : Multiplicative.toAdd x ≠ 0 := fun e => h (by
  rw [← ofAdd_toAdd x, e]; rfl)

theorem pow_gen {x y : Multiplicative (ZMod d)} (h : x ≠ 1) :
    x ^ (Multiplicative.toAdd y * (Multiplicative.toAdd x)⁻¹).val = y := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ (toAdd_ne h), mul_one]

theorem build {ξp : Gal (kp k) →* Multiplicative (ZMod d)} {N : Fld} [hN : FiniteDimensional ℚ N]
    (hξ : ∀ g : Gal (kp k), (g : G) ∈ Gal N → ξp g = 1) (hr : RealTrivial ξp) (hU : IsUnramifiedCMField k) (X : Fld)
    {g₀ : G} (hX : g₀ ∈ Gal X) (hk₀ : g₀ ∈ Gal k) (hne : ξp ⟨g₀, Gal_anti (maximalRealSubfield_le₃ k) hk₀⟩ ≠ 1) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s : G) (σ : k' ≃+* k')
      (C : CycExt k k' d s σ (heckeCharOfGaloisChar₃ (continuous_restrictedComplexChar (maximalRealSubfield_le₃ k) hN hξ))), IsUnramifiedCMField k' ∧ LinearlyDisjointFromGalois k k' X ∧
      (∀ g (hg : g ∈ Gal k), g ∈ Gal k' ↔ ξp ⟨g, Gal_anti (maximalRealSubfield_le₃ k) hg⟩ = 1) ∧
      ∀ g ∈ Gal (kp k'), ∃ h : g ∈ Gal (kp k), ξp ⟨g, h⟩ = 1 := by
  have hK := maximalRealSubfield_le₃ k
  obtain ⟨L, hLf, hL⟩ := exists_L hξ
  have : IsTotallyReal L := tr_L hr hL
  have : NumberField L := { to_finiteDimensional := inferInstance }
  have : NumberField (k ⊔ L : Fld) := { to_finiteDimensional := inferInstance }
  have : IsTotallyComplex (k ⊔ L : Fld) := by
    letI := (IntermediateField.inclusion (le_sup_left : k ≤ k ⊔ L)).toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra k _
  obtain ⟨σ', q⟩ := exists_isQuadraticWithConj (le_sup_right : L ≤ k ⊔ L) (two_L hr hL)
  have cm : IsCMField (k ⊔ L : Fld) := q.isCMField_of_isTotallyComplex
  have mem : ∀ g (hg : g ∈ Gal k), g ∈ Gal (k ⊔ L) ↔ ξp ⟨g, Gal_anti hK hg⟩ = 1 := fun g hg => by
    rw [Gal_sup, Subgroup.mem_inf, mem_L hL]
    exact ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨hg, _, e⟩⟩
  let ξk : Gal k →* Multiplicative (ZMod d) := ξp.comp (Subgroup.inclusion (Gal_anti hK))
  have hξk : ∀ g : Gal k, ξk g = 1 ↔ (g : G) ∈ Gal (k ⊔ L) := fun g => (mem g g.2).symm
  let a := Multiplicative.toAdd (ξp ⟨g₀, Gal_anti hK hk₀⟩)
  set s := g₀ ^ (a⁻¹).val with hs_def
  have hs : s ∈ Gal k := pow_mem hk₀ _
  have e1 : ξk ⟨s, hs⟩ = Multiplicative.ofAdd 1 := by
    have := pow_gen (y := Multiplicative.ofAdd (1 : ZMod d)) hne
    simp only [toAdd_ofAdd, one_mul] at this
    rw [← this, ← map_pow]; rfl
  have nm : ∀ s ∈ Gal k, ∀ g ∈ Gal (k ⊔ L), s * g * s⁻¹ ∈ Gal (k ⊔ L) := fun s hs g hg =>
    conj_mem_of_eq_ker ξk (Gal_anti le_sup_left) (fun g => (hξk g).symm) hs hg
  have t : GaloisRepresentationBasics.Tr s (k ⊔ L) (k ⊔ L) := fun g => ⟨nm s hs g, fun h => by
    simpa [mul_assoc] using nm _ (inv_mem hs) _ h⟩
  refine ⟨k ⊔ L, inferInstance, cm, s, t.e, ⟨le_sup_left, hs, fun _ => rfl, ⟨ξk, hξk, e1⟩,
    ⟨restrictedComplexChar hK ξp, fun g => ?_, fun _ => rfl⟩⟩, ?_, fun g hg => ?_, mem, fun g hg =>
      (mem_L hL).1 (Gal_anti (le_realSubfield_of_isTotallyReal (k ⊔ L : Fld) le_sup_right) hg)⟩
  · rw [← hξk g]
    exact ⟨fun h => zc_injective d (h.trans (map_one _).symm), fun h => by
      show zc d (ξk g) = 1; rw [h, map_one]⟩
  · refine (isUnramifiedCMField_iff_inertia_le (k ⊔ L : Fld)).2 fun P hP g hg => ?_
    obtain ⟨hI, hg'⟩ := Subgroup.mem_inf.1 hg
    have gL : g ∈ Gal L := Gal_anti (le_realSubfield_of_isTotallyReal (k ⊔ L : Fld) le_sup_right) hg'
    have gk : g ∈ Gal k := (isUnramifiedCMField_iff_inertia_le k).1 hU P hP ⟨hI, L_sub hL gL⟩
    rw [Gal_sup]; exact ⟨gk, gL⟩
  · let b := Multiplicative.toAdd (ξp ⟨g, Gal_anti hK hg⟩)
    set n := (b * a⁻¹).val
    refine ⟨g * (g₀ ^ n)⁻¹, (mem _ (mul_mem hg (inv_mem (pow_mem hk₀ n)))).2 ?_, ?_⟩
    · have h1 := pow_gen (y := ξp ⟨g, Gal_anti hK hg⟩) hne
      have e : (⟨g * (g₀ ^ n)⁻¹, Gal_anti hK (mul_mem hg (inv_mem (pow_mem hk₀ n)))⟩ : Gal (kp k)) =
          ⟨g, Gal_anti hK hg⟩ * (⟨g₀, Gal_anti hK hk₀⟩ ^ n)⁻¹ := rfl
      rw [e, map_mul, map_inv, map_pow, h1, mul_inv_cancel]
    · simpa using pow_mem hX n
end AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.A AutomorphicRepresentationsGL

section zmod
variable {d : ℕ} [NeZero d]
theorem multiplicative_zmod_pow_eq_one₃ (a : Multiplicative (ZMod d)) : a ^ d = 1 :=
  Multiplicative.toAdd.injective (by rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)

theorem exists_zc_eq_of_pow_eq_one (z : ℂˣ) (hz : z ^ d = 1) : ∃ a, zc d a = z := by
  let f : Multiplicative (ZMod d) → rootsOfUnity d ℂ := fun a =>
    ⟨zc d a, (mem_rootsOfUnity _ _).2 (by rw [← map_pow, multiplicative_zmod_pow_eq_one₃, map_one])⟩
  have fi : Function.Injective f := fun a b h => zc_injective d (congrArg Subtype.val h)
  have hc : Nat.card (rootsOfUnity d ℂ) ≤ Nat.card (Multiplicative (ZMod d)) := by
    rw [Nat.card_eq_fintype_card (α := Multiplicative (ZMod d))]
    exact (card_rootsOfUnity ℂ d).trans (by simp)
  obtain ⟨a, ha⟩ := (fi.bijective_of_nat_card_le hc).2 ⟨z, (mem_rootsOfUnity _ _).2 hz⟩
  exact ⟨a, congrArg Subtype.val ha⟩

def lg (d : ℕ) [NeZero d] (z : ℂˣ) : Multiplicative (ZMod d) := if h : ∃ a, zc d a = z then h.choose else 1
theorem zc_lg_eq_of_pow_eq_one {z : ℂˣ} (hz : z ^ d = 1) : zc d (lg d z) = z := by
  have h := exists_zc_eq_of_pow_eq_one z hz; rw [lg, dif_pos h]; exact h.choose_spec

def lhom {A : Type} [Group A] (χ : A →* ℂˣ) (h : ∀ x, χ x ^ d = 1) : A →* Multiplicative (ZMod d) :=
  MonoidHom.mk' (fun x => lg d (χ x)) fun x y => zc_injective d (by
    rw [map_mul, zc_lg_eq_of_pow_eq_one (by rw [← map_mul]; exact h _), map_mul, zc_lg_eq_of_pow_eq_one (h x), zc_lg_eq_of_pow_eq_one (h y)])
theorem zc_lhom_eq_apply {A : Type} [Group A] (χ : A →* ℂˣ) (h : ∀ x, χ x ^ d = 1) (x) : zc d (lhom χ h x) = χ x :=
  zc_lg_eq_of_pow_eq_one (h x)

theorem evt {T : Type} [Group T] [TopologicalSpace T] (χ : T →* ℂˣ) (hc : Continuous χ) (h : ∀ x, χ x ^ d = 1) :
    ∀ᶠ x in 𝓝 1, χ x = 1 := by
  have : Finite ((rootsOfUnity d ℂ : Subgroup ℂˣ) : Set ℂˣ) := inferInstanceAs (Finite (rootsOfUnity d ℂ))
  have fin : {z : ℂˣ | z ^ d = 1 ∧ z ≠ 1}.Finite := Set.Finite.subset
    (s := (rootsOfUnity d ℂ : Set ℂˣ)) (Set.toFinite _) fun z hz => (mem_rootsOfUnity _ _).2 hz.1
  have := hc.continuousAt (x := 1) |>.preimage_mem_nhds (fin.isClosed.isOpen_compl.mem_nhds
    (by rw [map_one]; exact fun h => h.2 rfl))
  filter_upwards [this] with x hx
  by_contra hne; exact hx ⟨h x, hne⟩
end zmod

section places
variable {k : Fld} [NumberField k] [IsCMField k]
theorem split_conjPlace_iff {w : Pl k} : Split (cv w) ↔ Split w := by
  unfold Split; rw [conjPlace_conjPlace₂]; exact ne_comm

theorem place_eq_or_eq_conjPlace (P Q : Ideal Zb) [P.IsMaximal] [Q.IsMaximal] (h : placeUnderMaximalIdeal₃ (kp k) P = placeUnderMaximalIdeal₃ (kp k) Q) :
    placeUnderMaximalIdeal₃ k Q = placeUnderMaximalIdeal₃ k P ∨ placeUnderMaximalIdeal₃ k Q = cv (placeUnderMaximalIdeal₃ k P) := by
  obtain ⟨g, hg, e⟩ := trans_primes (kp k) P Q (congrArg HeightOneSpectrum.asIdeal h)
  by_cases hgk : g ∈ Gal k
  · exact .inl (HeightOneSpectrum.ext (Same.under ⟨g, hgk, e⟩).symm)
  · right
    rw [conjPlace_place k P hg hgk]
    exact HeightOneSpectrum.ext (by simp only [placeUnderMaximalIdeal₃]; rw [e])

theorem split_of (P Q : Ideal Zb) [P.IsMaximal] [Q.IsMaximal] (h : placeUnderMaximalIdeal₃ (kp k) P = placeUnderMaximalIdeal₃ (kp k) Q)
    (hs : SplitAt Q (kp k) k) : Split (placeUnderMaximalIdeal₃ k P) := by
  have := (split_iff k Q).2 hs
  rcases place_eq_or_eq_conjPlace Q P h.symm with e | e
  · rwa [e]
  · rw [e]; exact split_conjPlace_iff.2 this
end places

section unr
variable {K : Type} [Field K] [NumberField K] {d : ℕ} [NeZero d]
def ut (u : HeightOneSpectrum (𝓞 K)) : (u.adicCompletion K)ˣ →* Multiplicative (ZMod d) :=
  MonoidHom.mk' (fun y => Multiplicative.ofAdd (((WeilDeligneTheory.F.od y : ℤ)) : ZMod d)) fun a b => by
    rw [WeilDeligneTheory.F.completion_ord_mul]; push_cast; rfl
theorem ut_of_od_eq_zero (u : HeightOneSpectrum (𝓞 K)) (y : (u.adicCompletion K)ˣ) (h : WeilDeligneTheory.F.od y = 0) :
    ut (d := d) u y = 1 := by
  show Multiplicative.ofAdd _ = 1; rw [h, Int.cast_zero]; rfl
theorem ut_eventually_nhds_one (u : HeightOneSpectrum (𝓞 K)) : ∀ᶠ y in 𝓝 1, ut (d := d) u y = 1 := by
  filter_upwards [(WeilDeligneTheory.F.isOpen_completionUnits u).mem_nhds (one_mem _)] with y hy using ut_of_od_eq_zero u y hy
end unr

section sq
variable {k K : Fld} [NumberField k] [NumberField K]
theorem sq_split {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (F : (dn (K := K) P hP).K ≃+* Pt.K ⟨k, inferInstance, v, P, hP, ho⟩)
    (hF : (dn (K := K) P hP).IsExt ⟨k, inferInstance, v, P, hP, ho⟩ F.toRingHom) (a : Kˣ) {y : Qb} (hy : y ∈ k)
    (e : y ^ 2 = ((a : K) : Qb)) : ∃ z, evI (placeUnderMaximalIdeal₃ K P) (principalIdele₄ K a) = z ^ 2 := by
  have y0 : (⟨y, hy⟩ : k) ≠ 0 := fun h => by
    have := congrArg (fun x : k => (x : Qb)) h; simp only [ZeroMemClass.coe_zero] at this
    rw [this, zero_pow two_ne_zero] at e; exact a.ne_zero (Subtype.ext (by simpa using e.symm))
  let yk : kˣ := Units.mk0 _ y0
  refine ⟨Units.map F.symm.toRingHom.toMonoidHom (Units.map (algebraMap k (Pt.K ⟨k, inferInstance, v, P, hP, ho⟩)).toMonoidHom yk), ?_⟩
  apply Units.ext
  rw [ideleComponent_principalIdele₂, Units.coe_map, Units.val_pow_eq_pow_val, Units.coe_map, Units.coe_map]
  have h1 := hF.2 (a : K) (⟨y, hy⟩ ^ 2) (by simp [e])
  change algebraMap K _ (a : K) = (F.symm (algebraMap k _ ⟨y, hy⟩)) ^ 2
  rw [← map_pow, ← map_pow, ← h1]; exact (F.symm_apply_apply _).symm
end sq

section idc
variable {K : Type} [Field K] [NumberField K] {ι A : Type} [CommGroup A]
theorem ideleEval_localIdele_self (u : HeightOneSpectrum (𝓞 K)) (y) : evI u (localIdeleEmbedding₂ u y) = y := (isConcentratedAt_localIdeleInclusion u y).self
theorem ideleEval_localIdele_of_ne {u w : HeightOneSpectrum (𝓞 K)} (h : w ≠ u) (y) : evI w (localIdeleEmbedding₂ u y) = 1 :=
  Units.ext ((isConcentratedAt_localIdeleInclusion u y).2.2 w h)

def ideleCharOfLocalChars (S : Finset ι) (u : ι → HeightOneSpectrum (𝓞 K)) (c : ∀ i, ((u i).adicCompletion K)ˣ →* A) :
    IdeleGroup₄ K →* A := ∏ i ∈ S, (c i).comp (evI (u i))
variable (S : Finset ι) (u : ι → HeightOneSpectrum (𝓞 K)) (c : ∀ i, ((u i).adicCompletion K)ˣ →* A)
theorem ideleCharOfLocalChars_apply (a) : ideleCharOfLocalChars S u c a = ∏ i ∈ S, c i (evI (u i) a) := MonoidHom.finsetProd_apply _ _ _
theorem idc_jI_eq_of_mem (hi : Set.InjOn u S) {i} (h : i ∈ S) (y) : ideleCharOfLocalChars S u c (localIdeleEmbedding₂ (u i) y) = c i y := by
  rw [ideleCharOfLocalChars_apply, Finset.prod_eq_single_of_mem i h fun j hj hji => by
    rw [ideleEval_localIdele_of_ne (fun e => hji (hi hj h e)), map_one], ideleEval_localIdele_self]
theorem idc_jI_eq_one_of_ne {w} (h : ∀ i ∈ S, u i ≠ w) (y) : ideleCharOfLocalChars S u c (localIdeleEmbedding₂ w y) = 1 := by
  rw [ideleCharOfLocalChars_apply]; exact Finset.prod_eq_one fun i hi => by rw [ideleEval_localIdele_of_ne (h i hi), map_one]
theorem ideleCharOfLocalChars_infinite (x) : ideleCharOfLocalChars S u c (x, 1) = 1 := by
  rw [ideleCharOfLocalChars_apply]; exact Finset.prod_eq_one fun i _ => by rw [ideleComponent_infinite_eq_one₂, map_one]
theorem idc_eventually_eq_one (h : ∀ i, ∀ᶠ y in 𝓝 1, c i y = 1) : ∀ᶠ a in 𝓝 1, ideleCharOfLocalChars S u c a = 1 := by
  have : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1, ∀ i ∈ S, c i (evI (u i) a) = 1 := (Filter.eventually_all_finset S).2 fun i _ =>
    (continuous_ideleComponent₄ (u i)).continuousAt.eventually (by rw [map_one]; exact h i)
  filter_upwards [this] with a ha
  rw [ideleCharOfLocalChars_apply]; exact Finset.prod_eq_one ha
end idc
end AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.A AutomorphicRepresentationsGL

def weilDegreeHom₅ (x : Pt) : x.W →* Multiplicative ℤ :=
  MonoidHom.mk' (fun w => Multiplicative.ofAdd (deg x.k x.P w)) fun a b => by
    rw [← ofAdd_add, ← WeilDeligneTheory.weil.mul x a a.2 b b.2]; rfl

variable {k : Fld} [NumberField k] [IsCMField k]

theorem parity (hU : IsUnramifiedCMField k) (P : Ideal Zb) (hP : P.IsMaximal) (hns : ¬ SplitAt P (kp k) k)
    (w : (dn (K := kp k) P hP).W) : (w : G) ∈ Gal k ↔ Even (deg (kp k) P w) := by
  let x := dn (K := kp k) P hP
  obtain ⟨hφW, hφd, -, -⟩ := WeilDeligneTheory.weil.phi x
  let φ : x.W := ⟨_, hφW⟩
  have hφK : (φ : G) ∈ Gal (kp k) := ((WeilDeligneTheory.weil.le x).2 hφW).2
  have hI : ∀ a : x.W, deg (kp k) P a = 0 → (a : G) ∈ Gal k := fun a h =>
    (isUnramifiedCMField_iff_inertia_le k).1 hU P hP ((WeilDeligneTheory.weil.ker x a a.2).1.1 h)
  have key : ∀ a : x.W, ((a * φ ^ deg (kp k) P a : x.W) : G) ∈ Gal k := fun a => hI _ (by
    have := congrArg Multiplicative.toAdd (map_mul (weilDegreeHom₅ x) a (φ ^ deg (kp k) P a))
    rw [map_zpow] at this
    change deg (kp k) P _ = _ at this
    rw [this, toAdd_mul, toAdd_zpow]
    change deg (kp k) P a + deg (kp k) P a • deg (kp k) P (φ : G) = 0
    rw [hφd, smul_eq_mul, mul_neg_one, add_neg_cancel])
  have φ2 : (φ : G) ^ 2 ∈ Gal k := by rw [sq]; exact (mul_iff (relIndex_gal_realSubfield_eq_two k) hφK hφK).2 Iff.rfl
  have φ1 : (φ : G) ∉ Gal k := fun h => hns fun g hg => by
    obtain ⟨w', hw', e⟩ := WeilDeligneTheory.weil.dense x k inferInstance g hg
    have h1 := key ⟨w', hw'⟩
    have h2 : (w' : G) ∈ Gal k := by
      have := mul_mem h1 (zpow_mem h (-deg (kp k) P w'))
      simpa [zpow_neg] using this
    simpa using mul_mem h2 e
  have pm : ∀ n : ℤ, (φ : G) ^ n ∈ Gal k ↔ Even n := fun n => by
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · refine iff_of_true ?_ (even_two_mul m)
      rw [zpow_mul]; exact zpow_mem (by simpa using φ2) m
    · refine iff_of_false (fun h => φ1 ?_) (Int.not_even_iff_odd.2 (odd_two_mul_add_one m))
      have := mul_mem (inv_mem (zpow_mem (show (φ : G) ^ (2 : ℤ) ∈ Gal k by simpa using φ2) m)) h
      rwa [← zpow_mul, ← zpow_neg, ← zpow_add, neg_add_cancel_left, zpow_one] at this
  have e : (w : G) = ((w * φ ^ deg (kp k) P w : x.W) : G) * (φ : G) ^ (-deg (kp k) P w) := by
    simp [zpow_neg]
  refine (iff_of_eq (congrArg (· ∈ Gal k) e)).trans ?_
  rw [mul_mem_cancel_left (key w), pm, even_neg]

theorem even_ord (hU : IsUnramifiedCMField k) (P : Ideal Zb) [hP : P.IsMaximal] (a : (kp k)ˣ) {y : Qb} (hy : y ∈ k)
    (e : y ^ 2 = ((a : kp k) : Qb)) : Even (ord (placeUnderMaximalIdeal₃ (kp k) P) a) := by
  letI : Algebra (kp k) k := (incl (maximalRealSubfield_le₃ k)).toAlgebra
  haveI : IsScalarTower (kp k) k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : (P.under (𝓞 k)).ramificationIdx (𝓞 (kp k)) = 1 := by
    rw [(CharactersWithLocalConditions.dict (kp k) k P).1, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]
    exact (isUnramifiedCMField_iff_inertia_le k).1 hU P hP
  haveI : Algebra.IsUnramifiedAt (𝓞 (kp k)) (P.under (𝓞 k)) := (Ideal.ramificationIdx_eq_one_iff).1 h1
  set w : HeightOneSpectrum (𝓞 k) := placeUnderMaximalIdeal₃ k P
  set v : HeightOneSpectrum (𝓞 (kp k)) := placeUnderMaximalIdeal₃ (kp k) P
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨Ideal.ext fun x => Iff.rfl⟩
  haveI : Algebra.IsUnramifiedAt (𝓞 (kp k)) w.asIdeal := ‹_›
  have h := HeightOneSpectrum.valuation_liesOver k v w (a : kp k)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot, Ideal.ramificationIdx_eq_one, pow_one] at h
  have ey : algebraMap (kp k) k (a : kp k) = ⟨y, hy⟩ ^ 2 := Subtype.ext (by
    show ((a : kp k) : Qb) = ((⟨y, hy⟩ ^ 2 : k) : Qb); rw [SubmonoidClass.coe_pow]; exact e.symm)
  have y0 : (⟨y, hy⟩ : k) ≠ 0 := fun h0 => by
    have := congrArg (fun z : k => (z : Qb)) h0; simp only [ZeroMemClass.coe_zero] at this
    rw [this, zero_pow two_ne_zero] at e; exact a.ne_zero (Subtype.ext (by simpa using e.symm))
  rw [ey, map_pow] at h
  refine ⟨-WithZero.log (w.valuation k ⟨y, hy⟩), ?_⟩
  have hv : w.valuation k ⟨y, hy⟩ ≠ 0 := by simpa using y0
  rw [ord, h, sq, WithZero.log_mul hv hv]; ring
end AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.A AutomorphicRepresentationsGL GrunwaldSplitAuxiliaryPlaces

theorem grunwaldWangPrimeDegreeSplit_of_places (hPl : Places) : GrunwaldWangPrimeDegreeSplit := by
  intro k _ _ d X R η hU hd hX hXk hR
  have : Fact d.Prime := ⟨hd⟩
  have hC : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have hK : kp k ≤ k := maximalRealSubfield_le₃ k
  have hPm : ∀ v : Pl k, ((ptV k v).P).IsMaximal := fun v => (ptV k v).max
  have hPo : ∀ v : Pl k, ((ptV k v).P).under (𝓞 k) = v.asIdeal := fun v => (ptV k v).ov
  have plck : ∀ v : Pl k, @placeUnderMaximalIdeal₃ k _ (ptV k v).P (hPm v) = v := fun v => HeightOneSpectrum.ext (hPo v)
  let uv : Pl k → Pl (kp k) := fun v => @placeUnderMaximalIdeal₃ (kp k) _ (ptV k v).P (hPm v)
  let Rs := R.filter fun v => η v ≠ 1
  have hRs : ∀ v ∈ Rs, v ∈ R ∧ η v ≠ 1 := fun v h => Finset.mem_filter.1 h
  have hsp : ∀ v ∈ Rs, Split v ∧ cv v ∉ R := fun v h => ((hR v (hRs v h).1).2.2 (hRs v h).2)
  have hsa : ∀ v (h : v ∈ Rs), SplitAt (ptV k v).P (kp k) k := fun v h =>
    (@split_iff k _ _ (ptV k v).P (hPm v)).1 (by rw [plck]; exact (hsp v h).1)
  have same : ∀ v w : Pl k, uv v = uv w → w = v ∨ w = cv v := fun v w e => by
    have := @place_eq_or_eq_conjPlace k _ _ (ptV k v).P (ptV k w).P (hPm v) (hPm w) e
    rwa [plck, plck] at this
  have hinj : ∀ v ∈ Rs, ∀ w ∈ R, uv v = uv w → w = v := fun v h w hw e =>
    (same v w e).resolve_right fun e' => (hsp v h).2 (e' ▸ hw)
  choose F hF1 hF2 using fun v (h : v ∈ Rs) => split_F hK v (ptV k v).P (hPm v) (hPo v) (hsa v h)
  have hηd : ∀ v ∈ R, ∀ x, η v x ^ d = 1 := fun v h x => by
    have := congrArg (fun f => f x) (hR v h).2.1; simpa using this
  let cR : ∀ v : Rs, ((uv v).adicCompletion (kp k))ˣ →* Multiplicative (ZMod d) := fun v =>
    lhom ((η v).comp (Units.map (F v v.2).toRingHom.toMonoidHom)) fun x => hηd v (hRs v v.2).1 _
  have hcR : ∀ (v : Rs) y, zc d (cR v y) = η v (Units.map (F v v.2).toRingHom.toMonoidHom y) :=
    fun v y => zc_lhom_eq_apply _ _ y
  obtain ⟨N', hN'f, hXN', hNml, -⟩ := exists_normal' hX
  have := hN'f
  have hkN : k ≤ N' := hXk.1.trans hXN'
  obtain ⟨B, hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B (R.image uv) (m := 1) one_ne_zero
  obtain ⟨Q, hQ, hQB, hQs, -⟩ := exists_t hC (hK.trans hkN) B hB 0
  let t := @placeUnderMaximalIdeal₃ (kp k) _ Q hQ
  have ht : t ∉ R.image uv := (@hB' Q hQ hQB).1
  have tsp : SplitAt Q (kp k) k := fun g hg => Gal_anti hkN (hQs hg)
  let u : Option Rs → Pl (kp k) := fun i => i.elim t fun v => uv v
  let c : ∀ i, ((u i).adicCompletion (kp k))ˣ →* Multiplicative (ZMod d) := fun i =>
    Option.rec (motive := fun i => ((u i).adicCompletion (kp k))ˣ →* Multiplicative (ZMod d)) (ut t)
      (fun v => cR v) i
  let l := ideleCharOfLocalChars Finset.univ u c
  let S : Finset (Pl (kp k)) := insert t (R.image uv)
  have hui : Set.InjOn u (Finset.univ : Finset (Option Rs)) := by
    rintro (_ | ⟨v, hv⟩) - (_ | ⟨w, hw⟩) - e
    · rfl
    · exact (ht (Finset.mem_image.2 ⟨w, (hRs w hw).1, e.symm⟩)).elim
    · exact (ht (Finset.mem_image.2 ⟨v, (hRs v hv).1, e⟩)).elim
    · exact congrArg some (Subtype.ext (hinj w hw v (hRs v hv).1 e.symm))
  have hc_evt : ∀ i, ∀ᶠ y in 𝓝 1, c i y = 1 := by
    rintro (_ | ⟨v, hv⟩)
    · exact ut_eventually_nhds_one t
    · have hcont : Continuous ((η v).comp (Units.map (F v hv).toRingHom.toMonoidHom)) :=
        (hR v (hRs v hv).1).1.comp (Continuous.units_map _ (hF1 v hv).1)
      filter_upwards [evt _ hcont fun x => hηd v (hRs v hv).1 _] with y hy
      exact zc_injective d (by rw [map_one]; exact (hcR ⟨v, hv⟩ y).trans hy)
  have hl : ∀ᶠ a in 𝓝 1, l a = 1 := idc_eventually_eq_one _ _ _ hc_evt
  have hq : d = 2 → ∀ a : (kp k)ˣ, (∃ y ∈ k, y ∉ kp k ∧ y ^ 2 = ((a : kp k) : Qb)) →
      l (principalIdele₄ (kp k) a) = 1 := by
    rintro rfl a ⟨y, hy, -, e⟩
    rw [ideleCharOfLocalChars_apply]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases i with _ | ⟨v, hv⟩
    · obtain ⟨F', hF'1, -⟩ := split_F hK (@placeUnderMaximalIdeal₃ k _ Q hQ) Q hQ rfl tsp
      obtain ⟨z, hz⟩ := sq_split hQ rfl F' hF'1 a hy e
      change ut t (evI t (principalIdele₄ (kp k) a)) = 1
      rw [hz, map_pow, multiplicative_zmod_pow_eq_one₃]
    · obtain ⟨z, hz⟩ := sq_split (hPm v) (hPo v) (F v hv) (hF1 v hv) a hy e
      change cR ⟨v, hv⟩ (evI (uv v) (principalIdele₄ (kp k) a)) = 1
      rw [hz, map_pow, multiplicative_zmod_pow_eq_one₃]
  obtain ⟨μ, T, hTS, hTs, hμo, hμp, hμl⟩ := muT hC (kp k) k hK (relIndex_gal_realSubfield_eq_two k) hd S l hl hq
  have hμS : ∀ a, (∀ w ∉ S, evI w a = 1) → μ a = l a := fun a ha =>
    hμl a (mem_idelesUnitOutside₂.2 fun w hw => by rw [ha w hw]; simp) fun w hw =>
      ⟨1, by rw [one_pow, ha w (Finset.disjoint_left.1 hTS hw)]⟩
  have hμj : ∀ w ∈ S, ∀ y, μ (localIdeleEmbedding₂ w y) = l (localIdeleEmbedding₂ w y) := fun w hw y =>
    hμS _ fun w' hw' => ideleEval_localIdele_of_ne (fun e => hw' (by rw [e]; exact hw)) y
  obtain ⟨ξp, N, hN, h0, -, h4, h5⟩ := exists_gal (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) μ hμo hμp
  have hr : RealTrivial ξp := fun φ c hc => by
    obtain ⟨w, -, e⟩ := real_glob ClassFieldsTheory.classFieldTheory_of_reciprocity.gr φ c hc
    have := h4 _ _ e
    rw [hμS _ fun w' _ => ideleComponent_infinite_eq_one₂ w' _, ideleCharOfLocalChars_infinite] at this
    exact inv_eq_one.1 this.symm
  obtain ⟨hW, hdeg, -, -⟩ := WeilDeligneTheory.weil.phi (dn (K := kp k) Q hQ)
  have g0N : Phi (kp k) Q ∈ Gal N' := hQs ((WeilDeligneTheory.weil.le (dn (K := kp k) Q hQ)).2 hW)
  have g0X : Phi (kp k) Q ∈ Gal X := Gal_anti hXN' g0N
  have g0k : Phi (kp k) Q ∈ Gal k := Gal_anti hXk.1 g0X
  have hne : ξp ⟨_, Gal_anti hK g0k⟩ ≠ 1 := by
    have e1 : ∀ y, l (localIdeleEmbedding₂ t y) = ut t y := fun y => idc_jI_eq_of_mem Finset.univ u c hui (Finset.mem_univ none) y
    rw [← h5 t Q hQ rfl ⟨_, hW⟩ ⟨_, Gal_anti hK g0k⟩ _ rfl (isConcentratedAt_localIdeleInclusion _ _),
      hμj t (Finset.mem_insert_self _ _) _, e1]
    have hv := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).val (dn (K := kp k) Q hQ) ⟨_, hW⟩
    have hod : WeilDeligneTheory.F.od (weilReciprocityMap (dn (K := kp k) Q hQ) ⟨_, hW⟩) = 1 := WeilDeligneTheory.F.completion_ord_eq_iff.2 (by rw [hv]; exact congrArg _ hdeg)
    change Multiplicative.ofAdd _ ≠ 1
    rw [hod, Int.cast_one]
    exact fun h => one_ne_zero (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))
  obtain ⟨k', _, _, s, σ, C, hU', hD', -, -⟩ := build (hN := hN) h0 hr hU X g0X g0k hne
  have nsp : ∀ v : Pl k, ¬ Split v → uv v ∉ T ∧ ∀ i, u i ≠ uv v := fun v hv => by
    refine ⟨fun hT => ?_, fun i e => ?_⟩
    · obtain ⟨Q', hQ', e, hs⟩ := hTs _ hT
      exact hv (by rw [← plck v]; exact @split_of k _ _ (ptV k v).P Q' (hPm v) hQ' e.symm hs)
    · rcases i with _ | ⟨w, hw⟩
      · exact hv (by rw [← plck v]; exact @split_of k _ _ (ptV k v).P Q (hPm v) hQ e.symm tsp)
      · exact hv (by rw [← plck v]; exact @split_of k _ _ (ptV k v).P (ptV k w).P (hPm v) (hPm w) e.symm (hsa w hw))
  refine ⟨k', inferInstance, inferInstance, s, σ, _, C, ⟨hU', fun v => ?_⟩, hD', fun v hv => ?_⟩
  · by_cases hs : Split v
    · exact .inl hs
    right
    obtain ⟨hT, hi⟩ := nsp v hs
    refine ((hPl k k' d s σ _ C hd v).2.2.2.1).2 (Nat.sInf_eq_zero.2 (.inl fun b hb _ => ?_))
    refine (heckeCharOfGaloisChar_loc _ v b).trans ?_
    refine loc_unr hK hN h0 h5 v _ (hPm v) (hPo v) (fun y hy => ?_) b hb
    have ev : ∀ w, w ≠ uv v → evI w (localIdeleEmbedding₂ (uv v) y) = 1 := fun w hw => ideleEval_localIdele_of_ne hw y
    rw [hμl _ (mem_idelesUnitOutside₂.2 fun w _ => ?_) (fun w hw => ⟨1, ?_⟩), idc_jI_eq_one_of_ne _ _ _ (fun i _ => hi i)]
    · by_cases e : w = uv v
      · subst e; rw [ideleEval_localIdele_self]; exact hy
      · rw [ev w e]; simp
    · rw [one_pow, ev w fun e => hT (e ▸ hw)]
  · refine MonoidHom.ext fun b => ?_
    rw [heckeCharOfGaloisChar_loc]
    have hvS : uv v ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)
    by_cases hvs : v ∈ Rs
    · have e2 : ∀ y, l (localIdeleEmbedding₂ (uv v) y) = cR ⟨v, hvs⟩ y := fun y =>
        idc_jI_eq_of_mem Finset.univ u c hui (Finset.mem_univ (some (⟨v, hvs⟩ : Rs))) y
      rw [loc_split hK hN h0 h5 v _ (hPm v) (hPo v) (F v hvs) (hF2 v hvs) b, hμj _ hvS, e2, hcR]
      exact congrArg _ (Units.ext ((F v hvs).apply_symm_apply _))
    · have hη1 : η v = 1 := by
        by_contra h; exact hvs (Finset.mem_filter.2 ⟨hv, h⟩)
      rw [hη1]
      refine loc_one hK hN h0 h5 v _ (hPm v) (hPo v) (fun y => ?_) b
      rw [hμj _ hvS, idc_jI_eq_one_of_ne _ _ _ fun i _ => ?_]
      rcases i with _ | ⟨w, hw⟩
      · exact fun e => ht (by rw [show t = uv v from e]; exact Finset.mem_image_of_mem _ hv)
      · exact fun e => hvs (hinj w hw v hv e ▸ hw)
end AutomorphicTensorProduct

end
end
