import Gln.Functoriality.SmallRank.Statements.CMFields.BaseChange
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicTensorProduct
namespace CompletelySplitPlaces₂
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem fsum (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : ∑ w : WeilDeligneTheory.F.PlacesOverHom (incl h) v, (letI := (WeilDeligneTheory.F.exT w).toAlgebra;
    Module.finrank (WeilDeligneTheory.F.FinitePlaceCompletion v) (WeilDeligneTheory.F.FinitePlaceCompletion w.1)) = k.relfinrank k' :=
  (WeilDeligneTheory.F.finrank_sum (c := incl h) v).trans ((CharactersWithLocalConditions.relfinrank_eq h).1.trans (WeilDeligneTheory.F.index_Gal h)).symm

theorem card_placesOver_eq_ncard (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : ∑ _w : WeilDeligneTheory.F.PlacesOverHom (incl h) v, 1 = {w | und h w = v}.ncard := by
  rw [ncard_places_above_eq_card_ov, ← Tv_incl_eq_ov, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe]

theorem deg_one {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn h v) (w : WeilDeligneTheory.F.PlacesOverHom (incl h) v) :
    (letI := (WeilDeligneTheory.F.exT w).toAlgebra; Module.finrank (WeilDeligneTheory.F.FinitePlaceCompletion v) (WeilDeligneTheory.F.FinitePlaceCompletion w.1)) = 1 := by
  have pos : ∀ u : WeilDeligneTheory.F.PlacesOverHom (incl h) v, 1 ≤ (letI := (WeilDeligneTheory.F.exT u).toAlgebra; Module.finrank (WeilDeligneTheory.F.FinitePlaceCompletion v) (WeilDeligneTheory.F.FinitePlaceCompletion u.1)) :=
    fun u => by
      letI := (WeilDeligneTheory.F.exT u).toAlgebra
      haveI := (WeilDeligneTheory.F.isContinuousExtension_placesOverHom u).fin
      exact Module.finrank_pos
  have e := (card_placesOver_eq_ncard h v).trans (hs.trans (fsum h v).symm)
  exact ((Finset.sum_eq_sum_iff_of_le fun u _ => pos u).1 e w (Finset.mem_univ _)).symm

theorem norm_deg {A B : Type} [Field A] [Field B] (f : A →+* B) (d : (letI := f.toAlgebra; Module.finrank A B) = 1)
    (a : A) : (letI := f.toAlgebra; Algebra.norm A (f a)) = a := by
  letI := f.toAlgebra
  have := Algebra.norm_algebraMap (R := A) (S := B) a
  rw [d, pow_one] at this
  exact this

theorem residueDegree_eq_one_and_exists_iso_of_splitIn {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn h v) {w : AutomorphicTensorProduct.Pl k'} (e : und h w = v) :
    fd h w = 1 ∧ ∃ e', BaseChangeAndInduction.IsSplitCompletionIso (incl h) v w e' := by
  let wT : WeilDeligneTheory.F.PlacesOverHom (incl h) v := ⟨w, mem_placesAbove_iff_placeUnder_eq.2 e⟩
  have d := deg_one hs wT
  have hf := WeilDeligneTheory.F.isContinuousExtension_placesOverHom wT
  set f := WeilDeligneTheory.F.exT wT with hfd
  have surj : Function.Surjective f := surj_of_finrank_one f d
  refine ⟨?_, RingEquiv.ofBijective f ⟨f.injective, surj⟩, hf.1, hf.2⟩
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi v
  let b : (ptV k' w).Kˣ := Units.map f.toMonoidHom π
  have l := xv_le_ptV h v w e
  have hn : LocalCoefficients.BaseChangeRankOne.nmP (xv h v w e) (ptV k' w) h b = π := Units.ext (by
    refine (LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l b).trans ?_
    refine (WeilDeligneTheory.F.localNorm_eq₂ (x := xv h v w e) (y := ptV k' w) h hf _).trans ?_
    exact norm_deg f d π.val)
  have o := order_localNorm_eq_inertiaDegree_mul h v w e b
  rw [hn, hπ] at o
  have u : IsUnit ((fd h w : ℕ) : ℤ) := IsUnit.of_mul_eq_one _ o.symm
  exact Nat.isUnit_iff.1 (Int.ofNat_isUnit.1 u)

theorem split_of_D {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k}
    (H : ∀ w (e : und h w = v), (xv h v w e).D ≤ (ptV k' w).D) : SplitIn h v := by
  have d : ∀ w : WeilDeligneTheory.F.PlacesOverHom (incl h) v, (letI := (WeilDeligneTheory.F.exT w).toAlgebra;
      Module.finrank (WeilDeligneTheory.F.FinitePlaceCompletion v) (WeilDeligneTheory.F.FinitePlaceCompletion w.1)) = 1 := fun w => by
    have e := mem_placesAbove_iff_placeUnder_eq.1 w.2
    exact (WeilDeligneTheory.locDeg (xv_le_ptV h v w.1 e) ((WeilDeligneTheory.F.isExt_iff h).2 (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w))).trans
      (Subgroup.relIndex_eq_one.2 (H w.1 e))
  have := fsum h v
  rw [Finset.sum_congr rfl fun w _ => d w, card_placesOver_eq_ncard] at this
  exact this

theorem exists_U (F K : Fld) [NumberField F] [NumberField K] [IsCMField K] (h : F ≤ K) (X : Finset (AutomorphicTensorProduct.Pl F)) :
    ∃ U : Finset (AutomorphicTensorProduct.Pl F), U.Nonempty ∧ Disjoint U X ∧ (∀ v ∈ U, SplitIn h v) ∧
      ∀ w, und h w ∈ U → Split w ∧ und h (cv w) ∈ U := by
  have hC : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨c, hcn, hck⟩ := exists_cc K
  obtain ⟨N, hNf, hkN, hN⟩ := CharactersWithLocalConditions.exists_normal K
  haveI := hNf
  have hp : ∀ v : AutomorphicTensorProduct.Pl F, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over F v
    haveI := hP
    obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under F P p).2 hpP⟩
  choose p hp1 hp2 using hp
  obtain ⟨P, hP, hB, hI, φ', hF, hg⟩ := hC ⊥ N hNf ⟨bot_le, fun g _ h hh => hN g h hh⟩ 1 (mem_Gal_bot 1)
    (X.image p) (fun q hq => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq; exact hp1 v)
  haveI := hP
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have hφN : φ' ∈ Gal N := by simpa using hg
  have hD : Dec P ≤ Gal N := fun g hg' => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N bot_le hF (mem_Gal_bot g) hg'
    exact mul_mem (mul_mem (pow_mem hφN j) (hI hi)) hn
  have hDg : ∀ g : G, Dec (g • P) ≤ Gal N := fun g t ht => by
    have e : (g⁻¹ * t * g) ∈ Dec P := by
      rw [CharactersWithLocalConditions.mem_Dec, mul_smul, mul_smul, CharactersWithLocalConditions.mem_Dec.1 ht, inv_smul_smul]
    simpa [mul_assoc] using hN g _ (hD e)
  have hKG : ∀ g : G, Dec (g • P) ≤ Gal K := fun g => (hDg g).trans (CharactersWithLocalConditions.Gal_anti hkN)
  let v₀ : AutomorphicTensorProduct.Pl (⊥ : Fld) := ⟨P.under (𝓞 (⊥ : Fld)), inferInstance, CharactersWithLocalConditions.under_ne_bot _ P⟩
  have hO : ∀ (E : Fld) [NumberField E] (b : (⊥ : Fld) ≤ E) (x : AutomorphicTensorProduct.Pl E), und b x = v₀ → ∀ P' : Ideal Zb, P'.IsMaximal →
      P'.under (𝓞 E) = x.asIdeal → ∃ g : G, P' = g • P := fun E _ b x e P' hm hu => by
    haveI := hm
    have := under_eq_placeUnder_of_under (h := b) hu
    obtain ⟨g, -, hg⟩ := CharactersWithLocalConditions.trans_primes (⊥ : Fld) P P' (this.trans (congrArg _ e)).symm
    exact ⟨g, hg⟩
  have b : (⊥ : Fld) ≤ F := bot_le
  refine ⟨BaseChangeAndInduction.ov b v₀, BaseChangeAndInduction.placesOver_nonempty b v₀, ?_, fun v hv => ?_, fun w hw => ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hX
    obtain ⟨P', hm, e⟩ := WeilDeligneTheory.exists_over F v
    obtain ⟨g, rfl⟩ := hO F b v (mem_placesOver₅.1 hv) P' hm e
    have m : (p v : Zb) ∈ g • P := (CharactersWithLocalConditions.nat_mem_under F _ _).1 (e ▸ hp2 v)
    refine hB _ (Finset.mem_image_of_mem p hX) ?_
    have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 m
    rwa [show g⁻¹ • ((p v : ℕ) : Zb) = (p v : Zb) from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) _] at this
  · refine split_of_D fun w e t ht => ?_
    obtain ⟨g, e'⟩ := hO F b v (mem_placesOver₅.1 hv) (ptV K w).P (ptV K w).max (xv h v w e).ov
    exact ⟨ht.1, hKG g (e' ▸ ht.1)⟩
  · have hw' : und (b.trans h) w = v₀ := (placeUnder_trans b h w).trans (mem_placesOver₅.1 hw)
    obtain ⟨P', hm, e⟩ := WeilDeligneTheory.exists_over K w
    haveI := hm
    obtain ⟨g, hg'⟩ := hO K (b.trans h) w hw' P' hm e
    have h1 : (c⁻¹ • P').under (𝓞 K) = (cv w).asIdeal := by
      rw [conjPlace_asIdeal_eq_comap, ← e]
      ext x
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      have e0 : c • (algebraMap (𝓞 K) Zb) x = (algebraMap (𝓞 K) Zb)
          ((RingOfIntegers.mapRingHom (IsCMField.complexConj K).toRingEquiv.toRingHom) x) := Subtype.ext (hck x)
      rw [e0]
    refine ⟨fun ew => ?_, ?_⟩
    · have h2 : (c⁻¹ • P').under (𝓞 K) = P'.under (𝓞 K) := by rw [h1, ew, e]
      obtain ⟨t, htk, e2⟩ := CharactersWithLocalConditions.trans_primes K P' (c⁻¹ • P') h2.symm
      have hd : t⁻¹ * c⁻¹ ∈ Dec P' := by
        rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e2, inv_smul_smul]
      have : c⁻¹ ∈ Gal K := by
        have := mul_mem htk (hKG g (hg' ▸ hd))
        rwa [mul_inv_cancel_left] at this
      exact hcn (by simpa using inv_mem this)
    · rw [mem_placesOver₅, ← placeUnder_trans b h]
      have h3 := under_eq_placeUnder_of_under (h := b.trans h) h1
      refine HeightOneSpectrum.ext (h3.symm.trans ?_)
      exact (Same.under ⟨g⁻¹ * c, mem_Gal_bot _, by rw [hg', smul_smul, smul_smul]; simp⟩)
end CompletelySplitPlaces₂
theorem split_places_finite_extension : SplitPlacesInExtension := by
  intro F K _ _ h
  refine ⟨fun v w => mem_placesOver₅, fun v hs w e => CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn hs e, fun w => ⟨?_, fun z => nu_comp_norm h _ w rfl z⟩, fun X => CompletelySplitPlaces₂.exists_U F K h X⟩
  unfold SymplecticTransfer.qv
  rw [(absNorm_eq_absNorm_placeUnder_pow h w).1]
  push_cast; rfl
end TotallyRealFunctoriality
