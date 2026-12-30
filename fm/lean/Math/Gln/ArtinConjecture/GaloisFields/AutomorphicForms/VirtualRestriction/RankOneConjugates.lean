import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualRestriction.AdaptedCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualRestriction.RankOneCancellation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantMultiplierVirtual
open ArtinGalois.Pair ArtinGalois.Aut ArtinGalois.LocalGlobalCompatibilityInputs

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]

def R1 (f : RamanujanSelberg.Form F) : Prop := f.n = 1 ∧ Sph f.φ

theorem R1.mul (hT : ArtinGalois.InducedDatumApproximation.Tw) {f g : RamanujanSelberg.Form F} (hf : R1 f) (hg : R1 g) : IsIntegerCombinationOfData R1 (cuspFormDatum f * cuspFormDatum g) :=
  let ⟨h, hh, hn, e⟩ := (hT F).1 f g hf.2 hg.2 hg.1
  IsIntegerCombinationOfData.gen ⟨hn.trans hf.1, hh⟩ (ae_symm e)

theorem sph_mul (hT : ArtinGalois.InducedDatumApproximation.Tw) {f g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hg : R1 g) :
    IsIntegerCombinationOfData (fun f : RamanujanSelberg.Form F => Sph f.φ) (cuspFormDatum f * cuspFormDatum g) :=
  let ⟨_, hh, _, e⟩ := (hT F).1 f g hf hg.2 hg.1
  IsIntegerCombinationOfData.gen hh (ae_symm e)

theorem vc_one (hT : ArtinGalois.InducedDatumApproximation.Tw) : IsIntegerCombinationOfData (R1 (F := F)) (1 : Dat F) :=
  let ⟨o, ho, e⟩ := (hT F).2.2
  IsIntegerCombinationOfData.gen ⟨ho.1, ho.2.1⟩ (ae_symm e)

theorem vc_prod (hT : ArtinGalois.InducedDatumApproximation.Tw) {ι : Type} (s : Finset ι) {u : ι → Dat F} (h : ∀ i ∈ s, IsIntegerCombinationOfData R1 (u i)) :
    IsIntegerCombinationOfData R1 (∏ i ∈ s, u i) := by
  induction s using Finset.induction with
  | empty => simpa using vc_one hT
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (fun _ _ hf hg => R1.mul hT hf hg)
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow_form (hT : ArtinGalois.InducedDatumApproximation.Tw) {f : RamanujanSelberg.Form F} (hf : R1 f) (k : ℕ) :
    ∃ g : RamanujanSelberg.Form F, R1 g ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f ^ k) := by
  induction k with
  | zero =>
    obtain ⟨o, ho, e⟩ := (hT F).2.2
    exact ⟨o, ⟨ho.1, ho.2.1⟩, ae_trans e (ae_of_eq (pow_zero _).symm)⟩
  | succ k ih =>
    obtain ⟨g, hg, e⟩ := ih
    obtain ⟨h, hh, hn, e'⟩ := (hT F).1 g f hg.2 hf.2 hf.1
    exact ⟨h, ⟨hn.trans hg.1, hh⟩, ae_trans e' (ae_trans (ae_mul e (ae_refl _)) (ae_of_eq (pow_succ _ _).symm))⟩

theorem isobaricDatum_eq_sum_of_unitary {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) : isobaricSumDatum S = ∑ i, cuspFormDatum (S.f i) := by
  funext v m
  simp [isobaricSumDatum, hU _]

theorem norm_form [Algebra K M] (hN : NormChar) (hD : WeakTransferIffDataEq) {f : RamanujanSelberg.Form K} (hf : R1 f) :
    ∃ g : RamanujanSelberg.Form M, R1 g ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (res M (cuspFormDatum f)) := by
  obtain ⟨g, hg⟩ := hN K M f hf.1 hf.2
  have hs := (hD K M).2.2.2 f _ hg.1
  refine ⟨g, ⟨?_, hs.2 (0 : Fin 1)⟩, ?_⟩
  · have := hg.1.2.2.1
    rw [hf.1] at this
    exact (Fin.sum_univ_one fun _ => g.n).symm.trans this
  · refine ae_trans (ae_of_eq ?_) (((hD K M).2.1 f _ hf.2 hs).1 hg.1)
    funext v m
    show _ = ∑ i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum g v m
    rw [Fin.sum_univ_one]
    simp

theorem deg_norm [Algebra K M] (w : RamanujanSelberg.Pl M) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  haveI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [← Ideal.absNorm_relNorm (R := 𝓞 K) (I := w.asIdeal),
    Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal, map_pow]

theorem res_twist [A : Algebra K M] (g : M ≃ₐ[ℚ] M) (a : Dat K) :
    @res K M _ _ _ _ (RingHom.toAlgebra (((g.symm : M →+* M)).comp (algebraMap K M))) a = cj g (res M a) := by
  funext w m
  let A' : Algebra K M := RingHom.toAlgebra (((g.symm : M →+* M)).comp (algebraMap K M))
  letI : Algebra K M := A
  have hu : (letI := A'; w.under (𝓞 K)) = (gp g w).under (𝓞 K) := by
    apply HeightOneSpectrum.ext
    ext y
    have e : ∀ z : 𝓞 M, z ∈ g • w.asIdeal ↔ g⁻¹ • z ∈ w.asIdeal := fun z =>
      Ideal.mem_pointwise_smul_iff_inv_smul_mem
    refine Iff.trans ?_ (e _).symm
    exact Iff.of_eq (congrArg (· ∈ w.asIdeal) (RingOfIntegers.ext rfl))
  have h1 := @deg_norm K M _ _ _ _ A' w
  have h2 := @deg_norm K M _ _ _ _ A (gp g w)
  have hn : Ideal.absNorm (gp g w).asIdeal = Ideal.absNorm w.asIdeal :=
    Nat.card_congr (Ideal.quotientEquiv w.asIdeal (g • w.asIdeal) (MulSemiringAction.toRingEquiv _ (𝓞 M) g) rfl).toEquiv.symm
  rw [hn, h1, hu] at h2
  have q1 : 2 ≤ Ideal.absNorm ((gp g w).under (𝓞 K)).asIdeal := by
    have h0 : Ideal.absNorm ((gp g w).under (𝓞 K)).asIdeal ≠ 0 := fun e =>
      ((gp g w).under (𝓞 K)).ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have h1' : Ideal.absNorm ((gp g w).under (𝓞 K)).asIdeal ≠ 1 := fun e =>
      ((gp g w).under (𝓞 K)).isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
    omega
  show a _ _ = a _ _
  have hd := Nat.pow_right_injective q1 h2
  rw [hu, hd]

theorem exists_rank_one_form_conjugate_restriction [Algebra K M] (hN : NormChar) (hD : WeakTransferIffDataEq) {f : RamanujanSelberg.Form K} (hf : R1 f) (g : M ≃ₐ[ℚ] M) :
    ∃ ξ : RamanujanSelberg.Form M, R1 ξ ∧ EqAtAlmostAllPlaces (cuspFormDatum ξ) (cj g (res M (cuspFormDatum f))) := by
  obtain ⟨ξ, h1, h2⟩ := @norm_form K M _ _ _ _ (RingHom.toAlgebra (((g.symm : M →+* M)).comp (algebraMap K M))) hN hD f hf
  exact ⟨ξ, h1, ae_trans h2 (ae_of_eq (res_twist g (cuspFormDatum f)))⟩

theorem cancel_prod (hT : ArtinGalois.InducedDatumApproximation.Tw) (hS : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne) {ι : Type} (s : Finset ι) (u v : ι → RamanujanSelberg.Form F)
    (hu : ∀ i, R1 (u i)) (hv : ∀ i, R1 (v i)) (hne : ∀ i ∈ s, ∀ N : ℕ, 0 < N → ¬ EqAtAlmostAllPlaces (cuspFormDatum (u i) ^ N) (cuspFormDatum (v i) ^ N)) :
    ∀ b : Dat F, IsVirtualSum b → EqAtAlmostAllPlaces ((∏ i ∈ s, (cuspFormDatum (u i) - cuspFormDatum (v i))) * b) 0 → EqAtAlmostAllPlaces b 0 := by
  induction s using Finset.induction with
  | empty => intro b _ h; simpa using h
  | insert a s ha ih =>
    intro b hb h
    refine ih (fun i hi => hne i (Finset.mem_insert_of_mem hi)) b hb ?_
    refine cancel hT hS (hu a).1 (hu a).2 (hv a).1 (hv a).2 (hne a (Finset.mem_insert_self _ _)) ?_ ?_
    · exact (vc_prod hT s fun i _ => (IsIntegerCombinationOfData.gen (hu i) (ae_refl _)).sub (IsIntegerCombinationOfData.gen (hv i) (ae_refl _))).mul
        (R := fun f : RamanujanSelberg.Form F => Sph f.φ) (Q := fun f : RamanujanSelberg.Form F => Sph f.φ)
        (fun f g hf hg => (sph_mul hT hg hf).congr (ae_of_eq (mul_comm _ _))) hb
    · rw [Finset.prod_insert ha, mul_assoc] at h; exact h

theorem induced [Algebra K F] [Algebra K M] (hT : ArtinGalois.InducedDatumApproximation.Tw) (hN : NormChar) (hD : WeakTransferIffDataEq) (hA : Adj)
    {σ : RamanujanSelberg.Form F} (hs : Sph σ.φ) (hσ : ∀ g, ArtinGalois.E.IsTw σ g → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd g S)
    (hM : ∀ π : RamanujanSelberg.Form ℚ, Sph π.φ → ∃ S : RamanujanSelberg.RealIsobaricSum M, WeakBC π S) {a : RamanujanSelberg.Form K} (ha : R1 a) :
    IsVirtualSum (res M (ind ℚ (ind K (cuspFormDatum σ) * cuspFormDatum a))) := by
  obtain ⟨χ, hχ, eχ⟩ := norm_form (M := F) hN hD ha
  obtain ⟨g, hg, -, eg⟩ := (hT F).1 σ χ hs hχ.2 hχ.1
  obtain ⟨S, hS⟩ := hσ g ⟨hg, χ, hχ.1, hχ.2, eg⟩
  have hsum := (hD ℚ F).2.2.1 g S hS
  have e1 : EqAtAlmostAllPlaces (isobaricSumDatum S) (ind ℚ (cuspFormDatum g)) := ((hD ℚ F).1 g S hg hsum).1 hS
  have e2 : EqAtAlmostAllPlaces (ind ℚ (cuspFormDatum g)) (ind ℚ (ind K (cuspFormDatum σ) * cuspFormDatum a)) :=
    ae_trans (ind_congr (ae_trans eg (ae_mul (ae_refl _) eχ)))
      (ae_trans (ae_symm (ind_trans _)) (ind_congr (Eventually.of_forall fun v m hm => (hA K F).2.2.2.1 _ _ v m hm)))
  have e3 : EqAtAlmostAllPlaces (res M (ind ℚ (ind K (cuspFormDatum σ) * cuspFormDatum a))) (∑ i, res M (cuspFormDatum (S.f i))) := by
    refine ae_trans (res_congr (ae_trans (ae_symm e2) (ae_symm e1))) (ae_of_eq ?_)
    rw [isobaricDatum_eq_sum_of_unitary hsum.1]
    funext w m
    simp [res, Finset.sum_apply]
  refine (IsIntegerCombinationOfData.sum (P := fun f : RamanujanSelberg.Form M => Sph f.φ) Finset.univ fun i _ => ?_).congr e3
  obtain ⟨T, hT'⟩ := hM (S.f i) (hsum.2 i)
  have ts := (hD ℚ M).2.2.2 _ _ hT'
  have e4 := ((hD ℚ M).2.1 _ _ (hsum.2 i) ts).1 hT'
  rw [isobaricDatum_eq_sum_of_unitary ts.1] at e4
  exact (IsIntegerCombinationOfData.sum Finset.univ fun j _ => IsIntegerCombinationOfData.gen (P := fun f : RamanujanSelberg.Form M => Sph f.φ) (ts.2 j) (ae_refl _)).congr (ae_symm e4)

end ArtinGaloisProofs.InvariantMultiplierVirtual
