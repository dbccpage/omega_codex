import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.AxLemmaCompletion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.GaloisAutomorphismLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormalExtensionRestriction

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing

noncomputable section

set_option linter.style.haveILetI false

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def seriesToLimitAlgebra (S : W4Base p Cp G) : S.PS →+* S.Ainf where
  toFun f := S.mono 0 f
  map_one' := by
    simp only [W4Base.mono]
    rw [← AddMonoidAlgebra.one_def, map_one]
  map_mul' f g := by
    simp only [W4Base.mono]
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero]
  map_zero' := by simp [W4Base.mono]
  map_add' f g := by
    simp only [W4Base.mono]
    rw [← map_add, AddMonoidAlgebra.single_add]

theorem seriesToLimitAlgebra_apply (S : W4Base p Cp G) (f : S.PS) : seriesToLimitAlgebra S f = S.mono 0 f := rfl

theorem mono_add_right (S : W4Base p Cp G) (a : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a (f + g) = S.mono a f + S.mono a g := by
  simp only [W4Base.mono]
  rw [← map_add, AddMonoidAlgebra.single_add]

theorem mono_mul0 (S : W4Base p Cp G) (a : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a (f * g) = S.mono 0 f * S.mono a g := by
  simp only [W4Base.mono]
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add]

theorem C_mem_restricted_of_mem (S : W4Base p Cp G) {F : Subfield Cp} {c : Cp} (hc : c ∈ F) :
    (C c : S.PS) ∈ S.PolydiscTateAlgebra F :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C S.rad c, fun I => by
    rw [coeff_C]; split_ifs
    · exact hc
    · exact zero_mem F⟩

theorem monomial_one_mem_restricted (S : W4Base p Cp G) (F : Subfield Cp) (I : Fin S.g →₀ ℕ) :
    (monomial I (1 : Cp) : S.PS) ∈ S.PolydiscTateAlgebra F :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_monomial S.rad I 1, fun J => by
    rw [coeff_monomial]; split_ifs
    · exact one_mem F
    · exact zero_mem F⟩

theorem mono_zero_right (S : W4Base p Cp G) (a : padicRationalSpace p S.h) : S.mono a 0 = 0 := by
  simp [W4Base.mono]

theorem semilinearActPowerSeries_C₂ (S : W4Base p Cp G) (σ : G) (hσ : S.chi σ = 1) (c : Cp) :
    S.semilinearActPowerSeries σ (C c) = C (σ • c) := by
  ext I
  change S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I (C c) = coeff I (C (σ • c))
  rw [hσ, Units.val_one, map_one, one_pow, one_mul, coeff_C, coeff_C]
  split_ifs <;> simp

theorem actA_eq_self_of_mem_levelAlgebra_fix (S : W4Base p Cp G) (D : LeafData S) (H : Subgroup G) (n : ℕ)
    (σ : G) (hσ : σ ∈ H ⊓ S.De) : ∀ x ∈ S.A n (S.fix H), D.actA σ x = x := by
  have hDe : ∀ x ∈ S.F', σ • x = x := (Subgroup.mem_inf.1 hσ).2
  have hchi : S.chi σ = 1 := S.chi_eq_one_of_fixes σ hDe
  intro x hx
  induction hx using Subring.closure_induction with
  | mem z hz =>
    obtain ⟨a, -, f, hf, rfl⟩ := hz
    rw [D.actA_mono, S.act_eq_self_of_fixes σ hDe a]
    congr 1
    ext I
    change S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f = coeff I f
    rw [hchi, Units.val_one, map_one, one_pow, one_mul]
    exact (Subring.mem_inf.1 hf).2 I σ hσ
  | zero => exact map_zero _
  | one => exact map_one _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | neg a _ ha => rw [map_neg, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

def monomialAddHom (S : W4Base p Cp G) (a : padicRationalSpace p S.h) : S.PS →+ S.Ainf where
  toFun := S.mono a
  map_zero' := mono_zero_right S a
  map_add' := mono_add_right S a

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem axLemmaFiniteGaloisStep_thm {S : W4Base p Cp G} (D : LeafData S) : AxLemmaFiniteGaloisStep D := by
  intro hN apply_eq_root_pow_mul hKA hsn hfix H hH L hIsLocallyFiniteVector hLgal hFL n hn s g hg y hy _ δ hδ hσ η hη
  classical
  obtain ⟨hFc, hF'F, -⟩ := hfix H hH
  have hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun t ht => S.lat_mono hn (D.n0_T ht)
  obtain ⟨hsU, hsP, hsC, -, -⟩ := hsn hN n hn
  obtain ⟨hmT, -, hdT⟩ := hKA hN ⊤ isClosed_univ le_top n hTn
  obtain ⟨-, hgF, -⟩ := hKA hN (S.fix H) hFc hF'F n hTn
  have hA1 : (1 : S.Ainf) ∈ S.A n ⊤ := one_mem _
  have h1 : S.snorm 1 = 1 := by simpa using hsP 1 hA1 0
  have h0 : S.snorm 0 = 0 := by
    have := hsC 1 hA1 0
    rwa [map_zero, mono_zero_right, zero_mul, norm_zero, zero_mul] at this
  have hneg : ∀ x ∈ S.A n ⊤, S.snorm (-x) = S.snorm x := by
    intro x hx
    have := hsC x hx (-1)
    rwa [map_neg, map_one, ← seriesToLimitAlgebra_apply, map_neg, map_one, neg_one_mul, norm_neg,
      norm_one, one_mul] at this
  have hnn : ∀ x ∈ S.A n ⊤, 0 ≤ S.snorm x := by
    intro x hx
    have := hsU x hx (-x) (neg_mem hx)
    rwa [add_neg_cancel, h0, hneg x hx, max_self] at this
  let b := Module.finBasis S.F' L
  let Zs : Set S.Ainf := Set.range fun i => S.mono 0 (C ((b i : L) : Cp))
  let Dr : Subring S.Ainf := Subring.closure ((S.A n (S.fix H) : Set S.Ainf) ∪ Zs)
  have hgenF : ∀ c ∈ S.fix H, S.mono 0 (C c) ∈ S.A n (S.fix H) := fun c hc =>
    Subring.subset_closure ⟨0, zero_mem _, _, C_mem_restricted_of_mem S hc, rfl⟩
  have hDrA : Dr ≤ S.A n ⊤ := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨i, rfl⟩)
    · exact S.levelAlgebra_mono_subfield n le_top hz
    · exact Subring.subset_closure ⟨0, zero_mem _, _, C_mem_restricted_of_mem S (Subfield.mem_top _), rfl⟩
  have hLc : ∀ l : L, S.mono 0 (C (l : Cp)) ∈ Dr := by
    intro l
    have e : (l : Cp) = ∑ i, ((b.repr l i : S.F') : Cp) * ((b i : L) : Cp) := by
      conv_lhs => rw [← b.sum_repr l]
      rw [IntermediateField.coe_sum]
      simp [Algebra.smul_def]
      rfl
    rw [e, map_sum, ← seriesToLimitAlgebra_apply, map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [map_mul, map_mul]
    exact Subring.mul_mem _
      (Subring.subset_closure (Or.inl (hgenF _ (hF'F (b.repr l i).2))))
      (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  have hyD : y ∈ Dr := by
    rw [hy]
    refine Subring.sum_mem _ fun a ha => ?_
    obtain ⟨hal, hgL, P, hP⟩ := hg a ha
    rw [← hP, MvPolynomial.as_sum P, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    change monomialAddHom S a _ ∈ Dr
    rw [map_sum]
    refine Subring.sum_mem _ fun I hI => ?_
    change S.mono a _ ∈ Dr
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
    have hc : MvPolynomial.coeff I P ∈ L := by
      have := (Subring.mem_inf.1 hgL).2 I
      rwa [← hP, MvPolynomial.coeff_coe] at this
    have e : (monomial I (MvPolynomial.coeff I P) : S.PS) =
        C (MvPolynomial.coeff I P) * monomial I 1 := by
      ext J
      rw [coeff_C_mul, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    rw [e, mono_mul0]
    exact Subring.mul_mem _ (hLc ⟨_, hc⟩)
      (Subring.subset_closure (Or.inl (Subring.subset_closure
        ⟨a, hal, _, monomial_one_mem_restricted S _ I, rfl⟩)))
  have hDrT : ∀ x : Dr, (x : S.Ainf) ∈ S.A n ⊤ := fun x => hDrA x.2
  haveI : Nontrivial Dr := ⟨⟨0, 1, fun h => by
    have := congrArg (fun x : Dr => S.snorm (x : S.Ainf)) h
    simp only [ZeroMemClass.coe_zero, OneMemClass.coe_one, h0, h1] at this
    exact zero_ne_one this⟩⟩
  haveI : NoZeroDivisors Dr := ⟨fun {a b} hab => by
    have := congrArg (fun x : Dr => S.snorm (x : S.Ainf)) hab
    simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, h0] at this
    rw [hmT _ (hDrT a) _ (hDrT b)] at this
    rcases mul_eq_zero.1 this with h | h
    · left; exact Subtype.ext (hdT _ (hDrT a) h)
    · right; exact Subtype.ext (hdT _ (hDrT b) h)⟩
  haveI : IsDomain Dr := NoZeroDivisors.to_isDomain Dr
  let v : AbsoluteValue Dr ℝ :=
    { toFun := fun x => S.snorm (x : S.Ainf)
      map_mul' := fun a b => hmT _ (hDrT a) _ (hDrT b)
      nonneg' := fun a => hnn _ (hDrT a)
      eq_zero' := fun a => ⟨fun h => Subtype.ext (hdT _ (hDrT a) h), fun h => by
        rw [h]; exact h0⟩
      add_le' := fun a b => (hsU _ (hDrT a) _ (hDrT b)).trans
        (max_le_add_of_nonneg (hnn _ (hDrT a)) (hnn _ (hDrT b))) }
  have hv : ∀ a b, v (a + b) ≤ max (v a) (v b) := fun a b => hsU _ (hDrT a) _ (hDrT b)
  have hpv : v (p : Dr) = (p : ℝ)⁻¹ := by
    change S.snorm ((p : Dr) : S.Ainf) = _
    have := hsC 1 hA1 (p : Cp)
    rw [mul_one, h1, mul_one, S.norm_p] at this
    rw [← this]
    congr 1
  let R : Subring Dr := (S.A n (S.fix H)).comap Dr.subtype
  let jD : L →+* Dr := ((seriesToLimitAlgebra S).comp ((C : Cp →+* S.PS).comp L.val.toRingHom)).codRestrict
    Dr (fun l => hLc l)
  have hjD : ∀ l : L, (jD l : S.Ainf) = S.mono 0 (C (l : Cp)) := fun l => rfl
  have hjinj : Function.Injective jD := by
    refine (injective_iff_map_eq_zero jD).2 fun l hl => ?_
    have := hsC 1 hA1 (l : Cp)
    rw [mul_one, h1, mul_one] at this
    have h2 : S.snorm ((jD l : Dr) : S.Ainf) = 0 := by rw [hl]; exact h0
    rw [hjD, this, norm_eq_zero] at h2
    exact Subtype.ext h2
  let Z : Finset Dr := Finset.univ.image fun i => jD (b i)
  have hgen : ∀ d : Dr, d ∈ Subring.closure ((R : Set Dr) ∪ Z) := by
    intro d
    obtain ⟨d, hd⟩ := d
    induction hd using Subring.closure_induction with
    | mem z hz =>
      rcases hz with hz | ⟨i, rfl⟩
      · exact Subring.subset_closure (Or.inl hz)
      · exact Subring.subset_closure (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
    | zero => exact Subring.zero_mem _
    | one => exact Subring.one_mem _
    | add a b ha hb iha ihb => exact Subring.add_mem _ (iha) (ihb)
    | neg a ha iha => exact Subring.neg_mem _ iha
    | mul a b ha hb iha ihb => exact Subring.mul_mem _ iha ihb
  have hFR : ∀ c : S.F', jD (algebraMap S.F' L c) ∈ R := fun c =>
    hgenF _ (hF'F c.2)
  let φ : S.F' →+* R := (jD.comp (algebraMap S.F' L)).codRestrict R hFR
  have hφ : R.subtype.comp φ = jD.comp (algebraMap S.F' L) := by ext; rfl
  have hZ : ∀ z ∈ Z, ∃ P : Polynomial R, P.Monic ∧ (P.map R.subtype).Splits ∧
      (P.map R.subtype).eval z = 0 := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have hint : IsIntegral S.F' (b i) := IsIntegral.of_finite S.F' (b i)
    refine ⟨(minpoly S.F' (b i)).map φ, (minpoly.monic hint).map φ, ?_, ?_⟩
    · rw [Polynomial.map_map, hφ, ← Polynomial.map_map]
      exact (Normal.splits inferInstance (b i)).map jD
    · rw [Polynomial.map_map, hφ, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom,
        Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  have hτ : ∀ τ : Dr →+* Dr, (∀ r ∈ R, τ r = r) → v (τ ⟨y, hyD⟩ - ⟨y, hyD⟩) ≤ δ := by
    intro τ hτR
    haveI : FiniteDimensional S.F' L := hIsLocallyFiniteVector
    haveI : IsGalois S.F' L := hLgal
    obtain ⟨e, he⟩ : ∃ e : L →ₐ[S.F'] L, ∀ l, jD (e l) = τ (jD l) :=
      exists_algHom_restrict_normal_of_ringHom jD hjinj τ (fun c => hτR _ (hFR c))
    have hefix : ∀ l : L, (l : Cp) ∈ S.fix H → e l = l := by
      intro l hl
      apply hjinj
      rw [he]
      exact hτR _ (hgenF _ hl)
    obtain ⟨σ, hσH, hσe⟩ := galois_exists_smul_eq_algHom_of_fix S H L e hefix
    have hchi : S.chi σ = 1 := S.chi_eq_one_of_fixes σ (Subgroup.mem_inf.1 hσH).2
    have hagree : ∀ d : Dr, (τ d : S.Ainf) = D.actA σ d := by
      intro d
      induction hgen d using Subring.closure_induction with
      | mem z hz =>
        rcases hz with hz | hz
        · rw [hτR z hz]; exact (actA_eq_self_of_mem_levelAlgebra_fix S D H n σ hσH z hz).symm
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
          rw [← he]
          simp only [hjD]
          rw [D.actA_mono, map_zero, semilinearActPowerSeries_C₂ S σ hchi, hσe]
      | zero => simp
      | one => simp
      | add a b _ _ ha hb =>
        rw [map_add, AddMemClass.coe_add, ha, hb, AddMemClass.coe_add, map_add]
      | neg a _ ha =>
        rw [map_neg, NegMemClass.coe_neg, ha, NegMemClass.coe_neg, map_neg]
      | mul a b _ _ ha hb =>
        rw [map_mul, MulMemClass.coe_mul, ha, hb, MulMemClass.coe_mul, map_mul]
    change S.snorm ((τ ⟨y, hyD⟩ - ⟨y, hyD⟩ : Dr) : S.Ainf) ≤ δ
    rw [AddSubgroupClass.coe_sub, hagree]
    exact hσ σ hσH
  obtain ⟨k, hkR, hk0, u, huR, hku⟩ :=
    ax_lemma_domain_fraction v hv (Fact.out : p.Prime) hpv R Z hgen hZ ⟨y, hyD⟩ δ hτ η hη
  have hkA : (k : S.Ainf) ∈ S.A n (S.fix H) := hkR
  have huA : (u : S.Ainf) ∈ S.A n (S.fix H) := huR
  obtain ⟨k', hk', f, hf, hf0, hkk⟩ := apply_eq_root_pow_mul hN (S.fix H) hFc hF'F n hTn (k : S.Ainf) hkA
    (fun h => hk0 (Subtype.ext h))
  refine ⟨f, hf, hf0, (u : S.Ainf) * k', mul_mem huA hk', ?_⟩
  have hk'T : k' ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hk'
  have hyT : y ∈ S.A n ⊤ := hDrA hyD
  have hM : 0 ≤ max ((p : ℝ) ^ 2 * δ) η := le_max_of_le_right hη.le
  have hku' : S.snorm ((k : S.Ainf) * y - u) ≤ S.snorm (k : S.Ainf) * max ((p : ℝ) ^ 2 * δ) η :=
    hku
  have hxT : (k : S.Ainf) * y - u ∈ S.A n ⊤ := hDrT (k * ⟨y, hyD⟩ - u)
  calc S.snorm (S.mono 0 f * y - u * k') = S.snorm (k' * ((k : S.Ainf) * y - u)) := by
        rw [← hkk]; ring_nf
    _ = S.snorm k' * S.snorm ((k : S.Ainf) * y - u) := hmT _ hk'T _ hxT
    _ ≤ S.snorm k' * (S.snorm (k : S.Ainf) * max ((p : ℝ) ^ 2 * δ) η) :=
        mul_le_mul_of_nonneg_left hku' (hnn _ hk'T)
    _ = S.snorm ((k : S.Ainf) * k') * max ((p : ℝ) ^ 2 * δ) η := by
        rw [hmT _ (hDrT k) _ hk'T]; ring
    _ = S.gauss f * max ((p : ℝ) ^ 2 * δ) η := by rw [hkk, hgF f hf]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep
