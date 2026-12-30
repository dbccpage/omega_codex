import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.BijectiveExtension
set_option autoImplicit false
open scoped Classical
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

theorem phi (hs : LocalCorrespondence.LocalDataNonempty) (x : LocalCorrespondence.LF) : ∃ Φ : x.W, deg Φ = -1 := (hs.1 x).2.2

theorem ae_eq_of_hasDatum (hs : LocalCorrespondence.LocalDataNonempty) {φ : Fam F} {a b : Dat F} (ha : HasDat φ a) (hb : HasDat φ b) : EqAtAlmostAllPlaces a b := by
  filter_upwards [ha, hb] with v h1 h2 m hm
  obtain ⟨Φ, hΦ⟩ := phi hs (lf v)
  have hd : deg (Φ ^ m) = -(m : ℤ) := by rw [dgPow, hΦ]; ring
  rw [← h1 _ m hd hm, ← h2 _ m hd hm]

theorem tr_eq_of_ssEq {φ ψ : Fam F} (h : SameSemisimplification φ ψ) (v : RamanujanSelberg.Pl F) (w) : (φ.fin v).tr w = (ψ.fin v).tr w := congrFun (h.1 v) w

theorem family_tr_eq_chr_mul_of_ten {φ c η : Fam F} (hc : c.n = 1) (h : IsTensorFamily₃ φ c η) (v : RamanujanSelberg.Pl F) (w) :
    (η.fin v).tr w = (chr (c.fin v) w : ℂ) * (φ.fin v).tr w := tr_eq_chr_mul_tr_of_isTen hc (h.1 v) w

theorem famDual {φ ψ : Fam F} (hn : φ.n = 1) (h : Dual φ ψ) : ψ.n = 1 ∧
    ∀ v w, chr (ψ.fin v) w = (chr (φ.fin v) w)⁻¹ := by
  obtain ⟨n, fi, r, c, a, b, d⟩ := φ
  obtain ⟨h1, h2, -⟩ := h
  dsimp only at h1 hn ⊢
  subst h1
  exact ⟨hn, fun v w => dualChr (h2 v) w⟩

variable [Algebra F K]

theorem exOver (hs : LocalCorrespondence.LocalDataNonempty) {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (h : w.under (𝓞 F) = v) : ∃ e : Ext (lf v) (lf w), e.Over := by
  subst h; exact hs.2.2 F K w

theorem famRes {φ : Fam F} {φ' : Fam K} (h : Res φ φ') : φ.n = φ'.n ∧ ∀ (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K)
    (e : Ext (lf v) (lf w)), w.under (𝓞 F) = v → e.Over → ∀ w' w₀, e.Im w' w₀ → (φ'.fin w).tr w' = (φ.fin v).tr w₀ := by
  obtain ⟨n, fi, r, c, a, b, d⟩ := φ
  obtain ⟨h1, h2, -⟩ := h
  dsimp only at h1 h2 ⊢
  subst h1
  refine ⟨rfl, ?_⟩
  rintro v w e rfl ho w' w₀ hi
  exact resTr (h2 w e ho) hi

theorem famResUnr (hs : LocalCorrespondence.LocalDataNonempty) {φ : Fam F} {φ' : Fam K} (h : Res φ φ') {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}
    (hw : w.under (𝓞 F) = v) (hu : (φ.fin v).Unr) : (φ'.fin w).Unr := by
  obtain ⟨n, fi, r, c, a, b, d⟩ := φ
  obtain ⟨h1, h2, -⟩ := h
  dsimp only at h1 h2 hu ⊢
  subst h1 hw
  obtain ⟨e, ho⟩ := hs.2.2 F K w
  obtain ⟨X, hN, hX⟩ := h2 w e ho
  refine ⟨?_, eq_top_iff.2 fun x _ => ?_⟩
  · have : (φ'.fin w).N * X.val = 0 := by rw [hN, hu.1, mul_zero]
    simpa using congrArg (· * X⁻¹.val) this
  · simp only [WD.inv, Submodule.mem_iInf]
    intro w' hw'
    obtain ⟨w₀, hi, -⟩ := hs.2.1 _ _ e w'
    have := hX w' w₀ hi
    rw [unrRho hu.2 (overDeg rfl e hi hw'), mul_one] at this
    have : (φ'.fin w).ρ w' = 1 := by simpa [mul_assoc] using congrArg (· * X⁻¹.val) this
    simp [this]

theorem famResD (hs : LocalCorrespondence.LocalDataNonempty) {φ c : Fam F} {φ' c' : Fam K} (h : Res φ φ') (hc : Res c c') (hn : c.n = 1)
    {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (hw : w.under (𝓞 F) = v) :
    d (φ.fin v) (chr (c.fin v)) ≤ d (φ'.fin w) (chr (c'.fin w)) := by
  obtain ⟨hcn, hct⟩ := famRes hc
  obtain ⟨n, fi, r, co, a, b, dd⟩ := φ
  obtain ⟨h1, h2, -⟩ := h
  dsimp only at h1 h2 ⊢
  subst h1 hw
  obtain ⟨e, ho⟩ := hs.2.2 F K w
  refine inertiaMultiplicity_le_of_isRes (h2 w e ho) _ _ fun w' hw' => ?_
  obtain ⟨w₀, hi, -⟩ := hs.2.1 _ _ e w'
  refine ⟨w₀, overDeg rfl e hi hw', hi, Units.ext ?_⟩
  rw [chrTr (hcn ▸ hn), chrTr hn, hct _ w e rfl ho w' w₀ hi]

theorem fibFin (v : RamanujanSelberg.Pl F) : Finite {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := by
  have := v.isMaximal
  have hf := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)
  exact ((hf.preimage (f := fun w : RamanujanSelberg.Pl K => w.asIdeal) fun a _ b _ h => HeightOneSpectrum.ext h).subset
    fun w hw => show w.asIdeal ∈ v.asIdeal.primesOver (𝓞 K) from ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩⟩).to_subtype

theorem famIndN (hs : LocalCorrespondence.LocalDataNonempty) {φ' : Fam K} {φ : Fam F} (h : ArtinGalois.Par.Ind φ' φ) (v : RamanujanSelberg.Pl F)
    (hz : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → (φ'.fin w).N = 0) : (φ.fin v).N = 0 := by
  have := fibFin (K := K) v
  have := Fintype.ofFinite {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}
  choose e he using fun i : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} => exOver hs i.2
  obtain ⟨-, j, hj, hi⟩ := h.1 v _ (Equiv.refl _) e he
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have hle : (⨆ i, ⨆ w, LinearMap.range ((φ.fin v).ρ w * j i).mulVecLin) ≤ LinearMap.ker (φ.fin v).N.mulVecLin := by
    refine iSup_le fun i => iSup_le fun w => LinearMap.range_le_ker_iff.2 ?_
    rw [← mulVecLin_mul]
    have h1 : (φ.fin v).N * j i = 0 := by rw [(hi i).1]; simp [hz i.1 i.2]
    have h2 := congrArg (· * j i) ((φ.fin v).rel w)
    simp only [Matrix.mul_assoc, h1, Matrix.mul_zero, Matrix.smul_mul] at h2
    have hq : nrm 1 w ≠ 0 := by
      simp only [nrm, ne_eq, Complex.cpow_eq_zero_iff, Nat.cast_eq_zero, not_and_or]
      exact Or.inl (by have := two_le_q v; omega)
    rw [(smul_eq_zero.1 h2.symm).resolve_left hq, mulVecLin_zero]
  rw [hj] at hle
  exact (LinearMap.mem_ker.1 (hle (Submodule.mem_top (x := Pi.single k 1)))).trans (zero_mulVec _).symm

theorem bijInd (hs : LocalCorrespondence.LocalDataNonempty) (hb : Function.Bijective (algebraMap F K)) {ρ : Fam K} {θ : Fam F}
    (h : ArtinGalois.Par.Ind ρ θ) (v : RamanujanSelberg.Pl F) : θ.n = ρ.n ∧ ∃ (w : RamanujanSelberg.Pl K) (e : Ext (lf v) (lf w)),
      w.under (𝓞 F) = v ∧ e.Over ∧ ∀ w₀, ∃ w', e.Im w' w₀ ∧ (deg w₀ = 0 → deg w' = 0) ∧
        (θ.fin v).tr w₀ = (ρ.fin w).tr w' := by
  have hso : Function.Surjective (algebraMap (𝓞 F) (𝓞 K)) := fun b => by
    obtain ⟨a, ha⟩ := hb.2 (b : K)
    have hi : IsIntegral ℤ a := (isIntegral_algHom_iff (algebraMap F K).toIntAlgHom hb.1).1 (by
      show IsIntegral ℤ (algebraMap F K a); rw [ha]; exact b.isIntegral_coe)
    exact ⟨⟨a, hi⟩, RingOfIntegers.ext ha⟩
  obtain ⟨w, hw⟩ : ∃ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v := by
    obtain ⟨P, hP, hPv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) v.asIdeal (by simp)
    exact ⟨⟨P, hP, fun h => v.ne_bot (by
      rw [← hPv, h]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))⟩, HeightOneSpectrum.ext hPv⟩
  have huniq : ∀ w₁ : RamanujanSelberg.Pl K, w₁.under (𝓞 F) = v → w₁ = w := fun w₁ h₁ =>
    HeightOneSpectrum.ext (Ideal.comap_injective_of_surjective _ hso
      (congrArg HeightOneSpectrum.asIdeal (h₁.trans hw.symm)))
  obtain ⟨e, ho⟩ := exOver hs hw
  obtain ⟨hsym, hdeg⟩ := bijSymm hs hb hw e ho
  let E : Unit ≃ {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} :=
    ⟨fun _ => ⟨w, hw⟩, fun _ => (), fun _ => rfl, fun a => Subtype.ext (huniq _ a.2).symm⟩
  obtain ⟨hn, j, hj, hi⟩ := h.1 v Unit E (fun _ => e) (fun _ => ho)
  simp only [Finset.univ_unique, Finset.sum_singleton, hdeg, one_mul] at hn
  refine ⟨hn, w, e, hw, ho, fun w₀ => ?_⟩
  have hsu : Function.Surjective (j ()).mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj]
    refine iSup_le fun _ => iSup_le fun w₁ => ?_
    obtain ⟨w', hw', -⟩ := hsym w₁
    rw [(hi ()).2 w' w₁ hw', mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  let T := LinearEquiv.ofBijective (j ()).mulVecLin
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).2 hsu, hsu⟩
  obtain ⟨w', hw', hd⟩ := hsym w₀
  refine ⟨w', hw', hd, (conjTr T _ _ 1 fun x => ?_).trans (one_mul _)⟩
  show (θ.fin v).ρ w₀ *ᵥ (j () *ᵥ x) = (1 : ℂ) • (j () *ᵥ ((ρ.fin w).ρ w' *ᵥ x))
  rw [one_smul, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ x) ((hi ()).2 w' w₀ hw')

end ArtinGaloisProofs.e_e53
