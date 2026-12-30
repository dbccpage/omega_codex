import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.SeparatedConjugates
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AugmentationLimit
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} (A : F0 D) {c : Coef B}

lemma exists_lim (hS : WeightRingProperties) (x : ℕ → A.AxisIwasawaAlgebra c) : ∃ τ, IsIwasawaUltralimit B.p x τ :=
  ((hS B D c).2.2.2.2.2.2 A.Wax x).exists

lemma caseA (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hc : A.ValIn c) {L1 L2 : ℕ → Fld} (hK : ∀ᶠ n in NatHyperfilter₂, D.K ≤ L1 n)
    (hA : ∀ᶠ n in NatHyperfilter₂, ∃ g ∈ Gal (L1 n), g ∉ Gal (L2 n) ∧ A.ω g = -1) (s : Bool) :
    ∃ (g : ℕ → AbsGaloisRat) (τ : A.AxisIwasawaAlgebra c), (∀ᶠ n in NatHyperfilter₂, g n ∈ Gal (L1 n) ∧ g n ∉ Gal (L2 n)) ∧
      IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (g n)⁻¹).trace) τ ∧
      if s then ArtinSoluble.Iwasawa.aug _ _ τ ≠ 0 else τ ∉ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical := by
  let g : ℕ → AbsGaloisRat := fun n => if h : ∃ g ∈ Gal (L1 n), g ∉ Gal (L2 n) ∧ A.ω g = -1 then h.choose else 1
  have hg : ∀ᶠ n in NatHyperfilter₂, g n ∈ Gal (L1 n) ∧ g n ∉ Gal (L2 n) ∧ A.ω (g n) = -1 ∧ g n ∈ Gal D.K := by
    filter_upwards [hA, hK] with n hn hk
    have e : g n = hn.choose := dif_pos hn
    obtain ⟨h1, h2, h3⟩ := hn.choose_spec
    rw [e]
    exact ⟨h1, h2, h3, ArtinGaloisProofs.F8E_8a.gal_mono hk h1⟩
  obtain ⟨τ, hτ⟩ := exists_lim A hS (fun n => (A.InducedAxisMatrix c (g n)⁻¹).trace)
  have hu : IsUnit (ArtinSoluble.Iwasawa.aug c.O A.Wax τ) := by
    refine unit_of_lim hO hτ ?_
    filter_upwards [hg] with n hn
    obtain ⟨-, -, hω, hK'⟩ := hn
    have hF : g n ∈ Gal D.F := ArtinGaloisProofs.F8E_8b.kF_F (ArtinGaloisProofs.F8E_8b.K_kF hK')
    have hω' : A.ω (g n)⁻¹ = -1 := by rw [ArtinGaloisProofs.F8E_8a.ω_inv A hF, hω]
    obtain ⟨u, hu, e⟩ := aug_trace_refl A (c := c) (inv_mem hK') hω'
    rw [e]
    exact isUnit_psiO A hO hc hu
  refine ⟨g, τ, hg.mono fun n h => ⟨h.1, h.2.1⟩, hτ, ?_⟩
  cases s
  · exact not_rad_of_unit hO hu
  · exact hu.ne_zero

lemma caseB_true (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hc : A.ValIn c) (hDed : ArtinGalois.Fam.AugmentationLimit.DedekindIndependencePowers) {N : Fld}
    (hNfd : FiniteDimensional ℚ N) (hKN : D.K ≤ N) (e : ℕ) (he : 0 < e) (σ : ℕ → AbsGaloisRat) (hσ : ∀ n, σ n ∈ Gal A.TildeCompositumField) :
    ∃ h ∈ Gal N ⊓ Gal A.TildeCompositumField, ∃ τ : A.AxisIwasawaAlgebra c, IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (σ n * (h ^ e)⁻¹)⁻¹).trace) τ ∧
      ArtinSoluble.Iwasawa.aug _ _ τ ≠ 0 := by
  obtain ⟨⟨_, _, -, -, hunit, -⟩, -⟩ := hO B c
  obtain ⟨_, -, hp⟩ := p_max hO c
  have hkFM : ∀ {g : AbsGaloisRat}, g ∈ Gal A.TildeCompositumField → g ∈ Gal (D.kF ⊔ A.M) := fun h => ArtinGaloisProofs.F8E_8b.mem_gal_kF_sup_M_of_mem_gal_Kt A h
  let cn : ℕ → Fin B.p → c.O := fun n x => A.psiIntegral c (cj A x (σ n)⁻¹)
  have hcn : ∀ n x, IsUnit (cn n x) := fun n x =>
    isUnit_psiO A hO hc (hkFM (conjugate_mem_gal A x (inv_mem (hσ n))))
  have hY : ∀ x, ∃ Y : A.AxisIwasawaAlgebra c, IsIwasawaUltralimit B.p (fun n => algebraMap c.O (A.AxisIwasawaAlgebra c) (cn n x)) Y := fun x => exists_lim A hS _
  choose Y hY using hY
  have haugA : ∀ o : c.O, ArtinSoluble.Iwasawa.aug c.O A.Wax (algebraMap c.O (A.AxisIwasawaAlgebra c) o) = o := fun o =>
    (ArtinSoluble.Iwasawa.aug c.O A.Wax).commutes o
  let ci : Fin B.p → c.O := fun x => ArtinSoluble.Iwasawa.aug c.O A.Wax (Y x)
  have hci : ∀ x, IsUnit (ci x) := fun x => unit_of_lim hO (hY x) (Eventually.of_forall fun n => by
    rw [haugA]; exact hcn n x)
  have hcl : ∀ j x, ∀ᶠ n in NatHyperfilter₂, cn n x - ci x ∈ Ideal.span {(B.p : c.O) ^ j} := fun j x => by
    filter_upwards [aug_lim (hY x) j] with n hn
    rwa [haugA] at hn
  let cf : Fin B.p → Ql B.p := fun x => (ci x : Ql B.p)
  have hcf : cf ≠ 0 := by
    intro h0
    have h7 := B.h7
    have := congrFun h0 ⟨0, by omega⟩
    exact (hci ⟨0, by omega⟩).ne_zero (Subtype.ext this)
  obtain ⟨h, hh, hne⟩ := hDed B D A N hNfd hKN e he cf hcf
  have hK : h ∈ Gal A.TildeCompositumField := hh.2
  have hhe : h ^ e ∈ Gal A.TildeCompositumField := pow_mem hK e
  obtain ⟨τ, hτ⟩ := exists_lim A hS (fun n => (A.InducedAxisMatrix c (σ n * (h ^ e)⁻¹)⁻¹).trace)
  refine ⟨h, hh, τ, hτ, fun h0 => ?_⟩
  let S : c.O := ∑ x, A.psiIntegral c (cj A x (h ^ e)) * ci x
  have hS0 : S ≠ 0 := by
    intro h1
    apply hne
    have := congrArg (fun o : c.O => (o : Ql B.p)) h1
    simp only [S, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, ZeroMemClass.coe_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ArtinGaloisProofs.F8E_8b.coe_integralCharacter_eq_entry A hc (hkFM (conjugate_mem_gal A x hhe)), mul_comm]
  have hau : ∀ n, ArtinSoluble.Iwasawa.aug c.O A.Wax (A.InducedAxisMatrix c (σ n * (h ^ e)⁻¹)⁻¹).trace =
      ∑ x, A.psiIntegral c (cj A x (h ^ e)) * cn n x := by
    intro n
    have hg : (σ n * (h ^ e)⁻¹)⁻¹ ∈ Gal A.TildeCompositumField := inv_mem (mul_mem (hσ n) (inv_mem hhe))
    rw [augmentation_trace_induced_eq_sum A hg]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_inv_rev, inv_inv, conjugate_mul₄, psiO_mul A hc (hkFM (conjugate_mem_gal A x hhe)) (hkFM (conjugate_mem_gal A x (inv_mem (hσ n))))]
  have hmem : ∀ j, S ∈ (IsLocalRing.maximalIdeal c.O) ^ j := by
    intro j
    have hall : ∀ᶠ n in NatHyperfilter₂, ∀ x, cn n x - ci x ∈ Ideal.span {(B.p : c.O) ^ j} := Filter.eventually_all.2 (hcl j)
    obtain ⟨n, hn1, hn2⟩ := ((aug_lim hτ j).and hall).exists
    rw [h0, sub_zero, hau n] at hn1
    have hd : S = ∑ x, A.psiIntegral c (cj A x (h ^ e)) * cn n x - ∑ x, A.psiIntegral c (cj A x (h ^ e)) * (cn n x - ci x) := by
      simp only [S, mul_sub, Finset.sum_sub_distrib]; ring
    have hin : S ∈ Ideal.span {(B.p : c.O) ^ j} := by
      rw [hd]
      exact Ideal.sub_mem _ hn1 (Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (hn2 x))
    have hle : Ideal.span {(B.p : c.O) ^ j} ≤ (IsLocalRing.maximalIdeal c.O) ^ j := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.pow_mem_pow hp j
    exact hle hin
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal c.O) (Ideal.IsPrime.ne_top')
  have : S ∈ ⨅ j, (IsLocalRing.maximalIdeal c.O) ^ j := Submodule.mem_iInf _ |>.2 hmem
  rw [hbot, Submodule.mem_bot] at this
  exact hS0 this

end ArtinGaloisProofs.AugmentationLimit
