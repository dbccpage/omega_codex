import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianPlaceComparison.WeilGroupMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_l2c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem ae_of_hasDat (hM : Main) {F : Type} [Field F] [NumberField F] {φ : Fam F} {a b : Dat F}
    (ha : HasDat φ a) (hb : HasDat φ b) : EqAtAlmostAllPlaces a b := by
  filter_upwards [ha, hb] with v h1 h2
  intro m hm
  obtain ⟨Φ, hΦ⟩ := (hM.llc.2.1.1 (lf v)).2.2
  have hd : LocalCorrespondence.LF.deg (Φ ^ m) = -(m : ℤ) := by rw [ArtinGaloisProofs.e_e51.deg_pow, hΦ]; ring
  rw [← h1 _ m hd hm, h2 _ m hd hm]

theorem ae_trans {F : Type} [Field F] [NumberField F] {a b c : Dat F} (h1 : EqAtAlmostAllPlaces a b) (h2 : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h1, h2] with v e1 e2 m hm
  rw [e1 m hm, e2 m hm]

theorem ae_symm {F : Type} [Field F] [NumberField F] {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := by
  filter_upwards [h] with v e m hm
  rw [e m hm]

theorem ae_mul {F : Type} [Field F] [NumberField F] {a a' b b' : Dat F} (h1 : EqAtAlmostAllPlaces a a') (h2 : EqAtAlmostAllPlaces b b') :
    EqAtAlmostAllPlaces (a * b) (a' * b') := by
  filter_upwards [h1, h2] with v e1 e2 m hm
  simp only [Pi.mul_apply, e1 m hm, e2 m hm]

section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_ae {b b' : Dat K} (h : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (ind F b) (ind F b') := by
  unfold EqAtAlmostAllPlaces at *
  rw [Filter.eventually_cofinite] at h ⊢
  refine (h.image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)).subset ?_
  intro v hv
  by_contra hn
  apply hv
  intro m hm
  unfold ind
  refine finsum_mem_congr rfl fun w hw => ?_
  have hw : w.under (𝓞 F) = v := hw
  have hw' : ∀ m, 0 < m → b w m = b' w m := by
    by_contra hP; exact hn ⟨w, hP, hw⟩
  split_ifs with hd
  · have hpos : 0 < m / w.asIdeal.inertiaDeg (𝓞 F) := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.div_mul_cancel hd; rw [h0, zero_mul] at this; omega
    rw [hw' _ hpos]
  · rfl

theorem ind_res (a : Dat F) : ind F (res K a) = a * ind F (fun (_ : RamanujanSelberg.Pl K) (_ : ℕ) => (1 : ℂ)) := by
  funext v m
  simp only [Pi.mul_apply, ind, res]
  rw [mul_finsum_mem]
  refine finsum_mem_congr rfl fun w hw => ?_
  have hw : w.under (𝓞 F) = v := hw
  split_ifs with hd
  · rw [Nat.mul_div_cancel' hd, hw]; ring
  · simp

theorem abel_of_prime (hG : IsGalois F K) (hp : (Module.finrank F K).Prime) : IsAbelianGalois F K := by
  have := hG
  have : Fact (Module.finrank F K).Prime := ⟨hp⟩
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have : IsCyclic (K ≃ₐ[F] K) := isCyclic_of_prime_card (p := Module.finrank F K)
    (IsGalois.card_aut_eq_finrank F K)
  exact IsAbelianGalois.of_isCyclic F K

end two

theorem det_eq_trace {n : ℕ} (h : n = 1) (A : Matrix (Fin n) (Fin n) ℂ) : A.det = A.trace := by
  subst h; simp [Matrix.trace_fin_one]

theorem triv_char (hM : Main) (hR1 : ArtinGalois.EL.R1) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {K : Type} [Field K] [NumberField K] (u : RamanujanSelberg.Form K) (c : Fam K) (hu1 : u.n = 1) (hu : EqAtAlmostAllPlaces (cuspFormDatum u) 1)
    (hc : OfForm r u c) (v : RamanujanSelberg.Pl K) (g : (lf v).W) : (c.fin v).tr g = 1 := by
  have h2 := (hR1 K K).2.1 u u u hu1 hu1 hu1 (by
    filter_upwards [hu] with v hv m hm
    simp [Pi.mul_apply, hv m hm])
  have hloc : ∀ y, ArtinGalois.EL.loc u v y = 1 := by
    intro y
    have e := h2 v y
    have n1 := ((hR1 K K).1 u v hu1).2.2.1 y
    have ne : ArtinGalois.EL.loc u v y ≠ 0 := by intro h0; rw [h0, norm_zero] at n1; exact zero_ne_one n1
    exact (mul_left_cancel₀ ne (by rw [mul_one]; exact e : ArtinGalois.EL.loc u v y * 1 = _)).symm
  have hC := (hM.compOne a ε r hL K u c hu1 hc).1 v g 1
  rw [one_mul] at hC
  have hl := hloc (a (lf v) g)
  unfold ArtinGalois.EL.loc at hl
  rw [hC] at hl
  have hne : u.φ 1 ≠ 0 := by intro h0; rw [h0, div_zero] at hl; exact zero_ne_one hl
  rw [mul_div_assoc, div_self hne, mul_one] at hl
  obtain ⟨hn, -⟩ := hc
  unfold WD.tr
  rw [← det_eq_trace (hn.symm.trans hu1)]
  exact hl

theorem hasDat_form (hM : Main) (hO : Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (hf : Sph f.φ) (c : Fam F) (hc : OfForm r f c) :
    HasDat c (cuspFormDatum f) := by
  have hS : OfSum r (single f) c := ((hO.1 a ε r hL F F).2.2.2.2.2 f c).2 hc
  have := ((hM.comp a ε r hL F (single f) (fun _ => hf)).2 c hS).2.1
  convert this using 1
  funext v m
  simp only [isobaricSumDatum, single]
  show cuspFormDatum f v m = ∑ _i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum f v m
  simp

end ArtinGaloisProofs.e_l2c
