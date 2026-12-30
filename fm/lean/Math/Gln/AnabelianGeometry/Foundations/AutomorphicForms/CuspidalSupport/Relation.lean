import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.EigenvalueSplitting
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.NonzeroPairing
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.ConstantTermHecke
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {N : B.HDiv ka K}
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem exists_heckeConvolutionRelation (zm : Lo.ZMu) (g0 : G0) (g1 : G1) (f1 : F1) (c0 : C0) (fs : CuspFormsFiniteSupport) (b0 : B0) (zp : ConstantTermHeckeFormula) (cl : FiniteCuspDataOfLevel) (tw : CuspFormTwistsAndAdjoints) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
    {a b : ℕ} {sq : Om} {S : Finset (P ka K)} {φ : Fam ka K (a + 1 + b) → Om} {A : Sat ka K Om} (hsq : sq ^ 2 = Nat.card ka) (h : IsHeckeEigenOffSet sq S N φ A)
    (hm : ∀ j, 0 < j → j < a + 1 → ∀ g, IsAdelicFamily g → ct j φ g = 0) {g} (hg : IsAdelicFamily g) (h0 : ct (a + 1) φ g ≠ 0) {V₀ : P ka K} (hV : V₀ ∉ S) :
    ∃ (A₁ : Sat ka K Om) (G : ℤ → Fam ka K b → Om), Cusp (a + 1) sq (sS S) A₁ ∧ (∀ V, V ∉ S → 0 ∉ A₁ V ∧ (A₁ V).card = a + 1) ∧ (∃ d y, IsAdelicFamily y ∧ G d y ≠ 0) ∧
      HeckeConvolutionRelation S N (A₁.tw ((sq ^ 2) ^ b * sq ^ a)) (A.tw (sq ^ (a + 1 + b - 1))) G := by
  have := fr.2.2.1
  have hB := b0 ka K Om gen K0 om ψ (a + 1) fr b
  obtain ⟨u, x₀, y₀, w, au, ax, ay, hw, rfl⟩ := (hB 1 1 1 1).2.2.2.2 g hg
  have ab : ∀ x y, IsAdelicFamily x → IsAdelicFamily y → IsAdelicFamily (bd x y * w) := fun x y p q => adelic_mul ((hB x 1 y 1).2.1.2 ⟨p, q⟩) (ad_of_forall_mem_Kx fun V => (hw V).1)
  rw [mul_assoc, (((c0 ka K Om gen K0 om ψ _ fr N φ).2 _).2 _ u ⟨h.1.1, fun g x γ _ => h.1.2 g x γ trivial⟩ (ab _ _ ax ay) au).2.2] at h0
  obtain ⟨t₀, ht₀⟩ := exists_units_isUnif fr V₀
  have Z := fun V (hV : V ∉ S) t ht n x y p q => zp ka K Om gen K0 om ψ (a + 1) fr b N φ V t n x y w h.1 (h.2 V hV).1 ht p q hw
  have he : 1 ≤ (a + 1) * V₀.deg := Nat.mul_pos a.succ_pos (one_le_deg_place_of_frame g1 fr V₀)
  obtain ⟨n, f, f', A₁, E, -, o, s, hf⟩ := cl ka K Om gen K0 om ψ a fr sq N _ (CentralElementAtPlace V₀ t₀ 1) hsq h.1.1 he (isAdelicFamily_centralElementAtPlace _ _ _)
    (Subgroup.mem_center_iff.2 fun x => (centralElementAtPlace_mul_comm _ _ _ x).symm) (by simpa using isDeg_centralElementAtPlace (k := a + 1) V₀ t₀ ht₀ 1)
  have cf : ∀ {φ : Fam ka K (a + 1) → Om}, IsFiniteOrderCuspForm N φ → IsCuspFormWithoutCentralCharacter N φ := fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  obtain ⟨μ, i, d₀, nz⟩ := exists_degreeClassIntegral_pairing_ne_zero g0 fs fr ((Z V₀ hV t₀ ht₀ 0 x₀ y₀ ax ay).2.2.1 hm) ax h0 ht₀ he (fun i => cf (hf i).1) o s
  obtain ⟨hf, hf', -, hE⟩ := hf i
  have az := isAdelicFamily_centralElementAtPlace (k := a + 1) V₀ t₀ μ
  let Φ : Fam ka K b → Fam ka K (a + 1) → Om := fun y x => ct (a + 1) φ (bd (CentralElementAtPlace V₀ t₀ μ * x) y * w)
  have hΦ : ∀ y, IsAdelicFamily y → IsCuspFormWithoutCentralCharacter N (Φ y) := fun y q => cuspidal_translate_centralElementAtPlace g0 fr ((Z V₀ hV t₀ ht₀ 0 x₀ y ax q).2.2.1 hm) V₀ t₀ fun _ => μ
  have n0 : ∀ V, V ∉ S → 0 ∉ A₁ i V := fun V hV e => (hE V (h.2 V hV).1).2.2.1.isUnit.ne_zero (Multiset.prod_eq_zero e)
  refine ⟨A₁ i, fun d y => DegreeClassIntegral N d (Φ y * f' i), ⟨a.succ_pos, f i, N, hf, ?_, fun V hV => ?_⟩, fun V hV => ⟨n0 V hV, (hE V (h.2 V hV).1).1.1⟩,
    ⟨d₀, y₀, ay, nz⟩, fun d => ⟨h.1.1, fun y q γ _ x hx => ?_⟩, fun V hV t ht n d y q => ?_⟩
  · by_contra! c
    have := o i i
    rw [if_pos rfl, Finset.sum_eq_zero fun d _ => ?_] at this
    · exact zero_ne_one this
    · obtain ⟨F, w, p, r⟩ := exists_degreeClassIntegral_eq_sum fs fr N d (f' i)
      rw [r _ (cf hf)]
      exact Finset.sum_eq_zero fun y hy => by rw [c _ (p y hy).1, zero_mul]
  · have := (h.2 V fun e => hV ⟨V, e, rfl⟩).1
    exact ⟨this, (hE V this).1⟩
  · refine finsum_congr fun c => finsum_congr fun hc => ?_
    simp only [Pi.mul_apply (Φ _)]
    congr 2
    exact (Z V₀ hV t₀ ht₀ 0 _ y (adelic_mul az hc.1) q).2.1.2 y q γ trivial x hx
  · obtain ⟨hN, -, hA⟩ := h.2 V hV
    obtain ⟨F, w', p, r⟩ := exists_degreeClassIntegral_eq_sum fs fr N d (f' i)
    have T := fun m y q => ((tw ka K Om gen K0 om ψ _ fr sq N (f' i) (Φ y) V _ hsq (isC0_au_top (cf hf')) hN (hE V hN).2.1).2.2.1 t ht).2 m d (hΦ y q)
      (by simpa [Sat.inv] using n0 V hV)
    have ii : ((A₁ i).inv V).map (·⁻¹) = A₁ i V := by simp [Sat.inv]
    choose F₁ h₁ using exists_finset_zg_eq_sum zm g1 fr ht (a + 1)
    choose F₂ h₂ using exists_finset_zg_eq_sum zm g1 fr ht b
    have gc := (g0 ka K Om gen K0 om ψ (a + 1 + b) fr).2.1
    have key : ∀ x, IsAdelicFamily x → FunctionFieldLFunctionRoots.hC (A.tw (sq ^ (a + 1 + b - 1)) V) n * Φ y x = ∑ m ∈ Finset.range (n + 1), ∑ c ∈ F₂ (n - m),
        (sq ^ 2) ^ (b * V.deg * m) * IntegralCosetSum V t m (Φ (y * PlaceInclusionGL b V c.out)) x := fun x hx => by
      have e := ConstantExtensionBaseChange.sum_ct_eq_of_linear_relation c0 f1 fr {()} (fun _ => 1) (fun _ => IntegralCosetSum V t n φ) _ φ (fun _ => ⟨h.1.1, fun g p γ _ x q =>
        (hA.2 n t ht _ (adelic_mul (adelic_mul (gc γ).1 p) (ad_of_forall_mem_Kx fun V => (q V).1))).trans (by
          rw [h.1.2 g p γ trivial x q]; exact (hA.2 n t ht g p).symm)⟩) h.1
        (fun g p => by rw [Finset.sum_singleton, one_mul]; exact hA.2 n t ht g p) (a + 1) (ab _ _ (adelic_mul az hx) q)
      rw [Finset.sum_singleton, one_mul, (Z V hV t ht n _ y (adelic_mul az hx) q).2.2.2] at e
      rw [Sat.tw, hC_map_mul, ← pow_mul, ← pow_mul, ← mul_assoc (a + 1 + b - 1)]
      refine e.symm.trans (Finset.sum_congr rfl fun m _ => ?_)
      rw [← Finset.mul_sum, hsq]
      simp only [h₁, h₂, Φ, mul_assoc]
      rw [Finset.sum_comm]
    simp only []
    rw [r _ (hΦ y q), Finset.mul_sum, Finset.sum_congr (s₁ := F) rfl fun c hc => by rw [← mul_assoc, key _ (p c hc).1, Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_mul, h₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨T1, T2⟩ := T m _ (adelic_mul q (isAdelicFamily_placeInclusionGL (V := V) c.out))
    simp only [mul_assoc ((sq ^ 2) ^ _)]
    rw [← Finset.mul_sum, ← r _ T1, T2, ii, Sat.tw, hC_map_mul, Nat.add_sub_cancel]
    ring
end PadicSections.G.FunctionFieldLanglands.B2
