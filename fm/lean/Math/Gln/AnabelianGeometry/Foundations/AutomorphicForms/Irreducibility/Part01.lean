import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.EigenformProjection
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding

theorem howeVectorEigenformProperty_of_lemmas : FiniteCuspDataOfLevel → CuspFormOrthogonalUnlessDual → Howe → DoubleCosetMass.MassLevelChange → DoubleCosetMass.M0 → G0 → G1 → CuspFormsFiniteSupport → Lo.ZMu → HoweVectorEigenformProperty := by
  intro cl ot hw lv m0 g0 g1 fs zm ka K Om _ _ _ _ gen K0 om ψ k fr sq pi S A m N e φ φ' hsq hpi hK hm
    ⟨N₁, c1, ⟨x, ax, nx⟩, e1⟩ E2 w1 w2 ⟨he, au, pe⟩ h0
  have := fr.1
  have := fr.2.2.1
  have := FunctionFieldLFunctionRoots.infPl_holds ka K fr.2.1
  obtain ⟨V₀⟩ : Nonempty (P ka K) := inferInstance
  have lf := (g1 ka K Om gen K0 om ψ k fr).1
  have dV : 1 ≤ V₀.deg := by
    obtain ⟨a, ψ', b, -⟩ := lf V₀ _ (hpi V₀)
    have := b.1
    exact Nat.pos_of_ne_zero fun e => (Finite.one_lt_card (α := Lo.κ V₀.1)).ne' (by rw [a, e, pow_zero])
  obtain ⟨M, hM, eM⟩ := c1.2.2.2.1
  have cz : ∀ n, (CentralElementAtPlace V₀ (pi V₀) n : Fam ka K (k + 1)) ∈ Subgroup.center _ := fun n => Subgroup.mem_center_iff.2 fun g => (centralElementAtPlace_mul_comm _ _ _ _).symm
  have ez : (CentralElementAtPlace V₀ (pi V₀) (e * M) : Fam ka K (k + 1)) = CentralElementAtPlace V₀ (pi V₀) e ^ M := by
    rw [CentralElementAtPlace, CentralElementAtPlace, zpow_mul, zpow_natCast, map_pow, Pi.mulSingle_pow]
  have az := isAdelicFamily_centralElementAtPlace (k := k + 1) V₀ (pi V₀)
  have dz : IsDeg (CentralElementAtPlace V₀ (pi V₀) (e * M) : Fam ka K (k + 1)) ((M * (k + 1) * V₀.deg * e : ℕ) : ℤ) := by
    convert isDeg_centralElementAtPlace (k := k + 1) V₀ _ (hpi V₀) (e * M) using 1
    push_cast; ring
  have zf : ∀ g, IsAdelicFamily g → φ (CentralElementAtPlace V₀ (pi V₀) (e * M) * g) = φ g := fun g hg => ez ▸ eM g _ hg (az _) (cz _)
  have hE : 1 ≤ M * (k + 1) * V₀.deg * e := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM k.succ_pos) dV) he
  obtain ⟨D, hD⟩ : ∃ D : B.HDiv ka K, ∀ V, D V = if V ∈ S then (m : ℤ) else 0 :=
    ⟨Finsupp.onFinset S _ fun V h => (ite_ne_right_iff.1 h).1, fun _ => rfl⟩
  have D0 : 0 ≤ D := fun V => by rw [hD]; split_ifs <;> simp
  have L0 : ∀ V : P ka K, V.1 ∉ sS S → (D + N₁) V = 0 := fun V hV => by
    rw [Finsupp.add_apply, hD, if_neg (mt val_mem_sS_iff_mem.2 hV), (e1 V hV).1, add_zero]
  have c0 := isC0_of_isFiniteOrderCuspForm c1
  have c0' : IsCuspFormWithoutCentralCharacter (D + N₁) φ := add_comm D N₁ ▸ cuspForm_level_add c0 D0
  obtain ⟨n, f, f', A', E, -, du, sp, pr⟩ := cl ka K Om gen K0 om ψ k fr sq _ _ _ hsq c0'.1 hE (az _) (cz _) dz
  obtain ⟨c, hc⟩ := sp φ c0' zf
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc x ax).symm.trans_ne nx)
  obtain ⟨-, cf, zi, ei⟩ := pr i
  have nz : ∑ d ∈ Finset.range (M * (k + 1) * V₀.deg * e), DegreeClassIntegral (D + N₁) d (φ * f' i) ≠ 0 := by
    simp only [degreeClassIntegral_linear_combination fs fr (isC0_of_isFiniteOrderCuspForm cf) f c hc]
    rw [Finset.sum_comm]
    simpa [← Finset.mul_sum, du] using left_ne_zero_of_mul hi
  have au' := isLeftRightInvariantOfLevel_mul (isC0_au_top c0') (au_top_of_isFiniteOrderCuspForm cf)
  obtain ⟨F, cF, r, it, eF⟩ := exists_eigenform_projection g0 fs lv fr D0 c0 cf ax nx fun y hy => (ad_and_exists_translate_eq_mul c0 S y
    (fun V hV => (e1 V (mt val_mem_sS_iff_mem.1 hV)).1 ▸ cong_zero_of_mem_Kx (hy V).1)
    fun V hV => ⟨_, fun g hg => w1 V hV g hg _ (by simpa [hD, hV] using hy V)⟩).2
  simp only [← (it _).2] at nz
  have sc : ∀ c : Om, (∀ g, IsAdelicFamily g → F g = c * φ' g) → False := fun c hc => by
    have a2 : IsLeftRightInvariantOfLevel ⊤ N (φ * F) := ⟨au.1, fun g hg γ hγ y hy => by
      have := au.2 g hg γ hγ y hy
      rw [Pi.mul_apply, Pi.mul_apply] at this ⊢
      rw [hc g hg, hc _ (adelic_mul (adelic_mul ((g0 ka K Om gen K0 om ψ _ fr).2.1 γ).1 hg) (ad_of_forall_mem_Kx fun V => (hy V).1)), mul_left_comm, this, mul_left_comm]⟩
    obtain ⟨a, ha, e1⟩ := exists_itg_add_level_eq_mul g0 fs fr lv c0 (it 0).1 au.1
    obtain ⟨b, -, e2⟩ := exists_itg_add_level_eq_mul g0 fs fr lv c0 a2 D0
    have e3 : ∀ d, DegreeClassIntegral N d (φ * F) = c * DegreeClassIntegral N d (φ * φ') := fun d => by
      rw [DegreeClassIntegral, DegreeClassIntegral, mul_finsum]
      refine finsum_congr fun x => ?_
      simp only [finsum_eq_if, mul_ite, mul_zero]
      exact if_ctx_congr Iff.rfl (fun h => by rw [Pi.mul_apply, Pi.mul_apply, hc _ h.1]; ring) fun _ => rfl
    refine mul_ne_zero ha nz ?_
    rw [Finset.mul_sum]
    simp only [← e1, add_comm D N, e2, e3, ← Finset.mul_sum]
    rw [sum_range_mul_of_periodic₂ (fun d => DegreeClassIntegral N d (φ * φ')) e pe, h0]; simp
  have fr' : IsGlobalCharacterFrame ka K Om gen K0 om ψ⁻¹ := ⟨fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, fr.2.2.2.2.1, inv_ne_one.2 fr.2.2.2.2.2⟩
  refine ((hw ka K Om gen K0 om ψ⁻¹ k fr' sq pi S A.inv hsq hpi hK).1 m hm φ' F E2 ⟨_, cF, ?_, fun V hV => ⟨L0 V hV, ?_⟩⟩ w2 ?_).elim sc
  · by_contra! H
    exact sc 0 fun g hg => by rw [H g hg, zero_mul]
  · have q := (ei V (L0 V hV)).2.1
    have := ot ka K Om gen K0 om ψ _ fr sq _ _ φ (f' i) V _ _ hsq c0' (au_top_of_isFiniteOrderCuspForm cf) (L0 V hV) (e1 V hV).2 q
      ⟨hE, au', itg_add_deg_of_central_invariant g0 fs fr m0 c0 au' (az _) (cz _) dz fun g hg => congrArg₂ (· * ·) (zf g hg) (zi g hg).2⟩ (by simpa only [(it _).2] using nz)
    refine eF sq V _ (L0 V hV) (by rw [this] at q; exact q) fun t ht n => ?_
    obtain ⟨-, ψ', lo, -⟩ := lf V t ht
    exact (finite_cosets_length_and_inv_length zm lo n).1
  · intro V hV g hg y hy
    rw [← r _ _ ((kn_placeInclusionGL_iff_cong y).2 (by simpa [hD, hV] using hy)) (fun g hg => w1 V hV g hg y hy) g hg, ← mul_assoc, AddChar.inv_apply, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
    rfl
end PadicSections.G.FunctionFieldLanglands.B2
