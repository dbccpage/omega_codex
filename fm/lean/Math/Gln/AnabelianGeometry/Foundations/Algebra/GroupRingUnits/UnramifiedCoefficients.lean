import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.ContinuousCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.AugmentationDecomposition
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.AugmentationDecomposition PadicSections.G.ContinuousCharacters
namespace PadicSections.G.UnramifiedCoefficients
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
theorem small (De : Subgroup G) {U : Set De} (hU : IsOpen U) (h1 : 1 ∈ U) : ∃ N : OpenNormalSubgroup G, ∀ d : De, d.1 ∈ N → d ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV h1
  exact ⟨N, fun d hd => hN hd⟩
theorem fac {De : Subgroup G} {F : G} (h : Fre l De F) : ∃ (r : ℕ) (π : FreeGroup (Fin r) →* G), (∀ w, π w ∈ De) ∧
    (∀ N : OpenNormalSubgroup G, ∀ d ∈ De, ∃ w, (π w)⁻¹ * d ∈ N) ∧
    (∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ κ : FreeGroup (Fin r) →* P, ∃ N : OpenNormalSubgroup G, ∀ w, π w ∈ N → κ w = 1) ∧
    ∃ e₀ : ℕ, ∀ e ≥ e₀, ∃ χ : Fin r → FreeGroup (Fin r) →* Multiplicative ℤ_[l], ∀ c : ℕ, ∃ N : OpenNormalSubgroup G, ∀ k j w,
      (π w)⁻¹ * (F * π (FreeGroup.of j) * F⁻¹) ∈ N →
      (l : ℤ_[l]) ^ c ∣ (χ k w).toAdd - (χ k (FreeGroup.of j)).toAdd - if j = k then (l : ℤ_[l]) ^ e else 0 := by
  obtain ⟨hn, -, -, hp, ⟨r, x, hx⟩, hχ⟩ := h
  let p : FreeGroup (Fin r) →* De := FreeGroup.lift x
  have px : ∀ j, p (FreeGroup.of j) = x j := fun j => by simp [p]
  refine ⟨r, De.subtype.comp p, fun w => (p w).2, fun N d hd => ?_, fun P _ _ hP κ => ?_, ?_⟩
  · let q := (QuotientGroup.mk' N.toSubgroup).subgroupMap De
    have : Finite (G ⧸ N.toSubgroup) := inferInstance
    obtain ⟨f, ⟨f1, f2⟩, -⟩ := hx (q.comp p).range ((hp N).to_subgroup _) fun i => ⟨q (x i), FreeGroup.of i, by simp [px]⟩
    have e := (hx _ (hp N) fun i => q (x i)).unique (y₁ := q) (y₂ := (q.comp p).range.subtype.comp f)
      ⟨Subgroup.isOpen_mono (H₁ := N.toSubgroup.comap De.subtype) (fun g hg => Subtype.ext ((QuotientGroup.eq_one_iff _).2 hg))
        (N.isOpen.preimage continuous_subtype_val), fun i => rfl⟩
      ⟨Subgroup.isOpen_mono (fun g hg => by rw [MonoidHom.mem_ker] at *; simp [hg]) f1, fun i => by simp [f2]⟩
    obtain ⟨w, hw⟩ := (f ⟨d, hd⟩).2
    have e2 : q (p w) = q ⟨d, hd⟩ := hw.trans (DFunLike.congr_fun e (⟨d, hd⟩ : De)).symm
    exact ⟨w, QuotientGroup.eq.1 (congrArg Subtype.val e2)⟩
  · obtain ⟨f, ⟨f1, f2⟩, -⟩ := hx P hP fun i => κ (FreeGroup.of i)
    obtain ⟨N, hN⟩ := small De f1 (one_mem _)
    have e : κ = f.comp p := by ext i; simp [px, f2]
    exact ⟨N, fun w hw => by rw [e]; exact hN _ hw⟩
  · let c : De →* De := (MulAut.conjNormal F).toMonoidHom
    have cv : ∀ d, (c d).1 = F * d.1 * F⁻¹ := fun d => MulAut.conjNormal_apply F d
    have cc : Continuous c := continuous_induced_rng.2 (by
      have : Subtype.val ∘ c = fun d : De => F * d.1 * F⁻¹ := funext cv
      rw [this]; fun_prop)
    obtain ⟨e₀, he⟩ := chi_fix (l := l) hx c cc fun χ h1 h2 => hχ χ h1 fun g g' e => by
      rw [show g' = c g from Subtype.ext (e.trans (cv g).symm)]; exact DFunLike.congr_fun h2 g
    choose χ χ1 χ2 using he
    refine ⟨e₀, fun e he => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
    refine ⟨fun k => ((χ k).comp p) ^ l ^ d, fun n => ?_⟩
    obtain ⟨N, hN⟩ := small De (isOpen_iInter_of_finite fun k => open_red (χ1 k) n) (Set.mem_iInter.2 fun k => one_mem _)
    refine ⟨N, fun k j w hw => ?_⟩
    have h1 := Set.mem_iInter.1 (hN ((p w)⁻¹ * c (x j)) (by rw [← px]; exact hw)) k
    have h2 : (χ k ((p w)⁻¹ * c (x j))).toAdd ∈ RingHom.ker (PadicInt.toZModPow (p := l) n) := h1
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, map_mul, map_inv, toAdd_mul, toAdd_inv] at h2
    have h3 := χ2 k j
    convert (h2.mul_left ((l : ℤ_[l]) ^ d)).neg_right using 1
    simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, toAdd_pow, px, nsmul_eq_mul, Nat.cast_pow]
    split_ifs at h3 ⊢ <;> linear_combination (l : ℤ_[l]) ^ d * h3
omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem gen {De : Subgroup G} {F : G} (h : Fre l De F) (H : Subgroup G) (hH : IsOpen (H : Set G)) (h1 : De ≤ H) (h2 : F ∈ H) : H = ⊤ := by
  have h3 : De ⊔ Subgroup.zpowers F ≤ H := sup_le h1 (by simpa using h2)
  have h4 := (h.2.2.1.mono h3).closure_eq
  rw [(H.isClosed_of_isOpen hH).closure_eq] at h4
  exact Subgroup.coe_eq_univ.1 h4
theorem sep {O K A : Type} [CommRing O] [Field K] [IsAlgClosed K] [CharZero K] [Algebra O K] [CommGroup A] [Finite A]
    (hi : Function.Injective (algebraMap O K)) (d : MonoidAlgebra O A) (h : ∀ χ : A →* Kˣ, monoidAlgebraLiftUnits O χ d = 0) : d = 0 := by
  have := Fintype.ofFinite A
  have : NeZero ((Monoid.exponent A : ℕ) : K) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  have : Finite (A →* Kˣ) := inferInstance
  have := Fintype.ofFinite (A →* Kˣ)
  have h1 : ∀ a : A, a ≠ 1 → ∑ χ : A →* Kˣ, (χ a : K) = 0 := by
    intro a ha
    obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A K ha
    refine sum_hom_units_eq_zero ((Units.coeHom K).comp (MonoidHom.eval a)) fun e => hψ ?_
    exact Units.ext (DFunLike.congr_fun e ψ)
  ext a
  apply hi
  have h2 : ∑ χ : A →* Kˣ, monoidAlgebraLiftUnits O χ d * (χ a⁻¹ : K) = 0 := by simp [h]
  have h3 : ∀ χ : A →* Kˣ, monoidAlgebraLiftUnits O χ d * (χ a⁻¹ : K) = ∑ b, d.coeff b • (χ (b * a⁻¹) : K) := by
    intro χ
    rw [← mp_eq, mp, Finsupp.sum_fintype _ _ (by simp), Finset.sum_mul]
    simp only [map_mul, Units.val_mul, smul_mul_assoc]
  simp only [h3] at h2
  rw [Finset.sum_comm, Finset.sum_eq_single a (fun b _ hb => by
    rw [← Finset.smul_sum, h1 _ (by rwa [Ne, mul_inv_eq_one]), smul_zero]) (by simp)] at h2
  simpa [Algebra.smul_def] using h2
theorem inj {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O} (h : IsUnramifiedWithFrobenius l O si) [Algebra O (PadicAlgCl l)]
    [IsScalarTower ℤ_[l] O (PadicAlgCl l)] : Function.Injective (algebraMap O (PadicAlgCl l)) := by
  obtain ⟨_, _, _, _⟩ := h
  rw [RingHom.injective_iff_ker_eq_bot]
  apply CompatibilityTheory.Ideal.eq_bot_of_comap_eq_bot (R := ℤ_[l])
  rw [RingHom.comap_ker, ← IsScalarTower.algebraMap_eq, ← RingHom.injective_iff_ker_eq_bot]
  rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l]]
  exact (algebraMap ℚ_[l] (PadicAlgCl l)).injective.comp Subtype.val_injective
end PadicSections.G.UnramifiedCoefficients
