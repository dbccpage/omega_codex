import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.TwistedArtinianGluing
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.DerivationOfTwistedLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.ArtinianReduction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.DerivationOfLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

theorem twisted_of_artinian'' (S : D.K.Lev) (lam : 𝒰 O D.K n)
    (H : ∀ (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C)
      [IsLocalHom g], N * N = ⊥ → (∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) → (∀ r ∈ sols O n S, g r ∈ N) →
      (∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0) →
      ∃ P : Sol D.K n (TwistedSquareZeroRing N (g lam)), IsSol S P ∧ (∀ a, P.co (.loc a) = ιT N (g lam) (g (Ser.X O (SCo.loc a)))) ∧
        ∀ a, P.co a - ιT N (g lam) (g (Ser.X O a)) ∈ twKer N (g lam))
    (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g]
    (hN : N * N = ⊥) (h𝔶 : ∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) (hI : ∀ r ∈ sols O n S, g r ∈ N)
    (hl : ∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0) :
    ∃ P : Sol D.K n (TwistedSquareZeroRing N (g lam)), IsSol S P ∧ (∀ a, P.co (.loc a) = ιT N (g lam) (g (Ser.X O (SCo.loc a)))) ∧
      ∀ a, P.co a - ιT N (g lam) (g (Ser.X O a)) ∈ twKer N (g lam) := by
  classical
  have hNtop : N ≠ ⊤ := by
    intro h
    have h1 : (1 : C) ∈ N * N := by rw [h, Ideal.top_mul]; exact Submodule.mem_top
    rw [hN, Ideal.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨ι, hι, u, hu, hgen⟩ := ArtinAllFieldsProofs.DerivationArtinianLimit.exists_gens (O := O) D.K n S
  have hlev : ∀ k : ℕ, ∃ δ : 𝒰 O D.K n →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1),
      ArtinAllFieldsProofs.DerivationArtinianLimit.GoodAt C g N (Set.range (toLoc O D.K n)) (sols O n S) (g lam) k δ := by
    intro k
    have := ArtinAllFieldsProofs.DerivationArtinianLimit.isCompleteNoetherianLocal_quotient_pow C k
    have := ArtinAllFieldsProofs.DerivationArtinianLimit.artinian_quot C k
    have := ArtinAllFieldsProofs.DerivationArtinianLimit.isLocalHom_quot_comp C g k
    have hNk : N.map (Ideal.Quotient.mk (maximalIdeal C ^ (k + 1))) *
        N.map (Ideal.Quotient.mk (maximalIdeal C ^ (k + 1))) = ⊥ := by
      rw [← Ideal.map_mul, hN, Ideal.map_bot]
    have h𝔶k : ∀ y ∈ 𝔶, ∀ z ∈ N.map (Ideal.Quotient.mk (maximalIdeal C ^ (k + 1))),
        (Ideal.Quotient.mkₐ O (maximalIdeal C ^ (k + 1))).comp g y * z = 0 := by
      intro y hy z hz
      obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_mul, h𝔶 y hy w hw, map_zero]
    have hIk : ∀ r ∈ sols O n S, (Ideal.Quotient.mkₐ O (maximalIdeal C ^ (k + 1))).comp g r ∈
        N.map (Ideal.Quotient.mk (maximalIdeal C ^ (k + 1))) := fun r hr => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.mem_map_of_mem _ (hI r hr)
    have hlk : ∀ c ∈ locs O D.K n,
        (Ideal.Quotient.mkₐ O (maximalIdeal C ^ (k + 1))).comp g (toLoc O D.K n c) = 0 :=
      fun c hc => by rw [AlgHom.comp_apply, hl c hc, map_zero]
    obtain ⟨P, hP, hLocalizationImageSubalgebra, hPker⟩ := H (C ⧸ maximalIdeal C ^ (k + 1)) (N.map (Ideal.Quotient.mk _))
      ((Ideal.Quotient.mkₐ O (maximalIdeal C ^ (k + 1))).comp g) hNk h𝔶k hIk hlk
    obtain ⟨δ, h1, h2, h3, h4⟩ := delta_of_twisted' S lam (C ⧸ maximalIdeal C ^ (k + 1)) (N.map (Ideal.Quotient.mk _))
      ((Ideal.Quotient.mkₐ O (maximalIdeal C ^ (k + 1))).comp g) hNk h𝔶k hIk hlk P hP hLocalizationImageSubalgebra hPker
    refine ⟨δ, h1, h2, ?_, fun r hr => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact h3 a
    · rw [h4 r hr]
      simp
  obtain ⟨δ, hδ1, hδ2, hδ3, hδ4⟩ := ArtinAllFieldsProofs.DerivationArtinianLimit.exists_good_of_quot u (fun i => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (hu i))) (isUnit_of_map_unit g _ h)) hgen hlev hNtop
  have hδ0 : δ 1 = 0 := by
    have := hδ1 1 1
    simp only [mul_one, map_one, one_mul] at this
    linear_combination -this
  have hδO : ∀ o, δ (algebraMap O _ o) = 0 := fun o => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hδ0, smul_zero]
  let ψ : 𝒰 O D.K n →+* sqz N :=
    { toFun := fun u => ⟨TrivSqZeroExt.inl (g u) - TrivSqZeroExt.inr (δ u), by
        show (TrivSqZeroExt.inl (g u) - TrivSqZeroExt.inr (δ u) : DualNumber C).snd ∈ N
        simpa using N.neg_mem (hδ2 u)⟩
      map_one' := by
        apply Subtype.ext
        ext <;> simp [hδ0]
      map_mul' := fun a b => by
        apply Subtype.ext
        ext
        · simp
        · simp [hδ1]
          ring
      map_zero' := by
        apply Subtype.ext
        ext <;> simp
      map_add' := fun a b => by
        apply Subtype.ext
        ext <;> simp <;> ring }
  have hψ : ∀ z, ((ψ z : sqz N) : DualNumber C) = TrivSqZeroExt.inl (g z) - TrivSqZeroExt.inr (δ z) := fun z => rfl
  let φ : 𝒰 O D.K n →ₐ[O] TwistedSquareZeroRing N (g lam) :=
    { (Ideal.Quotient.mk (twist N (g lam))).comp ψ with
      commutes' := fun o => by
        show Ideal.Quotient.mk (twist N (g lam)) (ψ (algebraMap O _ o)) = ιT N (g lam) (algebraMap O C o)
        unfold ιT
        rw [RingHom.comp_apply]
        congr 1
        apply Subtype.ext
        rw [hψ]
        ext <;> simp [hδO] <;> rfl }
  have hφ : ∀ z, φ z = Ideal.Quotient.mk (twist N (g lam)) (ψ z) := fun z => rfl
  have hπ0 : ∀ a ∈ twist N (g lam),
      ((Ideal.Quotient.mk N).comp ((TrivSqZeroExt.fstHom C C C).toRingHom.comp (sqz N).val.toRingHom)) a = 0 := by
    intro a ha
    refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ ha
    rintro x ⟨m, hm, hx⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp [hx, Ideal.Quotient.eq_zero_iff_mem.2 hm]
  let π : TwistedSquareZeroRing N (g lam) →+* C ⧸ N := Ideal.Quotient.lift _ _ hπ0
  have hπ : ∀ x : sqz N, π (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk N (x : DualNumber C).fst := fun x =>
    Ideal.Quotient.lift_mk _ _ _
  have hCN := ArtinAllFieldsProofs.DerivationArtinianLimit.local_quot C hNtop
  have hCNm := ArtinAllFieldsProofs.DerivationArtinianLimit.localHom_mk C hNtop
  have hunit : ∀ x : sqz N, IsUnit (Ideal.Quotient.mk N (x : DualNumber C).fst) →
      IsUnit (Ideal.Quotient.mk (twist N (g lam)) x) := by
    intro x hx
    obtain ⟨v, hv⟩ := isUnit_of_map_unit (Ideal.Quotient.mk N) _ hx
    have hb : (x : DualNumber C).snd ∈ N := x.2
    let y : sqz N := ⟨TrivSqZeroExt.inl (↑v⁻¹ : C) - TrivSqZeroExt.inr (↑v⁻¹ * (x : DualNumber C).snd * ↑v⁻¹), by
      show (TrivSqZeroExt.inl (↑v⁻¹ : C) - TrivSqZeroExt.inr (↑v⁻¹ * (x : DualNumber C).snd * ↑v⁻¹) :
        DualNumber C).snd ∈ N
      simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_sub]
      exact N.neg_mem (N.mul_mem_right _ (N.mul_mem_left _ hb))⟩
    have hxy : x * y = 1 := by
      apply Subtype.ext
      ext
      · simp [y, ← hv]
      · simp [y, ← hv]
        linear_combination (-((x : DualNumber C).snd * ↑v⁻¹)) * Units.mul_inv v
    exact (show IsUnit x from ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩).map _
  have hntC : Nontrivial (C ⧸ N) := Ideal.Quotient.nontrivial_iff.2 hNtop
  have hntT : Nontrivial (TwistedSquareZeroRing N (g lam)) :=
    ⟨⟨(1 : TwistedSquareZeroRing N (g lam)), 0, fun h => (one_ne_zero : (1 : C ⧸ N) ≠ 0) (by simpa using congrArg π h)⟩⟩
  have hTloc : IsLocalRing (TwistedSquareZeroRing N (g lam)) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun t => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (Ideal.Quotient.mk N (x : DualNumber C).fst) with h | h
    · exact Or.inl (hunit x h)
    · right
      have := hunit (1 - x) (by simpa using h)
      simpa using this
  have hφloc : IsLocalHom φ := ⟨fun z hz => by
    have h1 : IsUnit (π (φ z)) := hz.map π
    rw [hφ, hπ, hψ] at h1
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, sub_zero] at h1
    exact isUnit_of_map_unit g _ (isUnit_of_map_unit (Ideal.Quotient.mk N) _ h1)⟩
  have hsol : IsSol S ((uS O D.K n).map φ) := by
    refine (Rep.problem_sol n S O).of_le φ ?_
    rw [← Rep.sols_def]
    intro r hr
    rw [RingHom.mem_ker, hφ, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.subset_span ⟨g r, hI r hr, ?_⟩
    rw [hψ, hδ4 r hr]
  have hX : ∀ a, toLoc O D.K n (Ser.X O a) = Ser.X O (SCo.loc a) := by
    intro a
    have := congrArg (fun P => Loc.co P a) (map_toLoc (O := O) (F := D.K) (n := n))
    simp only [Rep.loc_co_map, uL, Rep.loc_co_of] at this
    rw [this]
    exact Rep.sol_co_of (Ser.X O) (SCo.loc a)
  have hco : ∀ a, ((uS O D.K n).map φ).co a = φ (Ser.X O a) := fun a => by
    rw [Rep.sol_co_map]
    exact congrArg φ (Rep.sol_co_of _ a)
  refine ⟨(uS O D.K n).map φ, hsol, fun a => ?_, fun a => ?_⟩
  · rw [hco, hφ]
    unfold ιT
    rw [RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    rw [hψ, ← hX, hδ3 _ ⟨Ser.X O a, rfl⟩]
    ext <;> simp <;> rfl
  · rw [hco, hφ]
    unfold ιT twKer
    rw [RingHom.comp_apply, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    simp only [hψ, RingHom.comp_apply, Subalgebra.coe_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inl, map_sub,
      TrivSqZeroExt.fst_inr, sub_zero]
    exact sub_eq_zero.2 rfl

theorem exists_twisted_lift'' (h : IsBase A 𝔶) : ∀ᶠ S in far A, ∃ lam ∉ 𝔶,
    ∀ (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g],
      N * N = ⊥ → (∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) → (∀ r ∈ sols O n S, g r ∈ N) →
      (∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0) →
      ∃ P : Sol D.K n (TwistedSquareZeroRing N (g lam)), IsSol S P ∧ (∀ a, P.co (.loc a) = ιT N (g lam) (g (Ser.X O (SCo.loc a)))) ∧
        ∀ a, P.co a - ιT N (g lam) (g (Ser.X O a)) ∈ twKer N (g lam) := by
  filter_upwards [twisted_artinian_glue h] with S ⟨lam, hlam, H⟩
  exact ⟨lam, hlam, fun C _ _ _ N g _ => twisted_of_artinian'' S lam (fun C _ _ _ _ N g _ => H C N g) C N g⟩

theorem lift_core'' (h : IsBase A 𝔶) : ∀ᶠ S in far A, ∃ lam ∉ 𝔶,
    ∀ (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g],
      N * N = ⊥ → (∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) → (∀ r ∈ sols O n S, g r ∈ N) →
      (∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0) →
      ∃ δ : 𝒰 O D.K n →ₗ[O] C, (∀ a b, δ (a * b) = g a * δ b + g b * δ a) ∧ (∀ u, δ u ∈ N) ∧
        (∀ a, δ (toLoc O D.K n a) = 0) ∧ ∀ r ∈ sols O n S, δ r = g lam * g r := by
  filter_upwards [exists_twisted_lift'' h] with S ⟨lam, hlam, H⟩
  refine ⟨lam, hlam, fun C _ _ _ N g _ hN h𝔶 hI hl => ?_⟩
  obtain ⟨P, hP, hloc, hker⟩ := H C N g hN h𝔶 hI hl
  exact delta_of_twisted' S lam C N g hN h𝔶 hI hl P hP hloc hker

theorem exists_der'' (h : IsBase A 𝔶) : ∀ᶠ S in far A, sols O n S ≤ 𝔶 ∧ ∃ lam ∉ 𝔶,
    ∃ d : Derivation O (𝒰 O D.K n) (sols O n S ⧸ ArtinAllFieldsProofs.SmoothOfDerivations.relFib (toLoc O D.K n).toRingHom (locs O D.K n) (sols O n S) 𝔶),
      (∀ a, d (toLoc O D.K n a) = 0) ∧ ∀ r : sols O n S, d r = lam • Submodule.Quotient.mk r := by
  obtain ⟨S₀, h₀⟩ := h.level
  filter_upwards [far_ge S₀.2, lift_core'' h] with S hS hL
  obtain ⟨lam, hlam, H⟩ := hL
  have hI : sols O n S ≤ 𝔶 := (sols_anti hS).trans (le_trans (le_sup_left.trans le_sup_left) h₀)
  exact ⟨hI, lam, hlam, der_of_lift SCo.loc (fun a b e => by cases e; rfl) (toLoc O D.K n) toLoc_X (locs O D.K n) (sols O n S) 𝔶 hI
    localIdeal_le_comap_solutionIdeal lam H⟩

end ArtinAllFieldsProofs.BasePointObstruction
