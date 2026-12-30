import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
set_option autoImplicit false
open scoped Pointwise
open NumberField
noncomputable section
namespace ArtinAllFieldsLemmas.HeckeSchwartzConv

variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem gl_ext {g g' : ArithmeticGroupCohomology.GLa E N} (h : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => congrArg (fun x => x.val i j) (h w))

theorem exists_idem (p : ℕ) : ∃ e : AutomorphicRepresentationsGL.FiniteAdeles₄ E, ∀ w : AdelicSymplecticBasics.Pl E,
    ((p : 𝓞 E) ∈ w.asIdeal → AutomorphicRepresentationsGL.ev w e = 1) ∧ ((p : 𝓞 E) ∉ w.asIdeal → AutomorphicRepresentationsGL.ev w e = 0) := by
  classical
  refine ⟨⟨fun w => if (p : 𝓞 E) ∈ w.asIdeal then 1 else 0, Filter.Eventually.of_forall fun w => ?_⟩,
    fun w => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
  dsimp only
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem exists_pPart (p : ℕ) (g : ArithmeticGroupCohomology.GLa E N) : ∃ q : ArithmeticGroupCohomology.GLa E N, ∀ w : AdelicSymplecticBasics.Pl E,
    ((p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w q = ArithmeticGroupCohomology.localComponentGL w g) ∧ ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w q = 1) := by
  obtain ⟨e, he⟩ := exists_idem (E := E) p
  let f : ArithmeticGroupCohomology.GLa E N → Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fun a => e • a.val + (1 - e) • 1
  have hf : ∀ a w, ((p : 𝓞 E) ∈ w.asIdeal → (f a).map (AutomorphicRepresentationsGL.ev w) = (ArithmeticGroupCohomology.localComponentGL w a).val) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → (f a).map (AutomorphicRepresentationsGL.ev w) = 1) := fun a w => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> ext i j
    · simp [f, (he w).1 h, ArithmeticGroupCohomology.localComponentGL, Matrix.GeneralLinearGroup.map]
    · simp [f, (he w).2 h, Matrix.one_apply]
      split_ifs <;> simp_all
  have hm : ∀ a b : ArithmeticGroupCohomology.GLa E N, a * b = 1 → f a * f b = 1 := fun a b hab => by
    refine Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => ?_
    have key : (f a * f b).map (AutomorphicRepresentationsGL.ev w) = (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev w) := by
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      by_cases h : (p : 𝓞 E) ∈ w.asIdeal
      · rw [(hf a w).1 h, (hf b w).1 h, ← Units.val_mul, ← map_mul, hab, map_one, Units.val_one]
      · rw [(hf a w).2 h, (hf b w).2 h, one_mul]
    exact congrFun (congrFun key i) j
  exact ⟨⟨f g, f g⁻¹, hm g g⁻¹ (mul_inv_cancel g), hm g⁻¹ g (inv_mul_cancel g)⟩,
    fun w => ⟨fun h => Units.ext ((hf g w).1 h), fun h => Units.ext ((hf g w).2 h)⟩⟩

theorem transl_apply {S G M : Type} [CommRing S] [Group G] [AddCommGroup M] [Module S M]
    (x : MonoidAlgebra S G) (f : G → M) (y : G) :
    ArithmeticGroupCohomology.transl M x f y = ∑ h ∈ x.coeff.support, x.coeff h • f (y * h) := by
  rw [ArithmeticGroupCohomology.transl, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
  rfl

theorem transl_mem_schwartz {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (Np T₁ : Subgroup G) (Jt : Subgroup G) (lam : T₁ →* Rˣ)
    (hJt : ∀ k ∈ Jt, ∃ hk : k ∈ T₁, lam ⟨k, hk⟩ = 1) (x : MonoidAlgebra R G)
    (hN : ∀ h ∈ x.coeff.support, ∀ n ∈ Np, n * h = h * n)
    (hT : ∀ τ : T₁, ∃ a : T₁, ∃ k ∈ Jt, (τ : G) = (a : G) * k ∧ ∀ h ∈ x.coeff.support, (a : G) * h = h * (a : G))
    (hx : x ∈ (ArithmeticGroupCohomology.Level.triv R Jt).hecke) (φ : G → M) (hφ : φ ∈ ArtinAllFieldsProofs.P3_11.SchwartzModule.sub M Np T₁ lam) :
    ArithmeticGroupCohomology.transl M x φ ∈ ArtinAllFieldsProofs.P3_11.SchwartzModule.sub M Np T₁ lam := by
  classical
  obtain ⟨h1, h2, h3, C, hC, hCf⟩ := hφ
  have hinv : φ ∈ (ArithmeticGroupCohomology.Level.triv R Jt).sub M := by
    intro k g
    obtain ⟨hk, hl⟩ := hJt k.1 k.2
    refine (h2 g ⟨k.1, hk⟩).trans ?_
    rw [hl]
    rfl
  have hψ : ∀ k ∈ Jt, ∀ g, ArithmeticGroupCohomology.transl M x φ (g * k) = ArithmeticGroupCohomology.transl M x φ g := fun k hk g =>
    ((ArithmeticGroupCohomology.Level.triv R Jt).transl_mem hx hinv ⟨k, hk⟩ g).trans (one_smul R _)
  refine ⟨fun g n hn => ?_, fun g τ => ?_, ?_, ⋃ h ∈ x.coeff.support, (fun c => c * h⁻¹) '' C,
    x.coeff.support.isCompact_biUnion fun h _ => hC.image (continuous_id.mul continuous_const), fun g hg => ?_⟩
  · rw [transl_apply, transl_apply]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [mul_assoc, hN h hh n hn, ← mul_assoc, h1 _ n hn]
  · obtain ⟨a, k, hk, hτ, ha⟩ := hT τ
    obtain ⟨hk', hl⟩ := hJt k hk
    have hlam : lam τ = lam a := by
      rw [show τ = a * ⟨k, hk'⟩ from Subtype.ext hτ, map_mul, hl, mul_one]
    rw [hτ, ← mul_assoc, hψ k hk, hlam, transl_apply, transl_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [mul_assoc, ha h hh, ← mul_assoc, h2, smul_comm]
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hev : ∀ h ∈ x.coeff.support, ∀ᶠ y in nhds g, φ (y * h) = φ (g * h) := fun h _ =>
      (IsLocallyConstant.iff_eventually_eq _).1 (h3.comp_continuous (continuous_id.mul continuous_const)) g
    filter_upwards [(Filter.eventually_all_finset _).2 hev] with y hy
    rw [transl_apply, transl_apply]
    exact Finset.sum_congr rfl fun h hh => by rw [hy h hh]
  · rw [transl_apply] at hg
    obtain ⟨h, hh, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨c, hc, n, hn, e⟩ := Set.mem_mul.1 (hCf (g * h) fun h0 => hne (by rw [h0, smul_zero]))
    refine Set.mem_mul.2 ⟨c * h⁻¹, Set.mem_biUnion hh (Set.mem_image_of_mem _ hc), n, hn, ?_⟩
    have hc1 : n * h⁻¹ = h⁻¹ * n := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hN h hh n hn, inv_mul_cancel_left]
    rw [mul_assoc, ← hc1, ← mul_assoc, e, mul_inv_cancel_right]

end ArtinAllFieldsLemmas.HeckeSchwartzConv

open ArtinAllFieldsLemmas.HeckeSchwartzConv in
theorem ArtinAllFieldsProofs.P3_11.heckePreservesSchwartz_holds : ArtinAllFieldsProofs.P3_11.HeckePreservesSchwartz := by
  unfold ArtinAllFieldsProofs.P3_11.HeckePreservesSchwartz
  intro E _ N _ p b _ _ Kt _ Np T₁ J Jt t hNp hT₁ _ hJt _ O _ lam hlam x hxp hx M _ _ φ hφ
  have comm : ∀ h ∈ x.coeff.support, ∀ g : ArithmeticGroupCohomology.GLa E N,
      (∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = 1) → g * h = h * g := fun h hh g hg =>
    gl_ext fun w => by
      rw [map_mul, map_mul]
      by_cases hw : (p : 𝓞 E) ∈ w.asIdeal
      · rw [hxp h hh w hw, one_mul, mul_one]
      · rw [hg w hw, one_mul, mul_one]
  have hJT : ∀ k ∈ Jt, k ∈ T₁ := fun k hk => (hT₁ k).2 fun w =>
    ⟨fun hw => by
      rw [((hJt k).1 hk w).1 hw]
      exact ⟨by simp [Matrix.isDiag_one], fun j => ⟨0, zero_mem _, by simp⟩⟩,
      ((hJt k).1 hk w).2⟩
  refine transl_mem_schwartz Np T₁ Jt lam (fun k hk => ⟨hJT k hk, hlam ⟨k, hJT k hk⟩ hk⟩) x
    (fun h hh n hn => comm h hh n fun w hw => ((hNp n).1 hn w).2 hw) (fun τ => ?_) hx φ hφ
  obtain ⟨q, hq⟩ := exists_pPart p (τ : ArithmeticGroupCohomology.GLa E N)
  have hq1 : q ∈ T₁ := (hT₁ q).2 fun w => by
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · rw [(hq w).1 hw]; exact ((hT₁ _).1 τ.2 w).1 hw
    · rw [(hq w).2 hw]; exact one_mem _
  refine ⟨⟨q, hq1⟩, q⁻¹ * τ, (hJt _).2 fun w => ⟨fun hw => ?_, fun hw => ?_⟩, (mul_inv_cancel_left _ _).symm,
    fun h hh => comm h hh q fun w hw => (hq w).2 hw⟩
  · rw [map_mul, map_inv, (hq w).1 hw, inv_mul_cancel]
  · rw [map_mul, map_inv, (hq w).2 hw, inv_one, one_mul]
    exact ((hT₁ _).1 τ.2 w).2 hw
