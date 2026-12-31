import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part03

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.LtL_D1_PtA ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf OnK Fx)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem norm_mul_pow_constant_on_disc {w : M.SpecialFibrePlace} (hG : M.Gd w) {a : F} (ha : a ∈ IntegralOverChart b (M.ch w)) (hU : IsUnif w.2 (M.red w.1 a)) {T : Finset F}
    (hT : ∀ Q, M.PlaceReducesTo₂ Q w ↔ ∀ x ∈ T, ∃ c : b.O, Val Q x c.1 ∧ b.r c = 0) {s : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} {n : ℕ} {f : F} (o : OnK s g)
    (iso : ∀ c, ‖b.j (g c)‖ = ‖b.j c‖) (fa : s.σ a = a) (fT : ∀ z ∈ T, s.σ z = z) (n0 : n ≠ 0) (sf : s.σ f = f) (kk : HasDivisibleDivisor₂ Ω n f) :
    ∃ (u : F) (ρ : ℝ), s.σ u = u ∧ ∀ P, M.PlaceReducesTo₂ P w → ∃ c ≠ 0, Val P (f * u ^ n) c ∧ ρ = ‖b.j c‖ := by
  obtain ⟨E, -, hf⟩ := kk
  have hu := PadicSections.V.Sec4RUnifB_unif Ω F M.ff.1
  have hc : ∀ P : HPlace Ω F, ∃ c, M.PlaceReducesTo₂ P w → Val P a c ∧ ‖b.j c‖ < 1 := fun P => by
    by_cases p : M.PlaceReducesTo₂ P w
    · exact (exists_val_norm_lt_one_of_isUnif ha hU p).imp fun _ q _ => q
    · exact ⟨0, fun q => (p q).elim⟩
  choose c hc using hc
  have st : ∀ P, M.PlaceReducesTo₂ P w → M.PlaceReducesTo₂ (HPlace.push s P) w := fun P => push_mem_disc_of_fixed hT o iso fT
  have ec : ∀ P, M.PlaceReducesTo₂ P w → g (c P) = c (HPlace.push s P) := fun P p => PadicSections.V.valueAtPlace_unique (place_val_push_of_fixed o fa (hc P p).1) (hc _ (st P p)).1
  have eE : ∀ P, E (HPlace.push s P) = E P := fun P => by
    have d := LtL_XTo_A.div_push s hf
    rw [sf] at d
    have e2 := HDiv.push_apply s (n • E) P
    rw [ResidueValueDivisor.div_unique hu d hf, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at e2
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) e2
  have un : ∀ P, M.PlaceReducesTo₂ P w → IsUnif P (a - algebraMap Ω F (c P)) ∧ ∀ P', M.PlaceReducesTo₂ P' w → P' ≠ P → P'.1.valuation (a - algebraMap Ω F (c P)) = 1 := fun P p => by
    obtain ⟨P0, k1, k2⟩ := exists_unique_place_isUnif_sub_key hM1 hM2 hCn w hG ha hU (hc P p).2
    have e : P = P0 := (k1 P).2 ⟨p, (hc P p).1⟩
    subst e
    refine ⟨k2, fun P' p' ne => le_antisymm ?_ (not_lt.1 fun q => ne ((k1 P').2 ⟨p', q⟩))⟩
    exact (P'.1.valuation_le_one_iff _).2 (P'.1.sub_mem (mem_of_val (hc P' p').1) (P'.2.1 _))
  set S := E.support.filter fun P => M.PlaceReducesTo₂ P w with hS
  set φ : HPlace Ω F → F := fun P => (a - algebraMap Ω F (c P)) ^ E P with hφ
  have mS : ∀ P, P ∈ S ↔ E P ≠ 0 ∧ M.PlaceReducesTo₂ P w := fun P => by rw [hS, Finset.mem_filter, Finsupp.mem_support_iff]
  have fx : s.σ (∏ P ∈ S, φ P) = ∏ P ∈ S, φ P := by
    rw [map_prod, ← prod_comp_eq_of_injective_of_mapsTo S (HPlace.push s) (HPlace.push_injective s) (fun P m => (mS _).2 ⟨by rw [eE]; exact ((mS P).1 m).1, st P ((mS P).1 m).2⟩) φ]
    refine Finset.prod_congr rfl fun P m => ?_
    simp only [hφ]
    rw [map_zpow₀, map_sub, fa, o (c P), ec P ((mS P).1 m).2, eE]
  have vp : ∀ P, M.PlaceReducesTo₂ P w → P.1.valuation (∏ P ∈ S, φ P) = P.1.valuation (a - algebraMap Ω F (c P)) ^ E P := fun P p => by
    rw [map_prod, Finset.prod_eq_single P]
    · simp only [hφ]; rw [map_zpow₀]
    · intro P' m ne
      simp only [hφ]; rw [map_zpow₀, (un P' ((mS P').1 m).2).2 P p ne.symm, one_zpow]
    · intro m
      have z : E P = 0 := by by_contra z; exact m ((mS P).2 ⟨z, p⟩)
      simp only [hφ]; rw [z, zpow_zero, map_one]
  obtain ⟨ρ, hρ⟩ := exists_constant_norm_on_disc hG (h := f * (∏ P ∈ S, φ P)⁻¹ ^ n) fun P p => by
    rw [map_mul, map_pow, map_inv₀, vp P p, hf P _ (un P p).1, Finsupp.smul_apply, nsmul_eq_mul]
    exact zpow_mul_mul_inv_pow_eq_one (Voc_unif_ne_zero P (un P p).1) n (E P)
  exact ⟨_, ρ, by rw [map_inv₀, fx], hρ⟩
theorem discStatement_of_sizesExist (rc : SizesExistAndReciprocity) : DiscStatement₂ := by
  intro l _ Ω κ F _ _ _ _ b M w Q Q' hG hQ hQ'
  obtain ⟨a, ha, hU⟩ := hG.2
  obtain ⟨-, T, hT⟩ := cyclotomicLemma_allLayersGenusZero l Ω κ F b M w
  obtain ⟨r1, -⟩ := rc l Ω κ F b M
  have core : AutomorphismPredicateHolds b fun s _ n f => ∃ ρ : ℝ, IsSizeAtPlace b s n f Q ρ ∧ IsSizeAtPlace b s n f Q' ρ := ⟨insert a T, fun s g n f o iso fx n0 sf kk => by
    obtain ⟨u, ρ, su, h⟩ := norm_mul_pow_constant_on_disc hG ha hU hT o iso (fx a (Finset.mem_insert_self _ _)) (fun z m => fx z (Finset.mem_insert_of_mem m)) n0 sf kk
    obtain ⟨c, c0, c1, c2⟩ := h Q hQ
    obtain ⟨d, d0, d1, d2⟩ := h Q' hQ'
    exact ⟨ρ, ⟨u, c, c0, su, c1, c2⟩, ⟨u, d, d0, su, d1, d2⟩⟩⟩
  refine nr_mono (nr_and core (nr_and (r1 Q) (r1 Q'))) fun s g n f ⟨⟨ρ, p, p'⟩, ⟨x0, a0, a1⟩, ⟨y0, b0, b1⟩⟩ x y hx hy => ?_
  have e : y / x = (y / y0) * (ρ / y0)⁻¹ * ((x / x0) * (ρ / x0)⁻¹)⁻¹ := by
    have := sz_ne a0; have := sz_ne b0; have := sz_ne p; have := sz_ne hx
    field_simp
  rw [e]
  exact cg_mul (cg_mul (b1 y hy) (cg_inv (b1 ρ p'))) (cg_inv (cg_mul (a1 x hx) (cg_inv (a1 ρ p))))
end ProPGrothendieck.PlaceModelReduction.L
