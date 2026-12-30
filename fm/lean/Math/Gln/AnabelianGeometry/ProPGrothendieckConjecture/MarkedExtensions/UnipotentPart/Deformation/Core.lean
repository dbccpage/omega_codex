import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Deformation.RestrictedBasis

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Submodule PowerSeries LinearMap
variable {O O' R S K J M G : Type} [Group O] [TopologicalSpace O] [Group O'] [TopologicalSpace O'] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Fintype J] [Fintype G] [Monoid M]
theorem s5_core (bu : BU) (ab : FirstOrderTermsJoinBlocks) {θ : O →* R} {D : Finset (O →* R)} {i : O' →* O} {κ : M →* MulAut O} {κ' : M →* MulAut O'} {χ : G → O →* R} {m : G → O → R} {q : R} {n : ℕ}
    {ω : S →+* R⟦X⟧} {η : O' →* S} {z : J → O'} (H : s5D ω η (θ.comp i) (fun x => q * ∑ g, m g (i x)) z) (q0 : q ≠ 0) (ic : Continuous i) (θc : Continuous θ)
    (hD : ∀ ψ, ψ ∈ D ↔ ∀ x, ψ (i x) = 1) (kc : ∀ u, Continuous (κ u) ∧ Continuous (κ' u) ∧ (∀ x, i (κ' u x) = κ u (i x) ∧ η (κ' u x) = η x) ∧ ∀ x, θ (κ u x) = θ x) {x} (nt : θ (i x) ≠ 1)
    (hψ : ∀ ψ ∈ D, Continuous ψ ∧ (∀ u x, ψ (κ u x) = ψ x) ∧ Module.finrank K (CocycleSpan (ψ * θ) (algebraMap R K)) = n + 1 ∧ SpansCohomologyEndomorphisms (ψ * θ) (algebraMap R K) (κ ·) ∧
      (∀ ψ' ∈ D, ψ ≠ ψ' → HasNoEquivariantMap (ψ * θ) (algebraMap R K) (ψ' * θ) (κ ·)) ∧ ∀ g, ¬ CocycleExtensionSplits (ψ * θ) (algebraMap R K) (χ g) (m g) (κ ·) ∧
        ∀ b ∈ CocycleSpan (ψ * θ) (algebraMap R K), ∃ c, (c, b) ∈ ExtensionCocycleSpan (ψ * θ) (algebraMap R K) (χ g) (m g))
    (hχ : ∀ g, χ g ∈ D ∧ IsContinuousCocycle₃ (χ g) (m g) ∧ ∀ u x, m g (κ u x) = m g x) (χi : χ.Injective) (gen : ∀ ψ ∈ D, ψ ∈ Submonoid.closure (Set.range χ))
    (s1 : ∀ w ∈ CocycleSpan (θ.comp i) (algebraMap R K), ∃ y : D → O → K, (∀ χ, y χ ∈ CocycleSpan (χ.1 * θ) (algebraMap R K)) ∧ w - ∑ χ, y χ ∘ i ∈ CoboundarySpan (θ.comp i) (algebraMap R K))
    (s2 : ∀ y : D → O → K, (∀ χ, y χ ∈ CocycleSpan (χ.1 * θ) (algebraMap R K)) → ∑ χ, y χ ∘ i ∈ CoboundarySpan (θ.comp i) (algebraMap R K) → ∀ χ, y χ ∈ CoboundarySpan (χ.1 * θ) (algebraMap R K)) :
    SpansCohomologyEndomorphisms η ((algebraMap _ (FractionRing K⟦X⟧)).comp (powerSeriesBaseChangeHom K ω)) (κ' ·) := by
  classical
  have inj := IsFractionRing.injective R K
  have d1 : ∀ ψ : D, ∀ x, ψ.1 (i x) = 1 := fun ψ => (hD _).1 ψ.2
  have x1 : ∀ g x, χ g (i x) = 1 := fun g => (hD _).1 (hχ g).1
  have tc : ∀ ψ : D, Continuous (ψ.1 * θ : O →* R) := fun ψ => (hψ _ ψ.2).1.mul θc
  have tf : ∀ (ψ : D) u x, (ψ.1 * θ) (κ u x) = (ψ.1 * θ) x := fun ψ u x => by rw [MonoidHom.mul_apply, (hψ _ ψ.2).2.1, (kc u).2.2.2]; rfl
  have kb : ∀ (ψ : D) u, funLeft K K (κ u) (fun x => algebraMap R K ((ψ.1 * θ) x) - 1) = fun x => algebraMap R K ((ψ.1 * θ) x) - 1 := fun ψ u => funext fun x => by rw [funLeft_apply, tf]
  choose b F using fun ψ : D => s5_fr (hψ _ ψ.2).2.2.1 (sub_one_mem_cocycleSpan (tc ψ)) fun e => nt (by simpa [d1, sub_eq_zero, map_eq_one_iff _ inj] using congrFun e (i x))
  have bs : ∀ ψ (e : Fin n → K), ∑ d, e d • b ψ d ∈ _ := fun ψ e => sum_mem fun _ _ => smul_mem _ _ (s5_b (F ψ) _)
  choose r t h using fun ψ : D => s5_rep (F ψ) (fun u => funLeft K K (κ u)) (fun z => by rw [map_one]; rfl) (fun u v z => by rw [map_mul]; rfl)
    (fun u z => comp_mem_cocycleSpan₂ (κ u : O →* O) (kc u).1 (tf ψ u)) (kb ψ)
  choose c hc using fun g (ψ : D) d => ((hψ _ ψ.2).2.2.2.2.2 g).2 _ (s5_b (F ψ) d)
  choose B B1 B2 B3 using fun s : D × Fin n => s5_lift H (c := algebraMap R K q • ∑ g, c g s.1 s.2 ∘ i) (b := b s.1 s.2 ∘ i) (by
    have y := fun g => mem_extensionCocycleSpan_iff.1 (hc g s.1 s.2)
    have y0 := mem_cocycleSpan_algebraMap_iff.1 (s5_b (F s.1) s.2)
    refine mem_extensionCocycleSpan_iff.2 ⟨smul_mem _ _ (sum_mem fun g _ => s5_q2 (y g).1 ic), s5_q2 y0.1 ic, fun u v => ⟨by simp [y0.2, d1], ?_⟩⟩
    simp only [Pi.smul_apply, Finset.sum_apply, Function.comp, smul_eq_mul, map_mul, fun g u v => ((y g).2.2 u v).2, x1, d1, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.one_apply, map_one,
      one_mul, map_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring)
  have F0 := s5_f0 ic θc d1 nt F s1 s2
  have FA := isBasisWithExtraVector_cocycleSpan_baseChange H B1 (by simpa only [B2] using F0)
  obtain ⟨ρ, τ, hρ⟩ := s5_rep FA (fun u => funLeft _ _ (κ' u)) (fun z => by rw [map_one]; rfl) (fun u v z => by rw [map_mul]; rfl)
    (fun u z => comp_mem_cocycleSpan₂ (κ' u : O' →* O') (kc u).2.1 fun x => ((kc u).2.2.1 x).2) fun u => funext fun x => by rw [funLeft_apply, ((kc u).2.2.1 x).2]
  replace B2 : ∀ s x, constantCoeff (B s x) = b s.1 s.2 (i x) := fun s => congrFun (B2 s)
  replace B3 : ∀ s x, coeff 1 (B s x) = algebraMap R K q * ∑ g, c g s.1 s.2 (i x) := fun s x => (congrFun (B3 s) x).trans (by simp)
  have e0 : ∀ x, constantCoeff (powerSeriesBaseChangeHom K ω (η x) - 1) = algebraMap R K (θ (i x)) - 1 := fun x => by rw [map_sub, s5_cc, (H.2.2.1 x).1, map_one]; rfl
  have e1 : ∀ x, coeff 1 (powerSeriesBaseChangeHom K ω (η x) - 1) = algebraMap R K q * (∑ g, algebraMap R K (m g (i x))) * algebraMap R K (θ (i x)) := fun x => by simp [coeff_one, H.2.2.1]
  have hx : ∀ u s x, B s (κ' u x) = ∑ s', ρ u s s' * B s' x + τ u s * (powerSeriesBaseChangeHom K ω (η x) - 1) := fun u s x => by simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, funLeft_apply] using congrFun (hρ u s) x
  have c0 : ∀ u s, (fun s' => constantCoeff (ρ u s s')) = (fun s' => if s.1 = s'.1 then r s.1 u s.2 s'.2 else 0) ∧ constantCoeff (τ u s) = t s.1 u s.2 := fun u s => coeff_unique_of_isBasisWithExtraVector F0 (funext fun x => by
    have a := congrArg constantCoeff (hx u s x)
    simp only [map_add, map_sum, map_mul, B2, e0, (kc u).2.2.1] at a
    simpa [funLeft_apply, a, d1, Fintype.sum_prod_type] using congrFun (h s.1 u s.2) (i x))
  refine s5_top FA (κ' ·) (fun u x => ((kc u).2.2.1 x).2) hρ (ab K M D (Fin n) ρ (fun u ψ => r ψ u) (fun u s s' => ?_)
    (span_range_pi_eq_top_of_no_intertwiner bu r (fun ψ => span_range_eq_top_of_exists_sub_sum_mem_span (F ψ) (h ψ) (hψ _ ψ.2).2.2.2.1) fun j k ne s e => ?_) fun T ⟨j, hj⟩ ⟨k, hk⟩ => ?_)
  · rw [coeff_zero_eq_constantCoeff]; exact congrFun (c0 u s).1 s'
  · obtain ⟨σ, σ1, σ2, σ3⟩ := s5_eq (F k) (h k) (h j) (kb k) 0 0 (fun _ => map_zero _) s fun u a => by simp [e]
    funext a
    obtain ⟨f, g⟩ := mem_span_singleton.1 ((hψ _ k.2).2.2.2.2.1 _ j.2 (fun o => ne (Subtype.ext o.symm)) σ (fun w o => ⟨s5_le (fun z => ((F k).1 z).1) (P := comap σ (CocycleSpan (j.1 * θ) (algebraMap R K)))
      (fun a => by rw [mem_comap, σ1]; exact sub_mem (zero_mem _) (bs _ _)) (by rw [mem_comap, σ2]; exact zero_mem _) o, σ3 w o⟩)
      (fun w o => (span_singleton_le_iff_mem _ (comap σ (CoboundarySpan (j.1 * θ) (algebraMap R K)))).2 (by rw [mem_comap, σ2]; exact zero_mem _) o) _ (s5_b (F k) a))
    exact ((F j).2 (s a) f (by rw [g, σ1]; simp)).1
  obtain ⟨g₀, k, hk, j, hj, e⟩ : ∃ g, ∃ k ∉ T, ∃ j ∈ T, j.1 = χ g * k.1 := by
    by_contra! o
    have : ∀ ψ ∈ Submonoid.closure (Set.range χ), ∀ k ∉ T, ∃ j ∉ T, j.1 = ψ * k.1 := fun ψ a => by
      induction a using Submonoid.closure_induction with
      | mem _ a => obtain ⟨g, rfl⟩ := a; exact fun k a => ⟨⟨_, (hD (χ g * k)).2 (by simp [x1, d1])⟩, fun l => o g k a _ l rfl, rfl⟩
      | one => exact fun k a => ⟨k, a, (one_mul _).symm⟩
      | mul u v _ _ a l => intro k w; obtain ⟨k, w, y⟩ := l k w; rw [mul_assoc, ← y]; exact a k w
    obtain ⟨l, a, y⟩ := this (j * (Units.coeHom R).comp k.1.toHomUnits⁻¹) (gen _ ((hD _).2 fun x => by simp [d1, Units.ext_iff])) k hk
    exact a ((show l = j from Subtype.ext (y.trans (MonoidHom.ext fun x => (mul_assoc _ _ _).trans ((congrArg _ (k.1.toHomUnits x).inv_mul).trans (mul_one _))))) ▸ hj)
  refine ⟨j, hj, k, hk, fun ⟨s, hs⟩ => ((hψ _ k.2).2.2.2.2.2 g₀).1 ?_⟩
  have aq := (map_ne_zero_iff _ inj).2 q0
  have yb := fun g => mul_sub_one_mem_extensionCocycleSpan (K := K) (tc k) (hχ g).2.1
  obtain ⟨σ, σ1, σ2, σ3⟩ := s5_eq (F k) (h k) (h j) (kb k) (c g₀ k) (fun x => algebraMap R K (m g₀ x * (k.1 * θ) x)) (fun u => funext fun x => by rw [funLeft_apply, tf, (hχ _).2.2])
    ((algebraMap R K q)⁻¹ • s) fun u a => by
      let y : G → O → K := fun g => funLeft K K (κ u) (c g k a) - ∑ d, r k u a d • c g k d - t k u a • fun x => algebraMap R K (m g x * (k.1 * θ) x)
      have yz : ∀ g, y g ∈ CocycleSpan (χ g * (k.1 * θ)) (algebraMap R K) := fun g => s5_y0.1 (by
        convert sub_mem (sub_mem (comp_mem_extensionCocycleSpan (κ u : O →* O) (kc u).1 (fun x => ⟨tf k u x, (hψ _ (hχ g).1).2.1 u x, (hχ g).2.2 u x⟩) (hc g k a))
          (sum_mem (t := Finset.univ) fun d _ => smul_mem _ (r k u a d) (hc g k d))) (smul_mem _ (t k u a) (yb g)) using 1
        refine Prod.ext (by simp only [Prod.fst_sub, Prod.fst_sum]; rfl) ?_
        simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd]
        rw [sub_sub, ← h]; exact (sub_self _).symm)
      let φ : G → D := fun g => ⟨_, (hD (χ g * k)).2 (by simp [x1, d1])⟩
      have := s2 (fun l => algebraMap R K q • ∑ g with φ g = l, y g - ∑ d, coeff 1 (ρ u (k, a) (l, d)) • b l d) (fun l => sub_mem (smul_mem _ _ (sum_mem fun g o => by
        rw [← (Finset.mem_filter.1 o).2, mul_assoc]; exact yz g)) (bs _ _)) (mem_span_singleton.2 ⟨coeff 1 (τ u (k, a)), funext fun x => by
          have w := congrArg (coeff 1) (hx u (k, a) x)
          simp only [map_add, map_sum, coeff_one_mul, B2, B3, e0, e1, (kc u).2.2.1, (c0 u _).2, fun s' => congrFun (c0 u (k, a)).1 s', Finset.sum_add_distrib, Fintype.sum_prod_type,
            mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at w
          simp only [Finset.sum_apply, Function.comp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_fiberwise, y, funLeft_apply,
            MonoidHom.comp_apply, MonoidHom.mul_apply, d1, one_mul, map_mul, ← Finset.sum_mul]
          rw [Finset.sum_comm (γ := G)]
          simp only [← Finset.mul_sum, mul_assoc, mul_comm _ (r k u a _), map_one, mul_left_comm _ (algebraMap R K q)] at w ⊢
          linear_combination -w⟩) j
      rw [Finset.sum_eq_single_of_mem g₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext e.symm⟩) fun g o ne => (ne (χi (MonoidHom.ext fun x => ((Group.isUnit x).map k.1).mul_right_cancel
        (DFunLike.congr_fun ((congrArg Subtype.val (Finset.mem_filter.1 o).2).trans e) x)))).elim] at this
      convert smul_mem _ (algebraMap R K q)⁻¹ this using 1
      · rfl
      rw [smul_sub, inv_smul_smul₀ aq, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← hs, Finset.smul_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Matrix.of_apply, y]
  refine ⟨σ, fun w o => ⟨s5_le (fun z => ((F k).1 z).1) (P := comap (σ.prod .id) (ExtensionCocycleSpan (k.1 * θ) (algebraMap R K) (χ g₀) (m g₀))) (fun a => ?_) ?_ o, by rw [← mul_assoc, ← e]; exact σ3 w o⟩, by rw [σ2, sub_self]; exact zero_mem _⟩
  · show (σ _, b k a) ∈ ExtensionCocycleSpan _ _ _ _
    rw [σ1, ← sub_zero (b k a)]
    exact sub_mem (hc g₀ k a) (s5_y0.2 (by rw [← mul_assoc, ← e]; exact bs _ _))
  · show (σ _, _) ∈ ExtensionCocycleSpan _ _ _ _
    rw [σ2]; exact yb g₀
end ProPGrothendieck.MarkedExtensions₂.B
