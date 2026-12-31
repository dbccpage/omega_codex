import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.PlacesOfLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.FrobeniusPower

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {O : ValuationSubring k} {r : F} {U : ValuationSubring F}

theorem exists_valuation_eq_valuation_algebraMap₂ {z : F} (h : z ∈ k⟮r⟯) : ∃ b, ∀ R, LiesOverGaussPoint O r R → R.valuation z = R.valuation (algebraMap k F b) := by
  refine FreeGroupTowers.adjoin_simple_induction_linear r (fun z => ∃ b, ∀ R, LiesOverGaussPoint O r R → R.valuation z = R.valuation (algebraMap k F b)) (fun c => ⟨c, fun _ _ => rfl⟩) (fun c => ?_)
    (fun x y ⟨a, u⟩ ⟨b, v⟩ => ⟨a * b, fun R g => by rw [map_mul, map_mul, map_mul, u R g, v R g]⟩) (fun x ⟨a, u⟩ => ⟨a⁻¹, fun R g => by rw [map_inv₀, map_inv₀, map_inv₀, u R g]⟩) z h
  by_cases m : c ∈ O
  · exact ⟨1, fun R g => by simpa using g.2 _ (neg_mem m)⟩
  · refine ⟨c, fun R g => Valuation.map_add_eq_of_lt_right _ ?_⟩
    have := g.2 0 (zero_mem _)
    rw [map_zero, sub_zero] at this
    rw [this, ← not_le, R.valuation_le_one_iff, g.1]
    exact m

theorem exists_finset_determining_valuationSubring [CharZero k] [IsAlgClosed F] {C : IntermediateField k F} (cv : Cv C ∅) (g : LiesOverGaussPoint O r U) :
    ∃ J : Finset F, ∀ R, LiesOverGaussPoint O r R → (∀ z ∈ J, z ∈ R ↔ z ∈ U) → ∀ z ∈ C, z ∈ R ↔ z ∈ U := by
  classical
  obtain ⟨⟨t, ht⟩, d, -, _, -⟩ := cv
  have : Algebra.IsAlgebraic k⟮r⟯ F := FreeGroupTowers.isAlgebraic_adjoin_simple_of_trdeg_le_one (by rw [← trdeg_add_eq k C, d, trdeg_eq_zero, add_zero]) fun a e => by
    have := g.2 0 (zero_mem _)
    rw [map_zero, sub_zero] at this
    have := g.2 a ((g.1 a).1 (e ▸ (U.valuation_le_one_iff _).1 this.le))
    simp [e] at this
  have : CharZero k⟮r⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosure k⟮r⟯ F := ⟨inferInstance, inferInstance⟩
  have : IsGalois k⟮r⟯ F := IsAlgClosure.isGalois _ _
  let E := adjoin k⟮r⟯ (t : Set F)
  have : FiniteDimensional k⟮r⟯ E := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : ∀ φ : E →ₐ[k⟮r⟯] F, ∃ z : E, (φ z ∈ U ↔ z.1 ∈ U) → ∀ y : E, φ y ∈ U ↔ y.1 ∈ U := fun φ => by
    by_cases h : ∀ y : E, φ y ∈ U ↔ y.1 ∈ U
    · exact ⟨0, fun _ => h⟩
    · obtain ⟨y, hy⟩ := not_forall.1 h
      exact ⟨y, fun c => (hy c).elim⟩
  choose z hz using this
  refine ⟨Finset.univ.image fun φ => (z φ).1, fun R g' h y m => ?_⟩
  obtain ⟨γ, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := k⟮r⟯) R U (SetLike.ext fun z => by
    change z.1 ∈ R ↔ z.1 ∈ U
    obtain ⟨b, e⟩ := exists_valuation_eq_valuation_algebraMap₂ (O := O) z.2
    rw [← R.valuation_le_one_iff, ← U.valuation_le_one_iff, e R g', e U g, R.valuation_le_one_iff, U.valuation_le_one_iff, g.1, g'.1])
  have m' : y ∈ E.restrictScalars k := (ht.ge.trans (adjoin_le_iff.2 (subset_adjoin k⟮r⟯ _))) m
  exact (e y).symm.trans (hz ((γ : F →ₐ[k⟮r⟯] F).comp E.val) ((e _).trans (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ⟨y, m'⟩)
end

variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_mem_norm_mul_apply_pow_sub_lt_one (H : Subgroup (padicAbsGaloisGroup p)) (o : IsOpen (H : Set (padicAbsGaloisGroup p))) (g : padicAbsGaloisGroup p) : ∃ h ∈ H, ∃ n : ℕ, ∀ c, ‖c‖ ≤ 1 → ‖(h * g) c ^ p ^ n - c‖ < 1 := by
  obtain ⟨σ, s⟩ := FinitelyGeneratedFields.exists_frobenius_padicAlgCl p
  have nI : (ForallProSigmaSurfaceQuotients.PadicInertiaSubgroup₂ p).Normal := ((ForallProSigmaSurfaceQuotients.l1_holds p).2.2.2.2 _ (by simp)).1
  obtain ⟨m, m0, hm⟩ := ForallProSigmaSurfaceQuotients.exists_rootsOfUnityFixer_subset (Subgroup.isOpen_mono (H₂ := H ⊔ ForallProSigmaSurfaceQuotients.PadicInertiaSubgroup₂ p) le_sup_left o) fun _ => Subgroup.mem_sup_right
  obtain ⟨i, hi⟩ := ForallProSigmaSurfaceQuotients.l3_B ForallProSigmaSurfaceQuotients.l1_holds s m0 g⁻¹
  obtain ⟨h, a, y, b, e⟩ := Subgroup.mem_sup_of_normal_right.1 (hm hi)
  refine ⟨h⁻¹, inv_mem a, i, fun c u => ?_⟩
  obtain ⟨z, rfl⟩ := (σ ^ i).surjective c
  rw [← AlgEquiv.mul_apply, mul_assoc, ← inv_inv g, ← e, inv_mul_cancel_left, ← map_pow]
  have := ForallProSigmaSurfaceQuotients.l1_sub ((ForallProSigmaSurfaceQuotients.l1_in y).1 b _ u) ((ForallProSigmaSurfaceQuotients.l1_iso y _).trans_lt (FinitelyGeneratedFields.norm_frobenius_pow_sub_lt_one p σ s i z ((ForallProSigmaSurfaceQuotients.l1_iso _ z).symm.trans_le u)))
  rw [map_sub] at this
  convert this using 2
  ring

theorem weilElementsDense_of : V0 → WeilElementsDense := by
  intro v0 p _ F _ _ _ L C π d m cc n ⟨r, r1, w, w1, U, g, a1, a2, a3, a4, a5, γ, hγ⟩
  classical
  obtain ⟨-, -, li⟩ := v0 p F L C π d m cc
  obtain ⟨-, -, cv, pi, d1, y, y0, hC, yL, ζ, z, dy⟩ := cc
  have fx : ∀ (h : F ≃ₐ[L] F), ∀ a ∈ L, h a = a := fun h a u => h.commutes ⟨a, u⟩
  have kc : ∀ (h : F ≃ₐ[L] F), ∀ a ∈ C, h a ∈ C ∧ d (h a) = h (d a) := fun h a u => by
    have sub := (subset_adjoin (Qb p) (insert y (L : Set F))).trans hC.ge
    rw [hC] at u
    induction u using adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · obtain ⟨i, -, e⟩ := (z.map_of_injective (f := L.subtype) Subtype.val_injective).eq_pow_of_pow_eq_one (ξ := h x / x) (by
          rw [div_pow, ← map_pow, fx h _ yL, div_self (pow_ne_zero _ y0)])
        replace e : h x = ζ.1 ^ i * x := (eq_div_iff y0).1 e |>.symm
        exact ⟨e ▸ mul_mem (pow_mem (sub (.inr ζ.2)) i) (sub (.inl rfl)), by rw [dy, map_mul, e, map_mul, map_pow, dy, fx d _ ζ.2, fx h _ ζ.2]; ring⟩
      · exact ⟨by rw [fx h x hx]; exact sub (.inr hx), by rw [fx h x hx, fx d x hx, fx h x hx]⟩
    | algebraMap c => exact ⟨by rw [pi]; exact C.algebraMap_mem _, by simp only [pi, d1, AlgEquiv.one_apply]⟩
    | add x y _ _ a b => exact ⟨by rw [map_add]; exact add_mem a.1 b.1, by simp only [map_add, a.2, b.2]⟩
    | mul x y _ _ a b => exact ⟨by rw [map_mul]; exact mul_mem a.1 b.1, by simp only [map_mul, a.2, b.2]⟩
    | inv x _ a => exact ⟨by rw [map_inv₀]; exact inv_mem a.1, by simp only [map_inv₀, a.2]⟩
  have kd : ∀ (h : F ≃ₐ[L] F) (i : ℕ), ∀ a ∈ C, (d ^ i) (h a) = h ((d ^ i) a) := fun h i a u => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, (kc h _ (kc _ a u).1).2]
  have gs : ∀ h : F ≃ₐ[L] F, h r = r → LiesOverGaussPoint (U.comap (algebraMap (Qb p) F)) r (U.comap h.toRingEquiv.toRingHom) := fun h e => by
    have mm : ∀ x, x ∈ U.comap h.toRingEquiv.toRingHom ↔ h x ∈ U := fun _ => Iff.rfl
    refine ⟨fun c => ?_, fun c u => ?_⟩
    · rw [mm, pi, ValuationSubring.mem_comap, (g _).1, (g _).1, isom_bar]
    · have := (g (π h c)).2 ((isom_bar _ _).trans_le ((g c).1.1 u))
      rw [← pi, ← e, ← map_sub] at this
      refine le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 ((U.valuation_le_one_iff _).1 this.le)) (not_lt.1 fun l => this.not_lt ?_)
      rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at l ⊢
      rwa [mm, map_inv₀, ← map_eq_zero_iff h h.injective] at l
  obtain ⟨J, hJ⟩ := exists_finset_determining_valuationSubring cv (gs 1 rfl)
  obtain ⟨k, fk, hk⟩ := li (insert r J)
  choose γ₀ e0 using fun s => (γ s).2
  have : ∀ s, ∃ h : F ≃ₐ[L] F, (∀ a ∈ C, h a ∈ U ↔ a ∈ U) ∧ (h * γ₀ s).toRingEquiv ∈ WeilElements π := fun s => by
    obtain ⟨τ, u, v⟩ := exists_mem_norm_mul_apply_pow_sub_lt_one k.fixingSubgroup k.fixingSubgroup_isOpen (π (γ₀ s))
    obtain ⟨h, rfl, f⟩ := hk τ ((k.mem_fixingSubgroup_iff τ).1 u)
    refine ⟨h, hJ _ (gs h (f r (Finset.mem_insert_self _ _))) fun a b => ?_, _, rfl, by rwa [map_mul]⟩
    show h a ∈ U ↔ a ∈ U
    rw [f a (Finset.mem_insert_of_mem b)]
  choose h h1 h2 using this
  have ev : ∀ (i : ℕ) (a b : F ≃ₐ[L] F) x, (d.toRingEquiv ^ i * (a.toRingEquiv * b.toRingEquiv * a.toRingEquiv⁻¹) : RingAut F) x = (d ^ i * (a * b * a⁻¹)) x := fun i a b x => by
    show (d.toRingEquiv ^ i : RingAut F) _ = (d ^ i) _
    rw [AlgEquiv.coe_pow, RingAut.coe_pow]
    rfl
  refine ⟨r, r1, w, w1, U, g, a1, a2, a3, a4, a5, fun s => ⟨_, h2 s⟩, fun i j ij => ?_⟩
  obtain ⟨_, ⟨σ, rfl⟩, a, na, ha⟩ := hγ i j ij
  simp only [← e0, ev] at ha ⊢
  refine ⟨_, ⟨σ, rfl, 0, fun c u => ?_⟩, a, na, fun s x xc xu => ?_⟩
  · have := ha i _ (C.algebraMap_mem (π (γ₀ i) c)) ((g _).1.2 ((isom_bar _ _).trans_le u))
    rw [pi, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, (g _).1, map_eq_zero, map_mul, map_pow, d1, one_pow, one_mul, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel_right,
      map_mul, AlgEquiv.mul_apply, ← map_sub, ← map_inv₀, isom_bar, map_eq_zero, norm_inv, not_le] at this
    rw [pow_zero, pow_one]
    rcases this with o | o
    · rw [o, norm_zero]; exact one_pos
    · exact (one_lt_inv_iff₀.1 o).2
  · obtain ⟨x, rfl⟩ := (h s).surjective x
    have xc' : x ∈ C := by simpa using (kc (h s)⁻¹ _ xc).1
    have := ha s x xc' ((h1 s x xc').1 xu)
    rw [ev, ← AlgEquiv.mul_apply, show d ^ a s * (h s * γ₀ s * σ * (h s * γ₀ s)⁻¹) * h s = d ^ a s * (h s * (γ₀ s * σ * (γ₀ s)⁻¹)) by group,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply (h s), kd _ _ _ (kc _ x xc').1, ← map_sub, ← AlgEquiv.mul_apply, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, map_eq_zero,
      h1 s _ (inv_mem (sub_mem (kc _ x xc').1 xc')), ← FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
    exact this
end ProPGrothendieck.CurveTowers.N
