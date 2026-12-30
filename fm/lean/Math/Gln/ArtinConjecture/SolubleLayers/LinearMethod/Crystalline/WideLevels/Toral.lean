import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.Tori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.Weights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ModelCoordinates
noncomputable section
namespace ArtinSoluble.L.Crys.WideLevels
open Filter Topology
set_option linter.unusedSectionVars false
open ArtinSoluble.L.Loc
variable {p : ℕ} [hp : Fact p.Prime] (K : PField p) [FiniteDimensional ℚ_[p] K]

scoped instance compact : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
variable [HasQuad K]
open ArtinSoluble.L.Loc.LocalModelProperties in
theorem halves : ∃ a ≠ 0, Module.finrank ℚ_[p] K = 2 * a ∧ ∀ f : Bool → PadicAlgCl p, ∏ σ : Emb p K, f (side σ) = (f true * f false) ^ a := by
  have le : Q2 p ≤ K := unramifiedQuadratic_le_iff_hasQuad.2 ‹_›
  obtain ⟨m, b, r, hr, rank⟩ := exists_repr (IntermediateField.inclusion le)
  have h (s) : Fintype.card {σ : Emb p K // side σ = s} ≤ m + 1 := by
    simpa using (indep (V := {σ : Emb p K // side σ = s}) le (fun k => ⟨_, hr k⟩) Subtype.val_injective
      Subtype.prop).fintype_card_le_finrank
  have tot := Fintype.card_congr (Equiv.sigmaFiberEquiv fun σ : Emb p K => side σ)
  rw [Fintype.card_sigma, Fintype.sum_bool, AlgHom.card, rank, finrank_unramifiedQuadratic] at tot
  have e (s) : Fin (m + 1) ≃ {σ : Emb p K // side σ = s} :=
    (Fintype.equivFinOfCardEq (by have := h true; have := h false; cases s <;> omega)).symm
  refine ⟨m + 1, by omega, by rw [rank, finrank_unramifiedQuadratic] <;> ring, fun f => ?_⟩
  rw [← Fintype.prod_fiberwise']
  simp only [Finset.prod_const, Finset.card_univ, ← Fintype.card_congr (e _)]; simp [mul_pow]

theorem null_of_crys (odd : p ≠ 2) (ψ : K.fixingSubgroup →ₜ* (PadicAlgCl p)ˣ) (lt : ∀ g, ‖(ψ g).1 - 1‖ < 1) (w : Bool → ℤ)
    (cr : ∀ u : Kˣ, ‖u.1‖ = 1 → (onUnits ψ u).1 = ∏ σ : Emb p K, σ u ^ w (side σ)) (g) (h : ∀ f : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], f g = 1) : ψ g = 1 := by
  obtain ⟨U⟩ : Nonempty (C.Rec.Unif p K) := inferInstance
  have π0 := norm_pos_iff.2 U.ne
  choose v hv using fun u : Kˣ => U.exists_zpow u.ne_zero
  have ve {u : Kˣ} {n : ℤ} (e : ‖u.1‖ = ‖U.π‖ ^ n) : v u = n := zpow_right_injective₀ π0 U.lt.ne ((hv u).symm.trans e)
  obtain ⟨d, hd⟩ : ∃ d : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∀ u, onUnits d u = .ofAdd 1 ^ v u := by
    let f : Kˣ →* Multiplicative ℤ_[p] := .mk' (fun u => .ofAdd 1 ^ v u) fun a b => by
      rw [← zpow_add]; exact congrArg _ (ve (by rw [Units.val_mul, norm_mul, hv, hv, zpow_add₀ π0.ne']))
    exact (onUnits_surjective (K := K) ⟨f, continuous_of_continuousAt_one f (continuousAt_const.congr ((LocalCharacterWeights.eventually_norm (p := p) (K := K)).mono fun u e =>
      congrArg (Multiplicative.ofAdd (1 : ℤ_[p]) ^ ·) (ve (e.trans (zpow_zero _).symm)).symm))⟩).imp fun _ => DFunLike.congr_fun
  obtain ⟨χ, e, -⟩ := Chars.exists_of_free (p := p) (g := fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p])) (fun _ => ⟨.id _, rfl, by simp⟩)
    (fun _ => (onUnits ψ (.mk0 _ U.ne)).1) fun _ => lt _
  obtain ⟨η, eη⟩ : ∃ η : K.fixingSubgroup →ₜ* (PadicAlgCl p)ˣ, ∀ g, η g = ψ g * (χ (d g))⁻¹ := ⟨ψ * (χ.comp d)⁻¹, fun _ => rfl⟩
  have mem : ∀ u, (onUnits η u).1 ∈ Q2 p := fun u => by
    rw [show onUnits η u = onUnits ψ u * (χ (onUnits d u))⁻¹ from eη _, hd, map_zpow, Units.ext (e ()), ← map_zpow, ← map_inv, ← map_mul,
      cr _ (by rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.val_zpow_eq_zpow_val, norm_zpow, hv]; exact mul_inv_cancel₀ (zpow_pos π0 _).ne')]
    refine (InfiniteGalois.fixedField_fixingSubgroup _).le fun s => (map_prod s.1 _ _).trans (Fintype.prod_bijective s.1.toAlgHom.comp
      (Finite.injective_iff_bijective.1 fun a b e => AlgHom.ext fun x => s.1.injective (DFunLike.congr_fun e x)) _ _ fun σ => ?_)
    rw [map_zpow₀, show side (s.1.toAlgHom.comp σ) = side σ by
      simp only [side, decide_eq_decide]
      exact forall₂_congr fun x e => s.1.injective.eq_iff' (s.2 ⟨x, (unramifiedQuadratic_le_iff_hasQuad.1 le_rfl).mem _ (by exact_mod_cast e)⟩)]
    rfl
  replace mem : ∀ g, (η g).1 ∈ Q2 p := fun g => by
    let f := QuotientGroup.lift (commutator K.fixingSubgroup).topologicalClosure η.toMonoidHom
      (Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _) (isClosed_eq η.continuous continuous_const))
    have c : Continuous f := continuous_quot_lift _ η.continuous
    refine (denseRange_artin (K := K)).induction_on (p := fun x => (f x).1 ∈ Q2 p) (QuotientGroup.mk g)
      ((completeSpace_coe_iff_isComplete (s := (Q2 p : Set (PadicAlgCl p))) |>.1 (FiniteDimensional.complete ℚ_[p] (Q2 p))).isClosed.preimage (Units.continuous_val.comp c)) fun u => ?_
    obtain ⟨s, e⟩ := QuotientGroup.mk_surjective (artin K u)
    have := mem u
    rw [onUnits_eq η e.symm] at this; rwa [← e]
  suffices η g = 1 by simpa [eη, h] using this
  let f := ((Units.coeHom _).comp η.toMonoidHom).codRestrict (Q2 p) mem
  refine Units.ext (congrArg Subtype.val (null_of_unr odd f ((Units.continuous_val.comp η.continuous).subtype_mk _) (fun x => ?_) fun f _ => h f))
  have tri {a b c : PadicAlgCl p} (x : ‖a‖ < 1) (y : ‖b‖ < 1) (e : a + -b = c) : ‖c‖ < 1 := e ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by simp [x, y])
  have l : ‖f x - 1‖ < 1 := show ‖(η x).1 - 1‖ < 1 by
    rw [eη, ← div_eq_mul_inv, Units.val_div_eq_div_val, div_sub_one (by simp), norm_div, χ.norm_eq_one, div_one]
    exact tri (lt x) (χ.norm_sub_one_lt (d x)) (by ring)
  obtain ⟨t, e, k⟩ := Q2.exists_digit l.le
  obtain rfl : t = 0 := by_contra fun n => (pow_lt_self_of_lt_one₀ (norm_pos_iff.2 n)
    (@tri (f x - 1).1 (f x - 1 - t).1 t l (k.trans_lt (Pow.inv_p_lt p)) (by simp)) (Nat.one_lt_pow two_ne_zero hp.out.one_lt)).ne (by rw [← norm_pow, e])
  rwa [sub_zero] at k

theorem null_eps (D : Setting p) {g : D.GK} (h : ∀ f : D.GK →ₜ* Multiplicative ℤ_[p], (∀ x : D.GK, eps p x = 1 → f x = 1) → f g = 1) : eps p g = 1 :=
  Units.ext (Subtype.ext (null_of_unr (g := g) D.B.odd (PadicInt.Coe.ringHom.toMonoidHom.comp (.mk ⟨fun g : D.GK => (eps p g).1, by simp⟩ (by simp)))
    (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p])).comp ((eps p).continuous.comp continuous_subtype_val))) (fun x => show ‖(eps p x).1 - 1‖ ≤ _ by
      simpa using (PadicInt.norm_le_pow_iff_mem_span_pow ((eps p x).1 - 1) 1).2 (by
        rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.eps_K x x.2])) fun f k => h f fun x e => k x (by simp [e])))
end ArtinSoluble.L.Crys.WideLevels
