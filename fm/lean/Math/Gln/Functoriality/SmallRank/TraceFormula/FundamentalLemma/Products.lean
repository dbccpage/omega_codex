import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.LatticeDualityVolume
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F]
section gen
variable {V V₁ V₂ : Type} [AddCommGroup V] [Module F V] [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [FiniteDimensional F V] [FiniteDimensional F V₁] [FiniteDimensional F V₂]
  {B : LinearMap.BilinForm F V} {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}

def tn (g : V ≃ₗ[F] V₁ × V₂) (Φ₁ : V₁ → ℂ) (Φ₂ : V₂ → ℂ) (x : V) : ℂ := Φ₁ (g x).1 * Φ₂ (g x).2

theorem schwartzBruhat_tensor (g : V ≃ₗ[F] V₁ × V₂) {Φ₁ : V₁ → ℂ} {Φ₂ : V₂ → ℂ} (k1 : IsSchwartzBruhat₄ (F := F) Φ₁) (k2 : IsSchwartzBruhat₄ (F := F) Φ₂) :
    IsSchwartzBruhat₄ (F := F) (tn g Φ₁ Φ₂) :=
  schwartzBruhat_comp_linearEquiv g (schwartzBruhat_prod k1 k2)

theorem fourier_tensor (g : V ≃ₗ[F] V₁ × V₂) (hB : ∀ x y, bp B₁ B₂ (g x) (g y) = B x y) (h : IsSymmNondegenerate B) (h1 : IsSymmNondegenerate B₁) (h2 : IsSymmNondegenerate B₂)
    {ϖ : F} {ψ : AddChar F ℂ} (hψ : HasUnitConductor₂ ϖ ψ) {Φ₁ : V₁ → ℂ} {Φ₂ : V₂ → ℂ} (k1 : IsSchwartzBruhat₄ (F := F) Φ₁) (k2 : IsSchwartzBruhat₄ (F := F) Φ₂) (y : V) :
    four (bf B) ψ (tn g Φ₁ Φ₂) y = tn g (four (bf B₁) ψ Φ₁) (four (bf B₂) ψ Φ₂) y := by
  have := four_map g hB h (h1.bp h2) hψ (schwartzBruhat_prod k1 k2) y
  rw [four_prod h1 h2 hψ k1 k2] at this
  exact this.symm

theorem dec (g : V ≃ₗ[F] V₁ × V₂) {Ψ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Ψ) :
    ∃ T : Finset (V₁ → ℂ), (∀ f ∈ T, IsSchwartzBruhat₄ (F := F) f ∧ IsSchwartzBruhat₄ (F := F) (gf (fun v => Ψ (g.symm v)) f) ∧
      ∃ y, f = sl (fun v => Ψ (g.symm v)) y) ∧
      Ψ = fun z => ∑ f ∈ T, 1 * tn g f (gf (fun v => Ψ (g.symm v)) f) z := by
  obtain ⟨T, h1, h2⟩ := slice_dec (schwartzBruhat_comp_linearEquiv g.symm hS)
  refine ⟨T, h1, ?_⟩
  funext z
  have := h2 (g z).1 (g z).2
  simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply] at this
  simp only [one_mul]
  exact this
end gen

variable {C C₁ C₂ : Type} [CommRing C] [Algebra F C] [CommRing C₁] [Algebra F C₁] [CommRing C₂] [Algebra F C₂]

def hyperbolicUnitAction (t : Cˣ) (x : C × C) : C × C := ((t : C) * x.1, ((t⁻¹ : Cˣ) : C) * x.2)

theorem hyperbolicUnitAction_one (x : C × C) : hyperbolicUnitAction (1 : Cˣ) x = x := by simp [hyperbolicUnitAction]

theorem inv_iff {Ψ : C × C → ℂ} : IsIntegralUnitInvariant (F := F) Ψ ↔ ∀ t ∈ OAu (F := F) C, ∀ x, Ψ (hyperbolicUnitAction t x) = Ψ x :=
  ⟨fun h t ht x => h t ht x.1 x.2, fun h t ht x y => h t ht (x, y)⟩

theorem gG_actG (P : C ≃ₐ[F] C₁ × C₂) (u : Cˣ) (x : C × C) :
    prodProdSplitEquiv P (hyperbolicUnitAction u x) = (hyperbolicUnitAction (uE P u).1 (prodProdSplitEquiv P x).1, hyperbolicUnitAction (uE P u).2 (prodProdSplitEquiv P x).2) := by
  simp only [gG_apply_eq_pair, hyperbolicUnitAction, coe_fst_uE, coe_snd_uE, coe_inv_fst_uE, coe_inv_snd_uE, map_mul, Prod.fst_mul, Prod.snd_mul]

theorem linearTensor_eq_tensor (P : C ≃ₐ[F] C₁ × C₂) (Φ₁ : C₁ × C₁ → ℂ) (Φ₂ : C₂ × C₂ → ℂ) : tG P Φ₁ Φ₂ = tn (prodProdSplitEquiv P) Φ₁ Φ₂ := rfl

theorem invariant_tensor (P : C ≃ₐ[F] C₁ × C₂) {Φ₁ : C₁ × C₁ → ℂ} {Φ₂ : C₂ × C₂ → ℂ} (i1 : IsIntegralUnitInvariant (F := F) Φ₁) (i2 : IsIntegralUnitInvariant (F := F) Φ₂) :
    IsIntegralUnitInvariant (F := F) (tn (prodProdSplitEquiv P) Φ₁ Φ₂) := by
  refine inv_iff.2 fun t ht x => ?_
  obtain ⟨a, b⟩ := (mem_integralUnits_prod_iff P t).1 ht
  unfold tn
  rw [gG_actG]
  exact congrArg₂ (· * ·) (inv_iff.1 i1 _ a _) (inv_iff.1 i2 _ b _)

theorem inv_sum {ι : Type} (T : Finset ι) (k : ι → ℂ) (Φ : ι → C × C → ℂ) (h : ∀ i ∈ T, IsIntegralUnitInvariant (F := F) (Φ i)) :
    IsIntegralUnitInvariant (F := F) (fun x => ∑ i ∈ T, k i * Φ i x) := fun t ht x y =>
  Finset.sum_congr rfl fun i hi => by rw [h i hi t ht x y]

theorem inv_pull (P : C ≃ₐ[F] C₁ × C₂) {Ψ : C × C → ℂ} (hI : IsIntegralUnitInvariant (F := F) Ψ) {u : Cˣ} (hu : u ∈ OAu (F := F) C)
    (v : (C₁ × C₁) × (C₂ × C₂)) :
    Ψ ((prodProdSplitEquiv P).symm (hyperbolicUnitAction (uE P u).1 v.1, hyperbolicUnitAction (uE P u).2 v.2)) = Ψ ((prodProdSplitEquiv P).symm v) := by
  have := gG_actG P u ((prodProdSplitEquiv P).symm v)
  simp only [LinearEquiv.apply_symm_apply] at this
  rw [← this, LinearEquiv.symm_apply_apply]
  exact inv_iff.1 hI u hu _

theorem inv_sl (P : C ≃ₐ[F] C₁ × C₂) {Ψ : C × C → ℂ} (hI : IsIntegralUnitInvariant (F := F) Ψ) (y : C₂ × C₂) :
    IsIntegralUnitInvariant (F := F) (sl (fun v => Ψ ((prodProdSplitEquiv P).symm v)) y) := by
  refine inv_iff.2 fun t ht x => ?_
  have hu : (uE P).symm (t, 1) ∈ OAu (F := F) C := (mem_integralUnits_prod_iff P _).2 (by simp [ht, one_mem])
  have := inv_pull P hI hu (x, y)
  simpa [sl, hyperbolicUnitAction_one] using this

theorem isIntegralUnitInvariant_prod_factor (P : C ≃ₐ[F] C₁ × C₂) {Ψ : C × C → ℂ} (hI : IsIntegralUnitInvariant (F := F) Ψ) (f : C₁ × C₁ → ℂ) :
    IsIntegralUnitInvariant (F := F) (gf (fun v => Ψ ((prodProdSplitEquiv P).symm v)) f) := by
  refine inv_iff.2 fun t ht y => ?_
  have hu : (uE P).symm (1, t) ∈ OAu (F := F) C := (mem_integralUnits_prod_iff P _).2 (by simp [ht, one_mem])
  have : sl (fun v => Ψ ((prodProdSplitEquiv P).symm v)) (hyperbolicUnitAction t y) = sl (fun v => Ψ ((prodProdSplitEquiv P).symm v)) y := by
    funext x
    have := inv_pull P hI hu (x, y)
    simpa [sl, hyperbolicUnitAction_one] using this
  simp only [gf, this]

variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}

def Ker (ϖ : F) (lam : C →ₗ[F] F) (ψ : AddChar F ℂ) : Prop := ∀ Ψ : C × C → ℂ, IsSchwartzBruhat₄ (F := F) Ψ → IsIntegralUnitInvariant (F := F) Ψ →
  (∀ c : Cˣ, GeneralLinearOrbitalIntegral ϖ Ψ c = 0) → ∀ c : Cˣ, GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Ψ) c = 0

theorem kernel_linear_extension [FiniteDimensional F C] {lam : C →ₗ[F] F} (hb : LatticeVolumeRatio.Good (splitPairing lam)) (hψ : HasUnitConductor₂ ϖ ψ) (hk : Ker ϖ lam ψ)
    (hs : ∀ Φ : C × C → ℂ, IsSchwartzBruhat₄ (F := F) Φ → IsSchwartzBruhat₄ (F := F) (four (splitPairing lam) ψ Φ))
    {ι : Type} (T : Finset ι) (k : ι → ℂ) (Φ : ι → C × C → ℂ) (h1 : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (Φ i))
    (h2 : ∀ i ∈ T, IsIntegralUnitInvariant (F := F) (Φ i)) (h0 : ∀ c : Cˣ, ∑ i ∈ T, k i * GeneralLinearOrbitalIntegral ϖ (Φ i) c = 0) (c : Cˣ) :
    ∑ i ∈ T, k i * GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ (Φ i)) c = 0 := by
  have s1 : IsSchwartzBruhat₄ (F := F) fun x => ∑ i ∈ T, k i * Φ i x := schwartzBruhat_sum T _ fun i hi => schwartzBruhat_smul _ (h1 i hi)
  have := hk _ s1 (inv_sum T k Φ h2) (fun c => by rw [linearOrbitalIntegral_sum ϖ T k Φ h1 c]; exact h0 c) c
  have e : four (splitPairing lam) ψ (fun x => ∑ i ∈ T, k i * Φ i x) = fun y => ∑ i ∈ T, k i * four (splitPairing lam) ψ (Φ i) y := by
    funext y
    have e1 := four_sum (isSymmNondegenerate_form hb) hψ T (fun i x => k i * Φ i x) (fun i hi => schwartzBruhat_smul _ (h1 i hi)) y
    rw [bf_form_eq_self] at e1
    rw [e1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e2 := four_smul (isSymmNondegenerate_form hb) hψ (k i) (h1 i hi) y
    rw [bf_form_eq_self] at e2
    exact e2
  rw [e, linearOrbitalIntegral_sum ϖ T k _ (fun i hi => hs _ (h1 i hi)) c] at this
  exact this

def l1 (P : C ≃ₐ[F] C₁ × C₂) (lam : C →ₗ[F] F) : C₁ →ₗ[F] F := lam ∘ₗ P.symm.toLinearMap ∘ₗ LinearMap.inl F C₁ C₂
def l2 (P : C ≃ₐ[F] C₁ × C₂) (lam : C →ₗ[F] F) : C₂ →ₗ[F] F := lam ∘ₗ P.symm.toLinearMap ∘ₗ LinearMap.inr F C₁ C₂

theorem lam_split (P : C ≃ₐ[F] C₁ × C₂) (lam : C →ₗ[F] F) (y : C) : lam y = l1 P lam (P y).1 + l2 P lam (P y).2 := by
  have : y = P.symm ((P y).1, 0) + P.symm (0, (P y).2) := by
    apply P.injective
    rw [map_add]; simp
  conv_lhs => rw [this]
  rw [map_add]; rfl

theorem splitPairing_prod_add (P : C ≃ₐ[F] C₁ × C₂) (lam : C →ₗ[F] F) (x y : C × C) :
    splitPairing (l1 P lam) (prodProdSplitEquiv P x).1 (prodProdSplitEquiv P y).1 + splitPairing (l2 P lam) (prodProdSplitEquiv P x).2 (prodProdSplitEquiv P y).2 = splitPairing lam x y := by
  unfold splitPairing
  rw [lam_split P lam (x.1 * y.2 + y.1 * x.2)]
  simp [gG_apply_eq_pair]

theorem w1_step [FiniteDimensional F C] [FiniteDimensional F C₁] [FiniteDimensional F C₂] (h : LF F q ϖ) (hψ : HasUnitConductor₂ ϖ ψ)
    (P : C ≃ₐ[F] C₁ × C₂) {lam : C →ₗ[F] F} (hb : LatticeVolumeRatio.Good (splitPairing lam))
    (hb₁ : LatticeVolumeRatio.Good (splitPairing (l1 P lam))) (hb₂ : LatticeVolumeRatio.Good (splitPairing (l2 P lam)))
    (hs₁ : ∀ Φ : C₁ × C₁ → ℂ, IsSchwartzBruhat₄ (F := F) Φ → IsSchwartzBruhat₄ (F := F) (four (splitPairing (l1 P lam)) ψ Φ))
    (hs₂ : ∀ Φ : C₂ × C₂ → ℂ, IsSchwartzBruhat₄ (F := F) Φ → IsSchwartzBruhat₄ (F := F) (four (splitPairing (l2 P lam)) ψ Φ))
    (k₁ : Ker ϖ (l1 P lam) ψ) (k₂ : Ker ϖ (l2 P lam) ψ) : Ker ϖ lam ψ := by
  intro Ψ hS hI h0 c
  have hB : ∀ x y, bp hb₁.form hb₂.form (prodProdSplitEquiv P x) (prodProdSplitEquiv P y) = hb.form x y := fun x y => by
    rw [bp_apply_eq_add]; exact splitPairing_prod_add P lam x y
  obtain ⟨T, hT, hΨ⟩ := dec (prodProdSplitEquiv P) hS
  set G := gf (fun v => Ψ ((prodProdSplitEquiv P).symm v))
  have sf : ∀ f ∈ T, IsSchwartzBruhat₄ (F := F) f := fun f hf => (hT f hf).1
  have sg : ∀ f ∈ T, IsSchwartzBruhat₄ (F := F) (G f) := fun f hf => (hT f hf).2.1
  have jf : ∀ f ∈ T, IsIntegralUnitInvariant (F := F) f := fun f hf => by
    obtain ⟨y, rfl⟩ := (hT f hf).2.2
    exact inv_sl P hI y
  have jg : ∀ f ∈ T, IsIntegralUnitInvariant (F := F) (G f) := fun f hf => isIntegralUnitInvariant_prod_factor P hI f
  have sf' := fun f hf => hs₁ f (sf f hf)
  have sg' := fun f hf => hs₂ (G f) (sg f hf)
  have jf' : ∀ f ∈ T, IsIntegralUnitInvariant (F := F) (four (splitPairing (l1 P lam)) ψ f) := fun f hf => inv_four_gl hb₁ hψ (sf f hf) (jf f hf)
  have jg' : ∀ f ∈ T, IsIntegralUnitInvariant (F := F) (four (splitPairing (l2 P lam)) ψ (G f)) := fun f hf => inv_four_gl hb₂ hψ (sg f hf) (jg f hf)
  have o1 : ∀ c : Cˣ, GeneralLinearOrbitalIntegral ϖ Ψ c = ∑ f ∈ T, GeneralLinearOrbitalIntegral ϖ f ((uE P c).1 : C₁ˣ) * GeneralLinearOrbitalIntegral ϖ (G f) ((uE P c).2 : C₂ˣ) := fun c => by
    conv_lhs => rw [hΨ]
    rw [linearOrbitalIntegral_sum ϖ T _ _ (fun f hf => schwartzBruhat_tensor _ (sf f hf) (sg f hf)) c]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [one_mul, ← linearTensor_eq_tensor]
    exact linearOrbitalIntegral_prod_mul h P (sf f hf) (sg f hf) (jf f hf) (jg f hf) c
  have e4 : four (splitPairing lam) ψ Ψ = fun z => ∑ f ∈ T, 1 * tn (prodProdSplitEquiv P) (four (splitPairing (l1 P lam)) ψ f) (four (splitPairing (l2 P lam)) ψ (G f)) z := by
    funext y
    conv_lhs => rw [hΨ]
    have e1 := four_sum (isSymmNondegenerate_form hb) hψ T (fun f z => 1 * tn (prodProdSplitEquiv P) f (G f) z)
      (fun f hf => schwartzBruhat_smul _ (schwartzBruhat_tensor _ (sf f hf) (sg f hf))) y
    rw [bf_form_eq_self] at e1
    rw [e1]
    refine Finset.sum_congr rfl fun f hf => ?_
    have e2 := four_smul (isSymmNondegenerate_form hb) hψ 1 (schwartzBruhat_tensor (prodProdSplitEquiv P) (sf f hf) (sg f hf)) y
    rw [bf_form_eq_self] at e2
    rw [e2]
    congr 1
    exact fourier_tensor (prodProdSplitEquiv P) hB (isSymmNondegenerate_form hb) (isSymmNondegenerate_form hb₁) (isSymmNondegenerate_form hb₂) hψ (sf f hf) (sg f hf) y
  have o2 : GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Ψ) c = ∑ f ∈ T, GeneralLinearOrbitalIntegral ϖ (four (splitPairing (l1 P lam)) ψ f) ((uE P c).1 : C₁ˣ) *
      GeneralLinearOrbitalIntegral ϖ (four (splitPairing (l2 P lam)) ψ (G f)) ((uE P c).2 : C₂ˣ) := by
    rw [e4, linearOrbitalIntegral_sum ϖ T _ _ (fun f hf => schwartzBruhat_tensor _ (sf' f hf) (sg' f hf)) c]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [one_mul, ← linearTensor_eq_tensor]
    exact linearOrbitalIntegral_prod_mul h P (sf' f hf) (sg' f hf) (jf' f hf) (jg' f hf) c
  rw [o2]
  have z0 : ∀ (c₁ : C₁ˣ) (c₂ : C₂ˣ), ∑ f ∈ T, GeneralLinearOrbitalIntegral ϖ (G f) c₂ * GeneralLinearOrbitalIntegral ϖ f c₁ = 0 := fun c₁ c₂ => by
    have := h0 ((uE P).symm (c₁, c₂))
    rw [o1] at this
    simp only [MulEquiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun f _ => mul_comm _ _
  have z1 : ∀ (c₁ : C₁ˣ) (c₂ : C₂ˣ), ∑ f ∈ T, GeneralLinearOrbitalIntegral ϖ (G f) c₂ * GeneralLinearOrbitalIntegral ϖ (four (splitPairing (l1 P lam)) ψ f) c₁ = 0 := fun c₁ c₂ =>
    kernel_linear_extension hb₁ hψ k₁ hs₁ T (fun f => GeneralLinearOrbitalIntegral ϖ (G f) c₂) (fun f => f) sf jf (fun c => z0 c c₂) c₁
  have z2 : ∀ (c₁ : C₁ˣ) (c₂ : C₂ˣ), ∑ f ∈ T, GeneralLinearOrbitalIntegral ϖ (four (splitPairing (l1 P lam)) ψ f) c₁ * GeneralLinearOrbitalIntegral ϖ (G f) c₂ = 0 := fun c₁ c₂ => by
    rw [← z1 c₁ c₂]
    exact Finset.sum_congr rfl fun f _ => mul_comm _ _
  exact kernel_linear_extension hb₂ hψ k₂ hs₂ T (fun f => GeneralLinearOrbitalIntegral ϖ (four (splitPairing (l1 P lam)) ψ f) ((uE P c).1 : C₁ˣ)) G sg jg
    (fun c₂ => z2 _ c₂) _
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F] {a b : F}
variable {C C₁ C₂ : Type} [CommRing C] [Algebra F C] [CommRing C₁] [Algebra F C₁] [CommRing C₂] [Algebra F C₂]

def quadraticBaseChangeMap (a b : F) (f : C →ₐ[F] C₁) : QuadraticBaseChange₂ a b C →ₐ[F] QuadraticBaseChange₂ a b C₁ :=
  AlgHom.ofLinearMap
    { toFun := fun z => ⟨f z.re, f z.im⟩
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
    (QuadraticAlgebra.ext (map_one f) (map_zero f))
    (fun x y => by ext <;> simp [AlgHom.commutes])

theorem re_qmap (f : C →ₐ[F] C₁) (z : QuadraticBaseChange₂ a b C) : (quadraticBaseChangeMap a b f z).re = f z.re := rfl
theorem im_qmap (f : C →ₐ[F] C₁) (z : QuadraticBaseChange₂ a b C) : (quadraticBaseChangeMap a b f z).im = f z.im := rfl

theorem quadraticBaseChangeMap_star (f : C →ₐ[F] C₁) (z : QuadraticBaseChange₂ a b C) : quadraticBaseChangeMap a b f (star z) = star (quadraticBaseChangeMap a b f z) := by
  ext <;> simp [re_qmap, im_qmap, AlgHom.commutes]

theorem map_norm_eq_norm_qmap (f : C →ₐ[F] C₁) (z : QuadraticBaseChange₂ a b C) : f (QuadraticAlgebra.norm z) = QuadraticAlgebra.norm (quadraticBaseChangeMap a b f z) := by
  simp [QuadraticAlgebra.norm_def, re_qmap, im_qmap, AlgHom.commutes]

def pr1 (P : C ≃ₐ[F] C₁ × C₂) : C →ₐ[F] C₁ := (AlgHom.fst F C₁ C₂).comp P.toAlgHom
def pr2 (P : C ≃ₐ[F] C₁ × C₂) : C →ₐ[F] C₂ := (AlgHom.snd F C₁ C₂).comp P.toAlgHom

def QuadraticProdEquiv (a b : F) (P : C ≃ₐ[F] C₁ × C₂) : QuadraticBaseChange₂ a b C ≃ₐ[F] QuadraticBaseChange₂ a b C₁ × QuadraticBaseChange₂ a b C₂ :=
  AlgEquiv.ofBijective ((quadraticBaseChangeMap a b (pr1 P)).prod (quadraticBaseChangeMap a b (pr2 P))) (by
    constructor
    · intro x y hxy
      have e1 := congrArg Prod.fst hxy
      have e2 := congrArg Prod.snd hxy
      have r1 : (P x.re).1 = (P y.re).1 := congrArg QuadraticAlgebra.re e1
      have r2 : (P x.re).2 = (P y.re).2 := congrArg QuadraticAlgebra.re e2
      have i1 : (P x.im).1 = (P y.im).1 := congrArg QuadraticAlgebra.im e1
      have i2 : (P x.im).2 = (P y.im).2 := congrArg QuadraticAlgebra.im e2
      exact QuadraticAlgebra.ext (P.injective (Prod.ext r1 r2)) (P.injective (Prod.ext i1 i2))
    · rintro ⟨x, y⟩
      refine ⟨⟨P.symm (x.re, y.re), P.symm (x.im, y.im)⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · ext
        · show (P (P.symm (x.re, y.re))).1 = x.re
          simp
        · show (P (P.symm (x.im, y.im))).1 = x.im
          simp
      · ext
        · show (P (P.symm (x.re, y.re))).2 = y.re
          simp
        · show (P (P.symm (x.im, y.im))).2 = y.im
          simp)

theorem fst_QP_eq_qmap (P : C ≃ₐ[F] C₁ × C₂) (z : QuadraticBaseChange₂ a b C) : (QuadraticProdEquiv a b P z).1 = quadraticBaseChangeMap a b (pr1 P) z := rfl
theorem snd_QP_eq_qmap (P : C ≃ₐ[F] C₁ × C₂) (z : QuadraticBaseChange₂ a b C) : (QuadraticProdEquiv a b P z).2 = quadraticBaseChangeMap a b (pr2 P) z := rfl

theorem QP_map_star (P : C ≃ₐ[F] C₁ × C₂) (z : QuadraticBaseChange₂ a b C) :
    QuadraticProdEquiv a b P (star z) = (star (QuadraticProdEquiv a b P z).1, star (QuadraticProdEquiv a b P z).2) :=
  Prod.ext (quadraticBaseChangeMap_star _ _) (quadraticBaseChangeMap_star _ _)

theorem star_QP_symm (P : C ≃ₐ[F] C₁ × C₂) (x : QuadraticBaseChange₂ a b C₁) (y : QuadraticBaseChange₂ a b C₂) :
    star ((QuadraticProdEquiv a b P).symm (x, y)) = (QuadraticProdEquiv a b P).symm (star x, star y) := by
  apply (QuadraticProdEquiv a b P).injective
  rw [QP_map_star]; simp

theorem TT_iff (P : C ≃ₐ[F] C₁ × C₂) (t : (QuadraticBaseChange₂ a b C)ˣ) :
    t ∈ TT a b C ↔ (uE (QuadraticProdEquiv a b P) t).1 ∈ TT a b C₁ ∧ (uE (QuadraticProdEquiv a b P) t).2 ∈ TT a b C₂ := by
  refine mem_closure_iff_fst_and_snd_mem_closure (uE (QuadraticProdEquiv a b P)) ?_ ?_ ?_ t
  · intro t ht
    have e := congrArg (QuadraticProdEquiv a b P) ht
    rw [map_mul, QP_map_star, map_one] at e
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · intro s hs
    show star _ * _ = 1
    rw [coe_uE_symm, star_QP_symm]
    apply (QuadraticProdEquiv a b P).injective
    rw [map_mul, map_one]
    simp only [AlgEquiv.apply_symm_apply]
    refine Prod.ext hs ?_
    simp
  · intro s hs
    show star _ * _ = 1
    rw [coe_uE_symm, star_QP_symm]
    apply (QuadraticProdEquiv a b P).injective
    rw [map_mul, map_one]
    simp only [AlgEquiv.apply_symm_apply]
    refine Prod.ext ?_ hs
    simp

theorem T0_iff (P : C ≃ₐ[F] C₁ × C₂) (t : (QuadraticBaseChange₂ a b C)ˣ) :
    t ∈ T0 a b C ↔ (uE (QuadraticProdEquiv a b P) t).1 ∈ T0 a b C₁ ∧ (uE (QuadraticProdEquiv a b P) t).2 ∈ T0 a b C₂ := by
  refine mem_closure_iff_fst_and_snd_mem_closure (uE (QuadraticProdEquiv a b P)) ?_ ?_ ?_ t
  · rintro t ⟨ht, hi⟩
    have e := congrArg (QuadraticProdEquiv a b P) ht
    rw [map_mul, QP_map_star, map_one] at e
    exact ⟨⟨congrArg Prod.fst e, int_map ((AlgHom.fst F _ _).comp (QuadraticProdEquiv a b P).toAlgHom) hi⟩,
      ⟨congrArg Prod.snd e, int_map ((AlgHom.snd F _ _).comp (QuadraticProdEquiv a b P).toAlgHom) hi⟩⟩
  · rintro s ⟨hs, hi⟩
    refine ⟨?_, ?_⟩
    · rw [coe_uE_symm, star_QP_symm]
      apply (QuadraticProdEquiv a b P).injective
      rw [map_mul, map_one]
      simp only [AlgEquiv.apply_symm_apply]
      refine Prod.ext hs ?_
      simp
    · rw [coe_uE_symm]
      exact int_map (QuadraticProdEquiv a b P).symm.toAlgHom (int_pair hi isIntegral_one)
  · rintro s ⟨hs, hi⟩
    refine ⟨?_, ?_⟩
    · rw [coe_uE_symm, star_QP_symm]
      apply (QuadraticProdEquiv a b P).injective
      rw [map_mul, map_one]
      simp only [AlgEquiv.apply_symm_apply]
      refine Prod.ext ?_ hs
      simp
    · rw [coe_uE_symm]
      exact int_map (QuadraticProdEquiv a b P).symm.toAlgHom (int_pair isIntegral_one hi)

def uT (P : C ≃ₐ[F] C₁ × C₂) : TT a b C ≃* TT a b C₁ × TT a b C₂ := restr (uE (QuadraticProdEquiv a b P)) _ _ _ (TT_iff P)

theorem sub_iff (P : C ≃ₐ[F] C₁ × C₂) (g : TT a b C) : g ∈ (T0 a b C).subgroupOf (TT a b C) ↔
    (uT P g).1 ∈ (T0 a b C₁).subgroupOf (TT a b C₁) ∧ (uT P g).2 ∈ (T0 a b C₂).subgroupOf (TT a b C₂) :=
  T0_iff P g.1

abbrev QuadraticProdLinearEquiv (a b : F) (P : C ≃ₐ[F] C₁ × C₂) : QuadraticBaseChange₂ a b C ≃ₗ[F] QuadraticBaseChange₂ a b C₁ × QuadraticBaseChange₂ a b C₂ := (QuadraticProdEquiv a b P).toLinearEquiv

theorem unitaryOrbitalIntegral_prod_mul [FiniteDimensional F (QuadraticBaseChange₂ a b C₁)] [FiniteDimensional F (QuadraticBaseChange₂ a b C₂)] (P : C ≃ₐ[F] C₁ × C₂)
    {φ₁ : QuadraticBaseChange₂ a b C₁ → ℂ} {φ₂ : QuadraticBaseChange₂ a b C₂ → ℂ} (s1 : IsSchwartzBruhat₄ (F := F) φ₁) (s2 : IsSchwartzBruhat₄ (F := F) φ₂)
    (i1 : IsCompactTorusInvariant (F := F) φ₁) (i2 : IsCompactTorusInvariant (F := F) φ₂) (w : (QuadraticBaseChange₂ a b C)ˣ) :
    UnitaryTorusOrbitalIntegral (tn (QuadraticProdLinearEquiv a b P) φ₁ φ₂) (w : QuadraticBaseChange₂ a b C) =
      UnitaryTorusOrbitalIntegral φ₁ (((uE (QuadraticProdEquiv a b P) w).1 : (QuadraticBaseChange₂ a b C₁)ˣ) : QuadraticBaseChange₂ a b C₁) * UnitaryTorusOrbitalIntegral φ₂ (((uE (QuadraticProdEquiv a b P) w).2 : (QuadraticBaseChange₂ a b C₂)ˣ) : QuadraticBaseChange₂ a b C₂) := by
  simp only [unitaryOrbitalIntegral_eq_cosetSum]
  refine QS_prod_of_eq_mul (uT P) (sub_iff P) (RI_of_invU i1 _) (RI_of_invU i2 _) (fun g => ?_) (fin_u s1 _) (fin_u s2 _)
  unfold sU tn
  have e : QuadraticProdLinearEquiv a b P (((g : (QuadraticBaseChange₂ a b C)ˣ) : QuadraticBaseChange₂ a b C) * w) = QuadraticProdEquiv a b P ((g : (QuadraticBaseChange₂ a b C)ˣ) : QuadraticBaseChange₂ a b C) * QuadraticProdEquiv a b P (w : QuadraticBaseChange₂ a b C) :=
    map_mul (QuadraticProdEquiv a b P) _ _
  rw [e]; rfl

variable (lam : C →ₗ[F] F)

theorem fst_quadraticTrace (P : C ≃ₐ[F] C₁ × C₂) (z : QuadraticBaseChange₂ a b C) : pr1 P (trB z) = trB (quadraticBaseChangeMap a b (pr1 P) z) := by
  have : pr1 P (2 : C) = 2 := map_ofNat _ 2
  simp [trB, AlgHom.commutes, re_qmap, im_qmap, this]

theorem snd_quadraticTrace (P : C ≃ₐ[F] C₁ × C₂) (z : QuadraticBaseChange₂ a b C) : pr2 P (trB z) = trB (quadraticBaseChangeMap a b (pr2 P) z) := by
  have : pr2 P (2 : C) = 2 := map_ofNat _ 2
  simp [trB, AlgHom.commutes, re_qmap, im_qmap, this]

theorem quadraticBaseChangeMap_mk (f : C →ₐ[F] C₁) (h : C) : quadraticBaseChangeMap a b f (⟨h, 0⟩ : QuadraticBaseChange₂ a b C) = ⟨f h, 0⟩ := by
  ext <;> simp [re_qmap, im_qmap]

theorem bU_fst_add_bU_snd_eq (P : C ≃ₐ[F] C₁ × C₂) (h : C) (x y : QuadraticBaseChange₂ a b C) :
    bU (l1 P lam) (pr1 P h) (QuadraticProdLinearEquiv a b P x).1 (QuadraticProdLinearEquiv a b P y).1 + bU (l2 P lam) (pr2 P h) (QuadraticProdLinearEquiv a b P x).2 (QuadraticProdLinearEquiv a b P y).2 =
      bU lam h x y := by
  unfold bU
  rw [lam_split P lam (trB ((⟨h, 0⟩ : QuadraticBaseChange₂ a b C) * star x * y))]
  have e1 : (P (trB ((⟨h, 0⟩ : QuadraticBaseChange₂ a b C) * star x * y))).1 = pr1 P (trB ((⟨h, 0⟩ : QuadraticBaseChange₂ a b C) * star x * y)) := rfl
  have e2 : (P (trB ((⟨h, 0⟩ : QuadraticBaseChange₂ a b C) * star x * y))).2 = pr2 P (trB ((⟨h, 0⟩ : QuadraticBaseChange₂ a b C) * star x * y)) := rfl
  rw [e1, e2, fst_quadraticTrace, snd_quadraticTrace, map_mul, map_mul, map_mul, map_mul, quadraticBaseChangeMap_mk, quadraticBaseChangeMap_mk, quadraticBaseChangeMap_star, quadraticBaseChangeMap_star]
  rfl
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F] {a b : F}
section gen
variable {V V₁ V₂ : Type} [AddCommGroup V] [Module F V] [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [FiniteDimensional F V] [FiniteDimensional F V₁] [FiniteDimensional F V₂]
  {B : LinearMap.BilinForm F V} {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}

theorem fourier_sum_tensor (g : V ≃ₗ[F] V₁ × V₂) (hB : ∀ x y, bp B₁ B₂ (g x) (g y) = B x y) (h : IsSymmNondegenerate B) (h1 : IsSymmNondegenerate B₁) (h2 : IsSymmNondegenerate B₂)
    {ϖ : F} {ψ : AddChar F ℂ} (hψ : HasUnitConductor₂ ϖ ψ) {ι : Type} (T : Finset ι) (Φ₁ : ι → V₁ → ℂ) (Φ₂ : ι → V₂ → ℂ)
    (k1 : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (Φ₁ i)) (k2 : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (Φ₂ i)) :
    four (bf B) ψ (fun z => ∑ i ∈ T, 1 * tn g (Φ₁ i) (Φ₂ i) z) =
      fun z => ∑ i ∈ T, 1 * tn g (four (bf B₁) ψ (Φ₁ i)) (four (bf B₂) ψ (Φ₂ i)) z := by
  funext y
  rw [four_sum h hψ T (fun i z => 1 * tn g (Φ₁ i) (Φ₂ i) z) (fun i hi => schwartzBruhat_smul _ (schwartzBruhat_tensor g (k1 i hi) (k2 i hi))) y]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [four_smul h hψ 1 (schwartzBruhat_tensor g (k1 i hi) (k2 i hi)) y, fourier_tensor g hB h h1 h2 hψ (k1 i hi) (k2 i hi) y]
end gen

variable {C C₁ C₂ : Type} [CommRing C] [Algebra F C] [CommRing C₁] [Algebra F C₁] [CommRing C₂] [Algebra F C₂]

def nU (w : (QuadraticBaseChange₂ a b C)ˣ) : Cˣ := Units.map (QuadraticAlgebra.norm : QuadraticBaseChange₂ a b C →* C) w

theorem coe_normUnit₂ (w : (QuadraticBaseChange₂ a b C)ˣ) : (nU w : C) = QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b C) := rfl

theorem fst_uE_nU (P : C ≃ₐ[F] C₁ × C₂) (w : (QuadraticBaseChange₂ a b C)ˣ) : (uE P (nU w)).1 = nU (uE (QuadraticProdEquiv a b P) w).1 :=
  Units.ext (map_norm_eq_norm_qmap (pr1 P) (w : QuadraticBaseChange₂ a b C))

theorem snd_uE_nU (P : C ≃ₐ[F] C₁ × C₂) (w : (QuadraticBaseChange₂ a b C)ˣ) : (uE P (nU w)).2 = nU (uE (QuadraticProdEquiv a b P) w).2 :=
  Units.ext (map_norm_eq_norm_qmap (pr2 P) (w : QuadraticBaseChange₂ a b C))

variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}

theorem Mt_tn_of_schwartz [FiniteDimensional F C] [FiniteDimensional F C₁] [FiniteDimensional F C₂]
    [FiniteDimensional F (QuadraticBaseChange₂ a b C₁)] [FiniteDimensional F (QuadraticBaseChange₂ a b C₂)] [FiniteDimensional F (QuadraticBaseChange₂ a b C)]
    (h : LF F q ϖ) (P : C ≃ₐ[F] C₁ × C₂) (lam : C →ₗ[F] F) (u : Cˣ) {ι : Type} (T : Finset ι)
    (x₁ : ι → C₁ × C₁ → ℂ) (x₂ : ι → C₂ × C₂ → ℂ) (y₁ : ι → QuadraticBaseChange₂ a b C₁ → ℂ) (y₂ : ι → QuadraticBaseChange₂ a b C₂ → ℂ)
    (sx₁ : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (x₁ i)) (sx₂ : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (x₂ i))
    (sy₁ : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (y₁ i)) (sy₂ : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (y₂ i))
    (ix₁ : ∀ i ∈ T, IsIntegralUnitInvariant (F := F) (x₁ i)) (ix₂ : ∀ i ∈ T, IsIntegralUnitInvariant (F := F) (x₂ i))
    (iy₁ : ∀ i ∈ T, IsCompactTorusInvariant (F := F) (y₁ i)) (iy₂ : ∀ i ∈ T, IsCompactTorusInvariant (F := F) (y₂ i))
    (m₁ : ∀ i ∈ T, OrbitalIntegralsMatch₂ ϖ (l1 P lam) (((uE P u).1 : C₁ˣ) : C₁) (x₁ i) (y₁ i))
    (m₂ : ∀ i ∈ T, OrbitalIntegralsMatch₂ ϖ (l2 P lam) (((uE P u).2 : C₂ˣ) : C₂) (x₂ i) (y₂ i)) :
    OrbitalIntegralsMatch₂ ϖ lam (u : C) (fun z => ∑ i ∈ T, 1 * tn (prodProdSplitEquiv P) (x₁ i) (x₂ i) z)
      (fun z => ∑ i ∈ T, 1 * tn (QuadraticProdLinearEquiv a b P) (y₁ i) (y₂ i) z) := by
  refine ⟨fun w => ?_, fun c hc => ?_⟩
  · have e : (u : C) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b C) = ((u * nU w : Cˣ) : C) := rfl
    rw [e, linearOrbitalIntegral_sum ϖ T _ _ (fun i hi => schwartzBruhat_tensor _ (sx₁ i hi) (sx₂ i hi)),
      unitaryOrbitalIntegral_sum T _ _ (fun i hi => schwartzBruhat_tensor _ (sy₁ i hi) (sy₂ i hi)) w]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← linearTensor_eq_tensor, linearOrbitalIntegral_prod_mul h P (sx₁ i hi) (sx₂ i hi) (ix₁ i hi) (ix₂ i hi),
      unitaryOrbitalIntegral_prod_mul P (sy₁ i hi) (sy₂ i hi) (iy₁ i hi) (iy₂ i hi) w, map_mul]
    simp only [Prod.fst_mul, Prod.snd_mul, fst_uE_nU, snd_uE_nU]
    rw [← (m₁ i hi).1, ← (m₂ i hi).1]
    rfl
  · rw [linearOrbitalIntegral_sum ϖ T _ _ (fun i hi => schwartzBruhat_tensor _ (sx₁ i hi) (sx₂ i hi))]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← linearTensor_eq_tensor, linearOrbitalIntegral_prod_mul h P (sx₁ i hi) (sx₂ i hi) (ix₁ i hi) (ix₂ i hi)]
    by_cases e1 : ∃ w : (QuadraticBaseChange₂ a b C₁)ˣ, (((uE P c).1 : C₁ˣ) : C₁) = ((uE P u).1 : C₁ˣ) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b C₁)
    · by_cases e2 : ∃ w : (QuadraticBaseChange₂ a b C₂)ˣ, (((uE P c).2 : C₂ˣ) : C₂) = ((uE P u).2 : C₂ˣ) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b C₂)
      · exfalso
        obtain ⟨w₁, h1⟩ := e1
        obtain ⟨w₂, h2⟩ := e2
        apply hc
        refine ⟨(uE (QuadraticProdEquiv a b P)).symm (w₁, w₂), ?_⟩
        have ew := (uE (QuadraticProdEquiv a b P)).apply_symm_apply (w₁, w₂)
        have n1 := fst_uE_nU P ((uE (QuadraticProdEquiv a b P)).symm (w₁, w₂))
        have n2 := snd_uE_nU P ((uE (QuadraticProdEquiv a b P)).symm (w₁, w₂))
        rw [ew] at n1 n2
        have k : (uE P c) = uE P (u * nU ((uE (QuadraticProdEquiv a b P)).symm (w₁, w₂))) := by
          rw [map_mul]
          refine Prod.ext (Units.ext ?_) (Units.ext ?_)
          · simp only [Prod.fst_mul, n1]; exact h1
          · simp only [Prod.snd_mul, n2]; exact h2
        have k2 := (uE P).injective k
        rw [k2]; rfl
      · rw [(m₂ i hi).2 _ e2, mul_zero, mul_zero]
    · rw [(m₁ i hi).2 _ e1, zero_mul, mul_zero]

def Tr (q : ℕ) (ϖ a b : F) (lam : C →ₗ[F] F) (ψ : AddChar F ℂ) : Prop := ∀ h : Cˣ, ∀ φ : QuadraticBaseChange₂ a b C → ℂ, IsSchwartzBruhat₄ (F := F) φ → IsCompactTorusInvariant (F := F) φ →
  ∃ Ψ : C × C → ℂ, IsSchwartzBruhat₄ (F := F) Ψ ∧ IsIntegralUnitInvariant (F := F) Ψ ∧ OrbitalIntegralsMatch₂ ϖ lam h Ψ φ ∧
    OrbitalIntegralsMatch₂ ϖ lam h (four (splitPairing lam) ψ Ψ) (fun x => (eps (a := a) (b := b) q lam h : ℂ) * four (bU lam h) ψ φ x)

theorem inv_pull_u (P : C ≃ₐ[F] C₁ × C₂) {φ : QuadraticBaseChange₂ a b C → ℂ} (hI : IsCompactTorusInvariant (F := F) φ) {t : (QuadraticBaseChange₂ a b C)ˣ} (ht : t ∈ T0 a b C)
    (v : QuadraticBaseChange₂ a b C₁ × QuadraticBaseChange₂ a b C₂) :
    φ ((QuadraticProdLinearEquiv a b P).symm ((((uE (QuadraticProdEquiv a b P) t).1 : (QuadraticBaseChange₂ a b C₁)ˣ) : QuadraticBaseChange₂ a b C₁) * v.1, (((uE (QuadraticProdEquiv a b P) t).2 : (QuadraticBaseChange₂ a b C₂)ˣ) : QuadraticBaseChange₂ a b C₂) * v.2)) =
      φ ((QuadraticProdLinearEquiv a b P).symm v) := by
  have e : QuadraticProdLinearEquiv a b P ((t : QuadraticBaseChange₂ a b C) * (QuadraticProdLinearEquiv a b P).symm v) =
      ((((uE (QuadraticProdEquiv a b P) t).1 : (QuadraticBaseChange₂ a b C₁)ˣ) : QuadraticBaseChange₂ a b C₁) * v.1, (((uE (QuadraticProdEquiv a b P) t).2 : (QuadraticBaseChange₂ a b C₂)ˣ) : QuadraticBaseChange₂ a b C₂) * v.2) := by
    have : QuadraticProdLinearEquiv a b P ((t : QuadraticBaseChange₂ a b C) * (QuadraticProdLinearEquiv a b P).symm v) = QuadraticProdEquiv a b P (t : QuadraticBaseChange₂ a b C) * QuadraticProdLinearEquiv a b P ((QuadraticProdLinearEquiv a b P).symm v) :=
      map_mul (QuadraticProdEquiv a b P) _ _
    rw [this, LinearEquiv.apply_symm_apply]; rfl
  rw [← e, LinearEquiv.symm_apply_apply]
  exact hI t ht _

theorem inv_sl_u (P : C ≃ₐ[F] C₁ × C₂) {φ : QuadraticBaseChange₂ a b C → ℂ} (hI : IsCompactTorusInvariant (F := F) φ) (y : QuadraticBaseChange₂ a b C₂) :
    IsCompactTorusInvariant (F := F) (sl (fun v => φ ((QuadraticProdLinearEquiv a b P).symm v)) y) := by
  intro t ht x
  have hu : (uE (QuadraticProdEquiv a b P)).symm (t, 1) ∈ T0 a b C := (T0_iff P _).2 (by simp [ht, one_mem])
  have := inv_pull_u P hI hu (x, y)
  simpa [sl] using this

theorem unitaryInvariant_prod_factor (P : C ≃ₐ[F] C₁ × C₂) {φ : QuadraticBaseChange₂ a b C → ℂ} (hI : IsCompactTorusInvariant (F := F) φ) (f : QuadraticBaseChange₂ a b C₁ → ℂ) :
    IsCompactTorusInvariant (F := F) (gf (fun v => φ ((QuadraticProdLinearEquiv a b P).symm v)) f) := by
  intro t ht y
  have hu : (uE (QuadraticProdEquiv a b P)).symm (1, t) ∈ T0 a b C := (T0_iff P _).2 (by simp [ht, one_mem])
  have : sl (fun v => φ ((QuadraticProdLinearEquiv a b P).symm v)) ((t : QuadraticBaseChange₂ a b C₂) * y) = sl (fun v => φ ((QuadraticProdLinearEquiv a b P).symm v)) y := by
    funext x
    have := inv_pull_u P hI hu (x, y)
    simpa [sl] using this
  simp only [gf, this]

theorem w2_step [FiniteDimensional F C] [FiniteDimensional F C₁] [FiniteDimensional F C₂]
    [FiniteDimensional F (QuadraticBaseChange₂ a b C₁)] [FiniteDimensional F (QuadraticBaseChange₂ a b C₂)] [FiniteDimensional F (QuadraticBaseChange₂ a b C)]
    (h : LF F q ϖ) (hψ : HasUnitConductor₂ ϖ ψ) (P : C ≃ₐ[F] C₁ × C₂) {lam : C →ₗ[F] F} (hb : LatticeVolumeRatio.Good (splitPairing lam))
    (hb₁ : LatticeVolumeRatio.Good (splitPairing (l1 P lam))) (hb₂ : LatticeVolumeRatio.Good (splitPairing (l2 P lam)))
    (hu : ∀ u : Cˣ, LatticeVolumeRatio.Good (bU (a := a) (b := b) lam (u : C)))
    (hu₁ : ∀ u : C₁ˣ, LatticeVolumeRatio.Good (bU (a := a) (b := b) (l1 P lam) (u : C₁)))
    (hu₂ : ∀ u : C₂ˣ, LatticeVolumeRatio.Good (bU (a := a) (b := b) (l2 P lam) (u : C₂)))
    (hs₁ : ∀ Φ : C₁ × C₁ → ℂ, IsSchwartzBruhat₄ (F := F) Φ → IsSchwartzBruhat₄ (F := F) (four (splitPairing (l1 P lam)) ψ Φ))
    (hs₂ : ∀ Φ : C₂ × C₂ → ℂ, IsSchwartzBruhat₄ (F := F) Φ → IsSchwartzBruhat₄ (F := F) (four (splitPairing (l2 P lam)) ψ Φ))
    (hv₁ : ∀ (u : C₁ˣ) (φ : QuadraticBaseChange₂ a b C₁ → ℂ), IsSchwartzBruhat₄ (F := F) φ → IsSchwartzBruhat₄ (F := F) (four (bU (l1 P lam) (u : C₁)) ψ φ))
    (hv₂ : ∀ (u : C₂ˣ) (φ : QuadraticBaseChange₂ a b C₂ → ℂ), IsSchwartzBruhat₄ (F := F) φ → IsSchwartzBruhat₄ (F := F) (four (bU (l2 P lam) (u : C₂)) ψ φ))
    (he : ∀ u : Cˣ, eps (a := a) (b := b) q lam (u : C) =
      eps (a := a) (b := b) q (l1 P lam) ((uE P u).1 : C₁ˣ) * eps (a := a) (b := b) q (l2 P lam) ((uE P u).2 : C₂ˣ))
    (t₁ : Tr q ϖ a b (l1 P lam) ψ) (t₂ : Tr q ϖ a b (l2 P lam) ψ) : Tr q ϖ a b lam ψ := by
  intro u φ hS hI
  have hBg : ∀ x y, bp hb₁.form hb₂.form (prodProdSplitEquiv P x) (prodProdSplitEquiv P y) = hb.form x y := fun x y => by
    rw [bp_apply_eq_add]; exact splitPairing_prod_add P lam x y
  have hBu : ∀ x y, bp (hu₁ (uE P u).1).form (hu₂ (uE P u).2).form (QuadraticProdLinearEquiv a b P x) (QuadraticProdLinearEquiv a b P y) = (hu u).form x y := fun x y => by
    rw [bp_apply_eq_add]; exact bU_fst_add_bU_snd_eq lam P (u : C) x y
  obtain ⟨T, hT, hφ⟩ := dec (QuadraticProdLinearEquiv a b P) hS
  set G := gf (fun v => φ ((QuadraticProdLinearEquiv a b P).symm v))
  have sf : ∀ f ∈ T, IsSchwartzBruhat₄ (F := F) f := fun f hf => (hT f hf).1
  have sg : ∀ f ∈ T, IsSchwartzBruhat₄ (F := F) (G f) := fun f hf => (hT f hf).2.1
  have jf : ∀ f ∈ T, IsCompactTorusInvariant (F := F) f := fun f hf => by
    obtain ⟨y, rfl⟩ := (hT f hf).2.2
    exact inv_sl_u P hI y
  have jg : ∀ f ∈ T, IsCompactTorusInvariant (F := F) (G f) := fun f hf => unitaryInvariant_prod_factor P hI f
  choose! X hX using fun f (hf : f ∈ T) => t₁ (uE P u).1 f (sf f hf) (jf f hf)
  choose! Y hY using fun f (hf : f ∈ T) => t₂ (uE P u).2 (G f) (sg f hf) (jg f hf)
  have sX := fun f hf => (hX f hf).1
  have sY := fun f hf => (hY f hf).1
  have iX := fun f hf => (hX f hf).2.1
  have iY := fun f hf => (hY f hf).2.1
  set ε₁ : ℂ := (eps (a := a) (b := b) q (l1 P lam) ((uE P u).1 : C₁ˣ) : ℂ) with hε₁
  set ε₂ : ℂ := (eps (a := a) (b := b) q (l2 P lam) ((uE P u).2 : C₂ˣ) : ℂ) with hε₂
  let f₄ : (QuadraticBaseChange₂ a b C₁ → ℂ) → QuadraticBaseChange₂ a b C₁ → ℂ := fun f x => ε₁ * four (bU (l1 P lam) ((uE P u).1 : C₁ˣ)) ψ f x
  let g₄ : (QuadraticBaseChange₂ a b C₁ → ℂ) → QuadraticBaseChange₂ a b C₂ → ℂ := fun f x => ε₂ * four (bU (l2 P lam) ((uE P u).2 : C₂ˣ)) ψ (G f) x
  have sF : ∀ f ∈ T, IsSchwartzBruhat₄ (F := F) (f₄ f) := fun f hf => schwartzBruhat_smul _ (hv₁ _ _ (sf f hf))
  have sG' : ∀ f ∈ T, IsSchwartzBruhat₄ (F := F) (g₄ f) := fun f hf => schwartzBruhat_smul _ (hv₂ _ _ (sg f hf))
  have iF : ∀ f ∈ T, IsCompactTorusInvariant (F := F) (f₄ f) := fun f hf t ht w => by
    simp only [f₄]
    rw [inv_four_u (hu₁ (uE P u).1) hψ (sf f hf) (jf f hf) t ht w]
  have iG : ∀ f ∈ T, IsCompactTorusInvariant (F := F) (g₄ f) := fun f hf t ht w => by
    simp only [g₄]
    rw [inv_four_u (hu₂ (uE P u).2) hψ (sg f hf) (jg f hf) t ht w]
  refine ⟨fun z => ∑ f ∈ T, 1 * tn (prodProdSplitEquiv P) (X f) (Y f) z, schwartzBruhat_sum T _ fun f hf => schwartzBruhat_smul _ (schwartzBruhat_tensor _ (sX f hf) (sY f hf)),
    inv_sum T _ _ fun f hf => invariant_tensor P (iX f hf) (iY f hf), ?_, ?_⟩
  · have := Mt_tn_of_schwartz h P lam u T X Y (fun f => f) G sX sY sf sg iX iY jf jg (fun f hf => (hX f hf).2.2.1) (fun f hf => (hY f hf).2.2.1)
    rw [← hφ] at this
    exact this
  · have e4 := fourier_sum_tensor (prodProdSplitEquiv P) hBg (isSymmNondegenerate_form hb) (isSymmNondegenerate_form hb₁) (isSymmNondegenerate_form hb₂) hψ T X Y sX sY
    rw [bf_form_eq_self, bf_form_eq_self, bf_form_eq_self] at e4
    rw [e4]
    have e5 : (fun x => (eps (a := a) (b := b) q lam (u : C) : ℂ) * four (bU lam (u : C)) ψ φ x) =
        fun z => ∑ f ∈ T, 1 * tn (QuadraticProdLinearEquiv a b P) (f₄ f) (g₄ f) z := by
      have e6 := fourier_sum_tensor (QuadraticProdLinearEquiv a b P) hBu (isSymmNondegenerate_form (hu u)) (isSymmNondegenerate_form (hu₁ _)) (isSymmNondegenerate_form (hu₂ _)) hψ T (fun f => f) G sf sg
      rw [← hφ, bf_form_eq_self, bf_form_eq_self, bf_form_eq_self] at e6
      rw [e6]
      funext z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [tn, f₄, g₄, he u, hε₁, hε₂]
      push_cast
      ring
    rw [e5]
    exact Mt_tn_of_schwartz h P lam u T _ _ f₄ g₄ (fun f hf => hs₁ _ (sX f hf)) (fun f hf => hs₂ _ (sY f hf)) sF sG'
      (fun f hf => inv_four_gl hb₁ hψ (sX f hf) (iX f hf)) (fun f hf => inv_four_gl hb₂ hψ (sY f hf) (iY f hf)) iF iG
      (fun f hf => (hX f hf).2.2.2) (fun f hf => (hY f hf).2.2.2)
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F] {a b : F} {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]

theorem card_res (h : LF F q ϖ) : Nat.card (oF F ⧸ Ideal.span {pO h}) = q := by
  haveI := h.ultra
  obtain ⟨s, hs, h1, h2, h3⟩ := h.card
  let f : s → oF F ⧸ Ideal.span {pO h} := fun y => Ideal.Quotient.mk _ ⟨y.1, (mem_integers_iff_norm_le_one₁₇ _).2 (h1 _ y.2)⟩
  have fb : Function.Bijective f := by
    constructor
    · intro x y hxy
      have e := Ideal.Quotient.eq.1 hxy
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 e
      have e2 : (c : F) * ϖ = (x : F) - y := congrArg Subtype.val hc
      have hn : ‖(x : F) - y‖ < 1 := by
        rw [← e2, norm_mul]
        calc ‖(c : F)‖ * ‖ϖ‖ ≤ 1 * ‖ϖ‖ := mul_le_mul_of_nonneg_right ((mem_integers_iff_norm_le_one₁₇ _).1 c.2) (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact h.lt
      exact Subtype.ext (h2 _ x.2 _ y.2 hn)
    · intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨y, hy, hxy⟩ := h3 x ((mem_integers_iff_norm_le_one₁₇ _).1 x.2)
      refine ⟨⟨y, hy⟩, ?_⟩
      show Ideal.Quotient.mk _ _ = _
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
      have hle := h.disc _ hxy
      have hm : ((y : F) - x) / ϖ ∈ oF F := (mem_integers_iff_norm_le_one₁₇ _).2 (by
        rw [norm_div, norm_sub_rev, div_le_one (norm_pos_iff.2 h.ne)]; exact hle)
      refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
      show ((y : F) - x) / ϖ * ϖ = y - x
      field_simp [h.ne]
  rw [← Nat.card_congr (Equiv.ofBijective f fb), Nat.card_eq_fintype_card, Fintype.card_coe, hs]

theorem one_lt_q (h : LF F q ϖ) : 1 < q := by
  haveI := finite_quotient_span_uniformizer h
  haveI : Nontrivial (oF F ⧸ Ideal.span {pO h}) :=
    Ideal.Quotient.nontrivial_iff.2 (by
      rw [Ne, Ideal.span_singleton_eq_top]; exact (irr h).not_isUnit)
  rw [← card_res h]
  exact Finite.one_lt_card

theorem one_step (h : LF F q ϖ) {N : Submodule (oF F) V} {y : V} (hy : y ∉ N) (hp : ϖ • y ∈ N) :
    ix (N ⊔ Sp (F := F) {y}) N = q := by
  haveI := h.ultra
  set N₁ := N ⊔ Sp (F := F) {y}
  have hyN : y ∈ N₁ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  let f : oF F →ₗ[oF F] N₁ ⧸ N.comap N₁.subtype := (N.comap N₁.subtype).mkQ ∘ₗ LinearMap.toSpanSingleton (oF F) N₁ ⟨y, hyN⟩
  have fa : ∀ α : oF F, f α = Submodule.Quotient.mk ⟨α • y, N₁.smul_mem _ hyN⟩ := fun α => rfl
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨⟨n₁, hn₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hn₁
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hm
    refine ⟨α, ?_⟩
    rw [fa, Submodule.Quotient.eq]
    show α • y - (n + α • y) ∈ N
    have : α • y - (n + α • y) = -n := by abel
    rw [this]; exact N.neg_mem hn
  have hk : LinearMap.ker f = Ideal.span {pO h} := by
    ext α
    rw [LinearMap.mem_ker, fa, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
    show α • y ∈ N ↔ _
    constructor
    · intro hα
      by_contra hc
      have hn : ‖(α : F)‖ = 1 := by
        by_contra hne
        have h1 : ‖(α : F)‖ < 1 := lt_of_le_of_ne ((mem_integers_iff_norm_le_one₁₇ _).1 α.2) hne
        have h2 := h.disc _ h1
        have hm : (α : F) / ϖ ∈ oF F := (mem_integers_iff_norm_le_one₁₇ _).2 (by
          rw [norm_div, div_le_one (norm_pos_iff.2 h.ne)]; exact h2)
        exact hc ⟨⟨_, hm⟩, Subtype.ext (by
          show (α : F) / ϖ * ϖ = α
          field_simp [h.ne])⟩
      obtain ⟨u, hu⟩ := (isUnit_iff α).2 hn
      apply hy
      have := N.smul_mem ((u⁻¹ : (oF F)ˣ) : oF F) hα
      rw [← hu, smul_smul, Units.inv_mul, one_smul] at this
      exact this
    · rintro ⟨c, rfl⟩
      rw [mul_smul]
      exact N.smul_mem _ hp
  unfold ix
  rw [← card_res h, ← hk]
  exact (Nat.card_congr (f.quotKerEquivOfSurjective hs).toEquiv).symm

theorem quad_aux {Tn n₀ x : V} {c : F} (e3 : Tn + c • (n₀ + c • x) = b • (n₀ + c • x) + a • x) :
    (c ^ 2 - b * c - a) • x = b • n₀ - Tn - c • n₀ := by
  linear_combination (norm := module) e3

theorem latticeIndex_even [FiniteDimensional F V] (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (T : V →ₗ[F] V) (hT : ∀ x, T (T x) = b • T x + a • x)
    {M : Submodule (oF F) V} (hM : Lat (F := F) M) (sM : ∀ x ∈ M, T x ∈ M) :
    ∀ n, ∀ N : Submodule (oF F) V, Lat (F := F) N → N ≤ M → (∀ x ∈ N, T x ∈ N) → ix M N = n → ∃ k, ix M N = q ^ (2 * k) := by
  haveI := h.ultra
  have sm : ∀ (L : Submodule (oF F) V) {c : F} {x : V}, ‖c‖ ≤ 1 → x ∈ L → c • x ∈ L := fun L c x hc hx =>
    L.smul_mem (⟨c, (mem_integers_iff_norm_le_one₁₇ _).2 hc⟩ : oF F) hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hN hNM sN hn
  by_cases hMN : M ≤ N
  · refine ⟨0, ?_⟩
    rw [le_antisymm hMN hNM, LatticeVolumeRatio.latticeIndex_self]; simp
  obtain ⟨x₀, hx₀, hx₀N⟩ := SetLike.not_le_iff_exists.1 hMN
  have hex : ∃ m : ℕ, ϖ ^ m • x₀ ∈ N := LatticeVolumeRatio.pow_mem h hN x₀
  set m := Nat.find hex
  have hm := Nat.find_spec hex
  have hm0 : m ≠ 0 := fun e => hx₀N (by
    have := hm
    rw [show Nat.find hex = 0 from e] at this
    simpa using this)
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hlt : ¬ ϖ ^ m' • x₀ ∈ N := Nat.find_min hex (by rw [show Nat.find hex = m from rfl, hm']; exact Nat.lt_succ_self _)
  set x := ϖ ^ m' • x₀
  have hxM : x ∈ M := sm M (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.lt.le) hx₀
  have hpx : ϖ • x ∈ N := by
    have e : ϖ • x = ϖ ^ m • x₀ := by
      rw [show ϖ • x = (ϖ * ϖ ^ m') • x₀ from smul_smul _ _ _, hm', pow_succ']
    rw [e]; exact hm
  set N₁ := N ⊔ Sp (F := F) {x}
  have hTx : T x ∉ N₁ := by
    intro hc
    obtain ⟨n₀, hn₀, m₀, hm₀, e⟩ := Submodule.mem_sup.1 hc
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm₀
    have hc1 : ‖(c : F)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₇ _).1 c.2
    have ec : c • x = (c : F) • x := rfl
    rw [ec] at e
    have e2 : T (T x) = T n₀ + (c : F) • (n₀ + (c : F) • x) := by
      rw [← e, map_add, map_smul, e]
    have e3 := hT x
    rw [e2, ← e] at e3
    set d := (c : F) ^ 2 - b * c - a with hd
    have hdn : ‖d‖ = 1 := hq.2.2 _ hc1
    have e4 : d • x = b • n₀ - T n₀ - (c : F) • n₀ := quad_aux e3
    have hdx : d • x ∈ N := by
      rw [e4]
      exact N.sub_mem (N.sub_mem (sm N hq.2.1 hn₀) (sN _ hn₀)) (sm N hc1 hn₀)
    have hd0 : d ≠ 0 := by intro e0; rw [e0] at hdn; simp at hdn
    have : x = d⁻¹ • d • x := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
    apply hlt
    rw [this]
    exact sm N (by rw [norm_inv, hdn, inv_one]) hdx
  have hpT : ϖ • T x ∈ N₁ := by
    have : ϖ • T x = T (ϖ • x) := (map_smul T ϖ x).symm
    rw [this]; exact Submodule.mem_sup_left (sN _ hpx)
  set S := N₁ ⊔ Sp (F := F) {T x}
  have c1 : ix N₁ N = q := one_step h hlt hpx
  have c2 : ix S N₁ = q := one_step h hTx hpT
  have l1 : N ≤ N₁ := le_sup_left
  have l2 : N₁ ≤ S := le_sup_left
  have lM1 : N₁ ≤ M := sup_le hNM ((Submodule.span_singleton_le_iff_mem _ _).2 hxM)
  have lM : S ≤ M := sup_le lM1 ((Submodule.span_singleton_le_iff_mem _ _).2 (sM _ hxM))
  have hS : Lat (F := F) S := lat_sup (lat_sup hN (Submodule.fg_span_singleton x)) (Submodule.fg_span_singleton _)
  have sS : ∀ y ∈ S, T y ∈ S := by
    intro y hy
    obtain ⟨y₁, hy₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨n₀, hn₀, m₁, hm₁, rfl⟩ := Submodule.mem_sup.1 hy₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm₁
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hm₂
    have hTxS : T x ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hxS : x ∈ S := l2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have e1 : T (c • x) = c • T x := by
      change T ((c : F) • x) = (c : F) • T x
      rw [map_smul]
    have e2 : T (d • T x) = d • (b • T x + a • x) := by
      change T ((d : F) • T x) = (d : F) • _
      rw [map_smul, hT]
    rw [map_add, map_add, e1, e2]
    exact S.add_mem (S.add_mem (l2 (l1 (sN _ hn₀))) (S.smul_mem _ hTxS))
      (S.smul_mem _ (S.add_mem (sm S hq.2.1 hTxS) (sm S hq.1 hxS)))
  have t1 := ix_eq_mul_of_le_of_le l1 l2
  have t2 := ix_eq_mul_of_le_of_le (l1.trans l2) lM
  rw [c1, c2] at t1
  have q1 := one_lt_q h
  have pS : 0 < ix M S := latticeIndex_pos₂ hM hS
  have hlt2 : ix M S < n := by
    rw [← hn, t2, t1]
    exact lt_mul_of_one_lt_left pS (by nlinarith)
  obtain ⟨k, hk⟩ := ih _ hlt2 S hS lM sS rfl
  refine ⟨k + 1, ?_⟩
  rw [t2, t1, hk]
  ring

theorem eps_sign (k l : ℕ) : (-1 : ℤ) ^ (((2 * k : ℤ) - 2 * l) / 2).natAbs = (-1) ^ (k + l) := by
  have e : ((2 * k : ℤ) - 2 * l) / 2 = (k : ℤ) - l := by omega
  rw [e]
  rcases le_total k l with hl | hl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    have : ((k : ℤ) - (k + d : ℕ)).natAbs = d := by omega
    rw [this, show k + (k + d) = 2 * k + d by ring, pow_add, pow_mul]; simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    have : (((l + d : ℕ) : ℤ) - l).natAbs = d := by omega
    rw [this, show l + d + l = 2 * l + d by ring, pow_add, pow_mul]; simp
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F] {a b : F} {q : ℕ} {ϖ : F}
variable {C C₁ C₂ : Type} [CommRing C] [Algebra F C] [CommRing C₁] [Algebra F C₁] [CommRing C₂] [Algebra F C₂]

theorem mem_quadraticIntegers {x : QuadraticBaseChange₂ a b C} : x ∈ QuadraticIntegralClosure a b C ↔ IsIntegral (oF F) x := Iff.rfl

def om (a b : F) (C : Type) [CommRing C] [Algebra F C] : QuadraticBaseChange₂ a b C := ⟨0, 1⟩

theorem re1 : (1 : QuadraticBaseChange₂ a b C).re = 1 := rfl
theorem im1 : (1 : QuadraticBaseChange₂ a b C).im = 0 := rfl

theorem omega_mul_omega : om a b C * om a b C = b • om a b C + a • (1 : QuadraticBaseChange₂ a b C) := by
  ext
  · simp [om, re1, im1, Algebra.algebraMap_eq_smul_one]
  · simp [om, re1, im1, Algebra.algebraMap_eq_smul_one]

theorem isIntegral_omega (hq : IsUnramifiedQuadratic F a b) : IsIntegral (oF F) (om a b C) := by
  let a₀ : oF F := ⟨a, (mem_integers_iff_norm_le_one₁₇ _).2 hq.1⟩
  let b₀ : oF F := ⟨b, (mem_integers_iff_norm_le_one₁₇ _).2 hq.2.1⟩
  refine ⟨Polynomial.X ^ (1 + 1) - (Polynomial.C b₀ * Polynomial.X + Polynomial.C a₀),
    Polynomial.monic_X_pow_sub (Polynomial.degree_linear_le.trans_lt (by exact_mod_cast Nat.lt_succ_self 1)), ?_⟩
  have e1 : Polynomial.aeval (om a b C) (Polynomial.X ^ (1 + 1) - (Polynomial.C b₀ * Polynomial.X + Polynomial.C a₀)) = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    have : (b₀ • (1 : QuadraticBaseChange₂ a b C)) * om a b C + a₀ • (1 : QuadraticBaseChange₂ a b C) = b • om a b C + a • (1 : QuadraticBaseChange₂ a b C) := by
      rw [smul_mul_assoc, one_mul]; rfl
    rw [this, ← omega_mul_omega, pow_succ, pow_one, sub_self]
  exact e1

theorem star_omega_mem_quadraticIntegers (hq : IsUnramifiedQuadratic F a b) : star (om a b C) ∈ QuadraticIntegralClosure a b C := by
  have e : star (om a b C) = (⟨b, (mem_integers_iff_norm_le_one₁₇ _).2 hq.2.1⟩ : oF F) • (1 : QuadraticBaseChange₂ a b C) - om a b C := by
    have : (⟨b, (mem_integers_iff_norm_le_one₁₇ _).2 hq.2.1⟩ : oF F) • (1 : QuadraticBaseChange₂ a b C) = b • (1 : QuadraticBaseChange₂ a b C) := rfl
    rw [this]
    ext
    · simp [om, re1, im1, Algebra.algebraMap_eq_smul_one]
    · simp [om, re1, im1]
  rw [e]
  exact (QuadraticIntegralClosure a b C).sub_mem ((QuadraticIntegralClosure a b C).smul_mem _ (mem_quadraticIntegers.2 isIntegral_one)) (mem_quadraticIntegers.2 (isIntegral_omega hq))

def Tm (a b : F) (C : Type) [CommRing C] [Algebra F C] : QuadraticBaseChange₂ a b C →ₗ[F] QuadraticBaseChange₂ a b C := LinearMap.mulLeft F (om a b C)

theorem mulOmega_apply (x : QuadraticBaseChange₂ a b C) : Tm a b C x = om a b C * x := rfl

theorem mulOmega_mulOmega (x : QuadraticBaseChange₂ a b C) : Tm a b C (Tm a b C x) = b • Tm a b C x + a • x := by
  simp only [mulOmega_apply]
  rw [← mul_assoc, omega_mul_omega, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

theorem sOB (hq : IsUnramifiedQuadratic F a b) : ∀ x ∈ QuadraticIntegralClosure a b C, Tm a b C x ∈ QuadraticIntegralClosure a b C := fun x hx =>
  mem_quadraticIntegers.2 ((isIntegral_omega hq).mul (mem_quadraticIntegers.1 hx))

theorem sPerp [FiniteDimensional F (QuadraticBaseChange₂ a b C)] (hq : IsUnramifiedQuadratic F a b) {lam : C →ₗ[F] F} {h : C} (hb : LatticeVolumeRatio.Good (bU (a := a) (b := b) lam h)) :
    ∀ y ∈ perp (bU (a := a) (b := b) lam h) (QuadraticIntegralClosure a b C), Tm a b C y ∈ perp (bU (a := a) (b := b) lam h) (QuadraticIntegralClosure a b C) := by
  intro y hy
  have hy' := (mem_perp hb.form _ _).1 hy
  refine (mem_perp hb.form _ _).2 fun x hx => ?_
  have e : hb.form x (Tm a b C y) = hb.form (star (om a b C) * x) y := by
    show bU lam h x (om a b C * y) = bU lam h (star (om a b C) * x) y
    unfold bU
    rw [star_mul, star_star]
    congr 2
    ring
  rw [e]
  exact hy' _ (mem_quadraticIntegers.2 ((mem_quadraticIntegers.1 (star_omega_mem_quadraticIntegers hq)).mul (mem_quadraticIntegers.1 hx)))

theorem latticeIndex_val [FiniteDimensional F (QuadraticBaseChange₂ a b C)] (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {lam : C →ₗ[F] F} {u : C}
    (hb : LatticeVolumeRatio.Good (bU (a := a) (b := b) lam u)) (hO : Lat (F := F) (QuadraticIntegralClosure a b C)) :
    ∃ k l, ix (perp (bU (a := a) (b := b) lam u) (QuadraticIntegralClosure a b C)) (QuadraticIntegralClosure a b C) = q ^ (2 * k) ∧
      ix (QuadraticIntegralClosure a b C) (perp (bU (a := a) (b := b) lam u) (QuadraticIntegralClosure a b C)) = q ^ (2 * l) := by
  have hP : Lat (F := F) (perp (bU (a := a) (b := b) lam u) (QuadraticIntegralClosure a b C)) := lat_perp (isSymmNondegenerate_form hb) hO
  set Pp := perp (bU (a := a) (b := b) lam u) (QuadraticIntegralClosure a b C)
  have sP : ∀ y ∈ Pp, Tm a b C y ∈ Pp := sPerp hq hb
  have sO := sOB (C := C) hq
  obtain ⟨k, hk⟩ := latticeIndex_even h hq (Tm a b C) mulOmega_mulOmega hP sP _ (Pp ⊓ QuadraticIntegralClosure a b C) (lat_inf hP hO) inf_le_left
    (fun x hx => ⟨sP _ hx.1, sO _ hx.2⟩) rfl
  obtain ⟨l, hl⟩ := latticeIndex_even h hq (Tm a b C) mulOmega_mulOmega hO sO _ (QuadraticIntegralClosure a b C ⊓ Pp) (lat_inf hO hP) inf_le_left
    (fun x hx => ⟨sO _ hx.1, sP _ hx.2⟩) rfl
  rw [latticeIndex_inf] at hk hl
  exact ⟨k, l, hk, hl⟩

theorem eps_of (h : LF F q ϖ) {lam : C →ₗ[F] F} {u : C} {k l : ℕ}
    (e1 : ix (perp (bU (a := a) (b := b) lam u) (QuadraticIntegralClosure a b C)) (QuadraticIntegralClosure a b C) = q ^ (2 * k))
    (e2 : ix (QuadraticIntegralClosure a b C) (perp (bU (a := a) (b := b) lam u) (QuadraticIntegralClosure a b C)) = q ^ (2 * l)) :
    eps (a := a) (b := b) q lam u = (-1) ^ (k + l) := by
  unfold eps chi
  rw [e1, e2, Nat.log_pow (one_lt_q h), Nat.log_pow (one_lt_q h)]
  push_cast
  exact eps_sign k l

theorem mp_GQ_OB_eq_prod (P : C ≃ₐ[F] C₁ × C₂) : mp (QuadraticProdLinearEquiv a b P).toLinearMap (QuadraticIntegralClosure a b C) = (QuadraticIntegralClosure a b C₁).prod (QuadraticIntegralClosure a b C₂) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨int_map ((AlgHom.fst F _ _).comp (QuadraticProdEquiv a b P).toAlgHom) hx, int_map ((AlgHom.snd F _ _).comp (QuadraticProdEquiv a b P).toAlgHom) hx⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(QuadraticProdEquiv a b P).symm y, mem_quadraticIntegers.2 (int_map (QuadraticProdEquiv a b P).symm.toAlgHom (int_pair h1 h2)), ?_⟩
    exact (QuadraticProdEquiv a b P).apply_symm_apply y

theorem isLattice_quadraticIntegers_prod [FiniteDimensional F (QuadraticBaseChange₂ a b C)] [FiniteDimensional F (QuadraticBaseChange₂ a b C₁)] [FiniteDimensional F (QuadraticBaseChange₂ a b C₂)]
    (P : C ≃ₐ[F] C₁ × C₂) (h1 : Lat (F := F) (QuadraticIntegralClosure a b C₁)) (h2 : Lat (F := F) (QuadraticIntegralClosure a b C₂)) : Lat (F := F) (QuadraticIntegralClosure a b C) := by
  have := lat_map (QuadraticProdLinearEquiv a b P).symm (lat_prod h1 h2)
  rw [← mp_GQ_OB_eq_prod P] at this
  have e : mp (QuadraticProdLinearEquiv a b P).symm.toLinearMap (mp (QuadraticProdLinearEquiv a b P).toLinearMap (QuadraticIntegralClosure a b C)) = QuadraticIntegralClosure a b C := by
    ext x; simp [mp]
  rwa [e] at this

theorem eps_mul [FiniteDimensional F (QuadraticBaseChange₂ a b C)] [FiniteDimensional F (QuadraticBaseChange₂ a b C₁)] [FiniteDimensional F (QuadraticBaseChange₂ a b C₂)]
    (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (P : C ≃ₐ[F] C₁ × C₂) {lam : C →ₗ[F] F} (u : Cˣ)
    (hu : LatticeVolumeRatio.Good (bU (a := a) (b := b) lam (u : C)))
    (hu₁ : LatticeVolumeRatio.Good (bU (a := a) (b := b) (l1 P lam) ((uE P u).1 : C₁ˣ)))
    (hu₂ : LatticeVolumeRatio.Good (bU (a := a) (b := b) (l2 P lam) ((uE P u).2 : C₂ˣ)))
    (o₁ : Lat (F := F) (QuadraticIntegralClosure a b C₁)) (o₂ : Lat (F := F) (QuadraticIntegralClosure a b C₂)) :
    eps (a := a) (b := b) q lam (u : C) =
      eps (a := a) (b := b) q (l1 P lam) ((uE P u).1 : C₁ˣ) * eps (a := a) (b := b) q (l2 P lam) ((uE P u).2 : C₂ˣ) := by
  obtain ⟨k₁, m₁, a₁, b₁⟩ := latticeIndex_val h hq hu₁ o₁
  obtain ⟨k₂, m₂, a₂, b₂⟩ := latticeIndex_val h hq hu₂ o₂
  have hB : ∀ x y, bp hu₁.form hu₂.form (QuadraticProdLinearEquiv a b P x) (QuadraticProdLinearEquiv a b P y) = hu.form x y := fun x y => by
    rw [bp_apply_eq_add]; exact bU_fst_add_bU_snd_eq lam P (u : C) x y
  have hP : mp (QuadraticProdLinearEquiv a b P).toLinearMap (perp (bU (a := a) (b := b) lam (u : C)) (QuadraticIntegralClosure a b C)) =
      (perp (bU (a := a) (b := b) (l1 P lam) ((uE P u).1 : C₁ˣ)) (QuadraticIntegralClosure a b C₁)).prod
        (perp (bU (a := a) (b := b) (l2 P lam) ((uE P u).2 : C₂ˣ)) (QuadraticIntegralClosure a b C₂)) := by
    have e := perp_map (QuadraticProdLinearEquiv a b P) hB (QuadraticIntegralClosure a b C)
    rw [mp_GQ_OB_eq_prod, perp_prod] at e
    exact e.symm
  have c1 : ix (perp (bU (a := a) (b := b) lam (u : C)) (QuadraticIntegralClosure a b C)) (QuadraticIntegralClosure a b C) = q ^ (2 * (k₁ + k₂)) := by
    rw [← ix_mp_linearEquiv (QuadraticProdLinearEquiv a b P), hP, mp_GQ_OB_eq_prod, latticeIndex_prod_eq_mul, a₁, a₂, mul_add, pow_add]
  have c2 : ix (QuadraticIntegralClosure a b C) (perp (bU (a := a) (b := b) lam (u : C)) (QuadraticIntegralClosure a b C)) = q ^ (2 * (m₁ + m₂)) := by
    rw [← ix_mp_linearEquiv (QuadraticProdLinearEquiv a b P), hP, mp_GQ_OB_eq_prod, latticeIndex_prod_eq_mul, b₁, b₂, mul_add, pow_add]
  rw [eps_of h c1 c2, eps_of h a₁ b₁, eps_of h a₂ b₂, ← pow_add]
  congr 1
  omega

def qin (a b : F) (C : Type) [CommRing C] [Algebra F C] : C →ₐ[F] QuadraticBaseChange₂ a b C :=
  AlgHom.ofLinearMap
    { toFun := fun x => ⟨x, 0⟩
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
    rfl
    (fun x y => by ext <;> simp)

def quadraticConjAlgHom (a b : F) (C : Type) [CommRing C] [Algebra F C] : QuadraticBaseChange₂ a b C →ₐ[F] QuadraticBaseChange₂ a b C :=
  AlgHom.ofLinearMap (conjLinearEquiv a b C).toLinearMap (star_one _) (fun x y => by
    show star (x * y) = star x * star y
    rw [star_mul, mul_comm])

theorem isIntegral_quadraticTrace {z : QuadraticBaseChange₂ a b C} (hz : IsIntegral (oF F) z) : IsIntegral (oF F) (trB z) := by
  have e : qin a b C (trB z) = z + quadraticConjAlgHom a b C z := by
    show (⟨trB z, 0⟩ : QuadraticBaseChange₂ a b C) = z + star z
    ext
    · simp [trB, two_mul, add_assoc]
    · simp
  have h1 : IsIntegral (oF F) (qin a b C (trB z)) := by
    rw [e]; exact hz.add (int_map _ hz)
  have inj : Function.Injective ((qin a b C).restrictScalars (oF F)) := fun x y e =>
    congrArg QuadraticAlgebra.re e
  exact (isIntegral_algHom_iff ((qin a b C).restrictScalars (oF F)) inj).1 h1

theorem isLattice_quadraticIntegers [FiniteDimensional F C] [FiniteDimensional F (QuadraticBaseChange₂ a b C)] (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b)
    (hτ : ∀ y : C, y ≠ 0 → ∃ x, Algebra.trace F C (x * y) ≠ 0) : Lat (F := F) (QuadraticIntegralClosure a b C) := by
  have hb := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) h hq hτ (1 : Cˣ)
  obtain ⟨R, hR⟩ := exists_order (F := F) (C := QuadraticBaseChange₂ a b C)
  have hle : QuadraticIntegralClosure a b C ≤ perp (bf hb.form) R.toSubmodule := by
    intro y hy
    refine (mem_perp _ _ _).2 fun x hx => ?_
    show ‖Algebra.trace F C (trB ((⟨((1 : Cˣ) : C), 0⟩ : QuadraticBaseChange₂ a b C) * star x * y))‖ ≤ 1
    apply trace_int
    apply isIntegral_quadraticTrace
    have e1 : (⟨((1 : Cˣ) : C), 0⟩ : QuadraticBaseChange₂ a b C) = 1 := rfl
    rw [e1, one_mul]
    exact (int_map (quadraticConjAlgHom a b C) (int_of_mem R hR hx)).mul (mem_quadraticIntegers.1 hy)
  refine lat_of_all (fg_le (lat_perp (isSymmNondegenerate_form hb) hR).1 hle) fun x => ?_
  obtain ⟨r, hr, e⟩ := smul_mem_lat hR x
  exact ⟨r, hr, mem_quadraticIntegers.2 (int_of_mem R hR e)⟩
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F] {a b : F} {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}
section sub
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem schwartzBruhat_of_subsingleton [Subsingleton V] (Φ : V → ℂ) : IsSchwartzBruhat₄ (F := F) Φ := by
  obtain ⟨M, hM⟩ := exists_lat (F := F) (V := V)
  refine schwartz_mk_of_lattice hM hM (fun x m _ => congrArg Φ (Subsingleton.elim _ _)) fun x hx => ?_
  exact absurd (show x ∈ M from (Subsingleton.elim x 0) ▸ M.zero_mem) hx

theorem ix_eq_one_of_subsingleton [Subsingleton V] (M N : Submodule (oF F) V) : ix M N = 1 := by
  unfold ix
  haveI : Subsingleton M := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_of_subsingleton (0 : M ⧸ N.comap M.subtype)

theorem four_sub [Subsingleton V] {β : V → V → F} (hb : LatticeVolumeRatio.Good β) (Φ : V → ℂ) (y : V) : four β ψ Φ y = Φ y := by
  obtain ⟨M, hM⟩ := exists_lat (F := F) (V := V)
  have e := latticeIntegral_eq_of_lattice (isSymmNondegenerate_form hb) hM (schwartzBruhat_of_subsingleton fun x => Φ x * ψ (β x y)) (fun x m _ => by
    show Φ _ * ψ (β _ y) = _
    rw [Subsingleton.elim (x + m) x])
  rw [bf_form_eq_self] at e
  unfold four
  rw [e]
  have v : vol β M = 1 := by
    unfold vol
    rw [ix_eq_one_of_subsingleton, ix_eq_one_of_subsingleton]; simp
  haveI : Unique (V ⧸ M) := ⟨⟨0⟩, fun z => Subsingleton.elim _ _⟩
  unfold LatticeQuotientSum
  rw [v, finsum_unique]
  have z : ∀ x : V, x = y := fun x => Subsingleton.elim _ _
  have z0 : ∀ x : V, x = 0 := fun x => Subsingleton.elim _ _
  have gen : ∀ t : V, ((1 : ℝ) : ℂ) * (Φ t * ψ (β t y)) = Φ y := fun t => by
    have k1 : Φ t = Φ y := congrArg Φ (z t)
    have k2 : β t y = 0 := by rw [z0 t]; exact hb.zero_l y
    rw [k1, k2, AddChar.map_zero_eq_one]
    simp
  exact gen _
end sub

variable {C C₁ C₂ : Type} [CommRing C] [Algebra F C] [CommRing C₁] [Algebra F C₁] [CommRing C₂] [Algebra F C₂]

section sub2
variable [Subsingleton C] [FiniteDimensional F C]

theorem linearOrbitalIntegral_of_subsingleton (h : LF F q ϖ) (Φ : C × C → ℂ) (c : C) : GeneralLinearOrbitalIntegral ϖ Φ c = Φ (0, 0) := by
  haveI : Subsingleton Cˣ := ⟨fun x y => Units.ext (Subsingleton.elim _ _)⟩
  haveI : Unique (Cˣ ⧸ OAu (F := F) C) := ⟨⟨1⟩, fun z => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact congrArg _ (Subsingleton.elim g 1)⟩
  unfold GeneralLinearOrbitalIntegral
  rw [finsum_unique]
  have e : ∀ g : Cˣ, algebraNormValuation ϖ g = 0 := fun g => by
    have : g = 1 := Subsingleton.elim _ _
    rw [this]; exact normValuation_OAu h (one_mem _)
  rw [e, zpow_zero, one_mul]
  exact congrArg Φ (Subsingleton.elim _ _)

theorem unitaryOrbitalIntegral_of_subsingleton (Φ : QuadraticBaseChange₂ a b C → ℂ) (w : QuadraticBaseChange₂ a b C) : UnitaryTorusOrbitalIntegral Φ w = Φ 0 := by
  haveI : Subsingleton (QuadraticBaseChange₂ a b C)ˣ := ⟨fun x y => Units.ext (Subsingleton.elim _ _)⟩
  haveI : Subsingleton (TT a b C) := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  haveI : Unique (TT a b C ⧸ (T0 a b C).subgroupOf (TT a b C)) := ⟨⟨1⟩, fun z => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact congrArg _ (Subsingleton.elim g 1)⟩
  unfold UnitaryTorusOrbitalIntegral
  rw [finsum_unique]
  exact congrArg Φ (Subsingleton.elim _ _)

theorem ker_sub (h : LF F q ϖ) {lam : C →ₗ[F] F} (hb : LatticeVolumeRatio.Good (splitPairing lam)) : Ker ϖ lam ψ := by
  intro Ψ hS hI h0 c
  rw [linearOrbitalIntegral_of_subsingleton h, four_sub hb]
  have := h0 1
  rwa [linearOrbitalIntegral_of_subsingleton h] at this

theorem tr_sub [FiniteDimensional F (QuadraticBaseChange₂ a b C)] (h : LF F q ϖ) {lam : C →ₗ[F] F} (hb : LatticeVolumeRatio.Good (splitPairing lam))
    (hu : ∀ u : Cˣ, LatticeVolumeRatio.Good (bU (a := a) (b := b) lam (u : C))) : Tr q ϖ a b lam ψ := by
  intro u φ hS hI
  have ev : eps (a := a) (b := b) q lam (u : C) = 1 := by
    have := eps_of (a := a) (b := b) (lam := lam) (u := (u : C)) (k := 0) (l := 0) h (by rw [ix_eq_one_of_subsingleton]; simp) (by rw [ix_eq_one_of_subsingleton]; simp)
    simpa using this
  refine ⟨fun _ => φ 0, schwartzBruhat_of_subsingleton _, fun _ _ _ _ => rfl, ⟨fun w => ?_, fun c hc => ?_⟩, ⟨fun w => ?_, fun c hc => ?_⟩⟩
  · rw [linearOrbitalIntegral_of_subsingleton h, unitaryOrbitalIntegral_of_subsingleton]
  · exact absurd ⟨1, Subsingleton.elim _ _⟩ hc
  · rw [linearOrbitalIntegral_of_subsingleton h, unitaryOrbitalIntegral_of_subsingleton, four_sub hb, four_sub (hu u), ev]; simp
  · exact absurd ⟨1, Subsingleton.elim _ _⟩ hc
end sub2

theorem isReduced_fst_of_algEquiv_prod [IsReduced C] (P : C ≃ₐ[F] C₁ × C₂) : IsReduced C₁ := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  have hn0 : n ≠ 0 ∨ Subsingleton C₁ := by
    by_cases c : n = 0
    · subst c
      right
      exact subsingleton_of_zero_eq_one (by simpa using hn.symm)
    · exact Or.inl c
  rcases hn0 with c | c
  · have e : (P.symm (x, 0)) ^ n = 0 := by
      rw [← map_pow, Prod.pow_mk, hn, zero_pow c]
      exact map_zero _
    have := IsReduced.eq_zero _ ⟨n, e⟩
    have e2 := congrArg P this
    simp only [AlgEquiv.apply_symm_apply, map_zero] at e2
    exact congrArg Prod.fst e2
  · exact Subsingleton.elim _ _

theorem isReduced_snd_of_algEquiv_prod [IsReduced C] (P : C ≃ₐ[F] C₁ × C₂) : IsReduced C₂ := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  have hn0 : n ≠ 0 ∨ Subsingleton C₂ := by
    by_cases c : n = 0
    · subst c
      right
      exact subsingleton_of_zero_eq_one (by simpa using hn.symm)
    · exact Or.inl c
  rcases hn0 with c | c
  · have e : (P.symm (0, x)) ^ n = 0 := by
      rw [← map_pow, Prod.pow_mk, hn, zero_pow c]
      exact map_zero _
    have := IsReduced.eq_zero _ ⟨n, e⟩
    have e2 := congrArg P this
    simp only [AlgEquiv.apply_symm_apply, map_zero] at e2
    exact congrArg Prod.snd e2
  · exact Subsingleton.elim _ _

theorem nd1 (P : C ≃ₐ[F] C₁ × C₂) {lam : C →ₗ[F] F} (hnd : ∀ y : C, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) :
    ∀ y : C₁, y ≠ 0 → ∃ x, l1 P lam (x * y) ≠ 0 := by
  intro y hy
  have hY : P.symm (y, 0) ≠ 0 := fun e => hy (by
    have e2 := congrArg P e
    simp only [AlgEquiv.apply_symm_apply, map_zero] at e2
    exact congrArg Prod.fst e2)
  obtain ⟨x, hx⟩ := hnd _ hY
  refine ⟨(P x).1, ?_⟩
  have : x * P.symm (y, 0) = P.symm ((P x).1 * y, 0) := by
    apply P.injective
    simp
    exact Prod.ext rfl (by simp)
  rw [this] at hx
  exact hx

theorem nd2 (P : C ≃ₐ[F] C₁ × C₂) {lam : C →ₗ[F] F} (hnd : ∀ y : C, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) :
    ∀ y : C₂, y ≠ 0 → ∃ x, l2 P lam (x * y) ≠ 0 := by
  intro y hy
  have hY : P.symm (0, y) ≠ 0 := fun e => hy (by
    have e2 := congrArg P e
    simp only [AlgEquiv.apply_symm_apply, map_zero] at e2
    exact congrArg Prod.snd e2)
  obtain ⟨x, hx⟩ := hnd _ hY
  refine ⟨(P x).2, ?_⟩
  have : x * P.symm (0, y) = P.symm (0, (P x).2 * y) := by
    apply P.injective
    simp
    exact Prod.ext (by simp) rfl
  rw [this] at hx
  exact hx

theorem exists_idem [FiniteDimensional F C] [IsReduced C] [Nontrivial C] (hf : ¬ IsField C) : ∃ e : C, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  have hy : ∃ y : C, y ≠ 0 ∧ ¬ IsUnit y := by
    by_contra hc
    push Not at hc
    refine hf ⟨exists_pair_ne C, mul_comm, fun {x} hx => ?_⟩
    obtain ⟨u, rfl⟩ := hc x hx
    exact ⟨((u⁻¹ : Cˣ) : C), Units.mul_inv u⟩
  obtain ⟨y, hy0, hyu⟩ := hy
  haveI : IsArtinianRing C := IsArtinianRing.of_finite F C
  obtain ⟨n, z, hz⟩ := IsArtinian.exists_pow_succ_smul_dvd y (1 : C)
  simp only [smul_eq_mul, mul_one] at hz
  have k1 : ∀ k, y ^ n * (y * z) ^ k = y ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih]
      rw [← mul_assoc, ← pow_succ]
      exact hz
  refine ⟨(y * z) ^ n, ?_, ?_, ?_⟩
  · calc (y * z) ^ n * (y * z) ^ n = z ^ n * (y ^ n * (y * z) ^ n) := by rw [mul_pow y z n]; ring
      _ = z ^ n * y ^ n := by rw [k1]
      _ = (y * z) ^ n := by rw [mul_pow]; ring
  · intro e
    have := k1 n
    rw [e, mul_zero] at this
    exact hy0 (IsReduced.eq_zero _ ⟨n, this.symm⟩)
  · intro e
    apply hyu
    rcases n with _ | n
    · exact IsUnit.of_mul_eq_one z (by simpa using hz)
    · exact IsUnit.of_mul_eq_one (z * (y * z) ^ n) (by
        rw [← e, pow_succ]; ring)

section spl
variable (e : C) (he : e * e = e)

def spl : C ≃ₐ[F] (C ⧸ Ideal.span {1 - e}) × (C ⧸ Ideal.span {e}) :=
  AlgEquiv.ofBijective ((Ideal.Quotient.mkₐ F (Ideal.span {1 - e})).prod (Ideal.Quotient.mkₐ F (Ideal.span {e}))) (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have h1 : x ∈ Ideal.span {1 - e} := Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.fst hx)
      have h2 : x ∈ Ideal.span {e} := Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.snd hx)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h1
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h2
      have e1 : c * (1 - e) * e = 0 := by
        linear_combination (-c) * he
      have e2 : c * (1 - e) * e = c * (1 - e) := by
        rw [← hd]
        linear_combination d * he
      rw [← e2, e1]
    · rintro ⟨x, y⟩
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨u * e + v * (1 - e), Prod.ext ?_ ?_⟩
      · refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨v - u, ?_⟩)
        ring
      · refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨u - v, ?_⟩)
        ring)
end spl
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras

theorem red_all (hW0 : W0) (h1 : W1f) (h2 : W2f) (F : Type) [NormedField F] [Gd F] (q : ℕ) (ϖ a b : F) (ψ : AddChar F ℂ) :
    ∀ n, ∀ (A : Type) [CommRing A] [Algebra F A] (lam : A →ₗ[F] F), ReducedTraceAlgebraData F q ϖ a b A lam ψ → Nontrivial A → finrank F A = n →
      Ker ϖ lam ψ ∧ Tr q ϖ a b lam ψ ∧ Lat (F := F) (QuadraticIntegralClosure a b A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ lam hW hn hr
  obtain ⟨h, hq, hfd, hred, hnd, hψ⟩ := id hW
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  by_cases hf : IsField A
  · refine ⟨h1 F q ϖ a b A lam ψ hW hf, h2 F q ϖ a b A lam ψ hW hf, isLattice_quadraticIntegers h hq ?_⟩
    intro y hy
    obtain ⟨x, hx⟩ := hf.mul_inv_cancel hy
    refine ⟨x, ?_⟩
    rw [mul_comm, hx]
    have e := Algebra.trace_algebraMap (S := A) (1 : F)
    rw [map_one] at e
    rw [e, nsmul_eq_mul, mul_one]
    haveI := h.ch
    exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  · obtain ⟨e, he, e0, e1⟩ := exists_idem (F := F) hf
    let P := spl (F := F) e he
    haveI : FiniteDimensional F (A ⧸ Ideal.span {1 - e}) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ F (Ideal.span {1 - e})).toLinearMap Ideal.Quotient.mk_surjective
    haveI : FiniteDimensional F (A ⧸ Ideal.span {e}) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ F (Ideal.span {e})).toLinearMap Ideal.Quotient.mk_surjective
    have z : (1 - e) * e = 0 := by linear_combination -he
    haveI : Nontrivial (A ⧸ Ideal.span {1 - e}) := Ideal.Quotient.nontrivial_iff.2 (by
      rw [Ne, Ideal.span_singleton_eq_top]
      intro hu
      exact e0 (hu.mul_right_eq_zero.1 z))
    haveI : Nontrivial (A ⧸ Ideal.span {e}) := Ideal.Quotient.nontrivial_iff.2 (by
      rw [Ne, Ideal.span_singleton_eq_top]
      intro hu
      have z2 : e * (1 - e) = 0 := by rw [mul_comm]; exact z
      exact e1 (sub_eq_zero.1 (hu.mul_right_eq_zero.1 z2)).symm)
    haveI : FiniteDimensional F (QuadraticBaseChange₂ a b (A ⧸ Ideal.span {1 - e})) := Module.Finite.trans (A ⧸ Ideal.span {1 - e}) _
    haveI : FiniteDimensional F (QuadraticBaseChange₂ a b (A ⧸ Ideal.span {e})) := Module.Finite.trans (A ⧸ Ideal.span {e}) _
    have hsum : finrank F A = finrank F (A ⧸ Ideal.span {1 - e}) + finrank F (A ⧸ Ideal.span {e}) :=
      P.toLinearEquiv.finrank_eq.trans (Module.finrank_prod ..)
    have p1 : 0 < finrank F (A ⧸ Ideal.span {1 - e}) := Module.finrank_pos
    have p2 : 0 < finrank F (A ⧸ Ideal.span {e}) := Module.finrank_pos
    have n1 := nd1 P hnd
    have n2 := nd2 P hnd
    have W₁ : ReducedTraceAlgebraData F q ϖ a b (A ⧸ Ideal.span {1 - e}) (l1 P lam) ψ := ⟨h, hq, inferInstance, isReduced_fst_of_algEquiv_prod P, n1, hψ⟩
    have W₂ : ReducedTraceAlgebraData F q ϖ a b (A ⧸ Ideal.span {e}) (l2 P lam) ψ := ⟨h, hq, inferInstance, isReduced_snd_of_algEquiv_prod P, n2, hψ⟩
    obtain ⟨k₁, t₁, o₁⟩ := ih _ (by omega) _ _ W₁ inferInstance rfl
    obtain ⟨k₂, t₂, o₂⟩ := ih _ (by omega) _ _ W₂ inferInstance rfl
    have hb := LatticeVolumeRatio.good_splitPairing hnd
    have hb₁ := LatticeVolumeRatio.good_splitPairing n1
    have hb₂ := LatticeVolumeRatio.good_splitPairing n2
    have hu := fun u : Aˣ => LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) h hq hnd u
    have hu₁ := fun u => LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) h hq n1 u
    have hu₂ := fun u => LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) h hq n2 u
    have f₁ := hW0 F q ϖ a b _ (l1 P lam) ψ W₁
    have f₂ := hW0 F q ϖ a b _ (l2 P lam) ψ W₂
    refine ⟨w1_step h hψ P hb hb₁ hb₂ (fun Φ s => (f₁.1 Φ s).1) (fun Φ s => (f₂.1 Φ s).1) k₁ k₂,
      w2_step h hψ P hb hb₁ hb₂ hu hu₁ hu₂ (fun Φ s => (f₁.1 Φ s).1) (fun Φ s => (f₂.1 Φ s).1)
        (fun u φ s => (f₁.2.1 u φ s).1) (fun u φ s => (f₂.2.1 u φ s).1)
        (fun u => eps_mul h hq P u (hu u) (hu₁ _) (hu₂ _) o₁ o₂) t₁ t₂, isLattice_quadraticIntegers_prod P o₁ o₂⟩

theorem exists_apply_mul_ne_zero_of_isSelfDualOrder {F : Type} [NormedField F] [Gd F] {q : ℕ} {ϖ : F} (h : LF F q ϖ) {A : Type} [CommRing A] [Algebra F A]
    [FiniteDimensional F A] {X : A} {lam : A →ₗ[F] F} (hint : IsIntegral (oF F) X) (hs : IsSelfDualOrder lam X) :
    ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0 := by
  intro y hy
  by_contra hc
  push Not at hc
  have hR : (MonogenicOrder (F := F) X).FG := by
    refine fg_le hint.fg_adjoin_singleton (Submodule.span_le.2 ?_)
    rintro _ ⟨n, rfl⟩
    exact (Algebra.adjoin (oF F) {X}).pow_mem (Algebra.subset_adjoin rfl) n
  obtain ⟨M, hM⟩ := exists_lat (F := F) (V := A)
  have hL := lat_sup hM hR
  obtain ⟨n, e, -, -, he, -⟩ := adapted hL hL le_rfl
  have hall : ∀ r : F, r • y ∈ Sp (F := F) (Set.range e) := fun r => by
    rw [← he]
    refine Submodule.mem_sup_right ((hs _).1 fun x hx => ?_)
    rw [mul_smul_comm, map_smul, hc]
    simp
  have hi : ∃ i, e.repr y i ≠ 0 := by
    by_contra hc2
    push Not at hc2
    apply hy
    have : e.repr y = 0 := Finsupp.ext hc2
    simpa using this
  obtain ⟨i, hi⟩ := hi
  have := repr_mem e (hall (ϖ * e.repr y i)⁻¹) i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one, mem_integers_iff_norm_le_one₁₇, norm_inv] at this
  have h0 : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
  have h2 : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ h0).2 h.lt
  linarith

theorem characterCondition_of_algebraData {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} {A : Type} [CommRing A] [Algebra F A] {X : A}
    {lam : A →ₗ[F] F} {ψ : AddChar F ℂ} (hD : WeilRepresentationData F q ϖ a b A X lam ψ) : ReducedTraceAlgebraData F q ϖ a b A lam ψ := by
  obtain ⟨⟨h, hq, hfd, -, hint, hs⟩, hred, hψ⟩ := hD
  haveI := gd h
  exact ⟨h, hq, hfd, hred, exists_apply_mul_ne_zero_of_isSelfDualOrder h hint hs, hψ⟩
end UnitaryTraceFormula.SchwartzProductAlgebras

namespace UnitaryTraceFormula.Fl

theorem fieldsToReducedAlgebras_holds : FieldsToReducedAlgebras := by
  unfold FieldsToReducedAlgebras
  intro hW0 h1 h2
  refine ⟨?_, ?_⟩
  · unfold W1 ForallJacquetRallisDataWithCharacter
    intro F _ q ϖ a b A _ _ X lam ψ hD
    have hW := SchwartzProductAlgebras.characterCondition_of_algebraData hD
    obtain ⟨h, hq, hfd, hred, hnd, hψ⟩ := id hW
    haveI := SchwartzProductAlgebras.gd h
    rcases subsingleton_or_nontrivial A with hs | hs
    · exact SchwartzProductAlgebras.ker_sub h (LatticeVolumeRatio.good_splitPairing hnd)
    · exact (SchwartzProductAlgebras.red_all hW0 h1 h2 F q ϖ a b ψ _ A lam hW hs rfl).1
  · unfold W2 ForallJacquetRallisDataWithCharacter
    intro F _ q ϖ a b A _ _ X lam ψ hD
    have hW := SchwartzProductAlgebras.characterCondition_of_algebraData hD
    obtain ⟨h, hq, hfd, hred, hnd, hψ⟩ := id hW
    haveI := SchwartzProductAlgebras.gd h
    haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
    rcases subsingleton_or_nontrivial A with hs | hs
    · exact SchwartzProductAlgebras.tr_sub h (LatticeVolumeRatio.good_splitPairing hnd) fun u => LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) h hq hnd u
    · exact (SchwartzProductAlgebras.red_all hW0 h1 h2 F q ϖ a b ψ _ A lam hW hs rfl).2.1
end UnitaryTraceFormula.Fl
end
end
