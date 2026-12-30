import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SpanSemicontinuity

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule LinearMap MonoidHom
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O U J : Type} [Fintype J] (x : J → O)
def coordinateBilinearMap (σ : J → J → O → ℂ_[p]) : (O → ℂ_[p]) →ₗ[ℂ_[p]] (O → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p] := ∑ a, ∑ b, (proj (x a) : _ →ₗ[ℂ_[p]] ℂ_[p]).smulRight ((proj (x b) : _ →ₗ[ℂ_[p]] ℂ_[p]).smulRight (σ a b))
theorem i2_t (σ : J → J → O → ℂ_[p]) (v c) : coordinateBilinearMap x σ v c = ∑ a, ∑ b, (v (x a) * c (x b)) • σ a b := by simp [coordinateBilinearMap, mul_smul]
variable [Group U] [TopologicalSpace U]
theorem coordinateBilinearMap_mem_boundedFunctions {σ : J → J → Pt p U → O → ℂ_[p]} (h : ∀ a b y, (σ a b · y) ∈ BoundedCharacterFunctions p U) {v s : Pt p U → O → ℂ_[p]} (hv : ∀ y, (v · y) ∈ BoundedCharacterFunctions p U) (hs : ∀ y, (s · y) ∈ BoundedCharacterFunctions p U) (y) :
    (fun Ψ => coordinateBilinearMap x (σ · · Ψ) (v Ψ) (s Ψ) y) ∈ BoundedCharacterFunctions p U := by
  simp only [i2_t, Finset.sum_apply]
  exact i2_sum fun a => i2_sum fun b => mul_mem_boundedFunctions (mul_mem_boundedFunctions (hv _) (hs _)) (h a b y)
variable [Group O]
def pairOfProduct (ω χ : Pt p O) : Pt p (O × O) := ω.comp (fst O O) * (invMonoidHom.comp χ).coprod χ
theorem i2_d1 (ω χ : Pt p O) : (pairOfProduct ω χ).comp (.inr _ _) = χ := MonoidHom.ext fun y => by simp [pairOfProduct]
theorem i2_d2 (ω χ : Pt p O) : (pairOfProduct ω χ).comp (.inl _ _) * (pairOfProduct ω χ).comp (.inr _ _) = ω := MonoidHom.ext fun y => by simp [pairOfProduct, ((Group.isUnit y).map χ).ne_zero]
theorem i2_d3 (Ψ : Pt p (O × O)) : pairOfProduct (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)) (Ψ.comp (.inr _ _)) = Ψ := MonoidHom.ext fun y => by
  have := ((Group.isUnit ((1 : O), y.1)).map Ψ).ne_zero
  have e : Ψ y = Ψ (y.1, 1) * Ψ (1, y.2) := by rw [← map_mul]; simp
  simp only [pairOfProduct, e, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coprod_apply, MonoidHom.coe_fst, MonoidHom.inl_apply, MonoidHom.inr_apply, invMonoidHom_apply]
  field_simp
variable [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O]
theorem isRegularPointMap_inl_inr_mul (f : HasFreeFiniteRankHomology p (O × O)) : isRegularPointMap (fun Ψ : Pt p (O × O) => Ψ.comp (.inl _ _)) ∧ isRegularPointMap (fun Ψ : Pt p (O × O) => Ψ.comp (.inr _ _)) ∧ isRegularPointMap fun Ψ : Pt p (O × O) => Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _) :=
  ⟨i2_w1 f (·, 1) (by fun_prop) fun _ _ => rfl, i2_w1 f (1, ·) (by fun_prop) fun _ _ => rfl, i2_w1 f (fun y => (y, y)) (by fun_prop) fun Ψ y => by simp [← map_mul]⟩
variable [IsTopologicalGroup U] [CompactSpace U] [IsDomain (Br p (O × O))]
theorem i2_key (fO : HasFreeFiniteRankHomology p O) (fO' : HasFreeFiniteRankHomology p (O × O)) (fU' : HasFreeFiniteRankHomology p (U × U)) (td : ∀ R : Pt p O → Prop, HoldsOffThinSet R → ∃ ψ ∈ FiniteOrderCharacters₂ p O, R ψ) (td' : ∀ R : Pt p (U × U) → Prop, HoldsOffThinSet R → ∃ ψ ∈ FiniteOrderCharacters₂ p _, R ψ)
    (j : O →* U) (cj : Continuous j) {I : Fa p O} (pI : isSpannedBySections I) (hI : ∀ s ∈ regularSections fun ω => ContinuousTwistedCocycles ω ⊓ commonKernelOfForms₂ (killingRegularForms I) ω, s ∈ regularSections I) {σ : J → J → Pt p (O × O) → O → ℂ_[p]} (hσ : ∀ a b y, (σ a b · y) ∈ BoundedCharacterFunctions p _)
    (zσ : ∀ Ψ : Pt p (O × O), Continuous Ψ → ∀ a b, σ a b Ψ ∈ ContinuousTwistedCocycles (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)))
    (H : HoldsOffThinSet fun Ψ : Pt p (O × O) => ∀ v ∈ ContinuousTwistedCocycles (Ψ.comp (.inl _ _)), ∀ c ∈ I (Ψ.comp (.inr _ _)), coordinateBilinearMap x (σ · · Ψ) v c ∈ I (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))) {v} (hv : v ∈ regularSections (ContinuousTwistedCocycles : Fa p O))
    {κ} (hκ : κ ∈ killingRegularForms fun χ : Pt p U => I (χ.comp j)) {a} (ha : a ∈ regularSections fun χ : Pt p U => commonKernelOfForms₂ (killingRegularForms I) (χ.comp j)) : ∀ Φ : Pt p (U × U), Continuous Φ →
    κ (Φ.comp (.inl _ _) * Φ.comp (.inr _ _)) (coordinateBilinearMap x (σ · · (Φ.comp (j.prodMap j))) (v ((Φ.comp (j.prodMap j)).comp (.inl _ _))) (a (Φ.comp (.inr _ _)))) = 0 := by
  obtain ⟨wl, wr, wm⟩ := isRegularPointMap_inl_inr_mul fO'
  have s1 : ∀ s ∈ regularSections I, (fun Ψ => coordinateBilinearMap x (σ · · Ψ) (v (Ψ.comp (.inl _ _))) (s (Ψ.comp (.inr _ _)))) ∈ regularSections ((fun ω => ContinuousTwistedCocycles ω ⊓ commonKernelOfForms₂ (killingRegularForms I) ω) ∘ fun Ψ : Pt p (O × O) => Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)) := fun s m => by
    have b := coordinateBilinearMap_mem_boundedFunctions x hσ (fun y => wl.2 _ (hv.1 y)) fun y => wr.2 _ (m.1 y)
    refine ⟨b, fun Ψ c => ⟨?_, i2_a.2 fun f o => i2_z (i2_ap (isRegularForm_comp_isRegularPointMap wm o.1 _root_.id) b) (holdsOffThinSubset_mono H fun Φ _ d h => o.2 _ (wm.1 Φ d) _ (h _ (hv.2 _ (wl.1 Φ d)) _ (m.2 _ (wr.1 Φ d)))) Ψ c⟩⟩
    simp only [i2_t]
    exact sum_mem fun a _ => sum_mem fun b _ => smul_mem _ _ (zσ Ψ c a b)
  have s2 : ∀ s ∈ regularSections I, ∀ ζ ∈ FiniteOrderCharacters₂ p O, ∀ ω : Pt p O, Continuous ω → coordinateBilinearMap x (σ · · (pairOfProduct ω ζ)) (v ((pairOfProduct ω ζ).comp (.inl _ _))) (s ζ) ∈ I ω := fun s m ζ z => by
    have w : isRegularPointMap (pairOfProduct · ζ) := i2_w fO Prod.fst (ζ := (invMonoidHom.comp ζ).coprod ζ)
      (i2_lm (i2_lc (ζ := invMonoidHom.comp ζ) (IsLocallyConstant.comp z (·⁻¹)) continuous_fst) (i2_lc z continuous_snd)) continuous_fst fun _ _ => rfl
    have := (hI (fun ω => coordinateBilinearMap x (σ · · (pairOfProduct ω ζ)) (v ((pairOfProduct ω ζ).comp (.inl _ _))) (s ((pairOfProduct ω ζ).comp (.inr _ _)))) ⟨fun y => w.2 _ ((s1 s m).1 y), fun ω c => by
      have := (s1 s m).2 _ (w.1 ω c)
      rwa [Function.comp_apply, i2_d2] at this⟩).2
    simpa only [i2_d1] using this
  have s3 : ∀ ω ∈ FiniteOrderCharacters₂ p U, (fun χ => κ ω ∘ₗ coordinateBilinearMap x (σ · · (pairOfProduct (ω.comp j) χ)) (v ((pairOfProduct (ω.comp j) χ).comp (.inl _ _)))) ∈ killingRegularForms I := fun ω z => by
    have w : isRegularPointMap (pairOfProduct (ω.comp j)) := i2_w fO (fun y => y.1⁻¹ * y.2) (ζ := (ω.comp j).comp (fst O O)) (i2_lc (i2_lc z cj) continuous_fst) (by fun_prop) fun χ y => by simp [pairOfProduct, mul_comm]
    have k := isRegularForm_comp_isRegularPointMap (i2_w fO (ω := fun _ => ω) (fun _ => 1) z continuous_const fun _ _ => by simp) hκ.1 _root_.id
    have F : isRegularForm fun χ => κ ω ∘ₗ coordinateBilinearMap x (σ · · (pairOfProduct (ω.comp j) χ)) (v ((pairOfProduct (ω.comp j) χ).comp (.inl _ _))) :=
      ⟨J × J, inferInstance, fun i => x i.2, fun i χ => v ((pairOfProduct (ω.comp j) χ).comp (.inl _ _)) (x i.1) * κ ω (σ i.1 i.2 (pairOfProduct (ω.comp j) χ)),
        fun i => mul_mem_boundedFunctions (w.2 _ (wl.2 _ (hv.1 _))) (i2_ap k fun y => w.2 _ (hσ _ _ y)), fun χ c => by simp [i2_t, Fintype.sum_prod_type, mul_right_comm]⟩
    have c := IsLocallyConstant.continuous z
    exact mem_killingRegularForms_of_regularSections pI F fun s m => eq_zero_of_eq_zero_on_finiteOrderCharacters td (i2_ap F m.1) fun ζ o => hκ.2 ω c _ (s2 s m ζ o _ (c.comp cj))
  obtain ⟨-, ur, um⟩ := isRegularPointMap_inl_inr_mul fU'
  have w : isRegularPointMap fun Φ : Pt p (U × U) => Φ.comp (j.prodMap j) := i2_w1 fU' (Prod.map j j) (cj.prodMap cj) fun _ _ => rfl
  refine eq_zero_of_eq_zero_on_finiteOrderCharacters td' (i2_ap (isRegularForm_comp_isRegularPointMap um hκ.1 _root_.id) (coordinateBilinearMap_mem_boundedFunctions x (fun a b y => w.2 _ (hσ a b y)) (fun y => w.2 _ (wl.2 _ (hv.1 y))) fun y => ur.2 _ (ha.1 y))) fun Φ z => ?_
  have := i2_a.1 (ha.2 _ (ur.1 Φ (IsLocallyConstant.continuous z))) _ (s3 (Φ.comp (.inl _ _) * Φ.comp (.inr _ _))
    (i2_lm (i2_lc z (.prodMk_left 1)) (i2_lc z (.prodMk_right 1))))
  have e : pairOfProduct ((Φ.comp (.inl _ _) * Φ.comp (.inr _ _)).comp j) ((Φ.comp (.inr _ _)).comp j) = Φ.comp (j.prodMap j) := by
    rw [← i2_d3 (Φ.comp (j.prodMap j))]
    congr 1 <;> ext <;> simp
  beta_reduce at this
  rw [e] at this
  exact this
end ProPGrothendieck.VirtuallySolubleAction
