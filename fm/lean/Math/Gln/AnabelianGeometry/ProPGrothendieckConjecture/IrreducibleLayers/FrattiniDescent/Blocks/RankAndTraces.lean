import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
section
variable {V U A R : Type} [Group V] [Group U] [CommRing R]
def commutatorValues (R : Type) [CommRing R] (j : U →* V) : (V → R) →ₗ[R] U × U → R := LinearMap.funLeft R R fun q => j (q.1 * q.2 * q.1⁻¹ * q.2⁻¹)
def g3c (χ : V →* R) (f : V → R) : Prop := ∀ u v, f (u * v) = f u + χ u * f v
theorem twisted_cocycle_conj {χ : V →* R} {f : V → R} (h : g3c χ f) (a b : V) : f (a * b * a⁻¹) = χ a * f b - (χ b - 1) * f a := by
  have k : χ a * χ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [h _ _, twistedCocycle_inv h, map_mul]
  linear_combination (-(χ b * f a)) * k
theorem twisted_cocycle_commutator {χ : V →* R} {f : V → R} (h : g3c χ f) (a b : V) : f (a * b * a⁻¹ * b⁻¹) = (χ a - 1) * f b - (χ b - 1) * f a := by
  have k : ∀ a, χ a * χ a⁻¹ = 1 := fun a => by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, twisted_cocycle_conj h, twistedCocycle_inv h]
  simp only [map_mul]
  linear_combination (-(χ b * χ b⁻¹ * f b)) * k a - f b * k b
theorem commutatorValues_eq_zero_iff_coboundary {K : Type} [Field K] {χ : V →* K} {f : V → K} (h : g3c χ f) {j : U →* V} (n : j.range.Normal) {y : U} (hy : χ (j y) ≠ 1) :
    commutatorValues K j f = 0 ↔ ∃ s : K, f = s • fun u => χ u - 1 := by
  constructor
  · intro z
    have y0 := sub_ne_zero.2 hy
    have e : ∀ u, f (j u) = f (j y) / (χ (j y) - 1) * (χ (j u) - 1) := fun u => by
      have : f (j (y * u * y⁻¹ * u⁻¹)) = 0 := congrFun z (y, u)
      simp only [map_mul, map_inv, twisted_cocycle_commutator h] at this
      field_simp
      linear_combination this
    refine ⟨f (j y) / (χ (j y) - 1), funext fun g => ?_⟩
    obtain ⟨u, hu⟩ := n.conj_mem _ ⟨y, rfl⟩ g
    have := e u
    rw [hu, twisted_cocycle_conj h, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul] at this
    change f g = _ * (χ g - 1)
    field_simp at this ⊢
    linear_combination -this
  · rintro ⟨s, rfl⟩
    funext q
    change s * (χ (j _) - 1) = 0
    rw [show χ (j (q.1 * q.2 * q.1⁻¹ * q.2⁻¹)) = 1 from by
      rw [← MonoidHom.comp_apply, map_mul, map_mul, map_mul, mul_comm (_ : K) (χ.comp j q.2), ← map_mul, ← map_mul, ← map_mul]; simp, sub_self, mul_zero]
variable [TopologicalSpace V] [CommRing A] [TopologicalSpace A]
def cocycleImageSpan (ι : A →+* R) (ψ : V →* A) : Submodule R (V → R) := Submodule.span R ((ι ∘ ·) '' ContinuousTwistedCocycles ψ)
theorem twisted_cocycle_of_mem_cocycleImageSpan [IsTopologicalRing A] {ι : A →+* R} {ψ : V →* A} {f : V → R} (h : f ∈ cocycleImageSpan ι ψ) : g3c (ι.toMonoidHom.comp ψ) f := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨c, m, rfl⟩ := h; intro u v; simp [(mem_Zc_iff_continuous_cocycle.1 m).2]
  | zero => intro u v; simp
  | add _ _ _ _ a b => intro u v; simp only [Pi.add_apply, a u v, b u v]; ring
  | smul r _ _ a => intro u v; simp only [Pi.smul_apply, smul_eq_mul, a u v]; ring
theorem comp_mem_cocycleImageSpan [IsTopologicalRing A] [TopologicalSpace U] {ι : A →+* R} {ψ : V →* A} {φ : U →* A} (k : U →* V) (c : Continuous k) (e : ∀ y, ψ (k y) = φ y) {f : V → R} (h : f ∈ cocycleImageSpan ι ψ) : f ∘ k ∈ cocycleImageSpan ι φ :=
  (Submodule.span_le (p := (cocycleImageSpan ι φ).comap (LinearMap.funLeft R R k))).2 (by
    rintro _ ⟨b, m, rfl⟩
    exact Submodule.subset_span ⟨b ∘ k, mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp c, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, e]⟩, rfl⟩) h
end
section
variable {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  {A R : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [CommRing R]
theorem cocycleImageSpan_apply_eq_sum_fox {ι : A →+* R} {ev : SurfacePowerSeriesRing p h →+* A} (c : Continuous ev) {f : O → R} (m : f ∈ cocycleImageSpan ι (ev.toMonoidHom.comp χ)) {y α} (a : IsSurfaceFoxVector x χ y α) : f y = ∑ i, ι (ev (α i)) * f (x i) := by
  induction m using Submodule.span_induction with
  | mem _ h => obtain ⟨b, m, rfl⟩ := h; simp only [Function.comp, a _ ev c b m, map_sum, map_mul]
  | zero => simp
  | add _ _ _ _ a b => simp only [Pi.add_apply, a, b, mul_add, Finset.sum_add_distrib]
  | smul r _ _ a => simp only [Pi.smul_apply, smul_eq_mul, a, Finset.mul_sum, mul_left_comm]
variable (u : IsUniversalSurfaceCharacter x χ) (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) (f2 : ∀ w, mu X w = 0 → ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w)
include u in
theorem mu_cocycle_values_eq_zero {e : SurfacePowerSeriesRing p h →+* R} {f : O → R} (m : g3c (e.toMonoidHom.comp χ) f) : mu (e ∘ X) (f ∘ x) = 0 := by
  have := twistedCocycle_rel m (x ∘ .inl) (x ∘ .inr)
  rw [u.2.1.2.1, twistedCocycle_one m] at this
  simpa [mu, u.2.2.2] using this.symm
include f2 in
theorem exists_mem_cocycleImageSpan_comp_eq₂ {e : SurfacePowerSeriesRing p h →+* R} {i} (n : IsUnit (e (X i))) (w) (hw : mu (e ∘ X) w = 0) : ∃ f ∈ cocycleImageSpan e χ, f ∘ x = w := by
  classical
  let η : _ → SurfacePowerSeriesRing p h := fun l => kaPhi X (Pi.single l 1)
  obtain ⟨s, hs⟩ : IsUnit (e (η i.swap)) := by
    cases i <;> simpa [η, koszulMap_eq_mu, mu, Pi.single_apply] using n
  choose c m v using fun l => f2 (η i.swap • Pi.single l 1 - η l • Pi.single i.swap 1) (by rw [← koszulMap_eq_mu, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  have z : ∑ l, w l * e (η l) = 0 := by
    rw [← hw, ← koszulMap_eq_mu, pi_eq_sum_univ' w, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, koszulMap_eq_mu, ← pi_eq_sum_univ' w, smul_eq_mul, show η l = _ from koszulMap_eq_mu _ _, ← symplecticForm_comp_ringHom]
    exact congrArg (w l * mu (e ∘ X) ·) (funext fun j => by simp [Pi.single_apply, apply_ite e])
  refine ⟨s⁻¹.1 • ∑ l, w l • e ∘ c l, Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m l, rfl⟩)), funext fun j => ?_⟩
  have : ∀ l, e (c l (x j)) = (if j = l then s.1 else 0) - e (η l) * if j = i.swap then 1 else 0 := fun l => by
    rw [show c l (x j) = _ from congrFun (v l) j]; simp [Pi.single_apply, apply_ite e, hs]
  simp only [Function.comp, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, this, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, z]
  simp [mul_left_comm, -Fintype.sum_sum_type]
include u f1 f2
theorem cocycleImageSpan_comp_eq {ι : A →+* R} {ev : SurfacePowerSeriesRing p h →+* A} (c : Continuous ev) {i} (n : IsUnit (ι (ev (X i)))) : cocycleImageSpan (ι.comp ev) χ = cocycleImageSpan ι (ev.toMonoidHom.comp χ) := by
  have le : cocycleImageSpan (ι.comp ev) χ ≤ cocycleImageSpan ι (ev.toMonoidHom.comp χ) := Submodule.span_mono (by
    rintro _ ⟨b, m, rfl⟩
    exact ⟨ev ∘ b, mem_Zc_iff_continuous_cocycle.2 ⟨c.comp (mem_Zc_iff_continuous_cocycle.1 m).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩, rfl⟩)
  refine le_antisymm le fun f m => ?_
  have q : g3c ((ι.comp ev).toMonoidHom.comp χ) f := fun a b => twisted_cocycle_of_mem_cocycleImageSpan m a b
  obtain ⟨g, a, b⟩ := exists_mem_cocycleImageSpan_comp_eq₂ f2 (e := ι.comp ev) (i := i) n _ (mu_cocycle_values_eq_zero u q)
  have : g = f := funext fun y => by
    obtain ⟨α, t⟩ := f1 y
    rw [cocycleImageSpan_apply_eq_sum_fox c m t, cocycleImageSpan_apply_eq_sum_fox c (le a) t]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (congrFun b l)
  exact this ▸ a
theorem trace_eq_of_linearIndependent_cocycles {L F : Type} [Field L] [AddCommGroup F] [Module L F] {e : SurfacePowerSeriesRing p h →+* L} {i} (n : e (X i) ≠ 0) (r : (O → L) →ₗ[L] F)
    (hr : ∀ f ∈ cocycleImageSpan e χ, r f = 0 ↔ ∃ s : L, f = s • fun y => e (χ y) - 1) : FiniteDimensional L ((cocycleImageSpan e χ).map r) ∧ finrank L ((cocycleImageSpan e χ).map r) = 2 * h - 2 ∧
    ∀ k J t δ, IsSurfaceCohomologyMatrix x χ k J t δ → (∀ y, χ (k y) = χ y) → ∀ (I : Type) [Fintype I] (b : I → O → L) (M : Matrix I I L), (∀ a, b a ∈ cocycleImageSpan e χ ∧ b a ∘ k ∈ cocycleImageSpan e χ) →
      LinearIndependent L (fun a => r (b a)) → Fintype.card I = 2 * h - 2 → (∀ a, r (b a ∘ k) = ∑ c, M a c • r (b c)) → M.trace = e t := by
  classical
  have fx : ∀ f ∈ cocycleImageSpan e χ, ∀ y α, IsSurfaceFoxVector x χ y α → f y = ∑ i, e (α i) * f (x i) := fun f m y α a => cocycleImageSpan_apply_eq_sum_fox (ev := .id _) continuous_id m a
  have vx : ((fun y => e (χ y) - 1) ∘ x) = e ∘ X := funext fun i => by simp [u.2.2.2]
  have mb : (fun y => e (χ y) - 1) ∈ cocycleImageSpan e χ := Submodule.subset_span ⟨_, character_sub_one_mem_Zc u.2.2.1, funext fun y => by simp⟩
  let v : cocycleImageSpan e χ →ₗ[L] SymplecticOrthogonal (e ∘ X) := ((LinearMap.funLeft L L x).domRestrict _).codRestrict _ fun c => (mem_symplecticOrthogonal_iff _ _).2 (mu_cocycle_values_eq_zero u (twisted_cocycle_of_mem_cocycleImageSpan c.2))
  let φ : cocycleImageSpan e χ →ₗ[L] OrthogonalModSpan (e ∘ X) := Submodule.mkQ _ ∘ₗ v
  have s : Function.Surjective φ := (Submodule.mkQ_surjective _).comp fun w => by
    obtain ⟨c, m, t⟩ := exists_mem_cocycleImageSpan_comp_eq₂ f2 n.isUnit _ ((mem_symplecticOrthogonal_iff _ _).1 w.2)
    exact ⟨⟨c, m⟩, Subtype.ext t⟩
  have k : ∀ f : cocycleImageSpan e χ, φ f = 0 ↔ r f = 0 := fun f => by
    rw [hr _ f.2]
    refine (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_span_singleton.trans (exists_congr fun a => ⟨fun t => funext fun y => ?_, fun t => ?_⟩))
    · obtain ⟨α, w⟩ := f1 y
      rw [fx _ f.2 y α w, fx _ (Submodule.smul_mem _ a mb) y α w]
      exact Finset.sum_congr rfl fun l _ => congrArg _ ((congrFun t l).symm.trans (congrArg (a * ·) (congrFun vx l).symm))
    · exact (congrArg (a • ·) vx).symm.trans (congrArg (· ∘ x) t).symm
  obtain ⟨⟨B⟩, hA⟩ := koszulMiddleHomologyFree_holds L h (e ∘ X) ⟨i, n.isUnit⟩
  have := Module.Finite.of_basis B
  have d : finrank L (OrthogonalModSpan (e ∘ X)) = 2 * h - 2 := by rw [finrank_eq_card_basis B, Fintype.card_fin]
  let E : OrthogonalModSpan (e ∘ X) ≃ₗ[L] (cocycleImageSpan e χ).map r := (φ.quotKerEquivOfSurjective s).symm ≪≫ₗ Submodule.quotEquivOfEq _ (LinearMap.ker (r.domRestrict (cocycleImageSpan e χ))) (Submodule.ext k) ≪≫ₗ (r.domRestrict _).quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _)
  refine ⟨E.finiteDimensional, E.finrank_eq ▸ d, ?_⟩
  rintro κ J _ δ ⟨j1, -, m, -, m2, rfl, -⟩ kχ I _ b M hb li cd hM
  have jk : ∀ c ∈ cocycleImageSpan e χ, (c ∘ κ) ∘ x = J.map e *ᵥ (c ∘ x) := fun c m => funext fun i => fx c m _ _ (j1 i)
  obtain ⟨T, A1, A2, -⟩ := hA (J.map e) (e m) (by rw [← vx, ← jk _ mb]; exact funext fun i => by simp [kχ]) fun w => by
    refine LinearMap.congr_fun (f := kaPhi _ ∘ₗ toLin' (J.map e)) (g := e m • kaPhi _) ((Pi.basisFun L _).ext fun i => ?_) w
    have := congrArg e (m2 (Pi.single i 1))
    rw [map_mul, ← symplecticForm_comp_ringHom, ← symplecticForm_comp_ringHom] at this
    convert this using 1
    · exact congrArg (mu _) (funext fun j => by simp)
    · exact congrArg (e m * mu (e ∘ X) ·) (funext fun j => by simp [Pi.single_apply, apply_ite e])
  let b' : I → cocycleImageSpan e χ := fun a => ⟨_, (hb a).1⟩
  have l' : LinearIndependent L fun a => φ (b' a) := Fintype.linearIndependent_iff.2 fun g z => Fintype.linearIndependent_iff.1 li g (by
    simpa [b'] using (k (∑ a, g a • b' a)).1 (by simpa using z))
  let β := basisOfLinearIndependentOfCardEqFinrank' _ l' (cd.trans d.symm)
  have hβ : ∀ a, β a = φ (b' a) := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _)
  have t : ∀ a, T (β a) = ∑ c, M a c • β c := fun a => by
    obtain ⟨w, w1, w2⟩ := A1 (v (b' a))
    have := (k (⟨_, (hb a).2⟩ - ∑ c, M a c • b' c)).2 (by simp [b', hM])
    simp only [map_sub, map_sum, map_smul, sub_eq_zero, ← hβ] at this
    rw [← this, hβ]
    exact w2.trans (congrArg Submodule.Quotient.mk (Subtype.ext (w1.trans (jk _ (hb a).1).symm)))
  rw [map_sub, map_sub, map_one, AddMonoidHom.map_trace e, ← A2, LinearMap.trace_eq_matrix_trace L β]
  exact Finset.sum_congr rfl fun a _ => by simp [LinearMap.toMatrix_apply, t, Finsupp.single_apply]
end
end ProPGrothendieck.IR
