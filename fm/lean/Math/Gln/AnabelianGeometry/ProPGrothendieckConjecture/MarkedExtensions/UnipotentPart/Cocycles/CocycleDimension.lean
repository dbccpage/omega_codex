import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.CocycleExtension.Splitting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.WeakContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {ψ : L.O →* PadicAlgCl p}
theorem hs_ind (M : AddSubgroup (PadicAlgCl p)) (c : IsClosed (M : Set (PadicAlgCl p))) (a : ∀ x, ∀ t ∈ M, ψ x * t ∈ M) {z} (hz : IsContinuousCocycle₃ ψ z) (h : ∀ i, z (L.z i) ∈ M) (x) : z x ∈ M := by
  have z1 : z 1 = 0 := by simpa using hz.2 1 1
  let S : Subgroup L.O :=
    { carrier := z ⁻¹' M
      mul_mem' := fun {x y} u v => show z _ ∈ M from hz.2 x y ▸ M.add_mem u (a x _ v)
      one_mem' := by simp [z1]
      inv_mem' := fun {x} u => by
        have := hz.2 x⁻¹ x
        rw [inv_mul_cancel, z1, eq_comm, add_eq_zero_iff_eq_neg] at this
        exact show z _ ∈ M from this ▸ M.neg_mem (a _ _ u) }
  refine (c.preimage hz.1).closure_subset_iff.2 ((Subgroup.closure_le S).2 ?_) (L.S.dense x)
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩)
  exacts [h (.inl i), h (.inr i), i.elim0]
theorem hs_inj {z} (hz : IsContinuousCocycle₃ ψ z) (h : z ∘ L.z = 0) : z = 0 := funext (hs_ind ⊥ (by simp) (by simp) hz (congrFun h))
theorem hs_mu {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {g : ℕ} (x y : Fin g ⊕ Fin g → A) : f (mu x y) = mu (f ∘ x) (f ∘ y) := by simp [mu]
def hsM {A : Type} [CommRing A] {g : ℕ} (x : Fin g ⊕ Fin g → A) : Dual A (Fin g ⊕ Fin g → A) :=
  ⟨⟨mu x, fun _ _ => by simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by ring⟩,
    fun _ _ => by simp only [mu, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
variable [Pf E] (r0 : R0) (zv : CocyclesFromValues) (hp : p ≠ 2) (ax : W.Ax) (h : IsLocallyConstant ψ)
include r0 zv hp ax h
theorem hs_val (v) : mu (ψ ∘ L.z - 1) v = 0 ↔ ∃ z, IsContinuousCocycle₃ ψ z ∧ z ∘ L.z = v := by
  obtain ⟨o, ho⟩ := r0.1 p
  have f := h.range_finite.union (Set.finite_range v)
  obtain ⟨o, -, ho, n, k⟩ := (r0.2 p o 0 ho).2.2.2.2 f.toFinset
  simp only [f.mem_toFinset] at k
  have := ψ.ker.quotient_finite_of_isOpen (h {1})
  have m x : ψ x ∈ o := (k _ (.inl ⟨x, rfl⟩)).2 (by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) ψ.ker.index_ne_zero_of_finite, ← norm_pow, ← map_pow, ψ.ker.pow_index_mem x, norm_one])
  let θ := (C : o →+* MvPowerSeries (Fin 0) o).toMonoidHom.comp (ψ.codRestrict o m)
  have c : Continuous θ := WithPiTopology.continuous_C.comp (h.continuous.subtype_mk _)
  let w : _ → o := fun i => ⟨_, (k _ (.inr ⟨i, rfl⟩)).1⟩
  have q : (p : PadicAlgCl p) ^ n ≠ 0 := pow_ne_zero n (NeZero.ne _)
  have e : mu (ψ ∘ L.z - 1) v = 0 ↔ mu (θ ∘ L.z - 1) (C ∘ w) = 0 := by
    rw [show θ ∘ L.z - 1 = C ∘ (ψ.codRestrict o m ∘ L.z - 1) by funext; simp [θ], ← hs_mu, map_eq_zero_iff _ C_injective, ← map_eq_zero_iff o.subtype Subtype.val_injective, hs_mu,
      ← smul_eq_zero_iff_right q]
    exact Eq.congr_left ((hsM _).map_smul _ v).symm
  rw [e, (zv p E W hp ax L o _ θ θ ho c c).1]
  refine ⟨fun ⟨z, a, b⟩ => ⟨((p : PadicAlgCl p) ^ n)⁻¹ • fun x => (constantCoeff (z x)).1, (continuousCocycleSubmodule ψ).smul_mem _ ⟨continuous_subtype_val.comp ((WithPiTopology.continuous_constantCoeff _).comp a.1),
    fun x y => by simp [a.2, θ]⟩, funext fun i => by simp [show z (L.z i) = _ from congrFun b i, w, q]⟩, ?_⟩
  rintro ⟨z, a, rfl⟩
  have b := (continuousCocycleSubmodule ψ).smul_mem ((p : PadicAlgCl p) ^ n) a
  let u : L.O → o := fun x => ⟨_, hs_ind o.toAddSubgroup (isCompact_iff_compactSpace.2 (r0.2 p o 0 ho).2.1).isClosed (fun x _ => o.mul_mem (m x)) b (fun i => (w i).2) x⟩
  have t : ∀ x y, u (x * y) = u x + ψ.codRestrict o m x * u y := fun x y => Subtype.ext (b.2 x y)
  exact ⟨C ∘ u, ⟨WithPiTopology.continuous_C.comp (b.1.subtype_mk _), fun x y => by simp [t, θ]⟩, rfl⟩
theorem hs_dim : Module.Finite (PadicAlgCl p) (continuousCocycleSubmodule ψ) ∧ (ψ ≠ 1 → finrank (PadicAlgCl p) (continuousCocycleSubmodule ψ) = 2 * L.h + 3) ∧ (ψ = 1 → finrank (PadicAlgCl p) (continuousCocycleSubmodule ψ) = 2 * L.h + 4) := by
  let f := LinearMap.funLeft (PadicAlgCl p) (PadicAlgCl p) L.z ∘ₗ (continuousCocycleSubmodule ψ).subtype
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun z e => Subtype.ext (hs_inj z.2 e)
  have e : LinearMap.range f = LinearMap.ker (hsM (ψ ∘ L.z - 1)) := Submodule.ext fun v =>
    .symm ((hs_val r0 zv hp ax h v).trans ⟨fun ⟨z, a, b⟩ => ⟨⟨z, a⟩, b⟩, fun ⟨z, b⟩ => ⟨z, z.2, b⟩⟩)
  rw [← LinearMap.finrank_range_of_inj i, e]
  refine ⟨.of_injective f i, fun n => ?_, fun n => ?_⟩
  · have := Dual.finrank_ker_add_one_of_ne_zero (f := hsM (ψ ∘ L.z - 1)) fun o => n (MonoidHom.ext fun x => sub_eq_zero.1 (congrFun (hs_inj (cocycle_principal_of_continuous h.continuous) (funext fun i => by
      obtain i | i := i
      · simpa [hsM, mu, Pi.single_apply, characterCoboundary] using LinearMap.congr_fun o (Pi.single (.inr i) 1)
      · simpa [hsM, mu, Pi.single_apply, characterCoboundary] using LinearMap.congr_fun o (Pi.single (.inl i) (-1)))) x))
    simp at this; omega
  · rw [show hsM (ψ ∘ L.z - 1) = 0 from LinearMap.ext fun v => by simp [hsM, mu, n], LinearMap.ker_zero, finrank_top]
    simp; omega
end ProPGrothendieck.MarkedExtensions₂.B
