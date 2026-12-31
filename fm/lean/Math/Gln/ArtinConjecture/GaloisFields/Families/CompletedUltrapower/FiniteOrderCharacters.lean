import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8_zero
open ArtinSoluble ArtinSoluble.Iwasawa
variable {p : ℕ} [Fact p.Prime] {A B G : Type} [CommRing A] [CommRing B] [CommGroup G] [TopologicalSpace G]

theorem zpFinite {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p])) : IsFiniteZpModule p G := by
  have : IsTopologicalGroup G := Topology.IsInducing.topologicalGroup e e.toHomeomorph.isInducing
  have : T2Space G := e.toHomeomorph.isEmbedding.t2Space
  exact IsFiniteZpModule.of_surjective (e.symm : Multiplicative (Fin d → ℤ_[p]) →ₜ* G) e.symm.surjective

theorem isOpen_ker_of_pow {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p])) {M : ℕ} (hM : 0 < M)
    {C : Type} [CommGroup C] (χ : G →* C) (h : χ ^ M = 1) : IsOpen (χ.ker : Set G) := by
  have : IsTopologicalGroup G := Topology.IsInducing.topologicalGroup e e.toHomeomorph.isInducing
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  have hM0 : (M : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hV : Set.pi Set.univ (fun _ : Fin d => Metric.closedBall (0 : ℤ_[p]) ‖(M : ℤ_[p])‖) ∈ nhds (0 : Fin d → ℤ_[p]) :=
    set_pi_mem_nhds Set.finite_univ fun i _ => Metric.closedBall_mem_nhds _ (norm_pos_iff.2 hM0)
  have hc : Filter.Tendsto (fun g => Multiplicative.toAdd (e g)) (nhds 1) (nhds (0 : Fin d → ℤ_[p])) := by
    have := (continuous_toAdd.comp e.continuous).tendsto (1 : G)
    simp only [Function.comp_def] at this
    have h0 : e.toHomeomorph 1 = (1 : Multiplicative (Fin d → ℤ_[p])) := map_one e
    rw [h0, toAdd_one] at this
    exact this
  refine Filter.mem_of_superset (hc hV) fun g hg => ?_
  have hd : ∀ i, ∃ y, Multiplicative.toAdd (e g) i = (M : ℤ_[p]) * y := by
    intro i
    have hi : ‖Multiplicative.toAdd (e g) i‖ ≤ ‖(M : ℤ_[p])‖ := by
      simpa [dist_zero_right] using hg i (Set.mem_univ i)
    obtain ⟨v, hv⟩ : ∃ v : ℤ_[p]ˣ, (M : ℤ_[p]) = (v : ℤ_[p]) * (p : ℤ_[p]) ^ (M : ℤ_[p]).valuation :=
      ⟨_, PadicInt.unitCoeff_spec hM0⟩
    rw [PadicInt.norm_eq_zpow_neg_valuation hM0, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton] at hi
    obtain ⟨y, hy⟩ := hi
    exact ⟨(↑v⁻¹ : ℤ_[p]) * y, by rw [hy]; conv_rhs => rw [hv]
                                  linear_combination (-(p : ℤ_[p]) ^ (M : ℤ_[p]).valuation * y) * v.mul_inv⟩
  choose y hy using hd
  have : g = e.symm (Multiplicative.ofAdd y) ^ M := by
    apply e.injective
    rw [map_pow, e.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    ext i
    simp [toAdd_pow, hy i]
  show χ g = 1
  rw [this, map_pow]
  exact DFunLike.congr_fun h (e.symm (Multiplicative.ofAdd y))

def kerOpenSubgroup {C : Type} [CommGroup C] (χ : G →* C) (h : IsOpen (χ.ker : Set G)) : OpenSubgroup G := ⟨χ.ker, h⟩

theorem ringHom_ext_open [IsFiniteZpModule p G] [PComplete p A] (U : OpenSubgroup G) {F F' : Iwasawa A G →+* B}
    (hU : ∀ g ∈ U, F (of A g) = 1) (hA : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a))
    (hG : ∀ g, F (of A g) = F' (of A g)) : F = F' := by
  have hk : ∀ (Φ : Iwasawa A G →+* B), (∀ g ∈ U, Φ (of A g) = 1) →
      RingHom.ker (proj (A := A) U) ≤ RingHom.ker Φ := by
    intro Φ hΦ
    rw [ker_proj, augIdeal, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    simp [RingHom.mem_ker, hΦ g hg]
  have hrep : ∀ y : Level A U, ∃ z : Iwasawa A G, proj U z = y ∧ F z = F' z := by
    intro y
    induction y using Level.induction with
    | single g a => exact ⟨algebraMap A _ a * of A g, by simp, by simp [hA, hG]⟩
    | add x y hx hy =>
      obtain ⟨z, hz, hz'⟩ := hx
      obtain ⟨w, hw, hw'⟩ := hy
      exact ⟨z + w, by simp [hz, hw], by simp [hz', hw']⟩
  ext x
  obtain ⟨z, hz, hz'⟩ := hrep (proj U x)
  have hm : x - z ∈ RingHom.ker (proj (A := A) U) := by simp [RingHom.mem_ker, hz]
  have h1 := hk F hU hm
  have h2 := hk F' (fun g hg => by rw [← hG, hU g hg]) hm
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h1 h2
  rw [h1, h2, hz']

theorem exists_evalHom (f : A →+* B) (χ : G →* Bˣ) (h : IsOpen (χ.ker : Set G)) :
    ∃ F : Iwasawa A G →+* B, (∀ a, F (algebraMap A _ a) = f a) ∧ ∀ g, F (of A g) = χ g := by
  have hU : ∀ g ∈ kerOpenSubgroup χ h, χ g = 1 := fun g hg => hg
  refine ⟨(evalLevel f χ (kerOpenSubgroup χ h) hU).comp (proj _).toRingHom, fun a => ?_, fun g => ?_⟩
  · show evalLevel f χ _ hU (proj _ (algebraMap A _ a)) = f a
    rw [proj_algebraMap]
    exact (evalLevel_single ..).trans (by simp)
  · show evalLevel f χ _ hU (proj _ (of A g)) = χ g
    rw [proj_of]
    exact (evalLevel_single ..).trans (by simp)

theorem sub_algebraMap_aug_mem [PComplete p A] {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p]))
    (x : Iwasawa A G) : x - algebraMap A _ (aug A G x) ∈
      Ideal.span (Set.range fun i => of A (e.symm (Multiplicative.ofAdd (Pi.single i 1))) - 1) := by
  set Φ := coords A e
  have hm : Φ (x - algebraMap A _ (aug A G x)) ∈ RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin d) (R := A)) := by
    rw [RingHom.mem_ker, constantCoeff_coords]; simp
  rw [ArtinSoluble.CA.ker_constantCoeff] at hm
  have h2 := Ideal.mem_map_of_mem Φ.symm.toRingEquiv.toRingHom hm
  rw [Ideal.map_span, ← Set.range_comp] at h2
  have e1 : Φ.symm.toRingEquiv.toRingHom (Φ (x - algebraMap A _ (aug A G x))) = x - algebraMap A _ (aug A G x) :=
    Φ.symm_apply_apply _
  have e2 : (fun i => of A (e.symm (Multiplicative.ofAdd (Pi.single i 1))) - 1) =
      ⇑Φ.symm.toRingEquiv.toRingHom ∘ MvPowerSeries.X := funext fun i => by
    apply Φ.injective
    show Φ (of A _ - 1) = Φ (Φ.symm _)
    rw [AlgEquiv.apply_symm_apply, map_sub, map_one, coords_of_basis, add_sub_cancel_left]
  rwa [e1, ← e2] at h2

theorem exists_pow_eq_one [PComplete p A] {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p]))
    (F : Iwasawa A G →+* B) (h : ∀ g, IsOfFinOrder (F (of A g))) :
    ∃ M, 0 < M ∧ ∀ g, F (of A g) ^ M = 1 := by
  have : IsTopologicalGroup G := Topology.IsInducing.topologicalGroup e e.toHomeomorph.isInducing
  let γ : Fin d → G := fun i => e.symm (Multiplicative.ofAdd (Pi.single i 1))
  refine ⟨∏ i, orderOf (F (of A (γ i))), Finset.prod_pos fun i _ => (h _).orderOf_pos, fun g => ?_⟩
  set M := ∏ i, orderOf (F (of A (γ i)))
  let φ : G →ₜ* G := ⟨powMonoidHom M, continuous_pow M⟩
  let P := F.comp (push A φ).toRingHom
  have hP : ∀ g, P (of A g) = F (of A g) ^ M := fun g => by
    show F (push A φ (of A g)) = _
    rw [push_of, ← map_pow F, ← map_pow (of A)]; rfl
  have hle : Ideal.span (Set.range fun i => of A (γ i) - 1) ≤ RingHom.ker P := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show _ ∈ RingHom.ker P
    rw [RingHom.mem_ker, map_sub, map_one, hP, sub_eq_zero]
    exact orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have := hle (sub_algebraMap_aug_mem e (of A g))
  rw [RingHom.mem_ker, map_sub, hP, aug_of, map_one, map_one, sub_eq_zero] at this
  exact this

theorem exists_fin_char {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] (ι : K →+* L)
    [PComplete p A] {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p]))
    (F : Iwasawa A G →+* L) (h : ∀ g, IsOfFinOrder (F (of A g))) :
    ∃ χ : G →* Kˣ, IsOfFinOrder χ ∧ ∀ g, ι (χ g) = F (of A g) := by
  obtain ⟨M, hM, hF⟩ := exists_pow_eq_one e F h
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
  have hz : ∀ g, ∃ u : Kˣ, ι u = F (of A g) ∧ u ^ M = 1 := by
    intro g
    obtain ⟨i, -, hi⟩ := (hξ.map_of_injective ι.injective).eq_pow_of_pow_eq_one (hF g)
    refine ⟨(hξ.isUnit hM.ne').unit ^ i, by simp [hi], Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
    rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  choose u hu hu' using hz
  have inj : ∀ a b : Kˣ, ι a = ι b → a = b := fun a b hab => Units.ext (ι.injective hab)
  let χ : G →* Kˣ :=
    { toFun := u
      map_one' := inj _ _ (by simp [hu])
      map_mul' := fun a b => inj _ _ (by simp [hu]) }
  exact ⟨χ, isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, MonoidHom.ext fun g => hu' g⟩, hu⟩

end ArtinGaloisProofs.F8_zero
