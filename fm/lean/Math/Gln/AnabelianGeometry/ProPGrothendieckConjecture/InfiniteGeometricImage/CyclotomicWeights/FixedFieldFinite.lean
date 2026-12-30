import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.GeometricFiniteness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential

noncomputable section
namespace ProPGrothendieck.SO.S
open IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {K k E : Type} [Field K] [CharZero K] [Field k] [Algebra K k] [IsAlgClosure K k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
theorem nn_desc (pf : IR.SingleIrreducibleLayer.FiniteOverTranscendentalClosure) (hp : IR.SingleIrreducibleLayer.RamifiedPlaceExists) (o : p ≠ 2) (pt : IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) (ρ : E →* (k ≃ₐ[K] k)) (c : Continuous ρ) (fd : FiniteDimensional K (fixedField ρ.range)) (l : E → ℚ_[p]) (cl : Continuous l) (ad : ∀ x y, l (x * y) = l x + l y)
    (h0 : ∀ e, ρ e = 1 → l e = 0) (e : E) (he : l e ≠ 0) : ∃ (ι : k →+* PadicAlgCl p) (e : E), FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) ∧ (∀ y, ‖ι y‖ ≤ 1 → ‖ι (ρ e y) - ι y‖ < 1) ∧ l e ≠ 0 := by
  obtain ⟨M, m⟩ := isCompact_univ.exists_bound_of_continuousOn cl.continuousOn
  have M0 : 0 < M + 1 := by linarith [(norm_nonneg _).trans (m 1 trivial)]
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p))
  obtain ⟨s, s0, s1⟩ := NormedField.exists_norm_lt ℚ_[p] (div_pos p0 M0)
  have h : ∀ y, ‖s * l y‖ ≤ (p : ℝ)⁻¹ := fun y => by rw [norm_mul]; nlinarith [m y trivial, (lt_div_iff₀ M0).1 s1]
  have x := fun x y => (SenTheoryCharts.ex_holds₂ p ℚ_[p] o (by simp)).1 _ _ (h x) (h y)
  have x1 : ∀ y, ‖NormedSpace.exp (s * l y) - 1‖ = ‖s * l y‖ := fun y => by simpa only [h0 1 (map_one ρ), mul_zero, NormedSpace.exp_zero, sub_zero] using (x y 1).2.1
  let χ : E →* ℤ_[p] := ⟨⟨fun y => ⟨NormedSpace.exp (s * l y), by
    rw [← sub_add_cancel (NormedSpace.exp _) 1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((x1 y).trans_le ((h y).trans (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (NeZero.pos p))))) norm_one.le)⟩,
    Subtype.ext (by simp [h0 1 (map_one ρ)])⟩, fun a b => Subtype.ext ((congrArg NormedSpace.exp (by rw [ad, mul_add])).trans ((x a b).2.2 (.all _ _)))⟩
  have cχ : Continuous χ := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun a => tendsto_iff_norm_sub_tendsto_zero.2
    ((tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_const.mul cl).tendsto a)).congr fun y => (x y a).2.1.symm)) _
  have k1 : ∀ y, χ.toHomUnits y = 1 ↔ l y = 0 := fun y => Units.ext_iff.trans (Subtype.ext_iff.trans (sub_eq_zero.symm.trans (norm_eq_zero.symm.trans ((x1 y).congr_left.trans (by simp [norm_pos_iff.1 s0])))))
  have f : ∀ y, IsOfFinOrder (χ.toHomUnits y) ↔ l y = 0 := fun y => ⟨fun a => (isOfFinOrder_iff_pow_eq_one.1 a).elim fun n a => by
    have : l (y ^ n) = n • l y := congrArg Multiplicative.toAdd (map_pow (MonoidHom.mk' (fun y => Multiplicative.ofAdd (l y)) ad) y n)
    simpa [(k1 _).1 ((map_pow ..).trans a.2), a.1.ne'] using this, fun a => (k1 y).2 a ▸ IsOfFinOrder.one⟩
  exact (IR.SingleIrreducibleLayer.exists_inertial_not_isOfFinOrder_of_finite_on_ker pf hp o pt ρ c fd χ.toHomUnits (Units.continuous_iff.2 ⟨cχ, cχ.comp continuous_inv⟩) (fun e a => (f e).2 (h0 e a)) e (mt (f e).1 he)).imp fun _ a => a.imp fun e a => ⟨a.1, a.2.1, mt (f e).2 a.2.2⟩
omit [IsTopologicalGroup E] in
theorem nn_lift (ρ : E →* (k ≃ₐ[K] k)) (c : Continuous ρ) (fd : FiniteDimensional K (fixedField ρ.range)) (ι : k →+* PadicAlgCl p) (fι : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c)))) :
    ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1, ∃ e, ∀ y, ι (ρ e y) = σ (ι y) := by
  let b := Module.finBasis K (fixedField ρ.range)
  filter_upwards [(fixingSubgroup_isOpen (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c)))).mem_nhds (one_mem _), eventually_all.2 fun i =>
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (ι (b i))).mem_nhds (one_mem _)] with σ u v
  let := ι.toAlgebra
  let := (ι.comp (algebraMap K k)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := k) (A := PadicAlgCl p) fun _ => rfl
  let τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p := .ofRingEquiv (f := σ.toRingEquiv) fun a => u ⟨_, subset_adjoin _ _ ⟨a, rfl⟩⟩
  have t : ∀ y, ι (τ.restrictNormal k y) = σ (ι y) := τ.restrictNormal_commutes k
  obtain ⟨e, h⟩ := (InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.range, (isCompact_range c).isClosed⟩).le ((IntermediateField.mem_fixingSubgroup_iff _ (τ.restrictNormal k)).2 fun x m =>
    LinearMap.congr_fun (b.ext (f₁ := (τ.restrictNormal k).toLinearMap ∘ₗ (fixedField ρ.range).val.toLinearMap) (f₂ := (fixedField ρ.range).val.toLinearMap) fun i => ι.injective ((t _).trans (v i))) ⟨x, m⟩)
  exact ⟨e, h ▸ t⟩
theorem nn_fd {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (r : G →* (k ≃ₐ[K] k)) (c : Continuous r) (fd : FiniteDimensional K (fixedField r.range)) (ϖ : E →* G) (cϖ : Continuous ϖ)
    (o : IsOpen (ϖ.range : Set G)) (U : Subgroup E) (u : IsOpen (U : Set E)) : FiniteDimensional K (fixedField ((r.comp ϖ).comp U.subtype).range) := by
  have a : ∀ {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [T2Space B] (f : A →* B), Continuous f → IsOpen (f.range : Set B) →
      ∀ V : Subgroup A, IsOpen (V : Set A) → IsOpen (V.map f : Set B) := fun f c o V v => by
    convert o.isOpenMap_subtype_val _ (SenTheoryCharts.isOpen_map_subgroup_of_surjective f.rangeRestrict (c.subtype_mk _) f.rangeRestrict_surjective V v) using 1
    exact (Set.image_image Subtype.val f.rangeRestrict V).symm
  have := a r c ((InfiniteGalois.fixingSubgroup_fixedField ⟨r.range, (isCompact_range c).isClosed⟩).subst (motive := fun S : Subgroup (k ≃ₐ[K] k) => IsOpen (S : Set (k ≃ₐ[K] k))) (fixingSubgroup_isOpen _)) _ (a ϖ cϖ o U u)
  rw [MonoidHom.range_comp, Subgroup.range_subtype, ← Subgroup.map_map, ← InfiniteGalois.isOpen_iff_finite, InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ this⟩]
  exact this
end ProPGrothendieck.SO.S
