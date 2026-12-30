import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ)
include hQ u
theorem constantCoeff_character_eq_one₄ (y : O) : constantCoeff (χ y) = 1 :=
  VirtuallySolubleAction.mem_closed_subgroup_of_generators_mem₄ (VirtuallySolubleAction.ub_of_uv hQ u) (((constantCoeff (σ := Fin h ⊕ Fin h) (R := ℤ_[p])).toMonoidHom.comp χ).eqLocus 1)
    (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp u.2.2.1) continuous_const) (fun i => show constantCoeff (χ (x i)) = 1 by simp [u.2.2.2]) y
include p2 in
theorem exists_ringHom_character_eq_of_constantCoeff_one (ψ : O →* SurfacePowerSeriesRing p h) (c : Continuous ψ) (h1 : ∀ y, constantCoeff (ψ y) = 1) : ∃ ev : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h, Continuous ev ∧ ∀ y, ev (χ y) = ψ y := by
  obtain ⟨ev, ⟨a, e⟩, -⟩ := (VirtuallySolubleAction.t_conj_range_of_uv foxVectorStatement_holds p2 hQ u).2.2.2 (Fin h ⊕ Fin h) (ψ.comp (⊤ : Subgroup O).subtype) (c.comp continuous_subtype_val) fun y => h1 y
  exact ⟨ev, a, fun y => DFunLike.congr_fun e ⟨y, trivial⟩⟩
include p2 in
theorem preservesAndLiftsToRing_of_mapsTo {E : Type} [Group E] (α : E →* MulAut Q) (ca : ∀ e, Continuous (α e)) {e : E} (h1 : ∀ y ∈ O, α e y ∈ O) (h2 : ∀ y ∈ O, α e⁻¹ y ∈ O) : preservesAndLiftsToRing α χ e := by
  let c : O →* O := ((α e).toMonoidHom.comp O.subtype).codRestrict O fun y => h1 y y.2
  let c' : O →* O := ((α e⁻¹).toMonoidHom.comp O.subtype).codRestrict O fun y => h2 y y.2
  have cc : Continuous c := ((ca e).comp continuous_subtype_val).subtype_mk _
  have cc' : Continuous c' := ((ca e⁻¹).comp continuous_subtype_val).subtype_mk _
  have c1 : ∀ y, c (c' y) = y := fun y => Subtype.ext (show α e (α e⁻¹ y) = y by rw [map_inv, MulAut.apply_inv_self])
  have c2 : ∀ y, c' (c y) = y := fun y => Subtype.ext (show α e⁻¹ (α e y) = y by rw [map_inv, MulAut.inv_apply_self])
  obtain ⟨σ, cσ, hσ⟩ := exists_ringHom_character_eq_of_constantCoeff_one p2 hQ u (χ.comp c') (u.2.2.1.comp cc') fun y => constantCoeff_character_eq_one₄ hQ u _
  obtain ⟨σ', cσ', hσ'⟩ := exists_ringHom_character_eq_of_constantCoeff_one p2 hQ u (χ.comp c) (u.2.2.1.comp cc) fun y => constantCoeff_character_eq_one₄ hQ u _
  have s1 : σ'.comp σ = RingHom.id _ := VirtuallySolubleAction.ringHom_ext_of_character (VirtuallySolubleAction.ub_of_uv hQ u) (cσ'.comp cσ) continuous_id fun y => by
    rw [RingHom.comp_apply, hσ, MonoidHom.comp_apply, hσ', MonoidHom.comp_apply, c1]; rfl
  have s2 : σ.comp σ' = RingHom.id _ := VirtuallySolubleAction.ringHom_ext_of_character (VirtuallySolubleAction.ub_of_uv hQ u) (cσ.comp cσ') continuous_id fun y => by
    rw [RingHom.comp_apply, hσ', MonoidHom.comp_apply, hσ, MonoidHom.comp_apply, c2]; rfl
  exact ⟨σ, σ', c, c', cσ, cσ', cc, cc', fun _ => rfl, fun _ => rfl, fun y => by rw [hσ, MonoidHom.comp_apply, c2], fun y => by rw [hσ', MonoidHom.comp_apply, c1],
    fun r => DFunLike.congr_fun s1 r, fun r => DFunLike.congr_fun s2 r⟩
theorem exists_dual_basis_padic_hom : ∃ lam : Fin h ⊕ Fin h → (O →* Multiplicative ℤ_[p]), (∀ i, Continuous (lam i)) ∧ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, (l y).toAdd = ∑ i, (l (x i)).toAdd * (lam i y).toAdd := by
  classical
  choose l cl h1 h2 using fun i : Fin h ⊕ Fin h => FinitelyGeneratedFields.et_ex u.2.1 (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, (l i (x k)).toAdd = if i = k then 1 else 0 := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  refine ⟨l, cl, fun m cm y => ?_⟩
  let D : Subgroup O :=
    { carrier := {y | (m y).toAdd = ∑ i, (m (x i)).toAdd * (l i y).toAdd}
      mul_mem' := fun {a b} ha hb => by
        show (m (a * b)).toAdd = ∑ i, (m (x i)).toAdd * (l i (a * b)).toAdd
        simp only [map_mul, toAdd_mul, mul_add, Finset.sum_add_distrib]
        rw [show (m a).toAdd = _ from ha, show (m b).toAdd = _ from hb]
      one_mem' := by
        show (m 1).toAdd = ∑ i, (m (x i)).toAdd * (l i 1).toAdd
        simp
      inv_mem' := fun {a} ha => by
        show (m a⁻¹).toAdd = ∑ i, (m (x i)).toAdd * (l i a⁻¹).toAdd
        simp only [map_inv, toAdd_inv, mul_neg, Finset.sum_neg_distrib]
        rw [show (m a).toAdd = _ from ha] }
  exact VirtuallySolubleAction.mem_closed_subgroup_of_generators_mem₄ (VirtuallySolubleAction.ub_of_uv hQ u) D (isClosed_eq (continuous_toAdd.comp cm) (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_toAdd.comp (cl i))))
    (fun k => show (m (x k)).toAdd = ∑ i, (m (x i)).toAdd * (l i (x k)).toAdd by simp [hl]) y
theorem exists_open_subgroup_pow_dvd_padic_hom (n : ℕ) : ∃ N : Subgroup Q, IsOpen (N : Set Q) ∧ N ≤ O ∧ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y : O, y.1 ∈ N → (p : ℤ_[p]) ^ n ∣ (l y).toAdd := by
  obtain ⟨l, cl, H⟩ := exists_dual_basis_padic_hom hQ u
  have dv : ∀ z : ℤ_[p], (p : ℤ_[p]) ^ n ∣ z ↔ ‖z‖ < (p : ℝ) ^ (-(n : ℤ) + 1) := fun z => by
    rw [← PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  let K : Subgroup O :=
    { carrier := {y | ∀ i, (p : ℤ_[p]) ^ n ∣ (l i y).toAdd}
      mul_mem' := fun {a b} ha hb i => by rw [map_mul, toAdd_mul]; exact dvd_add (ha i) (hb i)
      one_mem' := fun i => by rw [map_one, toAdd_one]; exact dvd_zero _
      inv_mem' := fun {a} ha i => by rw [map_inv, toAdd_inv]; exact (dvd_neg).2 (ha i) }
  have oK : IsOpen (K : Set O) := by
    have : (K : Set O) = ⋂ i, {y | ‖(l i y).toAdd‖ < (p : ℝ) ^ (-(n : ℤ) + 1)} := Set.ext fun y => by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← dv]; rfl
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_toAdd.comp (cl i)).norm continuous_const
  refine ⟨K.map O.subtype, u.1.isOpenMap_subtype_val _ oK, ?_, fun m cm y hy => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · obtain ⟨y', hy', e⟩ := hy
    obtain rfl : y' = y := Subtype.ext e
    rw [H m cm y']
    exact Finset.dvd_sum fun i _ => (hy' i).mul_left _
theorem exists_open_subgroup_pow_dvd_padic_hom_sub {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (α : E →* MulAut Q) (cα : Continuous fun z : E × Q => α z.1 z.2) (n : ℕ) :
    ∃ U : Subgroup E, U.index ≠ 0 ∧ ∀ e ∈ U, (∀ y ∈ O, α e y ∈ O) ∧ (∀ y ∈ O, α e⁻¹ y ∈ O) ∧
      ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y y' : O, y'.1 = α e y → (p : ℤ_[p]) ^ n ∣ (l y').toAdd - (l y).toAdd := by
  obtain ⟨N, oN, NO, H⟩ := exists_open_subgroup_pow_dvd_padic_hom hQ u n
  have mO : ∀ k : MulAut Q, (∀ y ∈ O, k y * y⁻¹ ∈ N) → ∀ y ∈ O, k y ∈ O := fun k a y hy => by
    simpa using O.mul_mem (NO (a y hy)) hy
  let U : Subgroup E :=
    { carrier := {e | (∀ y ∈ O, α e y * y⁻¹ ∈ N) ∧ ∀ y ∈ O, α e⁻¹ y * y⁻¹ ∈ N}
      mul_mem' := fun {a b} ha hb => ⟨fun y hy => by
          have := N.mul_mem (ha.1 _ (mO _ hb.1 y hy)) (hb.1 y hy)
          simpa [mul_assoc] using this, fun y hy => by
          have := N.mul_mem (hb.2 _ (mO _ ha.2 y hy)) (ha.2 y hy)
          simpa [mul_assoc] using this⟩
      one_mem' := ⟨fun y _ => by simp, fun y _ => by simp⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩ }
  have oU : IsOpen (U : Set E) := by
    have f1 : Continuous fun z : E × Q => α z.1 z.2 * z.2⁻¹ := cα.mul continuous_snd.inv
    have f2 : Continuous fun z : E × Q => α z.1⁻¹ z.2 * z.2⁻¹ := (cα.comp (continuous_fst.inv.prodMk continuous_snd)).mul continuous_snd.inv
    obtain ⟨a, b, oa, -, ha, hb, ab⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : E))) (O.isClosed_of_isOpen u.1).isCompact ((oN.preimage f1).inter (oN.preimage f2))
      (by
        rintro ⟨e, y⟩ ⟨rfl, -⟩
        exact ⟨show α (1 : E) y * y⁻¹ ∈ N by rw [map_one]; simp, show α (1 : E)⁻¹ y * y⁻¹ ∈ N by rw [inv_one, map_one]; simp⟩)
    exact U.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (oa.mem_nhds (ha rfl)) fun e he =>
      ⟨fun y hy => (ab (show (e, y) ∈ a ×ˢ b from ⟨he, hb hy⟩)).1, fun y hy => (ab (show (e, y) ∈ a ×ˢ b from ⟨he, hb hy⟩)).2⟩)
  have := U.quotient_finite_of_isOpen oU
  have := U.finiteIndex_of_finite_quotient
  refine ⟨U, Subgroup.FiniteIndex.index_ne_zero, fun e he => ⟨mO _ he.1, mO _ he.2, fun l cl y y' e' => ?_⟩⟩
  have := H l cl (y' * y⁻¹) (by simpa [e'] using he.1 y y.2)
  rwa [map_mul, map_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg] at this
include p2 in
theorem exists_coboundaryDefect_eq_sum : ∃ ρ : Fin h ⊕ Fin h → O × O → SurfacePowerSeriesRing p h, ∀ w ∈ ContinuousTwistedCocycles χ, ∀ q, coboundaryDefect χ w q = ∑ i, w (x i) * ρ i q := by
  choose a f1 _ using VirtuallySolubleAction.exists_foxVector p2 hQ u
  have e : ∀ w ∈ ContinuousTwistedCocycles χ, ∀ y, w y = ∑ i, a y i * w (x i) := fun w hw y => f1 y (SurfacePowerSeriesRing p h) (RingHom.id _) continuous_id w hw
  refine ⟨fun i q => a q.1 i * (χ q.2 - 1) - a q.2 i * (χ q.1 - 1), fun w hw q => ?_⟩
  rw [coboundaryDefect, e w hw q.1, e w hw q.2, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
