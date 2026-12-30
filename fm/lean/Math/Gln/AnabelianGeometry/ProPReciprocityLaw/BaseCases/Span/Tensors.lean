import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Span.Curve
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Tensors.SpanningFamilies
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Tensors.Weights

set_option autoImplicit false

open scoped MatrixGroups Topology UpperHalfPlane
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Span

variable {g k : ℕ} {L : Type} [Field L] [CharZero L]

theorem mem_span_linearForms {ι : Type} [Fintype ι] (x : ι → L) :
    x ∈ Submodule.span L (Set.range fun (r : L →ₗ[ℚ] ℚ) s => (r (x s) : L)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ L
  have h : ∑ i ∈ Finset.univ.biUnion fun s => (b.repr (x s)).support,
      b i • (fun s => (b.coord i (x s) : L)) = x := by
    ext s
    conv_rhs => rw [← b.linearCombination_repr (x s), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun s => (b.repr (x s)).support) (Finset.mem_univ s)) _ (by simp)]
    simp [Rat.smul_def, mul_comm]
  exact Set.mem_of_eq_of_mem h.symm
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.coord i, rfl⟩))

theorem weightZero_linearForm {O : Mx g L} (hO : Commute (StandardAlternatingMatrix₂ L g) O) {w : TensorCoordinates₂ g k ℚ}
    (hw : W0 (StandardAlternatingMatrix₂ ℚ g) w) (r : L →ₗ[ℚ] ℚ) :
    W0 (k := k) (StandardAlternatingMatrix₂ ℚ g) fun s => r (slotwiseTensorAction (fun _ => O) (fun t => (w t : L)) s) := by
  intro a b hab
  have hfix := hw a b hab
  have hcomm : Commute ((a • (1 : Mx g ℚ) + b • StandardAlternatingMatrix₂ ℚ g).map (Rat.castHom L)) O := by
    rw [← RingHom.mapMatrix_apply, map_add, map_rat_smul, map_rat_smul, map_one, RingHom.mapMatrix_apply,
      symplecticForm_map]
    exact ((Commute.one_left O).smul_left a).add_left (hO.smul_left b)
  generalize a • (1 : Mx g ℚ) + b • StandardAlternatingMatrix₂ ℚ g = T at hfix hcomm ⊢
  have h : slotwiseTensorAction (fun _ => T.map (Rat.castHom L)) (slotwiseTensorAction (fun _ => O) fun t => (w t : L)) =
      slotwiseTensorAction (fun _ => O) fun t => (w t : L) := by
    rw [← V.tensorProdAction_mul, hcomm.eq, V.tensorProdAction_mul]
    exact congrArg _ ((V.tensorProdAction_map (Rat.castHom L) T w).symm.trans (by rw [hfix]; rfl))
  generalize (slotwiseTensorAction (fun _ => O) fun t => (w t : L)) = x at h ⊢
  ext s
  rw [← congrFun h s]
  simp only [slotwiseTensorAction, map_apply, Rat.coe_castHom, ← Rat.cast_prod, ← Rat.smul_def, map_sum, map_smul,
    smul_eq_mul]

theorem spans_mul_block {G : Type} {μ : G → Mx g L} (h : V.Sp k μ) {o : G → Mat L g}
    (ho : ∀ u, (o u).det ≠ 0) : V.Sp k fun u => μ u * AH.blk (o u) 0 0 (o u) := by
  refine top_unique (h.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨u, w, hw, rfl⟩
  let f : TensorCoordinates₂ g k L →ₗ[L] TensorCoordinates₂ g k L :=
    ⟨⟨slotwiseTensorAction fun _ => μ u * AH.blk (o u) 0 0 (o u), Z.tensorProdAction_add _⟩, Z.tensorProdAction_smul _⟩
  have hf : slotwiseTensorAction (fun _ => μ u) (fun s => (w s : L)) =
      f (slotwiseTensorAction (fun _ => AH.blk (o u)⁻¹ 0 0 (o u)⁻¹) fun s => (w s : L)) := by
    simp [f, ← V.tensorProdAction_mul, mul_assoc, block_mul, mul_nonsing_inv _ (ho u).isUnit, block_one]
  rw [hf]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span f (mem_span_linearForms _))
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
  exact ⟨u, _, weightZero_linearForm (by simp [commute_iff_eq, standardForm_eq, block_mul]) hw r, rfl⟩

theorem spans_of_notVirtuallySolvable {G : Type} [Group G] {H : Subgroup G} {φ : G →* SL(2, L)}
    (h : NotVirtuallySolvable (H.map φ)) (e : MulAut SL(2, L)) :
    V.Sp k fun x : H => kr g (contragredient (e (φ x))) := by
  refine top_unique ((wtRow_of (H.map φ) L (contragredient.comp (e.toMonoidHom.comp (H.map φ).subtype)) g k
    (contragredient_injective.comp (e.injective.comp Subtype.val_injective)) h).ge.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨⟨_, x, hx, rfl⟩, w, hw, rfl⟩
  exact ⟨⟨x, hx⟩, w, hw, rfl⟩

theorem spanStep_of_slow (slow : Slow2) : SpanStep := by
  intro place symmetry density level curve transport K₀ n g Φ Y c l _ hS hF k
  obtain ⟨A, v, hA, hv, hT, halg⟩ := curve K₀ n g Φ Y c l hS hF
  have h₀ : Alg Φ (Complex.I • v) := by simpa [hT] using halg 1
  obtain ⟨N, hN⟩ := level g A hA
  obtain ⟨C, hC⟩ := slow K₀ n g Φ Y c l hS hF _ h₀
  obtain ⟨q, _, j, hq, hj⟩ := place (C + N + l + 1)
  have hgood := (hC q j.toRingHom (by omega)).1
  refine ⟨q, _, j.toRingHom, Complex.I • v, ?_⟩
  simp only [h₀, hgood, true_and]
  have hcm := periods_mul_complexStructure hS hF hA hv hT
  rcases g.eq_zero_or_pos with rfl | hg
  · have hempty {X : Type} (a b : Fin 0 → X) : a = b := Subsingleton.elim a b
    refine V.den_of lefRow hS hF _ hT (isSymplectic_curveBasis hA) hcm (V.spanning_dimension_zero _) (V.spanning_dimension_zero _) fun _ =>
      ⟨_, 1, 1, 1, one_ne_zero, h₀, hgood,
        ⟨hT, fun i => by simp, V.value_at_centre hF _ hT _, fun a m m' _ => ⟨1, fun i => ?_⟩⟩,
        ⟨1, hempty _ _⟩, hempty _ _, hempty _ _, hempty _ _⟩
    rw [V.value_at_centre hF _ hT, one_mul, hempty m m']
  obtain ⟨G, hG, hsym⟩ := symmetry l q j.toRingHom (by omega) hj
  obtain ⟨B, hB⟩ := transport K₀ n g Φ Y c l hS hF A v N q j hg hA hv hN
    (Nat.not_dvd_of_pos_of_lt hN.ne_zero.bot_lt (by omega)) hj h₀ hgood
  obtain ⟨H, hHG, hnear, hfst, hsnd⟩ := density l q G hG _ hB
  choose χ y γ o hy hgood' htr htate ho hrham using
    fun x : H => hnear x x.2 x.1.1 (hsym x (hHG x.2))
  refine V.den_of lefRow hS hF _ hT (isSymplectic_curveBasis hA) hcm (spans_of_notVirtuallySolvable hfst 1)
    (spans_mul_block (spans_of_notVirtuallySolvable hsnd (MulAut.conj B)) ho) fun x => ?_
  have hyT := hy x ▸ (htr x).1
  obtain ⟨ψ, D, hD, hhom, polarization_condition, hψ⟩ := exists_isogeny hS hF hA hv (χ x) (τ := UpperHalfPlane.I) hT hyT
  refine ⟨y x, ψ, D, γ x, hD, (hy x).symm ▸ halg _ hyT, hgood' x, htr x, (hy x).symm ▸ hhom, polarization_condition, ?_, ?_⟩
  · rw [hψ, Matrix.mul_smul, Matrix.mul_smul, htate, curveAction, mul_assoc, curveBasis_mul_inv hA]
    rfl
  · have hrat (X : Mx g ℚ) : (X.map ((↑) : ℚ → ℂ)).map j.toRingHom = X.map ((↑) : ℚ → ℂ_[q]) := by
      ext; simp
    have hint : (ψ.map ((↑) : ℤ → ℂ)).map j.toRingHom = ψ.map ((↑) : ℤ → ℂ_[q]) := by ext; simp
    have h := hrham x
    rw [cast_mul, curveAction.eq_1 A (B * _ * _)] at h
    simp only [mul_assoc, curveBasis_mul_inv hA] at h
    simp only [Matrix.map_mul, hrat, hint, hψ ℂ_[q], Matrix.mul_smul, Matrix.smul_mul,
      MulAut.conj_apply, mul_assoc]
    exact congrArg _ h

end MainClauses.AnabelianReciprocity.ProP.Seeds.Span
