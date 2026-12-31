import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FoxMatrixStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)

theorem trace_eq_restrict_add_quotient {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] [Module.Finite R V]
    (W : Submodule R V) [Module.Free R W] [Module.Finite R W] [Module.Free R (V ⧸ W)]
    (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    LinearMap.trace R V e = LinearMap.trace R W (e.restrict he) + LinearMap.trace R _ (W.mapQ W e he) := by
  classical
  let bW := Module.Free.chooseBasis R W
  let bQ := Module.Free.chooseBasis R (V ⧸ W)
  rw [LinearMap.trace_eq_matrix_trace R (Basis.sumQuot bW bQ), LinearMap.trace_eq_matrix_trace R bW,
    LinearMap.trace_eq_matrix_trace R bQ]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, LinearMap.toMatrix_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.sumQuot_inl]
    exact Basis.sumQuot_repr_inl_of_mem bW bQ _ (he (bW i).2) i
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Basis.sumQuot_repr_inr]
    conv_rhs => rw [← Basis.sumQuot_inr bW bQ j, W.mapQ_apply]
    rfl

theorem trace_det_eq_of_rank_one_smul {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (E : W ≃ₗ[R] R)
    (f : W →ₗ[R] W) (m : R) (hf : ∀ w, f w = m • w) :
    LinearMap.trace R W f = m ∧ LinearMap.det f = m := by
  let b : Basis Unit R W := (Basis.singleton Unit R).map E.symm
  rw [LinearMap.trace_eq_matrix_trace R b, ← LinearMap.det_toMatrix b]
  simp [Matrix.trace, LinearMap.toMatrix_apply, hf]

section
variable {R : Type} [CommRing R] {h : ℕ} (ξ : Fin h ⊕ Fin h → R)

def kaPhi : (Fin h ⊕ Fin h → R) →ₗ[R] R where
  toFun := mu ξ
  map_add' v w := by
    simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' c w := by
    simp only [mu, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem koszulMap_eq_mu (w) : kaPhi ξ w = mu ξ w := rfl

theorem Pp_eq_ker_kaPhi : SymplecticOrthogonal ξ = LinearMap.ker (kaPhi ξ) := Submodule.span_eq (LinearMap.ker (kaPhi ξ))

theorem mem_symplecticOrthogonal_iff (w) : w ∈ SymplecticOrthogonal ξ ↔ mu ξ w = 0 := by rw [Pp_eq_ker_kaPhi]; rfl

theorem mu_self_eq_zero : mu ξ ξ = 0 := Finset.sum_eq_zero fun i _ => by ring

theorem isUnit_mu_single_swap (i) (hi : IsUnit (ξ i)) : IsUnit (mu ξ (Pi.single i.swap 1)) := by
  rcases i with i | i
  · simpa [mu, Pi.single_apply] using hi
  · simpa [mu, Pi.single_apply] using hi

theorem ne_sum_swap (i : Fin h ⊕ Fin h) : i ≠ i.swap := by rcases i with i | i <;> simp

theorem card_ne_and_ne_swap (i : Fin h ⊕ Fin h) : Fintype.card {k // k ≠ i ∧ k ≠ i.swap} = 2 * h - 2 := by
  classical
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun k => k ≠ i ∧ k ≠ i.swap) = Finset.univ \ {i, i.swap} := by
    ext k; simp
  rw [this, Finset.card_univ_sdiff, Finset.card_pair (ne_sum_swap i)]
  simp [two_mul]

theorem nonempty_basis_Hk (i) (hi : IsUnit (ξ i)) : Nonempty (Basis (Fin (2 * h - 2)) R (OrthogonalModSpan ξ)) := by
  classical
  obtain ⟨a, ha⟩ := hi.exists_left_inv
  obtain ⟨b, hb⟩ := (isUnit_mu_single_swap ξ i hi).exists_left_inv
  let ψ : SymplecticOrthogonal ξ →ₗ[R] ({k // k ≠ i ∧ k ≠ i.swap} → R) :=
    { toFun := fun w k => w.1 k - w.1 i * a * ξ k
      map_add' := fun v w => by ext k; simp; ring
      map_smul' := fun c w => by ext k; simp; ring }
  have hs : Function.Surjective ψ := by
    intro t
    let v : Fin h ⊕ Fin h → R := fun k => if hk : k ≠ i ∧ k ≠ i.swap then t ⟨k, hk⟩ else 0
    refine ⟨⟨v - (mu ξ v * b) • Pi.single i.swap 1, ?_⟩, ?_⟩
    · rw [mem_symplecticOrthogonal_iff, ← koszulMap_eq_mu, map_sub, map_smul, koszulMap_eq_mu, koszulMap_eq_mu, smul_eq_mul, mul_assoc, hb]; ring
    · ext k
      simp [ψ, v, k.2.1, k.2.2, ne_sum_swap i]
  have hk : LinearMap.ker ψ = (Submodule.span R {ξ}).submoduleOf (SymplecticOrthogonal ξ) := by
    ext w
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.mem_span_singleton, LinearMap.mem_ker, Submodule.subtype_apply]
    constructor
    · intro hw
      refine ⟨w.1 i * a, ?_⟩
      have e1 : w.1 - (w.1 i * a) • ξ = (w.1 i.swap - w.1 i * a * ξ i.swap) • Pi.single i.swap 1 := by
        ext k
        by_cases h1 : k = i.swap
        · subst h1; simp
        · by_cases h2 : k = i
          · subst h2; simp [h1, mul_assoc, ha]
          · simpa [h1, ψ] using congrFun hw ⟨k, h2, h1⟩
      have e2 := congrArg (kaPhi ξ) e1
      rw [map_sub, map_smul, map_smul, koszulMap_eq_mu, koszulMap_eq_mu, koszulMap_eq_mu, mu_self_eq_zero, (mem_symplecticOrthogonal_iff ξ _).1 w.2] at e2
      have e3 : w.1 i.swap - w.1 i * a * ξ i.swap = 0 := by
        simp only [smul_eq_mul] at e2
        linear_combination (-b) * e2 - (w.1 i.swap - w.1 i * a * ξ i.swap) * hb
      rw [e3, zero_smul, sub_eq_zero] at e1
      exact e1.symm
    · rintro ⟨c, hc⟩
      ext k
      show w.1 k - w.1 i * a * ξ k = 0
      rw [← hc]; simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (-c * ξ k) * ha
  let E : OrthogonalModSpan ξ ≃ₗ[R] ({k // k ≠ i ∧ k ≠ i.swap} → R) :=
    (Submodule.quotEquivOfEq _ _ hk.symm).trans (ψ.quotKerEquivOfSurjective hs)
  exact ⟨((Pi.basisFun R _).map E.symm).reindex (Fintype.equivFinOfCardEq (card_ne_and_ne_swap i))⟩

theorem quotient_Pp_equiv_ring (i) (hi : IsUnit (ξ i)) : Nonempty (((Fin h ⊕ Fin h → R) ⧸ SymplecticOrthogonal ξ) ≃ₗ[R] R) := by
  obtain ⟨b, hb⟩ := (isUnit_mu_single_swap ξ i hi).exists_left_inv
  refine ⟨(Submodule.quotEquivOfEq _ _ (Pp_eq_ker_kaPhi ξ)).trans ((kaPhi ξ).quotKerEquivOfSurjective fun c => ⟨(c * b) • Pi.single i.swap 1, ?_⟩)⟩
  rw [map_smul, koszulMap_eq_mu, smul_eq_mul, mul_assoc, hb, mul_one]

theorem span_submoduleOf_Pp_equiv_ring (i) (hi : IsUnit (ξ i)) : Nonempty ((Submodule.span R {ξ}).submoduleOf (SymplecticOrthogonal ξ) ≃ₗ[R] R) := by
  obtain ⟨a, ha⟩ := hi.exists_left_inv
  let g : (Submodule.span R {ξ}).submoduleOf (SymplecticOrthogonal ξ) →ₗ[R] R :=
    LinearMap.proj i ∘ₗ (SymplecticOrthogonal ξ).subtype ∘ₗ Submodule.subtype _
  refine ⟨LinearEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).2 fun w hw => ?_, fun c => ?_⟩⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 w.2
    have hc' : c • ξ = w.1.1 := hc
    have h1 : w.1.1 i = 0 := hw
    rw [← hc', Pi.smul_apply, smul_eq_mul] at h1
    have h2 : c = 0 := by linear_combination a * h1 - c * ha
    apply Subtype.ext; apply Subtype.ext
    rw [← hc', h2, zero_smul]; rfl
  · refine ⟨⟨⟨(c * a) • ξ, (SymplecticOrthogonal ξ).smul_mem _ ((mem_symplecticOrthogonal_iff ξ _).2 (mu_self_eq_zero ξ))⟩,
      Submodule.mem_span_singleton.2 ⟨c * a, rfl⟩⟩, ?_⟩
    show c * a * ξ i = c
    rw [mul_assoc, ha, mul_one]
end

theorem koszulMiddleHomologyFree_holds : KoszulMiddleHomologyFree := by
  rintro R _ h ξ ⟨i, hi⟩
  refine ⟨nonempty_basis_Hk ξ i hi, fun J m h1 h2 => ?_⟩
  obtain ⟨bH⟩ := nonempty_basis_Hk ξ i hi
  obtain ⟨ET⟩ := quotient_Pp_equiv_ring ξ i hi
  obtain ⟨EB⟩ := span_submoduleOf_Pp_equiv_ring ξ i hi
  let L := (Submodule.span R {ξ}).submoduleOf (SymplecticOrthogonal ξ)
  let bL : Basis Unit R L := (Basis.singleton Unit R).map EB.symm
  have := Module.Free.of_basis bL
  have := Module.Finite.of_basis bL
  have := Module.Free.of_basis bH
  have := Module.Free.of_basis (Basis.sumQuot bL bH)
  have := Module.Finite.of_basis (Basis.sumQuot bL bH)
  have := Module.Free.of_equiv ET.symm
  let e := Matrix.toLin' J
  have hP : SymplecticOrthogonal ξ ≤ (SymplecticOrthogonal ξ).comap e := fun w hw => by
    rw [Submodule.mem_comap, mem_symplecticOrthogonal_iff]
    show mu ξ (J *ᵥ w) = 0
    rw [h2, (mem_symplecticOrthogonal_iff ξ w).1 hw, mul_zero]
  have hid : ∀ w : SymplecticOrthogonal ξ, w ∈ L → e.restrict hP w = w := fun w hw => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
    have hc' : c • ξ = w.1 := hc
    apply Subtype.ext
    show J *ᵥ w.1 = w.1
    rw [← hc', Matrix.mulVec_smul, h1]
  have hL : L ≤ L.comap (e.restrict hP) := fun w hw => by
    rw [Submodule.mem_comap, hid w hw]; exact hw
  have k1 := trace_det_eq_of_rank_one_smul EB ((e.restrict hP).restrict hL) 1 fun w => by
    rw [one_smul]; exact Subtype.ext (hid w.1 w.2)
  have k2 := trace_det_eq_of_rank_one_smul ET ((SymplecticOrthogonal ξ).mapQ _ e hP) m fun w => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_symplecticOrthogonal_iff, ← koszulMap_eq_mu,
      map_sub, map_smul, koszulMap_eq_mu, koszulMap_eq_mu]
    exact sub_eq_zero.2 (h2 w)
  refine ⟨L.mapQ L (e.restrict hP) hL, fun w => ⟨e.restrict hP w, rfl, rfl⟩, ?_, ?_⟩
  · have t1 := trace_eq_restrict_add_quotient (SymplecticOrthogonal ξ) e hP
    rw [trace_eq_restrict_add_quotient L _ hL, k1.1, k2.1, Matrix.trace_toLin'_eq] at t1
    rw [t1]; ring
  · have t1 := LinearMap.det_eq_det_mul_det (SymplecticOrthogonal ξ) e hP
    rw [LinearMap.det_eq_det_mul_det L _ hL, k1.2, k2.2, LinearMap.det_toLin'] at t1
    rw [t1]; ring

theorem exists_int_fixed_vector_mu_scaled : ∃ (ξ : Fin 2 ⊕ Fin 2 → ℤ) (J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (m : ℤ),
    (∃ i, IsUnit (ξ i)) ∧ J *ᵥ ξ = ξ ∧ ∀ w, mu ξ (J *ᵥ w) = m * mu ξ w :=
  ⟨fun _ => 1, 1, 1, ⟨.inl 0, isUnit_one⟩, by simp, by simp⟩

end ProPGrothendieck.IR
