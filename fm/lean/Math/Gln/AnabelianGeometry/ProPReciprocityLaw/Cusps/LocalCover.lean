import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Presentation
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Schemes

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Cusps
open AnabelianReciprocityLaw (Extension FieldCurve surfaceWord)
open AnabelianReciprocityLaw.Layers.Cusps (prod_ofFn_zpow mem_closure_zpowers closure_zpowers_le conj_mem_of_mem_closure_zpowers
  inv_conj_mem)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K}

theorem IsProSurfacePresentation.exists_separating {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ}
    {a b : Fin g → G} {c : Fin n → G} (h : IsProSurfacePresentation p a b c) (hgn : 2 < 2 * g + n) {i j : Fin n}
    (hji : j ≠ i) : ∃ N : Subgroup G, N.Normal ∧ IsClosed (N : Set G) ∧ c i ∉ N ∧ c j ∈ N := by
  obtain ⟨Q, _, _, x, y, hQ, ne⟩ := Wreath.exists_commutator_pow_ne_one p one_pos
  obtain ⟨a', b', k, hw, hi, hj⟩ : ∃ (a' b' : Fin g → Q) (k : Fin n → ℤ),
      surfaceWord a' b' (fun l => (x * y * x⁻¹ * y⁻¹) ^ k l) = 1 ∧ k i = 1 ∧ k j = 0 := by
    simp only [surfaceWord, prod_ofFn_zpow]
    obtain _ | g := g
    · obtain ⟨l, hi, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
      exact ⟨1, 1, Pi.single i 1 - Pi.single l 1, by simp, by simp [hi], by simp [hji, hj]⟩
    · exact ⟨Fin.cons y 1, Fin.cons x 1, Pi.single i 1, by simp [mul_assoc], by simp, by simp [hji]⟩
  obtain ⟨f, ⟨hf, -, -, hc⟩, -⟩ := h.2.2 _ _ _ _ hQ hw
  have hc : ∀ l, f (c l) = (x * y * x⁻¹ * y⁻¹) ^ k l := congrFun hc
  exact ⟨f.ker, inferInstance, hf.isClosed_fiber 1, by simpa [hc, hi] using ne, by simp [hc, hj]⟩

namespace IsProHyperbolic
variable (hX : IsProHyperbolic p X) {I J : Subgroup X.E}
include hX

theorem cuspGroup_eq_of_le (hI : I ∈ X.cuspGroups) (hJ : J ∈ X.cuspGroups) (hIJ : I ≤ J) : I = J := by
  obtain ⟨g, n, hgn, a, b, c, h, hc⟩ := hX.type
  obtain ⟨i, d, rfl⟩ := hc.subset hI
  obtain ⟨j, e, rfl⟩ := hc.subset hJ
  obtain rfl : j = i := by
    by_contra hji
    obtain ⟨N, hN, closed, hi, hj⟩ := h.exists_separating hgn hji
    obtain ⟨y, hy, hyd⟩ := closure_zpowers_le (H := N.map X.Δ.subtype)
      (X.isClosed_Δ.isClosedMap_subtype_val _ closed) ⟨_, hN.conj_mem _ hj e, rfl⟩ (hIJ (mem_closure_zpowers _))
    obtain rfl := Subtype.ext hyd
    exact hi (by simpa using hN.mem_comm hy)
  refine hIJ.antisymm (closure_zpowers_le isClosed_closure ?_)
  set I := (Subgroup.zpowers ((d * c j * d⁻¹ : X.Δ) : X.E)).topologicalClosure
  have hd : ((d * c j * d⁻¹ : X.Δ) : X.E) ∈ I := mem_closure_zpowers _
  simpa [mul_assoc] using inv_conj_mem (S := (I : Set X.E)) isClosed_closure (e := d * (e : X.E)⁻¹)
    (fun y hy => conj_mem_of_mem_closure_zpowers (H := I) isClosed_closure
      (by simpa [mul_assoc] using hd) (hIJ hy)) hd

omit [Fact p.Prime] in
theorem exists_cuspGroup_conj_mem (hI : I ∈ X.cuspGroups) (e : X.E) :
    ∃ J ∈ X.cuspGroups, ∀ x ∈ I, e * x * e⁻¹ ∈ J := by
  obtain ⟨g, n, -, a, b, c, -, hc⟩ := hX.type
  obtain ⟨i, d, rfl⟩ := hc.subset hI
  obtain ⟨J, hJ, he⟩ := hX.conj_mem e _ ⟨_, hI, mem_closure_zpowers _⟩
  obtain ⟨j, d', rfl⟩ := hc.subset hJ
  exact ⟨_, hJ, fun x => conj_mem_of_mem_closure_zpowers isClosed_closure he⟩

theorem permutesCuspGroups : PermutesCuspGroups X := fun e I hI => by
  obtain ⟨J, hJ, hIJ⟩ := hX.exists_cuspGroup_conj_mem hI e
  obtain ⟨I', hI', hJI⟩ := hX.exists_cuspGroup_conj_mem hJ e⁻¹
  obtain rfl : I = I' := hX.cuspGroup_eq_of_le hI hI' fun x hx => by simpa [mul_assoc] using hJI _ (hIJ x hx)
  have : I.map (MulAut.conj e).toMonoidHom = J :=
    le_antisymm (Subgroup.map_le_iff_le_comap.2 hIJ) fun x hx => ⟨_, hJI x hx, by simp [mul_assoc]⟩
  rwa [this]

end IsProHyperbolic

namespace Cusps
variable {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]

theorem eventually_exists_lift_mem (C : FieldCurve k) (j : κ →ₐ[k] C.Ω) {T : Set Gal(C.Ω/C.F)} (hT : T ∈ 𝓝 1) :
    ∀ᶠ σ in globalGalois κ, (∀ c, σ (algebraMap k κ c) = algebraMap k κ c) → ∃ s ∈ T, ∀ c, s (j c) = j (σ c) := by
  have geometric (s) : s ∈ C.geometric ↔ ∀ c, s (j c) = j c := by
    simp [C.mem_geometric, Descent.Models.isAlgebraic_iff j]
  have ho : IsOpen (interior T * SetLike.coe C.geometric) := isOpen_interior.mul_right
  obtain ⟨S, hS⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover (fun c => {s | s (j c) ≠ j c})
    (fun c => AnabelianReciprocityLaw.Layers.Places.isLocallyConstant_apply (j c) {j c}ᶜ) fun s hs => Set.mem_iUnion.2 <|
      not_forall.1 fun h => hs ⟨1, mem_interior_iff_mem_nhds.2 hT, s, (geometric s).2 h, one_mul s⟩
  have fix (c : κ) : ∀ᶠ σ in globalGalois κ, σ c = c := mem_iInf_of_mem c (mem_principal_self _)
  filter_upwards [S.eventually_all.2 fun c _ => fix c] with σ hσ hk
  obtain ⟨s, hs⟩ := C.exists_lift j (.ofRingEquiv hk)
  obtain ⟨t, ht, u, hu, rfl⟩ : s ∈ interior T * SetLike.coe C.geometric := by_contra fun h =>
    let ⟨c, hc, ne⟩ := Set.mem_iUnion₂.1 (hS h)
    ne ((hs c).symm.trans (congrArg j (hσ c hc)))
  exact ⟨t, interior_subset ht, fun c => ((hs c).trans (congrArg t ((geometric u).1 hu c))).symm⟩

theorem PuncturedModel.IsCover.induces [Algebra K k] {p : ℕ} {M : PuncturedModel p X k} {Y : PuncturedCover p X κ}
    [Algebra Y.E M.C.Ω] (h : M.IsCover Y.E) {j : κ →ₐ[k] M.C.Ω}
    (hj : ∀ c, algebraMap Y.E M.C.Ω (algebraMap κ Y.E c) = j c) {ι : AlgebraicClosure K →+* κ}
    (hθ : ∀ y, M.θ y = j (ι y)) {l : Filter (κ ≃+* κ)} (hl : l ≤ globalGalois κ)
    (hk : ∀ᶠ σ in l, ∀ c, σ (algebraMap k κ c) = algebraMap k κ c) : Y.Induces ι l := fun U hU S => by
  have hT : ∀ᶠ s in 𝓝 1, M.f s ∈ U ∧ ∀ y ∈ S, s (algebraMap Y.E M.C.Ω y) = algebraMap Y.E M.C.Ω y :=
    ((M.continuous.tendsto' 1 1 (map_one _)).eventually_mem hU).and <| S.eventually_all.2 fun y _ =>
      (stabilizer_isOpen_of_isIntegral (algebraMap Y.E M.C.Ω y)).mem_nhds (one_mem _)
  filter_upwards [hk.mp (hl (eventually_exists_lift_mem M.C j hT))] with σ ⟨s, ⟨hU, hS⟩, hs⟩
  obtain ⟨ε, symmetry, hε⟩ := h.exists_isSymmetry hj hs
  refine ⟨M.f s, hU, fun c => j.injective ?_, ε, symmetry,
    fun y hy => (algebraMap Y.E M.C.Ω).injective ((hε y).trans (hS y hy))⟩
  change j _ = j _
  rw [← hθ, M.proj_apply, hθ, hs]

theorem PuncturedModel.exists_induces [Algebra K k] (M : PuncturedModel p X k) (hX : IsProHyperbolic p X)
    (ι : AlgebraicClosure K →+* κ) (hι : ∀ x : K, ι (algebraMap K _ x) = algebraMap k κ (algebraMap K k x))
    {l : Filter (κ ≃+* κ)} (hl : l ≤ globalGalois κ)
    (hk : ∀ᶠ σ in l, ∀ c, σ (algebraMap k κ c) = algebraMap k κ c) : ∃ Y : PuncturedCover p X κ, Y.Induces ι l := by
  obtain ⟨M, j, hθ⟩ : ∃ (M : PuncturedModel p X k) (j : κ →ₐ[k] M.C.Ω), ∀ y, M.θ y = j (ι y) := by
    have j : κ →ₐ[k] M.C.Ω := IsAlgClosed.lift
    obtain ⟨e, he⟩ := M.exists_conj hX.permutesCuspGroups (j.toRingHom.comp ι) fun x =>
      (congrArg j (hι x)).trans (j.commutes _)
    exact ⟨M.conj hX.permutesCuspGroups e, j, he⟩
  obtain ⟨Y, _, h, hj⟩ := M.exists_cover hX j
  exact ⟨Y, h.induces hj hθ hl hk⟩

open AnabelianReciprocityLaw.Weights in
theorem exists_localCover [NumberField K] (hX : IsProHyperbolic p X) (h : IsGeometricWithCusps p X)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) :
    ∃ Y : PuncturedCover p X (PadicAlgCl p), Y.Induces ι (localGalois p) := by
  obtain ⟨v, hp, hv⟩ := AnabelianReciprocityLaw.DeRham.exists_place ι
  have := Algebra.charZero_of_charZero K (v.adicCompletion K)
  obtain ⟨M⟩ := exists_isGroupOfCurve_iff.1 (h.2 v hp)
  obtain ⟨L, _, j, hj⟩ : ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧
      ∃ j : v.adicCompletion K ≃+* L, ∀ x, (j (algebraMap K _ x)).1 = ι (algebraMap K _ x) :=
    ⟨_, CurvePlace.finiteDimensional_adjoin_range _,
      CurvePlace.exists_completion_equiv v (ι.comp (algebraMap K _)) hv⟩
  let _ := ((algebraMap L (PadicAlgCl p)).comp j.toRingHom).toAlgebra
  have : IsAlgClosure (v.adicCompletion K) (PadicAlgCl p) := ⟨inferInstance, ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := L) x).of_ringHom_of_comp_eq j.toRingHom (RingHom.id _)
      j.surjective Function.injective_id rfl⟩⟩
  refine M.exists_induces hX ι (fun x => (hj x).symm) (le_iInf fun c => le_principal_iff.2 ?_) ?_
  · exact (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) c).mem_nhds (one_mem _)
  · exact eventually_map.2 ((L.fixingSubgroup_isOpen.eventually_mem (one_mem _)).mono fun σ hσ c => hσ (j c))

end Cusps
end MainClauses.AnabelianReciprocity.ProP
