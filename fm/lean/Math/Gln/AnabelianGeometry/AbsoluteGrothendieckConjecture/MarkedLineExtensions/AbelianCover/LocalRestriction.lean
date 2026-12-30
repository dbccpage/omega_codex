import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.CuspImages

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] {q : Uab pr M →* F1}
  {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F1} {s : G1 →* E} {n' : ℕ} {y1 : Fin n' → F1}
  {cb : Fin n' → Fin (m + 3)} {tb : Fin n' → E}
  {κ : E →* MulAut F1}

theorem gm_lc {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L] (z : L) :
    IsLocallyConstant (fun σ : L ≃ₐ[K] L => σ z) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun σ => ⟨(fun τ => σ⁻¹ * τ) ⁻¹'
    (MulAction.stabilizer (L ≃ₐ[K] L) z : Set (L ≃ₐ[K] L)),
    (stabilizer_isOpen_of_isIntegral z).preimage (by fun_prop), by simp, fun τ hτ => ?_⟩
  have h : σ⁻¹ (τ z) = z := hτ
  rw [← congrArg σ h]
  exact (σ.apply_symm_apply _).symm

theorem gm_closed (hm : Mark pr x) : IsClosed (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) := by
  have h : (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) = ⋂ z : Kb k, {g : E × padicAbsGaloisGroup p | (ι (pr g.1 z) = g.2 (ι z)) = True} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, eq_iff_iff, iff_true]
    rfl
  rw [h]
  exact isClosed_iInter fun z => (((gm_lc z).comp_continuous (hm.cont.comp continuous_fst)).comp₂
    ((gm_lc (ι z)).comp_continuous continuous_snd) (fun a b => ι a = b)).isClosed_fiber True

theorem gm_onto [Algebra k ℚ_[p]] (hm : Mark pr x)
    (hι : ∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) :
    Function.Surjective (prG pr p ι) := by
  intro τ
  let : Algebra (Kb k) (Qb p) := ι.toAlgebra
  have : IsScalarTower k (Kb k) (Qb p) := IsScalarTower.of_algebraMap_eq (fun c =>
    (IsScalarTower.algebraMap_apply k ℚ_[p] (Qb p) c).trans (hι c).symm)
  let φ : Qb p ≃ₐ[k] Qb p := τ.restrictScalars k
  obtain ⟨e, -, he⟩ := hm.onto (φ.restrictNormal (Kb k)) 0
  exact ⟨⟨(e, τ), fun z => by rw [he]; exact AlgEquiv.restrictNormal_commutes φ (Kb k) z⟩, rfl⟩

theorem gm_ker (g : Gam pr p ι) (h : (g : E × padicAbsGaloisGroup p).2 = 1) : (g : E × padicAbsGaloisGroup p).1 ∈ pr.ker :=
  AlgEquiv.ext fun z => ι.injective (by have h1 := g.2 z; rw [h] at h1; exact h1)

def th (pr : E →* AbsGaloisGroup₂ k) (ι : Kb k →+* Qb p) : pr.ker →* Gam pr p ι :=
  MonoidHom.mk' (fun f => ⟨(f, 1), fun z => by rw [show pr f = 1 from f.2]; rfl⟩)
    fun _ _ => Subtype.ext (Prod.ext rfl (one_mul _).symm)

theorem th_range : (th pr ι).range = (prG pr p ι).ker := by
  ext g
  exact ⟨fun ⟨f, h⟩ => h ▸ rfl, fun h => ⟨⟨_, gm_ker g h⟩, Subtype.ext (Prod.ext rfl (Eq.symm h))⟩⟩

variable [CompactSpace E] [TotallyDisconnectedSpace E]

theorem exists_open_neighbourhoods_local_restriction (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) {V : Set F1} (hV : IsOpen V) (h1 : 1 ∈ V) :
    ∃ (N : Subgroup E) (W : Subgroup (padicAbsGaloisGroup p)), N.Normal ∧ IsOpen (N : Set E) ∧ IsOpen (W : Set (padicAbsGaloisGroup p)) ∧
      (∀ f ∈ pr.ker, f ∈ N → ∃ h : f ∈ Uab pr M, q ⟨f, h⟩ ∈ V) ∧ W ≤ G1 ∧
      ∀ τ : G1, (τ : padicAbsGaloisGroup p) ∈ W → s τ ∈ N := by
  obtain ⟨A, hA, hA'⟩ := isOpen_induced_iff.1 (isOpen_characterKernel₂ (M := M) hm)
  obtain ⟨B, hB, hB'⟩ := isOpen_induced_iff.1 (hV.preimage hC.cont)
  have h2 : ∀ u : pr.ker, (u : E) ∈ A ↔ (u : E) ∈ Uab pr M := fun u => Set.ext_iff.1 hA' u
  have h3 : ∀ u : Uab pr M, (u : E) ∈ B ↔ q u ∈ V := fun u => Set.ext_iff.1 hB' u
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hA.inter hB)
    ⟨(h2 1).2 (one_mem _), (h3 1).2 (by simpa using h1)⟩
  refine ⟨N.toSubgroup, (N.toSubgroup.comap s).map G1.subtype, N.isNormal', N.isOpen,
    hC.opn.isOpenMap_subtype_val _ (N.isOpen.preimage hC.sc), fun f hf h => ?_, Subgroup.map_subtype_le _, ?_⟩
  · have h4 := (h2 ⟨f, hf⟩).1 (hN h).1
    exact ⟨h4, (h3 ⟨f, h4⟩).1 (hN h).2⟩
  · rintro τ ⟨τ', h, h'⟩
    exact (Subtype.ext h' : τ' = τ) ▸ h

theorem gm_mor (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (e : Gam pr p ι) :
    IsOpenOuterEquivariant p (prG pr p ι e) ρ1 ρ1 (κ (e : E × padicAbsGaloisGroup p).1) := by
  obtain ⟨N, W, hN, -, hW, h1, -, h2⟩ := exists_open_neighbourhoods_local_restriction hm hC isOpen_univ trivial
  refine ⟨W ⊓ W.comap (MulAut.conj (prG pr p ι e)).toMonoidHom,
    hW.inter (hW.preimage (f := fun τ => prG pr p ι e * τ * (prG pr p ι e)⁻¹) (by fun_prop)), fun τ τ' h h' => ?_⟩
  let g : Gam pr p ι := e * ⟨_, hC.so τ⟩ * e⁻¹ * (⟨_, hC.so τ'⟩ : Gam pr p ι)⁻¹
  have h3 : (g : E × padicAbsGaloisGroup p).2 = 1 := mul_inv_eq_one.2 h'.symm
  obtain ⟨h4, -⟩ := h1 _ (gm_ker g h3)
    (mul_mem (hN.conj_mem _ (h2 τ h.1) (e : E × padicAbsGaloisGroup p).1) (inv_mem (h2 τ' (h' ▸ h.2))))
  refine ⟨q ⟨_, h4⟩, fun y => ?_⟩
  rw [← conjugationAction_coe_eq_conj hC hκ, ← conjugationAction_section_eq hC hκ, ← conjugationAction_section_eq hC hκ]
  simp [g]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
