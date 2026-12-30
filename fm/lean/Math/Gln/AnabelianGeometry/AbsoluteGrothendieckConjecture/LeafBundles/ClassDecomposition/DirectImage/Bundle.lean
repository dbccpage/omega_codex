import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.ActionDefs

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def reindexAddHom {α ι R : Type*} [AddCommMonoid R] (e : α ≃ ι) (F : (ι → R) →+ (ι → R)) : (α → R) →+ (α → R) where
  toFun w := F (w ∘ e.symm) ∘ e
  map_zero' := by
    have : ((0 : α → R) ∘ e.symm) = 0 := rfl
    rw [this, map_zero]; rfl
  map_add' v w := by
    have : (v + w) ∘ e.symm = v ∘ e.symm + w ∘ e.symm := rfl
    rw [this, map_add]; rfl

theorem reindexAddHom_comp {α ι R : Type*} [AddCommMonoid R] (e : α ≃ ι) (F : (ι → R) →+ (ι → R)) (w : α → R) :
    reindexAddHom e F w ∘ e.symm = F (w ∘ e.symm) := by
  funext x
  simp [reindexAddHom]

theorem reindexAddHom_iter {α ι R : Type*} [AddCommMonoid R] (e : α ≃ ι) (F : (ι → R) →+ (ι → R)) (w : α → R)
    (k : ℕ) : ((⇑(reindexAddHom e F))^[k] w) ∘ e.symm = (⇑F)^[k] (w ∘ e.symm) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', reindexAddHom_comp, ih]

theorem reindexAddHom_eq {α ι R : Type*} [AddCommMonoid R] (e : α ≃ ι) (F : (ι → R) →+ (ι → R)) (w : α → R) :
    reindexAddHom e F w = F (w ∘ e.symm) ∘ e := rfl

theorem submatrix_mulVec {α ι R : Type*} [Fintype α] [Fintype ι] [CommRing R] (e : α ≃ ι)
    (M : Matrix ι ι R) (w : α → R) : (M.submatrix e e).mulVec w = (M.mulVec (w ∘ e.symm)) ∘ e :=
  Matrix.submatrix_mulVec_equiv M w e e

theorem submatrix_mulVec_eq_self_iff {α ι R : Type*} [Fintype α] [Fintype ι] [CommRing R] (e : α ≃ ι)
    (M : Matrix ι ι R) (w : α → R) : (M.submatrix e e).mulVec w = w ↔ M.mulVec (w ∘ e.symm) = w ∘ e.symm := by
  rw [submatrix_mulVec]
  exact (Equiv.eq_comp_symm e _ _).symm

theorem forall_iff_forall_comp_symm {α ι R : Type*} (e : α ≃ ι) (P : R → Prop) (w : α → R) :
    (∀ i, P (w i)) ↔ ∀ x, P ((w ∘ e.symm) x) :=
  ⟨fun h x => h _, fun h i => by simpa using h (e i)⟩

theorem iSup_comp_equiv_symm {α ι : Type*} (e : α ≃ ι) (F : α → ℝ) : (⨆ x, F (e.symm x)) = ⨆ i, F i :=
  e.symm.iSup_comp (g := F)

variable (Y) in
def shrunkOpenSubgroup : Subgroup G := Classical.choose ((shrink_thm S Y.cs Y.cs_ne).2.2)

theorem shrunkOpenSubgroup_spec : IsOpen (shrunkOpenSubgroup Y : Set G) ∧
    ∀ σ ∈ shrunkOpenSubgroup Y, ‖connectionTwistFactor S Y.cs σ - 1‖ ≤ (p : ℝ)⁻¹ :=
  Classical.choose_spec ((shrink_thm S Y.cs Y.cs_ne).2.2)

def directImageSubgroup (N : leafBundle S L Y) : Subgroup G := N.H ⊓ shrunkOpenSubgroup Y

theorem directImageSubgroup_le (N : leafBundle S L Y) : directImageSubgroup N ≤ N.H := inf_le_left

theorem directImageSubgroup_open (N : leafBundle S L Y) : IsOpen (directImageSubgroup N : Set G) := by
  show IsOpen ((N.H : Set G) ∩ (shrunkOpenSubgroup Y : Set G))
  exact N.H_open.inter shrunkOpenSubgroup_spec.1

variable (Y) in
def directImageBundleOfAction (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) (hA : directImageActionAlgebraic N j)
    (hT : directImageActionContinuous N j (directImageSubgroup N) (directImageSubgroup_le N)) :
    polydiscConnectionBundle p Cp S.g (fun (σ : directImageSubgroup N) f => seriesActionHom Y σ f) (vectorFieldDerivation Y.gc) where
  n := Fintype.card (Fin N.B.n × (Fin S.h → Fin (p ^ j)))
  m := N.B.m * p ^ (j * S.h)
  e r := (directImageIdempotent Y N j r).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  e_mem r hr i k := directImageIdempotent_mem N hW j hr _ _
  e_idem r hr := by rw [Matrix.submatrix_mul_equiv, directImageIdempotent_mul N hW j hr hr]
  e_rank r hr := by
    rw [← directImageIdempotent_trace N hW j hr]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp (Fintype.equivFin _).symm (fun x => directImageIdempotent Y N j r x x)
  idempotent_compat r hr r' hr' _ := ⟨by rw [Matrix.submatrix_mul_equiv, directImageIdempotent_mul N hW j hr hr'],
    by rw [Matrix.submatrix_mul_equiv, directImageIdempotent_mul N hW j hr' hr]⟩
  na := reindexAddHom (Fintype.equivFin _).symm (directImageConnection Y N j)
  connectionMem r hr w hw := by
    have hw' := (forall_iff_forall_comp_symm (Fintype.equivFin _).symm _ w).1 hw.1
    have hf := (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2
    obtain ⟨h1, h2⟩ := directImageConnection_mem N hW j hr hw' hf
    refine ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm (· ∈ tateAlgebraEqualRadius Cp S.g r) _).2 ?_, ?_⟩
    · rw [reindexAddHom_comp]; exact h1
    · rw [submatrix_mulVec_eq_self_iff, reindexAddHom_comp]; exact h2
  nabla_leibniz r hr f hf w hw := by
    have hf' := (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2
    rw [reindexAddHom_eq, reindexAddHom_eq]
    have : (f • w) ∘ (Fintype.equivFin (Fin N.B.n × (Fin S.h → Fin (p ^ j)))).symm.symm =
        f • (w ∘ (Fintype.equivFin _).symm.symm) := rfl
    rw [this, directImageConnection_leib N hW j hr f hf']
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply]
  ρ σ := reindexAddHom (Fintype.equivFin _).symm (directImageAction N j ⟨(σ : G), directImageSubgroup_le N σ.2⟩)
  ρ_mem r hr σ w hw := by
    have hw' : w ∘ (Fintype.equivFin _).symm.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm _ w).1 hw.1, (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2⟩
    obtain ⟨h1, h2⟩ := (hA r hr).2.1 _ _ hw'
    refine ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm (· ∈ tateAlgebraEqualRadius Cp S.g r) _).2 ?_, ?_⟩
    · rw [reindexAddHom_comp]; exact h1
    · rw [submatrix_mulVec_eq_self_iff, reindexAddHom_comp]; exact h2
  ρ_one r hr w hw := by
    have hw' : w ∘ (Fintype.equivFin _).symm.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm _ w).1 hw.1, (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2⟩
    rw [reindexAddHom_eq]
    have h1 : (⟨((1 : directImageSubgroup N) : G), directImageSubgroup_le N (1 : directImageSubgroup N).2⟩ : N.H) = 1 := rfl
    rw [h1, (hA r hr).2.2.1 _ hw']
    funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  ρ_mul r hr σ τ w hw := by
    have hw' : w ∘ (Fintype.equivFin _).symm.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm _ w).1 hw.1, (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2⟩
    rw [reindexAddHom_eq, reindexAddHom_eq, reindexAddHom_comp]
    have h1 : (⟨((σ * τ : directImageSubgroup N) : G), directImageSubgroup_le N (σ * τ).2⟩ : N.H) =
        ⟨(σ : G), directImageSubgroup_le N σ.2⟩ * ⟨(τ : G), directImageSubgroup_le N τ.2⟩ := rfl
    rw [h1, (hA r hr).2.2.2.1 _ _ _ hw']
  ρ_semi r hr σ f hf w hw := by
    have hw' : w ∘ (Fintype.equivFin _).symm.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm _ w).1 hw.1, (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2⟩
    rw [reindexAddHom_eq, reindexAddHom_eq]
    have : (f • w) ∘ (Fintype.equivFin (Fin N.B.n × (Fin S.h → Fin (p ^ j)))).symm.symm =
        f • (w ∘ (Fintype.equivFin _).symm.symm) := rfl
    rw [this, (hA r hr).2.2.2.2.1 _ f hf _ hw']
    rfl
  ρ_bdd r hr σ := by
    obtain ⟨K, hK⟩ := (hT r hr).1 ⟨(σ : G), directImageSubgroup_le N σ.2⟩
    refine ⟨K, fun w hw => ?_⟩
    have hw' : w ∘ (Fintype.equivFin _).symm.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm _ w).1 hw.1, (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2⟩
    have h := hK _ hw'
    unfold pairVectorNorm at h
    unfold vectorGaussNorm
    have h1 : (⨆ i, polyradiusGaussNorm (fun _ : Fin S.g => r) (reindexAddHom (Fintype.equivFin _).symm
        (directImageAction N j ⟨(σ : G), directImageSubgroup_le N σ.2⟩) w i)) =
        ⨆ x, polyradiusGaussNorm (fun _ : Fin S.g => r)
          (directImageAction N j ⟨(σ : G), directImageSubgroup_le N σ.2⟩ (w ∘ (Fintype.equivFin _).symm.symm) x) := by
      rw [← iSup_comp_equiv_symm (Fintype.equivFin _).symm]
      exact iSup_congr fun x => by rw [← congrFun (reindexAddHom_comp _ _ w) x]; rfl
    have h2 : (⨆ i, polyradiusGaussNorm (fun _ : Fin S.g => r) (w i)) =
        ⨆ x, polyradiusGaussNorm (fun _ : Fin S.g => r) ((w ∘ (Fintype.equivFin _).symm.symm) x) := by
      rw [← iSup_comp_equiv_symm (Fintype.equivFin _).symm]
      rfl
    rw [h1, h2]
    exact h
  ρ_cont r hr w hw ε hε := by
    have hw' : w ∘ (Fintype.equivFin _).symm.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm _ w).1 hw.1, (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2⟩
    refine ((hT r hr).2 _ hw' ε hε).mono fun σ hσ => ?_
    unfold pairVectorNorm at hσ
    unfold vectorGaussNorm
    have h1 : (⨆ i, polyradiusGaussNorm (fun _ : Fin S.g => r) ((reindexAddHom (Fintype.equivFin _).symm
        (directImageAction N j ⟨(σ : G), directImageSubgroup_le N σ.2⟩) w - w) i)) =
        ⨆ x, polyradiusGaussNorm (fun _ : Fin S.g => r)
          ((directImageAction N j ⟨(σ : G), directImageSubgroup_le N σ.2⟩ (w ∘ (Fintype.equivFin _).symm.symm) -
            w ∘ (Fintype.equivFin _).symm.symm) x) := by
      rw [← iSup_comp_equiv_symm (Fintype.equivFin _).symm]
      exact iSup_congr fun x => by
        rw [Pi.sub_apply, Pi.sub_apply, ← congrFun (reindexAddHom_comp _ _ w) x]; rfl
    rw [h1]
    exact hσ
  v σ := connectionTwistFactor S Y.cs σ
  rho_nabla r hr σ w hw := by
    have hw' : w ∘ (Fintype.equivFin _).symm.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm (Fintype.equivFin _).symm _ w).1 hw.1, (submatrix_mulVec_eq_self_iff (Fintype.equivFin _).symm _ w).1 hw.2⟩
    rw [reindexAddHom_eq, reindexAddHom_comp, (hA r hr).2.2.2.2.2 _ _ hw', reindexAddHom_eq, reindexAddHom_eq]
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rfl

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
