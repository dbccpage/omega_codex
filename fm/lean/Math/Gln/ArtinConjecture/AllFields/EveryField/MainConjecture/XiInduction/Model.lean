import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.InducedSymbolRow
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
noncomputable section
namespace ArtinAllFields.EF.MC.XiInduction
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
open Gal
open ArtinAllFields.EF.MC.Det (moduleFormValue mval_mvec_eq_sum_smul)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {K F : Fld E} [B.Over K.G] {ι Λ A : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [CommRing A] {S : K.Lev} {t : Bool} {j : Blk.Unr p →+* Λ} {f : Λ →+* A} {ρ : MatRep K.G ι Λ}
  {U : OpenNormalSubgroup (𝔾 p)} (le : F.G ≤ K.G)

variable (B K ι) in
theorem card_idx : 2 * Fintype.card (Idx B K ι) = K.G.index * Fintype.card ι := by
  obtain ⟨e, -⟩ := B.exists_embEquiv K.K
  rw [Subgroup.index, ← Nat.card_congr e, Fintype.card_sigma, Finset.mul_sum]
  simp only [card_half]; simp [Finset.sum_mul]

variable (B ι) in
@[irreducible] def idxEquiv : Idx B F ι ≃ Idx B K ι × RelativeCosets K.G F.G := Fintype.equivOfCardEq <| by
  have : B.Over F.G := .mono ‹_› le
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [Fintype.card_prod, ← mul_assoc, card_idx, card_idx, ← Subgroup.relIndex_mul_index le, ← Nat.card_eq_fintype_card (α := RelativeCosets ..)]
  exact mul_rotate ..

variable (S) in
structure IsKernel (H : Subgroup K.G) : Prop where
  normal : H.Normal
  closed : IsClosed (H : Set K.G)
  proP : Net.QuotientIsVirtuallyProP p H
  unr : inertiaOff K.G S.set ⊆ H

theorem isKernel (h : ρ.IsRep Λ S.set) : IsKernel S (MonoidHom.ker ρ) := ⟨inferInstance, h.cont.isClosed_ker', h.cont.virtProP h.p_mem, h.unr⟩

theorem IsKernel.exists_le {I : Type} {H} {N : I → _} (h : IsKernel S H) (k : ∀ i, IsKernel S (N i)) (s : Finset I) :
    ∃ H' ≤ H, IsKernel S H' ∧ ∀ i ∈ s, H' ≤ N i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨H, le_rfl, h, by simp⟩
  | cons i s _ ih =>
    obtain ⟨H', l, ⟨_, a, b, c⟩, m⟩ := ih
    obtain ⟨_, a', b', c'⟩ := k i
    exact ⟨H' ⊓ N i, inf_le_left.trans l, ⟨inferInstance, a.inter a', b.inf b' a a', Set.subset_inter c c'⟩,
      (Finset.forall_mem_cons ..).2 ⟨inf_le_right, fun i h => inf_le_left.trans (m i h)⟩⟩

variable (B ι S) in
structure NetModel (H : Subgroup K.G) where
  (a b : ℕ)
  z : Place p
  hz : z ∈ tames S
  D : Net.Stage H → Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ K.G)
  u : Net.Stage H → Place p × Place p → Fin b → MonoidAlgebra ℤ K.G
  model : (Net.Eqns.symbol (inertiaOff K.G S.set) (tames S)).IsModel p D u
  bdd : (Net.Eqns.symbol (inertiaOff K.G S.set) (tames S)).Bounded
  e : Fin a × ι ⊕ Idx B K ι ≃ Fin b × ι

variable {H : Subgroup K.G} (N : NetModel B ι S H)

variable (B ι) in
open ArtinSoluble.Model in
theorem IsKernel.nonempty (h : IsKernel S H) (ne : (tames S).Nonempty) : ∃ H' ≤ H, Nonempty (NetModel B ι S H') := by
  obtain ⟨z, hz⟩ := ne
  have d := Det.defect B hz
  obtain ⟨ne, σ, _, v, hv, e⟩ := d.exists_reps
  have := h.normal
  have : Nonempty (Place p) := ⟨z⟩
  obtain ⟨c, D, u, -, m, -⟩ := (counts_H1 d.complex d.level (inertiaOff_le (H := H) d.level.2 h.unr) d.stable d.subset ⟨z, hz⟩ ne hv).exists_model
    (virtProP_inf_eps h.proP h.closed continuous_epsOn) continuous_epsOn inf_le_right
  refine ⟨_, inf_le_left, ⟨_, _, z, hz, D, u, m, Net.Eqns.bounded_symbol _ (mem_iff_reps d.stable hv), Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_sum, ← Fintype.card_congr (Equiv.sigmaProdDistrib (Half (B := B) (F := K)) ι)]
  simp only [Fintype.card_prod, Det.card_halves, Fintype.card_fin, ← add_mul]
  congr 1; simp only [Fld.G] at e ⊢; omega

namespace NetModel
theorem sol_iff (A : Type) [CommRing A] [Algebra A Λ] (V : MatRep K.G ι Λ) (M : Type) [AddCommGroup M] [Module Λ M] [Module A M] [IsScalarTower A Λ M] (b) :
    (Net.Eqns.symbol (inertiaOff K.G S.set) (tames S)).Sol A (fun g => V.tensor M g) b ↔ b ∈ V.H1 A S.set (tames S) M := Net.Eqns.sol_symbol

theorem presents {κ : Type} [Fintype κ] [DecidableEq κ] {V : MatRep K.G κ Λ} (h : V.IsRep Λ S.set) (k : H ≤ MonoidHom.ker V) :
    Presents (V.H1 Λ S.set (tames S)) (V.limMat Λ (Net.stages H) N.D) fun t => V.limRow Λ (Net.stages H) (N.u · t) :=
  N.model.presents N.bdd h.cont h.p_mem k (sol_iff Λ V)

def split : (Fin N.a × ι) × RelativeCosets K.G F.G ⊕ Idx B F ι ≃ (Fin N.a × ι ⊕ Idx B K ι) × RelativeCosets K.G F.G :=
  ((Equiv.refl _).sumCongr (idxEquiv B ι le)).trans (Equiv.sumProdDistrib ..).symm
def col := (N.split le).trans ((N.e.prodCongr (.refl _)).trans (.prodAssoc ..))

variable (V : MatRep K.G (ι × RelativeCosets K.G F.G) Λ)
def mat := (V.limMat Λ (Net.stages H) N.D).submatrix (Equiv.prodAssoc ..) (N.col le)
def val (a : RelativeCosets K.G F.G) (t : Place p × Place p) := (V.limRow Λ (Net.stages H) (N.u · t)).submatrix (·, a) (N.col le)
def det (f : Λ →+* A) (c : Conds B F ι A) : A := (fromRows ((N.mat le V).map f) (Det.rows f (N.val le V org) N.z c)).det

theorem det_eq {Λ₁ : Type} [CommRing Λ₁] [IsCNL Λ₁] [PComplete p Λ₁] {σ : MatRep F.G ι Λ₁} {χ : F.G →* Λˣ} (unr : UnramOutside K.G F.G S.set)
    (h : (kron ρ (mon _ χ)).IsRep Λ S.set) (k : H ≤ MonoidHom.ker (kron ρ (mon _ χ))) (hσ : σ.IsRep Λ₁ S.set) (ψ : Λ₁ →+* Λ) [IsLocalHom ψ]
    (e : (ρ.res le).twist χ = σ.map ψ) : ∃ w : Λˣ, ∀ {Λ' A : Type} [CommRing Λ'] [IsCNL Λ'] [CommRing A] (φ : Λ →+* Λ') [IsLocalHom φ] (f : Λ' →+* A) θ c,
      φ.comp ψ = θ → IsCycles f (σ.map θ) c → N.det le ((kron ρ (mon _ χ)).map φ) f c = f (φ w) * xi (f.comp θ) σ (S.above le) c := by
  have P := presents_down le S.isLevel.stable (Det.defect B N.hz).stable unr ((N.presents h k).reindex (.prodAssoc ..) (N.col le))
  rw [e] at P
  have : B.Over F.G := .mono ‹_› le
  obtain ⟨w, hw⟩ := Det.model_eq (S := S.above le) (hσ.localHom ψ) P N.hz
  obtain ⟨u, hu⟩ := xi_map (B := B) (S := S.above le) hσ ⟨_, N.hz⟩ ψ
  refine ⟨w⁻¹ * u, fun φ _ f θ c e cyc => ?_⟩
  subst e
  have := congrArg (f.comp φ ↑w⁻¹ * ·) ((hw (f.comp φ) c cyc).symm.trans (hu _ _ c cyc))
  simp only [← mul_assoc, ← map_mul, w.inv_mul, map_one, one_mul] at this
  refine .trans ?_ this
  unfold det mat val
  simp only [MatRep.limMat, MatRep.limRow, lim_map h]; rfl

variable [IsCNL A] [PComplete p Λ]

variable (U) in
theorem exists_matrix (h : ρ.IsRep Λ S.set) (k : H ≤ MonoidHom.ker ρ) {c : Conds B K ι A} (pos : ∀ v, AtEdge f (cpt ρ v) ∧ IsPos t j f (cpt ρ v) (c v)) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (X : Matrix n n (MonoidAlgebra A K.G)), (X.map (ev (1 : K.G →* A))).det ∣ xi f ρ S c ∧
      ∀ {F : Fld E} (le : F.G ≤ K.G), ∃ l : F.G, ∀ (χ : F.G →* Λˣ) σ (c : Conds B F ι A), (ρ.res le).twist χ = σ → (∀ g ∈ U, ∃ m, χ ⟨g, m⟩ = 1) →
        σ.IsRep Λ S.set → (∀ w, AtEdge f (cpt σ w) ∧ IsPos t j f (cpt σ w) (c w)) →
        ∃ m : A, ∀ η : F.G →* Λˣ, (∀ w ∈ pPlaces p, ∀ g : F.G, g.1 ∈ w.D → η g = χ g) → (∀ g ∈ U, ∃ m, η ⟨g, m⟩ = 1) →
          (kron ρ (mon _ η)).IsRep Λ S.set → H ≤ MonoidHom.ker (kron ρ (mon _ η)) →
          dt X ((mon _ η).map f) = f (η l) * m * N.det le (kron ρ (mon _ η)) f c := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ A, f = algebraMap Λ A := ⟨f.toAlgebra, rfl⟩
  choose d fr same using fun v => exists_from U (pos v).2 (pos v).1
  choose y y1 yW using fun x => exists_lim (K.K ⊓ U.toOpenSubgroup) h (Net.stages H) x inf_le_left (algebraMap Λ A)
  refine ⟨Fin N.a × ι ⊕ Idx B K ι, inferInstance, inferInstance, fromRows (of fun r s => y (N.D · r.1 (N.e s).1) r.2 (N.e s).2)
    (of fun r s => moduleFormValue (d r.1 r.2) fun g i => y (N.u · (N.z, B.loc K.K r.1.emb g • N.z) (N.e s).1) i (N.e s).2), ?_, fun {F} le => ?_⟩
  · obtain ⟨w, hw⟩ := Det.model_eq h ((N.presents h k).reindex (.refl _) N.e) N.hz
    rw [xi_change (c := d) h ⟨_, N.hz⟩ (fun v => (pos v).1.regular) 1 fun v i => by simp [one_apply, same], hw _ d fun v i x => ?_]
    · refine ((congrArg Matrix.det ?_).dvd.mul_left _).mul_left _
      ext (r | r) s
      · exact y1 ..
      · simp only [map_apply, fromRows_apply_inr, of_apply, moduleFormValue, map_finsuppSum, map_smul, y1]; rfl
    have := Det.mval_eq_sum_of_on_eq_sum (d := d v i) (c := fun _ : Unit => c v i) (a := 1) (b := fun g => mvec (cpt ρ v g) x - x) h (pos v).1.regular
      (.cobd ((pos v).1.cont.orbit x) (by simp)) (by simp [same])
    simp only [← matVec_map_algebraMap (R := Λ) (R' := A), Fintype.sum_unique, Pi.one_apply, one_smul] at this
    exact this.trans ((pos v).2.cycle i x)
  choose l hl using fun r : Idx B F ι => (fr _ (idxEquiv B ι le r).1.2).row le (pos _).1 (idxEquiv B ι le r).2 N.hz
  refine ⟨(Finset.univ.toList.map l).prod, fun χ σ c e triv rep pos => ?_⟩
  subst e
  choose m hm using fun r => hl r χ c triv rep pos
  refine ⟨(of m).det, fun η loc triv rep k => ?_⟩
  let W : Matrix _ _ A := of fun r s => algebraMap Λ A (η (l r)) * of m r s
  have P := (N.presents rep k).reindex (.prodAssoc ..) (N.col le)
  replace yW := fun x => yW x (mon K.G η) fun g m => mon_one η g fun s => triv _ (U.isNormal'.conj_mem' _ m.2 _)
  have := C.Gal.ArtinFormalism.det_congr (D := (N.mat le (kron ρ (mon _ η))).map (algebraMap Λ A))
    (U := of fun r => Det.rows (algebraMap Λ A) (N.val le (kron ρ (mon _ η)) (idxEquiv B ι le r).2) N.z d (idxEquiv B ι le r).1)
    (V := W * Det.rows (algebraMap Λ A) (N.val le (kron ρ (mon _ η)) org) N.z c) fun M _ _ x e r => by
      let _ := Module.compHom M (algebraMap Λ A)
      have : IsScalarTower Λ A M := .of_algebraMap_smul fun _ _ => rfl
      rw [matVec_map_algebraMap] at e
      rw [matVec_mul, Det.mulVec_rows_eq_moduleFormValue]
      refine (congrFun (Det.mulVec_rows_eq_moduleFormValue _ N.z d x) _).trans (hm r η (fun w => MonoidHom.ext fun g => ?_) M _ ((P M).mapsTo e))
      exact congrArg (fun u : Λˣ => u.1 • ρ _) (loc _ (B.place_mem w.emb) (B.loc F.K w.emb g) (B.mem_D.2 ⟨_, rfl⟩))
  refine (det_submatrix_equiv_self (N.split le) _).symm.trans ((congrArg Matrix.det ?_).trans (this.trans ?_))
  · ext (r | r) s
    · exact yW ..
    · have e : N.split le (.inr r) = (.inr (idxEquiv B ι le r).1, (idxEquiv B ι le r).2) := rfl
      simp only [submatrix_apply, e, comp_apply, map_apply, fromRows_apply_inr, of_apply, moduleFormValue, Finsupp.sum, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, yW]; rfl
  trans (fromBlocks (1 : Matrix ((Fin N.a × ι) × RelativeCosets K.G F.G) _ A) 0 0 W).det * N.det le (kron ρ (mon _ η)) (algebraMap Λ A) c
  · rw [det, ← det_mul, fromBlocks_mul_fromRows]; simp
  · rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_mul_column, map_list_prod]; simp
end NetModel

end ArtinAllFields.EF.MC.XiInduction
