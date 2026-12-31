import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Basic
noncomputable section
namespace ArtinAllFields.EF.MC.Det
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι Λ Λ' A A' G n m M : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [CommRing A'] {ρ : MatRep F.G ι Λ} {S T : F.Lev}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [AddCommGroup M] [Module A M]
  [PComplete p Λ] {v : B.PrimesAboveP F.K}

theorem exists_minor {k : Type} [Field k] {D : Matrix m n k} (h : ∀ y, y ᵥ* D = 0 → y = 0) : ∃ s : m → n, (D.submatrix id s).det ≠ 0 := by
  have li : LinearIndependent k D.row := vecMul_injective_iff.1 ((injective_iff_map_eq_zero D.vecMulLinear).2 h)
  obtain ⟨f, mem, -, ind⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range D.col)
  choose s hs using mem
  obtain rfl := funext hs
  let e := Fintype.equivFinOfCardEq (li.rank_matrix.symm.trans D.rank_eq_finrank_span_cols)
  exact ⟨s ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (ind.comp e e.injective))).ne_zero⟩

theorem presents_comp [Algebra Λ A] {H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {r : MatRep H ι A} {r' : MatRep G ι A} (φ : G ≃ₜ* H)
    (e : ∀ g, r' g = r (φ g)) {D : Matrix m n A} {u} (P : Presents (r.cocycleFam Λ ∅) D u) : Presents (r'.cocycleFam Λ ∅) D (u ∘ φ) := fun M _ _ _ _ => by
  have eq (g x) : r'.tensor M g x = r.tensor M (φ g) x := congrArg (mvec · x) (e g)
  suffices Set.BijOn (fun b : H → ι → M => b ∘ φ) (r.cocycleFam Λ ∅ M) (r'.cocycleFam Λ ∅ M) from this.comp (P M)
  refine ⟨fun b hb => ⟨fun g k => ?_, hb.2.comp φ.continuous, by simp⟩, φ.surjective.injective_comp_right.injOn,
    fun b hb => ⟨b ∘ φ.symm, ⟨fun g k => ?_, hb.2.comp φ.symm.continuous, by simp⟩, by ext; simp⟩⟩
  all_goals simp only [Function.comp, map_mul, hb.1, eq, φ.apply_symm_apply]

variable [IsLocalRing A] [Algebra Λ A] (h : ρ.IsRep Λ S.set) (reg : Regular (algebraMap Λ A) (cpt ρ v) fun g => padicIntHom p Λ (fixingCyclotomicCharacter g))
include h reg

theorem exists_local : ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) Λ) (u : _) (X : Matrix (Fin n) (Fin m) Λ) (δ : Λ),
    Presents ((cpt ρ v).cocycleFam Λ ∅) D u ∧ D * X = δ • 1 ∧ IsUnit (algebraMap Λ A δ) ∧ n = m + (1 + Module.finrank ℚ_[p] v.K) * Fintype.card ι := by
  obtain ⟨m, n, D, u, u', P, P', e⟩ := h.exists_presents_local (K := F.K) (B.place v.emb)
  obtain ⟨φ, hφ⟩ : ∃ e : v.K.fixingSubgroup ≃ₜ* ↥((B.place v.emb).D ⊓ F.G), ∀ s, (e s).1 = B.dec v.emb s := by
    have : CompactSpace v.K.fixingSubgroup := isCompact_iff_compactSpace.1 v.K.fixingSubgroup_isClosed.isCompact
    let e := MulEquiv.ofBijective (((B.dec v.emb).toMonoidHom.comp v.K.fixingSubgroup.subtype).codRestrict ((B.place v.emb).D ⊓ F.G)
      fun s => ⟨B.mem_D.2 ⟨_, rfl⟩, (B.loc F.K v.emb s).2⟩) ⟨fun a b e => Subtype.ext (B.dec_injective _ (congrArg Subtype.val e)), fun ⟨g, a, b⟩ => by
        obtain ⟨s, rfl⟩ := B.mem_D.1 a
        exact ⟨⟨s, (B.fixingSubgroup_fld F.K v.emb).ge b⟩, rfl⟩⟩
    have c : Continuous e.toEquiv := ((B.dec v.emb).continuous.comp continuous_subtype_val).subtype_mk _
    exact ⟨⟨e, c, c.continuous_symm_of_equiv_compact_to_t2⟩, fun _ => rfl⟩
  obtain ⟨s, hs⟩ := exists_minor (D := D.map (algebraMap Λ (ResidueField A))) fun y hy => by
    have m : mvec Dᵀ y = 0 := hy ▸ by ext; simp [mvec, vecMul, dotProduct, Algebra.smul_def, mul_comm]
    refine (P' _).injOn m (by ext; simp [mvec]) ?_
    have inv := (P' _).mapsTo m
    obtain ⟨w, hw⟩ := (residue_surjective (R := A)).comp_left (mvec u' y)
    rw [← hw] at inv ⊢
    refine funext fun i => ((residue_eq_zero_iff _).2 (reg.two w (fun g i => (residue_eq_zero_iff _).1 ?_) i)).trans (by simp [mvec])
    have : mvec _ _ i = residue A (w i) := congrFun (inv (B.loc F.K v.emb g⁻¹) (B.mem_D.2 ⟨_, rfl⟩)) i
    rw [Model.tate_eq h.p_mem ρ (padicIntHom p Λ), show Model.epsOn F.G (B.loc F.K v.emb g⁻¹) = fixingCyclotomicCharacter g⁻¹ from B.eps_dec, ← map_inv, inv_inv] at this
    have one := congrArg ((residue A).comp ((algebraMap Λ A).comp (padicIntHom p Λ))) (fixingCyclotomicCharacter g).mul_inv
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_one, RingHom.comp_apply, sub_eq_zero] at one ⊢
    simp only [← this, mvec, vecMul, dotProduct, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show residue A (w k * algebraMap Λ A (cpt ρ v g k i)) = _ * (padicIntHom p Λ (fixingCyclotomicCharacter g⁻¹) * cpt ρ v g k i) • residue A (w k)
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply Λ A (ResidueField A), map_mul, map_inv, ResidueField.algebraMap_eq]
    rw [← mul_assoc, ← mul_assoc, one]; ring
  refine ⟨m, n, D, u ∘ φ, (1 : Matrix (Fin n) (Fin n) Λ).submatrix id s * (D.submatrix id s).adjugate, (D.submatrix id s).det, 
    presents_comp φ (fun g => congrArg ρ (Subtype.ext (hφ g).symm)) P, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← mul_adjugate]; congr 1; ext; simp [mul_apply, one_apply]
  · exact (residue_ne_zero_iff_isUnit _).1 (((algebraMap Λ (ResidueField A)).map_det _).trans_ne hs)
  · rw [e, Dual.pDeg, if_pos (B.place_mem _), B.finrank_fld]

theorem exists_span [Module Λ M] [IsScalarTower Λ A M] {b} (hb : IsContCocycle Λ ((cpt ρ v).tensor M) ∅ b) :
    ∃ (n : ℕ) (z : Fin n → _) (x : Fin n → M), ∀ c : Form _ ι A, moduleFormValue c b = ∑ k, c.on (algebraMap Λ A) (cpt ρ v) (z k) • x k := by
  obtain ⟨m, n, D, u, X, δ, P, e, ⟨w, hw⟩, -⟩ := exists_local h reg
  obtain ⟨x, (hx : DetForm.act D x = 0), rfl⟩ := (P M).surjOn hb
  have z : D * (δ • 1 - X * D) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e]
  have : mvec (δ • 1 - X * D) x = w • x := by
    show DetForm.act _ x = _
    rw [DetForm.act_sub, DetForm.act_mul, hx]; ext; simp [DetForm.act_apply, one_apply, Units.smul_def, hw]
  generalize δ • 1 - X * D = Y at z this
  have : x = mvec Y (w⁻¹ • x) := (inv_smul_eq_iff.2 this).symm.trans (by ext; simp [mvec, Finset.smul_sum, smul_comm w⁻¹])
  refine ⟨n, fun k => ⟨_, (P Λ).mapsTo (x := (Y · k)) (funext fun i => congrFun₂ z i k)⟩, w⁻¹ • x, fun c => ?_⟩
  refine .trans ?_ (mval_mvec_eq_sum_smul c (fun g => (u g * Y).map (algebraMap Λ A)) (w⁻¹ • x))
  simp only [matVec_map_algebraMap, matVec_mul, ← this]

theorem mval_eq_sum_of_on_eq_sum [Module Λ M] [IsScalarTower Λ A M] {b} (hb : IsContCocycle Λ ((cpt ρ v).tensor M) ∅ b) {d : Form _ ι A} {c : n → Form _ ι A} {a : n → A}
    (e : d.on (algebraMap Λ A) (cpt ρ v) = ∑ k, a k • (c k).on (algebraMap Λ A) (cpt ρ v)) : moduleFormValue d b = ∑ k, a k • moduleFormValue (c k) b := by
  obtain ⟨_, z, x, H⟩ := exists_span h reg hb
  simp only [H, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

theorem finrank_le : FiniteDimensional (ResidueField A) (contCocycles Λ ((cpt ρ v).base (ResidueField A)).lin ∅) ∧
    Module.finrank (ResidueField A) (contCocycles Λ ((cpt ρ v).base (ResidueField A)).lin ∅) ≤ (1 + Module.finrank ℚ_[p] v.K) * Fintype.card ι := by
  obtain ⟨m, n, D, u, X, δ, P, e, un, c⟩ := exists_local h reg
  have ne : algebraMap Λ (ResidueField A) δ ≠ 0 := (un.map (residue A)).ne_zero
  let d := (D.map (algebraMap Λ (ResidueField A))).mulVecLin
  rw [show contCocycles Λ ((cpt ρ v).base (ResidueField A)).lin ∅ = d.ker.map (.pi fun g => ((u g).map (algebraMap Λ (ResidueField A))).mulVecLin) from
    SetLike.ext' (P.base_cocycle (ResidueField A) (ResidueField A)).image_eq.symm]
  refine ⟨inferInstance, (Submodule.finrank_map_le ..).trans ?_⟩
  have := d.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 fun y => ⟨X.map (algebraMap Λ _) *ᵥ (algebraMap Λ (ResidueField A) δ)⁻¹ • y, by
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, e]; ext; simp [smul_one_eq_diagonal, ne, -algebraMap_smul]⟩] at this
  simp only [finrank_top, Module.finrank_fin_fun] at this; omega

omit reg in
theorem xi_change [B.Over F.G] (ne : (tames S).Nonempty) (reg : ∀ v : B.PrimesAboveP F.K, Regular (algebraMap Λ A) (cpt ρ v) fun g => padicIntHom p Λ (fixingCyclotomicCharacter g))
    {c c' : Conds B F ι A} (W : ∀ v : B.PrimesAboveP F.K, Matrix (Half v × ι) (Half v × ι) A)
    (e : ∀ v i, (c' v i).on (algebraMap Λ A) (cpt ρ v) = ∑ k, W v i k • (c v k).on (algebraMap Λ A) (cpt ρ v)) :
    xi (algebraMap Λ A) ρ S c' = (∏ v, (W v).det) * xi (algebraMap Λ A) ρ S c := by
  obtain ⟨z, hz, n, D, u, P, H⟩ := exists_model B h ne
  rw [H, H, ← Selmer.det_blockDiagonal']
  refine det_rows P _ fun M _ _ _ _ b (hb : IsSymbol ..) v i => ?_
  have st (g : F.G) : g • z ∈ tames S := (defect B hz).stable g g.2 z hz
  rw [Fintype.sum_sigma, Fintype.sum_eq_single v fun w ne => by simp [blockDiagonal'_apply, ne.symm]]
  simp only [blockDiagonal'_apply_eq]
  refine mval_eq_sum_of_on_eq_sum h (reg v) ⟨fun g k => ?_, (hb.cont z hz).comp (B.loc F.K v.emb).continuous, by simp⟩ (e v i)
  show b (z, B.loc F.K v.emb (g * k) • z) = _
  rw [← hb.add _ hz _ (st (B.loc F.K v.emb g)) _ (st _), map_mul, mul_smul, hb.equiv]; rfl

end ArtinAllFields.EF.MC.Det
