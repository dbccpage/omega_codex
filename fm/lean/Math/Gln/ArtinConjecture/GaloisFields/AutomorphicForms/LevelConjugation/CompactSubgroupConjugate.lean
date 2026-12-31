import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.LevelConjugation₂
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : RamanujanSelberg.Pl F)

theorem mem_integralGL_iff₄ (g : GL (Fin n) (v.adicCompletion F)) :
    g ∈ RamanujanSelberg.KO v n ↔ (∀ a b, g.val a b ∈ v.adicCompletionIntegers F) ∧
      ∀ a b, (g⁻¹).val a b ∈ v.adicCompletionIntegers F := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun a b => (k.val a b).2, fun a b => ?_⟩
    rw [← map_inv]
    exact ((k⁻¹).val a b).2
  · rintro ⟨h, h'⟩
    refine ⟨⟨Matrix.of fun a b => ⟨_, h a b⟩, Matrix.of fun a b => ⟨_, h' a b⟩, ?_, ?_⟩, Units.ext (Matrix.ext fun a b => rfl)⟩
    all_goals
      refine Matrix.map_injective (f := ⇑(v.adicCompletionIntegers F).subtype) Subtype.val_injective
        ((Matrix.map_mul ..).trans (Eq.trans ?_ (Matrix.map_one _ (map_zero _) (map_one _)).symm))
    · exact g.mul_inv
    · exact g.inv_mul

theorem isOpen_integralGL₄ : IsOpen (RamanujanSelberg.KO v n : Set (GL (Fin n) (v.adicCompletion F))) := by
  have e : (RamanujanSelberg.KO v n : Set (GL (Fin n) (v.adicCompletion F))) =
      ⋂ a : Fin n, ⋂ b : Fin n, ((fun g : GL (Fin n) (v.adicCompletion F) => g.val a b) ⁻¹' (v.adicCompletionIntegers F : Set _)) ∩
        ((fun g : GL (Fin n) (v.adicCompletion F) => (g⁻¹).val a b) ⁻¹' (v.adicCompletionIntegers F : Set _)) := by
    ext g
    simp only [SetLike.mem_coe, mem_integralGL_iff₄, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h a b => ⟨h.1 a b, h.2 a b⟩, fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩⟩
  rw [e]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => IsOpen.inter ?_ ?_
  · exact (Valued.isOpen_valuationSubring _).preimage (Units.continuous_val.matrix_elem a b)
  · exact (Valued.isOpen_valuationSubring _).preimage
      ((Units.continuous_val.comp continuous_inv).matrix_elem a b)

theorem exists_conj (U : Subgroup (GL (Fin n) (v.adicCompletion F)))
    (hU : IsCompact (U : Set (GL (Fin n) (v.adicCompletion F)))) :
    ∃ g : GL (Fin n) (v.adicCompletion F), ∀ u ∈ U, g * u * g⁻¹ ∈ RamanujanSelberg.KO v n := by
  obtain ⟨t, htU, ht, hcov⟩ := hU.elim_finite_subcover_image (b := (U : Set (GL (Fin n) (v.adicCompletion F))))
    (c := fun l => (fun x => l⁻¹ * x) ⁻¹' (RamanujanSelberg.KO v n : Set _))
    (fun l _ => (isOpen_integralGL₄ v).preimage (continuous_const.mul continuous_id))
    (fun u hu => Set.mem_biUnion hu (by simp [one_mem]))
  let O := v.adicCompletionIntegers F
  let Lam : Submodule O (Fin n → v.adicCompletion F) :=
    Submodule.span O (⋃ l ∈ t, Set.range fun j => fun i => l.val i j)
  have hfg : Lam.FG := Submodule.fg_span (ht.biUnion fun l _ => Set.finite_range _)
  have hst : ∀ u ∈ U, ∀ x ∈ Lam, u.val *ᵥ x ∈ Lam := by
    intro u hu x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_iUnion, Set.mem_range] at hx
      obtain ⟨l, hl, j, rfl⟩ := hx
      obtain ⟨l', hl', hk⟩ := Set.mem_iUnion₂.1 (hcov (U.mul_mem hu (htU hl)))
      have hk' := ((mem_integralGL_iff₄ v _).1 hk).1
      have e : u.val *ᵥ (fun i => l.val i j) =
          ∑ c : Fin n, (⟨_, hk' c j⟩ : O) • (fun i => l'.val i c : Fin n → v.adicCompletion F) := by
        funext i
        have h2 : (u * l).val i j = (l' * (l'⁻¹ * (u * l))).val i j := by rw [mul_inv_cancel_left]
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply]
        refine h2.trans ((Matrix.mul_apply ..).trans (Finset.sum_congr rfl fun c _ => ?_))
        exact mul_comm _ _
      rw [e]
      refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [Set.mem_iUnion, Set.mem_range]
      exact ⟨l', hl', c, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
    | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
  obtain ⟨l, hl, -⟩ := Set.mem_iUnion₂.1 (hcov U.one_mem)
  have hsp : Submodule.span (v.adicCompletion F) (Lam : Set (Fin n → v.adicCompletion F)) = ⊤ := by
    have hcol := Matrix.linearIndependent_cols_iff_isUnit.2 l.isUnit
    have := hcol.span_eq_top_of_card_eq_finrank' (by simp)
    rw [eq_top_iff, ← this]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ?_
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨l, hl, j, rfl⟩
  have : Submodule.IsLattice (v.adicCompletion F) Lam := ⟨hfg, hsp⟩
  let b0 := Module.Free.chooseBasis O Lam
  let bK := b0.extendOfIsLattice (v.adicCompletion F)
  let e := bK.indexEquiv (Pi.basisFun (v.adicCompletion F) (Fin n))
  let b := b0.reindex e
  let bK' := bK.reindex e
  let P : Matrix (Fin n) (Fin n) (v.adicCompletion F) := Matrix.of fun i j => (b j).val i
  have hP : IsUnit P := by
    refine Matrix.linearIndependent_cols_iff_isUnit.1 ?_
    have : P.col = fun j => bK' j := by
      funext j i
      simp [P, bK', bK, b, Matrix.col]
    rw [this]
    exact bK'.linearIndependent
  refine ⟨hP.unit⁻¹, ?_⟩
  have key : ∀ u ∈ U, ∀ i j, (hP.unit⁻¹ * u * hP.unit).val i j ∈ O := by
    intro u hu i j
    let C : Matrix (Fin n) (Fin n) (v.adicCompletion F) :=
      Matrix.of fun c d => (b.repr ⟨u.val *ᵥ (b d).val, hst u hu _ (b d).2⟩ c : v.adicCompletion F)
    have hC : u.val * P = P * C := by
      refine Matrix.ext fun a d => ?_
      have h1 := congrArg (fun x : Lam => x.val a) (b.sum_repr ⟨u.val *ᵥ (b d).val, hst u hu _ (b d).2⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply] at h1
      show (u.val *ᵥ (b d).val) a = (P * C) a d
      rw [← h1, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    have : (hP.unit⁻¹ * u * hP.unit).val = C := by
      rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec, mul_assoc, hC, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [this]
    exact SetLike.coe_mem (b.repr ⟨u.val *ᵥ (b j).val, hst u hu _ (b j).2⟩ i)
  intro u hu
  rw [inv_inv, mem_integralGL_iff₄]
  refine ⟨key u hu, ?_⟩
  have h3 : (hP.unit⁻¹ * u * hP.unit)⁻¹ = hP.unit⁻¹ * u⁻¹ * hP.unit := by group
  rw [h3]
  exact key u⁻¹ (U.inv_mem hu)
end ArtinGaloisProofs.LevelConjugation₂
