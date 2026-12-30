import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.Dimension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.h0iso0n2
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem common_ev {L V T : Type} [Field L] [IsAlgClosed L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (R : T → Module.End L V) (hc : ∀ s t, Commute (R s) (R t)) :
    ∀ (m : ℕ) (W : Submodule L V), Module.finrank L W ≤ m → W ≠ ⊥ → (∀ t, ∀ v ∈ W, R t v ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ t, ∃ a : L, R t v = a • v
  | 0, W, hm, hW, _ => absurd (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hm)) hW
  | m + 1, W, hm, hW, hst => by
    by_cases h : ∀ t, ∃ a : L, ∀ v ∈ W, R t v = a • v
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hW
      exact ⟨v, hv, hv0, fun t => (h t).imp fun a ha => ha v hv⟩
    · push Not at h
      obtain ⟨t, ht⟩ := h
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
      obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue ((R t).restrict (hst t))
      obtain ⟨u, hu, hu0⟩ := ha.exists_hasEigenvector
      have hu' : R t (u : V) = a • (u : V) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hu)
      let W' : Submodule L V := W ⊓ (R t).eigenspace a
      have hne : W' ≠ ⊥ := (Submodule.ne_bot_iff _).2
        ⟨u, ⟨u.2, Module.End.mem_eigenspace_iff.2 hu'⟩, fun e => hu0 (Subtype.ext e)⟩
      have hlt : W' < W := by
        refine lt_of_le_of_ne inf_le_left fun e => ?_
        obtain ⟨v, hv, hva⟩ := ht a
        exact hva (Module.End.mem_eigenspace_iff.1 (e.symm ▸ hv : v ∈ W').2)
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨v, hv, h1⟩ := common_ev R hc m W' (by omega) hne fun s v hv =>
        ⟨hst s v hv.1, Module.End.mem_eigenspace_iff.2 (by
          have e : R t (R s v) = R s (R t v) := DFunLike.congr_fun (hc t s).eq v
          rw [e, Module.End.mem_eigenspace_iff.1 hv.2, map_smul])⟩
      exact ⟨v, hv.1, h1⟩

section point
variable {B : Base} {D : Datum B} {c : Coef B}

theorem exists_ext {L : Type} [Field L] (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L) :
    ∃ f : AbstractLevelHeckeAlgebra D c n →+* L, f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g := by
  let e : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) →+* L := MvPolynomial.eval₂Hom g fun _ => 1
  have hk : heckeRelationIdeal D c n ≤ RingHom.ker e := Ideal.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    simp [e])
  refine ⟨Ideal.Quotient.lift (heckeRelationIdeal D c n) e hk, RingHom.ext fun s => ?_⟩
  show e (MvPolynomial.C s) = g s
  simp [e]

variable {H : Type} (C : Cx D c H)

theorem B0_eq (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ) : B0 f0 C.rk C.d i = ArtinGaloisProofs.cmpin.baseChangedBoundaries C 0 f0 i := by
  cases i <;> rfl

theorem exists_point (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (s : RamanujanSelberg.Pl D.K → ℕ → Ql B.p) (i : ℕ) (h : C.OccursAtLevelZero f0 s i) :
    ∃ f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p, f.comp (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0)) = f0 ∧ C.OccursInDegree i (f.comp (prT D c 0)) ∧
      ∃ E0 : Set (RamanujanSelberg.Pl D.K), E0.Finite ∧ ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), w.1 ∉ E0 → f (T D c 0 w j) = s w.1 j := by
  obtain ⟨f1, rfl⟩ := exists_ext 0 f0
  obtain ⟨E0, hE0, x, hx, hxB, hxe⟩ := h
  rw [B0_eq] at hxB hxe
  let R := ArtinGaloisProofs.cmpin.ThR C f1 i
  let ix := {q : PlaceOutsideLevel D 0 × ℕ // q.1.1 ∉ E0}
  let W : Submodule (Ql B.p) (ArtinGaloisProofs.cmpin.FibreCohomology C f1 i) :=
    ⨅ q : ix, (R (T D c 0 q.1.1 q.1.2)).maxGenEigenspace (s q.1.1.1 q.1.2)
  have hc : ∀ a b, Commute (R a) (R b) := fun a b => by
    show _ * _ = _ * _
    rw [← map_mul, mul_comm, map_mul]
  let x1 : ArtinGaloisProofs.cmpin.baseChangedCycles C 0 (chS f1) i := ⟨x, hx⟩
  have hW : W ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2 ⟨Submodule.Quotient.mk x1, ?_, fun e => hxB ((ArtinGaloisProofs.cmpin.mk_eq_zero_iff C f1 i x1).1 e)⟩
    simp only [W, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
    intro q
    obtain ⟨k, hk⟩ := hxe q.1.1 q.1.2 q.2
    refine ⟨k, ?_⟩
    set A := (C.opT 0 (T D c 0 q.1.1 q.1.2) i).map (chS f1) - s q.1.1.1 q.1.2 • (1 : Matrix _ _ (Ql B.p)) with hA
    have key : ∀ k : ℕ, ∀ y : ArtinGaloisProofs.cmpin.baseChangedCycles C 0 (chS f1) i, ∃ z : ArtinGaloisProofs.cmpin.baseChangedCycles C 0 (chS f1) i,
        ((R (T D c 0 q.1.1 q.1.2) - s q.1.1.1 q.1.2 • 1) ^ k) (Submodule.Quotient.mk y) = Submodule.Quotient.mk z ∧
        (z : Fin (C.rk 0 i) → Ql B.p) = A ^ k *ᵥ (y : Fin (C.rk 0 i) → Ql B.p) := by
      intro k
      induction k with
      | zero => exact fun y => ⟨y, by simp, by simp⟩
      | succ k ih =>
        intro y
        obtain ⟨z, hz, hz'⟩ := ih y
        refine ⟨ArtinGaloisProofs.cmpin.HeckeOnCycles C f1 i (T D c 0 q.1.1 q.1.2) z - s q.1.1.1 q.1.2 • z, ?_, ?_⟩
        · rw [pow_succ', Module.End.mul_apply, hz]
          rfl
        · rw [pow_succ', ← Matrix.mulVec_mulVec, ← hz', hA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          rfl
    obtain ⟨z, hz, hz'⟩ := key k x1
    rw [hz, ArtinGaloisProofs.cmpin.mk_eq_zero_iff, hz']
    exact hk
  have hst : ∀ t, ∀ v ∈ W, R t v ∈ W := by
    intro t v hv
    simp only [W, Submodule.mem_iInf] at hv ⊢
    exact fun q => Module.End.mapsTo_maxGenEigenspace_of_comm (hc _ _) _ (hv q)
  obtain ⟨v, hv, hv0, hev⟩ := common_ev R hc _ W le_rfl hW hst
  choose g hg using hev
  have inj : ∀ a b : Ql B.p, a • v = b • v → a = b := fun a b e => smul_left_injective _ hv0 e
  let f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p :=
    { toFun := g
      map_one' := inj _ _ (by rw [← hg 1, map_one, Module.End.one_apply, one_smul])
      map_mul' := fun a b => inj _ _ (by
        rw [← hg, map_mul, Module.End.mul_apply, hg, map_smul, hg, smul_smul, mul_comm])
      map_zero' := inj _ _ (by rw [← hg 0, map_zero, LinearMap.zero_apply, zero_smul])
      map_add' := fun a b => inj _ _ (by rw [← hg, map_add, LinearMap.add_apply, hg, hg, add_smul]) }
  have hfS : chS f = chS f1 := RingHom.ext fun a => inj _ _ (by
    show g (algebraMap _ _ a) • v = _
    rw [← hg, ArtinGaloisProofs.cmpin.heckeAction_eq_heckeOnFibreCohomology, ArtinGaloisProofs.cmpin.Th_alg]
    rfl)
  refine ⟨f, hfS, ?_, E0, hE0, fun w j hw => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    let y := (ArtinGaloisProofs.cmpin.evE f (fun m => C.rk m i)).symm (z : Fin (C.rk 0 i) → Ql B.p)
    have hy : ArtinGaloisProofs.cmpin.evE f (fun m => C.rk m i) y = (z : Fin (C.rk 0 i) → Ql B.p) := LinearEquiv.apply_symm_apply _ _
    refine ⟨y, ⟨(ArtinGaloisProofs.cmpin.mem_Zy_iff_evE_mem_cycP C f i y).2 ?_, fun t => (ArtinGaloisProofs.cmpin.step_iff C f i t y).2 ⟨1, ?_⟩⟩, fun hB => hv0 ?_⟩
    · rw [hy, hfS]
      exact z.2
    · rw [hy, hfS]
      have e := hg (t.at 0)
      rw [ArtinGaloisProofs.cmpin.heckeAction_eq_heckeOnFibreCohomology, ArtinGaloisProofs.cmpin.Th_mk, ← Submodule.Quotient.mk_smul, ArtinGaloisProofs.cmpin.mk_eq_iff, ArtinGaloisProofs.cmpin.coe_ZM_eq_mulVec] at e
      simp only [ArtinGaloisProofs.cmpin.ShiftedHeckePowMatrix, pow_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hfS]
      exact e
    · have h1 := (ArtinGaloisProofs.cmpin.By_iff C f i y).1 hB
      rw [hy, hfS] at h1
      exact (ArtinGaloisProofs.cmpin.mk_eq_zero_iff C f1 i z).2 h1
  · simp only [W, Submodule.mem_iInf] at hv
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (hv ⟨(w, j), hw⟩)
    have e : ∀ k : ℕ, ((R (T D c 0 w j) - s w.1 j • 1) ^ k) v = (g (T D c 0 w j) - s w.1 j) ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, hg, LinearMap.smul_apply,
          Module.End.one_apply, ← sub_smul, smul_smul, pow_succ]
    rw [e k] at hk
    rcases smul_eq_zero.1 hk with h1 | h1
    · exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h1)
    · exact absurd h1 hv0

end point
end ArtinGaloisProofs.h0iso0n2
