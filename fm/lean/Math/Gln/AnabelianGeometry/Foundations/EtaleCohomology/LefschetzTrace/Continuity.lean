import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.TowerRepresentation

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

theorem mem_smul_top_of_forall_apply_mem {O m : Type} [CommRing O] [Fintype m] [DecidableEq m] (I : Ideal O) (x : m → O)
    (hx : ∀ i, x i ∈ I) : x ∈ I • (⊤ : Submodule O (m → O)) := by
  rw [show x = ∑ i, x i • (Pi.single i 1 : m → O) by ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) trivial

section Cont

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {m : Type} [Fintype m] [DecidableEq m] {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)}
  {O : Type} [CommRing O] {j : O →+* EllAdicAlgClosure l} {P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)}
  {hint : ∀ g i k, ∃ o : O, (P⁻¹ * W g * P).val i k = j o}

theorem mul_mem_geometricPart {g h : HE.GK K} (hg : g ∈ HE.barPart (K := K) p X.G) (hh : h ∈ HE.barPart (K := K) p X.G) :
    g * h ∈ HE.barPart (K := K) p X.G :=
  ⟨X.G.mul_mem hg.1 hh.1, fun x hx => by
    change g (h x) = x
    rw [hh.2 x hx, hg.2 x hx]⟩

theorem inv_mem_geometricPart {g : HE.GK K} (hg : g ∈ HE.barPart (K := K) p X.G) :
    g⁻¹ ∈ HE.barPart (K := K) p X.G :=
  ⟨X.G.inv_mem hg.1, fun x hx => by
    change g.symm x = x
    conv_lhs => rw [← hg.2 x hx]
    exact g.symm_apply_apply x⟩

theorem exists_open_towerSubgroup_congruence (h : GeometricFunctionFieldClauses p l X L S rs) (hT : TowerTopologyClause p l X L S rs) (hW : Rp p l X W)
    (hj : Function.Injective j) (hXo : IsOpen (X.G : Set (HE.GK K)))
    (hc : ∀ c : ℕ, ∃ U : Subgroup X.G, IsOpen (U : Set X.G) ∧ ∀ u ∈ U, ∀ i k, ∃ o ∈ Ideal.span {(l : O) ^ c},
      ((P⁻¹ * W u * P).val - 1) i k = j o) (c : ℕ) :
    ∃ U : Subgroup (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), IsOpen (U : Set (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)) ∧
      ∀ u ∈ U, ∀ v, towerLatticeRep (hint := hint) h hW hj u v - v ∈
        (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (m → O)) := by
  obtain ⟨U, hU, hUc⟩ := hc c
  set U' : Subgroup (HE.GK K) := U.map X.G.subtype
  have hU'o : IsOpen (U' : Set (HE.GK K)) := by
    rw [Subgroup.coe_map]; exact hXo.isOpenMap_subtype_val _ hU
  have memU' : ∀ g : X.G, g.1 ∈ U' ↔ g ∈ U := fun g => by
    constructor
    · rintro ⟨g', hg', e⟩; rw [show g = g' from Subtype.ext e.symm]; exact hg'
    · intro hg; exact ⟨g, hg, rfl⟩
  let V : Subgroup (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) :=
    { carrier := {σ | ∃ g : X.G, g.1 ∈ U' ∧ g.1 ∈ HE.barPart (K := K) p X.G ∧ ∀ t, rs g t = σ t}
      one_mem' := ⟨1, (memU' 1).2 U.one_mem, ⟨X.G.one_mem, fun _ _ => rfl⟩, fun t => by rw [map_one]; rfl⟩
      mul_mem' := by
        rintro σ τ ⟨g, hg, hgb, hge⟩ ⟨g', hg', hgb', hge'⟩
        refine ⟨g * g', (memU' _).2 (U.mul_mem ((memU' _).1 hg) ((memU' _).1 hg')), mul_mem_geometricPart hgb hgb', fun t => ?_⟩
        rw [map_mul]; change rs g (rs g' t) = σ (τ t); rw [hge', hge]
      inv_mem' := by
        rintro σ ⟨g, hg, hgb, hge⟩
        refine ⟨g⁻¹, (memU' _).2 (U.inv_mem ((memU' _).1 hg)), inv_mem_geometricPart hgb, fun t => ?_⟩
        rw [map_inv]
        change (rs g).symm t = σ.symm t
        apply (rs g).injective
        rw [RingEquiv.apply_symm_apply, hge, AlgEquiv.apply_symm_apply] }
  refine ⟨V, hT.1 U' hU'o, ?_⟩
  rintro σ ⟨g, hg, -, hge⟩ v
  rw [towerLatticeRep_eq h hW hj g σ hge]
  have hgi : g⁻¹ ∈ U := U.inv_mem ((memU' g).1 hg)
  have hent : ∀ i k, (latticeMatrix j P W hint g⁻¹ - 1) i k ∈ Ideal.span {(l : O) ^ c} := fun i k => by
    obtain ⟨o, ho, e⟩ := hUc _ hgi i k
    have : j ((latticeMatrix j P W hint g⁻¹ - 1) i k) = j o := by
      rw [← e, Matrix.sub_apply, map_sub, ← Matrix.map_apply (f := j), latticeMatrix_spec, Matrix.sub_apply,
        Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [hj this]; exact ho
  apply mem_smul_top_of_forall_apply_mem
  intro i
  simp only [contragredientLatticeRep, MonoidHom.coe_mk, OneHom.coe_mk, Pi.sub_apply, Matrix.toLin'_apply]
  rw [show (latticeMatrix j P W hint g⁻¹).transpose.mulVec v i - v i =
    ((latticeMatrix j P W hint g⁻¹ - 1).transpose.mulVec v) i by
      rw [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.transpose_one, Matrix.one_mulVec]; rfl]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hent k i)

end Cont

end AffineCurveCorrespondences
end G
end PadicSections
