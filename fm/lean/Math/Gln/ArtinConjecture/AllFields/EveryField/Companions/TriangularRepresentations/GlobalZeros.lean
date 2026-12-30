import Gln.ArtinConjecture.AllFields.EveryField.Companions.TriangularRepresentations.GradedPieces
noncomputable section
namespace ArtinAllFields.EF.Companions₂.TriangularRepresentations
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC Matrix
open Module (finrank)
variable {Γ ι κ σ τ Λ Λ' A k : Type} [Field k] [CommRing Λ] [CommRing Λ'] [CommRing A]
  [Fintype ι] [DecidableEq ι] {f : Λ →+* k} {N p : ℕ} [Fact p.Prime] [IsCNL Λ] [PComplete p Λ] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G]
  {S : F.Lev} {z : Place p}

section
variable {ρ : MatRep F.G ι Λ} (hz : z ∈ tames S)

variable (f ρ S) in
def IsTameSymbolFamily (b : Place p × Place p → ι → k) : Prop := letI := f.toAlgebra; IsSymbol Λ (ρ.tensor k) (inertiaOff F.G S.set) (tames S) b
variable (k ι z) in
def res (v : B.PrimesAboveP F.K) : (Place p × Place p → ι → k) →ₗ[k] v.K.fixingSubgroup → ι → k := .funLeft k _ fun g => (z, B.loc F.K v.emb g • z)

theorem IsTameSymbolFamily.map [Fintype κ] [DecidableEq κ] {ρ₁ : MatRep F.G κ Λ} {b} (h : IsTameSymbolFamily f S ρ b) (L : (ι → k) →ₗ[k] κ → k)
    (e : ∀ g t, L ((ρ g).map f *ᵥ b t) = (ρ₁ g).map f *ᵥ L (b t)) : IsTameSymbolFamily f S ρ₁ fun t => L (b t) :=
  let _ := f.toAlgebra
  ⟨fun z z' n => by rw [h.zero z z' n, map_zero], fun z a z' b z'' c => by rw [← map_add, h.add z a z' b z'' c],
    fun g z z' => (congrArg L (h.equiv g z z')).trans (e g _), fun z a g m => by rw [h.unr z a g m, map_zero], fun z a => (h.cont z a).map (L.restrictScalars Λ)⟩

include hz
theorem IsTameSymbolFamily.mem {b} (h : IsTameSymbolFamily f S ρ b) {v : B.PrimesAboveP F.K} (n : Nice f (cpt ρ v)) : res ι k z v b ∈ Z f (cpt ρ v) :=
  let _ := f.toAlgebra
  n.eq.ge ((IsSymbol.cocycle h (fun g => (Det.defect B hz).stable g g.2) hz).transport (B.loc F.K v.emb).toMonoidHom (B.loc F.K v.emb).continuous
    (by simp) .id fun _ _ => rfl)

theorem xi_zero (h : ρ.IsRep Λ S.set) {c : Conds B F ι k} (cyc : IsCycles f ρ c) :
    xi f ρ S c = 0 ↔ ∃ b, IsTameSymbolFamily f S ρ b ∧ b ≠ 0 ∧ ∀ v, vals (c v) (res ι k z v b) = 0 := by
  let _ := f.toAlgebra
  refine (xi_eq_zero h ⟨z, hz⟩ cyc hz).trans (exists_congr fun b => and_congr .rfl (and_congr .rfl ?_))
  simp only [Conds.glue, Det.val_push]
  exact ⟨fun h v => funext fun s => h ⟨v, s⟩, fun h i => congrFun (h i.1) i.2⟩
end

variable {ρ : MatRep F.G (Fin N) Λ} (tri : Tri ρ) (h : ρ.IsRep Λ S.set) (ne : (tames S).Nonempty) {c : Conds B F (Fin N) k} (cyc : IsCycles f ρ c)
  (n : ∀ v : B.PrimesAboveP F.K, Nice f (cpt ρ v))
include tri h ne cyc n

theorem Tri.xi_ne {r : Fin N → MatRep F.G Unit Λ} (triangularBlock_mulVec_apply : ∀ i, TriangularBlock ρ (fun _ => i) (r i)) (hr : ∀ i, (r i).IsRep Λ S.set) {d : Fin N → Conds B F Unit k}
    (cd : ∀ i, IsCycles f (r i) (d i)) (nz : ∀ i, xi f (r i) S (d i) ≠ 0) (le : ∀ i v, GradedPiece₂ (Z f (cpt ρ v)) (c v) i ≤ (vals (d i v)).ker) : xi f ρ S c ≠ 0 := fun e => by
  obtain ⟨z, hz⟩ := ne
  obtain ⟨b, sy, b0, o⟩ := (xi_zero hz h cyc).1 e
  refine b0 (funext₂ fun t i => ?_)
  induction i using WellFoundedGT.induction generalizing t with | _ i ih
  exact by_contra fun k => nz i ((xi_zero hz (hr i) (cd i)).2 ⟨_, sy.map (.funLeft _ _ fun _ => i) fun g t => tri.triangularBlock_mulVec_apply (triangularBlock_mulVec_apply i) (ih · · t) g,
    fun e => k (congrFun₂ e t ()), fun v => le i v (mem_Gr.2 ⟨_, sy.mem hz (n v), o v, fun g j l => ih j l _, rfl⟩)⟩)

theorem Tri.xi_eq [NeZero N] {q : MatRep F.G {a : Fin N // a ≠ ⊤} Λ} (triangularBlock_mulVec_apply : TriangularBlock ρ Subtype.val q) (hq : q.IsRep Λ S.set) (nq : ∀ v : B.PrimesAboveP F.K, Nice f (cpt q v))
    (u : B.PrimesAboveP F.K) (lt : finrank k (GradedPiece₂ (Z f (cpt ρ u)) (c u) ⊤) ≤ finrank ℚ_[p] u.K / 2)
    (le : ∀ v ≠ u, finrank k (GradedPiece₂ (Z f (cpt ρ v)) (c v) ⊤) ≤ finrank ℚ_[p] v.K / 2 + 1) : xi f ρ S c = 0 := by
  obtain ⟨W, mem, small⟩ : ∃ W : ∀ v : B.PrimesAboveP F.K, Submodule k (Half v × Fin N → k), (∀ v, ∀ z ∈ Z f (cpt ρ v), (∀ g, z g ⊤ = 0) → vals (c v) z ∈ W v) ∧
      ∀ v, finrank k (W v) + finrank ℚ_[p] v.K + 1 ≤ Fintype.card (Half v × Fin N) + finrank k (GradedPiece₂ (Z f (cpt ρ v)) (c v) ⊤) :=
    ⟨_, And.symm ⟨fun v => Tri.count (r := cpt ρ v) (q := cpt q v) (fun _ => tri _) (fun _ => triangularBlock_mulVec_apply _) (n v) (nq v) (c v), fun v z a b => ⟨z, ⟨a, funext₂ fun g _ => b g⟩, rfl⟩⟩⟩
  replace small : finrank k (∀ v, W v) < Fintype.card (Idx B F {a : Fin N // a ≠ ⊤}) := by
    have e (v : B.PrimesAboveP F.K) : Fintype.card (Half v × Fin N) = Fintype.card (Half v × {a : Fin N // a ≠ ⊤}) + finrank ℚ_[p] v.K / 2 := by
      rw [Fintype.card_prod, ← Fintype.card_congr (Equiv.optionSubtypeNe (⊤ : Fin N)), Fintype.card_option, mul_add]; simp
    have l : finrank k (W u) < Fintype.card (Half u × {a : Fin N // a ≠ ⊤}) := by have := small u; have := e u; omega
    rw [Module.finrank_pi_fintype, Fintype.card_sigma]
    refine Finset.sum_lt_sum (fun v _ => ?_) ⟨u, Finset.mem_univ _, l⟩
    obtain rfl | k := eq_or_ne v u
    · exact l.le
    · have := small v; have := e v; have := le v k; omega
  obtain ⟨z, hz, m, D, w, P, -⟩ := Det.exists_model B hq ne
  obtain ⟨V, _, _, _, L, big, sy, inj⟩ : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (L : V →ₗ[k] Place p × Place p → {a : Fin N // a ≠ ⊤} → k),
      Fintype.card (Idx B F {a : Fin N // a ≠ ⊤}) ≤ finrank k V ∧ (∀ x, IsTameSymbolFamily f S q (L x)) ∧ Function.Injective L := by
    let _ := f.toAlgebra
    let d := (D.map f).mulVecLin
    refine ⟨d.ker, inferInstance, inferInstance, inferInstance, (LinearMap.pi fun t => ((w t).map f).mulVecLin) ∘ₗ d.ker.subtype, ?_,
      fun x => (P k).mapsTo x.2, fun x y e => Subtype.ext ((P k).injOn x.2 y.2 e)⟩
    have a := d.finrank_range_add_finrank_ker
    have b := d.range.finrank_le
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at a b; omega
  let b := ((ins Λ (Subtype.val (p := (· ≠ (⊤ : Fin N))))).map f).mulVecLin.compLeft (Place p × Place p) ∘ₗ L
  replace sy (x) : IsTameSymbolFamily f S ρ (b x) := (sy x).map ((ins Λ Subtype.val).map f).mulVecLin fun g t => by
    simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul]
    rw [triangularBlock_mulVec_apply.hom Subtype.val_injective fun g a b k => tri g _ _ (b.2.lt_top.trans_eq (by_contra fun e => k ⟨a, Ne.symm e⟩ rfl))]
  obtain ⟨x, o, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := .pi fun v =>
    (vals (c v) ∘ₗ res _ k z v ∘ₗ b).codRestrict (W v) fun x => mem v _ ((sy x).mem hz (n v)) fun g =>
      by simp [res, b, mulVec, dotProduct, ins, fun a : {a : Fin N // a ≠ ⊤} => a.2.symm]) (small.trans_le big))
  refine (xi_zero hz h cyc).2 ⟨_, sy x, fun e => x0 (inj (funext fun t => ins_map_mulVec_injective (f := f) Subtype.val_injective (congrFun (e.trans b.map_zero.symm) t))),
    fun v => congrArg Subtype.val (congrFun o v)⟩

end ArtinAllFields.EF.Companions₂.TriangularRepresentations
