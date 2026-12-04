import MUBFullBridge.SingleRoundWitness
import MUBFullBridge.PhysicalCubicWitness

namespace MUBFullBridge.SingleRoundWitness
open MatrixEvidence CompactCover ExteriorPerturbation PhysicalCubicWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def quadIndex (q : Quad8) : Nat :=
  quadruples.idxOf (q.val.1.val,q.val.2.1.val,q.val.2.2.1.val,q.val.2.2.2.val)

private def quadTuple (q : Quad8) : Nat × Nat × Nat × Nat :=
  (q.val.1.val,q.val.2.1.val,q.val.2.2.1.val,q.val.2.2.2.val)

private theorem tuple_mem : ∀ q : Quad8, quadTuple q ∈ quadruples := by decide +kernel

theorem quadIndex_lt (q : Quad8) : quadIndex q < 70 := by
  have h := List.idxOf_lt_length_of_mem (tuple_mem q)
  exact h.trans_le (by decide +kernel : quadruples.length ≤ 70)

private def quadCode (q : Quad8) : Fin 70 := ⟨quadIndex q,quadIndex_lt q⟩

/-- Lexicographic order of the 70 four-index Plücker equations in the deposit. -/
noncomputable def quadEquiv : Quad8 ≃ Fin 70 := Equiv.ofBijective quadCode <| by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by decide +kernel⟩
  intro q r he
  have ht := (List.idxOf_inj (tuple_mem q)).1 (congrArg Fin.val he)
  obtain ⟨⟨a,b,c,d⟩,h⟩ := q
  obtain ⟨⟨a',b',c',d'⟩,h'⟩ := r
  simpa only [quadTuple, Prod.mk.injEq, Fin.val_inj,Subtype.mk.injEq] using ht

theorem quadEquiv_val (q : Quad8) : (quadEquiv q).val = quadIndex q := rfl

def gridQ (q : Dense) : Matrix Quad8 (Mon2 12) Gauss := fun f m =>
  q.get (quadIndex f) (symPairIndex m.val.1.val m.val.2.val)

/-- The exact ordered bilinear coefficient before collecting equal monomials. -/
def plRaw (v : Dense) (f : Quad8) (ij : Fin 12 × Fin 12) : Gauss :=
  let term (k : Fin 3) := Gauss.mul (gridV v (pairSlots f k).1 ij.1)
    (gridV v (pairSlots f k).2 ij.2)
  Gauss.times 2 (term 0 - term 1 + term 2)

/-- The diagonal occurs once. Distinct ordered products occur twice, with their
own order of the Plücker pair slots. -/
def qRaw (v : Dense) : Matrix Quad8 (Mon2 12) Gauss := fun f m =>
  ∑ ij ∈ ({m.val,(m.val.2,m.val.1)} : Finset _), plRaw v f ij

def quadRoundCheck (p : Payload) : Bool :=
  checked scale 106 (qRaw p.v) (gridQ p.q)

theorem quad_lookup (f : Quad8) : quadruples[quadIndex f]? = some (f.val.1.val,f.val.2.1.val,f.val.2.2.1.val,f.val.2.2.2.val) :=
  List.getElem?_idxOf (tuple_mem f)

theorem mon_lookup : ∀ m : Mon2 12,
    symPairs[symPairIndex m.val.1 m.val.2]? = some (m.val.1.val,m.val.2.val) := by
  decide +kernel

theorem mon_index_lt : ∀ m : Mon2 12, symPairIndex m.val.1 m.val.2 < 78 := by decide +kernel

noncomputable section

theorem storedQ_entry (p : Payload) (f : Quad8) (m : Mon2 12) :
    decoded scale (gridQ p.q) f m =
      gaussAt scale (p.q.get (quadEquiv f) (symPairIndex m.val.1.val m.val.2.val)) := by
  rw [quadEquiv_val]
  apply Complex.ext <;> simp [decoded,gridQ,atScale,gaussAt,WitnessMatrixBounds.point,
    Complex.div_natCast_re,Complex.div_natCast_im]

private theorem point_add (a b : Gauss) : WitnessMatrixBounds.point (a+b) =
    WitnessMatrixBounds.point a + WitnessMatrixBounds.point b := by
  apply Complex.ext <;> simp [WitnessMatrixBounds.point]

private theorem point_sum_set {ι : Type*} (s : Finset ι) (f : ι → Gauss) :
    WitnessMatrixBounds.point (∑ i ∈ s, f i) = ∑ i ∈ s, WitnessMatrixBounds.point (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [WitnessMatrixBounds.point,Complex.ext_iff]
  | insert i s hi ih => simp [hi,point_add,ih]

private theorem decoded_plRaw (v : Dense) (f : Quad8) (ij : Fin 12 × Fin 12) :
    atScale (scale*scale) (plRaw v f ij) = 2 * plBilin
      (fun a => decoded scale (gridV v) a ij.1) (fun b => decoded scale (gridV v) b ij.2) f := by
  simp only [plRaw,atScale,point_times,point_add,point_sub,point_mul,Nat.cast_ofNat,
    plBilin,decoded,Nat.cast_mul]
  ring

theorem decoded_qRaw (v : Dense) : decoded (scale*scale) (qRaw v) =
    rawQuad (decoded scale (gridV v)) := by
  funext f m
  change atScale (scale*scale) (qRaw v f m) = collect sort2 _ m
  rw [collect_pair]
  simp only [atScale,qRaw,point_sum_set,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ij _
  exact decoded_plRaw v f ij

theorem quadRoundCheck_sound (p : Payload) (h : quadRoundCheck p = true) :
    coeffNorm (fun a : Quad8 × Mon2 12 =>
      decoded scale (gridQ p.q) a.1 a.2 - rawQuad (decoded scale (gridV p.v)) a.1 a.2) ≤
      53/100000000000000 := by
  have hr := checked_energy (s := scale) (by decide) (d := scale) (by decide)
    (a := qRaw p.v) (b := gridQ p.q) h
  rw [decoded_qRaw] at hr
  change (∑ i : Quad8, ∑ j : Mon2 12, ‖rawQuad (decoded scale (gridV p.v)) i j -
    decoded scale (gridQ p.q) i j‖^2) ≤ _ at hr
  let err (a : Quad8 × Mon2 12) := decoded scale (gridQ p.q) a.1 a.2 -
    rawQuad (decoded scale (gridV p.v)) a.1 a.2
  change coeffNorm err ≤ _
  have hnon : 0 ≤ coeffNorm err := norm_nonneg _
  apply (sq_le_sq₀ hnon (by norm_num)).mp
  rw [coeffNorm_sq,Fintype.sum_prod_type]
  calc
    _ = ∑ i : Quad8, ∑ j : Mon2 12, ‖rawQuad (decoded scale (gridV p.v)) i j -
        decoded scale (gridQ p.q) i j‖^2 := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      change ‖_ - _‖^2 = ‖_ - _‖^2
      rw [norm_sub_rev]
    _ ≤ _ := hr.trans (by norm_num [scale])

end
end MUBFullBridge.SingleRoundWitness
