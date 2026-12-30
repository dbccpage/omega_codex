import Gln.GaussianModel.ArthurParameters.Trace.Hecke

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] {u w : List C.Node} {F : Frob k} {N : ℕ}
  {E M : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]

theorem HasClass.chern {x : Chow.Cycle (G.B w k)} {v} (h : HasClass x v) (g) : ∀ j : ℕ, HasClass ((chern g ^ j : Module.End ℂ _) x) fun ε => bundle ε g ^ j * v ε
  | 0 => by simpa
  | j + 1 => (Localises.mul (g := g) (h.chern g j) (by simp [pow_succ', degree_chern])).congr fun _ => by congr! 2; ring!

theorem chern_on {p : X.Point → Prop} {z} (o : z ∈ OnHull p) (g) : ∀ j : ℕ, (chern g ^ j : Module.End ℂ _) z ∈ OnHull p
  | 0 => o
  | j + 1 => by rw [pow_succ']; exact Finsupp.supported_mono inter_subset_left ((isMap_id (upper_hull p)).gysin_on (mapsTo_univ ..) (chern_on o g j))

namespace Weight
variable (W : Weight G F N w (E →ₗ[ℂ] M)) (B : C.Node → Module.End ℂ E)

def Hecke {M : Type*} [AddCommGroup M] [Module ℂ M] (W : Weight G F N w (E →ₗ[ℂ] M)) (B : C.Node → Module.End ℂ E) : Prop := ∀ s u, u.length < N → ∀ z ∈ OnHull Ends,
  ∑ c ∈ F.line, W.app (s :: u) (push (prepend s (u ++ w) (toward c)).toFun (F.slice u w z)) = W.app u (F.slice u w z) ∘ₗ B s

def tr (u) (φ : Loop u w) : E →ₗ[ℂ] M := W.trace u (Classical.epsilon fun z => z ∈ OnHull Ends ∧ Represents z (φ.submatrix Sub.append.symm id))

theorem tr_eq (l : u.length ≤ N) {z} {φ : Loop u w} (o : z ∈ OnHull Ends) (r : Represents z (φ.submatrix Sub.append.symm id)) : W.tr u φ = W.trace u z :=
  have h := Classical.epsilon_spec (p := fun z => z ∈ OnHull Ends ∧ Represents z (φ.submatrix Sub.append.symm id)) ⟨z, o, r⟩
  W.trace_eq l h.1 o h.2 r

variable {W B}

def Hecke.trace (h : W.Hecke B) : Satake.Trace E M F.q N w where
  B := B
  tr u _ := W.tr u
  linear {u _ _ _} c l a b := by
    obtain ⟨z, o, r, -⟩ := exists_represents k G (a.submatrix (.refl _) (Same.append _ u w).symm)
    obtain ⟨z', o', r', -⟩ := exists_represents k G (b.submatrix (.refl _) (Same.append _ u w).symm)
    rw [W.tr_eq l o r, W.tr_eq l o' r', ← map_smul, ← map_add]
    exact W.tr_eq l (add_mem (Submodule.smul_mem _ c o) o') (r.linear c r')
  cyclic l l' a b := by
    obtain ⟨z, o, z', o', r, r', e⟩ := W.exists_cyclic l l' a b
    rw [W.tr_eq l o r, W.tr_eq l' o' r', e]
  cons {u _ φ} s l a := by
    replace a := a.submatrix (.refl _) (Same.append _ u w).symm
    obtain ⟨z, o, r, -⟩ := exists_represents k G a
    obtain ⟨z', o', r'⟩ := exists_whisker k G a s
    rw [W.tr_eq l.le o r, W.tr_eq (u := s :: u) l (z := z') (on_mono o' fun _ _ => And.left)]
    · refine (W.rat (u := s :: u) l (push_rat (Mor.snd.isMap _) (meet_cons F s o r o' r' _ (u.prefix_append w) le_rfl) fun _ => F.over (u := s :: u))).trans
        (.trans ?_ (h s u l z o))
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => congrArg _ ((Mor.push_comp ..).symm.trans ((Mor.push_congr _ ?_ _).trans (Mor.push_comp ..)))
      exact fun y c => (congrArg _ (Mor.pair_apply _ _ c)).trans (Mor.snd_prod ..)
    refine cast (congrArg (Represents z') (Matrix.ext fun y x => ?_)) r'
    obtain ⟨⟨y, t⟩, rfl⟩ := (Sub.append (u := s :: u)).surjective y
    obtain ⟨⟨b, y⟩, rfl⟩ := Sub.cons.surjective y
    change (if b = _ then _ • φ (Sub.append.symm (Sub.append (y, t))) _ else 0) = _
    simp [Loop.cons]

theorem tr_nil {x : Chow.Cycle (G.B w k)} {v} (o : x ∈ OnHull fun y => ch w.length y = ch 0 y) (h : HasClass x v) : W.tr [] (.of fun y _ => v y.2) = W.app [] x := by
  let i := Mor.of (.id (G.B w k))
  have e : i.toFun = id := funext Map.pt_id
  rw [W.tr_eq (u := []) N.zero_le (push_on (((start [] w).pair i).isMap _) o fun y c h => by simp [meets_iff, c, e, h])]
  · conv_rhs => rw [← push_id x, ← e]
    exact W.trace_push (u := []) (u' := []) N.zero_le N.zero_le (start [] w) (i.isMap _) (start [] w) i o fun y c h => by simp [Tails, e, h]
  refine (Localises.push h _).congr fun f => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique (ι := Satake.Sub [])]
  refine Finset.sum_congr rfl fun ε _ => congrArg (_ * f ·) ((AddMonoidHom.comp_coprod ..).trans (congrArg₂ _ (unit_ext nofun) rfl))

theorem Hecke.kills {M : Type*} [AddCommGroup M] [Module ℂ M] {W : Weight G F N w (E →ₗ[ℂ] M)} (h : W.Hecke B) {N' d f} {v : Satake.Sub w → Frac ι} (l : N' ≤ N)
    (K : ∀ T : Satake.Trace E ℂ F.q N' w, T.B = B → T.tr [] d (.of fun y _ => v y.2) f = 0) {x : Chow.Cycle (G.B w k)}
    (o : x ∈ OnHull fun y => ch w.length y = ch 0 y) (c : HasClass x v) : W.app [] x f = 0 := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
  let V : Weight G F N' w (E →ₗ[ℂ] ℂ) := ⟨fun u => (W.app u).compr₂ φ, fun a r => congrArg φ.comp (W.rat (a.trans l) r),
    fun a b m n h o => congrArg φ.comp (W.same (a.trans l) (b.trans l) m n h o)⟩
  have : V.Hecke B := fun s u a z o => LinearMap.ext fun f => by simpa [V] using congr(φ ($(h s u (a.trans_le l) z o) f))
  exact congr($(tr_nil (W := V) o c) f).symm.trans (K this.trace rfl)

end Weight
end ArthurParameters.Trace
