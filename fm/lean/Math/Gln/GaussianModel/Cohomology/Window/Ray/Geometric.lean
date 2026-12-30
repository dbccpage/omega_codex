import Gln.GaussianModel.Cohomology.Window.Ray.IntegralTransform
import Gln.GaussianModel.Cohomology.Window.SplitMatrix
import Gln.GaussianModel.Cohomology.Window.Point
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Product
import Gln.GaussianModel.Cohomology.Variety.Smooth

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct CategoryTheory Filter Scalars
open ClassSpace (cap push pull)
variable {k : Type} [Field k] {X Z : Variety k} [X.Projective] [Z.Projective] {R B B' m n : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] [Fintype m] [Fintype n] {h h' : X.G}

def LineBundleSumMap.cls (κ : LineBundleSumMap X m n) : ClassSpace X k := ClassSpace.ord k (κ.image X.O)

theorem LineBundleSumMap.Split.cl_onRep [X.IsSmooth] {κ : LineBundleSumMap X m n} (h : κ.Split) (q : Map Z X) [q.Linear] {M : Z.Rep R} (s : M.IsSheaf) :
    ((κ.map q).onRep M).IsSheaf ∧ ((κ.map q).onRep M).cl = cap (Pairing.unit k R).symm q κ.cls M.cl := by
  have b : Z.Bundle (q.pull (κ.image X.O)) := ⟨inferInstance, h.bundle.flat.pull q⟩
  refine ⟨(h.like q M).isSheaf (s.tensor b), ?_⟩
  rw [← (h.like q M).cl, ← ClassSpace.times_cl b s, cls, ClassSpace.cap_ord _ _ h.bundle]
  exact congrArg _ (ClassSpace.map_id _).symm

structure LineBundleSumMap.Tame (κ : LineBundleSumMap (X.prod X) m n) (h : X.G) : Prop where
  split : κ.Split
  good : ∃ (N : ℕ) (a : Fin N → ℤ) (b : Fin N → X.G), (∀ i, 0 < a i) ∧ ∀ Z : Variety k, (∀ r, CohomologyVanishesFrom (X.prod X) r → CohomologyVanishesFrom ((X.prod X).prod (X.prod X)) r → CohomologyVanishesFrom Z r) →
    ∀ (q : Map Z (X.prod X)) (M : Z.Mod) y, (∀ i, M.Good (y + q.deg (a i • h, b i))) → ((κ.map q).image M).Good y

def Geometric (W : Window X B) (c : Chart X B) (h : X.G) : Prop := ∃ κ : ∀ j, LineBundleSumMap (X.prod X) (W.kernel j).src (W.kernel j).tgt,
  (∀ j, c.Lifts (W.kernel j) (κ j)) ∧ (∀ j, (κ j).Tame h) ∧ ∑ j, W.weight j • ClassSpace.twist ((X.snd X).deg (W.twist j)) (κ j).cls = push ((Map.id X).pair (.id X)) 1

theorem exists_good_ray {ι : Type} [Finite ι] (b : ι → X.G) : ∃ y, ∀ i (n : ℕ), X.O.Good (y + n • X.pol + b i) :=
  let ⟨m, e⟩ := (eventually_all.2 fun i => X.polarises_pol.eventually_regular X.O (b i)).exists
  ⟨m • X.pol, fun i n => (congrArg _ (by module)).mp (e i n)⟩

theorem pull_fst_cl {M : X.Rep R} (s : M.IsSheaf) : (M.pull (X.fst X)).IsSheaf ∧ (M.pull (X.fst X)).cl = pull (X.fst X) M.cl :=
  have a : (X.fst X).Acyclic .univ M.toMod := Map.FlatOn.acyclic (open Map in flatOn_of_ring (flat_fst X X)) _
  ⟨s.pull _ a, (ClassSpace.pull_cl _ s a).symm⟩

variable [X.IsSmooth] {W : Window X B} {W' : Window X B'} {c : Chart X B} {c' : Chart X B'}

theorem sum_cap {ι : Type} [Fintype ι] (w : ι → ℤ) (g : ι → X.G) (x : ι → ClassSpace X k) (q : Map Z X) [q.Linear] (z : ClassSpace Z R) :
    cap (Pairing.unit k R).symm q (∑ i, w i • ClassSpace.twist (g i) (x i)) z = ∑ i, w i • ClassSpace.twist (q.deg (g i)) (cap (Pairing.unit k R).symm q (x i) z) := by
  rw [map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, ← ClassSpace.twist_cap]; rfl

theorem push_cap_diagonal (x : ClassSpace X R) : push (X.snd X) (cap (Pairing.unit k R).symm (.id _) (push ((Map.id X).pair (.id X)) 1) (pull (X.fst X) x)) = x := by
  rw [cap_push_one]; simp

theorem Geometric.clMod (G : W.Geometric c h) {M : X.Rep R} (s : M.IsSheaf) (g : ∀ i : ℤ, 0 < i → M.Good (i • h)) {V f} (r : c.Restricts M V f) : W.clMod V = M.cl := by
  obtain ⟨κ, L, T, e⟩ := G
  obtain ⟨s, q⟩ := pull_fst_cl s
  rw [← push_cap_diagonal M.cl, ← q, ← e, sum_cap, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨s, q⟩ := (T j).split.cl_onRep (.id _) s
  obtain ⟨N, a, b, pos, good⟩ := (T j).good
  obtain ⟨y, o⟩ := exists_good_ray b
  rw [map_zsmul, deg_id, ClassSpace.push_twist, ← q, (Chart.Lifts.slice (κ := (κ j).map (.id _)) (L j) r).cl (y := y) s X.polarises_pol, ClassSpace.twist_zero]
  exact fun n => good _ (fun _ c _ => c) _ _ _ fun i => good_pull_fst ((congrArg _ (by product_degrees)).mp (g _ (pos i))) ((congrArg _ (by product_degrees)).mp (o i n))

theorem cap_diagonals (z : ClassSpace ((X.prod X).prod (X.prod X)) R) :
    cap (Pairing.unit k R).symm (.id _) (push ((Map.id (X.prod X)).pair (.id _)) 1) z =
      cap (Pairing.unit k R).symm ((X.fst X).prodMap (X.fst X)) (push ((Map.id X).pair (.id X)) 1)
        (cap (Pairing.unit k R).symm ((X.snd X).prodMap (X.snd X)) (push ((Map.id X).pair (.id X)) 1) z) := by
  let δ := (Map.id X).pair (.id X)
  let p := (X.fst X).prodMap (X.fst X)
  let q := (X.snd X).prodMap (X.snd X)
  have inv : (p.pair q).comp (p.pair q) = .id _ := by simp [p, q]
  have : cap (Pairing.unit k k) (.id _) (pull p (push δ 1)) (pull q (push δ 1)) = push ((Map.id (X.prod X)).pair (.id _)) 1 := by
    rw [ClassSpace.cap_def, ← ClassSpace.pull_box, ← ClassSpace.push_box, ClassSpace.box_one, ClassSpace.map_one, ClassSpace.pull_one, ClassSpace.pull_pull,
      show (p.prodMap q).comp ((Map.id _).pair (.id _)) = p.pair q by simp, ← ClassSpace.push_eq_pull inv inv, ClassSpace.push_push]
    exact congrArg (push · 1) (by simp [p, q, δ])
  rw [← this, ClassSpace.cap_assoc _ _ _ (Pairing.unit k R).symm (Pairing.unit k R).symm (Subsingleton.elim ..) (Subsingleton.elim ..) rfl, ClassSpace.cap_pull, ClassSpace.cap_pull]; rfl

theorem Geometric.clMod₂ (G : W.Geometric c h) (G' : W'.Geometric c' h') {M : (X.prod X).Rep R} (s : M.IsSheaf) (g : ∀ i j : ℤ, 0 < i → 0 < j → M.Good (i • h, j • h')) {V f}
    (r : (c.prod c').Restricts M V f) : (W.prod W').clMod V = M.cl := by
  obtain ⟨κ, L, T, e⟩ := G
  obtain ⟨κ', L', T', e'⟩ := G'
  obtain ⟨s, q⟩ := pull_fst_cl s
  have key (i j) : (((W.kernel i).prod (W'.kernel j)).rep V).cl = push (snd ..) (cap (Pairing.unit k R).symm ((X.fst X).prodMap (X.fst X)) (κ i).cls
      (cap (Pairing.unit k R).symm ((X.snd X).prodMap (X.snd X)) (κ' j).cls (pull (fst _ (X.prod X)) M.cl))) := by
    obtain ⟨s₁, q₁⟩ := (T' j).split.cl_onRep ((X.snd X).prodMap (X.snd X)) s
    obtain ⟨s₂, q₂⟩ := (T i).split.cl_onRep ((X.fst X).prodMap (X.fst X)) s₁
    obtain ⟨φ, bij⟩ := LineBundleSumMap.exists_tensor ((κ i).map ((X.fst X).prodMap (X.fst X))) ((κ' j).map ((X.snd X).prodMap (X.snd X))) (M.pull (fst _ (X.prod X)))
    have like := Rep.like_of_bijective φ bij
    obtain ⟨N, a, b, pos, good⟩ := (T i).good
    obtain ⟨N', a', b', pos', good'⟩ := (T' j).good
    obtain ⟨y, o⟩ := exists_good_ray (X := X.prod X) fun p : _ × _ => (b p.1, b' p.2)
    rw [← q, ← q₁, ← q₂, like.cl]
    refine ((((L i).prod (L' j)).slice r).cl (y := y) (like.isSheaf s₂) (polarises_pol _) fun n => ?_).trans (congrArg _ (ClassSpace.twist_zero _))
    exact (Mod.good_congr φ.mod bij).1 (good _ (fun _ _ c => c) _ _ _ fun p => good' _ (fun _ _ c => c) _ _ _ fun p' =>
      good_pull_fst ((congrArg _ (by product_degrees)).mp (g _ _ (pos p) (pos' p'))) ((congrArg _ (by product_degrees)).mp (o (p, p') n)))
  rw [← push_cap_diagonal M.cl, cap_diagonals]
  nth_rw 1 [← e]
  rw [← e', sum_cap, sum_cap]
  simp only [map_sum, Finset.smul_sum]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [key, ← ClassSpace.push_twist, mul_smul]
  simp only [map_zsmul, ClassSpace.cap_twist, ClassSpace.twist_twist]
  congr 5; product_degrees

end GaussianCohomology.Window
