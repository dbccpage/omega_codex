import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SelmerToDerivation.PointsAndTangents
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
open ArtinSoluble Gal Gal.Det ArtinAllFieldsProofs.TwoBlockLinking ArtinAllFieldsProofs.PointsAsAlgebraElements
open TrivSqZeroExt (inl inr snd)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {n : ℕ} {A K : Type} [CommRing A] [Field K] [Algebra O K] [Algebra A K]

theorem bounded {P T : Sol D.K n K} (h : IsTanSol A S P T) : ∃ N : Submodule A K, N.FG ∧ Bdd N T := by
  have : Finite (WildPrime D.K) := (wildLev D.K).finite_primes.to_subtype
  have : Finite (ElementCoordinate n) := .of_surjective (Sum.elim (Function.uncurry ElementCoordinate.y) ElementCoordinate.e) fun | .y i l => ⟨.inl (i, l), rfl⟩ | .e j => ⟨.inr j, rfl⟩
  choose N fg m _ using fun a => (h.cont a).2
  have fin := (((S.primes.finite_toSet.preimage Subtype.val_injective.injOn).biUnion fun v _ => Set.finite_range (T.η v)).union
    (Set.finite_range fun a : WildPrime D.K × ElementCoordinate n => a.2.val (T.j a.1))).insert 1
  obtain ⟨M, fg, le⟩ : ∃ M : Submodule A K, M.FG ∧ _ ≤ M := ⟨_, (Submodule.fg_iSup N fg).sup (Submodule.fg_span fin), le_rfl⟩
  simp only [sup_le_iff, iSup_le_iff, Submodule.span_le, Set.insert_subset_iff, Set.union_subset_iff, Set.iUnion_subset_iff, Set.range_subset_iff, SetLike.mem_coe] at le
  obtain ⟨x, one, η, j⟩ := le
  refine ⟨M, fg, ?_⟩
  rintro (a | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩)
  · rcases a with (_ | _) | _ | ⟨v, g, _ | _⟩ <;> simp [Sol.co, Loc.co, Par.co, ElementCoordinate.val, h.w, h.δ, h.t, h.c, one, Matrix.one_apply, apply_ite (· ∈ M)]
  · exact x a (m a g)
  · by_cases o : v.1 ∈ S.primes
    · exact η v o i
    · simp [Sol.co, h.η_zero v o]
  · exact j (v, a)

def tEl (a b : MatrixVectorAlgebra n K) : El n K := (toEl (a.du b)).map snd

theorem Inv.elD {R : Type} [CommRing R] {e : El n R} (u : Inv e) (f : R →+* K) (b) : elD (e.map f) (tEl ((toMatrixAlgebraElement e).map f) b) = toEl (((toMatrixAlgebraElement e).map f).du b) := by
  rw [← u.map f]
  generalize (toMatrixAlgebraElement e).map f = a
  rw [(congrArg toEl (a.du_map_fst b)).symm.trans (toEl_map_comm (TrivSqZeroExt.fstHom K K K).toRingHom _), tEl]
  exact El.ext (Matrix.ext fun _ _ => TrivSqZeroExt.inl_fst_add_inr_snd_eq _) (funext fun _ => TrivSqZeroExt.inl_fst_add_inr_snd_eq _)

theorem tEl_zero (a : MatrixVectorAlgebra n K) : tEl a 0 = ⟨0, 0⟩ := by
  rw [tEl, show a.du 0 = a.map (TrivSqZeroExt.inlHom K K) by ext <;> simp, toEl_map_comm]; rfl

theorem cont_tEl {G : Type} [TopologicalSpace G] {a b : G → MatrixVectorAlgebra n K} (h : IsCont A a) (k : IsCont A b) (c : ElementCoordinate n) : IsCont A fun g => c.val (tEl (a g) (b g)) := by
  rw [isCont_iff_components] at h k
  let s : DualNumber K →ₗ[A] K := ⟨⟨snd, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have y (i l) := isCont_inl_add_inr (h.1 i l) (k.1 i l)
  cases c with
  | y i l => exact ((y i l).map s).sub (.const _)
  | e j => exact ((isCont_inl_add_inr (h.2 j) (k.2 j)).mul (IsCont.prod _ fun i _ => y i i)).map s

variable (A S) in
structure Moves (x y : D.K.G → MatrixVectorAlgebra n K) : Prop where
  mul : ∀ a b, y (a * b) = y a * x b + x a * y b
  cont : IsCont A y
  unr : ∀ g ∈ inertiaOff D.K.G S.set, y g = 0

variable {f : 𝒰 O D.K n →ₐ[O] K} (h : IsSolutionAtZero S f.toRingHom) (ct : ∀ a : ElementCoordinate n, IsCont A fun g => a.val (((uS O D.K n).map f).x g))
include h ct

theorem IsSolutionAtZero.cont : IsCont A (lx f) := (isCont_algOf (x := ((uS O D.K n).map f).x)
  (fun i l => ((ct (.y i l)).add (.const ((1 : Mat n K) i l))).congr fun _ => sub_add_cancel ..) fun j => ct (.e j)).congr fun g => (h.alg g).symm

theorem IsSolutionAtZero.exists_tanSol (s : Sep S f) (comm : ∀ v : TamePrime D.K, v.1 ∈ S.primes → tau v.1 * frob v.1 = frob v.1 * tau v.1) {x} (m : Moves S A (lx f) x) {j : WildPrime D.K → MatrixVectorAlgebra n K}
    (fr : ∀ (v : WildPrime D.K) (g : Dec v.1), x g * lj f v + lx f g * j v = j v * lc f v g) :
    ∃ T, IsTanSol A S ((uS O D.K n).map f) T ∧ ∀ d ∈ LocallyFixedTangents S f, (uS O D.K n).map d = T → lx d = x ∧ lj d = j := by
  have mul (a b) : (lx f (a * b)).du (x (a * b)) = (lx f a).du (x a) * (lx f b).du (x b) := (congrArg₂ MatrixVectorAlgebra.du (h.mul a b) (m.mul a b)).trans (MatrixVectorAlgebra.dualElement_mul ..).symm
  have unr (g o) : (lx f g).du (x g) = 1 := (congrArg₂ MatrixVectorAlgebra.du (h.unr o) (m.unr g o)).trans MatrixVectorAlgebra.dualElement_one_zero
  have one : lx f 1 = 1 := h.one
  have (v : TamePrime D.K) : ∃ η : _ → K, (v.1 ∉ S.primes → η = 0) ∧
      ((lx f (tau v.1)).du (x (tau v.1))).y = 1 + orderPolyShift 0 (fun i => inl (f ((uS O D.K n).η v i)) + inr (η i)) ((lx f (frob v.1)).du (x (frob v.1))).y := by
    by_cases o : v.1 ∈ S.primes
    · exact (exists_chart (a' := x (frob v.1)) (b := lx f (tau v.1)) (b' := x (tau v.1)) (s v o) (by rw [commute_iff_eq, ← mul, ← mul, comm v o]) (h.chart v)).imp
        fun _ e => ⟨fun z => (z o).elim, e⟩
    have a (i) : f ((uS O D.K n).η v i) = 0 := h.η o i
    exact ⟨0, fun _ => rfl, by simp [unr _ (tau_off o), orderPolyShift, a]⟩
  choose η off ch using this
  let T : Sol D.K n K := ⟨⟨⟨0, 0⟩, 0, fun v g => tEl (lc f v g) 0⟩, fun g => tEl (lx f g) (x g), η, fun v => tEl (lj f v) (j v)⟩
  have et : (dualSolution ((uS O D.K n).map f) T).t = 0 := funext fun i => (congrArg (dl · 0) (h.t i)).trans (by simp [dl])
  have ex (g) : (dualSolution ((uS O D.K n).map f) T).x g = toEl ((lx f g).du (x g)) := (inv_x g).elD f.toRingHom _
  have ej (v) : (dualSolution ((uS O D.K n).map f) T).j v = toEl ((lj f v).du (j v)) := (inv_j v).elD f.toRingHom _
  have ec (v g) : (dualSolution ((uS O D.K n).map f) T).c v g = toEl ((lc f v g).du 0) := (inv_c v g).elD f.toRingHom _
  refine ⟨T, ⟨rfl, fun _ _ _ => rfl, fun _ => rfl, by simp [T, tEl_zero], ?_, fun a b => ?_, fun a => ⟨ct a, cont_tEl (h.cont ct) m.cont a⟩,
    fun g o => ?_, fun v => ?_, off, fun v g => ?_⟩, fun d hd e => ?_⟩
  · rw [ex, one, show x 1 = 0 by simpa [one] using m.mul 1 1, MatrixVectorAlgebra.dualElement_one_zero, toEl_one_eq_one]
  · rw [ex, ex, ex, et, mul, toEl_mul_eq_gmul]
  · rw [ex, unr g o, toEl_one_eq_one]
  · rw [ex, ex, et]; exact ch v
  · rw [ex, ej, ec, et, ← toEl_mul_eq_gmul, ← toEl_mul_eq_gmul, MatrixVectorAlgebra.dualElement_mul, MatrixVectorAlgebra.dualElement_mul, fr, mul_zero, add_zero]
    exact congrArg (fun a => toEl (MatrixVectorAlgebra.du a _)) (h.frame v g)
  rw [← e] at ex ej
  exact ⟨funext fun g => (dualElement_inj (a := lx f g) (b := lx d g) ((inv_x g).ext (Summands₂.dv hd).lift (ex g))).2,
    funext fun v => (dualElement_inj (a := lj f v) (b := lj d v) ((inv_j v).ext (Summands₂.dv hd).lift (ej v))).2⟩

end ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
