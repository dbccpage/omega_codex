import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.TangentVectors
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.SpecialFibre
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O B C : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing C]
  {𝔭 𝔶 : Ideal (𝒰 O D.K n)}
open Gal.Det

def dg (Q : GPt D.K n B) : GPt D.K n B := ⟨0, fun g => ⟨.diagonal (Q.χ · g), 0⟩, 1, Q.η⟩

theorem dg_character_eq (Q : GPt D.K n B) (i g) : (dg Q).χ i g = Q.χ i g := Matrix.diagonal_apply_eq (Q.χ · g) i
theorem diagonalPoint_map (Q : GPt D.K n B) (f : B →+* C) : (dg Q).map f = dg (Q.map f) := by ext <;> simp [dg, Matrix.one_apply, Matrix.diagonal_apply, apply_ite f]
theorem characterPoint_map (P : Sol D.K n B) (f : B →+* C) : (gp P).map f = gp (P.map f) :=
  GPt.ext rfl rfl (by ext1; simp [gp]) (funext₂ fun v _ => by by_cases h : Wild v <;> simp [gp, h])

theorem uni_one (s) : IsUni s (1 : Mat n B) := ⟨fun _ _ o => Matrix.one_apply_ne fun e => by simp [e, Out] at o, by simp⟩

theorem diagonalPoint_loc (Q : GPt D.K n B) (v g) : (dg Q).loc v g = (dg Q).x g := by
  have h := (flagInv_mul_flag (uni_one (n := n) (B := B) true)).1
  have e : fl (1 : Mat n B) = 1 := rfl
  simp only [e, mul_one, one_mul] at h
  simp only [GPt.loc, dg, Pi.one_apply, ← toEl_mk_zero, uconj_toEl_eq_toEl_conj, h, e, mul_one, one_mul]

theorem det_toMat_zero (X : Mat n B) : (toMat 0 X).det = ∏ a, X a a := by
  rw [Matrix.det_of_upperTriangular fun a c (h : c < a) => by
    simp [toMat_apply, show Gal.wt (0 : Fin n → B) a c = 0 from Finset.prod_eq_zero (i := ⟨c, by omega⟩) (Finset.mem_univ _) (if_pos ⟨le_rfl, h⟩)]]
  simp [toMat_apply]

theorem pow_diag (a : MatrixVectorAlgebra n B) (m : ℕ) (i) : (a ^ m).y i i = a.y i i ^ m := by
  induction m with
  | zero => simp
  | succ m h => rw [pow_succ, MatrixVectorAlgebra.mul_y, Gal.Det.triangularAlgebraMul_zero_apply_diag, h, pow_succ]

def diagAlg : (Fin (n + 1) → B) →ₐ[B] MatrixVectorAlgebra n B :=
  .ofLinearMap (MatrixVectorAlgebra.equiv.toLinearMap ∘ₗ .inl _ _ _ ∘ₗ Matrix.diagonalLinearMap _ B B) rfl fun a c =>
    show MatrixVectorAlgebra.mk (.diagonal (a * c)) 0 = .mk (.diagonal a) 0 * .mk (.diagonal c) 0 by
      ext i l
      · by_cases h : i = l <;> simp [orderMul_apply, Matrix.diagonal_apply, h]
      · simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']

theorem isLocPt_diagonalPoint [IsCNL B] {P : Sol D.K n B} (h : IsSol S P) (dp : ∀ v ∈ S.primes, Wild v ∨ Deep v) (t : P.t = 0) (hp : (p : B) = 0)
    (m : ∀ a, P.co a ∈ maximalIdeal B) : IsLocPt (.std D.K .univ) S (dg (gp P)) := by
  have el (g) : (dg (gp P)).x g = toEl (diagAlg fun i => (P.x g).y i i) := (toEl_mk_zero _).symm
  have one {g} (e : P.x g = 1) : (dg (gp P)).x g = 1 := by simp [el, e, ← Pi.one_def]
  refine ⟨⟨⟨one h.rep.one, fun g g' => ?_, fun i l => ?_, fun _ => .const 0, fun g m => one (h.unr g m), fun _ => uni_one _, fun _ _ => rfl,
    fun v _ g _ i l o => ?_, fun v w g hg => ⟨fun i => ?_, by rw [diagonalPoint_loc]; rfl⟩⟩, fun w d => ?_, fun w no => ?_⟩, by simp [hp], ?_⟩
  · rw [el, el, el, show (dg (gp P)).t = 0 from rfl, ← toEl_mul_eq_gmul, ← map_mul]
    simp only [h.rep.mul, t, groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag, Pi.mul_def]
  · by_cases e : i = l <;> simp only [dg, Matrix.diagonal_apply, e, if_true, if_false]
    exacts [y_cont h l l, .const 0]
  · rw [diagonalPoint_loc]; exact Matrix.diagonal_apply_ne _ fun e => by simp [e, Out] at o
  · have c (i) : (P.c ⟨v, w⟩ ⟨g, hg.1⟩).y i i = (P.x g).y i i := by
      have u : IsUnit ((P.j ⟨v, w⟩).y i i) := by
        simpa [Sol.co, ElementCoordinate.val] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (m (.j ⟨v, w⟩ (.y i i))))
      have := congrArg (·.y i i) (h.frame ⟨v, w⟩ ⟨g, hg.1⟩)
      simp only [t, groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag] at this
      exact u.mul_left_cancel (this.symm.trans (mul_comm ..))
    obtain ⟨det, a⟩ := h.tors ⟨v, w⟩ ⟨g, hg.1⟩ hg
    simp only [El.a, t, minor_zero, c, Pi.zero_apply, zero_mul, sub_zero] at a
    rw [t, det_toMat_zero] at det
    have all : ∀ j : ℕ, ∏ i : Fin (n + 1) with j ≤ i.1, (P.x g).y i i = 1
      | 0 => by simpa [c] using det
      | j + 1 => if l : j < n then a ⟨j, l⟩ else Finset.prod_eq_one fun i m => by have := (Finset.mem_filter.1 m).2; omega
    have := all i
    rw [show Finset.univ.filter (fun l : Fin (n + 1) => i.1 ≤ l.1) = insert i (Finset.univ.filter fun l : Fin (n + 1) => i.1 + 1 ≤ l.1) by ext; simp; omega,
      Finset.prod_insert (by simp), all, mul_one] at this
    rw [GPt.δ, diagonalPoint_loc]; exact (dg_character_eq ..).trans this
  · have : (fun i => (P.x (tau w)).y i i) = 1 + ∑ a, P.η ⟨w, d.not_wild⟩ a • ((fun i => (P.x (frob w)).y i i) - 1) ^ a.1 := funext fun i => by
      rw [h.chart ⟨w, d.not_wild⟩, t]
      erw [← MatrixVectorAlgebra.poly_y (.mk (P.x (frob w)).y 0)]
      simp only [MatrixVectorAlgebra.poly, MatrixVectorAlgebra.sum_y, MatrixVectorAlgebra.smul_y, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, pow_diag]
      simp
    rw [Gal.Frame.deg_std, pow_one, el, el, this]
    simp only [toEl_y, dg, gp, dif_neg d.not_wild, ← MatrixVectorAlgebra.poly_y, MatrixVectorAlgebra.poly, map_add, map_sum, map_smul, map_pow, map_sub, map_one, MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.one_y]
  · exact dite_eq_left_iff.2 fun t => h.η_zero _ fun m => no ⟨(dp w m).resolve_left t, S.mem_primes.1 m⟩
  · rintro (j | ⟨g, i, l⟩ | ⟨g, j⟩ | ⟨v, i, l⟩ | ⟨v, i⟩)
    · simp [GPt.coord, dg, Gal.Frame.o]
    · obtain rfl | e := eq_or_ne i l
      · simpa [GPt.coord, dg, Gal.Frame.o, Sol.co, ElementCoordinate.val, gp, GPt.χ] using m (.x g (.y i i))
      · simp [GPt.coord, dg, Gal.Frame.o, e]
    · simp [GPt.coord, dg, Gal.Frame.o]
    · simp [GPt.coord, dg, Gal.Frame.o, Matrix.one_apply]
    · by_cases w : Wild v
      · simp [GPt.coord, dg, Gal.Frame.o, gp, w]
      · simpa [GPt.coord, dg, Gal.Frame.o, gp, w, Sol.co] using m (.η ⟨v, w⟩ i)

variable (S 𝔭) in
structure Model : Type 1 where
  {B : Type}
  [ring : CommRing B]
  [cnl : IsCNL B]
  [alg : Algebra O B]
  f : 𝒰 O D.K n →ₐ[O] B
  surj : Function.Surjective f
  ker : ∀ a, f a = 0 ↔ a ∈ 𝔭
  le : sols O n S ≤ 𝔭
  char : (p : B) = 0
  t : ((uS O D.K n).map f).t = 0
  z : Point (Y n (.std D.K .univ) S)
  [toField : Algebra B z.k]
  [frac : IsFractionRing B z.k]
  φ : Y n (.std D.K .univ) S →+* B
  [loc : IsLocalHom φ]
  zf : ∀ a, z.f a = algebraMap B z.k (φ a)
  pt : (upt n _ S).map φ = (dg (gp (uS O D.K n))).map (f : 𝒰 O D.K n →+* B)

attribute [instance] Model.ring Model.cnl Model.alg Model.toField Model.frac Model.loc

theorem small [IsLocalRing B] [Algebra O B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (a) : ((uS O D.K n).map f).co a ∈ maximalIdeal B := by
  rw [← f.coe_toRingHom, Rep.sol_co_map]; exact fun u => Rep.universalSolution_coord_mem_maximalIdeal a (IsUnit.of_map f _ u)

theorem nonempty_model (lev : D.IsLevel A.set S) (q : 𝔭.IsPrime) (le : sols O n S ≤ 𝔭) (hp : (p : 𝒰 O D.K n) ∈ 𝔭) (ht : ∀ j, (uS O D.K n).t j ∈ 𝔭) :
    Nonempty (Model S 𝔭) := by
  obtain ⟨B, _, _, _, _, f, _, surj, ker⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsDomain B) (_ : Algebra O B) (f : 𝒰 O D.K n →ₐ[O] B),
      IsLocalHom f ∧ Function.Surjective f ∧ ∀ a, f a = 0 ↔ a ∈ 𝔭 := ⟨_ ⧸ 𝔭, inferInstance, Smo.isCompleteNoetherianLocal_quotient_of_le le le_rfl q, inferInstance, inferInstance,
    Ideal.Quotient.mkₐ O 𝔭, RankInduction₂.FlaggedLoci.local_mk 𝔭, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have char : (p : B) = 0 := by rwa [← map_natCast f, ker]
  have t : ((uS O D.K n).map f).t = 0 := funext fun j => (ker _).2 (ht j)
  obtain ⟨φ, _, e⟩ := (isLocPt_diagonalPoint ((sols_le_ker f).1 fun a m => (ker a).2 (le m))
    (fun v m => (lev.mem _ (S.mem_primes.1 m)).imp_right deep_of_mem) t char (small f)).exists_hom
  exact ⟨{ B, f, surj, ker, le, char, t, φ, z := ⟨(algebraMap B (FractionRing B)).comp φ⟩, zf := fun _ => rfl, pt := by rw [diagonalPoint_map, characterPoint_map]; exact e }⟩

theorem exists_smul_mem {V : Type} [AddCommGroup V] [Module B V] [Module.Finite B V] {N : Submodule B V} {𝔮 : Ideal B} (q : 𝔮.IsPrime) {u : B} (hu : u ∉ 𝔮)
    (h : ∀ x : V, u • x ∈ N ⊔ 𝔮 • ⊤) : ∃ u ∉ 𝔮, ∀ x : V, u • x ∈ N := by
  have : ⟨𝔮, q⟩ ∉ Module.support B ((V ⧸ N) ⧸ (𝔮 • ⊤ : Submodule B (V ⧸ N))) := Module.notMem_support_iff'.2 <| by
    rintro ⟨⟨x⟩⟩
    exact ⟨u, hu, (Submodule.Quotient.mk_eq_zero _).2 (sup_le (N.le_comap_mkQ _) (Submodule.smul_top_le_comap_smul_top 𝔮 N.mkQ) (h x))⟩
  rw [Module.support_quotient, Set.mem_inter_iff, Module.mem_support_iff_of_finite] at this
  obtain ⟨u, ann, hu⟩ := SetLike.not_le_iff_exists.1 fun l => this ⟨l, fun _ => id⟩
  exact ⟨u, hu, fun m => (Submodule.Quotient.mk_eq_zero N).1 (Module.mem_annihilator.1 ann (N.mkQ m))⟩

theorem eq_top_of_smul {k : Type} [Field k] (f : B →+* k) {u : B} (ne : f u ≠ 0) {s : Set (Mat n B)} (h : ∀ x : Mat n B, u • x ∈ Submodule.span B s)
    {W : Submodule k (Mat n k)} (le : ∀ x ∈ s, x.map f ∈ W) : W = ⊤ := by
  refine (Submodule.eq_top_iff_forall_basis_mem (Matrix.stdBasis k _ _)).2 fun ⟨i, l⟩ => ?_
  rw [Matrix.stdBasis_eq_single, ← Submodule.smul_mem_iff _ ne]
  let := f.toAlgebra
  have : (u • Matrix.single i l (1 : B)).map f ∈ W := (Submodule.span_le (p := (W.restrictScalars B).comap (Algebra.linearMap B k).mapMatrix)).2 le (h _)
  simpa using this

theorem spans_map {k : Type} [Field k] {Q : GPt D.K n B} {𝔮 : Ideal B} (q : 𝔮.IsPrime) (h : RankInduction₂.SpansAt (fun g : D.K.ε.ker => (Q.x g).y) ⊤ 𝔮) :
    (∃ u ∉ 𝔮, ∀ m, u • m ∈ Submodule.span B (Set.range fun g => (Q.x g).y)) ∧ ∀ f : B →+* k, RingHom.ker f ≤ 𝔮 → (Q.map f).Spans := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨u, hu, ann⟩ := exists_smul_mem q hu fun x => h x Submodule.mem_top
  refine ⟨⟨u, hu, fun m => Submodule.span_mono (by rintro _ ⟨g, rfl⟩; exact ⟨g.1, rfl⟩) (ann m)⟩, fun f le => ?_⟩
  exact eq_top_of_smul f (mt (@le u) hu) ann (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g.1, MonoidHom.mem_ker.1 g.2, rfl⟩)

namespace Model
variable (M : Model S 𝔭)

instance : IsLocalHom M.f := ⟨(IsLocalHom.of_surjective M.f.toRingHom M.surj).1⟩
instance : CharP M.z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (algebraMap M.B _), M.char, map_zero])

def Q : GPt D.K n M.z.k := (gp ((uS O D.K n).map M.f)).map (algebraMap M.B M.z.k)

theorem sol : IsSol S ((uS O D.K n).map M.f) := (sols_le_ker M.f).1 fun a m => (M.ker a).2 (M.le m)
theorem mem_ker {a} : a ∈ M.z.ker ↔ M.φ a = 0 := by rw [Point.ker, RingHom.mem_ker, M.zf, IsFractionRing.to_map_eq_zero_iff]
theorem eq_iff {a c} : algebraMap M.B M.z.k (M.f a) = algebraMap M.B M.z.k (M.f c) ↔ a - c ∈ 𝔭 := by
  rw [(IsFractionRing.injective M.B M.z.k).eq_iff, ← M.ker, map_sub, sub_eq_zero]
theorem φ_χ (i g) : M.φ ((upt n _ S).χ i g) = M.f ((gp (uS O D.K n)).χ i g) := by rw [← GPt.χ_map, M.pt, GPt.χ_map, dg_character_eq]; rfl
theorem χ_eq : M.z.pt.χ = M.Q.χ := funext₂ fun i g => (M.zf _).trans (congrArg _ (M.φ_χ i g))
theorem zero : I0 n _ S ≤ M.z.ker := I0_le_iff.2 ⟨by simp, funext fun j => M.mem_ker.2 ((congrArg (·.t j) M.pt).trans (map_zero M.f))⟩
theorem cont {u : D.K.G → M.z.k} (h : IsCont (Y n (.std D.K .univ) S) u) : IsCont M.B u :=
  Univ.cont_map M.φ (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit _) (.id _) M.zf h
theorem spans (h : IsBase A 𝔶) (le : 𝔭 ≤ 𝔶) : M.Q.Spans :=
  (spans_map (Q := gp (uS O D.K n)) h.prime h.spans).2 ((algebraMap M.B M.z.k).comp M.f.toRingHom) fun a z =>
    le ((M.ker a).1 ((IsFractionRing.to_map_eq_zero_iff (K := M.z.k)).1 z))

end ArtinAllFields.EF.Sh.RegularPoints.Model
