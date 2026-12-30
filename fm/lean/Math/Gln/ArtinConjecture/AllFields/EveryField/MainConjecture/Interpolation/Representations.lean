import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Places
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A O : Type} [CommRing A] [CommRing O] {S X : F.Lev}

theorem exists_roots [IsDomain O] {q : Polynomial O} (m : q.Monic) (s : q.Splits) (d : q.natDegree = n) : ∃ α : Fin n → O, q = ∏ i, (.X - .C (α i)) := by
  obtain rfl : q.roots.toList.length = n := by rw [Multiset.length_toList, ← s.natDegree_eq_card_roots, d]
  exact ⟨fun i => q.roots.toList[i.1], (s.eq_prod_roots_of_monic m).trans (by rw [Fin.prod_univ_fun_getElem _ (Polynomial.X - Polynomial.C ·)]; simp)⟩

theorem exists_disc [IsDomain A] {q : Polynomial A} (h : (q.map (algebraMap A (FractionRing A))).Separable) : ∃ c ≠ (0 : A),
    ∀ (O : Type) [CommRing O] [IsDomain O] (f : A →+* O) (α : Fin n → O), q.map f = ∏ i, (.X - .C (α i)) → f c ≠ 0 → Function.Injective α := by
  obtain ⟨a, b, h⟩ := h
  let := Polynomial.algebra A (FractionRing A)
  have := Polynomial.isLocalization (nonZeroDivisors A) (FractionRing A)
  obtain ⟨a', b', ⟨_, c, hc, rfl⟩, ea, eb⟩ := IsLocalization.surj₂ ((nonZeroDivisors A).map Polynomial.C) _ a b
  have e : a' * q + b' * q.derivative = .C c := Polynomial.map_injective _ (IsFractionRing.injective A (FractionRing A)) (by
    change _ * (Polynomial.C c).map (algebraMap A _) = Polynomial.map (algebraMap A _) _ at ea eb
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, ← ea, ← eb, mul_right_comm a, mul_right_comm b, ← add_mul, h, one_mul])
  refine ⟨c, nonZeroDivisors.ne_zero hc, fun O _ _ f α r ne i k eq => by_contra fun ik => ne ?_⟩
  obtain ⟨t, ht⟩ := Finset.prod_dvd_prod_of_subset {i, k} _ (fun i => Polynomial.X - Polynomial.C (α i)) (Finset.subset_univ _)
  replace e := congrArg (Polynomial.map f) e
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, r, ht, Finset.prod_pair ik, eq] at e
  simpa using congrArg (Polynomial.eval (α k)) e.symm

theorem rev_map [Nontrivial O] (f : A →+* O) (M : Gal.Mat n A) (k) : (M.map f).charpolyRev.coeff k = f (M.charpolyRev.coeff k) := by
  have := f.domain_nontrivial
  simp only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]; rw [Matrix.charpoly_map, Polynomial.coeff_map]

theorem toMat_map' (f : A →+* O) (t) (M : Gal.Mat n A) : Gal.toMat (f ∘ t) (M.map f) = (Gal.toMat t M).map f := by
  exact (Gal.map_toMat ..).symm

variable [IsCNL A] [IsCNL O] [Algebra ℤ_[p] A] [Algebra ℤ_[p] O] {P : Rep p n A} (h : IsRep E F.G S.set P) (f : A →+* O) [IsLocalHom f]
include h

theorem rep_map (g) : (P.map f).rep F g = (P.rep F g).map f := by rw [h.rep_apply, (h.map f).rep_apply]; exact toMat_map' ..

theorem small_sup [PComplete p O] (t : (tames X).Nonempty) : MC.Small (X ⊔ S) ((P.map f).rep F) :=
  ((h.map f).mono (k := F.K) (N' := (X ⊔ S).set) le_rfl (le_sup_right (a := X) (b := S))).small (t.mono fun _ m => ⟨le_sup_left (a := X) (b := S) m.1, m.2⟩)

theorem hecke_lim [PComplete p O] (hK : IsFixedField F.G) (t : (tames X).Nonempty) (fx : ∀ w ∈ X, w.IsFixed) {Q Z} (a : IsApprox S P Q Z) {w : Place p} (hw : w.IsFixed)
    {g : F.G} (m : ↑g ∈ w.D) (k) : (UltraRing.mk fun m => (((Z m).map f).rep F g).charpolyRev.coeff k) = algebraMap O _ (((P.map f).rep F g).charpolyRev.coeff k) := by
  obtain ⟨c, -, hc⟩ := DeterminantLimit.exists_conj hK hw
  have cj (x : MatRep F.G (Fin (n + 1)) O) : (x g).charpolyRev = (x (DeterminantLimit.std hK g)).charpolyRev := by
    simp only [← Matrix.reverse_charpoly]; rw [hc g m, map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]
  let N : Gal.Mat n (ℕ → A) := .of fun i j m => (Z m).x (DeterminantLimit.std hK g) i j
  let M := Gal.toMat (fun j _ => P.t j) N
  have e : M.map UltraRing.mk = (P.rep F (DeterminantLimit.std hK g)).map (algebraMap A _) := by
    rw [h.rep_apply, ← toMat_map', ← toMat_map']
    exact congrArg (Gal.toMat _) (Matrix.ext fun i j => (RingHom.sub_mem_ker_iff (UltraRing.mk (A := A))).1
      (UltraRing.mk_eq_zero.2 fun e => (a.x (fun _ => toAbsoluteGalois p g) (DeterminantLimit.std hK g).2 e).mono fun _ h => h i j))
  replace e := congrArg (·.charpolyRev.coeff k) e
  simp only [rev_map] at e
  rw [cj, rep_map h, rev_map]
  refine .trans (b := UltraRing.mk (f ∘ M.charpolyRev.coeff k)) ?_ (congrArg (UltraRing.map f) e)
  refine (RingHom.sub_mem_ker_iff _).1 (UltraRing.mk_eq_zero.2 fun _ => a.tuple.mono fun m z => ?_)
  rw [Pi.sub_apply, sub_eq_zero.2]; exact zero_mem _
  rw [← DeterminantLimit.rep_std hK (small_sup z.1 f t).isRep fun w h => Or.elim h (fx w) (z.fixed w), rep_map z.1, rev_map, z.1.rep_apply, a.t]
  exact congrArg f (.trans (by rw [← toMat_map']; rfl) (rev_map (Pi.evalRingHom _ m) M k))

omit h in
theorem coeff_mem {x : MatRep F.G (Fin (n + 1)) O} (s : MC.Small S x) (g) (i : Fin (n + 1)) : (x g - 1).charpoly.coeff i ∈ maximalIdeal O := by
  rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, ← Matrix.charpoly_map,
    show (x g - 1).map (residue O) = 0 from Matrix.ext fun i k => (residue_eq_zero_iff _).2 (s.one g i k)]
  simp [i.2.ne]

theorem dat_a (v i) : f ((P.dat F).a v i) = ((P.map f).rep F (frob v.1) - 1).charpoly.coeff i.1 := by
  rw [rep_map h, h.rep_apply, ← f.mapMatrix.map_one, ← f.mapMatrix_apply, ← map_sub, f.mapMatrix_apply, Matrix.charpoly_map, Polynomial.coeff_map]; rfl

theorem chart_map {a b} {η : Fin (n + 1) → A} (e : P.rep F a = 1 + Polynomial.aeval (P.rep F b - 1) (poly η)) :
    (P.map f).rep F a = Polynomial.aeval ((P.map f).rep F b) (1 + (poly (f ∘ η)).comp (.X - 1)) := by
  have k (a) : f.mapMatrix (algebraMap A (Gal.Mat n A) a) = algebraMap O _ (f a) := by ext; simp [Matrix.algebraMap_matrix_apply, apply_ite f]
  simp only [rep_map h, e, ← f.mapMatrix_apply, map_add, Polynomial.aeval_comp, poly, map_sum, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C,
    Polynomial.aeval_X, k, Function.comp]

end ArtinAllFields.EF.MC.Interpolation₂
