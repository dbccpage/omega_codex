import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory TensorProduct
variable {A R M M' N : Type} [CommRing A] [CommRing R] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] [AddCommGroup N] [Module A N]
  {𝔟 J : Ideal A} {𝔠 : Ideal R} {D : Derivation ℤ A (A ⧸ 𝔟)} {D' : Derivation ℤ R (R ⧸ 𝔠)} {X Y P : Cx A} {κ : Mat X X}

namespace Compression₂

variable (𝔟 M) in
abbrev Q := M ⧸ 𝔟 • (⊤ : Submodule A M)

variable (𝔟) in
def qm (f : M →ₗ[A] N) : Q M 𝔟 →ₗ[A] Q N 𝔟 := Submodule.mapQ _ _ f fun _ => small_map f

@[simp] theorem quotientMap_mk₃ (f : M →ₗ[A] N) (x) : qm 𝔟 f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

variable (D) in
def Leib (c : M →+ Q M 𝔟) : Prop := ∀ (a b : A) x, D a = Ideal.Quotient.mk 𝔟 b → c (a • x) = a • c x + Submodule.Quotient.mk (b • x)

theorem der_mul {a b a' b' : A} (h : D a = Ideal.Quotient.mk 𝔟 a') (k : D b = Ideal.Quotient.mk 𝔟 b') :
    D (a * b) = Ideal.Quotient.mk 𝔟 (a * b' + a' * b) := by rw [D.leibniz, h, k, mul_comm a']; rfl

theorem Leib.tens [Algebra A R] {c : M →+ Q M 𝔟} (h : Leib D c) (le : 𝔟.map (algebraMap A R) ≤ 𝔠)
    (hD : ∀ a b, D a = Ideal.Quotient.mk 𝔟 b → D' (algebraMap A R a) = Ideal.Quotient.mk 𝔠 (algebraMap A R b)) :
    ∃ c' : R ⊗[A] M →+ Q (R ⊗[A] M) 𝔠, Leib D' c' ∧ ∀ {r s m y}, D' r = Ideal.Quotient.mk 𝔠 s → c m = Submodule.Quotient.mk y →
      c' (r ⊗ₜ m) = Submodule.Quotient.mk (s ⊗ₜ m + r ⊗ₜ y) := by
  choose δ hδ using fun r => (Ideal.Quotient.mk_surjective (D' r)).imp fun _ => Eq.symm
  choose γ hγ using fun m => (Submodule.Quotient.mk_surjective _ (c m)).imp fun _ => Eq.symm
  let f (r : R) (m : M) : Q (R ⊗[A] M) 𝔠 := Submodule.Quotient.mk (δ r ⊗ₜ m + r ⊗ₜ γ m)
  have val {r s m y} (a : D' r = Ideal.Quotient.mk 𝔠 s) (b : c m = Submodule.Quotient.mk y) : f r m = Submodule.Quotient.mk (s ⊗ₜ m + r ⊗ₜ y) := by
    have k {s} (h : s ∈ 𝔠) (m : M) : s ⊗ₜ m ∈ 𝔠 • (⊤ : Submodule R (R ⊗[A] M)) := by
      rw [tmul_eq_smul_one_tmul]; exact Submodule.smul_mem_smul h trivial
    rw [hδ, Ideal.Quotient.eq] at a
    rw [hγ, Submodule.Quotient.eq] at b
    rw [Submodule.Quotient.eq, add_sub_add_comm, ← sub_tmul, ← tmul_sub]
    refine add_mem (k a m) (Submodule.smul_induction_on b (fun a ha m _ => ?_) fun x y => by rw [tmul_add]; exact add_mem)
    rw [← smul_tmul, Algebra.smul_def]
    exact k (𝔠.mul_mem_right _ (le (Ideal.mem_map_of_mem _ ha))) m
  have a₁ (r s m) : f (r + s) m = f r m + f s m := by
    rw [val (s := δ r + δ s) (by simp only [map_add, ← hδ]) (hγ m), add_tmul, add_tmul, add_add_add_comm]; rfl
  have a₂ (r m n) : f r (m + n) = f r m + f r n := by
    rw [val (y := γ m + γ n) (hδ r) (by rw [map_add, hγ, hγ]; rfl), tmul_add, tmul_add, add_add_add_comm]; rfl
  have bal (a : A) (r m) : f (a • r) m = f r (a • m) := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (D a)
    rw [val (m := a • m) (y := a • γ m + b • m) (hδ r) (by rw [h a b m hb.symm, hγ]; rfl), Algebra.smul_def, val (der_mul (hD a b hb.symm) (hδ r)) (hγ m)]
    simp only [← Algebra.smul_def, add_tmul, tmul_add, smul_tmul]
    exact congrArg _ (by abel)
  obtain ⟨c', hc⟩ : ∃ c' : R ⊗[A] M →+ Q (R ⊗[A] M) 𝔠, ∀ r m, c' (r ⊗ₜ m) = f r m :=
    ⟨liftAddHom (.mk' (fun r => .mk' (f r) (a₂ r)) fun r s => AddMonoidHom.ext (a₁ r s)) bal, fun _ _ => rfl⟩
  refine ⟨c', fun a b x e => ?_, fun a b => (hc _ _).trans (val a b)⟩
  induction x with
  | zero => simp
  | add x y p q => simp only [smul_add, map_add, p, q, Submodule.Quotient.mk_add]; abel
  | tmul r m =>
    rw [smul_tmul', smul_eq_mul, hc, hc, val (der_mul e (hδ r)) (hγ m)]
    simp only [f, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, smul_add, smul_tmul', smul_eq_mul, add_tmul]
    exact congrArg _ (by abel)

variable (J) in
structure Dense (o : M →ₗ[A] M') : Prop where
  surj : ∀ (k : ℕ) y, ∃ x, y - o x ∈ J ^ k • (⊤ : Submodule A M')
  inj : ∀ (k : ℕ) x, o x ∈ J ^ k • (⊤ : Submodule A M') → x ∈ J ^ k • (⊤ : Submodule A M)

variable (M) in
theorem dense_of (fg : J.FG) : Dense J (AdicCompletion.of J M) := by
  constructor <;> simp only [AdicCompletion.pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, sub_eq_zero]
  exacts [fun k y => (Submodule.mkQ_surjective _ _).imp fun _ => Eq.symm, fun k x => (Submodule.Quotient.mk_eq_zero _).1]

theorem Dense.extend [IsAdicComplete J N] {o : M →ₗ[A] M'} (h : Dense J o) (δ : A → A) (ρ : M' →ₗ[A] N) (c : M →+ N)
    (hc : ∀ (a : A) x, c (a • x) = a • c x + δ a • ρ (o x)) : ∃ c' : M' →+ N, (∀ x, c' (o x) = c x) ∧ ∀ (a : A) y, c' (a • y) = a • c' y + δ a • ρ y := by
  have cont (k : ℕ) : ∀ x ∈ J ^ (k + 1) • (⊤ : Submodule A M), c x ∈ J ^ k • (⊤ : Submodule A N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' J (k + 1), Submodule.mul_smul]
      refine fun x m => Submodule.smul_induction_on m (fun a ha x m => ?_) fun x y => by rw [map_add]; exact add_mem
      rw [hc]
      refine add_mem ?_ (Submodule.smul_mem _ _ (small_map ρ (small_map o m)))
      rw [pow_succ', Submodule.mul_smul]
      exact Submodule.smul_mem_smul ha (ih x m)
  choose s hs using fun k => h.surj (k + 1)
  have near {k y x} (m : y - o x ∈ J ^ (k + 1) • (⊤ : Submodule A M')) : c (s k y) ≡ c x [SMOD J ^ k • (⊤ : Submodule A N)] := by
    rw [SModEq.sub_mem, ← map_sub]
    exact cont _ _ (h.inj _ _ (by simpa using sub_mem m (hs k y)))
  choose f hf using fun y => IsPrecomplete.prec' (I := J) (fun k => c (s k y)) fun {k l} le =>
    near (small_mono (Ideal.pow_le_pow_right (by omega)) (hs l y))
  have val {k y} (x) (m : y - o x ∈ J ^ (k + 1) • (⊤ : Submodule A M')) := (hf y k).symm.trans (near m)
  have ext {a b : N} := (IsHausdorff.eq_iff_smodEq (I := J) (x := a) (y := b)).2
  have add (y z) : f (y + z) = f y + f z := ext fun k =>
    (val (s k y + s k z) (by rw [map_add, add_sub_add_comm]; exact add_mem (hs k y) (hs k z))).trans (by rw [map_add]; exact (hf y k).add (hf z k))
  refine ⟨.mk' f add, fun x => ext fun k => val x (by simp), fun a y => ext fun k => ?_⟩
  refine (val (a • s k y) (by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (hs k y))).trans ?_
  rw [hc]
  refine ((hf y k).smul a).add (SModEq.smul (SModEq.sub_mem.2 ?_).symm _)
  rw [← map_sub]
  exact small_map ρ (small_mono (Ideal.pow_le_pow_right k.le_succ) (hs k y))

theorem Dense.eq_zero [IsAdicComplete J N] {o : M →ₗ[A] M'} (h : Dense J o) {f : M' → N} (l : IsLinearMap A f) (e : ∀ x, f (o x) = 0) : ∀ y, f y = 0 :=
  fun y => IsHausdorff.haus' (I := J) _ fun k => SModEq.zero.2 (by
    obtain ⟨x, m⟩ := h.surj k y
    simpa [l.map_sub, e] using small_map (l.mk' f) m)

end Compression₂
open Compression₂

theorem IsDeriv.tens (h : IsDeriv D κ) (x : A →+* R) (le : 𝔟.map x ≤ 𝔠)
    (hD : ∀ a b, D a = Ideal.Quotient.mk 𝔟 b → D' (x a) = Ideal.Quotient.mk 𝔠 (x b)) : IsDeriv D' (coefficientGradedMap (OperatorCalculus.tens x) κ) := by
  let _ := x.toAlgebra
  obtain ⟨c, l, d⟩ := h
  choose c' l' val using fun i => Leib.tens (D := D) (D' := D') (c := c i) (l i) le hD
  have k (i j) (e : i + 1 = j) (z) :
      c' j ((dif X i j).baseChange R z) = qm 𝔠 ((dif X i j).baseChange R) (c' i z) + Submodule.Quotient.mk ((κ i j).baseChange R z) := by
    induction z with
    | zero => simp
    | add x y p q => simp only [map_add, p, q, Submodule.Quotient.mk_add]; abel
    | tmul r m =>
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D' r)
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (c i m)
      simp [val i hs.symm hy.symm, val j hs.symm (d i j m y e hy.symm), tmul_add, add_assoc]
  exact ⟨c', l', fun i j z y e hy => (k i j e z).trans (congrArg (qm 𝔠 ((dif X i j).baseChange R) · + _) hy)⟩

theorem IsDeriv.retract [∀ i, IsAdicComplete J (Q (P.X i) 𝔟)] (h : IsDeriv D κ) (o : ∀ i, X.X i →ₗ[A] Y.X i) (dn : ∀ i, Compression₂.Dense J (o i))
    (κ' : Mat Y Y) (od : ∀ i j x, dif Y i j (o i x) = o j (dif X i j x)) (oκ : ∀ i j x, κ' i j (o i x) = o j (κ i j x))
    {ι : P ⟶ Y} {π : Y ⟶ P} (e : ι ≫ π = 𝟙 P) : IsDeriv D fun i j => (π.f j).hom ∘ₗ κ' i j ∘ₗ (ι.f i).hom := by
  obtain ⟨c, l, d⟩ := h
  choose δ hδ using fun r => (Ideal.Quotient.mk_surjective (D r)).imp fun _ => Eq.symm
  have (i : ℤ) : ∃ c' : Y.X i →+ Q (P.X i) 𝔟, (∀ x, c' (o i x) = qm 𝔟 ((π.f i).hom ∘ₗ o i) (c i x)) ∧
      ∀ (a : A) y, c' (a • y) = a • c' y + δ a • Submodule.Quotient.mk (π.f i y) :=
    (dn i).extend δ (Submodule.mkQ _ ∘ₗ (π.f i).hom) ((qm 𝔟 ((π.f i).hom ∘ₗ o i)).toAddMonoidHom.comp (c i)) fun a x => by simp [l i a _ x (hδ a)]
  choose c' val l' using this
  have k (i j) (e : i + 1 = j) : ∀ y, c' j (dif Y i j y) - (qm 𝔟 (dif P i j) (c' i y) + Submodule.Quotient.mk (π.f j (κ' i j y))) = 0 := by
    refine (dn i).eq_zero ⟨fun x y => ?_, fun a y => ?_⟩ fun x => ?_
    · simp only [map_add, Submodule.Quotient.mk_add]; abel
    · simp only [LinearMap.map_smul, map_add, l', quotientMap_mk₃, hom_dif, Submodule.Quotient.mk_smul]; module
    · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (c i x)
      simp [od, oκ, val, d i j x y e hy.symm, ← hy, ← hom_dif]
  refine ⟨fun i => (c' i).comp (ι.f i).hom.toAddMonoidHom, fun i a b x hb => ?_, fun i j x y ij hy => ?_⟩
  · change c' i (ι.f i (a • x)) = a • c' i (ι.f i x) + _
    rw [map_smul (ι.f i).hom, l', show π.f i (ι.f i x) = x from congr($(e).f i x), add_right_inj, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq, ← sub_smul]
    exact Submodule.smul_mem_smul (Ideal.Quotient.eq.1 ((hδ a).symm.trans hb)) trivial
  · change c' j (ι.f j _) = _
    rw [hom_dif, sub_eq_zero.1 (k i j ij _), show c' i (ι.f i x) = _ from hy]
    rfl

end ArtinAllFields.CyclicPatchedModules
