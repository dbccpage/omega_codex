import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Curve
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Chain
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {R Λ : Type} [CommRing R] [CommRing Λ] {Y : ParallelSolutionData M n R} {𝔵 𝔷 : Ideal R}
open DensityLemmas

open Polynomial

theorem Cv.eval_map_dia_root_sub_one {t q η} {y : Mat n R} {α : Fin (n + 1) → Λ} {f : R →+* Λ} (h : (toMat t y).charpoly.map f = ∏ i, (X - Polynomial.C (α i))) (i) :
    ((diamondEquation t q η y).map f).eval (α i - 1) = (1 + ∑ a, f (η a) * (α i - 1) ^ a.1) ^ q - 1 := by
  rw [eval_map, diamondEquation, eval₂_modByMonic_eq_self_of_root]
  · simp [RankInduction₂.poly, eval₂_pow, eval₂_finsetSum]
  have : toMat t (y - 1) = toMat t y - Matrix.scalar _ 1 := ((Gal.toMatLin t).map_sub y 1).trans (congrArg _ (Gal.toMat_one t))
  rw [this, Matrix.charpoly_sub_scalar, eval₂_comp, ← eval_map, h, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem map_diamondEquation_eq_zero [Nontrivial R] {t q η} {y : Mat n R} (f : R →+* Λ) (h : ∀ i : Fin (n + 1), f ((diamondEquation t q η y).coeff i) = 0) : (diamondEquation t q η y).map f = 0 := by
  ext i; rw [coeff_map]
  rcases lt_or_ge i (n + 1) with l | l
  · exact h ⟨i, l⟩
  rw [diamondEquation, coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ (Matrix.charpoly_monic _)).trans_le (by rwa [Matrix.charpoly_degree_eq_dim, Fintype.card_fin, Nat.cast_le]))]; simp

variable [IsCNL R] [IsDomain R] [CharZero R] [PComplete p R] [Finite (ResidueField R)] [Algebra ℤ_[p] R]

variable (Y) in
def ParallelSolutionData.cls (q : ℕ) : M.U × Fin (n + 1) ⊕ M.Q × Fin (n + 1) → R :=
  Sum.elim (fun a => Y.wt a.1 a.2 ^ q - 1) fun a => (diamondEquation Y.t q (Y.η a.1) (Y.x (ofSeq p (M.φ a.1)))).coeff a.2

theorem exists_classical [𝔵.IsPrime] (sl : Y.AtLim) (sp : Y.Spans) (int : Y.Integral) (sum : IsSum Y 𝔵) {d : ℕ} (hd : ↑(d + 1) ≤ ringKrullDim R) (big : M.dim n ≤ d) :
    d = M.dim n ∧ ∀ r ≠ (0 : R), ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : IsCNL O) (_ : CharZero O) (_ : Algebra ℤ_[p] O)
      (_ : Module.Finite ℤ_[p] O) (z : R →ₐ[ℤ_[p]] O) (e : ℕ), IsLocalHom z ∧ z r ≠ 0 ∧ (∀ k, z (Y.cls (p ^ e) k) = 0) ∧
      ∀ a : _ → O, (∀ d, Flag.Der z.toRingHom d → ∑ k, a k * d (Y.cls (p ^ e) k) = 0) → a = 0 := by
  classical
  obtain ⟨W, o, s, Wm, Wx, card, sx, wt, H⟩ := Cv.params sl sp int sum
  obtain ⟨R', _, _, f, fin, inj, roots⟩ := CatenaryChain.exists_roots (N := n + 1) (fun v => (toMat Y.t (Y.x (ofSeq p (M.φ v)))).charpoly) (fun _ => Matrix.charpoly_monic _) (by simp)
  choose α roots using roots
  obtain ⟨_, _, _⟩ := Flag.of_finite fin
  algebraize [f]
  obtain ⟨𝔯, rx, _, mp, tame⟩ := sum.tame
  obtain ⟨𝔯', -, _, er⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔯 (⊥ : Ideal R') (Ideal.comap_bot_le_of_injective _ inj)
  obtain ⟨𝔵', le, _, ex⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔵 𝔯' (er.le.trans rx)
  replace roots {B : Type} [CommRing B] (g : R' →+* B) (v) : (toMat Y.t (Y.x (ofSeq p (M.φ v)))).charpoly.map (g.comp f) = ∏ i, (X - Polynomial.C (g (α v i))) := by
    simp [← Polynomial.map_map, roots, Polynomial.map_prod]
  have sep {v 𝔮} (h : Sep Y.t (Y.x (ofSeq p (M.φ v))) 𝔮) (J : Ideal R') [J.IsPrime] (l : J.comap f ≤ 𝔮) : Function.Injective (algebraMap R' J.ResidueField ∘ α v) :=
    separable_prod_X_sub_C_iff.1 (roots (algebraMap R' J.ResidueField) v ▸ h _ _ fun _ m => l ((Ideal.algebraMap_residueField_eq_zero (I := J)).1 m))
  let T := Sum.elim (fun j => f (W j)) fun j : M.Q × Fin (n + 1) => ∑ a, f (Y.η j.1 a) * (α j.1 j.2 - 1) ^ a.1
  obtain ⟨e, c, π, hc, πi, step⟩ := CatenaryChain.exists_chain (p := p) (X := T) (map_natCast f p ▸ er.ge mp) le (.inl o) (map_nonunit f _ Wm) (fun h => Wx (ex.le h)) (s.image f)
    (Finset.forall_mem_image.2 fun a h => ex.ge (sx a h)) (Finset.card_image_le.trans card) (fun 𝔮 𝔷 𝔫 _ _ _ qr qz zx zn mp xq xz sz t => by
      refine isMaximal_of_map_le fin.to_isIntegral (Ideal.map_le_iff_le_comap.2 (H (𝔷.comap f) _ inferInstance inferInstance (fun _ h => ex.le (zx h)) (Ideal.comap_mono zn)
        (by simpa) (fun v i => ?_) (fun _ h => sz _ (Finset.mem_image_of_mem f h)) t fun j h => xz (.inl j) (ex.ge h)))
      obtain ⟨I, e, η, h⟩ := tame v
      obtain ⟨J, I', _, l, l', rfl, k⟩ : ∃ J I' : Ideal R', J.IsPrime ∧ J ≤ 𝔷 ∧ J ≤ I' ∧ I'.comap f = I ∧ ∀ k, T k ∈ I' → T k ∈ J :=
        e.elim (fun e => ⟨𝔮, 𝔯', ‹_›, qz, qr, er.trans e.symm, xq⟩) fun e => ⟨𝔷, 𝔵', ‹_›, le_rfl, zx, ex.trans e.symm, xz⟩
      refine l (Ideal.algebraMap_residueField_eq_zero.1 (congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := fun a => algebraMap R' J.ResidueField (f (Y.η v a)))
        ((sub_left_injective (b := 1)).comp (sep h J (Ideal.comap_mono l'))) fun j => ?_) i))
      simpa [T] using Ideal.algebraMap_residueField_eq_zero.2 (k (.inr (v, j)) (sum_mem fun a _ => I'.mul_mem_right _ (η a))))
    (hd.trans (ringKrullDim_eq_of_isIntegral f fin.to_isIntegral inj).ge) (by simpa [Mark.dim, add_mul] using big)
  refine ⟨by simpa [Mark.dim, add_mul] using e, fun r r0 => ?_⟩
  have πs := ((Fintype.bijective_iff_injective_and_card π).2 ⟨πi, Fintype.card_fin _⟩).2
  let _ : Algebra ℤ_[p] R' := (f.comp (algebraMap _ _)).toAlgebra
  have := charZero_of_injective_ringHom inj
  obtain ⟨O, _, _, _, _, _, _, _, z, loc, ne, ⟨e, one⟩, der⟩ := flag_lemma c (fun i => (hc i).1) (Fin.monotone_iff_le_succ.2 fun i => (step i).2) (hc 0).2.2
    (fun i => T (π i)) (fun i => (step i).1) (a := f r * ∏ v, (Matrix.vandermonde (α v)).det) (mul_ne_zero ((map_ne_zero_iff f inj).2 r0) (Finset.prod_ne_zero_iff.2 fun v _ =>
      Matrix.det_vandermonde_ne_zero_iff.2 (sep (tame v).choose_spec.2.2 ⊥ (Ideal.comap_bot_le_of_injective _ inj)).of_comp))
  replace one : ∀ k, (1 + z (T k)) ^ p ^ e = 1 := πs.forall.2 one
  rw [map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at ne
  refine ⟨O, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, z.comp ⟨f, fun _ => rfl⟩, e, ⟨fun _ h => (h.of_map z _).of_map f _⟩, ne.1, (and_iff_left_of_imp fun zero a h => ?_).2 ?_⟩
  swap
  · rintro (j | ⟨v, i⟩)
    · simpa [ParallelSolutionData.cls, sub_eq_zero] using (wt O (z.toRingHom.comp f) _).2 (fun j => one (.inl j)) j.1 j.2
    have inj : Function.Injective fun i => z (α v i) - 1 := Matrix.det_vandermonde_ne_zero_iff.1 (by simpa [Matrix.det_vandermonde] using ne.2 v)
    refine (coeff_map (z.toRingHom.comp f) i).symm.trans (congrArg (coeff · i) (eq_zero_of_degree_lt_of_eval_index_eq_zero .univ inj.injOn
      (degree_map_le.trans_lt ((degree_modByMonic_lt _ (Matrix.charpoly_monic _)).trans_eq (Matrix.charpoly_degree_eq_dim _))) fun j _ => (Cv.eval_map_dia_root_sub_one (roots z.toRingHom v) j).trans ?_))
    simpa [T, sub_eq_zero] using one (.inr (v, j))
  replace der : ∀ i, ∃ d, Flag.Der z.toRingHom d ∧ ∀ k, d (T k) = 0 ↔ k ≠ i := πs.forall.2 fun i => let ⟨d, a, b⟩ := der i
    ⟨.mk' (fun r => (d r).snd) (by simp), fun x y => by simp [a, mul_comm], πs.forall.2 fun k => (b k).trans πi.ne_iff.symm⟩
  choose δ der dual using der
  refine Matrix.eq_zero_of_vecMul_eq_zero (M := .of fun k i => δ i (f (Y.cls (p ^ e) k))) (fun z0 => ?_) (funext fun i => h ((δ i).comp f) fun x y => by simpa using der i (f x) (f y))
  obtain ⟨b, b0, hb⟩ := Matrix.exists_mulVec_eq_zero_iff.2 z0
  obtain ⟨g, g₁, g₂⟩ : ∃ g : R' →+* DualNumber O, (∀ r, (g r).fst = z r) ∧ ∀ r, (g r).snd = ∑ i, δ i r * b i := by
    refine ⟨.mk' ⟨⟨fun r => .inl (z r) + .inr (∑ i, δ i r * b i), ?_⟩, fun x y => ?_⟩ fun x y => ?_, fun _ => add_zero _, fun _ => zero_add _⟩
    · simp [(der _).one]
    · ext <;> simp [fun i => der i x y, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_comm _ (z y)]
    · ext <;> simp [-Fintype.sum_sum_type, add_mul, Finset.sum_add_distrib]
  have kill (k) : g.comp f (Y.cls (p ^ e) k) = 0 := TrivSqZeroExt.ext ((g₁ _).trans (zero k)) ((g₂ _).trans (congrFun hb k))
  refine b0 (funext fun k => ?_)
  have pw : (1 + g (T k)) ^ p ^ e = 1 := by
    rcases k with j | ⟨v, j⟩
    · exact (wt _ (g.comp f) _).1 (fun u i => by simpa [ParallelSolutionData.cls, sub_eq_zero] using kill (.inl (u, i))) j
    have := Cv.eval_map_dia_root_sub_one (q := p ^ e) (η := Y.η v) (roots g v) j
    replace kill (i) := kill (.inr (v, i))
    simp only [ParallelSolutionData.cls, Sum.elim_inr] at kill
    rw [map_diamondEquation_eq_zero (g.comp f) kill] at this
    simpa [T, sub_eq_zero] using this.symm
  have p0 := (Fact.out : p.Prime).ne_zero
  have u := (IsUnit.of_pow_eq_one (one k) (pow_ne_zero e p0)).ne_zero
  have : ∑ i, δ i (T k) * b i = 0 := by simpa [g₁, g₂, p0, u] using congrArg TrivSqZeroExt.snd pw
  rw [Fintype.sum_eq_single k fun i h => by rw [(dual i k).2 h.symm, zero_mul]] at this
  simpa [dual] using this

end ArtinAllFields.EF.MC.ParallelDensity
