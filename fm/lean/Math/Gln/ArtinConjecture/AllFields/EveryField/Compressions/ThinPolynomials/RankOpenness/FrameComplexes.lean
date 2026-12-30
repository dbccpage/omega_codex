import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOpenness.PerfectComplexFibres
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.MatrixCoefficientDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
namespace ArtinAllFields.EF.Rat.ThinPolynomials.RankOpenness
open CategoryTheory RankInduction₂ Polynomial
open Pat (OO)
variable {U K : Type} [CommRing U] [CommRing K]

theorem ker_gen (J : Ideal U) : RingHom.ker (gen J) = J := Ideal.ext fun _ => ThetaCoefficients.gen_eq_zero
theorem gen_ne {J : Ideal U} {a} : gen J a ≠ 0 ↔ a ∉ J := ThetaCoefficients.gen_eq_zero.not

theorem common {J 𝔥 : Ideal U} (q : 𝔥.IsPrime) {s : Set (FractionRing (U ⧸ J))} (fg : (Submodule.span U s).FG) (h : ∀ x ∈ s, ∃ a, ∃ c ∉ 𝔥, gen J c * x = gen J a) :
    ∃ u ∉ 𝔥, ∀ x ∈ s, ∃ a, gen J u * x = gen J a := by
  obtain ⟨t, le, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
  rw [show gen J = algebraMap U _ from rfl] at h ⊢
  choose! a c ne h using h
  refine ⟨∏ x ∈ t, c x, 𝔥.primeCompl.prod_mem fun x m => ne x (le m), fun x m => ?_⟩
  obtain ⟨a, k⟩ := (Submodule.span_le (p := (LinearMap.range (Algebra.linearMap U _)).comap (.mulLeft U (algebraMap U _ (∏ x ∈ t, c x))))).2 (fun x m => by
    obtain ⟨d, e⟩ := Finset.dvd_prod_of_mem c m
    exact ⟨a x * d, by rw [e, Algebra.linearMap_apply, LinearMap.mulLeft_apply, map_mul, map_mul, ← h x (le m), mul_right_comm]⟩) (e.le (Submodule.subset_span m))
  exact ⟨a, k.symm⟩

theorem ev_aeval {P : Type*} [Ring P] {v : P → K} (hom : ∃ θ : P →+* K, ∀ T, θ T = v T) {x : U →+* K} {g c a} (h : x c * ev v (mp x g) = x a) (Q : U[X]) :
    x 1 * ev v (mp x (aeval (c • g) Q)) = x (Q.eval a) := by
  obtain ⟨θ, k⟩ := hom
  let := x.toAlgebra
  have e (g) : ev v (mp x g) = MonoidAlgebra.lift U K P θ.toMonoidHom g := by
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | single T a => simp [ev, mp, k]; rfl
  rw [e] at h ⊢
  rw [map_one, one_mul, ← aeval_algHom_apply, map_smul]
  exact (congrArg (aeval · Q) h).trans (eval₂_at_apply x a)

open ArtinAllFields.OperatorCalculus (RankAt) in
theorem spread_cuts {K : Type} [Field K] {φ : U →+* K} {Y : ArtinAllFields.OperatorCalculus.Cx U} {B : Type*} [Ring B] [Algebra U B] {Φ : B →ₐ[U] End Y} {z : B} {u a c : U} {j} (pf : Sh.Perf u Y)
    (hu : φ u ≠ 0) (ha : φ a ≠ 0) {J : Ideal U} (le : J ≤ RingHom.ker φ) (one : ∃ n : ℕ, RankAt φ (Φ (c • z) ^ n : End Y) j 1)
    (up : ∀ i, j < i → ∃ n : ℕ, RankAt φ (Φ (c • z) ^ n : End Y) i 0) (ro : ∀ Q : U[X], RankAt (.id U) (Φ (aeval (c • z) Q) : End Y) j 0 → Q.eval a ∈ J) :
    ∃ Q' Q : U[X], aeval z Q' = aeval (c • z) Q ∧ φ (Q.eval a) ≠ 0 ∧ ∀ {k : Type} [Field k] (y : U →+* k), J ≤ RingHom.ker y → y (Q.eval a) ≠ 0 →
      RankAt y (Φ (aeval z Q') : End Y) j 1 ∧ ∀ i, j < i → RankAt y (Φ (aeval z Q') : End Y) i 0 := by
  obtain ⟨P, nP, k₁⟩ := spread_one pf hu ha le (fun Q => aeval_algHom_apply Φ _ Q ▸ ro Q) one.choose_spec
  obtain ⟨Q, nQ, k₀⟩ := spread_null pf hu ha up
  have e : aeval z ((P * Q).comp (c • X)) = aeval (c • z) (P * Q) := by rw [aeval_comp, map_smul, aeval_X]
  refine ⟨_, _, e, by simp [nP, nQ], fun y le ne => ?_⟩
  rw [e, ← aeval_algHom_apply]
  exact ⟨ArtinAllFields.OperatorCalculus.RieszCalculus.of_dvd (k₁ y le) (dvd_mul_right ..), fun i l => ArtinAllFields.OperatorCalculus.RieszCalculus.of_dvd (k₀ y (fun z => ne (by simp [z])) i l) (dvd_mul_left ..)⟩

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n : ℕ} {S : D.K.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K}
  {τ : 𝔣.Tower 𝔫} (dp : S.IsDeep) (fin : ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) τ)
include dp fin
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp

theorem perf (g : 𝕋 (OO W) D.K n →+* U) : Sh.Perf (p : U) (𝔣.cx τ g) := by
  obtain ⟨c, h⟩ := fin
  exact h.perf (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) (InductionComplexes.frame_ae 𝔣 g) (.inl rfl)

seal Frame.cx Frame.op
theorem exists_fib : ∃ (Y : ArtinAllFields.OperatorCalculus.Cx (𝕋 (OO W) D.K n)) (ρ : 𝔣.Ops 𝔫 →+* End Y), Sh.Perf (p : 𝕋 (OO W) D.K n) Y ∧
    ∀ {k : Type} [Field k] (y : 𝕋 (OO W) D.K n →+* k), Fib y ρ (𝔣.op τ y) := by
  obtain ⟨ρ, e⟩ := 𝔣.exists_opHom τ (.id _)
  refine ⟨_, ρ, perf dp fin _, fun y => ?_⟩
  have := 𝔣.exists_iso τ (.id _) y
  rw [← e, RingHom.comp_id] at this
  exact this

theorem near_line {K : Type} [Field K] {x : 𝕋 (OO W) D.K n →+* K} (ch : x p ≠ 0) (fr : ∀ y, ∃ a c, x c ≠ 0 ∧ x c * y = x a) {e θ} (h : 𝔣.CutsOutRankOneEigenmodule τ x e θ) (su : ∀ T ∈ e.support, T ∈ 𝔣.polys ∅) :
    ∃ u, x u ≠ 0 ∧ ∀ T, ∃ a, ∀ {k : Type} [Field k] {y : 𝕋 (OO W) D.K n →+* k} {v}, 𝔣.Has τ y v → RingHom.ker x ≤ RingHom.ker y → y u * v T = y a := by
  obtain ⟨Y, ρ, pf, F⟩ := exists_fib dp fin
  choose! t ht using fun T m => ThetaCoefficients.exists_graph (su T m)
  obtain ⟨c, pr, -⟩ := h.2
  obtain ⟨u, ne, k⟩ := (F x).line pf ch fr (e := e) t ((Finset.sum_congr rfl fun T m => by rw [ThetaCoefficients.val_graph h.has (ht T m)]).trans (ThetaCoefficients.sum_one h)) pr
  exact ⟨u, ne, fun T => (k T).imp fun a k _ _ y v h le => k v le (F y) h.2 (fun U m => ThetaCoefficients.val_right h _ (ht U m)) fun U m => ThetaCoefficients.val_left h _ (ht U m)⟩

end ArtinAllFields.EF.Rat.ThinPolynomials.RankOpenness
