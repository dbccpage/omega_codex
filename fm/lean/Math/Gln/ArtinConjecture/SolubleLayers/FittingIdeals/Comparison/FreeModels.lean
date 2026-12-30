import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.PresentedFunctors
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Freeness

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function

variable {R ν I0 I κ I0' I' κ' M a b c : Type} [CommRing R] [Fintype ν] [Fintype I0] [Fintype I0'] [AddCommGroup M] [Module R M]

theorem mv_fromRows [Fintype c] (A : Matrix a c R) (B : Matrix b c R) (x : c → M) :
    mvec (fromRows A B) x = Sum.elim (mvec A x) (mvec B x) := by ext (i | i) <;> rfl

theorem mv_fromRows_eq_zero [Fintype c] {A : Matrix a c R} {B : Matrix b c R} {x : c → M} :
    mvec (fromRows A B) x = 0 ↔ mvec A x = 0 ∧ mvec B x = 0 := by simp [mv_fromRows, funext_iff]

theorem mv_fromCols [Fintype a] [Fintype b] (A : Matrix c a R) (B : Matrix c b R) (x : a ⊕ b → M) :
    mvec (fromCols A B) x = mvec A (x ∘ .inl) + mvec B (x ∘ .inr) := by ext; simp [mvec]

theorem mv_ext [Fintype b] {A B : Matrix a b R} (h : ∀ x : b → R, mvec A x = mvec B x) : A = B :=
  Matrix.ext_iff_mulVec.2 h

theorem mv_alg [Fintype b] {k : Type} [CommRing k] [Algebra R k] (A : Matrix a b R) (x : b → k) :
    A.map (algebraMap R k) *ᵥ x = mvec A x := matVec_map_algebraMap (R' := k) A x

theorem dot_alg {k : Type} [CommRing k] [Algebra R k] (ℓ : ν → R) (x : ν → k) : (algebraMap R k ∘ ℓ) ⬝ᵥ x = dot ℓ x := by
  simp [dot_apply, dotProduct, Algebra.smul_def]

structure FunctorComplex (R ν I0 I κ : Type) [CommRing R] [Fintype ν] [Fintype I0] where
  F : Fam R I ν
  P : Pres F
  d : I → Matrix ν I0 R
  τ : κ → I
  ℓ : κ → ν → R
  d_mem : ∀ (M : Type) [AddCommGroup M] [Module R M] (a : I0 → M), (fun t => mvec (d t) a) ∈ F M
  d_τ : ∀ k, d (τ k) = 0

namespace FunctorComplex
variable (T : FunctorComplex R ν I0 I κ)

def rows (t : a → I) (ℓ : a → ν → R) : Matrix a (Fin T.P.n) R := .of fun k => ℓ k ᵥ* T.P.u (t k)

theorem mv_rows (t : a → I) (ℓ : a → ν → R) (x : _ → M) (k) : mvec (T.rows t ℓ) x k = dot (ℓ k) (T.P.ev x (t k)) :=
  (dot_mv (ℓ k) (T.P.u (t k)) x).symm

def S : Matrix κ (Fin T.P.n) R := T.rows T.τ T.ℓ

theorem mv_S (x : _ → M) (k) : mvec T.S x k = dot (T.ℓ k) (T.P.ev x (T.τ k)) := T.mv_rows ..

theorem exists_D0 : ∃ φ : Matrix (Fin T.P.n) I0 R, ∀ (M : Type) [AddCommGroup M] [Module R M] (x : I0 → M),
    mvec T.P.B (mvec φ x) = 0 ∧ ∀ t, T.P.ev (mvec φ x) t = mvec (T.d t) x :=
  (T.P.exists_lift (0 : Matrix Empty I0 R) T.d fun M _ _ x _ => T.d_mem M x).imp fun _ h M _ _ x => h M x (zero_mv x)

def D0 : Matrix (Fin T.P.n) I0 R := T.exists_D0.choose
def D1 : Matrix (Fin T.P.m ⊕ κ) (Fin T.P.n) R := fromRows T.P.B T.S

def QuotientDifferential (Θ : κ → Prop) : Matrix (Fin T.P.m ⊕ {k // ¬ Θ k}) (Fin T.P.n) R := fromRows T.P.B (T.S.submatrix (·.1) id)

theorem B_D0 (x : I0 → M) : mvec T.P.B (mvec T.D0 x) = 0 := (T.exists_D0.choose_spec M x).1
theorem ev_D0 (x : I0 → M) (t) : T.P.ev (mvec T.D0 x) t = mvec (T.d t) x := (T.exists_D0.choose_spec M x).2 t
theorem S_D0 (x : I0 → M) : mvec T.S (mvec T.D0 x) = 0 := by ext k; simp [mv_S, ev_D0, d_τ]
theorem D1_D0 (x : I0 → M) : mvec T.D1 (mvec T.D0 x) = 0 := mv_fromRows_eq_zero.2 ⟨T.B_D0 x, T.S_D0 x⟩

theorem mulVec_Dq_eq_zero_iff {Θ} {x : _ → M} : mvec (T.QuotientDifferential Θ) x = 0 ↔ mvec T.P.B x = 0 ∧ ∀ k, ¬ Θ k → mvec T.S x k = 0 :=
  mv_fromRows_eq_zero.trans (and_congr .rfl (funext_iff.trans Subtype.forall))

theorem mulVec_Dq_mulVec_D0 (Θ) (x : I0 → M) : mvec (T.QuotientDifferential Θ) (mvec T.D0 x) = 0 :=
  T.mulVec_Dq_eq_zero_iff.2 ⟨T.B_D0 x, fun k _ => congrFun (T.S_D0 x) k⟩

theorem D0_eq {a : I0 → M} {x} (hx : mvec T.P.B x = 0) : mvec T.D0 a = x ↔ ∀ t, T.P.ev x t = mvec (T.d t) a :=
  ⟨fun e t => by rw [← e, ev_D0], fun e => T.P.ev_inj (T.B_D0 a) hx (funext fun t => by rw [e, ev_D0])⟩

theorem D0_eq_zero {a : I0 → M} : mvec T.D0 a = 0 ↔ ∀ t, mvec (T.d t) a = 0 := by
  simp [T.D0_eq (mv_zero _), eq_comm]

variable [Fintype κ]

structure Hom (T' : FunctorComplex R ν I0' I' κ') where
  θ : I' → I
  A : I' → Matrix ν ν R
  φ0 : Matrix I0' I0 R
  α : Matrix κ' κ R
  mem : ∀ (M : Type) [AddCommGroup M] [Module R M], ∀ b ∈ T.F M, (fun t => mvec (A t) (b (θ t))) ∈ T'.F M
  comm0 : ∀ t, T'.d t * φ0 = A t * T.d (θ t)
  comm1 : ∀ (M : Type) [AddCommGroup M] [Module R M], ∀ b ∈ T.F M, ∀ k,
    dot (T'.ℓ k) (mvec (A (T'.τ k)) (b (θ (T'.τ k)))) = mvec α (fun k => dot (T.ℓ k) (b (T.τ k))) k

namespace Hom
variable {T} {T' : FunctorComplex R ν I0' I' κ'} (f : T.Hom T')

theorem exists_φ1 : ∃ φ : Matrix (Fin T'.P.n) (Fin T.P.n) R, ∀ (M : Type) [AddCommGroup M] [Module R M] (x : _ → M),
    mvec T.P.B x = 0 → mvec T'.P.B (mvec φ x) = 0 ∧ ∀ t, T'.P.ev (mvec φ x) t = mvec (f.A t * T.P.u (f.θ t)) x :=
  T'.P.exists_lift _ _ fun M _ _ x hx => by simpa only [matVec_mul, Pres.ev_apply] using f.mem M _ (T.P.ev_mem hx)

def φ1 : Matrix (Fin T'.P.n) (Fin T.P.n) R := f.exists_φ1.choose

theorem B_φ1 {x : _ → M} (hx : mvec T.P.B x = 0) : mvec T'.P.B (mvec f.φ1 x) = 0 := (f.exists_φ1.choose_spec M x hx).1

theorem ev_φ1 {x : _ → M} (hx : mvec T.P.B x = 0) (t) : T'.P.ev (mvec f.φ1 x) t = mvec (f.A t) (T.P.ev x (f.θ t)) :=
  ((f.exists_φ1.choose_spec M x hx).2 t).trans (matVec_mul ..)

theorem S_φ1 {x : _ → M} (hx : mvec T.P.B x = 0) : mvec T'.S (mvec f.φ1 x) = mvec f.α (mvec T.S x) := by
  ext k
  rw [mv_S, f.ev_φ1 hx, f.comm1 M _ (T.P.ev_mem hx), funext (T.mv_S x)]

theorem D0_φ0 (x : I0 → M) : mvec T'.D0 (mvec f.φ0 x) = mvec f.φ1 (mvec T.D0 x) :=
  (T'.D0_eq (f.B_φ1 (T.B_D0 x))).2 fun t => by rw [f.ev_φ1 (T.B_D0 x), ev_D0, ← matVec_mul, ← matVec_mul, f.comm0]

theorem exists_U : ∃ U : Matrix (Fin T'.P.m ⊕ κ') (Fin T.P.m) R,
    T'.D1 * f.φ1 - fromRows (0 : Matrix (Fin T'.P.m) κ R) f.α * T.S = U * T.P.B :=
  exists_eq_mul fun M _ _ x hx => by
    rw [sub_mv, matVec_mul, matVec_mul, D1, mv_fromRows, mv_fromRows, f.B_φ1 hx, f.S_φ1 hx, zero_mv, sub_self]

def φ2 : Matrix (Fin T'.P.m ⊕ κ') (Fin T.P.m ⊕ κ) R := fromCols f.exists_U.choose (fromRows 0 f.α)

theorem D1_φ1 (x : _ → M) : mvec T'.D1 (mvec f.φ1 x) = mvec f.φ2 (mvec T.D1 x) := by
  rw [← matVec_mul, ← matVec_mul, φ2, D1.eq_1 T, fromCols_mul_fromRows, ← f.exists_U.choose_spec, sub_add_cancel]

theorem φ2_elim (y : κ → M) : mvec f.φ2 (Sum.elim (0 : Fin T.P.m → M) y) = Sum.elim (0 : Fin T'.P.m → M) (mvec f.α y) := by
  rw [φ2, mv_fromCols, Sum.elim_comp_inl, Sum.elim_comp_inr, mv_zero, zero_add, mv_fromRows, zero_mv]

end Hom
end FunctorComplex

variable {S : Type} [CommRing S] [Algebra R S] {Γ : Submonoid S} [Fintype a] [Fintype b] [Fintype c]

theorem exists_denom (y : Ideal S) [y.IsPrime] (C : Matrix a b (Localization.AtPrime y)) :
    ∃ t ∈ y.primeCompl, ∃ C' : Matrix a b S, C'.map (algebraMap S _) = t • C := by
  obtain ⟨t, h⟩ := IsLocalization.exist_integer_multiples_of_finite y.primeCompl fun i : a × b => C i.1 i.2
  choose C' h using h
  exact ⟨t, t.2, .of fun i j => C' (i, j), Matrix.ext fun i j => h (i, j)⟩

variable [IsDomain S]

theorem exists_split [DecidableEq b] {N : Matrix b a R} {D : Matrix c b R} (h0 : ∀ x : a → R, mvec D (mvec N x) = 0)
    (h : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → ∀ x : b → y.asIdeal.ResidueField, mvec D x = 0 → ∃ z, mvec N z = x) :
    ∃ t ∈ Γ, ∃ (C : Matrix b c S) (L : Matrix a b S), C * D.map (algebraMap R S) + N.map (algebraMap R S) * L = t • 1 := by
  let J : Ideal S :=
    { carrier := {t | ∃ (C : Matrix b c S) (L : Matrix a b S), C * D.map (algebraMap R S) + N.map (algebraMap R S) * L = t • 1}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := fun ⟨C, L, h⟩ ⟨C', L', h'⟩ => ⟨C + C', L + L', by
        rw [add_smul, ← h, ← h', Matrix.add_mul, Matrix.mul_add]; abel⟩
      smul_mem' := fun r _ ⟨C, L, h⟩ => ⟨r • C, r • L, by rw [smul_assoc, ← h]; simp⟩ }
  by_contra H
  obtain ⟨y, hy, hJ, hd⟩ := J.exists_le_prime_disjoint Γ (Set.disjoint_left.2 fun t h1 h2 => H ⟨t, h2, h1⟩)
  have : IsLocalHom (algebraMap (Localization.AtPrime y) y.ResidueField) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue (Localization.AtPrime y)))
  obtain ⟨C, L, e⟩ := ArtinSoluble.Bundle.exists_homotopy (algebraMap (Localization.AtPrime y) y.ResidueField)
    (D.map (algebraMap R _)) (N.map (algebraMap R _))
    (by rw [← Matrix.map_mul, show D * N = 0 from mv_ext fun x => by rw [matVec_mul, h0, zero_mv]]; simp)
    (by simpa only [mv_alg, matVec_map_algebraMap] using h ⟨y, hy⟩ fun t ht => Set.disjoint_right.1 hd ht)
  obtain ⟨t, ht, C', hC⟩ := exists_denom y C
  obtain ⟨t', ht', L', hL⟩ := exists_denom y L
  refine mul_mem ht ht' (hJ ⟨t' • C', t • L', Matrix.map_injective
    (IsLocalization.injective (Localization.AtPrime y) y.primeCompl_le_nonZeroDivisors) ?_⟩)
  have sm : ∀ {a b : Type} (t : S) (X : Matrix a b S), (t • X).map (algebraMap S (Localization.AtPrime y)) =
      t • X.map (algebraMap S _) := fun t X => Matrix.ext fun i j => map_smul (Algebra.linearMap S _) t (X i j)
  simp only [Matrix.map_add _ (map_add _), Matrix.map_mul, sm, hC, hL, Matrix.map_map, ← RingHom.coe_comp,
    ← IsScalarTower.algebraMap_eq, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← e]; simp [smul_smul, mul_comm]

variable [Module S M] [IsScalarTower R S M] (hM : ∀ t ∈ Γ, Bijective fun x : M => t • x)
include hM

theorem exact_of_points {N : Matrix b a R} {D : Matrix c b R} (h0 : ∀ x : a → R, mvec D (mvec N x) = 0)
    (h : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → ∀ x : b → y.asIdeal.ResidueField, mvec D x = 0 → ∃ z, mvec N z = x)
    (x : b → M) (hx : mvec D x = 0) : ∃ z, mvec N z = x := by
  classical
  obtain ⟨t, ht, C, L, e⟩ := exists_split h0 h
  have := congrArg (mvec · x) e
  simp only [add_mv, matVec_mul, matVec_map_algebraMap, hx, mv_zero, zero_add] at this
  choose z hz using fun i => (hM t ht).2 (mvec L x i)
  rw [← funext hz] at this
  replace this := (mulVec_comp₂ (DistribSMul.toLinearMap R M t) N z).symm.trans this
  exact ⟨z, funext fun i => (hM t ht).1 ((congrFun this i).trans (by simp [mvec, one_apply]))⟩

theorem surj_of_points {N : Matrix b a R}
    (h : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → Surjective (mvec (M := y.asIdeal.ResidueField) N)) :
    Surjective (mvec (M := M) N) := fun x =>
  exact_of_points hM (D := (0 : Matrix Empty b R)) (fun _ => zero_mv _) (fun y hy x _ => h y hy x) x (zero_mv _)

theorem inj_of_points {D : Matrix c b R}
    (h : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → ∀ x : b → y.asIdeal.ResidueField, mvec D x = 0 → x = 0)
    (x : b → M) (hx : mvec D x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := exact_of_points hM (N := (0 : Matrix b Empty R)) (D := D) (fun _ => by rw [zero_mv, mv_zero])
    (fun y hy x hx => ⟨0, by rw [h y hy x hx, mv_zero]⟩) x hx
  exact zero_mv z

end ArtinSoluble.R.ModelComparison₂
