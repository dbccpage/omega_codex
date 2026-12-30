import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionExistence.ProjectorDescent
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionExistence.PolynomialProjector
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.Projectors
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.LocalRings
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.Tr
open CategoryTheory Polynomial IsLocalRing
open ArtinAllFields.OperatorCalculus (tens RankAt)
open RankInduction₂ (Vec gen)
open Sh.AutomorphicLocus (Ext)
variable {U A R K : Type} {Ω : Type*} [Ring Ω] [CommRing U] [CommRing A] [CommRing R] [Field K] {j : ℤ}

theorem charZero [IsLocalRing A] {p : ℕ} (hp : (p : A) ∈ maximalIdeal A) (f : A →+* K) (ne : (p : K) ≠ 0) : CharZero K := by
  obtain h | ⟨q, ⟨pr⟩, _⟩ := CharP.exists' K
  · exact h
  obtain ⟨a, b, e⟩ := (pr.coprime_iff_not_dvd.2 (mt (CharP.cast_eq_zero_iff K q p).2 ne)).cast (R := A)
  have hq : (q : A) ∈ maximalIdeal A := fun u => by simpa using u.map f
  exact (add_mem (Ideal.mul_mem_left _ a hq) (Ideal.mul_mem_left _ b hp) (e ▸ isUnit_one)).elim

theorem exists_clear {P : Type*} [Monoid P] {g : U →+* K} (fr : ∀ t, ∃ a c, g c ≠ 0 ∧ g c * t = g a) (F : MonoidAlgebra K P) : ∃ z c, g c ≠ 0 ∧ mp g z = g c • F := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 1, by simp⟩
  | add _ _ i k =>
    obtain ⟨⟨z, c, n, e⟩, z', c', n', e'⟩ := And.intro i k
    exact ⟨c' • z + c • z', c * c', by simp [n, n'], by simp only [map_add, mp_smul, e, e', map_mul]; module⟩
  | single T t => obtain ⟨a, c, n, e⟩ := fr t; exact ⟨.single T a, c, n, by simp [e]⟩

variable (U Ω) in
structure Sys where
  cx : ∀ {R : Type} [CommRing R], (U →+* R) → ArtinAllFields.OperatorCalculus.Cx R
  op : ∀ {R : Type} [CommRing R] (y : U →+* R), Ω → (cx y ⟶ cx y)
  hom : ∀ {R : Type} [CommRing R] (y : U →+* R), ∃ ρ : Ω →+* End (cx y), ⇑ρ = op y
  ext : ∀ {A R : Type} [CommRing A] [CommRing R] (y : U →+* A) (φ : A →+* R), Ext (op y) (op (φ.comp y)) φ

namespace Sys
variable (C : Sys U Ω) (P : Subring Ω)

def ρ (y : U →+* R) : Ω →+* End (C.cx y) := (C.hom y).choose.copy (C.op y) (C.hom y).choose_spec.symm
theorem ext' (y : U →+* A) (φ : A →+* R) : Ext (fun T => C.ρ y T) (fun T => C.ρ (φ.comp y) T) φ := C.ext y φ

variable (j) in
def HasProjectorWithValues (y : U →+* R) (val : Ω → R) : Prop := ∃ e : Ω →₀ R, (∀ T ∈ e.support, T ∈ P) ∧
  ∃ c : Vec (C.cx y) j, c.IsProj (Finsupp.linearCombination R (C.op y) e) ∧ ∀ T, c.val (C.op y T) = val T
def act (y : U →+* R) (z : MonoidAlgebra U P) : C.cx y ⟶ C.cx y := z.coeff.sum fun T a => y a • C.op y T.1
theorem act_eq (y : U →+* R) (z) : C.act P y z = pol P (C.ρ y) (mp y z) := (pol_mp P (C.ρ y) y z).symm
variable (j) in
def CutsAt (𝔥 : Ideal U) (z : MonoidAlgebra U P) : Prop := ∀ (k : Type) [Field k] (y : U →+* k), RingHom.ker y = 𝔥 → Cut j (C.act P y z)

theorem cuts {y : U →+* K} (ch : CharZero K) {val} (h : C.HasProjectorWithValues j P y val) (mul : ∀ T T' : P, val (T.1 * T'.1) = val T.1 * val T'.1)
    (fr : ∀ T : P, ∃ a c, y c ≠ 0 ∧ y c * val T.1 = y a) : ∃ z, ev (fun T : P => val T.1) (mp y z) ≠ 0 ∧ C.CutsAt j P (RingHom.ker y) z := by
  have := RingHom.ker_isPrime y
  obtain ⟨k, _, g, frac, un⟩ : ∃ (k : Type) (_ : Field k) (g : U →+* k), (∀ t, ∃ a c, g c ≠ 0 ∧ g c * t = g a) ∧
      ∀ {K : Type} [Field K] (x : U →+* K), RingHom.ker x = RingHom.ker y → ∃ φ : k →+* K, φ.comp g = x :=
    ⟨FractionRing (U ⧸ RingHom.ker y), inferInstance, gen _, fun t => let ⟨a, c, n, e⟩ := RankInduction₂.ThetaCoefficients.exists_frac t; ⟨a, c, RankInduction₂.ThetaCoefficients.gen_eq_zero.not.2 n, e⟩, fun _ => ParallelLoci.RegularCompressions.exists_gen⟩
  obtain ⟨φ, rfl⟩ := un y rfl
  have := φ.charZero
  obtain ⟨e, su, c, pr, va⟩ := h
  replace va : ∀ T, cf c (C.ρ _ T) = val T := va
  obtain ⟨E, hE⟩ := exists_pol P (C.ρ (φ.comp g)) su
  obtain ⟨θ, hθ⟩ : ∃ θ : P →* k, (fun T : P => val T.1) = φ ∘ θ := by
    have this (T : P) : ∃ t, φ t = val T.1 := let ⟨a, c, n, e⟩ := fr T; ⟨(g c)⁻¹ * g a, by rw [map_mul, map_inv₀]; exact (inv_mul_eq_iff_eq_mul₀ n).2 e.symm⟩
    choose θ h using this
    exact ⟨⟨⟨θ, φ.injective (by simp [h, ← va, coefficient_one, -End.one_def])⟩, fun _ _ => φ.injective (by simp [h, mul])⟩, funext fun T => (h T).symm⟩
  have li (F) : MonoidAlgebra.lift k k P θ F = ev θ F := MonoidAlgebra.lift_apply ..
  obtain ⟨F, one, cu⟩ := descend (ext_pol P (C.ext' g φ)) (MonoidAlgebra.lift k k P θ) (c := c) (E := E) (by rw [hE]; exact pr)
    fun F => (cf_pol_eq_ev P va (mp φ F)).trans (by rw [hθ, ev_mp, li])
  obtain ⟨z, d, ne, eq⟩ := exists_clear frac F
  refine ⟨z, by rw [← mp_mp, hθ, ev_mp, eq, map_smul, ← li, one]; simpa using ne, fun _ _ x e => ?_⟩
  obtain ⟨ψ, rfl⟩ := un x e
  have this {i r} (h : RankAt (.id k) (pol P (C.ρ g) F) i r) : RankAt (.id _) (C.act P (ψ.comp g) z) i r := by
    rw [act_eq, ← mp_mp]
    refine (rank_ext (ext_pol P (C.ext' g ψ))).2 ((tens ψ).rankAt ?_)
    rw [eq, map_smul]
    exact (h.smul _).of_ker (by simp) fun _ u => u.map ψ
  exact ⟨this cu.1, fun i l => this (cu.2 i l)⟩

def IsTh (Th : Ω → U → U → Prop) (y : U →+* R) (val : Ω → R) : Prop := ∀ T ∈ P, ∀ α β, Th T α β → y β * val T = y α

theorem exists_true [IsLocalRing A] [IsLocalRing R] (art : IsArtinianRing A) {x : U →+* A} {y : U →+* R} {𝔥} (e : (maximalIdeal R).comap y = 𝔥) (le : (maximalIdeal A).comap x ≤ 𝔥)
    (ker : RingHom.ker x ≤ RingHom.ker y) {p : ℕ} (ch : (p : U) ∉ 𝔥) (pf : ∀ {Λ : Type} [CommRing Λ] (g : U →+* Λ), Sh.Perf (p : Λ) (C.cx g))
    {val : Ω → A} (has : ∃ c : Vec (C.cx x) j, ∀ T, c.val (C.op x T) = val T) (co : IsCoef (ev fun T : P => val T.1)) (Th)
    (th : IsTh P Th ((residue A).comp x) (residue A ∘ val)) (reg : ∀ T ∈ P, DefAt (Th T) 𝔥) {z} (cu : C.CutsAt j P 𝔥 z)
    (un : ∀ (k : Type) [Field k] (g : U →+* k) (θ), RingHom.ker g = 𝔥 → IsTh P Th g θ → ev (fun T : P => θ T.1) (mp g z) ≠ 0) :
    ∃ (v : Ω → R) (Q : R[X]), C.HasProjectorWithValues j P y v ∧ IsTh P Th ((residue R).comp y) (residue R ∘ v) ∧
      (∀ T T' r, (∀ a ∈ P, ∀ b ∈ P, val (a * T * b) = x r * val (a * T' * b)) → v T = y r * v T') ∧
      ∀ F F', ev (fun T : P => v T.1) (F * aeval (mp y z) Q * F') = ev (fun T : P => v T.1) F * ev (fun T : P => v T.1) F' := by
  obtain ⟨Λ, _, _, g, i, inj, rfl, cg, -, univ⟩ := exists_image (e ▸ inferInstance) x le
  obtain ⟨ψ, rfl⟩ := univ y e.le ker
  have ug {r} (h : r ∉ 𝔥) : IsUnit (g r) := not_not.1 fun u => h (cg.le u)
  have nil (a) (z : residue A (i a) = 0) : IsNilpotent a := (IsNilpotent.map_iff inj).1 (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 ((residue_eq_zero_iff _).1 z))
  have isTh {τ : Ω → Λ} (h : ∀ T ∈ P, residue A (i (τ T)) = residue A (val T)) {k : Type} [Field k] (f : Λ →+* k) : IsTh P Th (f.comp g) (f ∘ τ) := fun T m α β t => by
    have := ((nil (g β * τ T - g α) (by simp only [map_sub, map_mul, h T m]; exact sub_eq_zero.2 (th T m α β t))).map f).eq_zero
    rwa [map_sub, map_mul, sub_eq_zero] at this
  have this (T) (m : T ∈ P) : ∃ t, residue A (i t) = residue A (val T) := by
    obtain ⟨a, c, ne, t⟩ := reg T m
    obtain ⟨q, e⟩ := (ug ne).dvd (a := g a)
    have h := th T m a c t
    simp only [RingHom.comp_apply, e, RingHom.map_mul] at h
    exact ⟨q, (((ug ne).map i).map (residue A)).mul_left_cancel h.symm⟩
  choose! τ hτ using this
  obtain ⟨c, va⟩ := has
  replace cu := cu _ _ (ParallelLoci.RegularCompressions.ker_res cg)
  rw [act_eq, ← mp_mp] at cu
  have ex := ext_pol P (C.ext' g (residue Λ))
  obtain ⟨Q, c, pr, res, rel⟩ := exists_comp P inj nil (pf g) (map_natCast g p ▸ ug ch) (C.ext' g i) (c := c) va co (τ := fun T => τ T.1) (fun T => (hτ _ T.2).symm) (z := mp g z)
    (by rw [← residue_ne_zero_iff_isUnit, ← ev_mp, mp_mp]; exact (un _ _ _ (ParallelLoci.RegularCompressions.ker_res cg) (isTh hτ (residue Λ)) :))
    (Cut.cuts ⟨(rank_ext ex).1 cu.1, fun i l => (rank_ext ex).1 (cu.2 i l)⟩ (pf g) (map_natCast g p ▸ ug ch))
  obtain ⟨E, ex, eρ, eP⟩ := exists_ext P (C.ext' g ψ)
  obtain ⟨c', k⟩ := vec_ext ex c
  replace pr := (k _).2 pr
  have va (T) : cf c' (C.ρ _ T) = ψ (cf c (C.ρ g T)) := eρ T ▸ (k _).1
  rw [eP, mp_aeval, mp_mp] at pr
  refine ⟨fun T => ψ (cf c (C.ρ g T)), Q.map ψ, ?_, isTh res ((residue R).comp ψ), fun T T' r h => (congrArg ψ (rel T T' (g r) h)).trans (ψ.map_mul _ _), fun F F' => ?_⟩
  · obtain ⟨e, su, he⟩ := exists_sum P (C.ρ (ψ.comp g)) (aeval (mp (ψ.comp g) z) (Q.map ψ))
    rw [← he] at pr
    exact ⟨e, su, c', pr, va⟩
  · simp only [← cf_pol_eq_ev P va, map_mul]
    exact RankInduction₂.ThetaCoefficients.val_inner pr _ _

end ArtinAllFields.EF.Rat.ThinPolynomials.Tr.Sys
