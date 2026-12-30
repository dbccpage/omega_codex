import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.Rigidity
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Continuation
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField IsDedekindDomain Filter GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement Ideal Finset ComplexConjugate
open Complex (I)
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {ψ : Hecke F} {v : HeightOneSpectrum (𝓞 F)}

theorem values_regular (p : ψ.Primitive) : values ψ ∈ regular F := by
  obtain ⟨m, τ, ξ, h⟩ := ψ.exists_xi p
  obtain ⟨L, k, e⟩ := h.exists_E
  refine mem_regular (norm_values ψ) (fun s => k.isL.meromorphic s trivial) (fun s l => (k.isL.hasSum s l).tsum_eq.symm.trans (ψ.series_eq l)) ?_
  filter_upwards [eventually_all.2 fun w => eventually_ne_atTop (-(ψ.shift w).im)] with t high
  have den := Hecke.den_ne (s := t * I) (m := m) (τ := τ) (by simp)
  refine ⟨k.isL.analytic _ fun p => by simpa using p.re, div_ne_zero (right_ne_zero_of_mul ((e _).trans_ne (div_ne_zero (fun z => ?_) ?_))) den⟩
  · obtain ⟨ε, symm⟩ := h.symm
    have := e (1 + t * I)
    rw [symm] at this
    exact mul_ne_zero (pow_ne_zero m fun e => by simpa using congrArg Complex.re e) (k.ne_zero (by simp)) (this.trans (by simp [z]))
  refine mul_ne_zero (Complex.exp_ne_zero _) (prod_ne_zero_iff.2 fun w _ => prod_ne_zero_iff.2 fun i _ z => ?_)
  obtain ⟨n, z⟩ := Complex.Gammaℝ_eq_zero_iff.1 z
  exact high w (eq_neg_of_add_eq_zero_left (by simpa using congrArg Complex.im z))

theorem intNorm_sub_one {𝔪 : Ideal (𝓞 F)} {a : 𝓞 E} (h : a - 1 ∈ 𝔪.map (algebraMap _ (𝓞 E))) : Algebra.intNorm (𝓞 F) (𝓞 E) a - 1 ∈ 𝔪 := by
  let Ω := AlgebraicClosure F
  have e : algebraMap _ (𝓞 Ω) (Algebra.intNorm (𝓞 F) (𝓞 E) a) = ∏ σ : E →ₐ[F] Ω, RingOfIntegers.mapAlgHom σ a := RingOfIntegers.ext <|
    ((congrArg (algebraMap F Ω) (Algebra.algebraMap_intNorm (L := E) a)).trans (Algebra.norm_eq_prod_embeddings ..)).trans
      (map_prod (algebraMap (𝓞 Ω) Ω) (fun σ : E →ₐ[F] Ω => RingOfIntegers.mapAlgHom σ a) _).symm
  rw [← comap_map_eq_self_of_faithfullyFlat (B := 𝓞 Ω) 𝔪, Ideal.mem_comap, map_sub, ← Ideal.Quotient.eq, e, map_prod, map_one, map_one]
  refine prod_eq_one fun σ _ => Ideal.Quotient.eq.2 ?_
  simpa using map_le_of_le_comap (K := (𝔪.map (algebraMap _ (𝓞 Ω))).comap (RingOfIntegers.mapAlgHom σ)) (fun x m => by simpa using Ideal.mem_map_of_mem _ m) h

variable (E) in
def types : Submonoid (E → ℂ) where
  carrier := {f | ∃ t n, ∀ a ≠ 0, f a = Hecke.arch t n a}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := fun ⟨t, n, e⟩ ⟨t', n', e'⟩ => ⟨t + t', n + n', fun a z => by simp [Hecke.arch_add z, e a z, e' a z]⟩

theorem mem_types (t n) (σ : E →+* ℂ) : (fun a => Hecke.unitaryComplexCharacter t n (σ a)) ∈ types E := by
  have e (w : InfinitePlace E) (n a) : Hecke.arch (Pi.single w t) (Pi.single w n) a = Hecke.unitaryComplexCharacter t n (w.embedding a) := by
    rw [Hecke.arch_apply, Fintype.prod_eq_single w] <;> simp +contextual
  obtain h | h := InfinitePlace.embedding_mk_eq σ
  · exact ⟨_, _, fun a _ => by rw [e (.mk σ) n, h]⟩
  · exact ⟨_, _, fun a z => by rw [e (.mk σ) (-n), h, ComplexEmbedding.conjugate_coe_eq, Hecke.unitaryChar_conj (by simpa), neg_neg]⟩

variable (E ψ) in
theorem exists_norm : ∃ φ : Hecke E, φ.𝔪 = ψ.𝔪.map (algebraMap _ _) ∧ ∀ 𝔞, φ.χ 𝔞 = ψ.χ (relNorm (𝓞 F) 𝔞) := by
  obtain ⟨t, n, e⟩ : (∏ w : InfinitePlace F, fun a : E => Hecke.unitaryComplexCharacter (ψ.t w) (ψ.n w) (w.embedding (Algebra.norm F a))) ∈ types E := prod_mem fun w _ => by
    let := w.embedding.toAlgebra
    convert prod_mem fun (σ : E →ₐ[F] ℂ) (_ : σ ∈ univ) => mem_types (ψ.t w) (ψ.n w) (σ : E →+* ℂ) with a
    rw [Finset.prod_apply]
    exact (congrArg _ (Algebra.norm_eq_prod_embeddings F ℂ a)).trans
      (map_prod (⟨⟨Hecke.unitaryComplexCharacter (ψ.t w) (ψ.n w), Hecke.unitaryComplexCharacter_one⟩, fun _ _ => Hecke.unitaryComplexCharacter_mul⟩ : ℂ →* ℂ) ..)
  have c (𝔞 : Ideal (𝓞 E)) : IsCoprime 𝔞 (ψ.𝔪.map (algebraMap _ _)) ↔ IsCoprime (relNorm (𝓞 F) 𝔞) ψ.𝔪 := by
    simp only [isCoprime_iff_exists]
    exact ⟨fun ⟨a, m, b, k, e⟩ => ⟨_, intNorm_mem_spanNorm _ m, _, neg_mem (intNorm_sub_one (a := a) (by simpa [← e])), by ring⟩,
      fun ⟨a, m, b, k, e⟩ => ⟨_, Ideal.mem_comap.1 (relNorm_le_comap _ _ m), _, mem_map_of_mem _ k, by rw [← map_add, e, map_one]⟩⟩
  refine ⟨⟨ψ.χ.comp (relNorm _), _, map_ne_bot_of_ne_bot ψ.ne_bot, fun 𝔞 z k => ψ.norm_eq _ (mt relNorm_eq_bot_iff.1 z) ((c 𝔞).1 k),
    fun 𝔞 k => ψ.eq_zero _ (mt (c 𝔞).2 k), t, n, fun a z m => ?_⟩, rfl, fun _ => rfl⟩
  rw [← Hecke.arch_eq, ← e a (by simpa), MonoidWithZeroHom.comp_apply, relNorm_singleton, ψ.eq_arch (by simpa) (intNorm_sub_one m),
    RingOfIntegers.coe_eq_algebraMap, Algebra.algebraMap_intNorm (L := E), Finset.prod_apply]
  rfl

variable (F) in
def down (y : Power E) : Power F := (y.1.under (𝓞 F), ⟨y.1.asIdeal.inertiaDeg (𝓞 F) * y.2, mul_pos (inertiaDeg_pos ..) y.2.2⟩)

instance instLiesOverRingOfIntegersAsIdealUnder (u : HeightOneSpectrum (𝓞 E)) : u.asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨rfl⟩

theorem size_down (y : Power E) : size (down F y) = size y := (pow_mul ..).trans (congrArg (· ^ _) (absNorm_pow_inertiaDeg (y.1.under (𝓞 F)).asIdeal _))

def fibre (x : Power F) : Finset (Power E) := {y ∈ powers E (size x) | down F y = x}

@[simp] theorem mem_fibre {x : Power F} {y : Power E} : y ∈ fibre x ↔ down F y = x := by simpa [fibre] using by rintro rfl; rw [size_down]

variable (F) in
def push (a : Power E → ℂ) (x : Power F) : ℂ := ∑ y ∈ fibre x, y.1.asIdeal.inertiaDeg (𝓞 F) * a y

theorem push_mul (a : Power E → ℂ) (b : Power F → ℂ) : push F (a * b ∘ down F) = push F a * b :=
  funext fun x => (sum_congr rfl fun y m => by simp [mem_fibre.1 m, mul_assoc]).trans (sum_mul ..).symm

theorem push_regular {a : Power E → ℂ} : a ∈ regular E → push F a ∈ regular F := fun ⟨ℓ, Φ, m, h, c⟩ => by
  refine ⟨ℓ, Φ, m, fun s l => ⟨((h s l).1.tsum_fiberwise (down F)).congr_fun fun x => ?_, (h s l).2⟩, c⟩
  rw [show down F ⁻¹' {x} = (fibre x : Finset (Power E)) by ext; simp, Finset.tsum_subtype', term, push, sum_div]
  refine sum_congr rfl fun y m => ?_
  obtain rfl := mem_fibre.1 m
  rw [size_down, down, PNat.mk_coe, Nat.cast_mul, mul_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (inertiaDeg_pos ..).ne'), term]

theorem push_one (x : Power F) :
    push F (1 : Power E → ℂ) x = ∑ u : x.1.asIdeal.primesOver (𝓞 E) with u.1.inertiaDeg (𝓞 F) ∣ (x.2 : ℕ), (u.1.inertiaDeg (𝓞 F) : ℂ) := by
  refine sum_bij (fun y m => ⟨y.1.asIdeal, y.1.2, ⟨by rw [← mem_fibre.1 m]; rfl⟩⟩) (fun y m => ?_) (fun y m y' m' e => ?_) (fun u m => ?_) fun _ _ => mul_one _
  · obtain rfl := mem_fibre.1 m; exact mem_filter.2 ⟨mem_univ _, _, rfl⟩
  · replace e : y.1 = y'.1 := HeightOneSpectrum.ext congr($e.1)
    exact Prod.ext e (PNat.eq (by simpa [down, e, (inertiaDeg_pos ..).ne'] using congr(($((mem_fibre.1 m).trans (mem_fibre.1 m').symm).2 : ℕ))))
  obtain ⟨j, e⟩ := (mem_filter.1 m).2
  exact ⟨(⟨u.1, u.2.1, ne_bot_of_mem_primesOver x.1.ne_bot u.2⟩, ⟨j, pos_of_mul_pos_right (e ▸ x.2.pos) zero_le⟩),
    mem_fibre.2 (Prod.ext (HeightOneSpectrum.ext u.2.2.1.symm) (PNat.eq e.symm)), rfl⟩

theorem dvd_mem_waves {f : ℕ} (n : f ≠ 0) : (fun k : ℕ+ => if f ∣ k then (f : ℂ) else 0) ∈ waves := by
  obtain ⟨ζ, h⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ f := ⟨_, Complex.isPrimitiveRoot_exp f n⟩
  convert waves.sum_mem fun j (_ : j ∈ range f) => pow_mem (mem_waves (h.norm'_eq_one n)) j with k
  simp only [Finset.sum_apply, Pi.pow_apply, ← h.pow_eq_one_iff_dvd]
  split_ifs with e
  · simp [e]
  · rw [geom_sum_eq e, pow_right_comm, h.pow_eq_one]; simp

variable (E) in
theorem zeta_known (c : IsCoprime v.asIdeal ψ.𝔪) : push F (1 : Power E → ℂ) * values ψ ∈ known v := by
  choose N mod val using exists_norm (F := F) E
  replace val (ψ) : values (N ψ) = values ψ ∘ down F := funext fun y => by
    rw [values, val, relNorm_eq_pow_of_isMaximal _ (y.1.under (𝓞 F)).asIdeal, map_pow, ← pow_mul]; rfl
  obtain ⟨φ, p, -, -, -, e⟩ := (N ψ).exists_primitive
  refine ⟨mul_mem (a := fun k => push F (1 : Power E → ℂ) (v, k)) ?_ (mem_waves (ψ.norm_eq _ v.ne_bot c)), push F (values φ), fun η u => ?_, ?_⟩
  · convert waves.sum_mem fun (u : v.asIdeal.primesOver (𝓞 E)) (_ : u ∈ univ) => dvd_mem_waves (u.1.inertiaDeg_pos (𝓞 F)).ne' with k
    rw [push_one, sum_filter, Finset.sum_apply]
  · replace u : (N η).𝔪 = ⊤ := by rw [mod, u, Ideal.map_top]
    rw [← push_mul, ← val, ← values_mul]
    refine push_regular (values_regular ?_)
    simp only [Hecke.Primitive, Hecke.mul_𝔪, u, inf_top_eq]
    refine fun 𝔫 l h => p 𝔫 l fun a z c m => ?_
    have z' : (a : E) ≠ 0 := by simpa
    simpa [Hecke.arch_add z', (N η).eq_arch z (u ▸ trivial), Hecke.arch_ne_zero z'] using h a z c m
  have : ∀ᶠ w in pure v ⊔ cofinite, IsCoprime w.asIdeal ψ.𝔪 := ⟨c, (finite_factors ψ.ne_bot).subset fun w n => by_contra fun d =>
    n (isCoprime_iff_codisjoint.2 (w.isMaximal.out.not_le_iff_codisjoint.1 (mt dvd_iff_le.2 d)))⟩
  rw [← push_mul, one_mul, ← val]
  refine this.mono fun w c k => sum_congr rfl fun y m => ?_
  obtain rfl : y.1.under (𝓞 F) = w := congr($(mem_fibre.1 m).1)
  obtain ⟨a, m, b, k, one⟩ := isCoprime_iff_exists.1 c
  rw [values, values, e _ (isCoprime_iff_exists.2 ⟨algebraMap _ _ a, m, algebraMap _ _ b, (mod ψ).ge (Ideal.mem_map_of_mem _ k), by rw [← map_add, one, map_one]⟩)]

end FiniteCoverTheory.Forms.AllPrimesCuspForms
