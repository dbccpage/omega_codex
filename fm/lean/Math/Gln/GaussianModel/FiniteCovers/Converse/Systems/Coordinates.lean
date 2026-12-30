import Gln.GaussianModel.FiniteCovers.Converse.MatrixCoefficients
import Gln.GaussianModel.FiniteCovers.Converse.Systems.TranslateBases
import Gln.GaussianModel.FiniteCovers.Converse.Systems.RationalSystems

noncomputable section
namespace FiniteCoverTheory.Converse.Sides
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Packets Filter Module Submodule Set

variable {I G : Type} {Z : Flow} {γ : Z →ₜ* GalQ} {Fr : Nat.Primes → Z → Prop} {m w : ℕ} {u : GalQ → ℂ} {φ : Z → ℂ}

attribute [-simp] Ground.tower_toFrobenius

variable (γ Fr m) in
structure IsIntegerTrace (a : GalQ → ℤ_[2]) (b : Z → ℝ) : Prop where
  continuous : Continuous (rational a)
  rep : ∃ (R : Rep Z) (c : ℝ), R.a ≤ 2 * m ∧ ∀ z, b z = c * (R.tr z).re
  int : ∀ᶠ p in cofinite, ∀ θ, Fr p θ → (∃ k : ℤ, a (γ θ) = k ∧ b θ = k) ∧ ∃ k : ℤ, p.1 ^ m * a (γ θ)⁻¹ = k ∧ p.1 ^ m * b θ⁻¹ = k

theorem coords_of_traces {a : I → GalQ → ℤ_[2]} {b : I → Z → ℝ} {V : System ⊥ 2} {B : Submodule ℝ (Z → ℝ)} [FiniteDimensional ℝ B]
    (h : ∀ i, IsIntegerTrace γ Fr m (a i) (b i)) (unit : ∃ i σ, IsUnit (a i σ)) (pos : 0 < V.r)
    (ea : span ℚ_[2] (range fun (x : I × GalQ) σ => rational (a x.1) (σ * x.2)) = translates ⊤ V.f)
    (eb : span ℝ (range fun (x : I × Z) ζ => b x.1 (ζ * x.2)) = B) (rank : finrank ℚ_[2] (translates ⊤ V.f) = finrank ℝ B) :
    ∃ K : Coords γ Fr, K.m = m ∧ span ℝ (range fun i ζ => K.real ζ i) = B := by
  let f (x : I × GalQ) (σ) := a x.1 (σ * x.2)
  let g (x : I × Z) (ζ) := b x.1 (ζ * x.2)
  replace ea : span ℚ_[2] (range (rational ∘ f)) = _ := ea
  obtain rfl : span ℝ (range g) = B := eb
  have : FiniteDimensional ℚ_[2] (span ℚ_[2] (range (rational ∘ f))) := ea ▸ finite_translates emb (f := V.f) (by simpa using! V.isChar emb)
  obtain ⟨x, ix, sx⟩ := exists_basis_adic f (ea ▸ rank)
  obtain ⟨y, iy, sy⟩ := exists_basis_field g rfl
  obtain ⟨cx, ex⟩ := exists_coordinates ix sx
  obtain ⟨cy, ey⟩ := exists_coordinates iy sy
  have vx (i) := (ex i _).2 rfl
  have vy (i) := (ey i _).2 rfl
  choose R c le e using fun i => (h i).rep
  have cont (i) : Continuous (b i) := by rw [funext (e i)]; fun_prop
  let P (i) : Push γ Fr m (fun σ j => f (x j) σ) fun ζ j => g (y j) ζ := {
    adic := ⟨fun σ => cx (i, σ), continuous_pi fun j => continuous_induced_rng.2 <| (continuous_apply j).comp <|
      continuous_coords (c := fun σ => rational (cx (i, σ))) (independent_rational.2 ix) fun τ =>
        ((h i).continuous.comp (continuous_const_mul τ)).congr fun σ =>
          (congrArg PadicInt.Coe.ringHom (vx (i, σ) τ).symm).trans (RingHom.map_dotProduct ..)⟩
    real := ⟨fun z => cy (i, z), continuous_coords iy fun ζ => ((cont i).comp (continuous_const_mul ζ)).congr fun z => (vy (i, z) ζ).symm⟩
    w := (R i).a
    w_le := le i
    weight z t := (ey _ _).1 fun ζ => by
      rw [dotProduct_smul, ContinuousMap.coe_mk, vy]
      simp only [g, e, ← mul_assoc, tr_real, Complex.re_ofReal_mul, smul_eq_mul]; ring
    int := (h i).int.mono fun p k θ c => (k θ c).1.imp fun k e z => by simp only [ContinuousMap.coe_mk, vx, vy]; simpa [f, g] using e
    inv := (h i).int.mono fun p k θ c => (k θ c).2.imp fun k e z => by simp only [ContinuousMap.coe_mk, vx, vy]; simpa [f, g] using e }
  refine ⟨⟨_, m, ⟨fun σ j => f (x j) σ, continuous_pi fun j => continuous_induced_rng.2 ((h (x j).1).continuous.comp (continuous_mul_const (x j).2))⟩,
    ⟨fun ζ j => g (y j) ζ, by fun_prop⟩, fun σ => ?_, ?_, exists_level V pos fun j => ea.le (subset_span ⟨x j, rfl⟩),
    exists_lie _ (fun j => le (y j).1) _ _ fun _ _ => e .., fun j => ⟨P (x j).1, (x j).2, (ex _ _).1 (by simp)⟩,
    fun j => ⟨P (y j).1, (y j).2, (ey _ _).1 (by simp)⟩⟩, rfl, sy⟩
  · obtain ⟨i, τ, unit⟩ := unit
    have : IsUnit (f (i, σ⁻¹ * τ) σ) := by simpa [f]
    rw [← vx] at this
    obtain ⟨j, -, k⟩ := IsLocalRing.exists_of_isUnit_sum this
    exact ⟨j, isUnit_of_mul_isUnit_left k⟩
  · exact (exists_points (independent_rational.2 ix)).imp fun _ k => independent_rational.1 k

theorem exists_primitive (f : I → ℚ_[2]) (le : ∀ i, ‖f i‖ ≤ 1) (ne : ∃ i, f i ≠ 0) :
    ∃ (c : ℕ) (a : I → ℤ_[2]), (∃ i, IsUnit (a i)) ∧ ∀ i, f i = 2 ^ c * a i := by
  obtain ⟨g, rfl⟩ : ∃ g, rational g = f := ⟨fun i => ⟨_, le i⟩, rfl⟩
  obtain ⟨j, n, least⟩ := exists_minimalFor_of_wellFoundedLT (g · ≠ 0) (fun i => (g i).valuation) (by simpa using ne)
  have this (i) : ((2 : ℕ) : ℤ_[2]) ^ (g j).valuation ∣ g i := by
    by_cases z : g i = 0
    · simp [z]
    · exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation _ z _).2 ((le_total ..).elim id (least z)))
  choose a e using this
  refine ⟨(g j).valuation, a, ⟨j, PadicInt.unitCoeff n, ?_⟩, fun i => by simpa using! congrArg PadicInt.Coe.ringHom (e i)⟩
  exact mul_left_cancel₀ (by simp) ((mul_comm ..).trans ((PadicInt.unitCoeff_spec n).symm.trans (e j)))

theorem exists_int {c : ℕ} {x : ℤ_[2]} {y : ℝ} {k : ℤ} (h : emb (2 ^ c * x) = k) (e : (2 ^ c * y : ℂ) = k) : ∃ k : ℤ, x = k ∧ y = k := by
  replace h : 2 ^ c * x = k := Subtype.val_injective (emb.injective (by simpa using! h))
  obtain ⟨k, rfl⟩ := (PadicInt.pow_p_dvd_int_iff (p := 2) c k).1 ⟨x, h.symm⟩
  exact ⟨k, by simpa using h, Complex.ofReal_injective (by simpa using e)⟩

open scoped ComplexOrder in
theorem trace_mem_translates [Group G] {d} (π : G →* Matrix.unitaryGroup (Fin d) ℂ) (A) :
    (fun g => ((π g).1 * A : Matrix (Fin d) (Fin d) ℂ).trace) ∈ translates ⊤ fun g => (π g).1.trace := by
  let ρ := (Submonoid.subtype _).comp (π.comp (⊤ : Subgroup G).subtype)
  have star (a) : ∃ b, alg ρ b = star (alg ρ a) := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ h k => obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k; exact ⟨a + b, by simp [h, k]⟩
    | single g c => exact ⟨.single g⁻¹ (star c), by simp [ρ]⟩
  have tight : Tight ρ := fun a z => Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 <|
    let ⟨b, e⟩ := star a; by simpa only [e] using! entry_eq_zero.1 z b
  have := tight_iff.1 tight A
  rwa [char_eq (f := fun g => (π g).1.trace) (by simp) fun _ => by rfl,
    entry_eq ρ (f := fun g => ((π g).1 * A).trace) (by simp) fun _ => by rfl] at this

def exponentialCharacter₃ (p : ℂ × ℂ) (s : ℂ) : ℂ := Complex.exp (p.1 * s + p.2 * star s)

theorem translate_mem_waves (h : φ ∈ colours Z) {ι : ℂˣ →ₜ* Z} {X : Multiset (ℂ × ℂ)}
    (e : ∀ s, scale w (ι (expUnit s)) * φ (ι (expUnit s)) = (X.map (exponentialCharacter₃ · s)).sum) (z) :
    (fun s => scale w (ι (expUnit s) * z) * φ (ι (expUnit s) * z)) ∈ span ℂ (exponentialCharacter₃ '' {p | p ∈ X}) := by
  have key : translates ⊤ (fun u => φ (ι u)) ≤
      (span ℂ (exponentialCharacter₃ '' {p | p ∈ X})).comap (.mulLeft ℂ (fun s => scale w (ι (expUnit s))) ∘ₗ .funLeft ℂ ℂ expUnit) :=
    translates_le.2 <| expUnit_surjective.forall.2 fun t _ => by
      refine (smul_mem_iff (span ℂ _) (show scale w (ι (expUnit t)) ≠ 0 by simp [scale_apply])).1 ?_
      convert multiset_sum_mem (X.map fun p => exponentialCharacter₃ p t • exponentialCharacter₃ p)
        (Multiset.forall_mem_map_iff.2 fun p m => smul_mem _ _ (subset_span (R := ℂ) (s := exponentialCharacter₃ '' {p | p ∈ X}) ⟨p, m, rfl⟩)) using 1
      ext s
      refine .trans ?_ ((e (t + s)).trans ?_)
      · rw [add_comm, expUnit_add]; simp; ring
      · simp [Pi.multiset_sum_apply, Function.comp_def, exponentialCharacter₃, ← Complex.exp_add, mul_add, add_add_add_comm]
  obtain ⟨d, π, -, rfl⟩ := exists_unitary h
  convert smul_mem _ (scale w z) (mem_comap.1 (key (trace_mem_translates (π.comp ι).1 (π z).1))) using 1
  ext s; simp [mul_left_comm, mul_assoc]

variable {L : Lin} [World L] [Sheaves L] [Places L] {S : Stage L Z}

def IsBound (S : Stage L Z) (m w : ℕ) (u : GalQ → ℂ) : Prop := w ≤ 2 * m ∧ ∀ᶠ p in cofinite, ∀ θ, S.T.InClass p θ → ∃ k : ℤ, p ^ m * u (S.T.galois θ)⁻¹ = k

theorem IsPair.isBound (h : IsPair S w u φ) (le : w ≤ m) : IsBound S m w u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  exact ⟨by omega, h.int.mono fun p k θ c => let ⟨k, _, _, e, _⟩ := k θ c; ⟨p ^ n * k, by simp [pow_add, mul_assoc, e]⟩⟩

theorem isBound_tate {n : ℕ} (le : n ≤ m) : IsBound S m (2 * n) (cycloPow emb n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' le
  refine ⟨by omega, IsPair.odd.mono fun p o θ c => ⟨p ^ j, ?_⟩⟩
  rw [map_inv]; simp [Operations.cyclo_frob p.2 o (isFrobMod_of_inClass c), pow_add, p.2.ne_zero]

theorem IsPair.isIntegerTrace (h : IsPair S w u φ) (bound : IsBound S m w u) {c : ℕ} {a} {b : Z → ℝ} (cont : Continuous (rational a))
    (ea : ∀ σ, emb (2 ^ c * a σ) = u σ) (eb : ∀ z, 2 ^ c * b z = scale w z * φ z) : IsIntegerTrace S.T.galois S.T.InClass m a b := by
  obtain ⟨R, rfl, e⟩ := exists_rep h.colour w
  refine ⟨cont, ⟨R, (2 ^ c)⁻¹, bound.1, fun z => ?_⟩, ?_⟩
  · rw [e, Pi.mul_apply, ← eb, ← Complex.re_ofReal_mul]; push_cast; simp [-Complex.mul_re]
  filter_upwards [h.int, bound.2] with p int inv θ frob
  obtain ⟨k, x, y, x', y'⟩ := int θ frob
  obtain ⟨j, inv⟩ := inv θ frob
  have same := mul_left_cancel₀ (pow_ne_zero _ (mod_cast p.2.ne_zero)) (x'.trans y'.symm)
  refine ⟨exists_int ((ea _).trans x) ((eb _).trans y), exists_int (c := c) (k := j) ?_ ?_⟩
  · rw [← inv, ← ea]; simp [mul_left_comm]
  · rw [← inv, same, ← eb]; push_cast; ring

theorem exists_coords [Fintype I] {w : I → ℕ} {u : I → GalQ → ℂ} {φ : I → Z → ℂ} {X : I → Multiset (ℂ × ℂ)} {ι : ℂˣ →ₜ* Z}
    (h : ∀ i, IsPair S (w i) (u i) (φ i)) (bound : ∀ i, IsBound S m (w i) (u i)) (ne : ∑ i, X i ≠ 0)
    (e : ∀ i s, scale (w i) (ι (expUnit s)) * φ i (ι (expUnit s)) = ((X i).map (exponentialCharacter₃ · s)).sum) :
    ∃ K : Coords S.T.galois S.T.InClass, K.m = m ∧ K.HasCharacters ι (∑ i, X i) := by
  choose f trace ef using fun i => isSystem_iff.1 (h i).system
  obtain ⟨V, eV⟩ := (IsSystem.sum (s := .univ) (H := ⊤) isOpen_univ fun i _ => (h i).system).exists_rational
  have sum : V.f = ∑ i, f i := funext fun σ => emb.injective ((congrFun eV σ).trans (by simp [← ef]))
  have one : V.f 1 ≠ 0 := fun z => ne <| Multiset.card_eq_zero.1 <| Nat.cast_eq_zero (R := ℂ) |>.1 <| by
    have this (i) : u i 1 = (X i).card := by
      rw [← (h i).system.isChar.cast_dim, (h i).agrees.dim_eq, (isChar_of_mem (h i).colour).cast_dim]; simpa [exponentialCharacter₃] using e i 0
    simpa [System.char, z, this] using (congrFun eV 1).symm
  obtain ⟨c, a, ⟨x, unit⟩, ea⟩ := exists_primitive (fun x : I × GalQ => f x.1 x.2) (fun ⟨i, σ⟩ =>
    (Densities.chebotarev (trace i).small.choose_spec).induction (P := (‖f i ·‖ ≤ 1))
      (fun σ ⟨_, _, h, k⟩ => let ⟨a, e, _⟩ := h σ k; e ▸ Padic.norm_int_le_one a) (isClosed_le (trace i).continuous.norm continuous_const) σ)
    (by contrapose! one; simpa [sum] using Finset.sum_eq_zero fun i _ => one (i, 1))
  let b (i z) := (scale (w i) z * φ i z).re / 2 ^ c
  have eb (i z) : 2 ^ c * b i z = scale (w i) z * φ i z := by rw [Complex.ofReal_div, (h i).real]; simp [mul_div_cancel₀]
  have adic (i) : (2 ^ c : ℚ_[2]) • rational (fun σ => a (i, σ)) = f i := funext fun σ => (ea (i, σ)).symm
  have real (i) : along Complex.ofRealHom ((2 ^ c : ℝ) • b i) = ⇑(scale (w i)) * φ i := funext fun z => by simp [← eb]
  have char (i) := real i ▸ (isChar_of_mem (h i).colour).twist (scale (w i))
  let F := ∑ i, (2 ^ c : ℝ) • b i
  have eF : along Complex.ofRealHom F = ∑ i, ⇑(scale (w i)) * φ i := by simp only [F, map_sum, real]
  have value (z) : F z = ∑ i, scale (w i) z * φ i z := by simpa using congrFun eF z
  have whole : IsChar ⊤ (along Complex.ofRealHom F) := by rw [map_sum]; exact .sum fun i _ => char i
  have := finite_translates _ whole
  obtain ⟨K, rfl, k⟩ := coords_of_traces (V := V) (a := fun i σ => a (i, σ)) (B := translates ⊤ F)
    (fun i => (h i).isIntegerTrace (bound i) (((trace i).continuous.div_const (2 ^ c)).congr (by simp [← adic]))
      (fun σ => by rw [← ef, ← ea]; rfl) (eb i)) ⟨_, _, unit⟩ (Nat.pos_of_ne_zero (by simpa [Proof.f_one] using one))
    ((span_summands emb (c := 2 ^ c) (f := fun i => rational fun σ => a (i, σ)) (by simp) fun i => by
      rw [adic, ef]; exact (h i).system.isChar).trans (by simp only [adic, sum])) (span_summands _ (by simp) char) (by
      rw [← finrank_translates_along emb, ← finrank_translates_along Complex.ofRealHom, eF, show along emb V.f = _ from eV]
      have := finrank_eq (sum_mem (t := .univ) fun i _ => (h i).mem_sums)
      rwa [Prod.fst_sum, Prod.snd_sum] at this)
  refine ⟨K, rfl, F, fun g z => ?_, k.trans (translates_top F), fun s => ?_, fun z => ?_⟩
  · simpa [mul_assoc] using whole.mem_classes.2 g trivial (z * g⁻¹)
  · simp only [value, e]
    exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (exponentialCharacter₃ · s))) X _).symm
  · simp only [value]
    rw [← Finset.sum_fn]
    exact sum_mem fun i m => span_mono (image_mono fun p k => Multiset.mem_sum.2 ⟨i, m, k⟩) (translate_mem_waves (h i).colour (e i) z)

end FiniteCoverTheory.Converse.Sides
