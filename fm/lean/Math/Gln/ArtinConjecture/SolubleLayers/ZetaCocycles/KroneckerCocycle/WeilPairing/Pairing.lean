import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.ThetaDerivatives
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction

noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.WeilPairingLegendre
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n J : Type} [Fintype n] [Fintype J] {q : ℕ}

def div (L : Submodule ℤ (J → ℂ)) (q : ℕ) : Submodule ℤ (J → ℂ) := L.comap (q • .id)

theorem exists_weil {ι : ℂ →+* ℂ_[p]} {L : Submodule ℤ (J → ℂ)} (c : Chart ι L) (s : ↑(div L q) ⊆ c.tube) (f g : Module.End ℂ (J → ℂ))
    (hf : ∀ a ∈ L, f a ∈ L) (hg : ∀ a ∈ L, g a ∈ L) : ∃ G, Fn ι L (div L q) G ∧ ∀ z ∈ div L q, G z = ex (q * (herm c.H (f z) (g z)).im) := by
  have dv : ∀ {f : Module.End ℂ (J → ℂ)}, (∀ a ∈ L, f a ∈ L) → ∀ {z}, z ∈ div L q → q • f z ∈ L := fun h _ hz => by rw [← map_nsmul]; exact h _ hz
  have half : ∀ f g : Module.End ℂ (J → ℂ), (∀ a ∈ L, f a ∈ L) → (∀ a ∈ L, g a ∈ L) → ∃ d : Chart ι L, ↑(div L q) ⊆ d.tube ∧
      (∀ z, d.θ z = c.θ z * c.θ (f z + q • g z) * c.θ (0 + q • f z) * c.θ (g z)) ∧ ∀ z w, herm d.H z w =
        herm c.H z w + herm c.H (f z + q • g z) (f w + q • g w) + herm c.H (q • f z) (q • f w) + herm c.H (g z) (g w) := fun f g hf hg => by
    have m1 : ∀ a ∈ L, (f + q • g) a ∈ L := fun a h => add_mem (hf a h) (nsmul_mem (hg a h) q)
    have m2 : ∀ a ∈ L, (q • f) a ∈ L := fun a h => nsmul_mem (hf a h) q
    obtain ⟨d1, a1, b1, t1, -⟩ := exists_pull c c _ m1
    obtain ⟨d2, a2, b2, t2, -⟩ := exists_pull d1 c _ m2
    obtain ⟨d3, a3, b3, t3, -⟩ := exists_pull d2 c _ hg
    exact ⟨d3, fun z h => t3 z (t2 z (t1 z (s h) (s (dv m1 h))) (s (dv m2 h))) (s (dv hg h)),
      fun z => by rw [a3, a2, a1, zero_add]; rfl, fun z w => by rw [b3, b2, b1]; rfl⟩
  obtain ⟨d, -, a, b⟩ := half f g hf hg
  obtain ⟨d', t, a', b'⟩ := half g f hg hf
  have e : d.H = d'.H := form_ext fun z w => by simp only [b, b', herm_add_left, herm_add_right, herm_nsmul_left, herm_nsmul_right]; ring
  refine ⟨d.θ / d'.θ, ⟨d', d.θ, t, e ▸ d.int, fun _ _ => rfl⟩, fun z hz => (div_eq_iff (d'.tube_subset_gen (t hz))).2 ?_⟩
  have : Complex.exp (π * herm c.H (f z) (q • g z)) = ex (q * (herm c.H (f z) (g z)).im) * Complex.exp (π * herm c.H (g z) (q • f z)) := by
    rw [ex, ← Complex.exp_add, herm_nsmul_right, herm_nsmul_right, herm_swap c.pol.pos.1 (f z) (g z), Complex.star_def]
    have := Complex.sub_conj (herm c.H (f z) (g z)); push_cast at this
    congr 1; linear_combination π * q * this
  simp only [a, a', theta_add_period c.int.mem (dv hf hz), theta_add_period c.int.mem (dv hg hz), Complex.exp_add, this, herm_zero_left]
  ring

open scoped MatrixOrder in
theorem exists_posDef {H₀ H : Matrix J J ℂ} (h₀ : H₀.PosDef) (h : H.IsHermitian) : ∃ m : ℕ, m ≠ 0 ∧ (m • H₀ + H).PosDef := by
  classical
  obtain ⟨s, hs⟩ := (Matrix.finite_real_spectrum (A := H)).bddBelow
  obtain ⟨r, r0, hr⟩ := (((Matrix.finite_real_spectrum (A := H₀)).eventually_all (l := 𝓝 (0 : ℝ))).2
    fun x hx => eventually_le_nhds (h₀.isStrictlyPositive.spectrum_pos hx)).exists_gt
  obtain ⟨m, hm⟩ := exists_lt_nsmul r0 |s|
  have a := Matrix.le_iff.1 (add_le_add (nsmul_le_nsmul_right (algebraMap_le_of_le_spectrum hr h₀.1) m) (algebraMap_le_of_le_spectrum hs h))
  rw [← map_nsmul, ← map_add, Algebra.algebraMap_eq_smul_one] at a
  refine ⟨m, by rintro rfl; exact (abs_nonneg s).not_gt (by simpa using hm), ?_⟩
  simpa only [add_sub_cancel] using (PosDef.one.smul (show 0 < m • r + s by linarith [neg_abs_le s])).add_posSemidef a

theorem mem_std {x : n → k} : emb X.Φ x ∈ stdLat X.Φ n ↔ ∀ i, IsIntegral ℤ (x i) :=
  ⟨fun ⟨y, e⟩ i => congrFun (X.emb_injective e) i ▸ (y i).2, fun h => ⟨fun i => ⟨x i, h i⟩, rfl⟩⟩

theorem forall_std {P : (n × X.Φ → ℂ) → Prop} (h : ∀ x : n → k, (∀ i, IsIntegral ℤ (x i)) → P (emb X.Φ x)) : ∀ a ∈ stdLat X.Φ n, P a :=
  fun _ ⟨y, e⟩ => e ▸ h _ fun i => (y i).2

theorem mem_div {x : n → k} {r : ℕ} (h : ∀ i, IsIntegral ℤ ((p : k) ^ r * x i)) : emb X.Φ x ∈ div (stdLat X.Φ n) (p ^ r) := by
  change p ^ r • emb X.Φ x ∈ stdLat X.Φ n
  rw [← map_nsmul, mem_std]; simpa using h

theorem exists_unit_div {H} (h : IsPol (stdLat X.Φ n) H) (r : ℕ) :
    ∃ c : Chart X.ι (stdLat X.Φ n), c.H = 2 • H ∧ ↑(div (stdLat X.Φ n) (p ^ r)) ⊆ c.tube := by
  let T := div (stdLat X.Φ n) (p ^ r)
  have := finite_quot (T := T) h.lat.fg (NeZero.ne (p ^ r)) fun _ h => h
  choose x hx using fun a : T ⧸ (stdLat X.Φ n).comap T.subtype => (Set.ext_iff.1 X.isLevel_std.tors a.out.1).1 ⟨_, NeZero.ne (p ^ r), a.out.2⟩
  obtain ⟨c, e, t⟩ := X.exists_unit_two X.isLevel_std.tors h (finite_range x).toFinset
  refine ⟨c, e, fun z hz => ?_⟩
  let a : T ⧸ (stdLat X.Φ n).comap T.subtype := Submodule.Quotient.mk ⟨z, hz⟩
  simpa [hx] using c.add_mem_tube (t (x a) (by simp)) (Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 a.out_eq.symm))

theorem fn_one (r : ℕ) : Fn X.ι (stdLat X.Φ n) (div (stdLat X.Φ n) (p ^ r)) 1 :=
  let ⟨c, _, s⟩ := exists_unit_div X (X.exists_pol (X.isLevel_std (n := n)).lat X.isLevel_std.tors).choose_spec r
  .of_isFn (c.isFn_const (a := 1) (by simp)) s

theorem trace_eq (y : k) : (Algebra.trace ℚ k y : ℝ) = 2 * ∑ σ : X.Φ, (σ.1 y).re := by
  have := congrArg Complex.re ((trace_eq_sum_embeddings ℂ (K := ℚ) (x := y)).trans ((RingHom.equivRatAlgHom k ℂ).sum_comp _).symm)
  rw [Complex.re_sum, ← X.Φ.sum_add_sum_compl] at this
  rw [X.Φ.sum_coe_sort fun σ => (σ y).re, two_mul]
  exact this.trans (congrArg _ (Finset.sum_bijective _ (ComplexEmbedding.involutive_conjugate k).bijective (by simp [X.type]) fun _ _ => rfl))

theorem trace_int {y : k} (h : IsIntegral ℤ y) : ∃ m : ℤ, Algebra.trace ℚ k y = m := ⟨_, (Algebra.coe_trace_int ⟨y, h⟩).symm⟩

def etr : AddChar k ℂ := ⟨fun y => ex (Algebra.trace ℚ k y : ℚ), by simp, by simp [ex_add]⟩

theorem etr_eq_one_of_isIntegral {y : k} (h : IsIntegral ℤ y) : etr y = 1 := ex_eq_one.2 ((trace_int h).imp fun _ e => by simp [e])

include X in
theorem exists_conj : ∃ c : k →+* k, ∀ (σ : k →+* ℂ) y, σ (c y) = star (σ y) :=
  have := X.isCM; ⟨IsCMField.complexConj k, IsCMField.complexEmbedding_complexConj k⟩

theorem exists_pairing (r : ℕ) : ∃ G, Fn X.ι (stdLat X.Φ (Fin 2)) (div (stdLat X.Φ (Fin 2)) (p ^ r)) G ∧ ∀ x y y' : k,
    IsIntegral ℤ ((p : k) ^ r * x) → IsIntegral ℤ ((p : k) ^ r * y) → (∀ σ : k →+* ℂ, σ y' = star (σ y)) →
      G (emb X.Φ ![x, y]) = etr (p ^ r * x * y') := by
  obtain ⟨cj, hc⟩ := exists_conj X
  obtain ⟨u, v, uv⟩ := ((Nat.coprime_primes Nat.prime_two Fact.out).2 X.odd.symm).isCoprime.pow (m := 2) (n := r)
  let H : Matrix (Fin 2 × X.Φ) (Fin 2 × X.Φ) ℂ := blockDiagonal fun _ => !![0, 4 * u * Complex.I; -(4 * u * Complex.I), 0]
  have im : ∀ x y, (herm H (emb X.Φ x) (emb X.Φ y)).im = 2 * u * (Algebra.trace ℚ k (x 0 * cj (y 1) - x 1 * cj (y 0)) : ℝ) := fun x y => by
    rw [trace_eq X, herm, dotProduct, Fintype.sum_prod_type_right, Complex.im_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [H, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, emb, hc]; ring
  obtain ⟨H₀, h₀⟩ := X.exists_pol (X.isLevel_std (n := Fin 2)).lat X.isLevel_std.tors
  obtain ⟨m, m0, pos⟩ := exists_posDef h₀.pos (H := H) ((blockDiagonal_conjTranspose _).trans (congrArg _ (by
    ext _ i j; fin_cases i <;> fin_cases j <;> simp)))
  obtain ⟨c, e, s⟩ := exists_unit_div X ⟨h₀.lat, pos, forall_std X fun x hx => forall_std X fun y hy => by
    obtain ⟨a, ha⟩ := (h₀.nsmul m0).even _ ((mem_std X).2 hx) _ ((mem_std X).2 hy)
    obtain ⟨b, hb⟩ := trace_int (((hx 0).mul (map_isIntegral_int cj (hy 1))).sub ((hx 1).mul (map_isIntegral_int cj (hy 0))))
    exact ⟨a + u * b, by rw [herm_add, Complex.add_im, ha, im, hb]; push_cast; ring⟩⟩ r
  obtain ⟨c', e', s'⟩ := exists_unit_div X (h₀.nsmul m0) r
  let f (i : Fin 2) : Module.End ℂ (Fin 2 × X.Φ → ℂ) := LinearMap.mulLeft ℂ fun a => if a.1 = i then 1 else 0
  have fe : ∀ i x, f i (emb X.Φ x) = emb X.Φ fun j => if j = i then x j else 0 := fun i x => by
    ext a; by_cases h : a.1 = i <;> simp [f, emb, h]
  have hf : ∀ i, ∀ a ∈ stdLat X.Φ (Fin 2), f i a ∈ stdLat X.Φ (Fin 2) := fun i => forall_std X fun x hx => by
    rw [fe, mem_std]; intro j; split_ifs; exacts [hx j, isIntegral_zero]
  obtain ⟨G, hG, val⟩ := exists_weil c s _ _ (hf 0) (hf 1)
  obtain ⟨G', hG', val'⟩ := exists_weil c' s' _ _ (hf 1) (hf 0)
  refine ⟨_, hG.mul hG', fun x y y' hx hy hy' => ?_⟩
  obtain rfl : y' = cj y := (Classical.arbitrary (k →+* ℂ)).injective (by rw [hy', hc])
  have mem := mem_div X (x := ![x, y]) (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have one := etr_eq_one_of_isIntegral ((hx.mul (map_isIntegral_int cj hy)).zsmul v)
  rw [show p ^ r * x * cj y = (4 * u * p ^ r) • (x * cj y) + v • (p ^ r * x * cj (p ^ r * y)) by
    have := congrArg (Int.cast : ℤ → k) uv; simp at this ⊢; linear_combination -(p ^ r * x * cj y) * this,
    AddChar.map_add_eq_mul, one, mul_one, Pi.mul_apply, val _ mem, val' _ mem, ← ex_add, herm_swap c'.pol.pos.1, e, smul_add, ← e', two_nsmul]
  refine congrArg ex ?_
  rw [map_zsmul]; simp [fe, im]; ring

def pt : k →+ Unit × X.Φ → ℂ := (emb X.Φ).comp (Pi.constAddMonoidHom Unit k)

open Classical in
def inj (i : n) : (Unit × X.Φ → ℂ) →ₗ[ℂ] n × X.Φ → ℂ := .pi fun a => if a.1 = i then .proj ((), a.2) else 0

theorem inj_pt [DecidableEq n] (i : n) (y : k) : inj X i (pt X y) = emb X.Φ (Pi.single i y) := by
  ext a; by_cases h : a.1 = i <;> simp [inj, pt, emb, h]

theorem pt_mem {y : k} : pt X y ∈ stdLat X.Φ Unit ↔ IsIntegral ℤ y := (mem_std X (x := fun _ => y)).trans (forall_const _)

theorem forall_pt {P : (Unit × X.Φ → ℂ) → Prop} (h : ∀ y : k, IsIntegral ℤ y → P (pt X y)) : ∀ a ∈ stdLat X.Φ Unit, P a :=
  forall_std X fun _ hx => h _ (hx ())

theorem exists_char (r : ℕ) : ∃ G, Fn X.ι (stdLat X.Φ Unit) (div (stdLat X.Φ Unit) (p ^ r)) G ∧
    ∀ y, IsIntegral ℤ ((p : k) ^ r * y) → G (pt X y) = etr y := by
  obtain ⟨G, hG, val⟩ := exists_pairing X r
  have q0 : (p : k) ^ r ≠ 0 := NeZero.ne _
  have i1 : IsIntegral ℤ ((p : k) ^ r * ((p : k) ^ r)⁻¹) := mul_inv_cancel₀ q0 ▸ isIntegral_one
  have m := mem_div X (x := ![0, ((p : k) ^ r)⁻¹]) (r := r) (Fin.forall_fin_two.2 ⟨by simp [isIntegral_zero], i1⟩)
  have hf : ∀ a ∈ stdLat X.Φ Unit, inj X 0 a ∈ stdLat X.Φ (Fin 2) := forall_pt X fun y hy => by simp [inj_pt, mem_std, hy, isIntegral_zero]
  refine ⟨_, (hG.translate (A := div (stdLat X.Φ (Fin 2)) (p ^ r)) ⟨_, NeZero.ne (p ^ r), m⟩ fun z hz => ⟨add_mem hz m, add_mem hz (neg_mem m)⟩).comp
    (fn_one X r) _ hf fun a ha => show p ^ r • inj X 0 a ∈ stdLat X.Φ (Fin 2) by rw [← map_nsmul]; exact hf _ ha, fun y hy => ?_⟩
  have := val y _ ((p : k) ^ r)⁻¹ hy i1 (by simp)
  rw [mul_right_comm, mul_inv_cancel₀ q0, one_mul] at this
  rw [← this, Function.comp_apply, inj_pt, LinearMap.id_apply, ← map_add]
  congr 2; ext i; fin_cases i <;> simp

end ArtinSoluble.Z.K.WeilPairingLegendre
