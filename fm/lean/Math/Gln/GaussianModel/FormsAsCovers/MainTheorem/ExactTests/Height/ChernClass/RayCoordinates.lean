import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.Jet
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.NeutralCases

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
open Matrix
variable {C A R U ι : Type} [CommRing C] [CommRing A] [CommRing R] [Algebra ℂ C] [Algebra ℂ A] [AddCommGroup U] [Module R U] [Fintype ι] {B : LinearMap.BilinForm R U}

variable (B) in
structure IsBracket : Prop where
  symm (a b) : B a b = B b a
  four (a b c d) : B a b * B c d + B a c * B b d + B a d * B b c = 0

variable (B) in
def IsNull (H : Submodule R U) : Prop := ∀ x ∈ H, ∀ y ∈ H, B x y = 0

namespace Jet
variable {M N : Matrix ι ι (Jet B)} {α p : ι → Jet B} {x y : Jet B} {c c' : R}

def Flat (r : Jet B) (c : R) : Prop := r.v * r.D - B r.d r.d + c * r.v ^ 2 = 0

theorem Flat.mul (h : x.Flat c) (k : y.Flat c') : (x * y).Flat (c + c') := by
  unfold Flat at *; simp; linear_combination y.v ^ 2 * h + x.v ^ 2 * k

theorem Flat.inv {x : (Jet B)ˣ} (h : x.1.Flat c) : x⁻¹.1.Flat (-c) := by
  have e : x.1.v * x⁻¹.1.v = 1 := congr(($x.mul_inv).v)
  rw [eq_inv x.mul_inv]; unfold Flat at *; simp; grind

theorem exists_flat (c : R) : ∃ x : (Jet B)ˣ, x.1.Flat c := ⟨(isUnit (x := ⟨1, 0, -c⟩) isUnit_one).unit, by simp [Flat]⟩

theorem isUnit_v (h : IsUnit x) : IsUnit x.v := h.exists_right_inv.elim fun _ e => .of_mul_eq_one _ congr(($e).v)

variable (B) in
def hol {H} (h : IsNull B H) : Subring (Jet B) where
  carrier := {x | x.d ∈ H ∧ x.D = 0}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' x y := ⟨add_mem x.1 y.1, by simp [x.2, y.2]⟩
  mul_mem' x y := ⟨add_mem (H.smul_mem _ y.1) (H.smul_mem _ x.1), by simp [x.2, y.2, h _ x.1 _ y.1, h _ y.1 _ x.1]⟩

variable (M α) in
def Ratio : Prop := α = 0 ∨ ∃ o, IsUnit (M o o) ∧ ∀ j, M o o * α j = M o j

variable (M N) in
def Agree : Prop := ∀ i j i' j', B ((M i i).v • (M i j).d - (M i j).v • (M i i).d) ((N i' i').v • (N i' j').d - (N i' j').v • (N i' i').d) = 0

theorem Ratio.dot (h : Ratio M α) (k : Ratio N p) (z : M * Nᵀ = 0) : α ⬝ᵥ p = 0 := by
  obtain rfl | ⟨i, u, e⟩ := h; · simp
  obtain rfl | ⟨j, v, f⟩ := k; · simp
  refine (u.mul v).mul_right_eq_zero.1 (.trans ?_ congr($z i j))
  simp only [dotProduct, mul_sum, mul_apply, transpose_apply]
  exact sum_congr rfl fun k _ => by rw [← e k, ← f k]; ring

omit [Fintype ι] in
theorem Ratio.agree (h : Ratio M α) (k : Ratio N p) (z : Agree M N) (a b) : B (α a).d (p b).d = 0 := by
  obtain rfl | ⟨i, u, e⟩ := h; · simp
  obtain rfl | ⟨j, v, f⟩ := k; · simp
  refine ((isUnit_v (u.mul v)).pow 2).mul_right_eq_zero.1 (.trans ?_ (z i a j b))
  rw [← e a, ← f b]; simp; ring

variable [Algebra ℂ R]

variable (M c) in
structure IsRay : Prop where
  rank (i j k l) : M i j * M k l = M i l * M k j
  flat (s t : ι → ℂ) : (∑ i, ∑ j, (s i * t j) • M i j).Flat c

theorem IsRay.transpose (h : IsRay M c) : IsRay Mᵀ c := ⟨fun i j k l => (h.rank ..).trans (mul_comm ..), fun s t => by rw [sum_comm]; simpa [mul_comm] using h.flat t s⟩

theorem IsRay.ratio (h : IsRay M c) (b : IsBracket B) (r : Ratio M α) (i j) : (α i).D = 0 ∧ B (α i).d (α j).d = 0 := by
  classical
  have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
  obtain rfl | ⟨o, ⟨u, eu⟩, e⟩ := r; · simp
  rw [← eu] at e
  have all (t : ι → ℂ) : (∑ j, t j • α j).Flat 0 := by
    have row t : (∑ j, (t : ι → ℂ) j • M o j).Flat c := by simpa [Pi.single_apply] using h.flat (Pi.single o 1) t
    simpa [mul_sum, ← e] using (Flat.inv (x := u) (c := c) (by simpa [Pi.single_apply, eu] using row (Pi.single o 1))).mul (row t)
  have one i := all (Pi.single i 1); have two i j := all (Pi.single i 1 + Pi.single j 1)
  simp [Pi.single_apply, add_smul, sum_add_distrib, Flat] at one two
  have zero i : (α i).D = 0 := by
    have := two i o
    simp [u.mul_right_inj.1 ((e o).trans (eu.symm.trans (mul_one _).symm))] at this; linear_combination this - one i
  have := two i j; have := one i; have := one j; have := zero i; have := zero j; have := b.symm (α i).d (α j).d
  exact ⟨zero i, by grobner⟩

theorem IsRay.exists_ratio [IsLocalRing R] (h : IsRay M c) (k : IsUnit M.trace ∨ M = 0) :
    ∃ ρ : (Jet B)ˣ, ρ.1.Flat c ∧ ∃ α a, Ratio M α ∧ Ratio Mᵀ a ∧ ∀ i j, M i j = ρ * a i * α j := by
  obtain k | rfl := k
  · obtain ⟨o, -, k⟩ := IsLocalRing.exists_of_isUnit_sum (sum_v _ M.diag ▸ isUnit_v k)
    obtain ⟨u, e : u = M o o⟩ := isUnit k
    refine ⟨u, by classical simpa [Pi.single_apply, e] using h.flat (Pi.single o 1) (Pi.single o 1), (u⁻¹ * M o ·), (u⁻¹ * M · o),
      .inr ⟨o, isUnit k, by simp [← e]⟩, .inr ⟨o, isUnit k, by simp [← e]⟩, fun i j => ?_⟩
    have := e ▸ h.rank i j o o
    simp only [Units.mul_inv_cancel_left]; linear_combination u⁻¹.1 * this - M i j * u.mul_inv
  exact (exists_flat c).imp fun _ h => ⟨h, 0, 0, .inl rfl, .inl rfl, by simp⟩

theorem IsRay.exists_hol (b : IsBracket B) (h : IsRay M c) (k : IsRay N c') (z : Agree M N) (r : Ratio M α) (s : Ratio N p) :
    ∃ H, ∃ n : IsNull B H, ∀ i, α i ∈ hol B n ∧ p i ∈ hol B n := by
  refine ⟨.span R (.range (Sum.elim (fun i => (α i).d) fun i => (p i).d)), fun x mx y my => ?_, fun i =>
    ⟨⟨Submodule.subset_span ⟨.inl i, rfl⟩, (h.ratio b r i i).1⟩, Submodule.subset_span ⟨.inr i, rfl⟩, (k.ratio b s i i).1⟩⟩
  induction mx, my using Submodule.span_induction₂ with
  | mem_mem _ _ x y =>
    obtain ⟨i | i, rfl⟩ := x <;> obtain ⟨j | j, rfl⟩ := y
    exacts [(h.ratio b r i j).2, r.agree s z i j, (b.symm ..).trans (r.agree s z j i), (k.ratio b s i j).2]
  | _ => simp [*]

def greens (b : IsBracket B) : GreenClassMap (Jet B) R where
  a := ⟨⟨D, add_D⟩, fun _ _ => by simp [Algebra.smul_def, algebraMap_eq]⟩
  one := by simp
  third k f g h := by simp [b.symm _ k.d, b.symm g.d f.d, b.symm h.d f.d, b.symm h.d g.d]; linear_combination -4 * b.four k.d f.d g.d h.d
  square k f := by
    have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
    have := b.four f.d f.d f.d f.d; have := b.four k.d f.d f.d f.d
    simp [sq, b.symm f.d k.d]; grobner

end Jet

variable [Algebra ℂ R] (G : GreenClassMap C A) (π : A ⊗[ℂ] C →ₐ[ℂ] R)

structure GreenClassMap.IsJet (J : C →ₐ[ℂ] Jet B) : Prop extends IsBracket B where
  null {ω} : ω ∈ G.null → π ω = 0
  tmul (c f) : π (c ⊗ₜ f) = π (algebraMap A _ c) * (J f).v
  D (f) : π (algebraMap A _ (G.a f)) = (J f).D
  ext {x} : (∀ f, B x (J f).d = 0) → x = 0

theorem GreenClassMap.exists_isJet (null : ∀ ω ∈ G.null, π ω = 0) : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module R U) (B : LinearMap.BilinForm R U) (J : C →ₐ[ℂ] Jet B), G.IsJet π J := by
  have zero {ω} (h : ∀ k, G.eval (1 ⊗ₜ k * ω) = 0) : π ω = 0 := null _ fun k => by
    induction k with
    | tmul c k => rw [TensorProduct.tmul_eq_smul_one_tmul, smul_mul_assoc, map_smul, h, smul_zero]
    | add _ _ x y => rw [add_mul, map_add, x, y, add_zero]
  let v := π.comp Algebra.TensorProduct.includeRight
  obtain ⟨t, half⟩ : ∃ t : R, 2 * t = 1 := ⟨algebraMap ℂ R 2⁻¹, by rw [← map_ofNat (algebraMap ℂ R), ← map_mul]; simp⟩
  have symm f g : G.bracket f g = G.bracket g f := by simp only [bracket, mul_comm, sub_right_comm]
  have mul f g h : π (G.bracket (f * g) h) = v f * π (G.bracket g h) + v g * π (G.bracket f h) := by
    have := zero (ω := G.bracket (f * g) h - (1 ⊗ₜ f * G.bracket g h + 1 ⊗ₜ g * G.bracket f h)) fun k => by
      simp [bracket, mul_sub, mul_add, eval]; linear_combination (norm := ring_nf) G.third k f g h
    rwa [map_sub π, map_add π, map_mul π, map_mul π, sub_eq_zero] at this
  have sq f : π (G.bracket f f) * π (G.bracket f f) = 0 := (map_mul ..).symm.trans <| zero fun k => by
    simp [bracket, mul_sub, sub_mul, eval]; linear_combination (norm := ring_nf) G.square k f
  let Γ : LinearMap.BilinForm R (C →₀ R) := Finsupp.linearCombination R fun f => Finsupp.linearCombination R fun g => t * π (G.bracket f g)
  have flip x y : Γ x y = Γ y x := congr($(show Γ = LinearMap.flip Γ by ext f g; simp [Γ, symm f g]) x y)
  obtain ⟨U, _, _, B, d, val, comm, span, ext⟩ : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module R U) (B : LinearMap.BilinForm R U) (d : C → U),
      (∀ f g, B (d f) (d g) = t * π (G.bracket f g)) ∧ (∀ x y, B x y = B y x) ∧ (∀ L : U →ₗ[R] R, (∀ f, L (d f) = 0) → L = 0) ∧ ∀ x y, (∀ f, B x (d f) = B y (d f)) → x = y := by
    refine ⟨_ ⧸ Γ.ker, inferInstance, inferInstance, Γ.ker.liftQ (Γ.ker.liftQ Γ le_rfl).flip fun x h => LinearMap.ext (Quot.ind fun y => (flip y x).trans congr($h y)),
      fun f => Γ.ker.mkQ (.single f 1), fun f g => (flip _ _).trans (by simp [Γ]), Quot.ind fun x => Quot.ind fun y => flip y x, fun L h => by ext f; exact h f,
      Quot.ind fun x => Quot.ind fun y h => (Submodule.Quotient.eq _).2 (LinearMap.sub_mem_ker_iff.2 ?_)⟩
    ext f; exact (flip ..).trans ((h f).trans (flip ..))
  have add f g : d (f + g) = d f + d g := ext _ _ fun h => by simp [val, bracket, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]; ring
  have const c : d (algebraMap ℂ C c) = 0 ∧ π (G.a (algebraMap ℂ C c) ⊗ₜ 1) = 0 := by
    have one f : π (G.a 1 ⊗ₜ f) = 0 := zero (by simp [eval, G.one])
    exact ⟨ext _ _ fun h => by simp [val, bracket, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', one], by simp [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', one]⟩
  have tmul c f : π (c ⊗ₜ f) = π (c ⊗ₜ 1) * v f := by simp [v, ← map_mul]
  let J : C →+* Jet B := .mk' ⟨⟨fun f => ⟨v f, d f, π (G.a f ⊗ₜ 1)⟩, by simpa [Jet.ext_iff] using const 1⟩, fun f g => Jet.ext (map_mul v f g) (ext _ _ fun h => by simp [val, mul]; ring) (by
    simp only [Jet.mul_D, val, symm g f]; simp only [bracket, map_sub, tmul _ f, tmul _ g]; grobner)⟩ fun f g => by ext <;> simp [add, TensorProduct.add_tmul]
  refine ⟨U, _, _, B, ⟨J, fun c => Jet.ext (v.commutes c) (const c).1 (const c).2⟩, ⟨comm, ?_⟩, null _, tmul, fun _ => rfl, fun h => ext _ _ fun f => (h f).trans (by simp)⟩
  have step a b c (h : ∀ f, B (d f) a * B b c + B (d f) b * B a c + B (d f) c * B a b = 0) x : B a b * B c x + B a c * B b x + B a x * B b c = 0 := by
    simpa [mul_comm] using congr($(span (B a b • B c + B a c • B b + B b c • B a) fun f => by simp [comm _ (d f)]; linear_combination h f) x)
  refine fun _ _ _ => step _ _ _ fun f => step _ _ _ (fun g => step _ _ _ (fun h => step _ _ _ (fun k => ?_) _) _) _
  have q f : B (d f) (d f) ^ 2 = 0 := by rw [val]; linear_combination t ^ 2 * sq f
  refine ((IsUnit.of_mul_eq_one _ half).pow 3).mul_right_eq_zero.1 ?_
  linear_combination (norm := (simp only [add, map_add, LinearMap.add_apply, comm (d f) (d g), comm (d f) (d h), comm (d g) (d h), comm (d f) (d k), comm (d g) (d k), comm (d h) (d k)]; ring1))
    q (f + g + h + k) - q (f + g + h) - q (f + g + k) - q (f + h + k) - q (g + h + k) + q (f + g) + q (f + h) + q (f + k) + q (g + h) + q (g + k) + q (h + k) - q f - q g - q h - q k

namespace GreenClassMap.IsJet
variable {G π} {J : C →ₐ[ℂ] Jet B} (h : G.IsJet π J) {M N : Matrix ι ι C}
include h

theorem bracket (f g) : π (G.bracket f g) = 2 * B (J f).d (J g).d := by
  simp only [GreenClassMap.bracket, map_sub, h.tmul, h.D, map_mul, map_one]; simp [h.symm (J g).d]; ring

theorem flat {r c} (k : G.flat r c ∈ G.null) : (J r).Flat (π (algebraMap A _ c)) := .trans (by
  simp only [GreenClassMap.flat, map_add, map_sub, map_smul, h.bracket, h.tmul, h.D, sq, map_mul, Jet.mul_v, two_mul, ← two_smul ℂ, inv_smul_smul₀ (two_ne_zero' ℂ)]; ring) (h.null k)

theorem isRay {c} (k : G.IsRay M c) : Jet.IsRay (M.map J) (π (algebraMap A _ c)) :=
  ⟨fun a b c d => by simpa using congr(J $(k.rank a b c d)), fun s t => by simpa only [map_sum, map_smul, map_apply] using h.flat (k.flat s t)⟩

omit [Fintype ι] in
theorem agree (k : G.Agree M N) : Jet.Agree (M.map J) (N.map J)ᵀ ∧ Jet.Agree (M.map J)ᵀ (N.map J) := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
  have cross {f g f' g'} (k : G.cross f g f' g' ∈ G.null) : B ((J g).v • (J f).d - (J f).v • (J g).d) ((J g').v • (J f').d - (J f').v • (J g').d) = 0 := by
    replace k := h.null k
    simp only [cross, map_add, map_sub, map_mul, h.bracket, h.tmul, map_one, Jet.mul_v] at k
    simp; grobner
  exact ⟨fun i j i' j' => cross (k i j i i' j' i').1, fun i j i' j' => cross (k i j i i' j' i').2⟩

end GreenClassMap.IsJet
end FormsAsCovers.Summit.Height
