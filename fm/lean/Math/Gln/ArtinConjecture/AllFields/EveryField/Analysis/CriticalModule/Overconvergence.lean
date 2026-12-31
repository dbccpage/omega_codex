import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.PairOnMonomials
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.DominantCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.DualLattices
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.IntegralBase
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]

variable (F) in
def IsHolder {R : Type} [CommRing R] (h a : ℕ) (Ω : GL (Fin N) K × GL (Fin N) K → R) : Prop := ∀ (d : GL (Fin N) K × GL (Fin N) K →₀ ℤ) (e : ℕ),
  (∀ g ∈ base N F h, ‖d.sum fun k n => n * g k‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) → (p : R) ^ e ∣ d.sum fun k n => n * Ω k

namespace Overconvergence
variable {R R' J : Type} [CommRing R] [CommRing R'] {h a e : ℕ} {Ω : GL (Fin N) K × GL (Fin N) K → R}

theorem sum_single {X B : Type} [CommRing B] (j : B →+* R) (T : Finset J) (d : J → B) (x : J → X) (f : X → R) :
    ((∑ i ∈ T, Finsupp.single (x i) (d i)).sum fun k n => j n * f k) = ∑ i ∈ T, j (d i) * f (x i) := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]; simp

theorem hol_sum (H : IsHolder F h a Ω) (T : Finset J) (d : J → ℤ) (x : J → GL (Fin N) K × GL (Fin N) K)
    (k : ∀ g ∈ base N F h, ‖∑ j ∈ T, d j * g (x j)‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) : (p : R) ^ e ∣ ∑ j ∈ T, d j * Ω (x j) := by
  have s (R : Type) [CommRing R] := sum_single (Int.castRingHom R) T d x
  simp only [eq_intCast] at s
  simp only [← s] at k ⊢
  exact H _ e k

theorem hol_sub (H : IsHolder F h a Ω) {x y} (k : ∀ g ∈ base N F h, ‖g x - g y‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) : (p : R) ^ e ∣ Ω x - Ω y := by
  simpa [sub_eq_add_neg] using hol_sum (e := e) H .univ ![1, -1] ![x, y] (by simpa [sub_eq_add_neg] using k)

theorem hol_zero [PComplete p R] (H : IsHolder F h a Ω) {k} (n : k ∉ Vec.cpt K N ×ˢ Vec.cpt K N) : Ω k = 0 :=
  eq_zero (p := p) fun e => by simpa using H (.single k 1) e fun g hg => by simp [base_zero hg n]

theorem hol_map (H : IsHolder F h a Ω) (j : R →+* R') : IsHolder F h a (j ∘ Ω) := fun d e k => by simpa [map_finsuppSum] using map_dvd j (H d e k)

theorem hol_mono (H : IsHolder F h a Ω) {a'} (le : a ≤ a') : IsHolder F h a' Ω := fun d e k =>
  H d e fun g hg => (k g hg).trans (Circ.qle (Nat.mul_le_mul_right e le))

theorem hol_base {Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K} (H : algebraMap _ ℂ_[p] ∘ Ω ∈ base N F h) : IsHolder F h 1 Ω := fun d e k =>
  dvd_iff.2 (by simpa only [map_finsuppSum, map_mul, map_intCast, one_mul, Function.comp_apply] using k _ H)

variable (N F R h a) in
def hol : Submodule R (GL (Fin N) K × GL (Fin N) K → R) where
  carrier := {Ω | IsHolder F h a Ω}
  zero_mem' _ _ _ := by simp
  add_mem' x y d e k := by simpa only [Pi.add_apply, mul_add, Finsupp.sum_add] using (x d e k).add (y d e k)
  smul_mem' r _ x d e k := by simpa only [Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum, mul_left_comm r] using (x d e k).mul_left r

theorem p_mem : (p : E.𝔸 Λ) ∈ E.𝕀 Λ := by
  rw [← map_natCast (algebraMap (Iwasawa Λ G) _)]; exact Ideal.mem_map_of_mem _ (E.natCast_mem_I Λ)

theorem isCont {f : GL (Fin N) K → E.𝔸 Λ} (z : ∀ x ∉ Vec.cpt K N, f x = 0) (k : ∀ e x, ∀ u ∈ lev K N (h + a * e), (p : E.𝔸 Λ) ^ e ∣ f (x * u) - f x) :
    EF.Op.IsCont (E.𝕀 Λ) f := ⟨.intro Vec.RationalInterpolation.isCompact_cpt z, fun e => (IsLocallyConstant.iff_eventually_eq _).2 fun x => (ev_lev x (h + a * e)).mono <| by
  rintro _ ⟨u, hu, rfl⟩
  exact Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ (k e x u hu) (Ideal.pow_mem_pow p_mem e))⟩

theorem mu_dvd {f g : GL (Fin N) K → E.𝔸 Λ} (hf : EF.Op.IsCont (E.𝕀 Λ) f) (hg : EF.Op.IsCont (E.𝕀 Λ) g) {z} (k : ∀ x, z ∣ f x - g x) (α) :
    z ∣ mu F s S Λ f α - mu F s S Λ g α := by
  have := mu_mem (F := F) (s := s) (S := S) (MeasureScalarRules.cont_add hf (MeasureScalarRules.cont_smul hg (-1))) (I := .span {z})
    (fun x => Ideal.mem_span_singleton.2 (by simpa [sub_eq_add_neg] using k x)) α
  rw [mu_add hf (MeasureScalarRules.cont_smul hg _), mu_smul hg, Ideal.mem_span_singleton] at this
  simpa [sub_eq_add_neg] using this

section
variable {Ω Ω' : GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ} (H : IsHolder F h a Ω)
include H

theorem zero₁ {x y} (n : ¬ (x ∈ Vec.cpt K N ∧ y ∈ Vec.cpt K N)) : Ω (x, y) = 0 :=
  have : PComplete p (E.𝔸 Λ) := .of_mem (E.𝕀 Λ) p_mem; hol_zero H n

theorem cont₁ (x) : EF.Op.IsCont (E.𝕀 Λ) fun y => Ω (x, y) := isCont (h := h) (a := a) (fun _ n => zero₁ H (n ·.2))
  fun e y u hu => hol_sub H fun g hg => by simpa only [mul_one] using base_cong hg (x, y) (one_mem _) hu

theorem zero₂ (β x) (n : x ∉ Vec.cpt K N) : mu F s S Λ (fun y => Ω (x, y)) β = 0 :=
  Ideal.mem_bot.1 (mu_mem (cont₁ H x) (fun _ => Ideal.mem_bot.2 (zero₁ H (n ·.1))) β)

theorem cont₂ (β) : EF.Op.IsCont (E.𝕀 Λ) fun x => mu F s S Λ (fun y => Ω (x, y)) β := isCont (h := h) (a := a) (zero₂ H β) fun e x u hu =>
  mu_dvd (cont₁ H _) (cont₁ H _) (fun y => hol_sub H fun g hg => by simpa only [mul_one] using base_cong hg (x, y) hu (one_mem _)) β

theorem mu₂_dvd {a'} (H' : IsHolder F h a' Ω') {z} (k : ∀ x, z ∣ Ω x - Ω' x) (α β) : z ∣ mu₂ F S s Ω α β - mu₂ F S s Ω' α β :=
  mu_dvd (cont₂ H β) (cont₂ H' β) (fun x => mu_dvd (cont₁ H x) (cont₁ H' x) (fun _ => k _) β) α

theorem mu₂_add (H' : IsHolder F h a Ω') (α β) : mu₂ F S s (Ω + Ω') α β = mu₂ F S s Ω α β + mu₂ F S s Ω' α β := by
  have k {s} {f g : GL (Fin N) K → E.𝔸 Λ} (hf hg α) : mu F s S Λ (fun x => f x + g x) α = mu F s S Λ f α + mu F s S Λ g α := congrFun (mu_add (f := f) (g := g) hf hg) α
  simp only [mu₂, Pi.add_apply, k (cont₁ H _) (cont₁ H' _), k (cont₂ H β) (cont₂ H' β)]

theorem mu₂_smul (z : E.𝔸 Λ) (α β) : mu₂ F S s (z • Ω) α β = z * mu₂ F S s Ω α β := by
  have k {s} {f : GL (Fin N) K → E.𝔸 Λ} (hf α) : mu F s S Λ (fun x => z * f x) α = z * mu F s S Λ f α := congrFun (mu_smul (f := f) hf z) α
  simp only [mu₂, Pi.smul_apply, smul_eq_mul, k (cont₁ H _), k (cont₂ H β)]

theorem map_mu₂ {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} {S' : Vec.Site K E'}
    [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (IsLocalRing.maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ']
    {π : G →ₜ* G'} (hπ : E.IsHom E' π) (e : ∀ z : Kˣ, ‖(z : K)‖ = 1 → π (S.π z) = S'.π z) (j : Λ →+* Λ') [IsLocalHom j]
    (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (α β) : Edge.map hπ j (mu₂ F S s Ω α β) = mu₂ F S' s (Edge.map hπ j ∘ Ω) α β := by
  rw [mu₂, map_mu hπ e j hj (cont₂ H β) (Function.support_subset_iff'.2 (zero₂ H β))]
  simp only [mu₂, Function.comp_def, fun x => map_mu (F := F) (s := !s) hπ e j hj (cont₁ H x) (Function.support_subset_iff'.2 fun _ n => zero₁ H (n ·.2)) β]
end

theorem mu₂_sum {Ω : J → GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ} (H : ∀ j, IsHolder F h a (Ω j)) (z : J → E.𝔸 Λ) (T : Finset J) (α β) :
    IsHolder F h a (∑ j ∈ T, z j • Ω j) ∧ mu₂ F S s (∑ j ∈ T, z j • Ω j) α β = ∑ j ∈ T, z j * mu₂ F S s (Ω j) α β := by
  let M := hol N F (E.𝔸 Λ) h a
  induction T using Finset.cons_induction with
  | empty => exact ⟨M.zero_mem, by simpa using mu₂_smul (S := S) (s := s) M.zero_mem 0 α β⟩
  | cons j T _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, mu₂_add (M.smul_mem (z j) (H j)) ih.1, mu₂_smul (H j), ih.2]
    exact ⟨M.add_mem (M.smul_mem _ (H j)) ih.1, rfl⟩

theorem near_over [Fintype J] {Ω : GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ} (H : IsHolder F h a Ω) {a' r α β} {g : J → GL (Fin N) K × GL (Fin N) K → Λ}
    (hg : ∀ j, IsHolder F h a' (g j)) (o : ∀ j, (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ g j) α β).Over r r) (z : J → Iwasawa Λ G) {d : E.𝔸 Λ}
    (k : ∀ x, d ∣ Ω x - ∑ j, algebraMap _ _ (z j) * algebraMap _ _ (g j x)) : ∃ y : E.𝔸 Λ, y.Over r r ∧ d ∣ mu₂ F S s Ω α β - y := by
  obtain ⟨u, v⟩ := mu₂_sum (S := S) (s := s) (fun j => hol_map (hg j) (algebraMap _ (E.𝔸 Λ))) (fun j => algebraMap _ _ (z j)) .univ α β
  refine ⟨_, ?_, mu₂_dvd H u (fun x => by rw [Finset.sum_apply]; exact k x) α β⟩
  rw [v]; exact .sum _ fun j _ => (o j).smul _

open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in
theorem map_z2 {G' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} {S' : Vec.Site K E'} {π : G →ₜ* G'} (hπ : E.IsHom E' π)
    (e : ∀ z : Kˣ, ‖(z : K)‖ = 1 → π (S.π z) = S'.π z) {Ω : GL (Fin N) K × GL (Fin N) K → Z2 p} (H : IsHolder F h a Ω) (α β) :
    Edge.map hπ (algebraMap (Z2 p) Λ) (mu₂ F S s (algebraMap _ (E.𝔸 (Z2 p)) ∘ Ω) α β) = mu₂ F S' s (algebraMap _ (E'.𝔸 Λ) ∘ algebraMap (Z2 p) Λ ∘ Ω) α β := by
  rw [map_mu₂ (hol_map H _) hπ e _ fun _ => rfl]
  refine congrArg (mu₂ F S' s · α β) (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [IsScalarTower.algebraMap_apply (Z2 p) (Iwasawa (Z2 p) G) (E.𝔸 (Z2 p)), Edge.map_algebraMap, Iwasawa.mapCoeff_algebraMap, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]
end Overconvergence

theorem IsHolder.approx (F : Model 𝔈 K) (h a : ℕ) : ∃ a' : ℕ, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω → ∀ e,
    ∃ g ∈ Submodule.span (NormalClosureIntegers K) {g : _ → NormalClosureIntegers K | algebraMap _ ℂ_[p] ∘ g ∈ base N F h}, ∀ k, (p : NormalClosureIntegers K) ^ (a' * e + e) ∣ p ^ (a' * e) * Ω k - g k := by
  obtain ⟨c, n, b, B⟩ := Overconvergence.base_rat N F h
  refine ⟨a + c, fun Ω H e => ?_⟩
  obtain rfl | e0 := e.eq_zero_or_pos
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨T, hT⟩ := Overconvergence.base_net N F h ((a + c) * e + e)
  set V := Submodule.span (NormalClosureIntegers K) {g : _ → NormalClosureIntegers K | algebraMap _ ℂ_[p] ∘ g ∈ base N F h}
  have le : c + a * e ≤ (a + c) * e + e := by nlinarith
  generalize (a + c) * e = q at *
  have ne (e : ℕ) : (p : NormalClosureIntegers K) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  let M : Submodule ℤ (T → ℤ) :=
    { carrier := {v | ∃ g ∈ V, ∀ t : T, (p : NormalClosureIntegers K) ^ (q + e) ∣ v t - g t}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨f, m, x⟩ ⟨g, m', y⟩ => ⟨f + g, add_mem m m', fun t => by
        rw [Pi.add_apply, Pi.add_apply, Int.cast_add, add_sub_add_comm]; exact (x t).add (y t)⟩
      smul_mem' := fun r _ ⟨f, m, x⟩ => ⟨(r : NormalClosureIntegers K) • f, V.smul_mem _ m, fun t => by simpa [mul_sub] using (x t).mul_left (r : NormalClosureIntegers K)⟩ }
  obtain ⟨r, m, d, hm, hd, eq⟩ := Overconvergence.exists_dual (R := NormalClosureIntegers K) M (P := p ^ (q + e)) fun v => ⟨0, zero_mem _, by simp⟩
  have dv (j) : (p : NormalClosureIntegers K) ^ e ∣ ∑ t : T, d j t * Ω t := Overconvergence.hol_sum H _ _ _ fun g hg => by
    obtain ⟨f, rfl⟩ := Overconvergence.base_int hg
    suffices (p : NormalClosureIntegers K) ^ (a * e) ∣ ∑ t : T, d j t * f t by simpa only [map_sum, map_mul, map_intCast, Function.comp_apply] using Overconvergence.dvd_iff.1 this
    obtain ⟨g, g1, g2, g3⟩ := B f hg
    rw [← mul_dvd_mul_iff_left (ne c), ← pow_add, Finset.mul_sum]
    simp only [mul_left_comm ((p : NormalClosureIntegers K) ^ c), g2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (pow_dvd_pow _ le).trans (Finset.dvd_sum fun i _ => ?_)
    choose v hv using g3 (q + e) i
    have := Int.cast_dvd_cast (α := NormalClosureIntegers K) _ _ (hd j (fun t => v t) ⟨g i, g1 i, fun t => hv t⟩)
    push_cast at this
    refine ((this.sub (Finset.dvd_sum (s := .univ) fun (t : T) _ => (hv t).mul_left (d j t))).mul_left (b i)).trans (dvd_of_eq ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  choose z hz using dv
  choose g g1 g2 using hm
  have mem : ∑ j, z j • g j ∈ V := V.sum_mem fun j _ => V.smul_mem _ (g1 j)
  refine ⟨_, mem, fun k => ?_⟩
  obtain ⟨t, ht, cl⟩ := hT k
  have hv : IsHolder F h 1 (∑ j, z j • g j) := (Submodule.span_le (p := Overconvergence.hol N F (NormalClosureIntegers K) h 1)).2 (fun _ m => Overconvergence.hol_base m) mem
  obtain ⟨x, hx⟩ := Overconvergence.hol_sub (e := q + e) (x := k) (y := t) hv (by rwa [one_mul])
  obtain ⟨y, hy⟩ := Overconvergence.hol_sub (e := e) H fun g hg => (cl g hg).trans (Circ.qle (by omega))
  obtain ⟨w, hw⟩ := Finset.dvd_sum (s := .univ) fun j _ => (g2 j ⟨t, ht⟩).mul_left (z j)
  have := eq (Ω ·) ⟨t, ht⟩
  rw [Int.cast_pow, Int.cast_natCast, add_comm, pow_add] at this
  simp only [hz, mul_assoc, ← Finset.mul_sum, mul_right_inj' (ne e)] at this
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hw hx ⊢
  exact ⟨y + w - x, by linear_combination (p : NormalClosureIntegers K) ^ q * hy + this + hw - hx⟩

theorem IsHolder.expand {R : Type} [CommRing R] [Algebra (Z2 p) R] [IsAddTorsionFree R] [PComplete p R] {h a} {Ω : GL (Fin N) K × GL (Fin N) K → R}
    (k : IsHolder F h a Ω) (e : ℕ) : ∃ (n : ℕ) (g : Fin n → _ → Z2 p) (z : Fin n → R), (∀ i, IsHolder F h a (g i)) ∧ ∀ x, (p : R) ^ e ∣ Ω x - ∑ i, g i x • z i := by
  classical
  obtain ⟨T, hT⟩ := Overconvergence.base_net N F h (a * e)
  obtain ⟨n, l, z, H⟩ := Overconvergence.exists_forms (p := p) (O := Z2 p) (Vec.maximalIdeal_Z2 (p := p) ▸ inferInstance) (T.image Ω) e
  have dv (i) {e : ℕ} {x} (h : (p : R) ^ e ∣ x) : (p : Z2 p) ^ e ∣ l i x := h.elim fun y h =>
    ⟨l i y, by rw [h, ← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]⟩
  refine ⟨n, fun i x => l i (Ω x), z, fun i d e hd => by simpa only [map_finsuppSum, ← zsmul_eq_mul, map_zsmul] using dv i (k d e hd), fun x => ?_⟩
  obtain ⟨t, ht, cl⟩ := hT x
  have a := Overconvergence.hol_sub k cl
  have b : (p : R) ^ e ∣ ∑ i, l i (Ω x - Ω t) • z i := Finset.dvd_sum fun i _ => by
    rw [Algebra.smul_def]; exact Dvd.dvd.mul_right (by simpa only [map_pow, map_natCast] using map_dvd (algebraMap _ R) (dv i a)) _
  refine ((a.add (H _ (Finset.mem_image_of_mem Ω ht))).sub b).trans (dvd_of_eq ?_)
  simp only [map_sub, sub_smul, Finset.sum_sub_distrib]; ring

variable (G Λ) in
theorem Overconvergence.torsionFree [IsAddTorsionFree Λ] : IsAddTorsionFree (Iwasawa Λ G) := inferInstance

variable (N F s) in
theorem Overconvergence.exists_over_mu2_of_isHolder (hS : S.IsUniv) (h a : ℕ) : ∃ r, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω →
    ∀ α β, (mu₂ F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β).Over r r := by
  obtain ⟨r, hr⟩ := pair_over N F s hS h
  obtain ⟨a', ha⟩ := IsHolder.approx (N := N) F h a
  refine (over_div (NormalClosureIntegers K) hS.D_eq a' r).imp fun r' k Ω H α β => k _ fun e => ?_
  obtain ⟨g, m, d⟩ := ha Ω H e
  obtain ⟨n, z, g, rfl⟩ := Submodule.mem_span_set'.1 m
  have H' := hol_map H (algebraMap _ (E.𝔸 (NormalClosureIntegers K)))
  rw [← mu₂_smul H']
  refine near_over (g := fun j => (g j).1) ((hol N F (E.𝔸 (NormalClosureIntegers K)) h a).smul_mem _ H') (fun j => hol_base (g j).2) (fun j => hr _ (g j).2 α β) (fun j => algebraMap _ _ (z j)) fun x => ?_
  simpa only [map_pow, map_natCast, map_sub, map_mul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← IsScalarTower.algebraMap_apply]
    using map_dvd (algebraMap _ (E.𝔸 (NormalClosureIntegers K))) (d x)

variable (N F S s Λ) in
open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in
theorem Overconvergence.over_z2 (h a : ℕ) : ∃ r, ∀ Ω : GL (Fin N) K × GL (Fin N) K → Z2 p, IsHolder F h a Ω →
    ∀ α β, (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ algebraMap (Z2 p) Λ ∘ Ω) α β).Over r r := by
  obtain ⟨G₀, _, _, _, E₀, S₀, hS⟩ := Vec.exists_isUniv K
  obtain ⟨π, hπ, e⟩ := hS.exists_hom S
  obtain ⟨r₀, h0⟩ := exists_over_mu2_of_isHolder N F s hS h a
  obtain ⟨r, hr⟩ := over_descend (O := Z2 p) (R := NormalClosureIntegers K) Vec.maximalIdeal_Z2 (fun a m =>
    (exists_pow_lt_of_lt_one (Circ.qe (p := p) 1) (not_le.1 (mt WeightCharacter.isUnit_iff.2 m))).imp fun n l => by
      rw [← pow_one (p : NormalClosureIntegers K), dvd_iff, map_pow, norm_pow, WeightCharacter.norm_alg]; exact l.le) hS.D_eq r₀
  obtain ⟨n, hn⟩ := Edge.over_map (algebraMap (Z2 p) Λ) hπ
  refine ⟨n * (r + 1), fun Ω H α β => ?_⟩
  rw [← map_z2 hπ e H]
  refine (hn r r _ (hr _ ?_)).mono le_rfl (Nat.mul_le_mul_left _ r.le_succ)
  rw [Edge.spec, map_z2 (S := S₀) (S' := S₀) E₀.isHom_id (fun _ _ => rfl) H]
  exact h0 _ (hol_map H _) α β

variable (N F S s Λ) in
theorem holder_over [IsAddTorsionFree Λ] (h a : ℕ) : ∃ r, ∀ Ω : GL (Fin N) K × GL (Fin N) K → Iwasawa Λ G, IsHolder F h a Ω →
    ∀ α β, (mu₂ F S s (algebraMap _ (E.𝔸 Λ) ∘ Ω) α β).Over r r := open Overconvergence in by
  refine (over_z2 N F s Λ S h a).imp fun r hr Ω H α β => .of_approx fun e => ?_
  have := torsionFree G Λ
  obtain ⟨n, g, z, hg, d⟩ := letI := ((algebraMap Λ (Iwasawa Λ G)).comp (algebraMap (Z2 p) Λ)).toAlgebra; H.expand e
  obtain ⟨y, o, k⟩ := near_over (d := (p : E.𝔸 Λ) ^ e) (hol_map H (algebraMap _ (E.𝔸 Λ))) (fun j => hol_map (hg j) (algebraMap _ Λ)) (fun j => hr _ (hg j) α β) z fun x => by
    have : (p : Iwasawa Λ G) ^ e ∣ Ω x - ∑ i, algebraMap Λ _ (algebraMap _ Λ (g i x)) * z i := d x
    simpa only [map_pow, map_natCast, map_sub, map_mul, map_sum, Function.comp_apply, ← IsScalarTower.algebraMap_apply Λ, mul_comm] using map_dvd (algebraMap _ (E.𝔸 Λ)) this
  exact ⟨y, o, Ideal.mem_of_dvd _ k (Ideal.pow_mem_pow p_mem e)⟩

variable {R : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] [PComplete p R] {P : Par N} {φ : GL (Fin N) K → R}

namespace Overconvergence
open Circ
variable {J : Type} {e : ℕ} {x : GL (Fin N) K} {T : Finset J}

theorem two_lt : 2 < p := by have : 7 ≤ p := Fact.out; omega

theorem mem_cpt {o} (m : idOrInverseTranspose o x ∈ iwahoriSubgroup₈ K N) : x ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := Circ.orient_orient₂ o x ▸ ori_mem_cptG _ (iw_le_cptG m)

theorem dvd_sum {a b : J → R} {z : R} (h : z ∣ ∑ j ∈ T, b j) (k : ∀ j, z ∣ a j - b j) : z ∣ ∑ j ∈ T, a j := by
  simpa using (Finset.dvd_sum (s := T) fun j _ => k j).add h

theorem norm_sum {a b : J → ℂ_[p]} {r : ℝ} (h : ‖∑ j ∈ T, a j‖ ≤ r) (k : ∀ j, ‖a j - b j‖ ≤ r) : ‖∑ j ∈ T, b j‖ ≤ r :=
  le_right (by rw [← Finset.sum_sub_distrib]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans h) fun j _ => k j) h

theorem coef_sum (H : P.IsCoef φ) (T : Finset J) (Q : J → (NormalClosureIntegers K)[X]) (x : J → GL (Fin N) K)
    (k : ∀ f (ω : AffinoidPoint K N), ‖∑ j ∈ T, (Q j).aeval ω.w * P.coef f ω (x j)‖ ≤ (p : ℝ)⁻¹ ^ e) : (p : R) ^ e ∣ ∑ j ∈ T, algebraMap _ R (Q j) * φ (x j) := by
  simpa only [Algebra.smul_def, sum_single] using H (∑ i ∈ T, .single (x i) (Q i)) e fun f ω =>
    (congrArg norm (sum_single (Polynomial.aeval (R := NormalClosureIntegers K) ω.w).toRingHom T Q x (P.coef f ω))).trans_le (k f ω)

theorem norm_coef (f ω) : ‖P.coef f ω x‖ ≤ 1 := by
  refine mul_le ?_ ((Crit.exists_iff.1 ⟨f, rfl⟩).1 _)
  unfold Par.cut; split_ifs with m
  exacts [(Circ.norm_alg (mem_cpt m) _).le, by simp]

variable (P) in
theorem near_hi (x : GL (Fin N) K) (e) : ∃ Q, Near K e (P.hi · x) Q := by
  by_cases m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  swap; · exact ⟨0, fun w _ => by simp [Par.hi, Par.cut, m]⟩
  obtain ⟨Q, hQ⟩ := exists_near_pw_prod_embIn (s := P.s) two_lt (.mk0 (idOrInverseTranspose P.o x 0 0) (norm_pos_iff.1 (one_pos.trans_eq (norm_diag m 0).symm))) e
  obtain ⟨a, ha⟩ := mul_mem (alg_cong (e := 0) (mem_cpt m) (one_mem _) fun _ => P.k).1 (prod_mem (t := .univ) fun (σ : Emb p K) _ => prod_mem (t := .univ) fun (i : Fin N) _ =>
    pow_mem (det_mem (A := (mats (idOrInverseTranspose P.o x).val σ).submatrix (Fin.castLE i.2) (Fin.castLE i.2)) fun _ _ => emb_mem σ ((iw_le_cptG m).1 _ _))
      (P.𝒱.hw i - if h : i.1 + 1 < N then P.𝒱.hw ⟨_, h⟩ else 0))
  refine ⟨_, Eq.subst (motive := (Near K e · (Q * .C a))) (funext fun w => ?_) (WeightCharacter.near_mul hQ (WeightCharacter.near_poly e (.C a)))⟩
  rw [Pi.mul_apply, Polynomial.aeval_C, ha, Par.hi, Par.cut, if_pos m, mul_left_comm]; rfl
end Overconvergence

theorem Par.isCoef_hi : P.IsCoef (P.hiIn (K := K) R) := fun d e H => by
  choose Q hQ using fun x : GL (Fin N) K => Overconvergence.near_hi P x e
  have : Near K e 0 (∑ x ∈ d.support, d x * Q x) := fun w hw => by
    rw [Pi.zero_apply, zero_sub, norm_neg, map_sum]
    refine Overconvergence.norm_sum (H (.of _ _ (top P.s P.𝒱)) (Circ.InIdentityComponent.one.om hw)) fun x => ?_
    beta_reduce
    rw [show (Circ.InIdentityComponent.one.om hw : AffinoidPoint K N).w = w from rfl, map_mul, ← mul_sub, show P.coef _ _ x = P.hi w x from ?_]
    · exact Circ.mul_le (WeightCharacter.norm_aeval hw _) (hQ x w hw)
    rw [Par.coef, Par.hi, Par.cut]; split_ifs with m
    · rw [Crit.of_top Overconvergence.two_lt, AffinoidPoint.mul_w, AffinoidPoint.mul_y _ (iwahori_le_monoid m)]; simp only [Circ.InIdentityComponent.om, mul_one]
    · simp only [zero_mul]
  have := map_dvd (algebraMap _ R) (WeightCharacter.near_dvd (Q' := 0) this fun _ _ => by simp)
  rw [sub_zero, map_sum, map_pow, map_natCast] at this
  exact Overconvergence.dvd_sum this fun x => by dsimp only; rw [map_mul, Algebra.smul_def, ← mul_sub]; exact (pow_dvd_evalAtWeight_sub (Overconvergence.near_hi P x) (hQ x)).mul_left _
theorem Par.hiIn_one : P.hiIn R (1 : GL (Fin N) K) = 1 := WeightCharacter.evalAtWeight_eq_of_forall_dvd fun e => ⟨1, fun w hw => by
  simp [Par.hi, Par.cut, top, Circ.mats_one, Circ.weightPow_one Overconvergence.two_lt hw, Matrix.submatrix_one _ (Fin.castLE_injective _)], by simp⟩
theorem Par.IsCoef.support (h : P.IsCoef φ) : φ.support ⊆ idOrInverseTranspose P.o ⁻¹' iwahoriSubgroup₈ K N := Function.support_subset_iff'.2 fun x (n : idOrInverseTranspose P.o x ∉ iwahoriSubgroup₈ K N) =>
  Overconvergence.eq_zero (p := p) fun e => by simpa using h (.single x 1) e fun f ω => by simp [Par.coef, Par.cut, n]
variable (P K R) in
theorem Par.coef_smooth : ∃ c : ℕ, ∀ φ : GL (Fin N) K → R, P.IsCoef φ → ∀ e x, ∀ u ∈ lev K N (e + c), (p : R) ^ e ∣ φ (x * u) - φ x := by
  refine (Crit.smooth K P.s P.𝒱 Overconvergence.two_lt).imp fun c hc φ H e x u hu => ?_
  suffices ∀ f ω, ‖P.coef f ω (x * u) - P.coef f ω x‖ ≤ (p : ℝ)⁻¹ ^ e by
    simpa [sub_eq_add_neg] using Overconvergence.coef_sum (e := e) H .univ ![1, -1] ![x * u, x] (by simpa [sub_eq_add_neg] using this)
  intro f ω
  have o := Circ.ori_mem_lev P.o hu
  have i := iwahori_le_monoid (lev_le o)
  have iff : idOrInverseTranspose P.o (x * u) ∈ iwahoriSubgroup₈ K N ↔ idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N := by rw [map_mul, mul_mem_cancel_right (lev_le o)]
  unfold Par.coef Par.cut
  by_cases m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  swap; · rw [if_neg m, if_neg (mt iff.1 m)]; simp
  rw [if_pos m, if_pos (iff.2 m), map_mul (idOrInverseTranspose P.o)]
  rw [show ∀ a b c d : ℂ_[p], a * b - c * d = (a - c) * b + c * (b - d) from fun _ _ _ _ => by ring]
  refine Circ.add_le (Circ.mul_le' ((Overconvergence.alg_cong (Overconvergence.mem_cpt m) hu _).2.trans (Circ.qle (by omega))) ((Crit.exists_iff.1 ⟨f, rfl⟩).1 _))
    (Circ.mul_le (Circ.norm_alg (Overconvergence.mem_cpt m) _).le ?_)
  have := Crit.pow_dvd_iff.1 ((hc e _ o (Crit.act _ _ (idOrInverseTranspose P.o x) f)).imp fun _ => sub_eq_of_eq_add') ω
  rwa [Crit.sub_apply, Crit.act_apply Overconvergence.two_lt i, Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid m), Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid m), AffinoidPoint.mul_mul _ (iwahori_le_monoid m) i] at this
theorem Par.IsCoef.holder (k : P.IsCoef φ) {h a} (H : P.Holds F h a) : IsHolder F h a fun x => φ x.1 * (nearCen N F h).indicator (P.hiIn R) x.2 := fun d e hd => by
  have (x : GL (Fin N) K) : ∃ Q, Near K e (fun w => (nearCen N F h).indicator (P.hi w) x) Q ∧ (p : R) ^ e ∣ (nearCen N F h).indicator (P.hiIn R) x - algebraMap _ R Q := by
    by_cases m : x ∈ nearCen N F h
    · simp only [Set.indicator_of_mem m]; exact (Overconvergence.near_hi P x e).imp fun Q hQ => ⟨hQ, pow_dvd_evalAtWeight_sub (Overconvergence.near_hi P x) hQ⟩
    · exact ⟨0, by simp [Near, m]⟩
  choose Q q1 q2 using this
  refine Overconvergence.dvd_sum (Overconvergence.coef_sum k d.support (fun x => d x * Q x.2) Prod.fst fun f ω => Overconvergence.norm_sum (H d e hd f ω) fun x => ?_) fun x => ?_
  · refine le_of_eq_of_le (congrArg norm ?_) (Circ.mul_le (IsUltrametricDist.norm_intCast_le_one ℂ_[p] (d x)) (Circ.mul_le (Overconvergence.norm_coef (x := x.1) f ω) (q1 x.2 _ ω.le)))
    simp only [map_mul, map_intCast]; ring
  · refine ((q2 x.2).mul_left (d x * φ x.1)).trans (dvd_of_eq ?_)
    simp only [map_mul, map_intCast]; ring

variable (P K) in
theorem Par.coef_dom (j : R →+* A) (bdd : ∃ M : ℝ, ∀ a, ‖j a‖ ≤ M) (ok : ∀ a : NormalClosureIntegers K, j (algebraMap _ R (Polynomial.C a)) = algebraMap ℂ_[p] A (a : PadicAlgCl p))
    {m : Emb p K → ℤ} (big : ∀ σ ∈ cmType K P.s, P.big ≤ m σ) :
    ∃ h c, ∀ φ : GL (Fin N) K → R, P.IsCoef φ → Under (doms N K P.s h) c fun x => (algHom m x.det : ℂ_[p])⁻¹ • j (φ x) := by
  obtain ⟨h, c, U⟩ := P.under_coef Overconvergence.two_lt big
  obtain ⟨M, hM⟩ := bdd
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have (x : GL (Fin N) K) (k : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N) : ∃ u : NormalClosureIntegers K, algebraMap _ ℂ_[p] u = (algHom m x.det : ℂ_[p])⁻¹ := by
    simpa only [map_inv, Units.val_inv_eq_inv_val, RingHom.mem_range] using (Overconvergence.alg_cong (e := 0) (inv_mem (Overconvergence.mem_cpt k)) (one_mem _) m).1
  choose! u hu using this
  refine ⟨h, M * p * |c|, fun φ H => BoundedFunctionSets.of_normalClosureIntegers_sharp exists_pow_mul_eq_algebraMap_of_mem_doms fun d r r0 hd => ?_⟩
  have key (e : ℕ) (le : |c| * r ≤ (p : ℝ)⁻¹ ^ e) := Overconvergence.coef_sum (e := e) H d.support (fun x => .C (d x * u x)) (fun x => x) fun f ω => by
    refine Circ.sum_le_of (fun x _ => ?_) ((BoundedFunctionSets.elim ((U _ ⟨f, ω, rfl⟩).mono (le_abs_self c)) d.support (fun x => algebraMap _ ℂ_[p] (d x)) (fun x => x) r0 hd).trans le)
    by_cases k : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
    · rw [Polynomial.aeval_C, map_mul, hu x k, smul_eq_mul]; ring
    · simp [Par.coef, Par.cut, k]
  rw [show (d.sum fun x a => algebraMap _ ℂ_[p] a • (algHom m x.det : ℂ_[p])⁻¹ • j (φ x)) = j (∑ x ∈ d.support, algebraMap _ R (Polynomial.C (d x * u x)) * φ x) by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases k : φ x = 0
    · simp [k]
    dsimp only
    rw [map_mul j, ok, ← hu x (H.support k), smul_smul, ← map_mul, Algebra.smul_def]; rfl]
  generalize ∑ x ∈ d.support, algebraMap _ R (Polynomial.C (d x * u x)) * φ x = v at key
  by_contra! lt
  have all (e : ℕ) : ‖j v‖ ≤ (p : ℝ)⁻¹ ^ e * M := by
    induction e with
    | zero => simpa using hM v
    | succ e ih =>
      obtain ⟨y, rfl⟩ := key (e + 1) (by
        rw [pow_succ, le_mul_inv_iff₀ Circ.p0]; exact (lt_of_mul_lt_mul_right (by linarith) M0).le)
      rw [map_mul, map_pow, map_natCast, ← map_natCast (algebraMap ℂ_[p] A), ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow, Circ.norm_p]
      exact mul_le_mul_of_nonneg_left (hM y) (Circ.qe _).le
  exact lt.not_ge ((ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (Circ.q0 (p := p)).le Circ.q1).mul_const M) all).trans (by rw [zero_mul]; positivity))

end ArtinAllFields.EF.An
