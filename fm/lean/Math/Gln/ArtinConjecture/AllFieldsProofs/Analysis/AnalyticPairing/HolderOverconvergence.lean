import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.IntegralBase
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.DualLattices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open ArtinAllFields ArtinAllFields.EF.An.Overconvergence
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]

variable (F) in
def IsHolder {R : Type} [CommRing R] (h a : ℕ) (Ω : GL (Fin N) K × GL (Fin N) K → R) : Prop := ∀ (d : GL (Fin N) K × GL (Fin N) K →₀ ℤ) (e : ℕ),
  (∀ g ∈ base N F h, ‖d.sum fun k n => n * g k‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) → (p : R) ^ e ∣ d.sum fun k n => n * Ω k

namespace HolderOverconvergence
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

theorem mu₂_dvd {a'} (H' : IsHolder F h a' Ω') {z} (k : ∀ x, z ∣ Ω x - Ω' x) (α β) : z ∣ PairMeasure F S s Ω α β - PairMeasure F S s Ω' α β :=
  mu_dvd (cont₂ H β) (cont₂ H' β) (fun x => mu_dvd (cont₁ H x) (cont₁ H' x) (fun _ => k _) β) α

theorem mu₂_add (H' : IsHolder F h a Ω') (α β) : PairMeasure F S s (Ω + Ω') α β = PairMeasure F S s Ω α β + PairMeasure F S s Ω' α β := by
  have k {s} {f g : GL (Fin N) K → E.𝔸 Λ} (hf hg α) : mu F s S Λ (fun x => f x + g x) α = mu F s S Λ f α + mu F s S Λ g α := congrFun (mu_add (f := f) (g := g) hf hg) α
  simp only [PairMeasure, Pi.add_apply, k (cont₁ H _) (cont₁ H' _), k (cont₂ H β) (cont₂ H' β)]

theorem mu₂_smul (z : E.𝔸 Λ) (α β) : PairMeasure F S s (z • Ω) α β = z * PairMeasure F S s Ω α β := by
  have k {s} {f : GL (Fin N) K → E.𝔸 Λ} (hf α) : mu F s S Λ (fun x => z * f x) α = z * mu F s S Λ f α := congrFun (mu_smul (f := f) hf z) α
  simp only [PairMeasure, Pi.smul_apply, smul_eq_mul, k (cont₁ H _), k (cont₂ H β)]

theorem map_mu₂ {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} {S' : Vec.Site K E'}
    [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (IsLocalRing.maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ']
    {π : G →ₜ* G'} (hπ : E.IsHom E' π) (e : ∀ z : Kˣ, ‖(z : K)‖ = 1 → π (S.π z) = S'.π z) (j : Λ →+* Λ') [IsLocalHom j]
    (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (α β) : Edge.map hπ j (PairMeasure F S s Ω α β) = PairMeasure F S' s (Edge.map hπ j ∘ Ω) α β := by
  rw [PairMeasure, map_mu hπ e j hj (cont₂ H β) (Function.support_subset_iff'.2 (zero₂ H β))]
  simp only [PairMeasure, Function.comp_def, fun x => map_mu (F := F) (s := !s) hπ e j hj (cont₁ H x) (Function.support_subset_iff'.2 fun _ n => zero₁ H (n ·.2)) β]
end

theorem mu₂_sum {Ω : J → GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ} (H : ∀ j, IsHolder F h a (Ω j)) (z : J → E.𝔸 Λ) (T : Finset J) (α β) :
    IsHolder F h a (∑ j ∈ T, z j • Ω j) ∧ PairMeasure F S s (∑ j ∈ T, z j • Ω j) α β = ∑ j ∈ T, z j * PairMeasure F S s (Ω j) α β := by
  let M := hol N F (E.𝔸 Λ) h a
  induction T using Finset.cons_induction with
  | empty => exact ⟨M.zero_mem, by simpa using mu₂_smul (S := S) (s := s) M.zero_mem 0 α β⟩
  | cons j T _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, mu₂_add (M.smul_mem (z j) (H j)) ih.1, mu₂_smul (H j), ih.2]
    exact ⟨M.add_mem (M.smul_mem _ (H j)) ih.1, rfl⟩

theorem near_over [Fintype J] {Ω : GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ} (H : IsHolder F h a Ω) {a' r α β} {g : J → GL (Fin N) K × GL (Fin N) K → Λ}
    (hg : ∀ j, IsHolder F h a' (g j)) (o : ∀ j, (PairMeasure F S s (algebraMap _ (E.𝔸 Λ) ∘ g j) α β).Over r r) (z : J → Iwasawa Λ G) {d : E.𝔸 Λ}
    (k : ∀ x, d ∣ Ω x - ∑ j, algebraMap _ _ (z j) * algebraMap _ _ (g j x)) : ∃ y : E.𝔸 Λ, y.Over r r ∧ d ∣ PairMeasure F S s Ω α β - y := by
  obtain ⟨u, v⟩ := mu₂_sum (S := S) (s := s) (fun j => hol_map (hg j) (algebraMap _ (E.𝔸 Λ))) (fun j => algebraMap _ _ (z j)) .univ α β
  refine ⟨_, ?_, mu₂_dvd H u (fun x => by rw [Finset.sum_apply]; exact k x) α β⟩
  rw [v]; exact .sum _ fun j _ => (o j).smul _

open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in
theorem map_z2 {G' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} {S' : Vec.Site K E'} {π : G →ₜ* G'} (hπ : E.IsHom E' π)
    (e : ∀ z : Kˣ, ‖(z : K)‖ = 1 → π (S.π z) = S'.π z) {Ω : GL (Fin N) K × GL (Fin N) K → Z2 p} (H : IsHolder F h a Ω) (α β) :
    Edge.map hπ (algebraMap (Z2 p) Λ) (PairMeasure F S s (algebraMap _ (E.𝔸 (Z2 p)) ∘ Ω) α β) = PairMeasure F S' s (algebraMap _ (E'.𝔸 Λ) ∘ algebraMap (Z2 p) Λ ∘ Ω) α β := by
  rw [map_mu₂ (hol_map H _) hπ e _ fun _ => rfl]
  refine congrArg (PairMeasure F S' s · α β) (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [IsScalarTower.algebraMap_apply (Z2 p) (Iwasawa (Z2 p) G) (E.𝔸 (Z2 p)), Edge.map_algebraMap, Iwasawa.mapCoeff_algebraMap, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]
end HolderOverconvergence
end ArtinAllFieldsProofs.AnalyticPairing
