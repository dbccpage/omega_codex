import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors.SerreCondition
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa
open ArtinSoluble.L.Rep.Minors (Frames)
open MC (𝕆)
open scoped MC An
variable {Λ B A A' ι : Type} [CommRing Λ] [CommRing B] [CommRing A] [CommRing A'] [Fintype ι]

structure Thick (f : Λ →+* B) (r : B →+* Λ) : Prop where
  inv : ∀ a, r (f a) = a
  nil : IsNilpotent (RingHom.ker r)

namespace Thick
variable {f : Λ →+* B} {r : B →+* Λ} (h : Thick f r) {φ : A →+* A'} {ψ : A' →+* A} {g : B →+* A'} {e : ι → B}
include h

theorem sub (x) : IsNilpotent (f (r x) - x) := Exists.imp (fun n (k : RingHom.ker r ^ n = 0) => k.le (Ideal.pow_mem_pow (by simp [h.inv]) n)) h.nil

theorem isUnit_iff (q : B →+* A) (x) : IsUnit (q x) ↔ IsUnit (q (f (r x))) :=
  ⟨fun u => by simpa using ((h.sub x).map q).isUnit_add_right_of_commute u (.all _ _), fun u => by simpa using ((h.sub x).map q).neg.isUnit_add_right_of_commute u (.all _ _)⟩

theorem map (inv : ∀ a, ψ (φ a) = a) (k : RingHom.ker ψ ≤ (RingHom.ker r).map g) : Thick φ ψ := by
  obtain ⟨n, z⟩ := h.nil
  exact ⟨inv, n, bot_unique ((Ideal.pow_right_mono k n).trans (by simp [← Ideal.map_pow, z]))⟩

theorem span (inv : ∀ a, ψ (φ a) = a) (k : RingHom.ker ψ ≤ (RingHom.ker r).map g) (j : Λ → A) (c : ∀ a, φ (j a) = g (f a)) (F : Frames f 1 e) (x) :
    ∃ s : ι → A, x = ∑ i, g (e i) * φ (s i) := by
  obtain ⟨S, hS⟩ : ∃ S : AddSubgroup A', ∀ x, x ∈ S ↔ ∃ s : ι → A, x = ∑ i, g (e i) * φ (s i) :=
    ⟨(AddMonoidHom.mk' (fun s : ι → A => ∑ i, g (e i) * φ (s i)) (by simp [mul_add, Finset.sum_add_distrib])).range, fun _ => exists_congr fun _ => eq_comm⟩
  have (n : ℕ) (a : B) (z : ∀ c ∈ RingHom.ker r ^ n, c * a = 0) (x : A') : g a * x ∈ S := by
    induction n generalizing a x with
    | zero => simp [show a = 0 by simpa using z 1]
    | succ n ih =>
      have (y : A') (m : y ∈ Ideal.span (g '' RingHom.ker r)) : ∀ w, g a * (w * y) ∈ S := by
        induction m using Submodule.span_induction with
        | mem y m =>
          obtain ⟨b, hb, rfl⟩ := m
          intro w
          convert ih (b * a) (fun c l => mul_assoc c b a ▸ z _ (Ideal.mul_mem_mul l hb)) w using 1; rw [map_mul]; ring
        | zero => simp
        | add _ _ _ _ u v => exact fun w => by simpa only [mul_add] using add_mem (u w) (v w)
        | smul b _ _ u => exact fun w => by simpa [mul_assoc] using u (w * b)
      rw [show g a * x = g a * (1 * (x - φ (ψ x))) + g (1 * a) * φ (ψ x) by rw [one_mul a]; ring]
      obtain ⟨s, q⟩ := F.span a
      exact add_mem (this _ (k (by simp [inv])) 1) ((hS _).2 ⟨fun i => j (s i) * ψ x, by rw [q]; simp [c, Finset.sum_mul, mul_assoc]⟩)
  obtain ⟨n, z⟩ := h.nil
  exact (hS x).1 (by simpa using this n 1 (by simp [z]) x)

theorem isUnit_frac [IsDomain Λ] (F : Frames f 1 e) (x) : IsUnit (algebraMap B (FractionRing B) x) ↔ r x ≠ 0 := by
  have := r.domain_nontrivial
  refine (h.isUnit_iff _ x).trans ⟨fun u z => by simp [z] at u, fun n => IsLocalization.map_units (M := nonZeroDivisors B) _ ⟨_, mem_nonZeroDivisors_iff_right.2 fun y z => ?_⟩⟩
  obtain ⟨s, k⟩ := F.span y
  rw [one_mul] at k
  have (i : ι) := (mul_eq_zero.1 (F.indep (fun i => s i * r x) (by simpa [k, Finset.sum_mul, mul_assoc] using z) i)).resolve_right n
  simp [k, this]
end Thick

theorem frames [Algebra Λ B] (b : Module.Basis ι Λ B) : Frames (algebraMap Λ B) 1 b := by
  constructor <;> simp only [mul_comm (b _), ← Algebra.smul_def, one_mul]
  exacts [Fintype.linearIndependent_iff.1 b.linearIndependent, fun y => ⟨_, (b.sum_repr y).symm⟩]

theorem bdry_congr [IsNoetherianRing A] {I : Ideal A} {T : A} (J : Ideal (L.Bdry I T)) (F : L.Bdry I T →+* L.Bdry I T)
    (h : ∀ a : A, algebraMap A _ a - F (algebraMap A _ a) ∈ J) (x) : x - F x ∈ J := by
  have := IsHausdorff.of_le_jacobson (L.Bdry.ideal I T) (L.Bdry I T ⧸ J) (IsAdicComplete.le_jacobson_bot _)
  have := (IsHausdorff.map_algebraMap_iff (S := L.Bdry I T ⧸ J)).2 this
  exact Ideal.Quotient.eq.1 (RingHom.congr_fun (L.Bdry.hom_ext ((L.Bdry.ideal I T).map (algebraMap _ (L.Bdry I T ⧸ J))) (F := Ideal.Quotient.mk J) (F' := (Ideal.Quotient.mk J).comp F)
    (fun a m => Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m)) fun a => Ideal.Quotient.eq.2 (h a)) x)

variable [IsCNL Λ] [IsCNL B]

theorem ext𝕆 {x y : 𝕆 Λ} (h : ∀ k, x.coeff k = y.coeff k) : x = y := sub_eq_zero.1 <| by
  simpa using (MC.𝕆.mem_map_iff (J := ⊥) (x := x - y)).2 fun k => by simp [(MC.𝕆.isLinear_coeff (R := Λ) k).map_sub, h]
theorem coeff_zero (k) : (0 : 𝕆 Λ).coeff k = 0 := (MC.𝕆.isLinear_coeff k).map_zero
theorem coeff_comb (a : ι → Λ) (x : ι → 𝕆 Λ) (k) : (∑ i, algebraMap Λ (𝕆 Λ) (a i) * x i).coeff k = ∑ i, a i * (x i).coeff k := by
  simp only [← (MC.𝕆.isLinear_coeff (R := Λ) k).mk'_apply, ← Algebra.smul_def, map_sum, map_smul, smul_eq_mul]
theorem map_alg (f : Λ →+* B) [IsLocalHom f] (a) : MC.𝕆.map f (algebraMap Λ _ a) = algebraMap B _ (f a) := by
  rw [← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C, MC.𝕆.of_C]
theorem ker𝕆 (r : B →+* Λ) [IsLocalHom r] : RingHom.ker (MC.𝕆.map r) ≤ (RingHom.ker r).map (algebraMap B _) :=
  fun x z => MC.𝕆.mem_map_iff.2 fun k => by rw [RingHom.mem_ker, ← MC.𝕆.coeff_map, RingHom.mem_ker.1 z, coeff_zero]
theorem local𝕆 : IsLocalHom (algebraMap Λ (𝕆 Λ)) := ⟨fun _ u => not_not.1 fun n => (MC.𝕆.maximalIdeal_eq (R := Λ)).ge (Ideal.mem_map_of_mem (I := maximalIdeal Λ) _ n) u⟩

theorem frames𝕆 [Algebra Λ B] [IsLocalHom (algebraMap Λ B)] (b : Module.Basis ι Λ B) : Frames (MC.𝕆.map (algebraMap Λ B)) 1 fun i => algebraMap B _ (b i) where
  indep r z i := ext𝕆 fun k => ((frames b).indep (fun i => (r i).coeff k) (by simpa [coeff_comb, coeff_zero] using congrArg (MC.𝕆.coeff k) z) i).trans (coeff_zero k).symm
  span y := by
    have := Module.Finite.of_basis b
    obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal B) (J := (maximalIdeal Λ).map (algebraMap Λ B)) (by
      rw [Ideal.radical_eq_sInf]
      exact le_sInf fun P ⟨l, q⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := Λ) P
        ((maximalIdeal.isMaximal Λ).eq_of_le (Ideal.comap_ne_top _ q.ne_top) (Ideal.map_le_iff_le_comap.1 l) ▸ maximalIdeal.isMaximal Λ))).ge) (IsNoetherian.noetherian _)
    choose r h using fun i => (MC.𝕆.exists_iff (c := fun k => b.repr (y.coeff k) i)).2 fun e => (MC.𝕆.exists_iff.1 ⟨y, fun _ => rfl⟩ (n * e)).mono fun k m => by
      have : y.coeff k ∈ maximalIdeal Λ ^ e • (⊤ : Submodule Λ B) := by
        rw [Ideal.smul_top_eq_map, Ideal.map_pow]; rw [pow_mul] at m; exact Ideal.pow_right_mono le e m
      simpa using Submodule.smul_top_le_comap_smul_top _ (b.coord i) this
    exact ⟨r, ext𝕆 fun k => by rw [coeff_comb]; simp [h, mul_comm (b _), ← Algebra.smul_def]⟩

variable {p : ℕ} [Fact p.Prime] [PComplete p Λ] [PComplete p B] {f : Λ →+* B} {r : B →+* Λ} [IsLocalHom f] [IsLocalHom r] (h : Thick f r) {e : ι → B}
include h

theorem Thick.laurent : Thick (MC.𝕆.map f) (MC.𝕆.map r) := h.map (fun _ => ext𝕆 fun k => by rw [MC.𝕆.coeff_map, MC.𝕆.coeff_map, h.inv]) (ker𝕆 r)

theorem Thick.mapCoeff_mapCoeff_eq_self {G : Type} [CommGroup G] [TopologicalSpace G] (a) : mapCoeff G r (mapCoeff G f a) = a :=
  ext_coeff fun _ _ => by rw [coeff_proj_mapCoeff, coeff_proj_mapCoeff, h.inv]

theorem Thick.edge {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] [IsDomain Λ] (E : L.Edge p G) (F : Frames f 1 e) (x) :
    IsUnit (algebraMap (E.𝔸 B) (FractionRing (E.𝔸 B)) x) ↔ E.spec r x ≠ 0 := by
  have : RingHom.id _ = (E.spec r).comp (E.spec f) := L.Bdry.hom_ext (E.𝕀 Λ) (fun _ m => Ideal.mem_map_of_mem (algebraMap _ (E.𝔸 Λ)) m) fun a => by
    rw [RingHom.comp_apply, (E.extends_spec f).eq, (E.extends_spec r).eq, h.mapCoeff_mapCoeff_eq_self]; rfl
  have inv (a) : E.spec r (E.spec f a) = a := RingHom.congr_fun this.symm a
  exact (h.map inv (E.ker_spec r).le).isUnit_frac (e := fun i => algebraMap B _ (e i)) ⟨F.indep_edge E, fun _ => h.span inv (E.ker_spec r).le _ (E.spec_algebraMap f) F _⟩ x

theorem Thick.two {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : L.Edge p G} (F : Frames f 1 e) {φ : An.Two E Λ →+* An.Two E B} {ψ : An.Two E B →+* An.Two E Λ}
    (a : ∀ x, φ (An.Two.of E Λ x) = An.Two.of E B (mapCoeff G (PowerSeries.map f) x)) (b : ∀ x, ψ (An.Two.of E B x) = An.Two.of E Λ (mapCoeff G (PowerSeries.map r) x))
    (inv : ∀ x, ψ (φ x) = x) : Thick φ ψ ∧ ∀ x, ∃ s : ι → An.Two E Λ, x = ∑ i, An.Two.of E B (algebraMap (PowerSeries B) _ (.C (e i))) * φ (s i) := by
  suffices k : RingHom.ker ψ ≤ (RingHom.ker r).map ((An.Two.of E B).comp ((algebraMap (PowerSeries B) _).comp PowerSeries.C)) by
    have := h.span inv k (fun c => An.Two.of E Λ (algebraMap (PowerSeries Λ) _ (.C c))) (fun c => by simp only [a, mapCoeff_algebraMap, PowerSeries.map_C, RingHom.comp_apply]) F
    simp only [RingHom.comp_apply] at this
    exact ⟨h.map inv k, this⟩
  rw [← Ideal.map_map, ← Ideal.map_map]
  set J := (((RingHom.ker r).map PowerSeries.C).map (algebraMap (PowerSeries B) _)).map (An.Two.of E B)
  have := bdry_congr (I := An.Two.Aux.diagonalIdeal E B) (T := An.Two.Aux.elt E B) J (φ.comp ψ) fun x => show An.Two.of E B x - φ (ψ (An.Two.of E B x)) ∈ J by
    rw [b, a, ← map_sub]
    refine Ideal.mem_map_of_mem _ (Ideal.map_mono (fun s z => ?_) ((ker_mapCoeff (G := G) (PowerSeries.map r) (IsNoetherian.noetherian _)).le
      ((RingHom.sub_mem_ker_iff _).2 (ext_coeff fun _ _ => by simp only [coeff_proj_mapCoeff]; ext; simp [h.inv]))))
    exact (L.Bdry.mem_map_iff_of_pi (α := Unit →₀ ℕ) (PowerSeries.C (R := B)) (AddEquiv.refl _) (fun c s i => MvPowerSeries.coeff_C_mul i s c) _ s).2 fun i => by
      rw [RingHom.mem_ker] at z ⊢; exact congrArg (fun s : PowerSeries Λ => MvPowerSeries.coeff i s) z
  intro x z
  have : x - φ (ψ x) ∈ J := this x
  rwa [RingHom.mem_ker.1 z, map_zero, sub_zero] at this

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
