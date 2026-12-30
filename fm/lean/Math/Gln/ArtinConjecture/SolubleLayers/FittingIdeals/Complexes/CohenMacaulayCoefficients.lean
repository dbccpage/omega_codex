import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.BundleFamily
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Hartogs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.BigCohenMacaulay
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness

namespace ArtinSoluble.R.Big
open IsLocalRing RingTheory.Sequence
open scoped Pointwise

section
variable {R B : Type} (S : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [CommRing B] [IsLocalRing B]
  [CommRing S] [Algebra R S] [CA.IsBigCM R S] (r : Reduction R B) (hu : r.u ≠ 0)
include hu

theorem regular_mod {n : ℕ} {x : Fin n → R} (h : CA.IsParam fun i => r.π (x i)) :
    IsWeaklyRegular (S ⧸ Ideal.span {algebraMap R S r.u}) (List.ofFn fun i => algebraMap R S (x i)) := by
  have h := (CA.isParam_cons r.π r.surj (mem_nonZeroDivisors_of_ne_zero hu)
    (Ideal.ext fun a => by rw [RingHom.mem_ker, r.ker, Ideal.mem_span_singleton]) h).isWeaklyRegular S
  rw [← isWeaklyRegular_map_algebraMap_iff S, List.ofFn_cons, List.map_cons, isWeaklyRegular_cons_iff, List.map_ofFn] at h
  have e : algebraMap R S r.u • (⊤ : Submodule S S) = Ideal.span {algebraMap R S r.u} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  exact ((Submodule.quotEquivOfEq _ _ e).isWeaklyRegular_congr _).1 h.2

variable [IsDomain B] [IsNoetherianRing B]

theorem dvd_of_dvd_mul {h : R} (hh : r.π h ≠ 0) {x : S} (hx : algebraMap R S r.u ∣ algebraMap R S h * x) :
    algebraMap R S r.u ∣ x := by
  by_cases k : IsUnit (r.π h)
  · have := IsLocalHom.of_surjective r.π r.surj
    exact ((k.of_map _ _).map (algebraMap R S)).dvd_mul_left.1 hx
  have := regular_mod S r hu (x := fun _ : Fin 1 => h) (CA.isParam_of_height (fun _ => k) fun P _ hP => by
    simp only [Fintype.card_unique, Nat.cast_one]
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    exact hh (hP 0))
  rw [List.ofFn_succ, List.ofFn_zero, isWeaklyRegular_singleton_iff] at this
  exact Ideal.mem_span_singleton.1 (mem_of_isSMulRegular_quotient_of_smul_mem this (Ideal.mem_span_singleton.2 hx))

theorem ringHyp_of [CharZero R] {p : ℕ} (hp : (p : B) = 0) : Glue.RingHyp p (algebraMap R S r.u) where
  complete := by
    have := CA.IsBigCM.complete' R S
    refine CA.isAdicComplete_of_le (I := (maximalIdeal R).map (algebraMap R S)) ?_ (Submodule.fg_span_singleton _)
    exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ fun h => (h.map r.π).ne_zero r.π_u)
  dvd := by simpa using map_dvd (algebraMap R S) ((r.ker p).1 (by simpa))
  regular x h := CA.IsBigCM.isSMulRegular S hu (by simpa [Algebra.smul_def])
  nat n hn := by
    obtain ⟨e, h, h1, h2⟩ := WfDvdMonoid.max_power_factor' (a₀ := (n : R)) (x := r.u) (Nat.cast_ne_zero.2 hn)
      fun h => (h.map r.π).ne_zero r.π_u
    exact ⟨e, algebraMap R S h, by simpa using congrArg (algebraMap R S) h2, fun x => dvd_of_dvd_mul S r hu (mt (r.ker h).1 h1)⟩

end

theorem torsionFree (R S : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [CharZero R] [CommRing S]
    [Algebra R S] [CA.IsBigCM R S] : IsAddTorsionFree S :=
  ⟨fun n hn a b h => CA.IsBigCM.isSMulRegular S (u := (n : R)) (Nat.cast_ne_zero.2 hn)
    (by simpa only [Nat.cast_smul_eq_nsmul] using h)⟩

variable {p : ℕ} [Fact p.Prime] (D : Setting p) (X : SliceRing p D.d) [X.Principal]

theorem hasBigCM : CA.HasBigCM (Iwasawa X.Λ D.Γ) := by
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) D.Γ
  exact CA.hasBigCM_of_equiv (Iwasawa.coords X.Λ e).symm.toRingEquiv

theorem u_ne_zero : (X.reduction D.Γ).u ≠ 0 := by
  rw [SliceRing.reduction_u, Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact X.u_ne_zero

variable (ℭ : Type) [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ] [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ]

theorem ringHyp : Glue.RingHyp p (algebraMap (Iwasawa X.Λ D.Γ) ℭ (algebraMap X.Λ _ X.u)) :=
  ringHyp_of ℭ (X.reduction D.Γ) (u_ne_zero D X) (CharP.cast_eq_zero _ p)

variable {D X}

theorem base (K : D.Cover X 5) : ModelComparison₂.Base (algebraMap (Iwasawa X.Λ D.Γ) ℭ (algebraMap X.Λ _ X.u))
    (fun i => algebraMap _ ℭ (K.lift i)) ((maximalIdeal (Iwasawa X.Λ D.Γ)).map (algebraMap _ ℭ)) where
  deep := Cech.deep_of_regular (regular_mod ℭ (X.reduction D.Γ) (u_ne_zero D X) (x := K.lift)
    (by simp only [K.π_lift]; exact K.isParam))
  reg := .of_right_eq_zero_of_smul (ringHyp D X ℭ).regular
  mem := Ideal.mem_map_of_mem _ fun h => (h.map (X.reduction D.Γ).π).ne_zero (X.reduction D.Γ).π_u

end ArtinSoluble.R.Big
