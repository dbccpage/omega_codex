import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.IwasawaAlgebraLift
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Topology Iwasawa IsLocalRing

variable {R : Type} [CommRing R] [IsLocalRing R]

theorem pow_step {p : ℕ} (hp : (p : R) ∈ maximalIdeal R) {x : R} (h1 : x - 1 ∈ maximalIdeal R) {k : ℕ}
    (hk : x - 1 ∈ maximalIdeal R ^ k) : x ^ p - 1 ∈ maximalIdeal R ^ (k + 1) := by
  rw [← geom_sum_mul x p, pow_succ']
  refine Ideal.mul_mem_mul ?_ hk
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hx : Ideal.Quotient.mk (maximalIdeal R) x = 1 := by
    rw [← map_one (Ideal.Quotient.mk (maximalIdeal R))]; exact Ideal.Quotient.eq.2 h1
  rw [map_sum]
  simp only [map_pow, hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal R)) p]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hp

theorem pow_pow_mem {p : ℕ} (hp : (p : R) ∈ maximalIdeal R) (n : ℕ) :
    ∀ {x : R}, x - 1 ∈ maximalIdeal R → x ^ p ^ n - 1 ∈ maximalIdeal R ^ (n + 1) := by
  induction n with
  | zero => intro x h; simpa using h
  | succ n ih =>
    intro x h
    rw [pow_succ p n, pow_mul]
    exact pow_step hp (Ideal.pow_le_self (Nat.succ_ne_zero n) (ih h)) (ih h)

def congKer {G : Type} [Group G] (ψ : G →* Rˣ) (I : Ideal R) : Subgroup G :=
  ((Units.map (Ideal.Quotient.mk I).toMonoidHom).comp ψ).ker

omit [IsLocalRing R] in
theorem mem_congKer {G : Type} [Group G] {ψ : G →* Rˣ} {I : Ideal R} {g : G} :
    g ∈ congKer ψ I ↔ (ψ g : R) - 1 ∈ I := by
  rw [congKer, MonoidHom.mem_ker, Units.ext_iff]
  simpa using Ideal.Quotient.eq (I := I) (x := (ψ g : R)) (y := 1)

variable {p : ℕ} {K : Subgroup (𝔾 p)} {S : Set (Place p)}

theorem clKer_le_congKer (hp : (p : R) ∈ maximalIdeal R) (ψ : K →* Rˣ)
    (h1 : ∀ g, (ψ g : R) - 1 ∈ maximalIdeal R) (hu : ∀ w ∉ S, ∀ g : K, (g : 𝔾 p) ∈ w.I → ψ g = 1) {n : ℕ}
    (hopen : IsOpen (congKer ψ (maximalIdeal R ^ n) : Set K)) : clKer K S ≤ congKer ψ (maximalIdeal R ^ n) := by
  refine sInf_le ⟨hopen, Abelianization.commutator_subset_ker _, ⟨n, fun g => ?_⟩, fun w hw g hg => ?_⟩
  · rw [mem_congKer, map_pow, Units.val_pow_eq_pow_val]
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (pow_pow_mem hp n (h1 g))
  · rw [mem_congKer, hu w hw g (Subgroup.mem_subgroupOf.1 hg)]
    simp

theorem exists_descent [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R) (ψ : K →* Rˣ)
    (h1 : ∀ g, (ψ g : R) - 1 ∈ maximalIdeal R) (hu : ∀ w ∉ S, ∀ g : K, (g : 𝔾 p) ∈ w.I → ψ g = 1)
    (hc : ∀ n : ℕ, ∀ᶠ g in 𝓝 (1 : K), (ψ g : R) - 1 ∈ maximalIdeal R ^ n) :
    ∃ φ : Cl K S →* Rˣ, AdicCont (maximalIdeal R) φ ∧ ∀ g, φ (toCl K S g) = ψ g := by
  have hopen : ∀ n, IsOpen (congKer ψ (maximalIdeal R ^ n) : Set K) := fun n =>
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
      filter_upwards [hc n] with g hg
      exact mem_congKer.2 hg)
  have htriv : clKer K S ≤ ψ.ker := fun g hg => by
    refine MonoidHom.mem_ker.2 (Units.ext (eq_of_forall_mk_eq (maximalIdeal R) fun n => ?_))
    rw [Units.val_one]
    exact Ideal.Quotient.eq.2 (mem_congKer.1 (clKer_le_congKer hp ψ h1 hu (hopen n) hg))
  refine ⟨(QuotientGroup.lift (clKer K S) ψ htriv : K ⧸ clKer K S →* Rˣ), fun n => ?_, fun g => rfl⟩
  refine ⟨⟨(congKer ψ (maximalIdeal R ^ n)).map (toCl K S).toMonoidHom,
    QuotientGroup.isOpenMap_coe _ (hopen n)⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact mem_congKer.1 hg

theorem eventually_eq_one [Fact p.Prime] (ω : K →ₜ* ℤ_[p]ˣ) (hω : ∀ g, ω g ^ 2 = 1) :
    ∀ᶠ g in 𝓝 (1 : K), ω g = 1 := by
  have hne : (-1 : ℤ_[p]ˣ) ≠ 1 := fun h => neg_ne_self.2 (one_ne_zero (α := ℤ_[p])) (congrArg Units.val h)
  have hev : ∀ᶠ g in 𝓝 (1 : K), ω g ≠ -1 :=
    (ω.continuous_toFun.tendsto 1).eventually (eventually_ne_nhds (by simp [hne.symm]))
  filter_upwards [hev] with g hg
  have h2 : ((ω g : ℤ_[p]ˣ) : ℤ_[p]) * (ω g : ℤ_[p]ˣ) = 1 := by
    rw [← Units.val_mul, ← sq, hω g, Units.val_one]
  rcases mul_self_eq_one_iff.1 h2 with h | h
  · exact Units.ext h
  · exact absurd (Units.ext (by simpa using h)) hg

end ArtinAllFieldsLemmas.IwasawaAlgebraLift

namespace ArtinAllFieldsProofs.C.Spec
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Topology Iwasawa IsLocalRing ArtinAllFieldsLemmas.IwasawaAlgebraLift

theorem lift_holds : ArtinAllFieldsProofs.C.Spec.Lift := by
  unfold ArtinAllFieldsProofs.C.Spec.Lift
  intro p _ K S W R _ _ _ _ _ χ ω hrep hω hur hres
  let ω' : K.toSubgroup →* Rˣ :=
    (Units.map ((algebraMap W R).comp (algebraMap ℤ_[p] W)).toMonoidHom).comp ω.toMonoidHom
  have hsq : ∀ g, (ω' g : R) * ω' g = 1 := fun g => by
    rw [← Units.val_mul, ← map_mul]
    show ((Units.map _ (ω (g * g)) : Rˣ) : R) = 1
    rw [map_mul ω, ← sq, hω, map_one, Units.val_one]
  have hp : (p : R) ∈ maximalIdeal R := hrep.p_mem
  have h1 : ∀ g, ((χ * ω') g : R) - 1 ∈ maximalIdeal R := fun g => by
    have h := Ideal.mul_mem_right (ω' g : R) _ (hres g)
    rw [sub_mul] at h
    simpa [hsq g] using (show (χ g : R) * ω' g - (ω' g : R) * ω' g ∈ maximalIdeal R from h)
  have hu : ∀ w ∉ S, ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ w.I → (χ * ω') g = 1 := fun w hw g hg => by
    have hχ : χ g = 1 := Units.ext (by
      have h := congrFun (congrFun (hrep.unr g ⟨w, hw, hg⟩) ()) ()
      simpa using h)
    have hω1 : ω' g = 1 := by
      show Units.map _ (ω g) = 1
      rw [hur w hw g hg, map_one]
    rw [MonoidHom.mul_apply, hχ, hω1, one_mul]
  have hχc := isCont_char_iff.1 (show IsCont R fun g => (χ g : R) by simpa using hrep.cont () ())
  have hc : ∀ n : ℕ, ∀ᶠ g in 𝓝 (1 : K.toSubgroup), ((χ * ω') g : R) - 1 ∈ maximalIdeal R ^ n := fun n => by
    filter_upwards [hχc n, eventually_eq_one ω hω] with g hg hg1
    have hω1 : ω' g = 1 := by
      show Units.map _ (ω g) = 1
      rw [hg1, map_one]
    simpa [hω1] using hg
  obtain ⟨φ, hφ, e⟩ := exists_descent hp (χ * ω') h1 hu hc
  refine ⟨⟨eval (algebraMap W R) (maximalIdeal R) φ hφ, eval_algebraMap _ _ φ hφ⟩, fun g => ?_⟩
  change eval (algebraMap W R) (maximalIdeal R) φ hφ (of W (toCl _ S g)) * (ω' g : R) = χ g
  rw [eval_of, e, MonoidHom.mul_apply, Units.val_mul, mul_assoc, hsq, mul_one]

end ArtinAllFieldsProofs.C.Spec
