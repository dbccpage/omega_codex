import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_trace
open ArtinGalois.Fam

section lim
variable {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))

def padicComplexUnitBall₄ : Subring ℂ_[p] where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at ha hb ⊢
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem unramCompletion_le_unitBall (hO : ∀ o ∈ O, ‖o‖ ≤ 1) : Obr O ≤ padicComplexUnitBall₄ := by
  refine Subring.topologicalClosure_minimal _ (Subring.closure_le.2 ?_) (isClosed_le continuous_norm continuous_const)
  rintro z (⟨o, ho, rfl⟩ | ⟨m, hm, hz⟩)
  · show ‖algebraMap (PadicAlgCl p) ℂ_[p] o‖ ≤ 1
    simpa using hO o ho
  · show ‖z‖ ≤ 1
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left _ |>.1 hm)
    have : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, norm_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0).1 this]

variable (hO : ∀ o ∈ O, ‖o‖ ≤ 1)
include hO

theorem unramCompletion_seq_bounded (a : ℕ → Obr O) : (fun n => (a n : ℂ_[p])) ∈ ArtinSoluble.Ultra.bdd ℂ_[p] :=
  ⟨1, .of_forall fun n => unramCompletion_le_unitBall O hO (a n).2⟩

def bddHom : (ℕ → Obr O) →+* ArtinSoluble.Ultra.bdd ℂ_[p] where
  toFun a := ⟨_, unramCompletion_seq_bounded O hO a⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ultralimitRingHom₂ : (ℕ → Obr O) →+* WW O :=
  (ArtinSoluble.Ultra.mk.comp (bddHom O hO)).codRestrict (WW O) fun a => ⟨_, fun n => (a n).2, ⟨unramCompletion_seq_bounded O hO a, rfl⟩⟩

theorem hasLim_ultralimitRingHom (a : ℕ → Obr O) : ArtinSoluble.Ultra.HasLim (fun n => (a n : ℂ_[p])) (ultralimitRingHom₂ O hO a : PadicComplexUltrapower p) :=
  ⟨unramCompletion_seq_bounded O hO a, rfl⟩

theorem ultralimitRingHom_congr {a b : ℕ → Obr O} (h : ∀ᶠ n in NatHyperfilter₂, a n = b n) : ultralimitRingHom₂ O hO a = ultralimitRingHom₂ O hO b := by
  apply Subtype.ext
  obtain ⟨_, hk⟩ := (hasLim_ultralimitRingHom O hO a).congr (b := fun n => (b n : ℂ_[p])) (h.mono fun n hn => by rw [hn])
  exact hk.symm

theorem ultralimitRingHom_const (a : Obr O) : (ultralimitRingHom₂ O hO (fun _ => a) : PadicComplexUltrapower p) = algebraMap ℂ_[p] (PadicComplexUltrapower p) a :=
  ((hasLim_ultralimitRingHom O hO _).unique (ArtinSoluble.Ultra.HasLim.const (a : ℂ_[p])))

omit hO in
theorem coeff_mul_fin {R Q : Type} [CommRing R] [CommGroup Q] [Fintype Q] (x y : MonoidAlgebra R Q) (q : Q) :
    (x * y).coeff q = ∑ a : Q, x.coeff a * y.coeff (a⁻¹ * q) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro a; exact zero_mul _

variable (Q : Type) [CommGroup Q] [Fintype Q]

def coeffwiseLimit (f : ℕ → MonoidAlgebra (Obr O) Q) : MonoidAlgebra (WW O) Q :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun q => ultralimitRingHom₂ O hO fun n => (f n).coeff q)

omit [CommGroup Q] in
theorem coeffwiseLimit_coeff (f : ℕ → MonoidAlgebra (Obr O) Q) (q : Q) :
    (coeffwiseLimit O hO Q f).coeff q = ultralimitRingHom₂ O hO fun n => (f n).coeff q := by
  simp [coeffwiseLimit]

def limQ : (ℕ → MonoidAlgebra (Obr O) Q) →+* MonoidAlgebra (WW O) Q where
  toFun := coeffwiseLimit O hO Q
  map_one' := by
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    rw [coeffwiseLimit_coeff]
    have h1 : (fun n => ((1 : ℕ → MonoidAlgebra (Obr O) Q) n).coeff q) =
        fun _ => (1 : MonoidAlgebra (Obr O) Q).coeff q := rfl
    rw [h1]
    apply Subtype.ext
    rw [ultralimitRingHom_const, MonoidAlgebra.one_def, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  map_mul' f g := by
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    rw [coeffwiseLimit_coeff, coeff_mul_fin]
    simp only [coeffwiseLimit_coeff]
    rw [show (fun n => ((f * g) n).coeff q) =
        ∑ a : Q, ((fun n => (f n).coeff a) * fun n => (g n).coeff (a⁻¹ * q)) from by
      funext n; simp [Finset.sum_apply, coeff_mul_fin]]
    simp only [map_sum, map_mul]
  map_zero' := by
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    rw [coeffwiseLimit_coeff]
    exact map_zero (ultralimitRingHom₂ O hO)
  map_add' f g := by
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeffwiseLimit_coeff, coeffwiseLimit_coeff, coeffwiseLimit_coeff]
    exact map_add (ultralimitRingHom₂ O hO) (fun n => (f n).coeff q) (fun n => (g n).coeff q)

theorem coeff_groupRingUltralimit (f : ℕ → MonoidAlgebra (Obr O) Q) (q : Q) :
    (limQ O hO Q f).coeff q = ultralimitRingHom₂ O hO fun n => (f n).coeff q := coeffwiseLimit_coeff O hO Q f q

omit hO in
theorem coeff_mapDomain_eq_sum {R Q Q' : Type} [CommRing R] [Monoid Q] [Monoid Q'] [Fintype Q] (φ : Q → Q')
    (x : MonoidAlgebra R Q) (q' : Q') :
    (MonoidAlgebra.mapDomain φ x).coeff q' = ∑ q : Q, if φ q = q' then x.coeff q else 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  | single a r =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_eq_single a]
    · simp [MonoidAlgebra.coeff_single]
    · intro b _ hb
      simp [MonoidAlgebra.coeff_single, Ne.symm hb]
    · simp

theorem mapDomain_groupRingUltralimit {Q' : Type} [CommGroup Q'] [Fintype Q'] (φ : Q →* Q') (f : ℕ → MonoidAlgebra (Obr O) Q) :
    MonoidAlgebra.mapDomain φ (limQ O hO Q f) = limQ O hO Q' fun n => MonoidAlgebra.mapDomain φ (f n) := by
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q' => ?_
  rw [coeff_mapDomain_eq_sum, coeff_groupRingUltralimit]
  simp only [coeff_groupRingUltralimit, coeff_mapDomain_eq_sum]
  rw [show (fun n => ∑ q : Q, if φ q = q' then (f n).coeff q else 0) =
      ∑ q : Q, if φ q = q' then (fun n => (f n).coeff q) else 0 from by
    funext n; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun q _ => ?_; split_ifs <;> rfl]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

theorem groupRingUltralimit_congr {f g : ℕ → MonoidAlgebra (Obr O) Q} (h : ∀ᶠ n in NatHyperfilter₂, f n = g n) :
    limQ O hO Q f = limQ O hO Q g := by
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q => ?_
  rw [coeff_groupRingUltralimit, coeff_groupRingUltralimit]
  exact ultralimitRingHom_congr O hO (h.mono fun n hn => by rw [hn])
end lim

end ArtinGaloisProofs.F8_trace
