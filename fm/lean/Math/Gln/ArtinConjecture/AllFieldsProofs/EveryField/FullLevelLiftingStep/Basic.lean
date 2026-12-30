import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ConjugationRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Charts
import Gln.ArtinConjecture.AllFields.Selmer.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime]

structure Hyp (D : Setting p) (n : ℕ) (M₁ M₂ : Subgroup (𝔾 p)) (Z : Set (Place p)) {R : Type} [CommRing R] [CA.IsCNL R]
    (𝒜 : Subalgebra R (Mat n R)) (𝔟 : Ideal R) (𝔠 : Place p → Ideal R) (c x : 𝔾 p → Mat n R) {σ : Type}
    (v : σ → Place p) (e : σ → Mat n R) : Prop where
  hQ : IsTrivialisingSubgroupPair D n M₁ M₂
  hZ : ArtinSoluble.IsLevel D.K.G Z
  hZF : IsStable D.F Z
  hZA : ∀ w ∈ Z, w ∈ pPlaces p ∨ (w.IsMoving ∧ w.D ≤ D.Γ)
  hp : ¬ IsUnit (p : R)
  hv : IsReps D.F (pPlaces p) v
  h𝔠 : ∀ w, 𝔟 ≤ 𝔠 w ∧ 𝔠 w ≠ ⊤ ∧ ∀ g ∈ D.F, 𝔠 (g • w) = 𝔠 w
  hgen : ∃ s : Finset (Mat n R), s.card ≤ 2 * (n + 1) ^ 2 ∧ Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule
  htr : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜
  hnorm : ∀ g ∈ D.k, ∀ a ∈ 𝒜, c g * a * c g⁻¹ ∈ 𝒜
  hc : IsPar D Z 𝔠 ⊥ c
  he : ∀ i, e i ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule
  hF : Fills D M₂ Z
  hx : IsOrdSol D Z 𝒜 (IsLocalRing.maximalIdeal R) 𝔠 (𝔟 • 𝒜.toSubmodule) (𝔟 • 𝒜.toSubmodule) c x v e

def Unr (D : Setting p) (Z : Set (Place p)) {R : Type} [CommRing R] {n : ℕ} (J : Submodule R (Mat n R))
    (x : 𝔾 p → Mat n R) : Prop :=
  ∀ w ∉ Z, ∀ g ∈ D.k, ∀ j ∈ w.I, j ∈ D.k → Cong J (x (g * j)) (x g)

def Goal (D : Setting p) {n : ℕ} (Z : Set (Place p)) {R : Type} [CommRing R] [CA.IsCNL R] (𝒜 : Subalgebra R (Mat n R))
    (𝔟 : Ideal R) (𝔠 : Place p → Ideal R) (c x : 𝔾 p → Mat n R) {σ : Type} (v : σ → Place p) (e : σ → Mat n R) : Prop :=
  ∃ (x₁ : 𝔾 p → Mat n R) (e₁ f₁ : σ → Mat n R),
    IsOrdSol2 D Z 𝒜 (IsLocalRing.maximalIdeal R) 𝔠 ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule)
      (𝔟 • 𝒜.toSubmodule) c x₁ v e₁ f₁ ∧
    (∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (x₁ g) (x g)) ∧ (∀ i, e₁ i - e i ∈ 𝔟 • 𝒜.toSubmodule) ∧
    ∀ i, (1 + f₁ i).transpose * (1 + e₁ i) - 1 ∈ 𝔟 • 𝒜.toSubmodule ∧ f₁ i ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule

section Cong
variable {R : Type} [CommRing R] {n : ℕ} {𝒜 : Subalgebra R (Mat n R)}

theorem cong_trans {I : Ideal R} (hI : I * I ≤ I) {a b d : Mat n R} (h1 : Cong (I • 𝒜.toSubmodule) a b)
    (h2 : Cong (I • 𝒜.toSubmodule) b d) : Cong (I • 𝒜.toSubmodule) a d := by
  obtain ⟨e, he, rfl⟩ := h1
  obtain ⟨f, hf, rfl⟩ := h2
  refine ⟨e + f + e * f, add_mem (add_mem he hf) (Submodule.smul_mono_left hI (mul_mem_smul_smul he hf)), ?_⟩
  noncomm_ring

end Cong


section Facts
variable {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type} [CommRing R] [CA.IsCNL R]
  {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R} {σ : Type}
  {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.c_le (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (w : Place p) : 𝔠 w ≤ IsLocalRing.maximalIdeal R :=
  IsLocalRing.le_maximalIdeal (H.h𝔠 w).2.1

theorem Hyp.b_le (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : 𝔟 ≤ IsLocalRing.maximalIdeal R :=
  (H.h𝔠 D.E.v).1.trans (H.c_le D.E.v)

theorem Hyp.p_mem (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : (p : R) ∈ IsLocalRing.maximalIdeal R :=
  (IsLocalRing.mem_maximalIdeal _).2 H.hp

theorem Hyp.c_mul (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g h : 𝔾 p} (hg : g ∈ D.k) (hh : h ∈ D.k) :
    c (g * h) = c g * c h := by
  obtain ⟨e, he, h1⟩ := H.hc.mul g hg h hh
  rw [Submodule.mem_bot] at he
  rw [h1, he, add_zero, one_mul]

theorem Hyp.det_c (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hg : g ∈ D.k) : IsUnit (c g).det :=
  det_unit (H.hc.res g hg)

theorem Hyp.det_x (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hg : g ∈ D.k) : IsUnit (x g).det :=
  det_unit (H.hx.res g hg)

theorem Hyp.c_one (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : c 1 = 1 := by
  have h1 := H.c_mul (one_mem D.k) (one_mem D.k)
  rw [mul_one] at h1
  have hu := H.det_c (one_mem D.k)
  have := congrArg (· * (c 1)⁻¹) h1
  simp only [mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one] at this
  exact this.symm

theorem Hyp.c_inv (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hg : g ∈ D.k) : c g⁻¹ = (c g)⁻¹ := by
  have h1 := H.c_mul hg (inv_mem hg)
  rw [mul_inv_cancel, H.c_one] at h1
  exact (Matrix.inv_eq_right_inv h1.symm).symm

theorem Hyp.nrm_x (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hg : g ∈ D.k) : Nrm 𝒜 (x g) := by
  have ha : x g * c g⁻¹ ∈ 𝒜 := H.hx.mem g hg
  have hda : IsUnit (x g * c g⁻¹).det := by
    rw [Matrix.det_mul]; exact (H.det_x hg).mul (H.det_c (inv_mem hg))
  have hc : Nrm 𝒜 (c g) := ⟨H.det_c hg, fun a h => by rw [← H.c_inv hg]; exact H.hnorm g hg a h⟩
  have e1 : x g = (x g * c g⁻¹) * c g := by
    rw [mul_assoc, H.c_inv hg, Matrix.nonsing_inv_mul _ (H.det_c hg), mul_one]
  rw [e1]
  exact (nrm_of_mem ha hda).mul hc

def Hyp.rep (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) :
    Representation R D.k.toSubgroup (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) :=
  ArtinAllFieldsProofs.OrderLiftingStep.rep 𝒜 𝔟 _ H.b_le le_rfl (fun g => x g) (fun g => H.nrm_x g.2) (fun g h => H.hx.mul g g.2 h h.2)

theorem Hyp.rep_apply (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (g : D.k.toSubgroup) (m : IdealSmulOrder 𝒜 𝔟) :
    H.rep g (Submodule.Quotient.mk m) = Submodule.Quotient.mk ⟨x g * m * (x g)⁻¹, conj_mem_smul (H.nrm_x g.2) m.2⟩ :=
  ArtinAllFieldsProofs.OrderLiftingStep.rep_apply (K := D.k.toSubgroup) _ _ _ _ _ g m

theorem Hyp.dft_mem (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (a b : D.k.toSubgroup) :
    x (a * b) * (x a * x b)⁻¹ - 1 ∈ IdealSmulOrder 𝒜 𝔟 := by
  obtain ⟨f, hf, h1⟩ := H.hx.mul a a.2 b b.2
  have hu : IsUnit (x a * x b).det := by rw [Matrix.det_mul]; exact (H.det_x a.2).mul (H.det_x b.2)
  have : x (a * b) * (x a * x b)⁻¹ - 1 = f := by
    rw [h1, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one,
      add_sub_cancel_left]
  rw [this]; exact hf

def Hyp.dft (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (a b : D.k.toSubgroup) : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) :=
  Submodule.Quotient.mk ⟨x (a * b) * (x a * x b)⁻¹ - 1, H.dft_mem a b⟩

theorem Hyp.trivialOn (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {w : Place p} (hw : w ∉ Z) : TrivialOn H.rep w.I := by
  intro g hg m
  obtain ⟨f, hf, h1⟩ := H.hx.unr w hw g hg g.2
  change cj 𝒜 𝔟 _ (x g) m = m
  rw [h1, mul_one, conjAction_one_add_eq_id le_rfl (Submodule.smul_mono_left H.b_le hf)]
  rfl

theorem Hyp.level (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : IsLevel D.k.toSubgroup Z :=
  ⟨⟨fun g hg w hw => H.hZF g (inf_le_left (a := D.F.toSubgroup) hg) w hw, H.hZ.finite⟩, H.hZ.pPlaces_subset⟩

end Facts

section Lift
variable {R : Type} [CommRing R] {n : ℕ} {𝒜 : Subalgebra R (Mat n R)} {𝔟 𝔪 : Ideal R}

def sec (m : Kern 𝒜 𝔟 𝔪) : Mat n R := ((Quotient.out m : IdealSmulOrder 𝒜 𝔟) : Mat n R)

theorem sec_mem (m : Kern 𝒜 𝔟 𝔪) : sec m ∈ IdealSmulOrder 𝒜 𝔟 := (Quotient.out m : IdealSmulOrder 𝒜 𝔟).2

theorem mk_sec (m : Kern 𝒜 𝔟 𝔪) : (Submodule.Quotient.mk ⟨sec m, sec_mem m⟩ : Kern 𝒜 𝔟 𝔪) = m :=
  Quotient.out_eq m

variable {p : ℕ} [Fact p.Prime]

open Classical in
def cochainLiftedSolution (D : Setting p) (x : 𝔾 p → Mat n R) (u : D.k.toSubgroup → Kern 𝒜 𝔟 𝔪) : 𝔾 p → Mat n R :=
  fun g => if h : g ∈ D.k then (1 + sec (u ⟨g, h⟩)) * x g else x g

def PolyImageInKernel (𝒜 : Subalgebra R (Mat n R)) (𝔟 𝔪 : Ideal R) (y : Mat n R) : Submodule R (Kern 𝒜 𝔟 𝔪) :=
  ((𝔟 • (Algebra.adjoin R {y}).toSubmodule).comap (IdealSmulOrder 𝒜 𝔟).subtype).map (BA₀ 𝒜 𝔟 𝔪).mkQ

open Classical in
def localConditionSubmodule {K : Subgroup (𝔾 p)} {M : Type} [AddCommGroup M] [Module R M] (ρ : Representation R K M) (N : Submodule R M)
    (w : Place p) (τ : K) : Submodule R (K → M) :=
  if w ∈ pPlaces p then B1 ρ w.D else Z1 ρ w.D ⊓ N.comap (LinearMap.proj τ)

end Lift


section Reps
variable {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type} [CommRing R] [CA.IsCNL R]
  {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R} {σ : Type}
  {v : σ → Place p} {e : σ → Mat n R}

def W {ι₀ : Type} (v : σ → Place p) (w₀ : ι₀ → Place p) : σ ⊕ σ ⊕ ι₀ → Place p :=
  Sum.elim v (Sum.elim (fun j => complexConjugation p • v j) w₀)

def RepresentativeMarking {D : Setting p} {ι₀ : Type} (τ : ι₀ → D.k.toSubgroup) : σ ⊕ σ ⊕ ι₀ → D.k.toSubgroup :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) τ)

structure DeepRepresentatives (D : Setting p) (Z : Set (Place p)) (v : σ → Place p) {ι₀ : Type} (w₀ : ι₀ → Place p)
    (τ φ : ι₀ → D.k.toSubgroup) : Prop where
  reps : IsReps D.k.toSubgroup Z (W v w₀)
  deep : ∀ i, (⟨w₀ i, τ i, φ i⟩ : Marked p).IsDeep D.k.toSubgroup
  split : ∀ i, (w₀ i).D ≤ D.Γ

def Hyp.L (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {ι₀ : Type} (w₀ : ι₀ → Place p) (τ φ : ι₀ → D.k.toSubgroup)
    (i : σ ⊕ σ ⊕ ι₀) : Submodule R (D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) :=
  localConditionSubmodule H.rep (PolyImageInKernel 𝒜 𝔟 _ (x (RepresentativeMarking φ i))) (W v w₀ i) (RepresentativeMarking τ i)

end Reps

end ArtinAllFieldsProofs.OrderLiftingStep
