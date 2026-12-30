import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part14

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {O N : Subgroup Q}

def isPartAtSubgroup {T : Type} [Zero T] (D : Subgroup Q) (𝓞 : Set (Subgroup Q)) (f f' : Q → T) : Prop :=
  (∀ x ∈ D, f' x = f x) ∧ ∀ A ∈ 𝓞, ∀ x ∈ A, f' x = 0

structure j2W (O N : Subgroup Q) (d : O) (θ : ℂ_[p]) (a : ℕ) (D : Subgroup Q)
    (𝓞 : Set (Subgroup Q)) (ϖ : End ℚ_[p] (NewForms₂ p N ((d : Q) ^ a))) : Prop where
  fd : valuesSpanFinite p N
  hz : IsPrimitiveRoot (θ ^ a) p
  dO : D ≤ O
  dS : O ≤ D ⊔ N
  oO : ∀ A ∈ 𝓞, A ≤ O ∧ O ≤ A ⊔ N
  un : ∀ g : NewForms₂ p N ((d : Q) ^ a), (∀ x ∈ D, g.1 x = 0) → (∀ A ∈ 𝓞, ∀ x ∈ A, g.1 x = 0) → g = 0
  pj : ∀ g, isPartAtSubgroup D 𝓞 g.1 (ϖ g).1

variable {ψ : O →* ℂ_[p]} {d : O} {θ : ℂ_[p]} {n a : ℕ} {D : Subgroup Q} {𝓞 : Set (Subgroup Q)}
  {ϖ : End ℚ_[p] (NewForms₂ p N ((d : Q) ^ a))}

def j2c (W : j2W O N d θ a D 𝓞 ϖ) (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (f : formEigenspace N (d : Q) θ) :
    NewForms₂ p N ((d : Q) ^ a) := ⟨fun x => φ (f.1 x), mem_newForms_iff.2 (j2_nf W.fd W.hz φ f.2)⟩

def j2a (S : j2S O N ψ d θ n) (g : NewForms₂ p N ((d : Q) ^ a)) : formEigenspace N (d : Q) θ :=
  ⟨thetaPartOfRationalForm (d : Q) θ n g.1, thetaPartOfRationalForm_mem_formEigenspace S (mem_newForms_iff.1 g.2)⟩

theorem formEigenspace_sum_smul_apply {r : ℕ} (b : Fin r → ℂ_[p]) (u : Fin r → formEigenspace N (d : Q) θ) (x : Q) :
    (∑ i, b i • u i : formEigenspace N (d : Q) θ).1 x = ∑ i, b i * (u i).1 x := by
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl

theorem isPartAtSubgroup_sum_smul {r : ℕ} (b : Fin r → ℂ_[p]) (u u' : Fin r → formEigenspace N (d : Q) θ)
    (h : ∀ i, isPartAtSubgroup D 𝓞 (u i).1 (u' i).1) :
    isPartAtSubgroup D 𝓞 (∑ i, b i • u i : formEigenspace N (d : Q) θ).1 (∑ i, b i • u' i : formEigenspace N (d : Q) θ).1 :=
  ⟨fun x hx => by
    rw [formEigenspace_sum_smul_apply, formEigenspace_sum_smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).1 x hx],
  fun A hA x hx => by
    rw [formEigenspace_sum_smul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(h i).2 A hA x hx, mul_zero]⟩

section
variable (W : j2W O N d θ a D 𝓞 ϖ)
include W

theorem formEigenspace_eq_zero_of_vanishes {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N (d : Q) θ) (h1 : ∀ x ∈ D, f x = 0)
    (h2 : ∀ A ∈ 𝓞, ∀ x ∈ A, f x = 0) : f = 0 :=
  funext fun x => j2_sep fun φ => congrFun (congrArg Subtype.val (W.un (j2c W φ ⟨f, hf⟩)
    (fun x hx => (congrArg φ (h1 x hx)).trans (map_zero φ))
    (fun A hA x hx => (congrArg φ (h2 A hA x hx)).trans (map_zero φ)))) x

theorem isPartAtSubgroup_unique {f f' f'' : Q → ℂ_[p]} (h' : f' ∈ formEigenspace N (d : Q) θ) (h'' : f'' ∈ formEigenspace N (d : Q) θ)
    (q' : isPartAtSubgroup D 𝓞 f f') (q'' : isPartAtSubgroup D 𝓞 f f'') : f' = f'' :=
  sub_eq_zero.1 (formEigenspace_eq_zero_of_vanishes W ((formEigenspace N (d : Q) θ).sub_mem h' h'')
    (fun x hx => by simp [q'.1 x hx, q''.1 x hx])
    (fun A hA x hx => by simp [q'.2 A hA x hx, q''.2 A hA x hx]))

theorem eq_projector_of_isPartAtSubgroup {g g' : NewForms₂ p N ((d : Q) ^ a)} (q : isPartAtSubgroup D 𝓞 g.1 g'.1) : g' = ϖ g :=
  sub_eq_zero.1 (W.un _ (fun x hx => by simp [q.1 x hx, (W.pj g).1 x hx])
    (fun A hA x hx => by simp [q.2 A hA x hx, (W.pj g).2 A hA x hx]))

variable (S : j2S O N ψ d θ n)
include S

theorem isPartAtSubgroup_thetaPart_projector (g : NewForms₂ p N ((d : Q) ^ a)) : isPartAtSubgroup D 𝓞 (j2a S g).1 (j2a S (ϖ g)).1 := by
  have cj : ∀ g : NewForms₂ p N ((d : Q) ^ a), ∀ ν ∈ N, ∀ y, g.1 (ν * y * ν⁻¹) = g.1 y :=
    fun g ν hν y => (mem_newForms_iff.1 g.2).cj hν y
  constructor
  · intro x hx
    simp only [j2a, thetaPartOfRationalForm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [j2_cl S (cj (ϖ g)) (cj g) W.dO W.dS (W.pj g).1 (pow_mem d.2 i) hx]
  · intro A hA x hx
    simp only [j2a, thetaPartOfRationalForm]
    rw [Finset.sum_eq_zero fun i _ => by
      rw [j2_cl S (h' := fun _ => 0) (cj (ϖ g)) (fun _ _ _ => rfl) (W.oO A hA).1 (W.oO A hA).2
        ((W.pj g).2 A hA) (pow_mem d.2 i) hx, map_zero, mul_zero], mul_zero]

theorem exists_eq_sum_smul_thetaPart (f : formEigenspace N (d : Q) θ) : ∃ (r : ℕ) (b : Fin r → ℂ_[p]) (g : Fin r → NewForms₂ p N ((d : Q) ^ a)),
    f = ∑ i, b i • j2a S (g i) := by
  obtain ⟨r, b, φ, hx⟩ := exists_eq_sum_linearForm_smul W.fd f.2.1
  refine ⟨r, b, fun i => j2c W (φ i) f, Subtype.ext (funext fun x => ?_)⟩
  rw [formEigenspace_sum_smul_apply]
  exact (sum_mul_thetaPartOfRationalForm S f.2 b φ hx x).symm

theorem j2_pi : ∃ P : End ℂ_[p] (formEigenspace N (d : Q) θ), (∀ f, isPartAtSubgroup D 𝓞 f.1 (P f).1) ∧
    ∀ g, P (j2a S g) = j2a S (ϖ g) := by
  have ex : ∀ f : formEigenspace N (d : Q) θ, ∃ f' : formEigenspace N (d : Q) θ, isPartAtSubgroup D 𝓞 f.1 f'.1 := fun f => by
    obtain ⟨r, b, g, rfl⟩ := exists_eq_sum_smul_thetaPart W S f
    exact ⟨_, isPartAtSubgroup_sum_smul b _ _ fun i => isPartAtSubgroup_thetaPart_projector W S (g i)⟩
  choose F hF using ex
  refine ⟨{ toFun := F, map_add' := fun u v => Subtype.ext ?_, map_smul' := fun c u => Subtype.ext ?_ },
    hF, fun g => Subtype.ext (isPartAtSubgroup_unique W (F _).2 (j2a S (ϖ g)).2 (hF _) (isPartAtSubgroup_thetaPart_projector W S g))⟩
  · exact isPartAtSubgroup_unique W (F (u + v)).2 (F u + F v).2 (hF _)
      ⟨fun x hx => by
        change (F u).1 x + (F v).1 x = u.1 x + v.1 x
        rw [(hF u).1 x hx, (hF v).1 x hx],
      fun A hA x hx => by
        change (F u).1 x + (F v).1 x = 0
        rw [(hF u).2 A hA x hx, (hF v).2 A hA x hx, add_zero]⟩
  · exact isPartAtSubgroup_unique W (F (c • u)).2 (c • F u).2 (hF _)
      ⟨fun x hx => by
        change c * (F u).1 x = c * u.1 x
        rw [(hF u).1 x hx],
      fun A hA x hx => by
        change c * (F u).1 x = 0
        rw [(hF u).2 A hA x hx, mul_zero]⟩

theorem isPartAtSubgroup_comp_of_commute {k : MulAut Q} (K : j2K O N k) (ct : CommutesWithMap ϖ k) {f f' : formEigenspace N (d : Q) θ}
    (h : isPartAtSubgroup D 𝓞 f.1 f'.1) : isPartAtSubgroup D 𝓞 (f.1 ∘ k) (f'.1 ∘ k) := by
  have key : ∀ φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], ∃ g : NewForms₂ p N ((d : Q) ^ a),
      (∀ x, g.1 x = φ (f.1 (k x))) ∧ ∀ x, (ϖ g).1 x = φ (f'.1 (k x)) := fun φ => by
    have e1 : j2c W φ f' = ϖ (j2c W φ f) := eq_projector_of_isPartAtSubgroup W
      ⟨fun x hx => congrArg φ (h.1 x hx), fun A hA x hx => (congrArg φ (h.2 A hA x hx)).trans (map_zero φ)⟩
    refine ⟨⟨(j2c W φ f).1 ∘ k, mem_newForms_iff.2 ((mem_newForms_iff.1 (j2c W φ f).2).comp K.co (K.n S.le)
      fun i => K.nn _ (pow_mem (pow_mem d.2 a) i))⟩, fun _ => rfl, fun x => ?_⟩
    have e2 := ct ⟨(j2c W φ f).1 ∘ k, mem_newForms_iff.2 ((mem_newForms_iff.1 (j2c W φ f).2).comp K.co (K.n S.le)
      fun i => K.nn _ (pow_mem (pow_mem d.2 a) i))⟩ (j2c W φ f) rfl
    rw [← e2, ← e1]
    rfl
  constructor
  · intro x hx
    refine sub_eq_zero.1 (j2_sep fun φ => ?_)
    obtain ⟨g, g1, g2⟩ := key φ
    rw [map_sub, Function.comp_apply, Function.comp_apply, ← g1, ← g2, (W.pj g).1 x hx, sub_self]
  · intro A hA x hx
    refine j2_sep fun φ => ?_
    obtain ⟨g, -, g2⟩ := key φ
    rw [Function.comp_apply, ← g2, (W.pj g).2 A hA x hx]
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
