import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.LocalFrame
import Gln.GaussianModel.AbcAndZeta.Lift.Residue.LargeBoxPairs
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP Filter Module LatticeBox
open scoped RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {R δ Γ α β γ : Type} {L : Type} [Field L] [NumberField L] {A : FiltrationCone L}

section Common

variable (P : ResiduePoint (𝓞 L)) {U : SampleSpace → α} {E : SampleSpace → β}
    {w : A.LimitFibre P} {m : ℝ}
  (cap : ∀ {o}, IsOppositeInfo (pair U E) o → -m ≤ ⟪w, P.red o⟫) (joint : Uniform (pair U E))
include cap joint

theorem _root_.ResiduePoint.inner_coneAdd_add_le {u : A} [IsCentered u] (hu : DependsOnVar u E) :
    ⟪w, P.red (u ∔ info A U)⟫ + ⟪w, P.red (info A E)⟫ ≤ ⟪w, P.red u⟫ + m := by
  obtain ⟨o, ho⟩ := joint.exists_isOppositeInfo A
  have dropped := calc ⟪w, P.red (u ∔ info A U)⟫ + (⟪w, P.red (info A E)⟫ + ⟪w, P.red o⟫)
    _ ≤ ⟪w, P.red (u ∔ info A U) ∔ (P.red (info A E) ∔ P.red o)⟫ := by
        grw [inner_add_inner_le, inner_add_inner_le]
    _ = ⟪w, P.red u⟫ := by
        rw [← P.red_info_coneAdd ho joint, P.red_coneAdd_info_coneAdd ho joint hu]
  linarith [cap ho]

end Common

open QuotientAddGroup in
theorem _root_.ResiduePoint.inner_mk_add_inner_mk_le (P : ResiduePoint (𝓞 L))
    {w : A.LimitFibre P} {m : ℝ}
    (cap : ∀ {γ} {Z : SampleSpace → γ} {o}, IsOppositeInfo Z o → -m ≤ ⟪w, P.red o⟫) [AddCommGroup α]
    {W : SampleSpace → α} {Λ Λ' : AddSubgroup α} (flat : Uniform (mk' (Λ ⊓ Λ') ∘ W)) :
    letI μ (Λ) := ⟪w, P.red (info A (mk' Λ ∘ W))⟫
    μ Λ + μ Λ' ≤ μ (Λ ⊔ Λ') + m := by
  obtain ⟨_, U, joint, eq⟩ := flat.exists_mk_eq
  set k := mk' (Λ ⊔ Λ') ∘ W
  have known : k.FactorsThrough (mk' Λ' ∘ W) := .comp_left .rfl (map Λ' _ (.id α) le_sup_right)
  have given : Independent k U := joint.swap.independent.mono known .rfl
  simp only [← info_congr eq.ge eq.le, info_pair given]
  exact P.inner_coneAdd_add_le cap joint ((dependsOnVar_info given.left).mono known)

open Ideal

variable {Γ' : Type} [CommRing R] [Fintype δ] [AddCommGroup Γ] [AddCommGroup Γ']
  {ρ : R →+ Γ} {π : R →+ Γ'} {I : Ideal R} {ϖ : R} {q B : ℕ} {k : ℝ}

variable (ρ) in
structure IsReduction (I : Ideal R) : Prop where
  surjective : Surjective ρ
  eq_zero_iff : ∀ x, ρ x = 0 ↔ x ∈ I

theorem IsReduction.map_nsmul_eq_zero (h : IsReduction ρ I) (mem : ↑q ∈ I) (x) : ρ (q • x) = 0 := by
  simpa [h.eq_zero_iff] using I.mul_mem_right x mem

theorem isReduction_coordMod (ω : Basis δ ℤ R) (i) :
    IsReduction (coordMod ω (q ^ i)) (span {(q : R)} ^ i) :=
  ⟨coordMod_surjective ω _, by simp [coordMod_eq_zero_iff, span_singleton_pow, mem_span_singleton]⟩

variable (π) in
def shearedClass (ω : Basis δ ℤ R) (q i : ℕ) (s : R) : R × R →+ (δ → ZMod (q ^ i)) × Γ' :=
  ((coordMod ω (q ^ i)).comp (.coprod (.id R) (.mulLeft s))).prod (π.comp (.snd R R))

namespace IsReduction

variable (h : IsReduction π I) {ω : Basis δ ℤ R} {i : ℕ} {s : R}
include h

theorem mem_ker_shearedClass {x y : R} :
    (x, y) ∈ (shearedClass π ω q i s).ker ↔ (q : R) ^ i ∣ x + s * y ∧ y ∈ I := by
  simp [shearedClass, coordMod_eq_zero_iff, h.2, -map_add]

theorem shearedClass_surjective : Surjective (shearedClass π ω q i s) := fun (z, d) => by
  obtain ⟨x, rfl⟩ := coordMod_surjective ω _ z
  obtain ⟨y, rfl⟩ := h.surjective d
  exact ⟨(x - s * y, y), by simp [shearedClass]⟩

end IsReduction

namespace LocalFrame

variable {κ : Type} {Φ : LocalFrame A R κ δ} {ϖ' : 𝓞 L}

structure IsResidueStep (Φ : LocalFrame A R κ δ) (ρ : R →+ Γ) (π : R →+ Γ') (I : Ideal R) (ϖ : R)
    (ϖ' : 𝓞 L) (q : ℕ) : Prop where
  left : IsReduction ρ (span {(q ^ 2 : R), ϖ} * I)
  right : IsReduction π I
  mem : ↑q ∈ span {(q ^ 2 : R), ϖ} * I
  hom_eq : ∀ k, Φ.hom ϖ k = ϖ'
  toResidue_eq : Φ.toResidue ϖ' = 0
  dvd : Φ.p ∣ q

omit [Fintype δ] in
theorem isResidueStep_pow {𝔮 : Ideal R} (eq : span {(Φ.p ^ 2 : R), ϖ} = 𝔮) (mem : ↑Φ.p ∈ 𝔮) {r i}
    (left : IsReduction ρ (𝔮 ^ (r + 1))) (right : IsReduction π (𝔮 ^ r)) (lt : r < i)
    (hom_eq : ∀ k, Φ.hom ϖ k = ϖ') (zero : Φ.toResidue ϖ' = 0) :
    Φ.IsResidueStep ρ π (𝔮 ^ r) ϖ ϖ' (Φ.p ^ i) := by
  obtain ⟨a, b, sum⟩ : ∃ a b : R, a * Φ.p ^ 2 + b * ϖ = Φ.p := mem_span_pair.1 (eq.ge mem)
  have same (n) : span {(Φ.p ^ (n + 1) : R), ϖ} = 𝔮 := by
    obtain ⟨c, geom⟩ := one_sub_dvd_one_sub_pow (a * Φ.p) n
    have down : ↑Φ.p ∈ span {(Φ.p ^ (n + 1) : R), ϖ} :=
      mem_span_pair.2 ⟨a ^ n, b * c, by linear_combination c * sum - Φ.p * geom⟩
    refine le_antisymm ?_ (eq.ge.trans ?_) <;> rw [span_le, Set.pair_subset_iff]
    · exact ⟨pow_mem_of_mem _ mem _ n.succ_pos, eq.le (subset_span (by simp))⟩
    · exact ⟨pow_mem_of_mem _ down _ two_pos, subset_span (by simp)⟩
  have product : span {((Φ.p ^ i : ℕ) ^ 2 : R), ϖ} * 𝔮 ^ r = 𝔮 ^ (r + 1) := by
    rw [pow_succ' 𝔮, ← same (i * 2 - 1), Nat.sub_add_cancel (by omega), pow_mul, Nat.cast_pow]
  have pow_mem : ↑(Φ.p ^ i) ∈ 𝔮 ^ (r + 1) := pow_le_pow_right lt (mod_cast 𝔮.pow_mem_pow mem i)
  exact {
    left := product ▸ left
    right := right
    mem := product ▸ pow_mem
    hom_eq := hom_eq
    toResidue_eq := zero
    dvd := dvd_pow_self Φ.p lt.ne_zero }

variable (Φ) in
theorem isResidueStep_coordMod {r i : ℕ} (lt : r < i) : Φ.IsResidueStep (coordMod Φ.basis
    (Φ.p ^ (r + 1))) (coordMod Φ.basis (Φ.p ^ r)) (span {(Φ.p : R)} ^ r) Φ.p Φ.p (Φ.p ^ i) :=
  isResidueStep_pow
    (by simp [span_insert, mem_span_singleton]) (mem_span_singleton_self _)
    (isReduction_coordMod ..) (isReduction_coordMod ..) lt (by simp) (by simp)

variable {X Y : SampleSpace → R}

local notation "ω" => basis Φ

namespace IsResidueStep

variable (hϖ : Φ.IsResidueStep ρ π I ϖ ϖ' q)
include hϖ

omit [Fintype δ] in
theorem pow_mem (i) : ↑(q ^ (i + 1)) ∈ span {(q ^ 2 : R), ϖ} * I :=
  mod_cast pow_mem_of_mem _ hϖ.mem _ i.succ_pos

local notation "Λ" i:max s:max => AddMonoidHom.ker (shearedClass π ω q i s)

theorem mem_sup_ker {u y : R} (hu : u ∈ I) (hy : y ∈ I) : (q ^ 2 * u, y) ∈ Λ 5 (q ^ 2) ⊔ Λ 4 0 := by
  have split : (q ^ 2 * u, y) = (q ^ 2 * u, -u) + (0, u + y) := by simp
  refine split ▸ AddSubgroup.add_mem_sup ?_ ?_
  all_goals simp [hϖ.right.mem_ker_shearedClass, add_mem, hu, hy]

theorem sup_ker_shearedClass : Λ 5 (q ^ 2) ⊔ Λ 4 0 ⊔ Λ 4 ϖ = (ρ.prodMap π).ker := by
  have mem {x y} : (x, y) ∈ (ρ.prodMap π).ker ↔ x ∈ span {(q ^ 2 : R), ϖ} * I ∧ y ∈ I := by
    simp [hϖ.left.2, hϖ.right.2]
  have below {i s} (hs : s ∈ span {(q ^ 2 : R), ϖ}) : Λ (i + 1) s ≤ (ρ.prodMap π).ker := by
    intro (x, y) hxy
    obtain ⟨dvd, hy⟩ := hϖ.right.mem_ker_shearedClass.1 hxy
    simpa [mem, hy] using
      Ideal.sub_mem _ (mem_of_dvd _ dvd (mod_cast hϖ.pow_mem i)) (mul_mem_mul hs hy)
  have ⟨far, near⟩ := Set.pair_subset_iff.1 (subset_span (s := {(q ^ 2 : R), ϖ}))
  refine (sup_le (sup_le (below far) (below (zero_mem _))) (below near)).antisymm fun (x,
    y) hxy => ?_
  obtain ⟨hx, hy⟩ := mem.1 hxy
  rw [span_insert, Ideal.sup_mul, Submodule.mem_sup] at hx
  obtain ⟨_, left, _, right, rfl⟩ := hx
  obtain ⟨u, hu, rfl⟩ := mem_span_singleton_mul.1 left
  obtain ⟨v, hv, rfl⟩ := mem_span_singleton_mul.1 right
  have split : (q ^ 2 * u + ϖ * v, y) = (q ^ 2 * u, y + v) + (ϖ * v, -v) := by simp
  exact split ▸ AddSubgroup.add_mem_sup (hϖ.mem_sup_ker hu (add_mem hy hv))
    (by simp [hϖ.right.mem_ker_shearedClass, hv])

omit [Fintype δ] in
theorem pow_mul_mem (i) (x : R) : q ^ (i + 1) * x ∈ I :=
  I.mul_mem_right x (mod_cast mul_le_right (hϖ.pow_mem i))

variable (box : IsBoxPair Φ.basis q B k X Y)
include box

theorem uniform_pair : Uniform (pair (ρ ∘ X) (π ∘ Y)) :=
  have left : Uniform (ρ ∘ X) :=
    (box.uniformMod_left.uniform_comp ρ hϖ.left.1 (hϖ.left.map_nsmul_eq_zero (hϖ.pow_mem 3))).1
  have right : Uniform (π ∘ Y) := (box.uniformMod_right.uniform_comp π hϖ.right.1
    (hϖ.right.map_nsmul_eq_zero (mul_le_right (hϖ.pow_mem 2)))).1
  uniform_pair_iff.2 ⟨left, right, box.independent.comp ρ π⟩

open QuotientAddGroup

theorem uniform_mk_inf : Uniform (mk' (Λ 5 (q ^ 2) ⊓ Λ 4 0) ∘ pair X Y) := by
  refine box.uniformMod_left.uniform_comp_pair box.uniformMod_right (mk'_surjective _)
    (fun x => ⟨-(q ^ 2 * x), ?_⟩) fun y => ?_
  all_goals simp [hϖ.right.mem_ker_shearedClass, hϖ.pow_mul_mem, ← mul_assoc, ← pow_add]

theorem uniform_mk_sup_inf : Uniform (mk' ((Λ 5 (q ^ 2) ⊔ Λ 4 0) ⊓ Λ 4 ϖ) ∘ pair X Y) := by
  set L := (Λ 5 (q ^ 2) ⊔ Λ 4 0) ⊓ Λ 4 ϖ
  have left (x : R) : (q ^ 4 * x, 0) ∈ L := by
    have mem (s) : (q ^ 4 * x, 0) ∈ Λ 4 s := hϖ.right.mem_ker_shearedClass.2 (by simp)
    exact ⟨AddSubgroup.mem_sup_right (mem 0), mem ϖ⟩
  have right (y : R) : ∃ x, (x, q ^ 3 * y) ∈ L := by
    let u := q * -(ϖ * y)
    have hu : u ∈ I := by simpa [u] using hϖ.pow_mul_mem 0 (ϖ * y)
    have hy : q ^ 3 * y ∈ I := hϖ.pow_mul_mem 2 y
    have cancels : q ^ 2 * u + ϖ * (q ^ 3 * y) = 0 := by ring
    have sheared : (q ^ 2 * u, q ^ 3 * y) ∈ Λ 4 ϖ :=
      hϖ.right.mem_ker_shearedClass.2 ⟨cancels ▸ dvd_zero _, hy⟩
    exact ⟨q ^ 2 * u, hϖ.mem_sup_ker hu hy, sheared⟩
  exact box.uniformMod_left.uniform_comp_pair' box.uniformMod_right (mk'_surjective L)
    (by simpa [L] using left) (by simpa [L] using right)

variable {w : A.LimitFibre Φ.place} {m : ℝ}
  (cap : ∀ {γ} {Z : SampleSpace → γ} {o}, IsOppositeInfo Z o → -m ≤ ⟪w, Φ.place.red o⟫)
include cap

local notation "μ" Z:max => ⟪w, reducedInfo Φ Z⟫

theorem sub_inner_reducedInfo_le :
    letI e (i) (s : R) := m - μ (coordMod ω (q ^ i) ∘ (X + s • Y)) - μ (π ∘ Y)
    m - μ (pair (ρ ∘ X) (π ∘ Y)) ≤ e 5 (q ^ 2) + e 4 0 + e 4 ϖ := by
  let W := pair X Y
  let M (L : AddSubgroup (R × R)) := μ (mk' L ∘ W)
  have M_ker {G} [AddCommGroup G] (f : R × R →+ G) : M f.ker = μ (f ∘ W) := by
    rw [show f ∘ W = kerLift f ∘ mk' f.ker ∘ W from rfl, reducedInfo,
      info_comp_of_injective (kerLift_injective f)]
  have split {L i s} (h : Uniform (mk' L ∘ W)) (le : L ≤ Λ i s) :
      μ (coordMod ω (q ^ i) ∘ (X + s • Y)) + μ (π ∘ Y) ≤ M (Λ i s) := by
    set U := coordMod ω (q ^ i) ∘ (X + s • Y)
    have flat : Uniform (pair U (π ∘ Y)) := h.comp <|
      .of_surjective_addMonoidHom (lift L _ le)
        (.of_comp (g := mk' L) hϖ.right.shearedClass_surjective)
    grw [M_ker, show shearedClass π ω q i s ∘ W = pair U (π ∘ Y) from rfl, inner_add_inner_le,
      ← Φ.red_info_pair flat]
  have first := hϖ.uniform_mk_inf box
  have second := hϖ.uniform_mk_sup_inf box
  calc _ = m - M (Λ 5 (q ^ 2) ⊔ Λ 4 0 ⊔ Λ 4 ϖ) := by
        rw [hϖ.sup_ker_shearedClass, M_ker, show ρ.prodMap π ∘ W = pair (ρ ∘ X) (π ∘ Y) from rfl]
    _ ≤ m - M (Λ 5 (q ^ 2)) + (m - M (Λ 4 0)) + (m - M (Λ 4 ϖ)) := by
        linarith only [Φ.inner_mk_add_inner_mk_le cap first, Φ.inner_mk_add_inner_mk_le cap second]
    _ ≤ _ := by
        linarith only [split first inf_le_left, split first inf_le_right, split second inf_le_right]

end IsResidueStep

end LocalFrame

end FiltrationCone
