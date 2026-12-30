import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.Statements
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.WeightedOrbitSums
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
variable {G : Type} [Group G] {T K₀ I : Subgroup G} {w g : G} {δ : G → ℕ}
namespace Tr
variable (h : Tr K₀ I T w g δ)
include h
theorem stab (y : G ⧸ I) : Nat.card (stabilizer T y) = 1 := card_stabilizer_eq_one_of_central h.cen (fun t ht hi => h.free t ht (h.hI hi)) y
theorem fib (x : G) : Nonempty ((K₀ ⧸ I.subgroupOf K₀) ≃ {α // pi T K₀ I α = qq T K₀ x}) := by
  have hp : ∀ k : K₀ ⧸ I.subgroupOf K₀, pi T K₀ I (qq T I (x * k.out.1)) = qq T K₀ x := fun k => by
    rw [h.pi_qq_eq_qq]
    exact doubleCoset_eq_iff.2 ⟨1, T.one_mem, _, k.out.2, by group⟩
  refine ⟨Equiv.ofBijective (fun k => ⟨qq T I (x * k.out.1), hp k⟩) ⟨fun k k' e => ?_, fun ⟨a, ha⟩ => ?_⟩⟩
  · obtain ⟨t, ht, i, hi, e⟩ := doubleCoset_eq_iff.1 (congrArg Subtype.val e)
    have c := h.cen _ ht x
    have e1 : k.out.1 = t * k'.out.1 * i := by
      apply mul_left_cancel (a := x)
      rw [e, show x * (t * k'.out.1 * i) = x * t * k'.out.1 * i by group, ← c]
      group
    have t1 : t ∈ K₀ := by
      have : t = k.out.1 * i⁻¹ * (k'.out.1)⁻¹ := by rw [e1]; group
      rw [this]
      exact K₀.mul_mem (K₀.mul_mem k.out.2 (K₀.inv_mem (h.hI hi))) (K₀.inv_mem k'.out.2)
    have t2 := h.free t ht t1
    subst t2
    have m : (k'.out)⁻¹ * k.out ∈ I.subgroupOf K₀ := by
      rw [Subgroup.mem_subgroupOf]
      simpa [e1] using hi
    have := QuotientGroup.eq.2 m
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    exact this.symm
  · obtain ⟨y, rfl⟩ := qq_surjective₂ a
    rw [h.pi_qq_eq_qq] at ha
    obtain ⟨t, ht, k, hk, e⟩ := doubleCoset_eq_iff.1 ha
    refine ⟨((⟨k, hk⟩ : K₀) : K₀ ⧸ I.subgroupOf K₀), Subtype.ext ?_⟩
    set κ := ((⟨k, hk⟩ : K₀) : K₀ ⧸ I.subgroupOf K₀) with hκ
    have m : κ.out⁻¹ * ⟨k, hk⟩ ∈ I.subgroupOf K₀ := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [Subgroup.mem_subgroupOf] at m
    refine (doubleCoset_eq_iff.2 ⟨t, ht, _, m, ?_⟩).symm
    simp [e, mul_assoc]
theorem orbCount {n : ℕ} (hn : Nat.card (K₀ ⧸ I.subgroupOf K₀) = n) (hn0 : n ≠ 0) {c : ℂ} (hc : c * n = 2)
    (hfin : (FX T K₀ g).Finite) (S : Finset (orbitRel.Quotient T (G ⧸ K₀)))
    (hS : ∀ β, β ∈ S ↔ β ∈ FX T K₀ g ∧ δ β.out.out = 0) :
    orb T I (fun x => (if x ∈ K₀ then c else 0) - if x ∈ I then 1 else 0) g = 2 * S.card := by
  have fi : Finite (K₀ ⧸ I.subgroupOf K₀) := Nat.finite_of_card_ne_zero (by omega)
  have fb : ∀ b, Finite {α // pi T K₀ I α = b} ∧ Nat.card {α // pi T K₀ I α = b} = n := fun b => by
    obtain ⟨x, rfl⟩ := qq_surjective₂ b
    obtain ⟨e⟩ := h.fib x
    exact ⟨Finite.of_equiv _ e, by rw [← Nat.card_congr e, hn]⟩
  have fA : (pi T K₀ I ⁻¹' FX T K₀ g).Finite := hfin.preimage' fun b _ => by
    exact Set.finite_coe_iff.1 (fb b).1
  set F₀ := hfin.toFinset
  set A₀ := fA.toFinset
  have sub1 : FX T I g ⊆ (A₀ : Set _) := fun a ha => by
    obtain ⟨x, rfl⟩ := qq_surjective₂ a
    simp only [A₀, Set.Finite.coe_toFinset, Set.mem_preimage, h.pi_qq_eq_qq]
    exact (qq_mem_FX_iff_conj_mem h.cen x).2 (h.hI ((qq_mem_FX_iff_conj_mem h.cen x).1 ha))
  set F₁ := A₀.filter (· ∈ FX T I g)
  have eu := h.euler (w := w) F₀ S F₁ (by simp [F₀]) (fun α => by
    simp only [F₁, Finset.mem_filter]
    exact ⟨fun a => a.2, fun a => ⟨sub1 a, a⟩⟩) (fun β => by simp [F₀, hS])
  have cA : A₀.card = F₀.card * n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := pi T K₀ I) (t := F₀) (fun a ha => by simpa [F₀, A₀] using ha)]
    rw [Finset.sum_congr rfl (g := fun _ => n), Finset.sum_const, smul_eq_mul]
    intro b hb
    have := (fb b).1
    rw [← (fb b).2, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    simp only [Finset.mem_filter, A₀, F₀, Set.Finite.mem_toFinset, Set.mem_preimage] at hb ⊢
    exact ⟨fun e => e.2, fun e => ⟨e ▸ hb, e⟩⟩
  have term : ∀ ω : orbitRel.Quotient T (G ⧸ I),
      ((if ω.out.out⁻¹ * g * ω.out.out ∈ K₀ then c else 0) - if ω.out.out⁻¹ * g * ω.out.out ∈ I then 1 else 0) /
        (Nat.card (stabilizer T ω.out) : ℂ) = (if ω ∈ A₀ then c else 0) - if ω ∈ F₁ then 1 else 0 := fun ω => by
    rw [h.stab]
    have e0 : ω ∈ A₀ ↔ ω.out.out⁻¹ * g * ω.out.out ∈ K₀ := by
      simp only [A₀, Set.Finite.mem_toFinset, Set.mem_preimage, pi]
      exact qq_mem_FX_iff_conj_mem h.cen _
    have e1 : ω ∈ F₁ ↔ ω.out.out⁻¹ * g * ω.out.out ∈ I := by
      simp only [F₁, Finset.mem_filter]
      exact ⟨fun a => a.2, fun a => ⟨sub1 a, a⟩⟩
    simp only [e0, e1, Nat.cast_one, div_one]
  unfold orb weightedOrbitSum₃
  simp only [term]
  rw [finsum_eq_sum_of_support_subset (s := A₀) _ (fun ω hω => by
    by_contra c0
    have c1 : ω ∉ A₀ := fun a => c0 (Finset.mem_coe.2 a)
    have : ω ∉ F₁ := fun a => c1 (Finset.mem_filter.1 a).1
    simp [c1, this] at hω)]
  have e2 : ∑ ω ∈ A₀, ((if ω ∈ A₀ then c else 0) - if ω ∈ F₁ then 1 else 0) = A₀.card * c - F₁.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun ω hω => if_pos hω), Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
    simp
    rfl
  rw [e2, cA]
  have eu' : (F₁.card : ℂ) + 2 * S.card = 2 * F₀.card := by exact_mod_cast eu
  push_cast
  linear_combination (F₀.card : ℂ) * hc - eu'
end Tr
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open Matrix
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem inv_val (g : GLv (Fin 2) v) : (g⁻¹).val = (g.val.det)⁻¹ • !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, adjugate_fin_two, Ring.inverse_eq_inv']
def mk2 (a b c d : Fv F v) (h : a * d - b * c ≠ 0) : GLv (Fin 2) v :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [det_fin_two_of])
@[simp] theorem mkFinTwo_val (a b c d : Fv F v) (h) : (mk2 a b c d h).val = !![a, b; c, d] := rfl
theorem val_det_fin_two (g : GLv (Fin 2) v) : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := det_fin_two _
theorem ext2 {g h : GLv (Fin 2) v} (a : g.val 0 0 = h.val 0 0) (b : g.val 0 1 = h.val 0 1)
    (c : g.val 1 0 = h.val 1 0) (d : g.val 1 1 = h.val 1 1) : g = h := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> assumption
theorem val_mul_fin_two_apply (g h : GLv (Fin 2) v) (i j : Fin 2) : (g * h).val i j = g.val i 0 * h.val 0 j + g.val i 1 * h.val 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
theorem mem_K2 {g : GLv (Fin 2) v} : g ∈ IntegralGLSubgroup v (Fin 2) ↔
    (‖g.val 0 0‖ ≤ 1 ∧ ‖g.val 0 1‖ ≤ 1 ∧ ‖g.val 1 0‖ ≤ 1 ∧ ‖g.val 1 1‖ ≤ 1) ∧ ‖g.val.det‖ = 1 := by
  rw [mem_integralGL_iff_norm_det, IsIntegralMatrix₃]
  simp [Fin.forall_fin_two, and_assoc]
theorem ent {g : GLv (Fin 2) v} (h : g ∈ IntegralGLSubgroup v (Fin 2)) (i j : Fin 2) : ‖g.val i j‖ ≤ 1 := by
  obtain ⟨⟨a, b, c, d⟩, -⟩ := mem_K2.1 h
  fin_cases i <;> fin_cases j <;> assumption
theorem mem_iwahoriGL2 {g : GLv (Fin 2) v} : g ∈ IwahoriGL2 v ↔ g ∈ IntegralGLSubgroup v (Fin 2) ∧ ‖g.val 1 0‖ < 1 := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => exact ⟨one_mem _, by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [val_mul_fin_two_apply]
    refine norm_add_lt_of_lt_local ?_ ?_
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ent hy.1 0 0)) hx.2
    · rw [norm_mul, mul_comm]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ent hx.1 1 1)) hy.2
  | inv x _ hx =>
    refine ⟨inv_mem hx.1, ?_⟩
    have e : (x⁻¹).val 1 0 = (x.val.det)⁻¹ * -x.val 1 0 := by rw [inv_val]; simp
    rw [e, norm_mul, norm_inv, (mem_K2.1 hx.1).2, norm_neg, inv_one, one_mul]
    exact hx.2
theorem iwahoriGL2_le_integralGL : IwahoriGL2 v ≤ IntegralGLSubgroup v (Fin 2) := fun _ h => (mem_iwahoriGL2.1 h).1
theorem isOpen_Iw₂ : IsOpen (IwahoriGL2 v : Set (GLv (Fin 2) v)) := by
  have : (IwahoriGL2 v : Set (GLv (Fin 2) v)) = (IntegralGLSubgroup v (Fin 2) : Set _) ∩ {g | ‖g.val 1 0‖ < 1} := by
    ext g
    exact mem_iwahoriGL2
  rw [this]
  refine integralGLSubgroup_open.inter (isOpen_lt ?_ continuous_const)
  exact continuous_norm.comp (Units.continuous_val.matrix_elem 1 0)
theorem isCompact_Iw₂ : IsCompact (IwahoriGL2 v : Set (GLv (Fin 2) v)) :=
  integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_Iw₂) iwahoriGL2_le_integralGL
def ResidueRepresentatives₂ (v : Pl F) : Finset (Fv F v) := (exists_reps v).choose
theorem residueRepresentatives_spec : ((ResidueRepresentatives₂ v).card : ℝ) = qv v ∧ (∀ r ∈ ResidueRepresentatives₂ v, ‖r‖ ≤ 1) ∧
    (∀ r ∈ ResidueRepresentatives₂ v, ∀ r' ∈ ResidueRepresentatives₂ v, ‖r - r'‖ < 1 → r = r') ∧ ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ ResidueRepresentatives₂ v, ‖x - r‖ < 1 :=
  (exists_reps v).choose_spec
def kr (r : Fv F v) : GLv (Fin 2) v := mk2 1 0 r 1 (by simp)
def w0 (v : Pl F) : GLv (Fin 2) v := mk2 0 1 1 0 (by simp)
theorem paramElement_inv_eq_neg (r : Fv F v) : (kr r)⁻¹ = kr (-r) :=
  inv_eq_of_mul_eq_one_right (ext2 (by simp [val_mul_fin_two_apply, kr]) (by simp [val_mul_fin_two_apply, kr]) (by simp [val_mul_fin_two_apply, kr]) (by simp [val_mul_fin_two_apply, kr]))
theorem w0_inv : (w0 v)⁻¹ = w0 v :=
  inv_eq_of_mul_eq_one_right (ext2 (by simp [val_mul_fin_two_apply, w0]) (by simp [val_mul_fin_two_apply, w0]) (by simp [val_mul_fin_two_apply, w0]) (by simp [val_mul_fin_two_apply, w0]))
theorem kr_mem_integralGL2 {r : Fv F v} (h : ‖r‖ ≤ 1) : kr r ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_K2.2 ⟨by simpa [kr] using h, by simp [kr, det_fin_two_of]⟩
theorem w0_K : w0 v ∈ IntegralGLSubgroup v (Fin 2) := mem_K2.2 ⟨by simp [w0], by simp [w0, det_fin_two_of]⟩
theorem weyl_mul_lowerUnipotent_entry_one_zero (r : Fv F v) : (w0 v * kr r).val 1 0 = 1 := by simp [val_mul_fin_two_apply, w0, kr]
theorem lowerUnipotent_mul_weyl_entry_one_zero (r : Fv F v) : (kr r * w0 v).val 1 0 = 1 := by simp [val_mul_fin_two_apply, w0, kr]
theorem lowerUnipotent_mul_entry_one_zero (r s : Fv F v) : (kr r * kr s).val 1 0 = r + s := by simp [val_mul_fin_two_apply, kr]
theorem weyl_mul_entry_one_zero (k : GLv (Fin 2) v) : (w0 v * k).val 1 0 = k.val 0 0 := by simp [val_mul_fin_two_apply, w0]
def rp : Option (ResidueRepresentatives₂ v) → IntegralGLSubgroup v (Fin 2)
  | none => ⟨w0 v, w0_K⟩
  | some r => ⟨kr r.1, kr_mem_integralGL2 (residueRepresentatives_spec.2.1 _ r.2)⟩
abbrev IwahoriCosetSpace₂ (v : Pl F) : Type := IntegralGLSubgroup v (Fin 2) ⧸ (IwahoriGL2 v).subgroupOf (IntegralGLSubgroup v (Fin 2))
theorem iwahoriCoset_eq_iff {a b : IntegralGLSubgroup v (Fin 2)} : (a : IwahoriCosetSpace₂ v) = b ↔ a.1⁻¹ * b.1 ∈ IwahoriGL2 v := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  rfl
theorem bijective_rp : Function.Bijective fun o : Option (ResidueRepresentatives₂ v) => (rp o : IwahoriCosetSpace₂ v) := by
  refine ⟨fun o o' e => ?_, fun κ => ?_⟩
  · have e' := (mem_iwahoriGL2.1 (iwahoriCoset_eq_iff.1 e)).2
    rcases o with _ | ⟨r, hr⟩ <;> rcases o' with _ | ⟨r', hr'⟩
    · rfl
    · simp only [rp, w0_inv, weyl_mul_lowerUnipotent_entry_one_zero, norm_one, lt_irrefl] at e'
    · simp only [rp, paramElement_inv_eq_neg, lowerUnipotent_mul_weyl_entry_one_zero, norm_one, lt_irrefl] at e'
    · simp only [rp, paramElement_inv_eq_neg, lowerUnipotent_mul_entry_one_zero, neg_add_eq_sub] at e'
      have := residueRepresentatives_spec.2.2.1 _ hr' _ hr e'
      simp [this]
  · obtain ⟨⟨k, hk⟩, rfl⟩ := QuotientGroup.mk_surjective κ
    by_cases c : ‖k.val 0 0‖ < 1
    · refine ⟨none, iwahoriCoset_eq_iff.2 (mem_iwahoriGL2.2 ⟨mul_mem (inv_mem w0_K) hk, ?_⟩)⟩
      simp only [rp, w0_inv, weyl_mul_entry_one_zero]
      exact c
    · have c1 : ‖k.val 0 0‖ = 1 := le_antisymm (ent hk 0 0) (not_lt.1 c)
      have ne : k.val 0 0 ≠ 0 := fun e => by simp [e] at c1
      obtain ⟨r, hr, lt⟩ := residueRepresentatives_spec.2.2.2 (k.val 1 0 / k.val 0 0) (by rw [norm_div, c1, div_one]; exact ent hk 1 0)
      refine ⟨some ⟨r, hr⟩, iwahoriCoset_eq_iff.2 (mem_iwahoriGL2.2 ⟨mul_mem (inv_mem (kr_mem_integralGL2 (residueRepresentatives_spec.2.1 _ hr))) hk, ?_⟩)⟩
      have e : ((kr r)⁻¹ * k).val 1 0 = (k.val 1 0 / k.val 0 0 - r) * k.val 0 0 := by
        rw [paramElement_inv_eq_neg, val_mul_fin_two_apply]
        simp [kr]
        field_simp
        ring
      change ‖((kr r)⁻¹ * k).val 1 0‖ < 1
      rw [e, norm_mul, c1, mul_one]
      exact lt
theorem card_integralGL_quotient_iwahori : Nat.card (IwahoriCosetSpace₂ v) = (ResidueRepresentatives₂ v).card + 1 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ bijective_rp)]
  simp
theorem finsum_integralGL_quotient_iwahori {M : Type} [AddCommMonoid M] (f : IntegralGLSubgroup v (Fin 2) → M) (hf : ∀ a b, a.1⁻¹ * b.1 ∈ IwahoriGL2 v → f a = f b) :
    ∑ᶠ k : IwahoriCosetSpace₂ v, f k.out = f (rp none) + ∑ r : ResidueRepresentatives₂ v, f (rp (some r)) := by
  rw [← finsum_eq_of_bijective _ bijective_rp (g := fun k : IwahoriCosetSpace₂ v => f k.out) (f := fun o => f (rp o)) fun o => hf _ _
    (iwahoriCoset_eq_iff.1 (QuotientGroup.out_eq' _).symm), finsum_eq_sum_of_fintype, Fintype.sum_option]
end HilbertGaloisRepresentation
end
end
