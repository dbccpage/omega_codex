import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModule
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Coefficients
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Closure
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)
  {S : Set (Pl K)}

theorem set_one : (1 : GroupTimesTorus n M K) ∈ 𝔫.set S := ⟨by simp [cut, 𝔫.𝕂.one_mem], 1, by ext; simp [cut]⟩

theorem set_mul {a b : GroupTimesTorus n M K} (ha : a ∈ 𝔫.set S) (hb : b ∈ 𝔫.set S) : a * b ∈ 𝔫.set S := by
  obtain ⟨k, t, e⟩ := ha
  obtain ⟨k', t', e'⟩ := hb
  refine ⟨by simpa [cut] using 𝔫.𝕂.mul_mem k k', t * t', ?_⟩
  ext i : 1
  have a1 := congrFun e i
  have b1 := congrFun e' i
  simp only [cut, Prod.snd_mul, Pi.mul_apply, map_mul, Pi.pow_apply] at a1 b1 ⊢
  rw [a1, b1, mul_pow]

theorem set_inv {a : GroupTimesTorus n M K} (ha : a ∈ 𝔫.set S) : a⁻¹ ∈ 𝔫.set S := by
  obtain ⟨k, t, e⟩ := ha
  refine ⟨by simpa [cut] using 𝔫.𝕂.inv_mem k, t⁻¹, ?_⟩
  ext i : 1
  have a1 := congrFun e i
  simp only [cut, Prod.snd_inv, Pi.inv_apply, map_inv, Pi.pow_apply] at a1 ⊢
  rw [a1, inv_pow]

variable (S) in
theorem fine_of_part {b : GA K n} (h : part S b = 1) : b ∈ 𝔫.fine X S := ⟨1, set_one 𝔫, by rw [h]; exact Par.tri_one⟩

variable {𝔫} in
def fineGrp (lS : IsLev p S) : Subgroup (GA K n) where
  carrier := 𝔫.fine X S
  one_mem' := fine_of_part X 𝔫 S (map_one _)
  mul_mem' := fun {x y} ⟨a, ha, t⟩ ⟨b, hb, t'⟩ => ⟨a * b, set_mul 𝔫 ha hb, by rw [map_mul]; exact Par.tri_mul t t'⟩
  inv_mem' := fun {x} ⟨a, ha, t⟩ => by
    have fin : B.V.Finite := lS.finite.subset (𝔫.wild.trans lS.wild)
    obtain ⟨g, u, t'⟩ := Par.exists_tri X fin ((Par.blockParabolicSubgroup₃ B).inv_mem (Par.tri_mem t))
    have k := Par.tri_unique (Par.tri_mul t t') (by rw [mul_inv_cancel]; exact Par.tri_one)
    refine ⟨a⁻¹, set_inv 𝔫 ha, ?_⟩
    rw [map_inv]
    obtain rfl : g = a.1⁻¹ := eq_inv_of_mul_eq_one_right k.1
    obtain rfl : u = a.2⁻¹ := eq_inv_of_mul_eq_one_right k.2
    exact t'

theorem mem_fineGrp {lS : IsLev p S} {b : GA K n} : b ∈ fineGrp X lS (𝔫 := 𝔫) ↔ b ∈ 𝔫.fine X S := .rfl

theorem fine_part_iff {b : GA K n} : part S b ∈ 𝔫.fine X S ↔ b ∈ 𝔫.fine X S := by
  simp only [NeatLevel.fine, Set.mem_setOf_eq, part_part, Set.inter_self]

section
variable {R F : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup F] [Module R F] {w : GA K n → Rˣ} (lS : IsLev p S)
  (mul : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b)
include mul

theorem w_one : w 1 = 1 := by
  have := mul 1 (fine_of_part X 𝔫 S (map_one _)) 1 (fine_of_part X 𝔫 S (map_one _))
  rw [one_mul] at this
  exact (mul_eq_left.1 this.symm)

variable {X 𝔫} in
def fineChr : fineGrp X lS (𝔫 := 𝔫) →* Rˣ where
  toFun h := (w h)⁻¹
  map_one' := by simp [w_one X 𝔫 mul]
  map_mul' a b := by simp [mul a a.2 b b.2, mul_comm]

theorem fineChr_apply (h : fineGrp X lS (𝔫 := 𝔫)) : fineChr lS mul h = (w h)⁻¹ := rfl

theorem mem_piZero_iff (f : GA K n → F) : f ∈ piZero X 𝔫 S R F w ↔ IsInd (fineChr lS mul) f := by
  constructor
  · rintro ⟨e, sm', C, c, z⟩
    refine ⟨fun a h => ?_, lc_of_smooth sm', C, c, fun g nz => ?_⟩
    · have := e ((h : GA K n), (), (w h : R)) ⟨h.2, rfl⟩ a
      change (w h : R) • f (a * h) = f a at this
      rw [fineChr_apply, ← this, ← Units.smul_def, inv_smul_smul]
    · by_contra k
      push Not at k
      exact nz (z g fun b hb => by
        obtain ⟨m, -⟩ := hb
        exact k ⟨b.1, m⟩)
  · intro hf
    obtain ⟨C, c, s⟩ := hf.cpt
    refine ⟨fun b hb g => ?_, hf.smooth, C, c, fun g k => by_contra fun nz => ?_⟩
    · obtain ⟨m, e⟩ := hb
      have := hf.eqv g ⟨b.1, m⟩
      change b.2.2 • f (g * b.1) = f g
      rw [e, this, fineChr_apply, ← Units.smul_def, smul_inv_smul]
    · obtain ⟨h, m⟩ := s g nz
      exact k ((h : GA K n), (), (w h : R)) ⟨h.2, rfl⟩ m

variable (sm : ∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1)
include sm

theorem w_triv {b : GA K n} (hb : b ∈ 𝔫.fine X S) (e : part S b = 1) : w b = 1 := by
  obtain ⟨U, hU, k⟩ := sm
  exact k b hb (e ▸ mem_of_mem_nhds hU)

theorem w_part {b : GA K n} (hb : b ∈ 𝔫.fine X S) : w (part S b) = w b := by
  have h1 : part S b ∈ 𝔫.fine X S := (fine_part_iff X 𝔫).2 hb
  have h2 : part Sᶜ b ∈ 𝔫.fine X S := fine_of_part X 𝔫 S (part_compl_one b)
  conv_rhs => rw [← part_mul_compl S b]
  rw [mul _ h1 _ h2, w_triv X 𝔫 mul sm h2 (part_compl_one b), mul_one]

theorem isIndAt_piZero : IsIndAt S (piZero X 𝔫 S R F w) (fineGrp X lS) (fineChr lS mul) where
  sat h e := fine_of_part X 𝔫 S e
  off h e := by rw [fineChr_apply, w_triv X 𝔫 mul sm h.2 e, inv_one]
  mem := mem_piZero_iff X 𝔫 lS mul

end

section
variable {R F : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup F] [Module R F] {w : GA K n → Rˣ} (lS : IsLev p S)
  (mul : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b)
  (sm : ∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) {T : Set (Pl K)} (le : S ⊆ T)

variable (T) in
def piGrp : Subgroup (GA K n) := (coefGrp p S (fineGrp X lS (𝔫 := 𝔫))).comap (part T)

variable (T) in
def piChr : piGrp X 𝔫 lS T →* Rˣ := (coefChr p S (fineChr lS mul)).comp ((part T).subgroupComap _)

include le in
theorem coefGrp_part {h : GA K n} (m : h ∈ coefGrp p S (fineGrp X lS (𝔫 := 𝔫))) : part T h ∈ coefGrp p S (fineGrp X lS (𝔫 := 𝔫)) := by
  obtain ⟨m₁, m₂⟩ := Subgroup.mem_inf.1 m
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · change part T h ∈ 𝔫.fine X S
    rw [← fine_part_iff, part_part, Set.inter_eq_left.2 le, fine_part_iff]
    exact m₁
  · change part Sᶜ (part T h) ∈ cong p K n
    rw [part_part, Set.inter_comm, ← part_part]
    exact part_mem_cong T m₂

include le in
theorem coefGrp_compl {h : GA K n} (m : h ∈ coefGrp p S (fineGrp X lS (𝔫 := 𝔫))) : part Tᶜ h ∈ cong p K n := by
  have : part Tᶜ h = part Tᶜ (part Sᶜ h) := by rw [part_part, Set.inter_eq_left.2 (Set.compl_subset_compl.2 le)]
  rw [this]
  exact part_mem_cong Tᶜ (Subgroup.mem_inf.1 m).2

include le mul sm in
theorem coefChr_part {h : GA K n} (m : h ∈ coefGrp p S (fineGrp X lS (𝔫 := 𝔫))) :
    coefChr p S (fineChr lS mul) ⟨part T h, coefGrp_part X 𝔫 lS le m⟩ = coefChr p S (fineChr lS mul) ⟨h, m⟩ := by
  have m₁ : h ∈ 𝔫.fine X S := (Subgroup.mem_inf.1 m).1
  have m₂ : part T h ∈ 𝔫.fine X S := (Subgroup.mem_inf.1 (coefGrp_part X 𝔫 lS le m)).1
  change (w (part T h))⁻¹ = (w h)⁻¹
  rw [← w_part X 𝔫 mul sm m₂, ← w_part X 𝔫 mul sm m₁, part_part, Set.inter_eq_left.2 le]

theorem piChr_off (h : piGrp X 𝔫 lS T) (e : part T (h : GA K n) = 1) : piChr X 𝔫 lS mul T h = 1 := by
  have : ((part T).subgroupComap (coefGrp p S (fineGrp X lS (𝔫 := 𝔫))) h) = 1 := Subtype.ext e
  change coefChr p S (fineChr lS mul) ((part T).subgroupComap _ h) = 1
  rw [this, map_one]

include le sm in
theorem isIndAt_pi : IsIndAt T (pi p S T (piZero X 𝔫 S R F w)) (piGrp X 𝔫 lS T) (piChr X 𝔫 lS mul T) where
  sat h e := by
    change part T h ∈ coefGrp p S (fineGrp X lS (𝔫 := 𝔫))
    rw [e]; exact Subgroup.one_mem _
  off := piChr_off X 𝔫 lS mul
  mem g := by
    have mc := mem_coef_iff (p := p) (isIndAt_piZero X 𝔫 lS mul sm (F := F))
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hf := (mc f).1 hf
      refine ⟨fun a h => ?_, hf.lc.comp_continuous (continuous_part T), ?_⟩
      · change f (part T (a * h)) = _ • f (part T a)
        rw [map_mul]
        exact hf.eqv (part T a) ⟨part T h, h.2⟩
      · obtain ⟨C, c, s⟩ := hf.cpt
        refine ⟨part T '' C, c.image (continuous_part T), fun a nz => ?_⟩
        obtain ⟨k, hk⟩ := s (part T a) nz
        refine ⟨⟨(part Tᶜ a)⁻¹ * part T k, ?_⟩, ⟨_, hk, ?_⟩⟩
        · change part T ((part Tᶜ a)⁻¹ * part T (k : GA K n)) ∈ coefGrp p S (fineGrp X lS (𝔫 := 𝔫))
          rw [map_mul, map_inv, part_compl_one, inv_one, one_mul]
          exact coefGrp_part X 𝔫 lS le (coefGrp_part X 𝔫 lS le k.2)
        · exact ga_ext fun v => by by_cases k : v ∈ T <;> simp [k]
    · intro hg
      have oV : IsOpen (((cong p K n).comap (part Tᶜ) : Subgroup (GA K n)) : Set (GA K n)) :=
        (isOpen_cong (p := p)).preimage (continuous_part Tᶜ)
      have mem1 (a : GA K n) : part Tᶜ a ∈ piGrp X 𝔫 lS T := by
        change part T (part Tᶜ a) ∈ coefGrp p S (fineGrp X lS (𝔫 := 𝔫))
        rw [part_compl_one]; exact Subgroup.one_mem _
      have ga (a : GA K n) : g a = g (part T a) := by
        have := hg.eqv (part T a) ⟨_, mem1 a⟩
        rw [part_mul_compl, piChr_off X 𝔫 lS mul ⟨_, mem1 a⟩ (part_compl_one a), one_smul] at this
        exact this
      let f : GA K n → F := fun a => if part Tᶜ a ∈ cong p K n then g a else 0
      refine ⟨f, (mc f).2 ⟨fun a k => ?_, ?_, ?_⟩, funext fun a => ?_⟩
      · have hk : part Tᶜ (k : GA K n) ∈ cong p K n := coefGrp_compl X 𝔫 lS le k.2
        have iff : part Tᶜ (a * (k : GA K n)) ∈ cong p K n ↔ part Tᶜ a ∈ cong p K n := by
          rw [map_mul]; exact Subgroup.mul_mem_cancel_right _ hk
        have e := hg.eqv a ⟨k, coefGrp_part X 𝔫 lS le k.2⟩
        by_cases hc : part Tᶜ a ∈ cong p K n
        · have h1 : f (a * k) = g (a * k) := if_pos (iff.2 hc)
          have h2 : f a = g a := if_pos hc
          rw [h1, h2, e]
          congr 1
          exact coefChr_part X 𝔫 lS mul sm le k.2
        · have h1 : f (a * k) = 0 := if_neg (mt iff.1 hc)
          have h2 : f a = 0 := if_neg hc
          rw [h1, h2, smul_zero]
      · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
        filter_upwards [setOf_inv_mul_mem_nhds oV x, (IsLocallyConstant.iff_eventually_eq _).1 hg.lc x] with y hy hy'
        have iff : part Tᶜ y ∈ cong p K n ↔ part Tᶜ x ∈ cong p K n := by
          have : part Tᶜ y = part Tᶜ x * part Tᶜ (x⁻¹ * y) := by rw [map_mul, map_inv, mul_inv_cancel_left]
          rw [this]; exact Subgroup.mul_mem_cancel_right _ hy
        simp only [f, iff, hy']
      · obtain ⟨C, c, s⟩ := hg.cpt
        refine ⟨(cong p K n : Set (GA K n)) * part T '' C, isCompact_cong.mul (c.image (continuous_part T)), fun a nz => ?_⟩
        have hc : part Tᶜ a ∈ cong p K n := by
          by_contra hc; exact nz (if_neg hc)
        have ng : g a ≠ 0 := by simpa [f, hc] using nz
        obtain ⟨h, hh⟩ := s a ng
        refine ⟨⟨part T h, h.2⟩, Set.mem_mul.2 ⟨part Tᶜ a, hc, part T (a * h), ⟨_, hh, rfl⟩, ?_⟩⟩
        exact ga_ext fun v => by by_cases k : v ∈ T <;> simp [k]
      · change f (part T a) = g a
        simp only [f, part_one_compl, Subgroup.one_mem, if_true]
        exact (ga a).symm

end

end ArtinAllFieldsProofs.FineGroupModule
