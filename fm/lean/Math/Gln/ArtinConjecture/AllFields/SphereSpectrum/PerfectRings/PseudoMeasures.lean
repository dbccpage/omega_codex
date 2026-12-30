import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Measures
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
open Meas
variable {U U' X k : Type} [AddCommGroup U] [TopologicalSpace U] [Tate U] [AddCommGroup U'] [TopologicalSpace U'] [Tate U']
  [AddCommGroup X] [TopologicalSpace X] [Field k] [TopologicalSpace k] [DiscreteTopology k]

def Split (j : U →ₜ+ U') : Prop := ∃ ξ : U' →ₜ+ U, ∀ y, ξ (j y) = y

namespace Meas
variable {j : U →ₜ+ U'} {ξ : U' →ₜ+ U} {m : Meas U' k} {η : U' → k}

theorem push_mul (e : ∀ y, ξ (j y) = y) (c : Continuous η) (per : ∀ y, Periodic η (j y)) (d : Meas U k) : push ξ η (map j d * m) = d * push ξ η m := by
  ext; meas [e, per _ _]

theorem eq_zero_of_push (e : ∀ y, ξ (j y) = y) (h : ∀ η : U' → k, Continuous η → (∀ y, Periodic η (j y)) → push ξ η m = 0) : m = 0 := ext fun ψ a => by
  obtain ⟨C, c, o⟩ := m.supp
  obtain ⟨L, s, q⟩ := exists_sep (ψ := fun y z => ψ (j y + (z - j (ξ z)))) (by fun_prop) (c.image ξ.continuous) c
  rw [o.congr (ψ := fun z => ∑ a ∈ s, cs k L a (ξ z) * ψ (j a + (z - j (ξ z)))) fun z h => by simpa [mul_comm] using q _ ⟨z, h, rfl⟩ z h, int_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← push_apply (by fun_prop) (by fun_prop) continuous_cs, h _ (by fun_prop) (by simp [e])]; rfl

theorem map_regular : Split j → (Meas U k)⁰ ≤ (Meas U' k)⁰.comap (map j) := fun ⟨ξ, e⟩ d h => Submonoid.mem_comap.2 <|
  mem_nonZeroDivisors_iff_left.2 fun m z => eq_zero_of_push e fun η c q => h.1 _ (by rw [← push_mul e c q, z]; ext; meas [])

theorem twist_regular (χ : AddChar U k) (c : Continuous χ) : (Meas U k)⁰ ≤ (Meas U k)⁰.comap (twist χ c) := fun d h => Submonoid.mem_comap.2 <|
  mem_nonZeroDivisors_iff_left.2 fun m z => by
    have c' : Continuous ⇑χ⁻¹ := c.comp continuous_neg
    have a (m : Meas U k) : twist χ⁻¹ c' (twist χ c m) = m ∧ twist χ c (twist χ⁻¹ c' m) = m := by constructor <;> ext <;> meas [mul_assoc, ← χ.map_add_eq_mul]
    rw [← (a m).2, h.1 (twist χ⁻¹ c' m) (by rw [← (a d).1, ← map_mul, z, map_zero]), map_zero]

theorem on_map {C : Set U} {m : Meas U k} (o : IsSupportedOnSet C m) (j : U →ₜ+ U') : IsSupportedOnSet (j '' C) (map j m) := fun _ c z =>
  (map_apply c).trans (o _ (by fun_prop) fun y h => z _ ⟨y, h, rfl⟩)

theorem on_of_mul {K : OpenAddSubgroup U} {d m : Meas U k} (r : d ∈ (Meas U k)⁰) (a : IsSupportedOnSet K d) (b : IsSupportedOnSet K (d * m : Meas U k)) : IsSupportedOnSet K m := fun ψ c z => by
  have : push (fun y => y) (1 - cs k K 0 ·) m = 0 := r.1 _ <| ext fun φ c => by
    rw [zero_apply, ← b (fun y => φ y * (1 - cs k K 0 y)) (by fun_prop) fun y h => by simp [cs_zero h]]
    meas []
    exact a.congr (fun y h => by simp only [cs_per h _]) (by cts) (by cts)
  refine .trans ?_ (congrArg (· ψ) this)
  rw [push_apply continuous_id' (by fun_prop) c]; congr 1; ext y; by_cases h : y ∈ K <;> simp [cs, h, z]

end Meas

variable (U k) in
def PseudoMeasure : Type := FractionRing (Meas U k)

instance : CommRing (PseudoMeasure U k) := inferInstanceAs (CommRing (FractionRing _))
instance : Algebra (Meas U k) (PseudoMeasure U k) := inferInstanceAs (Algebra _ (FractionRing _))
instance PseudoMeasure.alg : Algebra k (PseudoMeasure U k) := inferInstanceAs (Algebra _ (FractionRing _))
instance : IsScalarTower k (Meas U k) (PseudoMeasure U k) := inferInstanceAs (IsScalarTower _ _ (FractionRing _))
instance : IsFractionRing (Meas U k) (PseudoMeasure U k) := inferInstanceAs (IsFractionRing _ (FractionRing _))

def ps : Meas U k →ₐ[k] PseudoMeasure U k := IsScalarTower.toAlgHom _ _ _

theorem ps_injective : Injective (ps : Meas U k → _) := IsFractionRing.injective _ _
theorem isUnit_ps {d : Meas U k} (h : d ∈ (Meas U k)⁰) : IsUnit (ps d) := IsLocalization.map_units (PseudoMeasure U k) ⟨d, h⟩
theorem exists_ps (g : PseudoMeasure U k) : ∃ d ∈ (Meas U k)⁰, ∃ m, ps m = ps d * g :=
  let ⟨x, h⟩ := IsLocalization.surj (Meas U k)⁰ g
  ⟨x.2, x.2.2, x.1, h.symm.trans (mul_comm _ _)⟩

instance : Nontrivial (PseudoMeasure U k) := ps_injective.nontrivial
instance (p : ℕ) [CharP k p] : CharP (PseudoMeasure U k) p := charP_of_injective_algebraMap (algebraMap k _).injective p

variable (k) in
def τ (u : U) : PseudoMeasure U k := ps (δ k u - 1)

theorem Wild.isUnit {u : U} (w : Wild k u) : IsUnit (τ k u) := isUnit_ps w.regular

theorem τ_pow (p : ℕ) [Fact p.Prime] [CharP k p] (u : U) : τ k u ^ p = τ k (p • u) := by simp [τ, sub_pow_char, δ_nsmul]

variable (U k) in
def reg : Subalgebra k (PseudoMeasure U k) := ps.range

theorem mem_reg {g : PseudoMeasure U k} : g ∈ reg U k ↔ ∃ m, ps m = g := .rfl
theorem ps_mem (m : Meas U k) : ps m ∈ reg U k := ⟨m, rfl⟩

namespace PseudoMeasure

theorem hom_ext {B : Type} [CommRing B] [Algebra k B] {f g : PseudoMeasure U k →ₐ[k] B} (h : ∀ m, f (ps m) = g (ps m)) : f = g :=
  AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Meas U k)⁰ (RingHom.ext h))

theorem exists_lift (f : Meas U k →ₐ[k] Meas U' k) (h : (Meas U k)⁰ ≤ (Meas U' k)⁰.comap f) : ∃ F : PseudoMeasure U k →ₐ[k] PseudoMeasure U' k, ∀ m, F (ps m) = ps (f m) :=
  ⟨IsLocalization.liftAlgHom (M := (Meas U k)⁰) (f := ps.comp f) fun d => isUnit_ps (h d.2), IsLocalization.lift_eq (M := (Meas U k)⁰) (g := (ps.comp f).toRingHom) fun d => isUnit_ps (h d.2)⟩

protected def map {j : U →ₜ+ U'} (h : Split j) : PseudoMeasure U k →ₐ[k] PseudoMeasure U' k := (exists_lift (Meas.map j) (map_regular h)).choose
protected def twist (χ : AddChar U k) (c : Continuous χ) : PseudoMeasure U k →ₐ[k] PseudoMeasure U k := (exists_lift _ (twist_regular χ c)).choose

@[simp] theorem map_ps {j : U →ₜ+ U'} (h : Split j) (m : Meas U k) : PseudoMeasure.map h (ps m) = ps (Meas.map j m) := (exists_lift (Meas.map j) (map_regular h)).choose_spec m
@[simp] theorem map_τ {j : U →ₜ+ U'} (h : Split j) (u : U) : PseudoMeasure.map h (τ k u) = τ k (j u) := by simp [τ]
@[simp] theorem twist_ps (χ : AddChar U k) (c m) : PseudoMeasure.twist χ c (ps m) = ps (twist χ c m) := (exists_lift _ (twist_regular χ c)).choose_spec m

variable (U k) in
protected theorem perfect (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] (E : Type) [Field E] [CharZero E] [Module E U] [ContinuousConstSMul E U] :
    PerfectRing (PseudoMeasure U k) p := by
  refine ⟨(injective_iff_map_eq_zero (frobenius _ p)).2 fun g (z : g ^ p = 0) => ?_, fun g => ?_⟩ <;> obtain ⟨d, r, m, e⟩ := exists_ps g
  · have : m = 0 := (Meas.perfect U k p E).1.1 (ps_injective (by simp [e, mul_pow, z, hp.1.ne_zero]))
    exact (isUnit_ps r).mul_right_eq_zero.1 (by rw [← e, this, map_zero])
  · obtain ⟨u, h⟩ := ((isUnit_pow_iff hp.1.ne_zero (a := ps (root p E d))).1 (by rw [← map_pow, root_pow]; exact isUnit_ps r)).exists_left_inv
    refine ⟨u * ps (root p E m), ?_⟩
    dsimp only; rw [mul_pow, ← map_pow, root_pow, e, ← root_pow p E d, map_pow, ← mul_assoc, ← mul_pow, h]; simp

end PseudoMeasure

variable {g : PseudoMeasure U k} {u t : U} {m θ : Meas U k} {ψ : U → k}

theorem Wild.mem_reg (w : Wild k u) (e : ps θ = τ k u * g) : g ∈ reg U k ↔ δ k u - 1 ∣ θ :=
  PerfectRings.mem_reg.trans <| exists_congr fun m => by rw [← ps_injective.eq_iff, e, map_mul, ← τ, w.isUnit.mul_right_inj, eq_comm]

theorem res_inv (e : ps θ = τ k u * g) (h : τ k t * g ∈ reg U k) (c : Continuous ψ) (q : Periodic ψ u) : (θ fun y => ψ (y + t)) = θ ψ := by
  obtain ⟨n, h⟩ := mem_reg.1 h
  have := Meas.dvd_iff.1 (⟨n, ps_injective (by rw [map_mul, map_mul, e, h]; exact mul_left_comm _ _ _)⟩ : δ k u - 1 ∣ (δ k t - 1) * θ) ψ c q
  rw [dif_apply c] at this; rwa [← sub_eq_zero, ← int_sub]

theorem Wild.mul_mem (w : Wild k u) (r : τ k u * g ∈ reg U k) (h : m ∈ aug k {t | τ k t * g ∈ reg U k}) : ps m * g ∈ reg U k := by
  obtain ⟨θ, e⟩ := PerfectRings.mem_reg.1 r
  refine (w.mem_reg (θ := m * θ) (by rw [map_mul, e, mul_left_comm])).2 (Meas.dvd_iff.2 fun ψ c q => (Meas.mul_apply c).trans (h _ (by cts) fun t ht y => ?_))
  simpa only [add_assoc, add_comm t] using res_inv (ψ := fun z => ψ (z + y)) e ht (by fun_prop) (q.add_const y)

variable (U k) in
def pole : Submodule k (PseudoMeasure U k) where
  carrier := {g | ∀ᶠ t in 𝓝 0, τ k t * g ∈ reg U k}
  zero_mem' := by simp
  add_mem' a b := (Eventually.and a b).mono fun _ h => by rw [mul_add]; exact add_mem h.1 h.2
  smul_mem' c _ a := Eventually.mono a fun _ h => by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ h c

variable (X U k) in
def Reg : Subalgebra k (X → PseudoMeasure U k) where
  carrier := {f | IsPer f ∧ ∃ C, IsCompact C ∧ ∀ x, ∃ m : Meas U k, IsSupportedOnSet C m ∧ ps m = f x}
  mul_mem' := fun ⟨a, C, c, o⟩ ⟨b, C', c', o'⟩ => ⟨(Eventually.and a b).mono fun _ h => h.1.mul h.2, by
    obtain ⟨K, d, s⟩ := Tate.large _ (c.union c')
    exact ⟨K, d, fun x => ((onGrp k K.1).map ps).mul_mem ((o x).imp fun _ => .imp_left (·.mono fun _ m => s (.inl m))) ((o' x).imp fun _ => .imp_left (·.mono fun _ m => s (.inr m)))⟩⟩
  add_mem' := fun ⟨a, C, c, o⟩ ⟨b, C', c', o'⟩ => ⟨(Eventually.and a b).mono fun _ h => h.1.add h.2, by
    obtain ⟨K, d, s⟩ := Tate.large _ (c.union c')
    exact ⟨K, d, fun x => ((onGrp k K.1).map ps).add_mem ((o x).imp fun _ => .imp_left (·.mono fun _ m => s (.inl m))) ((o' x).imp fun _ => .imp_left (·.mono fun _ m => s (.inr m)))⟩⟩
  algebraMap_mem' c := ⟨.of_forall fun _ _ => rfl, (algebraMap k (Meas U k) c).supp.imp fun _ h => ⟨h.1, fun _ => ⟨_, h.2, ps.commutes c⟩⟩⟩

end ArtinAllFields.SphereSpectrum.PerfectRings
