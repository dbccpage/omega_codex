import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
open Meas
variable {U U' X Y k : Type} [AddCommGroup U] [TopologicalSpace U] [Tate U] [AddCommGroup U'] [TopologicalSpace U'] [Tate U']
  [AddCommGroup X] [TopologicalSpace X] [AddCommGroup Y] [TopologicalSpace Y] [Field k] [TopologicalSpace k] [DiscreteTopology k]
  {f : X → PseudoMeasure U k} {g : PseudoMeasure U k} {σ : PseudoMeasure U k →ₐ[k] PseudoMeasure U' k}

theorem τ_mem (u : U) : τ k u ∈ reg U k := ps_mem _
theorem Reg.apply (h : f ∈ Reg U X k) (x) : f x ∈ reg U k := (h.2.choose_spec.2 x).imp fun _ => And.right

theorem Reg.scalar {φ : X → k} (q : IsPer φ) : g ∈ reg U k → (φ · • g) ∈ Reg U X k := fun h => by
  obtain ⟨m, rfl⟩ := mem_reg.1 h
  exact ⟨Eventually.mono q fun _ h => h.comp (· • ps m), m.supp.imp fun C h => ⟨h.1, fun x => ⟨φ x • m, fun ψ c z => by simp [h.2 ψ c z], map_smul ..⟩⟩⟩

theorem Reg.const (h : g ∈ reg U k) : (fun _ => g) ∈ Reg U X k := by simpa using Reg.scalar (φ := fun _ : X => (1 : k)) (.of_forall fun _ _ => rfl) h

variable (σ) in
def Tame : Prop := ∀ C, IsCompact C → ∃ C', IsCompact C' ∧ ∀ m : Meas U k, IsSupportedOnSet C m → ∃ n : Meas U' k, IsSupportedOnSet C' n ∧ ps n = σ (ps m)

theorem tame_map {j : U →ₜ+ U'} (h : Split j) : Tame (PseudoMeasure.map (k := k) h) := fun _ c => ⟨_, c.image j.continuous, fun m o => ⟨_, on_map o j, (PseudoMeasure.map_ps h m).symm⟩⟩

theorem tame_twist (χ : AddChar U k) (h) : Tame (PseudoMeasure.twist χ h) := fun C c =>
  ⟨C, c, fun m o => ⟨twist χ h m, fun ψ c z => (twist_apply c).trans (o _ (c.mul h) fun y m => by simp [z y m]), by simp⟩⟩

theorem Tame.mem (t : Tame σ) (h : g ∈ reg U k) : σ g ∈ reg U' k := by
  obtain ⟨m, rfl⟩ := mem_reg.1 h
  obtain ⟨C, c, o⟩ := m.supp
  exact ((t C c).choose_spec.2 m o).imp fun _ => And.right

theorem IsPer.comap {A : Type} {f : X → A} (h : IsPer f) (q : Y →ₜ+ X) : IsPer fun y => f (q y) :=
  ((q.continuous.tendsto' 0 0 (map_zero q)).eventually h).mono fun t h y => (congrArg f (map_add q y t)).trans (h _)

theorem Tame.conj_mem (t : Tame σ) (q : Y →ₜ+ X) : f ∈ Reg U X k → conj σ q f ∈ Reg U' Y k := fun ⟨a, C, c, o⟩ =>
  ⟨Eventually.mono (a.comap q) fun _ h => h.comp σ, (t C c).imp fun _ h => ⟨h.1, fun y => by
    obtain ⟨m, o, e⟩ := o (q y); rw [conj_apply, ← e]; exact h.2 m o⟩⟩

theorem Reg.move (t : X) : f ∈ Reg U X k → conj (.id k _) (· + t) f ∈ Reg U X k := fun ⟨a, C, c, o⟩ =>
  ⟨Eventually.mono a fun _ h => h.add_const t, C, c, fun _ => o _⟩

variable (X U k) in
def Bdd : Subalgebra k (X → PseudoMeasure U k) where
  carrier := {f | ∃ d ∈ reg U k, IsUnit d ∧ (d * f ·) ∈ Reg U X k}
  mul_mem' := fun ⟨d, a, u, h⟩ ⟨e, b, v, g⟩ => ⟨d * e, mul_mem a b, u.mul v, by convert mul_mem h g using 1; ext; simp only [Pi.mul_apply]; ring⟩
  add_mem' := fun ⟨d, a, u, h⟩ ⟨e, b, v, g⟩ => ⟨d * e, mul_mem a b, u.mul v, by
    convert add_mem (mul_mem h (Reg.const b)) (mul_mem g (Reg.const a)) using 1; ext; simp only [Pi.mul_apply, Pi.add_apply]; ring⟩
  algebraMap_mem' c := ⟨1, one_mem _, isUnit_one, by simp only [one_mul]; exact Subalgebra.algebraMap_mem _ c⟩

theorem Reg.bdd (h : f ∈ Reg U X k) : f ∈ Bdd U X k := ⟨1, one_mem _, isUnit_one, by simpa⟩

theorem Bdd.per : f ∈ Bdd U X k → IsPer f := fun ⟨_, _, u, h⟩ => Eventually.mono h.1 fun _ q x => u.mul_left_cancel (q x)

theorem Bdd.scalar {φ : X → k} (q : IsPer φ) (g : PseudoMeasure U k) : (φ · • g) ∈ Bdd U X k := by
  obtain ⟨d, r, h⟩ := exists_ps g
  exact ⟨_, ps_mem d, isUnit_ps r, by simpa using Reg.scalar q (mem_reg.2 h)⟩

theorem Tame.conj_bdd (t : Tame σ) (q : Y →ₜ+ X) : f ∈ Bdd U X k → conj σ q f ∈ Bdd U' Y k := fun ⟨d, a, u, h⟩ =>
  ⟨σ d, t.mem a, u.map σ, by convert t.conj_mem q h using 1; ext; simp⟩

theorem Bdd.mem (b : f ∈ Bdd U X k) (r : ∀ x, f x ∈ reg U k) : f ∈ Reg U X k := by
  refine ⟨Bdd.per b, ?_⟩
  obtain ⟨d, a, u, -, C, c, o⟩ := b
  obtain ⟨d, rfl⟩ := mem_reg.1 a
  obtain ⟨K, c, le, od⟩ := d.supp_grp c
  refine ⟨K, c, fun x => (mem_reg.1 (r x)).imp fun m e => ⟨on_of_mul (mem_nonZeroDivisors_of_injective ps_injective u.mem_nonZeroDivisors) od ?_, e⟩⟩
  obtain ⟨n, o, h⟩ := o x
  rw [show d * m = n from ps_injective (by rw [h, map_mul, e])]; exact o.mono le

theorem mul_pole {a : PseudoMeasure U k} (r : a ∈ reg U k) (h : g ∈ pole U k) : a * g ∈ pole U k := Eventually.mono h fun _ h => by rw [mul_left_comm]; exact mul_mem r h
theorem reg_pole (r : g ∈ reg U k) : g ∈ pole U k := Eventually.of_forall fun _ => mul_mem (τ_mem _) r

theorem char_per {χ : AddChar U k} (c : Continuous χ) : ∀ᶠ t in 𝓝 0, χ t = 1 := by simpa using c.tendsto 0
theorem twist_τ {χ : AddChar U k} (c : Continuous χ) {t} (h : χ t = 1) : PseudoMeasure.twist χ c (τ k t) = τ k t := by simp [τ, h]

theorem twist_pole (χ c) (h : g ∈ pole U k) : PseudoMeasure.twist χ c g ∈ pole U k :=
  ((char_per c).and h).mono fun _ h => by simpa [twist_τ c h.1] using (tame_twist χ c).mem h.2

theorem twist_map {j : U →ₜ+ U'} (h : Split j) (χ : AddChar U' k) (c : Continuous χ) :
    PseudoMeasure.twist χ c (PseudoMeasure.map h g) = PseudoMeasure.map h (PseudoMeasure.twist (χ.compAddMonoidHom j) (c.comp j.continuous) g) := by
  have d : Continuous (χ.compAddMonoidHom (j : U →+ U')) := c.comp j.continuous
  refine DFunLike.congr_fun (PseudoMeasure.hom_ext (f := (PseudoMeasure.twist χ c).comp (PseudoMeasure.map h)) (g := (PseudoMeasure.map h).comp (PseudoMeasure.twist _ d)) fun m => ?_) g
  simp only [AlgHom.comp_apply, PseudoMeasure.map_ps, PseudoMeasure.twist_ps]; congr 1; ext ψ a; meas []

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] (E : Type) [Field E] [CharZero E] [Module E U] [ContinuousConstSMul E U]
include E

theorem ps_root {m : Meas U k} (h : ps m = g ^ p) : ps (root p E m) = g := (PseudoMeasure.perfect U k p E).1.1 (by simp only [← map_pow, root_pow, h])

theorem reg_perfect : g ^ p ∈ reg U k → g ∈ reg U k := fun ⟨_, h⟩ => ⟨_, ps_root p E h⟩

theorem pole_perfect (h : g ^ p ∈ pole U k) : g ∈ pole U k :=
  (((continuous_nsmul p).tendsto' (0 : U) 0 (smul_zero _)).eventually h).mono fun _ h => reg_perfect p E (by rwa [mul_pow, τ_pow])

theorem per_perfect (h : IsPer (f ^ p)) : IsPer f := Eventually.mono h fun _ q x => (PseudoMeasure.perfect U k p E).1.1 (q x)

theorem Reg.perfect : f ^ p ∈ Reg U X k → f ∈ Reg U X k := fun ⟨a, _, c, o⟩ =>
  ⟨per_perfect p E a, _, c.image (continuous_const_smul _), fun x => let ⟨m, o, e⟩ := o x; ⟨root p E m, on_root p E (by rwa [root_pow]), ps_root p E e⟩⟩

end ArtinAllFields.SphereSpectrum.PerfectRings
