import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.LatticePair
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.FlatDescent
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Basic
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.Locus

noncomputable section
namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs
open RamanujanBound.Tube (Test Locally)
open RamanujanBound.Witt Matrix TopologicalSpace
open scoped MatrixGroups
variable {𝔖 : Setup} {S T : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing T] [Algebra 𝔖.k T]

namespace Display
variable (x : 𝔖.Display S)

theorem map_shift_point (v n) (s : S →ₐ[𝔖.k] 𝔖.k) : (x.shift v n).map s = x.map s := by rw [map_shift, shift_eq_self _ _ _ fun _ => apply_nil s (n _)]

theorem family [Algebra.FiniteType 𝔖.k S] : Family (Affine.spec 𝔖.k 𝔖.F.p S) fun s => (x.map s).mark := by
  have reg {n} {G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)} {g : _ → Matrix (Fin 𝔖.N) (Fin 𝔖.N) 𝔖.L} (e : ∀ s, G.map (𝔖.val s) = 𝔖.ϖL ^ n • g s) (j) :
      (Affine.spec 𝔖.k 𝔖.F.p S).RegVec fun s => (g s).col j := fun i =>
    ⟨n, fun s => 𝔖.point s (G i j), fun l => Affine.mem_spec.2 ⟨0, (G i j).coeff l, by simp⟩, fun s _ => congr($(e s) i j)⟩
  obtain ⟨n, G, e⟩ := x.regular
  have t (s) : (G * x.V.1 * wt (𝔖.ι₀ S) 𝔖.Tᶜ).map (𝔖.val s) = 𝔖.ϖL ^ (n + 1) • (x.map s).top.1 := by
    have : (wt (𝔖.ι₀ S) 𝔖.Tᶜ).map (𝔖.val s) = _ := congr($(map_wt (𝔖.map₀ s)).map (𝔖.val (.id _ _))).trans map_wt_compl
    rw [Matrix.map_mul, Matrix.map_mul, e, this, smul_mul_assoc, smul_mul_smul_comm, pow_succ]; rfl
  refine ⟨fun i j => reg t j i,
    fun i j => reg (n := n + 1) (G := G * x.V.1 * wt (𝔖.ι₀ S) 𝔖.Tᶜ * x.U.1.map (𝔖.step₁ S).φ) (g := fun s => ((x.map s).top * 𝔖.toL (𝔖.twist (x.map s).U)).1) (fun s => ?_) j i⟩
  rw [Matrix.map_mul, t, smul_mul_assoc, Units.val_mul]; congr 2; ext; exact congrArg (𝔖.val (.id _ _)) (map₀_φ s _)

end Display

variable (𝔖) in
def low : ℕ := 𝔖.N * (𝔖.F.q - 1)

variable (𝔖) in
def high : ℕ := 𝔖.low * 𝔖.F.p ^ 2

variable (𝔖) in
theorem low_lt : 𝔖.low < 𝔖.high ∧ 𝔖.high < 𝔖.F.q * 𝔖.low := by
  have p : 0 < 𝔖.low := Nat.mul_pos 𝔖.card_bounds.2.pos (Nat.sub_pos_of_lt 𝔖.F.one_lt_q)
  rw [mul_comm, 𝔖.F.q_eq]
  exact ⟨lt_mul_of_one_lt_right p (Nat.one_lt_pow two_ne_zero 𝔖.F.p_prime.one_lt),
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right 𝔖.F.p_prime.one_lt (by have := 𝔖.four_le; omega)) p⟩

variable (𝔖) in
structure Base where
  Γ : Subgroup SL(𝔖.N, 𝔖.F.K)
  [small : IsSmallLattice Γ]
  L : Locus 𝔖.kind Γ 𝔖.low 𝔖.high

namespace Base
attribute [instance] small
variable (𝔅 : 𝔖.Base)

abbrev Z : Type := {x : 𝔅.L.X.Point // IsMax x}

@[simps] def pt (z : Pair 𝔖.kind) : 𝔅.Z := ⟨𝔅.L.unif.pt z, (𝔅.L.unif.range.1 ⟨z, rfl⟩).2⟩

theorem pt_eq {z w} : 𝔅.pt z = 𝔅.pt w ↔ ∃ γ ∈ 𝔅.Γ, γ • z = w := Subtype.ext_iff.trans 𝔅.L.unif.pt_eq
theorem pt_smul {γ} (m : γ ∈ 𝔅.Γ) (z) : 𝔅.pt (γ • z) = 𝔅.pt z := (𝔅.pt_eq.2 ⟨γ, m, rfl⟩).symm

theorem exists_display (z : 𝔅.Z) : ∃ x : 𝔖.Display 𝔖.k, 𝔅.pt x.pair = z :=
  (Display.pair_surjective.exists.1 (𝔅.L.unif.range.2 ⟨by simp, z.2⟩)).imp fun _ => Subtype.ext

@[irreducible] def pick (z : 𝔅.Z) : 𝔖.Display 𝔖.k := (𝔅.exists_display z).choose

@[simp] theorem pt_pick (z : 𝔅.Z) : 𝔅.pt (𝔅.pick z).pair = z := by rw [pick]; exact (𝔅.exists_display z).choose_spec

theorem exists_eq_of_pt {x y : 𝔖.Display 𝔖.k} (e : 𝔅.pt x.pair = 𝔅.pt y.pair) : ∃ γ ∈ 𝔅.Γ, ∃ h : 𝔖.Gauge 𝔖.k, y = γ • h • x := by
  simpa only [pt_eq, ← Display.pair_sl, Display.pair_eq_iff, Display.smul_sl] using e

def Over (U : Opens 𝔅.Z) (x : 𝔖.Display S) : Prop := ∀ s, 𝔅.pt (x.map s).pair ∈ U

variable {𝔅} {U V : Opens 𝔅.Z} {x : 𝔖.Display S}

theorem over_top : 𝔅.Over ⊤ x := fun _ => trivial
theorem over_iff {x : 𝔖.Display 𝔖.k} : 𝔅.Over U x ↔ 𝔅.pt x.pair ∈ U :=
  ⟨fun o => x.map_id ▸ o (.id _ _), fun m s => by rwa [Subsingleton.elim s (.id _ _), x.map_id]⟩

namespace Over
theorem mono (o : 𝔅.Over V x) (l : V ≤ U) : 𝔅.Over U x := fun s => l (o s)
theorem map (o : 𝔅.Over U x) (a : S →ₐ[𝔖.k] T) : 𝔅.Over U (x.map a) := fun s => by rw [x.map_map]; exact o _
theorem smul (o : 𝔅.Over U x) (h : 𝔖.Gauge S) : 𝔅.Over U (h • x) := fun s => by rw [x.map_smul, Display.pair_smul]; exact o _
theorem sl (o : 𝔅.Over U x) {γ} (m : γ ∈ 𝔅.Γ) : 𝔅.Over U (γ • x) := fun s => by rw [x.map_sl, Display.pair_sl, 𝔅.pt_smul m]; exact o _
theorem shift (o : 𝔅.Over U x) (v n) : 𝔅.Over U (x.shift v n) := fun s => by rw [x.map_shift_point]; exact o _
end Over

theorem exists_form {z : 𝔅.Z} (m : z ∈ U) : ∃ f : 𝔅.L.X.Form, f.val ∉ z.1.ideal ∧ ∀ w : 𝔅.Z, f.val ∉ w.1.ideal → w ∈ U := by
  obtain ⟨_, _, ⟨O, o, rfl⟩, rfl⟩ := U
  obtain ⟨_, ⟨f, rfl⟩, n, l⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := z.1.toSpec) m o
  obtain ⟨g, n⟩ := not_forall.1 (mt (𝔅.L.X.O.mem_of_proj_mem (S := z.1.ideal)) n)
  exact ⟨⟨g, _, 𝔅.L.X.O.proj_mem g f⟩, n, fun w n => l (a := w.1.toSpec) fun m => n (𝔅.L.X.O.proj_mem_of_mem (S := w.1.ideal) m g)⟩

variable [Algebra.FiniteType 𝔖.k S]

variable (𝔅 x) in
theorem val_mem {g f} (m : f ∈ 𝔅.L.X.deg g) : (fun s => 𝔅.L.val f (x.map s).mark) ∈ (Affine.spec 𝔖.k 𝔖.F.p S).ring := by
  obtain rfl | n := eq_or_ne f 0
  · rw [map_zero]; exact zero_mem _
  obtain ⟨j, e : g = _⟩ := 𝔅.L.exists_deg ⟨g, f, m⟩ n
  exact (𝔅.L.isForm (e ▸ m)).regular x.family fun _ _ => trivial

theorem exists_over {s} (m : 𝔅.pt (x.map s).pair ∈ U) :
    ∃ f, s f ≠ 0 ∧ ∀ (T : Test 𝔖.k) (a : S →ₐ[𝔖.k] T), IsUnit (a f) → 𝔅.Over U (x.map a) := by
  obtain ⟨f, n, l⟩ := exists_form m
  obtain ⟨e, r, h⟩ := Affine.mem_spec.1 (𝔅.val_mem x f.mem)
  have i (s) : s r ≠ 0 ↔ f.val ∉ (𝔅.pt (x.map s).pair).1.ideal := by simp [h, ← 𝔅.L.mem_pt _ f.mem]
  exact ⟨r, (i s).2 n, fun T a u t => by rw [x.map_map]; exact l _ ((i _).1 (u.map t).ne_zero)⟩

theorem Over.locally {ι : Type} {V : ι → Opens 𝔅.Z} (o : 𝔅.Over U x) (c : ∀ z ∈ U, ∃ i, z ∈ V i) :
    Locally 𝔖.k S fun _ a => ∃ i, 𝔅.Over (V i) (x.map a) := .of_away fun s =>
  let ⟨i, m⟩ := c _ (o s); let ⟨f, n, h⟩ := exists_over m; ⟨f, n, fun T a u => ⟨i, h T a u⟩⟩

end Base
end ArthurParameters.Ambient.Setup
