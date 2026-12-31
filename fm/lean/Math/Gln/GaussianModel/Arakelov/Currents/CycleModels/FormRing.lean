import Gln.GaussianModel.Arakelov.HermitianLineBundles.FeketePoints
import Gln.GaussianModel.Arakelov.Currents.CycleModels.LatticeVolumes
import Gln.GaussianModel.Arakelov.GradedModules.HereditaryRings
import Gln.GaussianModel.Arakelov.GradedModules.BaseChange

set_option maxHeartbeats 800000
noncomputable section
namespace Arakelov.Locus
open Filter Finset Real Arakelov.Graded
open Fintype (card)
variable {σ ι A G κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [AddCommGroup G] (Y : Locus σ ι A) (τ : Maass.Scale)
  {D E : MetrisedLineBundle σ ι} {r : ℕ}

class _root_.Arakelov.Current.Divisible : Prop where
  out : ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ τ.N i

variable (A) in
abbrev Single := Germ (τ.𝒰 : Filter τ) A

def tame : Subring (Single A τ) where
  carrier := {f | ∃ (g : τ → A) (c : ℕ), (∀ᶠ i in τ.𝒰, ∀ v, ‖Y.ev v (g i)‖ ≤ exp (c * τ.N i)) ∧ g = f}
  zero_mem' := ⟨0, 0, by simp, rfl⟩
  one_mem' := ⟨1, 0, by simp, rfl⟩
  neg_mem' := fun ⟨g, c, h, e⟩ => ⟨-g, c, by simpa using h, congr(-$e)⟩
  mul_mem' := fun ⟨f, c, h, e⟩ ⟨g, d, k, e'⟩ => ⟨f * g, c + d, (h.and k).mono fun _ h v => by simpa [add_mul, exp_add] using norm_mul_le_of_le (h.1 v) (h.2 v), congr($e * $e')⟩
  add_mem' := fun ⟨f, c, h, e⟩ ⟨g, d, k, e'⟩ => ⟨f + g, 1 + max c d, by
    filter_upwards [h, k, (Maass.Scale.Poly.const (σ := τ) 2).le_exp one_pos] with i h k l v
    grw [Pi.add_apply, map_add, norm_add_le, h v, k v, Nat.cast_add, add_mul, exp_add, Nat.cast_one, ← l, Nat.cast_two, two_mul]; gcongr <;> simp, congr($e + $e')⟩

def singles : Graded (MetrisedLineBundle σ ι) (Single A τ) where
  deg D := (Y.tame τ).toAddSubgroup ⊓ .map (Germ.coeAddHom _) ⟨⟨⟨{f | Y.Small D f}, .add⟩, .zero⟩, .neg⟩
  one_mem := ⟨(Y.tame τ).one_mem, 1, .one, rfl⟩
  mul_mem' := fun ⟨a, _, h, e⟩ ⟨b, _, k, e'⟩ => ⟨(Y.tame τ).mul_mem a b, _, Small.mul h k, congr($e * $e')⟩

variable {Y τ}

theorem Small.mem' {f : τ → A} (h : Y.Small D f) (m : Continuous fun v : Y.sphere => D.2 v) : ↑f ∈ (Y.singles τ).deg D := by
  obtain ⟨c, l⟩ := (isCompact_range m).bddAbove
  refine ⟨⟨f, ⌈c⌉₊ + 1, (h 1 one_pos).mono fun i h v => (h.le v).trans (exp_le_exp.2 ?_), rfl⟩, f, h, rfl⟩
  simp; nlinarith [l ⟨v, rfl⟩, Nat.le_ceil c, (τ.N i).cast_nonneg (α := ℝ)]

theorem Small.mem {f : τ → A} (h : Y.Small D f) (m : D ∈ Y.bounded := by first | assumption | simp) : ↑f ∈ (Y.singles τ).deg D := h.mem' (continuous_bounded m)

theorem Multiple.mem {E : κ → _} {t f} (h : Y.Multiple (τ := τ) E D t f) (m : D ∈ Y.bounded) (i : ∀ k, E k ∈ Y.bounded) :
    ∃ g : κ → Single A τ, (∀ k, g k ∈ (Y.singles τ).deg (D - E k)) ∧ ∑ k, ↑(t k) * g k = f :=
  let ⟨g, h, e⟩ := h; ⟨(g ·), fun k => (h k).mem (sub_mem m (i k)), (map_sum (Germ.coeRingHom _) (t * g) _).symm.trans (Germ.coe_eq.2 (by simpa [EventuallyEq]))⟩

@[simp] theorem rat_mem (t : ℚ) : t • .unit ∈ Y.bounded := Set.mem_of_eq_of_mem (by bundles) (degree_mem fun _ => t)

variable (Y τ) [h : Current.Divisible τ]

def seq : Fin (card σ + 1) → τ → A := (Y.exists_axes h.out le_rfl).choose

theorem isAxes_seq : Y.IsAxes (Y.seq τ) := (Y.exists_axes h.out le_rfl).choose_spec

abbrev along (d : G →+ MetrisedLineBundle σ ι) : Graded G (Single A τ) := ⟨((Y.singles τ).deg <| d ·), Graded.cast (Graded.one_mem _), (Graded.mul_mem · ·)⟩

abbrev frame : (Y.singles τ).Axes (card σ) := ⟨Y.cone, .unit, Positive.unit, (Y.seq τ ·), fun j => ((Y.isAxes_seq τ).small j).mem, fun _ => .all _⟩

abbrev ray : ℚ →+ MetrisedLineBundle σ ι := (smulAddHom ℚ _).flip .unit

abbrev line : (Y.along τ ray).Axes (card σ) := ⟨.nonneg ℚ, 1, by simp, (Y.seq τ ·), fun j => Graded.cast (𝒜 := Y.singles τ) ((Y.frame τ).mem j), fun _ => .all _⟩

theorem koszulExact_self (d : G →+ MetrisedLineBundle σ ι) {u a : G} (e : d u = .unit) (pos : Y.Positive (d a - .unit)) :
    (Y.along τ d).self.KoszulExact (Y.seq τ · : _ → Single A τ) (a + #· • u) := fun c (z : _ = _) => by
  have key (c : ∀ U : Finset _, (Y.along τ d).self (a + #U • u)) (g : _ → τ → A) (eq : ∀ U, (g U : Single A τ) = (c U).1) U :
      ((Y.along τ d).self.koszul (Y.seq τ · : _ → Single A τ) (a + #· • u) c U).1 = ↑(fun i => RamanujanBound.Koszul.d (Y.seq τ · i) (g · i) U) := by
    rw [Mod.koszul_apply, AddSubgroup.val_finsetSum]
    refine .trans (sum_congr rfl fun j k => ?_) ((map_sum (Germ.coeRingHom _) (fun j => RamanujanBound.Koszul.sign j U • (g (U.erase j) * Y.seq τ j)) U).symm.trans
      (congrArg Germ.ofFun (funext fun i => by simp [RamanujanBound.Koszul.d, mul_comm (g ..)])))
    have : ↑(Y.seq τ j) ∈ (Y.along τ d).deg (a + #U • u - (a + #(U.erase j) • u)) :=
      Graded.cast (𝒜 := Y.singles τ) ((Y.frame τ).mem j) (e.symm.trans (congrArg d (by rw [← card_erase_add_one k]; module)))
    rw [map_zsmul]
    exact congrArg (RamanujanBound.Koszul.sign j U • ·) ((self_act this _).trans (congrArg (· * (Y.seq τ j : Single A τ)) (eq _).symm))
  choose g small eq using fun U => (c U).2.2
  obtain ⟨b, s, k⟩ := exists_small (Y := Y) (fun _ U => d a + #U • .unit) (P := fun i b => RamanujanBound.Koszul.d (Y.seq τ · i) b = (g · i)) fun ε p => by
    filter_upwards [(Y.isAxes_seq τ).exact (D := d a + .const (ε / 2)) (pos.add (.const (ε / 2))).cast _ (half_pos p), eventually_all.2 (small · _ (half_pos p)),
      eventually_all.2 fun U => Germ.coe_eq.1 ((key c g eq U).symm.trans congr(($z U).1))] with i h s z
    exact (h _ (fun U => (s U).cast (by rw [map_add, map_nsmul, e]; module)) (funext z)).imp fun _ => .imp_left fun h U => (h U).cast
  refine ⟨fun U => ⟨↑(b · U), Graded.cast (𝒜 := Y.singles τ) (Small.mem' (D := d a + #U • .unit) (fun ε p => (s ε p).mono fun _ h => h U) (by simpa using pos.continuous)) (by rw [map_add, map_nsmul, e])⟩, funext fun U => ?_⟩
  exact Subtype.ext ((key _ (Function.swap b) (fun _ => rfl) U).trans ((Germ.coe_eq.2 (k.mono fun _ e => congrFun e U)).trans (eq U)))

theorem regular_line : (Y.line τ).IsRegular := fun a l => Y.koszulExact_self τ ray (one_smul ℚ MetrisedLineBundle.unit) ((Positive.unit.smul l).cast (by simp [sub_smul]))

theorem regular_frame : (Y.frame τ).IsRegular := fun _ l => Y.koszulExact_self τ (.id _) rfl l

variable {Y τ}

theorem multiple_seq {n : ℕ} (l : card σ + 2 ≤ n) {f} (s : Y.Small (n • .unit) f) : Y.Multiple (fun _ => .unit) (n • .unit) (Y.seq τ) f :=
  (Y.isAxes_seq τ).divide s (Positive.cast (Y.cone.nsmul_mem Positive.unit _) ((sub_nsmul _ l).trans (sub_eq_add_neg ..).symm))

theorem seq_pow (j) (n : ℕ) : Y.Small (n • .unit) (Y.seq τ j ^ n) := (Y.small τ).pow_mem ((Y.isAxes_seq τ).small j) n

theorem exists_divide {w : ℕ} (m : D ∈ Y.ball w) : letI e := (w + 1) • .unit - D; letI c := (card σ + 1) * (2 * w + 1)
    ∃ t : Fin (card σ) → Single A τ, (∀ k, t k ∈ (Y.singles τ).deg e) ∧
      ∀ j, ∃ g : _ → Single A τ, (∀ k, g k ∈ (Y.singles τ).deg (c • .unit - e)) ∧ ∑ k, t k * g k = (Y.seq τ j : Single A τ) ^ c := by
  have b := Y.bounded.sub_mem (nsmul_mem unit_mem (w + 1)) ⟨_, m⟩
  obtain ⟨t, s, k⟩ := exists_generators (Y := Y) (L := (w + 1) • .unit - D) (D := fun _ => ((card σ + 1) * (2 * w + 1)) • .unit) h.out (m.2.add .unit).cast
    (fun i => by have := m.2.nonneg i; simp at this ⊢; linarith) fun _ => Positive.cast (Y.cone.nsmul_mem m.1 (card σ + 1))
  exact ⟨_, fun j => (s j).mem b, fun j => (k 0 _ (seq_pow j _)).mem (nsmul_mem unit_mem _) fun _ => b⟩


end Arakelov.Locus
