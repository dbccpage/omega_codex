import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites
import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Merge
open GaussianFoundations Maass RankTwoForms.Merge Filter Set
open scoped Classical
variable {τ : Scale}

abbrev plain (τ : Scale) : Scale := { τ with base := τ.N, base_pos := τ.N_pos, base_le _ := le_rfl, le_base := ⟨1, by simp⟩ }

def Fits (i : τ) : Prop := τ.N i ∣ τ.base i ^ 2

abbrev Rest (i : τ) := Fin (τ.base i ^ 2 / τ.N i)

variable {i : τ} (h : Fits i)

def pack : (Fin 2 → Fin (τ.base i)) ≃ Fin (τ.N i) × Rest i := Fintype.equivOfCardEq (by simp [Nat.mul_div_cancel' h])

def read (x : τ.BasisConfiguration i) (s : Site) := pack h fun j => x (split.symm (s, j))

def pairs (S : Finset Site) : Finset Site := (S ×ˢ .range 2).map split.symm.toEmbedding

theorem mem_pairs {S t} : t ∈ pairs S ↔ (split t).1 ∈ S ∧ (split t).2 < 2 := by simp [pairs]

theorem eqOn_pairs {S} {x y : τ.BasisConfiguration i} : EqOn x y (pairs S) ↔ EqOn (read h x) (read h y) S := by
  simp only [EqOn, read, Equiv.apply_eq_iff_eq, funext_iff, Fin.forall_iff, Finset.mem_coe, mem_pairs]
  exact split.forall_congr_left.trans (by simp; grind)

variable {ι κ : τ → Type} (R : Chart (σ := plain τ) ι)

def write (u : Site → Fin (τ.N i) × Rest i) : τ.BasisConfiguration i := fun t => (pack h).symm (u (split t).1) (.ofNat 2 (split t).2)

@[simp] theorem read_write (u) : read h (write h u) = u := by ext1; simp [read, write]

def fill {S : Finset Site} (r : S → Rest i) (s : Site) : Rest i := if m : s ∈ S then r ⟨s, m⟩ else (pack h fun _ => ⟨0, τ.base_pos i⟩).2

variable (τ) in
def chart : Chart (σ := τ) ι where
  sites := pairs R.sites
  Copy i := PLift (Fits i) × R.Copy i × (R.sites → Rest i)
  emb i u c := write c.1.1 fun s => (R.emb i u c.2.1 s, fill c.1.1 c.2.2 s)
  inj {i u v c d} e := by
    rw [eqOn_pairs c.1.1, read_write, read_write] at e
    exact (R.inj fun s m => congr($(e m).1)).imp_right fun k => Prod.ext (Subsingleton.elim ..) (Prod.ext k (funext fun s => by simpa [fill] using congr($(e s.2).2)))

variable {x y : τ.BasisConfiguration i} {u v : ι i}

theorem meets : (∃ c, EqOn x ((chart τ R).emb i u c) (chart τ R).sites ∧ EqOn y ((chart τ R).emb i v c) (chart τ R).sites) ↔
    (∀ s ∈ R.sites, (read h x s).2 = (read h y s).2) ∧ ∃ c, EqOn (read h x · |>.1) (R.emb i u c) R.sites ∧ EqOn (read h y · |>.1) (R.emb i v c) R.sites := by
  simp only [chart, eqOn_pairs h, read_write]
  exact ⟨fun ⟨c, a, b⟩ => ⟨fun s m => by rw [a m, b m], c.2.1, fun s m => congr($(a m).1), fun s m => congr($(b m).1)⟩, fun ⟨e, c, a, b⟩ =>
    ⟨(⟨h⟩, c, fun s => (read h x s).2), fun s m => Prod.ext (a m) (by simp [fill, Finset.mem_coe.1 m]), fun s m => Prod.ext (b m) (by simp [fill, Finset.mem_coe.1 m, e s m])⟩⟩

def Same (x y : τ.BasisConfiguration i) : Prop := (∀ t, 2 ≤ (split t).2 → x t = y t) ∧ ∀ s, (read h x s).2 = (read h y s).2

theorem links : (chart τ R).Links u v x y ↔ Same h x y ∧ R.Links (i := i) u v (read h x · |>.1) (read h y · |>.1) := by
  have : EqOn x y (↑(chart τ R).sites)ᶜ ↔ (∀ t, 2 ≤ (split t).2 → x t = y t) ∧ ∀ s ∉ R.sites, read h x s = read h y s := by
    have := fun s => eqOn_pairs h (S := {s}) (x := x) (y := y)
    simp only [Finset.coe_singleton, eqOn_singleton] at this
    simp only [← this]; simp [chart, EqOn, mem_pairs]; grind
  rw [Chart.Links, meets h, this, Chart.Links, ← and_assoc, ← and_assoc]
  exact and_congr_left' (by simp [Same, EqOn, Prod.ext_iff]; grind)

variable {K : Type} [Field K]

variable (τ) in
def expand (k : ∀ i : τ, (plain τ).BasisConfiguration i → (plain τ).BasisConfiguration i → K) (i : τ) (x y : τ.BasisConfiguration i) : K :=
  if h : ∃ h, Same h x y then k i (read h.1 x · |>.1) (read h.1 y · |>.1) else 0

theorem expand_kernel (a : ∀ i, Matrix (ι i) (ι i) K) : expand τ (R.kernel a) = (chart τ R).kernel a := by
  ext i x y
  by_cases! e : ∃ u v, (chart τ R).Links u v x y
  · obtain ⟨u, v, l⟩ := e
    obtain ⟨s, k⟩ := (links l.2.choose.1.1 R).1 l
    rw [l.kernel, expand, dite_eq_left ⟨_, s⟩, k.kernel]
  rw [Chart.kernel_eq_zero (by simp [e])]
  exact dite_eq_right_iff.2 fun ⟨h, s⟩ => Chart.kernel_eq_zero fun u v l => (e u v ((links h R).2 ⟨s, l⟩)).elim

theorem kernel_congr {R R' : Chart (σ := τ) ι} (h : ∀ i (u v : ι i) x y, R.Links u v x y ↔ R'.Links u v x y) (a : ∀ i, Matrix (ι i) (ι i) K) : R.kernel a = R'.kernel a := by
  unfold Chart.kernel; simp only [h]

theorem disjoint_pairs {S T} (d : Disjoint S T) : Disjoint (pairs S) (pairs T) := by simp [pairs, Finset.disjoint_product, d]

theorem kernel_tens (R' : Chart (σ := plain τ) κ) (d) (a) : (chart τ (R.tens R' d)).kernel (A := K) a = ((chart τ R).tens (chart τ R') (disjoint_pairs d)).kernel a :=
  kernel_congr (fun i u v x y => by
    by_cases h : Fits i
    swap; exact iff_of_false (fun l => h l.2.choose.1.1) fun l => h l.2.choose.1.1.1
    have e : (↑(chart τ R).sites ∪ ↑(chart τ R').sites : Set Site) = (chart τ (R.tens R' d)).sites := by ext; simp [chart, mem_pairs, or_and_right]
    rw [Chart.links_tens, e, meets h, meets h]
    refine ⟨fun l => ?_, fun ⟨o, ⟨p, c, a, b⟩, q, c', a', b'⟩ => ⟨o, (meets h _).2 ⟨by simpa [or_imp, forall_and] using ⟨p, q⟩, (c, c'), ?_⟩⟩⟩
    · obtain ⟨s, k⟩ := (links h _).1 l
      exact ⟨l.1, ⟨fun _ _ => s.2 _, (Chart.links_tens.1 k).2.1⟩, fun _ _ => s.2 _, (Chart.links_tens.1 k).2.2⟩
    · constructor <;> intro s m <;> by_cases k : s ∈ R.sites <;> simp [Chart.tens, k] at m ⊢
      exacts [a k, a' m, b k, b' m]) a

theorem kernel_move (g) (a) : (chart τ (R.move g)).kernel (A := K) a = ((chart τ R).move (blocks g)).kernel a := kernel_congr (fun i u v x y => by
  by_cases h : Fits i
  swap; exact iff_of_false (fun l => h l.2.choose.1.1) fun l => h l.2.choose.1.1
  have move {σ : Scale} {ι : σ → Type} (R : Chart ι) (g : Equiv.Perm Site) {i} (u v : ι i) (x y) : (R.move g).Links u v x y ↔ R.Links u v (x ∘ g) (y ∘ g) := by
    simp only [Chart.Links, Chart.move, Finset.coe_image, ← g.image_compl]; simp only [EqOn, forall_mem_image]; simp
  have e (x) : read h (x ∘ blocks g) = read h x ∘ g := by ext1; simp [read, blocks]
  rw [links h, move, move, links h, Same, Same, e, e]
  exact and_congr_left' (((blocks g).surjective.forall.trans (by simp [blocks])).and g.surjective.forall)) a

variable {L : Lin} [World L] [NumberField K] (fits : ∀ᶠ i : τ in τ.𝒰, Fits i)

theorem admissible {a : ∀ i, Matrix (ι i) (ι i) K} (h : Adic.Admissible (τ := plain τ) a) : Adic.Admissible (τ := τ) a := h

def wide (W : Wide τ K L) : Wide (plain τ) K (Merged L) where
  act k := W.act (expand τ k)
  act_unit := by
    refine .trans (congrArg W.act ?_) ((W.act_congr (.unit τ) (a := fun i => if Fits i then 1 else 0) (Adic.Admissible.one.congr (fits.mono (by simp +contextual))) .one
      (fits.mono (by simp +contextual))).trans W.act_unit)
    rw [expand_kernel]; ext i x y
    by_cases h : Fits i <;> simp [Chart.kernel, Chart.Links, chart, pairs, h, Chart.unit]
  act_congr R _ _ a b e := by simp only [expand_kernel]; exact W.act_congr _ (admissible a) (admissible b) e
  act_add R _ _ a b := by simp only [expand_kernel]; exact W.act_add _ (admissible a) (admissible b)
  act_mul R _ _ a b := by simp only [expand_kernel]; exact W.act_mul _ (admissible a) (admissible b)
  act_tens R R' d _ _ a b := by simp only [expand_kernel, kernel_tens]; exact W.act_tens _ _ _ (admissible a) (admissible b)
  perm_act R g _ a := by simp only [expand_kernel, kernel_move]; exact W.perm_act _ _ (admissible a)
  div := W.div
  div_nonneg := W.div_nonneg
  unit := W.unit
  unit_pos := W.unit_pos
  divisorDegree_div := W.divisorDegree_div
  div_inf := W.div_inf
  bdl_graph R _ a := by simp only [expand_kernel]; exact W.bdl_graph _ (admissible a)
  deg_graph R _ _ a s := by simp only [expand_kernel]; exact W.deg_graph _ (admissible a) s

def allFields (W : AllFields τ L) : AllFields (plain τ) (Merged L) where
  wide i := wide fits (W.wide i)
  unit_wide := W.unit_wide
  restrict_wide i f := by
    rw [← W.restrict_wide]
    simp only [wide, Wide.restrict, Matrices.restrict]; congr 2; ext1 k; congr 1; ext; simp [expand, apply_dite f]

theorem splitting_eq (W : AllFields τ L) : (allFields fits W).splitting.toPrimeDivisors = (W.map (RankTwoForms.Merge.ext L)).splitting.toPrimeDivisors := rfl

theorem hasSwaps (h : (Neutral : Class L).HasSwaps) : (Neutral : Class (Merged L)).HasSwaps := fun g _ c fix _ _ X ε p =>
  let ⟨θ, G, Y, n, o, k⟩ := h (blocks g) _ (countable_blocks c) (fun _ m => blocks_fix (fix _ m)) X ε p
  ⟨θ, G, Y, n, on_merged.2 o, k⟩

end Arakelov.Merge
