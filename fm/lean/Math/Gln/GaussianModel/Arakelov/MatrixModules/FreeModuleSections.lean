import Gln.GaussianModel.Arakelov.MatrixModules.Values
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Finset RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod
open Maass (Scale)
open GaussianFoundations (Site)
open Fintype (card)
open scoped Matrix
variable {τ : Scale} {k R G O K Λ α σ : Type} [CommRing k] [Countable k] [CommRing R] [AddCommGroup G] [Ring O] [Ring K] [Fintype Λ] {X : Variety k} [X.Projective]
  {a b c : X.G} {V : τ → Type} [∀ i, Fintype (V i)] {r : ℕ}

def Forms.single (C : Forms τ R G) : Graded G (τ → R) := ⟨fun a => ⟨⟨⟨{x | C.deg a x}, SumClosed.add (P := C.deg a)⟩, SumClosed.zero (P := C.deg a)⟩, SumClosed.neg (P := C.deg a)⟩, C.one, C.mul⟩

@[simp] theorem Forms.mem_single {C : Forms τ R G} {a x} : x ∈ C.single.deg a ↔ C.deg a x := .rfl

abbrev Forms.Axes.single {C : Forms τ R G} (x : C.Axes r) : C.single.Axes r := ⟨x.cone, x.unit, x.unit_mem, x.val, x.mem, fun _ => .all _⟩

theorem Admissible.solve [Countable R] [Finite α] (p : τ → (α → R) → Prop) (q : τ → (α → R) → (α → R) → Prop)
    (h : ∀ (I : Type) (e : I → τ) (c : I → α → R), (∀ U, Digits (τ.N <| e ·) (c · U)) → (∀ i, p (e i) (c i)) → ∃ b : I → α → R, (∀ U, Digits (τ.N <| e ·) (b · U)) ∧ ∀ i, q (e i) (c i) (b i))
    {c : ∀ i, V i → α → R} (m : ∀ U, Each Admissible (c · · U)) (e : ∀ᶠ i in τ.𝒰, ∀ v, p i (c i v)) :
    ∃ b : ∀ i, V i → α → R, (∀ U, Each Admissible (b · · U)) ∧ ∀ᶠ i in τ.𝒰, ∀ v, q i (c i v) (b i v) := by
  classical
  choose S d m using fun U => Admissible.uniform (fun i => Set.finite_range (c i · U)) (m U)
  let good (i : τ) := (∀ v, p i (c i v)) ∧ ∀ U, .range (c i · U) ⊆ S U i
  obtain ⟨b, d, h⟩ := h {v : Σ i, V i // good v.1} (·.1.1) (c _ ·.1.2) (fun U => (d U).seq _ fun v => v.2.2 U ⟨_, rfl⟩) (·.2.1 _)
  have g : ∀ᶠ i in τ.𝒰, good i := e.and (eventually_all.2 m)
  refine ⟨fun i v => if h : good i then b ⟨⟨i, v⟩, h⟩ else 0, fun U x n => ?_, g.mono fun i g v => by simpa [g] using h ⟨⟨i, v⟩, g⟩⟩
  obtain ⟨T, C, d⟩ := d U
  exact DigitsOn.admissible (F := fun i => {x | ∃ v g, b ⟨⟨i, v⟩, g⟩ U = x}) ⟨T, C, fun i _ ⟨v, g, e⟩ => d ⟨⟨i, v⟩, g⟩ _ e.symm⟩ .refl
    ((g.and n).mono fun _ ⟨g, v, e⟩ => ⟨v, g, by simpa [g] using e⟩)

namespace Place
variable [Fintype α] [DecidableEq α] {V : α → τ → Type} [∀ j i, Fintype (V j i)] (P : ∀ j, Place Λ (V j))

abbrev sigma : Place Λ fun i => Σ j, V j i := ⟨Σ j, (P j).κ, fun i v => ⟨v.1, (P _).block i v.2⟩, fun i v => (P _).conf i v.2, (eventually_all.2 (P · |>.inj)).mono fun i h => by
  rintro ⟨j, u⟩ ⟨j', v⟩ e c; obtain rfl : j = j' := congr($e.1); exact congrArg _ (h j u v (by simpa using e) c)⟩

theorem mat_sigma (l) (f : ∀ i, Matrix _ _ R) (p q) : (sigma P).mat l (sigma P) f p q = (P p.1).mat l (P q.1) (fun i => (f i).submatrix (⟨p.1, ·⟩) (⟨q.1, ·⟩)) p.2 q.2 := Legs.mk_congr fun i => by
  obtain ⟨⟨j, p⟩, j', q⟩ := p, q
  simp only [stage_apply, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single j (by simp +contextual), sum_comm, Fintype.sum_eq_single j' (by simp +contextual)]; simp

end Place

namespace Digit

theorem solves [IsNoetherianRing k] [Standard X] [Fintype σ] [LinearOrder σ] (x : X.System σ) (pos : 0 ≤ Standard.degree x.deg) {D : Degrees τ G X.G} {n} (s : Short τ.N n) {d : _ → G}
    (deg : ∀ U, ∀ᶠ i in τ.𝒰, D.val (d U) i = D.val (d ∅) i + #U • n i • x.deg) (big : ∀ (m : ℕ) a, ∀ᶠ i in τ.𝒰, m ≤ Standard.degree (D.val (d ∅) i) a) :
    (forms X D).Solves (x.val · ^ n ·) d := fun V _ c h z => by
  obtain ⟨m, H⟩ := exists_koszul (s := fun j => ⟨_, _, x.mem j⟩) x.irr_le fun _ => pos
  let p (i : τ) (c : Finset σ → X.A) := ∀ U, c U ∈ X.deg (D.val (d ∅) i + ∑ _ ∈ U, n i • x.deg)
  obtain ⟨b, a, e⟩ := Admissible.solve (fun i c => (∀ a, m ≤ Standard.degree (D.val (d ∅) i) a) ∧ p i c ∧ Koszul.d (x.val · ^ n i) c = 0) (fun i c b => p i b ∧ Koszul.d (x.val · ^ n i) b = c)
    (fun I e c u v => (H I _ _ (fun _ => n ∘ e) c (v · |>.1) (fun _ => s.comp e) (fun U => ⟨u U, (v · |>.2.1 U)⟩) (v · |>.2.2)).imp fun _ h => ⟨(h.1 · |>.1), fun i => ⟨(h.1 · |>.2 i), h.2 i⟩⟩)
    (c := c) (fun U _ e => (h U _ e).1) (by
      filter_upwards [eventually_all.2 deg, eventually_all.2 (big m), z, eventually_all.2 fun U => eventually_forall (p := fun i x => x ∈ X.deg (D.val (d U) i)) (h U · · |>.2)]
        with i deg big z h v using ⟨big, fun U => by rw [sum_const, ← deg]; exact h U v, z v⟩)
  exact ⟨b, fun U y k => ⟨a U y k, by filter_upwards [e, k, deg U] with i e ⟨v, k⟩ deg; simpa [deg, k] using (e v).1 U⟩, e.mono fun _ h => (h · |>.2)⟩

theorem isRegular [IsNoetherianRing k] [Standard X] (x : X.System (Fin (r + 1))) (pos : ∀ a, 0 < Standard.degree x.deg a) {cone : AddSubmonoid X.G} (h)
    (le : ∀ a ∈ cone, 0 ≤ Standard.degree a) : (axes τ x cone h).graded.IsRegular :=
  Forms.Axes.isRegular _ fun a m => solves x (pos · |>.le) .refl (fun U => .of_forall fun i => by simp [Axes.from]; module) fun n j =>
    (τ.tendsto_N.eventually_ge_atTop n).mono fun i l => by have := le _ m j; have := pos j; simp [Axes.from] at *; nlinarith

namespace Frame
variable {d : ℕ} (F : Frame X d)

theorem admissible_cov {f : τ → X.A} (h : Admissible f) {x} (e : ∀ᶠ i in τ.𝒰, ∃ p, F.cov (τ.N i • a) p (f i) = x i) : Admissible x := have ⟨g, h, k⟩ := h
  DigitsOn.admissible (digits₁_iff (f := fun i p => F.cov (τ.N i • a) p (g i)).2 (F.cov_digits _ ((ShortDeg.smul .refl a).comp Sigma.fst) (h.comp _))) .refl (e.mp (k.mono fun _ k => k ▸ id))

theorem admissible_vec {x} (e : ∀ᶠ i in τ.𝒰, ∃ p, F.vec (τ.N i • a) p = x i) : Admissible x :=
  DigitsOn.admissible (digits₁_iff (f := fun i => F.vec (τ.N i • a)).2 (F.vec_digits _ ((ShortDeg.smul .refl a).comp Sigma.fst))) .refl e

theorem admissible_sum {V : τ → Type} {f : ∀ i, Matrix (V i) (F.V (τ.N i • a)) k} (h : Entries Admissible f) : Each Admissible fun i v => ∑ p, f i v p • F.vec _ p := fun x e =>
  (h.map (C' := Admissible) (fun _ => algebraMap k X.A) (.map _)).mul (R := Admissible) (g := fun i => .of fun p (_ : Unit) => F.vec _ p) (fun _ e => F.admissible_vec (by simpa using e))
    (F.fits (.ofUnit _ .refl) a).poly RingClosed.mul x (by simpa [Matrix.mul_apply, Algebra.smul_def] using e)

theorem entries_mat {f : τ → X.A} (h : Admissible f) : Entries Admissible fun i => F.mat (τ.N i • a) (τ.N i • b) (f i) := have ⟨g, h, e⟩ := h
  entries_of (f := fun i => F.mat _ _ (g i)) (digits₂_iff.2 (F.mat_digits _ _ ((ShortDeg.smul .refl a).comp Sigma.fst) ((ShortDeg.smul .refl b).comp Sigma.fst) (h.comp _)))
    (e.mono fun _ => congrArg _) fun _ _ => id

theorem vecMul_mat (v f q) : (v ᵥ* F.mat a b f) q = F.cov b q ((∑ p, v p • F.vec a p) * f) := by simp [Matrix.vecMul, dotProduct, mat_apply, sum_mul]

variable {F}
theorem IsBasis.cov_comb (h : F.IsBasis) (v : _ → k) (q) : F.cov a q (∑ p, v p • F.vec a p) = v q := by simp [h a]
theorem IsBasis.mat_eq_one (h : F.IsBasis) : F.mat a a 1 = 1 := by ext; simp [mat_apply, h a, Matrix.one_apply, eq_comm]

end Frame

variable (X Λ) in
structure Bases where
  {d : ℕ}
  frame : Frame X d
  basis : frame.IsBasis
  indexEmbedding (g : X.G) : UniformIndexEmbedding Λ fun n => frame.V ((n : ℕ) • g)

def Frame.bases {d} (F : Frame X d) (h : F.IsBasis) : Bases (Fin d) X := ⟨F, h, fun g => .of <|
  have ⟨C, h⟩ := F.card_le (ShortDeg.smul (u := PNat.val) .refl g)
  ⟨C * 2 ^ d, fun n => (h n).trans (by rw [mul_assoc, ← mul_pow]; gcongr; have := n.pos; omega)⟩⟩

variable (τ O Λ X) in
structure Sections extends Bases Λ X where
  ρ : Action O (Admissible (τ := τ) (R := k))
  l : Λ ↪ Site

namespace Sections
variable (B : Sections τ O Λ X) (Q : Value O K) {f g : τ → X.A}

abbrev κ (a : X.G) := (B.indexEmbedding a).κ
abbrev place (a : X.G) : Place Λ fun i : τ => B.frame.V (τ.N i • a) := (B.indexEmbedding a).place τ
abbrev op (a b : X.G) (f : ∀ i : τ, Matrix (B.frame.V (τ.N i • a)) (B.frame.V (τ.N i • b)) k) : Matrix (B.κ a) (B.κ b) O := B.ρ.mat B.l (B.place a) (B.place b) f
def mul (a b : X.G) (f : τ → X.A) := B.op a b fun i => B.frame.mat _ _ (f i)

theorem mul_mul (h : (adm τ X).deg (b - a) f) (k : Admissible g) : B.mul a b f * B.mul b c g = B.mul a c (f * g) :=
  (B.ρ.mat_mul _ _ _ (B.frame.entries_mat h.1) (B.frame.entries_mat k)).trans (B.ρ.mat_congr _ _ (h.2.mono fun _ m => B.frame.mat_mul (by simpa [smul_sub] using m) _))

theorem mul_add (h : Admissible f) (k : Admissible g) : B.mul a b (f + g) = B.mul a b f + B.mul a b g :=
  (B.ρ.mat_congr _ _ (.of_forall fun _ => map_add ..)).trans (B.ρ.mat_add _ _ (B.frame.entries_mat h) (B.frame.entries_mat k))

theorem one_mem (a : X.G) : (adm τ X).deg (a - a) 1 := (sub_self a).symm ▸ (adm τ X).one

def top (a : X.G) : Submodule K (B.κ a → Q) := LinearMap.eqLocus (Q.mat (B.mul a a 1)) .id

theorem mul_mem (h : (adm τ X).deg (b - a) f) (m) : Q.mat (B.mul a b f) m ∈ B.top Q b := (Q.mat_mat m).trans (by rw [B.mul_mul h (one_mem b).1, mul_one]; rfl)

theorem op_mem {f} (h : Entries Admissible f) (m) : Q.mat (B.op a b f) m ∈ B.top Q b := (Q.mat_mat m).trans <| congrArg (Q.mat · m) <|
  (B.ρ.mat_mul _ _ _ h (B.frame.entries_mat (one_mem b).1)).trans (B.ρ.mat_congr _ _ (by simp [B.basis.mat_eq_one]))

structure Free (N : (adm τ X).single.Mod K) where
  app (g : X.G) : N g →ₗ[K] B.κ g → Q
  injective : ∀ a, Injective (app a)
  range : ∀ a, (app a).range = B.top Q a
  comm : ∀ {a b f}, (adm τ X).deg (b - a) f → ∀ m, app b (N.act a b f m) = Q.mat (B.mul a b f) (app a m)

def free : (adm τ X).single.Mod K := .of (B.top Q ·) (fun a b f h => (Q.mat (B.mul a b f)).restrict fun m _ => B.mul_mem Q h m) (fun _ _ m => Subtype.ext m.2)
  (fun _ _ _ _ h k _ => Subtype.ext (by simp [B.mul_add h.1 k.1])) fun _ _ _ _ _ h k _ _ => Subtype.ext (by simp [Q.mat_mat, B.mul_mul h k.1])

def isFree : B.Free Q (B.free Q) := ⟨fun _ => Submodule.subtype _, fun _ => Subtype.val_injective, fun _ => Submodule.range_subtype _, fun h _ => by simp [free, h]⟩

end Sections
end Digit
end Arakelov
