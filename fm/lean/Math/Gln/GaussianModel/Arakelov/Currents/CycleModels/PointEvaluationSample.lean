import Gln.GaussianModel.Arakelov.Currents.CycleModels.KoszulSubspaces
import Gln.GaussianModel.Arakelov.Currents.CycleModels.SpherePreservingMaps
import Gln.GaussianModel.Arakelov.Currents.CycleModels.InfinitePlace
import Gln.GaussianModel.Arakelov.Currents.CycleModels.LatticeTensorProducts
import Gln.GaussianModel.Arakelov.ThetaMultipliers.PureClosure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Current
open Filter Function MulOpposite QuaternionForms GaussianFoundations.Laurent Locus
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
variable {σ ι A Λ X F R E G M : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Fintype Λ] [DecidableEq Λ] [OpField F] [OpField R]
  [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {τ : Maass.Scale} {D : MetrisedLineBundle σ ι}

scoped instance instFlatInt : Module.Flat ℤ R := Graded.flat_of_rat R ((algebraMap Qbar R).comp (algebraMap ℚ Qbar))

theorem _root_.Arakelov.Locus.ball_sub {E s t} (h : D ∈ Y.ball s) (k : E ∈ Y.ball t) : D - E ∈ Y.ball (s + t) := sub_eq_add_neg D E ▸ Locus.ball_add h (ball_neg k)

def tile {κ : Type} [Finite κ] [Nonempty κ] : (κ × Site) × Site ↪ Site := Classical.choice <| (Cardinal.le_def ..).1 <| by
  rw [Cardinal.mk_prod, Cardinal.mk_prod]; simp [Cardinal.mul_eq_right (Cardinal.aleph0_le_mk Site) (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)) (Cardinal.mk_ne_zero κ)]

def half (k : Fin 2) : Site ↪ Site := .trans (.sectR (k, Classical.arbitrary _) _) tile

theorem disjoint_half : Disjoint (Set.range (half 0)) (.range (half 1)) := Set.disjoint_range_iff.2 (by simp [half])

abbrev SiteConfiguration (i : τ) := Site → Fin (τ.N i)

def diag : (∀ i : τ, SiteConfiguration i → ℂ) →+* Legs τ ℂ := Legs.mk.comp
  { toFun g i := ⟨fun x => .single x (g i x)⟩
    map_one' := rfl
    map_zero' := by ext; simp
    map_add' _ _ := by ext; simp
    map_mul' _ _ := by ext; simp [Rows.mul_row] }

def vary (l : Λ ↪ Site) : (∀ i : τ, SiteConfiguration i → Matrix (Λ → Fin (τ.N i)) (Λ → Fin (τ.N i)) ℂ) →+ Legs τ ℂ :=
  .mk' (fun m => .mk fun i => ⟨fun x => (Rows.shift l (Rows.ofMatrix (m i x))).row x⟩) fun _ _ => Legs.mk_congr fun _ => by ext; simp

theorem vary_const (l : Λ ↪ Site) (m) : vary (τ := τ) l (fun i _ => m i) = Legs.ofMatrix l m := rfl

theorem vary_mul (l : Λ ↪ Site) (m n) (h : ∀ (i : τ) j x, n i (extend l j x) = n i x) : vary l m * vary l n = vary l (m * n) := Legs.mk_congr fun i => Rows.ext fun x => by
  simp only [Pi.mul_apply, map_mul, Rows.mul_row]
  rw [Rows.shift, Rows.Lens.hom_row, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]; simp [comp_def, Rows.lens, h]

theorem diag_eq (l : Λ ↪ Site) (g) : diag (τ := τ) g = vary l fun i x => .diagonal fun j => g i (extend l j x) := Legs.mk_congr fun i => Rows.ext fun x => by
  have e (d : (Λ → Fin (τ.N i)) → ℂ) j : (Rows.ofMatrix (.diagonal d)).row j = .single j (d j) := by ext; simp [Finsupp.single_apply]; rfl
  have : extend l (x ∘ l) x = x := funext fun s => by obtain ⟨_, rfl⟩ | n := em (∃ j, l j = s) <;> simp [l.injective.extend_apply, *]
  simp [Rows.shift, Rows.Lens.hom_row, Rows.lens, e, this]

theorem diag_eq_ofMatrix (l : Λ ↪ Site) {g} (h : ∀ i : τ, DependsOn (g i) (.range l)) : diag g = .ofMatrix l fun i => .diagonal fun j => g i (extend l j 0) :=
  (diag_eq l g).trans (congrArg (vary l) (funext₂ fun i _ => congrArg _ (funext fun _ => h i (by simp [l.injective.extend_apply]))))

def IsTame (g : ∀ i : τ, SiteConfiguration i → ℂ) : Prop := ∃ c : ℕ, ∀ᶠ i in τ.𝒰, ∀ x, ‖g i x‖ ≤ Real.exp (c * τ.N i)

theorem norm_diagonal_le {κ : Type} [DecidableEq κ] {d : κ → ℂ} {c x} (h : ∀ k, ‖d k‖ ≤ Real.exp c) : (∃ j k, Matrix.diagonal d j k = x) → ‖x‖ ≤ Real.exp c := by
  rintro ⟨j, k, rfl⟩; by_cases j = k <;> simp [Real.exp_nonneg, *]

theorem diag_mem {g} {T : Finset Site} (h : ∀ i : τ, DependsOn (g i) T) (t : IsTame g) : diag g ∈ Legs.sized Moderate T := open Classical in
  diag_eq_ofMatrix (.subtype (· ∈ T)) (fun i => (h i).mono (by simp)) ▸ Legs.ofMatrix_mem _ fun _ e => t.imp fun _ h => (h.and e).mono fun _ h => norm_diagonal_le (fun _ => h.1 _) h.2

variable (Y τ X) in
structure Sample where
  pt : X → ∀ i : τ, SiteConfiguration i → Y.sphere
  legs : Finset Site
  depends (x i) : DependsOn (pt x i) legs

def Sample.hom (P : Sample X Y τ) (x : X) : Single A τ →+* Legs τ ℂ where
  toFun f := f.liftOn (fun f => diag fun i c => Y.ev (P.pt x i c) (f i)) fun _ _ e => Legs.mk_eq.2 (e.mono fun _ e => by simp [e])
  map_one' := .trans (congrArg diag (by simp; rfl)) diag.map_one
  map_zero' := .trans (congrArg diag (by simp; rfl)) diag.map_zero
  map_add' := by rintro ⟨⟩ ⟨⟩; exact .trans (congrArg diag (funext₂ fun _ _ => map_add ..)) (diag.map_add ..)
  map_mul' := by rintro ⟨⟩ ⟨⟩; exact .trans (congrArg diag (funext₂ fun _ _ => map_mul ..)) (diag.map_mul ..)

theorem Sample.hom_mem (P : Sample X Y τ) (x) {f} : f ∈ Y.tame τ → P.hom x f ∈ Legs.sized Moderate P.legs
  | ⟨g, c, h, e⟩ => e ▸ diag_mem (fun i _ _ k => congrArg (Y.ev · (g i)) (P.depends x i k)) ⟨c, h.mono fun _ h _ => h _⟩

namespace Infinite
variable (𝔓 : Infinite τ γ E) (P : Sample X Y τ) {f g : Single A τ}

theorem op_mul {S T a b} (h : a ∈ Legs.sized Moderate S) (k : b ∈ Legs.sized Moderate T) : 𝔓.legs.op (a * b) = 𝔓.legs.op a * 𝔓.legs.op b :=
  𝔓.legs.op_mul (Legs.sized_mono h) (Legs.sized_mono k)

theorem le_v_diag {g} {T : Finset Site} (h : ∀ i, DependsOn (g i) T) {c : ℝ} (l : ∀ ε > 0, ∀ᶠ i in τ.𝒰, ∀ x, ‖g i x‖ ≤ Real.exp ((-c + ε) * τ.N i)) : c ≤ v (𝔓.legs.op (diag g)) :=
  open Classical in diag_eq_ofMatrix (.subtype (· ∈ T)) (fun i => (h i).mono (by simp)) ▸ 𝔓.le_v _ fun _ e ε p => ((l ε p).and e).mono fun _ h => norm_diagonal_le (fun _ => h.1 _) h.2

def power (t : ℝ) : E := 𝔓.legs.op (diag fun i _ => Real.exp (-t * τ.N i))

theorem power_mem (t : ℝ) : (diag fun i _ => Real.exp (-t * τ.N i)) ∈ Legs.sized Moderate (∅ : Finset Site) :=
  diag_mem (fun _ _ _ _ => rfl) ⟨⌈-t⌉₊, .of_forall fun _ _ => by rw [Complex.norm_of_nonneg (Real.exp_nonneg _)]; gcongr; exact Nat.le_ceil _⟩

theorem within (t) : Within t t (𝔓.power t) := by
  have le (t : ℝ) : t ≤ v (𝔓.power t) := 𝔓.le_v_diag (T := ∅) (fun _ _ _ _ => rfl) fun ε p => .of_forall fun _ _ => by rw [Complex.norm_of_nonneg (Real.exp_nonneg _)]; gcongr; linarith
  have e : 𝔓.power t * 𝔓.power (-t) = 1 := by
    rw [power, power, ← 𝔓.op_mul (power_mem _) (power_mem _), ← map_mul, ← 𝔓.legs.op_one, ← diag.map_one]; congr; ext; simp [← Complex.exp_add]
  have u := IsUnit.of_mul_eq_one _ e
  exact ⟨u, le t, by rw [← mul_one (Ring.inverse _), ← e, Ring.inverse_mul_cancel_left _ _ u]; exact le _⟩

theorem commute_power (t) (a : E) : Commute (𝔓.power t) a := ((𝔓.legs_lie (power_mem t)).apart (Nominal.lies a) (by simp)).commute

def π (t : ℝ) : 𝒪 E := .mk (𝔓.power (max t 0)) (le_trans (by simp) (𝔓.within _).le)

def act (f : Single A τ) (x : X) : E := 𝔓.legs.op (P.hom x f)

def acts : Y.tame τ →+* X → E where
  toFun f := 𝔓.act P f
  map_one' := funext (by simp [act])
  map_zero' := funext (by simp [act])
  map_add' f g := funext fun x => (congrArg _ (map_add ..)).trans (𝔓.legs.op_add (Legs.sized_mono (P.hom_mem x f.2)) (Legs.sized_mono (P.hom_mem x g.2)))
  map_mul' f g := funext fun x => (congrArg _ (map_mul ..)).trans (𝔓.op_mul (P.hom_mem x f.2) (P.hom_mem x g.2))

structure Inside (U : Region X) : Prop where
  sites : 𝔓.owner ⁻¹' P.legs ⊆ U.sites
  rel {x y} : U.rel x y → P.pt x = P.pt y

variable {𝔓 P} in
theorem Inside.act {U} (h : 𝔓.Inside P U) (m : f ∈ Y.tame τ) : 𝔓.act P f ∈ U.ring E :=
  ⟨⟨_, h.1, by simpa using P.legs.countable_toSet.biUnion fun s _ => (𝔓.fibre s).1, fun _ k => funext fun x => (𝔓.legs_lie (P.hom_mem x m)).fixed k⟩,
    fun x y r => by simp only [Infinite.act, Sample.hom, h.rel r]⟩

variable [dvd : Divisible τ]

theorem exists_faithful (p : Y.Positive D) : ∃ (κ : Type) (_ : Finite κ) (u : κ → τ → A), (∀ k, Y.Small D (u k)) ∧ ∀ w, (∀ k, 𝔓.act P (u k) * w = 0) → w = 0 := by
  classical
  obtain ⟨m, pos, κ, fin, s, h⟩ := p.base 1 one_pos
  have := Fintype.ofFinite κ
  obtain ⟨c, l⟩ := (isCompact_range p.continuous).bddBelow
  have small k : Y.Small D fun i : τ => s k ^ (τ.N i / m) := .of_sec ((dvd.out m pos).mono fun _ d => ((h.sec k).pow _).cast (by rw [smul_smul, Nat.div_mul_cancel d]))
  choose j large using h.large
  refine ⟨κ, fin, _, small, fun w z => funext fun x => ?_⟩
  let g k i y := if j (P.pt x i y) = k then (Y.ev (P.pt x i y) (s k) ^ (τ.N i / m))⁻¹ else 0
  have mem k := diag_mem (g := g k) (T := P.legs) (fun i _ _ e => by simp only [g, P.depends x i e]) ⟨⌈1 - c⌉₊, (dvd.out m pos).mono fun i d y => by
    simp only [g]; split_ifs with e
    · grw [← e, norm_inv, norm_pow, ← large, ← Real.exp_nat_mul, ← Real.exp_neg, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, ← mul_sub, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel d, ← Nat.le_ceil, ← show c ≤ D.2 _ from l ⟨_, rfl⟩]
      exact le_of_eq (by ring_nf)
    · simp [Real.exp_nonneg]⟩
  have hom k := P.hom_mem x ((small k).mem' p.continuous).1
  have one : ∑ k, diag (g k) * P.hom x ↑(fun i : τ => s k ^ (τ.N i / m)) = 1 := .trans (Finset.sum_congr rfl fun _ _ => (diag.map_mul ..).symm) <| by
    rw [← map_sum, ← diag.map_one]; congr; ext; simp [g, norm_pos_iff.1 ((Real.exp_pos _).trans_le (large _))]
  rw [← one_mul (w x), ← 𝔓.legs.op_one, ← one, 𝔓.legs.op_sum fun k _ => Legs.sized_mono (Legs.mul_mem (mem k) (hom k) RingClosed.mul), Finset.sum_mul]
  exact Finset.sum_eq_zero fun k _ => by rw [𝔓.op_mul (mem k) (hom k), mul_assoc]; exact mul_eq_zero_of_right _ (congrFun (z k) x)

def coef : Fᵐᵒᵖ →+* E := (RingEquiv.opOp E).symm.toRingHom.comp 𝔓.real.coef.op

def consts (e : Site ↪ Site) : Rᵐᵒᵖ →+* E := 𝔓.coef.comp (RingHom.op ((γ.const : R →+* F).comp (RamanujanBound.copyAlong (R := R) e)))

theorem consts_lie (e : Site ↪ Site) (t) : Lies (𝔓.owner ⁻¹' .range e) (𝔓.consts e t) := 𝔓.coef_lie (γ.const.toOpHom.lies_iff.2 (RamanujanBound.lies_copyAlong e t.unop))

variable (Y M) [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [Module E M] [SMulCommClass E (𝒪 E)ᵐᵒᵖ M] [AddCommGroup G]

structure Space where
  form : Y.tame τ →+* Module.End (𝒪 E)ᵐᵒᵖ M
  comm (f x m) : form f (𝔓.coef x • m) = 𝔓.coef x • form f m
  varpi {t : ℝ} (h m) : 0 ≤ t → form ⟨varpi A τ t, h⟩ m = op (𝔓.π t) • m
  faithful (m) : (∀ j, form ⟨_, ((Y.frame τ).mem j).1⟩ m = 0) → m = 0

def tensorScalarPowerAction : Y.ScalarPowerAction R E τ ((Y.frame τ).tensor R) where
  ring := Algebra.TensorProduct.includeLeftRingHom.comp (Germ.coeRingHom _)
  congr e := congrArg (· ⊗ₜ[ℤ] (1 : R)) (Germ.coe_eq.2 e)
  mem' h m := Graded.tmul_mem (h.mem m) 1
  comm f z := z.inductionOn (motive := (Commute ((f : Single A τ) ⊗ₜ 1))) (fun _ t => (Commute.all ..).tmul (.one_left t)) fun _ _ => .add_right
  cone := rfl
  unit := rfl
  form j := ⟨_, (Y.isAxes_seq τ).small j, rfl⟩
  π := 𝔓.π
  within l := by simpa [π, l] using 𝔓.within _
  room := (Y.frame τ).room _ _ GaussianVarieties.Marked.commute_halves
  copy := by simp [Graded.Axes.room]
  regular := (Y.regular_frame τ).tensor
  dvd := dvd.out

variable {Y M}

def space (P : Sample X Y τ) : 𝔓.Space (X → E) Y where
  form := (Module.toModuleEnd (𝒪 E)ᵐᵒᵖ (X → E) (S := X → E)).comp (𝔓.acts P)
  comm _ _ _ := funext fun _ => (𝔓.commute ..).left_comm _
  varpi {t} _ m l := funext fun x => .trans (congrArg (fun g => 𝔓.legs.op (diag g) * m x) (by simp [varpi, l])) (𝔓.commute_power (max t 0) _)
  faithful m z := by
    obtain ⟨κ, -, u, s, h⟩ := 𝔓.exists_faithful P (Y.cone.nsmul_mem Positive.unit (Fintype.card σ + 2))
    refine h m fun k => ?_
    obtain ⟨g, i, e⟩ := (multiple_seq le_rfl (s k)).mem (nsmul_mem unit_mem _) fun _ => unit_mem
    have : 𝔓.acts P (∑ j, ⟨_, (i j).1⟩ * ⟨_, ((Y.frame τ).mem j).1⟩) * m = 0 := by
      simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]; exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (z j)
    exact .trans (congrArg (𝔓.act P · * m) (by simp [← e, mul_comm (g _)])) this

@[simp] theorem space_form (f w) : (𝔓.space P).form f w = 𝔓.act P f * w := rfl

namespace Space
variable {𝔓} (S : 𝔓.Space M Y)

def pi (κ : Type) : 𝔓.Space (κ → M) Y :=
  ⟨⟨⟨⟨fun f => (S.form f).compLeft κ, by ext; simp⟩, fun _ _ => by ext; simp⟩, by ext; simp, fun _ _ => by ext; simp⟩, fun _ _ _ => funext fun _ => S.comm ..,
    fun _ _ l => funext fun _ => S.varpi _ _ l, fun _ z => funext fun k => S.faithful _ fun j => congrFun (z j) k⟩

@[simp] theorem pi_form {κ} (f m k) : (S.pi κ).form f m k = S.form f (m k) := rfl

@[simp] theorem form_one (h m) : S.form ⟨1, h⟩ m = m := LinearMap.congr_fun S.form.map_one m

theorem commute (f g) : Commute (S.form f) (S.form g) := .map (.all ..) _

theorem form_sum {κ : Type} [Fintype κ] {a b : κ → Single A τ} {c : Y.tame τ} (e : ∑ k, a k * b k = c) (p : ∀ k, a k ∈ Y.tame τ) (q : ∀ k, b k ∈ Y.tame τ) (m) :
    S.form c m = ∑ k, S.form ⟨_, q k⟩ (S.form ⟨_, p k⟩ m) := by
  rw [show c = ∑ k, ⟨_, q k⟩ * ⟨_, p k⟩ from Subtype.ext (by simp [← e, mul_comm (b _)])]; simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply]

abbrev axis (j) := S.form ⟨_, ((Y.frame τ).mem j).1⟩

structure Stable (𝒜 : Graded G (Single A τ)) (L : G → Submodule (𝒪 E)ᵐᵒᵖ M) : Prop where
  tame {a f} : f ∈ 𝒜.deg a → f ∈ Y.tame τ
  mem {e f} (h : f ∈ 𝒜.deg e) : ⟨f, tame h⟩ ∈ (keeps L S.form).deg e

variable (𝔓) in
def _root_.Arakelov.Current.Infinite.Fixed (e : Site ↪ Site) (L : G → Submodule (𝒪 E)ᵐᵒᵖ M) : Prop := ∀ t a, ∀ m ∈ L a, 𝔓.consts e t • m ∈ L a

namespace Stable
variable {S} {𝒜 : Graded G (Single A τ)} {L : G → Submodule (𝒪 E)ᵐᵒᵖ M} {e : Site ↪ Site} (h : S.Stable 𝒜 L) (k : 𝔓.Fixed e L) {a b : G}

abbrev base : 𝒜.Mod (𝒪 E)ᵐᵒᵖ := .of (L ·) (fun a _ f m => (S.form ⟨f, h.tame m⟩).restrict fun _ i => by simpa using h.mem m a _ i) (fun _ _ m => Subtype.ext congr($S.form.map_one m))
  (fun _ _ _ _ p q m => Subtype.ext congr($(S.form.map_add ⟨_, h.tame p⟩ ⟨_, h.tame q⟩) m)) fun _ _ _ f g p q _ m =>
    Subtype.ext (congr($(S.form.map_mul ⟨_, h.tame q⟩ ⟨_, h.tame p⟩) m).symm.trans (congrArg (S.form · m.1) (mul_comm ..)))

theorem base_act (i : f ∈ 𝒜.deg (b - a)) (m) : (h.base.act a b f m).1 = S.form ⟨f, h.tame i⟩ m.1 := by simp [i]

def ops : h.base.Ops R where
  app a := ⟨⟨⟨fun t => (Module.toModuleEnd _ M (𝔓.consts e t)).restrict (k t a), by ext; simp⟩, fun _ _ => by ext; simp [mul_smul]⟩, by ext; simp, fun _ _ => by ext; simp [add_smul]⟩
  comm a b f t m := by
    by_cases i : f ∈ 𝒜.deg (b - a) <;> ext <;> simp [i]
    exact (S.comm ..).symm

abbrev mod := (h.ops k).mod

theorem mod_act (i : f ∈ 𝒜.deg (b - a)) (t m) : Subtype.val ((h.mod k).act a b (f ⊗ₜ t) m) = S.form ⟨f, h.tame i⟩ (𝔓.consts e (op t) • m.1) :=
  (congrArg _ ((h.ops k).act_tmul i t m)).trans (h.base_act i _)

variable {L : MetrisedLineBundle σ ι → Submodule (𝒪 E)ᵐᵒᵖ M} (h : S.Stable (Y.singles τ) L) (k : 𝔓.Fixed e L)

theorem koszulHomologySize_base (μ) : h.base.koszulDefect μ (Y.frame τ) D = koszulHomologySize μ S.axis L .unit D :=
  homology_eq μ (T := h.base) (L · |>.subtype) (fun _ => Subtype.val_injective) (by simp) fun _ _ j _ e => h.base_act ((Y.frame τ).maps j e) _

theorem koszulHomologySize_mod (μ) : (h.mod k).koszulDefect μ ((Y.frame τ).tensor R) D = koszulHomologySize μ S.axis L .unit D := ((h.ops k).koszulDefect_tensor ..).trans (h.koszulHomologySize_base μ)

theorem isLattice (i : ∀ a ∈ Y.bounded, Embeds E (L a)) : (𝔓.tensorScalarPowerAction Y).IsLattice (h.mod k) := ⟨fun a t l m => Subtype.ext <|
  (h.mod_act k (Graded.cast (((small_varpi t).mono (E := 0) (by simp [l])).mem)) 1 m).trans (by simpa using! S.varpi _ _ l), i⟩

theorem torsionFree (W) : Theta.TorsionFree ((Y.frame τ).tensor R) (h.mod k) W := fun _ _ m z => Subtype.ext <| S.faithful _ fun j => by
  simpa using (h.mod_act k ((Y.frame τ).maps j rfl) 1 m).symm.trans (congrArg Subtype.val (z j))

end Stable
end Space
end Infinite
end Arakelov.Current
