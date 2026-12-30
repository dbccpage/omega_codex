import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.GenericAtlasGradingVariables

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Transport Filter Topology Finset
open Cover.Model (Independent)
open Summit.Line (rational)

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

open Summit.Line Summit.Line.Rational in
theorem independent_lift {K F K' G α : Type} [OpField K] [OpField F] [OpField K'] [OpField G] [Consts K F] [Consts K' G] [Algebra ℚ K] [Algebra ℚ K'] (R : Rational K F ℚ)
    (R' : Rational K' G ℚ) (c : Change K F K' G) {u : α → G} (h : Independent c.hom u) :
    Independent (R.lift R' c).hom (emb G R'.G <| u ·) := fun ι _ e inj y m d => by
  have lim : R'.lim.comp (R.lift R' c).hom = (UltraPower.map late c.hom).comp R.lim := GaussianFoundations.Laurent.Generates.ext R.generates <| Sum.forall.2 ⟨by simp [limEmb₂], fun q => by
    simp only [Sum.elim_inr, OpHom.comp_apply, lift_x, lim_x, UltraPower.map_mk, Subsingleton.elim (rat K' G) (c.hom.toRingHom.comp (rat K F))]; rfl⟩
  choose w d using d
  choose r rep using fun a => UltraPower.mk_surjective late (R.lim a)
  choose s rep' using fun a => UltraPower.mk_surjective late (R'.lim a)
  replace lim a : UltraPower.mk late (c.hom <| r a ·) = R'.lim ((R.lift R' c).hom a) := by simpa [← rep] using (DFunLike.congr_fun lim a).symm
  let f b ω := ∑ a, u (e a) * c.hom (r (m a b) ω)
  have small b : Tendsto (f b - s y * s (w b)) late (𝓝 0) := (UltraPower.mk_eq_zero _).1 <| by
    rw [map_sub, map_mul, rep', rep', ← map_mul, ← d, ← Pads.sum_mk]; simp [lim, limEmb₂]
  rw [← Mx.rk_map (φ := R.lim) R.lim.rank_map]
  refine le_of_tendsto_of_tendsto' (f := fun ω => Mx.rk (Matrix.of fun a b => r (m a b) ω)) (g := fun ω => Fintype.card ι * (‖s y ω‖ + ∑ b, ‖f b ω - s y ω * s (w b) ω‖))
    (by simpa only [rep] using! tendsto_rk_mk late fun a b => r (m a b))
    (by simpa [rep'] using ((UltraPower.tendsto_rank late (s y)).add (tendsto_finsetSum univ fun b _ => (small b).norm)).const_mul (Fintype.card ι : ℝ)) fun ω => ?_
  obtain ⟨z, d, l⟩ := exists_dvd_all univ (Option.elim · (s y ω) fun b => f b ω - s y ω * s (w b) ω)
  exact (h inj z _ fun b => (dvd_sub_left ((d none (mem_univ _)).mul_right _)).1 (d (some b) (mem_univ _))).trans (mul_le_mul_of_nonneg_left (by simpa using l) (by simp))

variable (ι X X') in
structure Product where
  fst : P' → P
  υ : ι → P' → ℝ
  pair : P → (ι → ℝ) → P'
  hom : X.Hom X' (· ∘ fst)
  x : AddChar (ι → ℚ) X'.F
  old (n : ℕ) : X'.E n →+ X.E n
  weight (n : ℕ) (i : ι) : X'.E n →+ ℚ
  fst_pair (p v) : fst (pair p v) = p
  υ_pair (i p v) : υ i (pair p v) = v i
  convex {D : P' → ℝ} : IsConvex D → IsConvex (D ∘ (pair · 0))
  weak (p : P') : X'.weak p = X.weak (fst p) + ∑ i, |υ i p|
  val (n p φ) : X'.val n p φ = X.val n (fst p) (old n φ) + ∑ i, weight n i φ * υ i p
  new (n : ℕ) (w : ι → ℚ) : ∃ φ, old n φ = 0 ∧ ∀ i, weight n i φ = w i
  scalar (n φ) : (X'.chart n).x φ = x (weight n · φ) * hom.change.hom ((X.chart n).x (old n φ))
  base (n i) : (X'.chart n).base i = hom.change.hom '' (X.chart n).base i
  const : Function.Surjective hom.change.j
  fixed (g : 𝔖) (w) : g • x w = x w
  free : Independent hom.change.hom x
  onto {L M : Type} [OpField L] [OpField M] (φ : X'.F →ₒ L) (ψ : M →ₒ L) : (∀ w, φ (x w) ∈ Set.range ψ) → (∀ s, φ (hom.change.hom s) ∈ Set.range ψ) →
    ∀ a, φ a ∈ Set.range ψ

namespace Product
attribute [simp] fst_pair υ_pair

variable (X) in
def refl : Product Empty X X where
  fst := id
  υ := nofun
  pair p _ := p
  hom := .refl X
  x := 1
  old _ := .id _
  weight _ := nofun
  fst_pair _ _ := rfl
  υ_pair := nofun
  convex := id
  weak := by simp
  val := by simp
  new _ _ := ⟨0, rfl, nofun⟩
  scalar _ _ := (one_mul _).symm
  base _ _ := (Set.image_id _).symm
  const := Function.surjective_id
  fixed _ _ := smul_one _
  free ι _ e inj y c h := by
    have : Subsingleton ι := inj.subsingleton
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
    · simp [Subsingleton.elim c 0]
    let _ := uniqueOfSubsingleton i
    have k := Mx.rk_submatrix_le (.of fun _ _ : Unit => c default default) (fun _ : ι => ()) fun _ : ι => ()
    rw [Mx.rk_unit] at k
    refine le_trans (le_of_eq (congrArg _ (Matrix.ext fun _ _ => congrArg₂ c (Subsingleton.elim ..) (Subsingleton.elim ..)))) (k.trans ?_)
    simpa using! rank_le_of_dvd (h default)
  onto _ _ _ := id

variable (f : Product ι X X')

def line : Product (Option ι) X X'.line :=
  letI R := rational X'.k X'.F ℚ
  { fst p := f.fst p.1
    υ i p := i.elim p.2 (f.υ · p.1)
    pair p v := (f.pair p (v <| some ·), v none)
    hom := ⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, fun c => Summit.Line.isConvex_fst (f.hom.isPull.convex c)⟩, f.hom.change.trans X'.toLine.change,
      fun n => (X'.toLine.exp n).comp (f.hom.exp n), fun n => ⟨fun φ => (congrArg _ ((f.hom.maps n).x φ)).trans ((X'.toLine.maps n).x _),
        ((X'.slow n).tendsto_emb_image_sections.comp (f.hom.maps n).base).congr fun _ => Set.image_image (emb X'.F R.G) f.hom.change.hom _⟩,
      fun n φ => (X'.toLine.val n _).trans (congrArg (· ∘ Prod.fst) (f.hom.val n φ)), 1, one_pos, fun p => by
        simp only [Function.comp, Model.line_weak, f.weak, one_mul, add_assoc, le_add_iff_nonneg_right]; positivity⟩
    x := show AddChar _ R.G from ⟨fun w => R.x (w none) * emb X'.F R.G (f.x (w <| some ·)), by simp [← Pi.zero_def],
      fun a b => by simpa [← Pi.add_def, AddChar.map_add_eq_mul] using (R.commute ..).mul_mul_mul_comm ..⟩
    old n := (f.old n).comp (.fst _ ℚ)
    weight n i := i.elim (.snd (X'.E n) ℚ) fun i => (f.weight n i).comp (.fst _ ℚ)
    fst_pair _ _ := f.fst_pair ..
    υ_pair := by rintro (_ | _) <;> simp
    convex c := f.convex (Summit.Line.isConvex_middle c)
    weak p := by simp [f.weak]; ring
    val n p (φ : X'.E n × ℚ) := by
      rw [Fintype.sum_option]
      change X'.lineVal n p φ = X.val n (f.fst p.1) (f.old n φ.1) + (φ.2 * p.2 + ∑ i, f.weight n i φ.1 * f.υ i p.1)
      simp [f.val]; ring
    new n w := let ⟨φ, a, b⟩ := f.new n (w <| some ·); ⟨(φ, w none), a, Option.forall.2 ⟨rfl, b⟩⟩
    scalar n (φ : X'.E n × ℚ) := show R.x φ.2 * emb X'.F R.G ((X'.chart n).x φ.1) = _ by rw [f.scalar, map_mul, ← mul_assoc]; rfl
    base n i := (congrArg _ (f.base n i)).trans (Set.image_image ..)
    const := f.const
    fixed g w := show g • (R.x _ * emb X'.F R.G _) = _ by rw [smul_mul', R.fixed, ← map_smul, f.fixed]; rfl
    free _ _ e inj := independent_prod f.free R.independent (fun w _ => Apart.commute (.of_fixed (f.fixed · w))) R.commute
      (Equiv.piOptionEquivProd.injective.comp inj)
    onto φ ψ new old := R.mem_range φ ψ (fun q => Set.mem_of_eq_of_mem (congrArg φ (show R.x q = R.x q * emb X'.F R.G (f.x 0) by simp)) (new (·.elim q 0))) <|
      f.onto (φ.comp (emb X'.F R.G)) ψ (fun w => Set.mem_of_eq_of_mem (congrArg φ (show emb X'.F R.G (f.x w) = R.x 0 * emb X'.F R.G (f.x w) by simp)) (new (·.elim 0 w))) old }

def spare : Product ι X.line X'.line :=
  letI R := rational X'.k X'.F ℚ
  letI T := rational X.k X.F ℚ
  { fst := Prod.map f.fst id
    υ i p := f.υ i p.1
    pair p v := (f.pair p.1 v, p.2)
    hom := f.hom.line
    x := (emb X'.F R.G).toRingHom.toMonoidHom.compAddChar f.x
    old n := (f.old n).prodMap (.id ℚ)
    weight n i := (f.weight n i).comp (.fst _ ℚ)
    fst_pair := by simp
    υ_pair := by simp
    convex := Summit.Line.isConvex_map f.convex
    weak p := by simp [f.weak]; ring
    val n p (φ : X'.E n × ℚ) := by
      change X'.lineVal n p φ = X.lineVal n (f.fst p.1, p.2) (f.old n φ.1, φ.2) + ∑ i, f.weight n i φ.1 * f.υ i p.1
      simp [f.val]; ring
    new n w := let ⟨φ, a, b⟩ := f.new n w; ⟨(φ, 0), Prod.ext a rfl, b⟩
    scalar n (φ : X'.E n × ℚ) := show R.x φ.2 * emb X'.F R.G ((X'.chart n).x φ.1) =
        emb X'.F R.G (f.x (f.weight n · φ.1)) * (T.lift R f.hom.change).hom (T.x φ.2 * emb X.F T.G ((X.chart n).x (f.old n φ.1))) by
      simpa [f.scalar] using (R.commute ..).left_comm _
    base n i := show emb X'.F R.G '' (X'.chart n).base i = (T.lift R f.hom.change).hom '' (emb X.F T.G '' (X.chart n).base i) by simp [f.base, Set.image_image]
    const := show Function.Surjective (T.lift R f.hom.change).j by simpa using f.const
    fixed g w := (map_smul (emb X'.F R.G) g _).symm.trans (congrArg _ (f.fixed g w))
    free := independent_lift T R f.hom.change f.free
    onto φ ψ new old := R.mem_range φ ψ (fun q => Set.mem_of_eq_of_mem (congrArg φ (T.lift_x R f.hom.change q).symm) (old (T.x q))) <|
      f.onto (φ.comp (emb X'.F R.G)) ψ new fun s => Set.mem_of_eq_of_mem (congrArg φ (T.lift_hom_emb R f.hom.change s).symm) (old (emb X.F T.G s)) }

end Product
end FormsAsCovers.Summit.Far.Line
