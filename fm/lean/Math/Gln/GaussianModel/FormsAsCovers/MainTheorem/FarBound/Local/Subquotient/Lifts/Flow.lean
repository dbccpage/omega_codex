import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameArrows

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors IsConvex)
open Diagonal (secs)

variable {P K Ψ V : Type} [Divisors P] {d n : ℕ} (X : Summit.Model P d) [OpField K] [OpField Ψ] [Consts K Ψ] [Fintype V] (Λ : Degrees K Ψ) (t : ℝ)

structure Flow where
  φ : X.self.Fn →ₒ X.self.Fn
  back : Ψ →ₒ Ψ
  pos : 0 < t
  onto : Function.Surjective φ ∧ Function.Surjective back
  mem {D s} : φ s ∈ secs X (t • D) ↔ s ∈ secs X D
  scalar {D} : IsConvex D → ∃ x, X.self.all.IsChart (t • D) x ∧ ∀ i, ∃ y : Subring.center X.self.Ring, y.1 ∈ X.self.all.sec D ∧ φ (X.self.fn y) = X.self.fn (x i)
  const (a : K) : back (emb K Ψ a) = emb K Ψ a
  deg (c : ℕ) : ∃ e, Set.MapsTo back (Λ.sec c) (Λ.sec e)

theorem lies_hom {E F : Type} [OpField E] [OpField F] (f : E →ₒ F) {T x} (l : Lies T x) : Lies T (f x) := l.imp fun _ l => ⟨l.1, l.2.1, fun g m => by rw [← map_smul, l.2.2 g m]⟩

namespace Flow
variable {X Λ t} (f : Flow X Λ t) {Λ' : Degrees K Ψ} {H : (Summit.convex P).Convex} {deg deg' : V → Deg H} {g : Deg H}

theorem tame {L} (h : Λ.IsTame L) : Λ.IsTame (f.back '' L) := fun e l => (h e l).elim fun c h => (f.deg c).imp fun _ k R N _ _ _ G φ Z => by
  have eq L : times φ (f.back '' L) Z = times (φ.comp f.back.toRingHom) L Z := iSup_image
  exact eq L ▸ (h G _ Z).trans (mul_le_mul' le_rfl (G.mono_left ((eq _).ge.trans (biSup_mono k.image_subset))))

variable (F : Λ.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)) (eq : ∀ v, deg' v = t • deg v) (k : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d)

omit [Fintype V] in
include eq in
theorem mem_iff {v w s} : f.φ s ∈ sectionsOfDegree X H (deg' w - deg' v) ↔ s ∈ sectionsOfDegree X H (deg w - deg v) := by
  rw [← f.mem (s := s), eq, eq, Submodule.coe_sub, smul_sub]; rfl

abbrev frame : Λ'.Frame fun v w => sectionsOfDegree X H (deg w - deg v) where
  S := F.S
  ring := F.ring.map f.back.toRingHom
  isRing := ⟨F.isRing.countable, F.isRing.subset, fun _ ⟨_, m, e⟩ => e ▸ lies_hom f.back (F.isRing.lies m),
    fun γ _ ⟨x, m, e⟩ => ⟨_, F.isRing.copy γ m, e ▸ map_smul f.back _ x⟩, (f.tame F.isRing.tame).localise k⟩
  const a := ⟨_, F.const a, let ⟨γ, e⟩ := exists_move_eq TestsBoundedBy.even (emb K Ψ a); (congrArg _ e).trans ((map_smul f.back ..).trans (by rw [f.const]; exact e.symm))⟩
  act v w := .mk' (fun s => f.back (F.act v w (f.φ s))) (by simp)
  mem m := ⟨_, F.mem ((f.mem_iff eq).2 m), rfl⟩
  mul w s m := (map_mul f.back ..).symm.trans (congrArg f.back (by rw [F.mul _ _ ((f.mem_iff eq).2 m), map_mul f.φ]))
  orth _ _ _ _ n := (map_mul f.back ..).symm.trans (by rw [F.orth _ _ _ _ n, map_zero])
  sum_one := by simpa using congrArg f.back F.sum_one
  copy γ _ _ _ m := by simp only [AddMonoidHom.mk'_apply, map_smul, F.copy γ ((f.mem_iff eq).2 m)]

variable {F} in
theorem exists_ray (ρ : Ray n deg' (t • g) F) {x y : Fin (d + 1) → Subring.center X.self.Ring} (mem : ∀ i, (x i).1 ∈ X.self.all.sec g) (same : ∀ i, f.φ (X.self.fn (x i)) = X.self.fn (y i))
    (regular : ∀ {j : ℤ}, |j| < n → IsExactAt F (⟨_, Diagonal.PartialClassEmbedding.fn_central <| y ·⟩) (ρ.row (j - 1)) (ρ.row j) (ρ.row (j + 1))) :
    ∃ r : Ray n deg g (f.frame F eq k), r.row = ρ.row := by
  have cancel {v} {j : ℤ} (e : deg' v = j • t • g) : deg v = j • g := smul_right_injective _ f.pos.ne' ((eq v).symm.trans (e.trans (smul_comm ..)))
  have coef U T : f.φ (RamanujanBound.Koszul.coef (fun i => (⟨_, Diagonal.PartialClassEmbedding.fn_central (x i)⟩ : Subring.center X.self.Fn)) U T).1 =
      (RamanujanBound.Koszul.coef (fun i => (⟨_, Diagonal.PartialClassEmbedding.fn_central (y i)⟩ : Subring.center X.self.Fn)) U T).1 := by
    simp [RamanujanBound.Koszul.coef, apply_ite Subtype.val, apply_ite f.φ, same]
  refine ⟨{
    top := ρ.top, last := ρ.last, one := ρ.one, mul := ρ.mul, scalar := ρ.scalar, row := ρ.row, x, mem, high := cancel ρ.high, deg_row := (cancel <| ρ.deg_row ·)
    nonneg := fun p => nonneg_of_mul_nonneg_right (ρ.nonneg p) f.pos
    le := fun v _ m => (f.mem_iff eq).1 (ρ.le v ((f.mem_iff eq).2 m))
    left := fun m u => (ρ.left ((f.mem_iff eq).2 m) (u.map _)).imp' f.back fun _ e => by simpa using congrArg f.back e
    lies := fun v w s m => lies_hom f.back (ρ.lies ⟨f.φ s, Subring.mem_center_iff.2 (f.onto.1.forall.2 fun a => Commute.map (Subring.mem_center_iff.1 s.2 a) f.φ)⟩ ((f.mem_iff eq).2 m))
    exact := fun l => f.onto.2.comp_left.forall.2 fun c z => ?_ }, rfl⟩
  exact (regular l c fun U => f.back.injective (by simpa [coef] using z U)).imp' (f.back ∘ ·) fun b e U => by simpa [coef] using congrArg f.back (e U)

theorem mul_base {y ξ} (h : ∀ v w s, F.act v w (s * f.φ y) = F.act v w s * ξ) (v w s) : (f.frame F eq k).act v w (s * y) = (f.frame F eq k).act v w s * f.back ξ := by simp [h]

theorem centred_smul (v) : centred n (t • g) v = t • centred n g v := smul_comm ..

theorem exists_true_ray {P' I : Type} [Divisors P'] [Fintype I] {d'} {X' : Summit.Model P' d'} {B : Diagonal.Fibration X} {B' : Diagonal.Fibration X'} {ℓ : BaseLink B B'} {Z : B'.Seed}
    {S : B'.Square} [Grand.Variety.Serves K Ψ] {Λ₀ : Degrees K Ψ} {δ : Descent (ℓ.under (Z.pairing S)) Λ₀} (regular : Regular.IsRegular Z S ℓ.old) {D : I → P → ℝ} {O}
    {c : ∀ v, IsConvex (twists n D (t • g) v + O)}
    (b : (δ.lattices c).Basis) {Λ Λ'} (k : ∀ c, ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ Λ₀.sec c, s.1 * x ∈ Degrees.sec Λ d) (f : Flow X Λ t) (k')
    (convex : IsConvex g.1) (pos : 0 ≤ g.1) (high : ∀ i, ∃ A, IsConvex A ∧ 0 ≤ A ∧ D i + O = A + (d + 1) • t • g.1) :
    ∃ ρ : Ray n (centred n g) g (f.frame (Λ' := Λ') (rayFrame (D := D) (localFrame b.frame k)) centred_smul k'), ∀ j : ℤ, |j| ≤ n → (ρ.row j).1 = j + n := by
  have wide : IsConvex (t • g).1 := Divisors.smul_mem f.pos.le convex
  obtain ⟨ρ, val⟩ := Line.exists_true_ray regular b k wide (smul_nonneg f.pos.le pos) high
  obtain ⟨x, chart, each⟩ := f.scalar convex
  choose y mem same using each
  refine (f.exists_ray centred_smul k' ρ mem same fun {j} l => ?_).elim fun r (e : r.row = ρ.row) => ⟨r, e ▸ val⟩
  have next {i j : ℤ} (a : |i| ≤ n) (b : |j| ≤ n) (e : j - i = 1) : centred n (t • g) (ρ.row j) - centred n (t • g) (ρ.row i) = t • g := by
    rw [ρ.deg_row a, ρ.deg_row b, ← sub_smul, e, one_smul]
  have u := next (i := j - 1) (by clear * - l; grind) l.le (by simp)
  have v := next (j := j + 1) l.le (by clear * - l; grind) (by simp)
  refine exact_sum _ _ (fun v => Diagonal.one_mem_secs_of_nonneg (sub_self (centred n (t • g) v).1).ge) (fun U T => ?_) fun i => (high i).elim fun A ⟨a, p, e⟩ =>
    isExactAt_frame (A := A + (ρ.row j).1 • (t • g).1) regular b chart ρ.nonneg (Divisors.add_mem a (nsmul_mem (S := (Summit.convex P).Convex) wide _))
      (add_nonneg p (nsmul_nonneg ρ.nonneg _)) (by rw [twists, add_right_comm, e, add_right_comm])
      (eq_add_of_sub_eq' (by rw [twists_sub, u]; rfl)) (eq_add_of_sub_eq' (by rw [twists_sub, v]; rfl))
  rw [v, RamanujanBound.Koszul.coef, AddSubmonoidClass.coe_finsetSum]
  exact sum_mem fun i _ => by split; exacts [zsmul_mem (Set.mem_of_eq_of_mem (same i).symm (f.mem.2 (Diagonal.PartialClassEmbedding.fn_mem (mem i))) : _ ∈ sectionsOfDegree X H (t • g)) _, zero_mem _]

end Flow
end FormsAsCovers.Summit.Far.Subquotient₃
