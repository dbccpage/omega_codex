import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Filter Topology Summit.Line
open FormsAsCovers.Near.Line (Gen pairVal)

def Ends (P : Type) (e : Prop) : Type := (P × ℝ) ⊕ {υ : ℝ // υ ≠ 0 ∧ e}

namespace Ends
variable {P : Type} {e : Prop} {u v : Ends P e → ℝ}

@[match_pattern] abbrev old (x : P × ℝ) : Ends P e := .inl x
@[match_pattern] abbrev far (υ : {υ : ℝ // υ ≠ 0 ∧ e}) : Ends P e := .inr υ

def join (u : P × ℝ → ℝ) (s : ℝ → ℝ) : Ends P e → ℝ := Sum.elim u (s ·.1)

@[simp] theorem join_partialMap_apply (u s) (x : P × ℝ) : join (e := e) u s (old x) = u x := rfl
@[simp] theorem join_far (u : P × ℝ → ℝ) (s υ) : join (e := e) u s (far υ) = s υ := rfl

def Tends (u : Ends P e → ℝ) : Prop := ∀ p υ, Tendsto (fun t => t⁻¹ * u (old (p, t * υ.1))) atTop (𝓝 (u (far υ)))

theorem Tends.add (a : Tends u) (b : Tends v) : Tends (u + v) := fun p υ => ((a p υ).add (b p υ)).congr fun _ => (mul_add ..).symm

theorem Tends.smul (a : Tends u) (c : ℝ) : Tends (c • u) := fun p υ => ((a p υ).const_mul c).congr fun _ => mul_left_comm ..

theorem Tends.sup (a : Tends u) (b : Tends v) : Tends (u ⊔ v) := fun p υ =>
  ((a p υ).max (b p υ)).congr' ((eventually_ge_atTop 0).mono fun _ z => (mul_max_of_nonneg _ _ (inv_nonneg.2 z)).symm)

theorem Tends.abs_sub (a : Tends u) (b : Tends v) : Tends fun x => |u x - v x| := by
  convert (a.add (b.smul (-1))).sup (b.add (a.smul (-1))) using 1; ext; simp [abs_eq_max_neg, sub_eq_add_neg]

theorem tends_affine (w : P → ℝ) (c : ℝ) : Tends (join (e := e) (fun x => w x.1 + c * x.2) (c * ·)) := fun p υ => by
  refine (zero_add (c * υ.1) ▸ (zero_mul (w p) ▸ tendsto_inv_atTop_zero.mul_const (w p)).add_const (c * υ.1) : Tendsto _ _ (𝓝 (c * υ.1))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t z
  rw [join_partialMap_apply]; field_simp

theorem tends_norm (w : P → ℝ) : Tends (join (e := e) (fun x => w x.1 + |x.2|) (|·|)) := by
  refine (congrArg Tends (funext fun x => ?_)).mp ((tends_affine w 1).sup (tends_affine w (-1)))
  change max _ _ = _
  obtain _ | _ := x <;> simp [join, abs_eq_max_neg, add_max]

variable [Divisors P]

theorem Tends.le (a : Tends u) (b : Tends v) (l : ∀ x, u (old x) ≤ v (old x)) : ∀ x, u x ≤ v x
  | old x => l x
  | far υ => le_of_tendsto_of_tendsto (a (Divisors.nonempty P).some υ) (b _ υ) ((eventually_ge_atTop 0).mono fun _ z => mul_le_mul_of_nonneg_left (l _) (inv_nonneg.2 z))

theorem Tends.ext (a : Tends u) (b : Tends v) (k : u ∘ old = v ∘ old) : u = v := le_antisymm (a.le b k.le) (b.le a k.ge)

omit [Divisors P] in
theorem Tends.of_limit {w : Ends P e → ℝ} (k : Tends w) (h : ∀ ε > 0, ∃ v, Tends v ∧ ∀ x, |u x - v x| ≤ ε * w x) : Tends u := fun p υ => Metric.tendsto_nhds.2 fun δ z => by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt z (2 * w (far υ) + 2)
  obtain ⟨v, a, l⟩ := h ε e
  filter_upwards [(a p υ).eventually (eventually_abs_sub_lt _ e), (k p υ).eventually_le_const (lt_add_one _), eventually_gt_atTop 0] with t x y o
  have : |t⁻¹ * u (old (p, t * υ.1)) - t⁻¹ * v (old (p, t * υ.1))| ≤ ε * (w (far υ) + 1) := by
    grw [← mul_sub, abs_mul, l, abs_of_pos (inv_pos.2 o), mul_left_comm, y]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [abs_le.1 this, abs_le.1 (l (far υ)), abs_lt.1 x]

instance : Divisors (Ends P e) where
  majorant := join majorant (|·|)
  units := ⟨⟨⟨{u | u ∘ old ∈ units (P × ℝ) ∧ Tends u}, fun a b => ⟨add_mem a.1 b.1, a.2.add b.2⟩⟩, zero_mem _, fun _ _ => by simp⟩,
    fun c _ a => ⟨Submodule.smul_mem _ c a.1, a.2.smul c⟩⟩
  cone := {u | IsConvex (u ∘ old) ∧ Tends u}
  nonempty := (Divisors.nonempty (P × ℝ)).map old
  majorant_pos | old x => majorant_pos x | far υ => abs_pos.2 υ.2.1
  majorant_mem := ⟨Divisors.majorant_mem, tends_norm majorant⟩
  unit_mem := And.imp_left Divisors.unit_mem
  exists_le {u} h := (Divisors.exists_le h.1).imp fun M l => by
    simpa using! (h.2.abs_sub (h.2.smul 0)).le ((tends_norm majorant).smul M) (by simpa using! l)
  add_mem a b := ⟨Divisors.add_mem a.1 b.1, a.2.add b.2⟩
  smul_mem z a := ⟨Divisors.smul_mem z a.1, a.2.smul _⟩
  sup_mem a b := ⟨Divisors.sup_mem a.1 b.1, a.2.sup b.2⟩
  limit_mem h := ⟨Divisors.limit_mem fun ε z => let ⟨_, m, l⟩ := h ε z; ⟨_, m.1, (l <| old ·)⟩,
    (tends_norm majorant).of_limit fun ε z => (h ε z).imp fun _ => .imp_left And.right⟩

theorem isConvex_iff : IsConvex u ↔ IsConvex (u ∘ old) ∧ Tends u := .rfl

theorem isConvex_affine {w : P → ℝ} (h : IsConvex w) (c : ℝ) : IsConvex (join (e := e) (fun x => w x.1 + c * x.2) (c * ·)) := ⟨(Gen.old h).add (.unit c), tends_affine w c⟩

theorem isConvex_norm {w : P → ℝ} (h : IsConvex w) : IsConvex (join (e := e) (fun x => w x.1 + |x.2|) (|·|)) :=
  ⟨(congrArg Gen (by ext; simp [abs_eq_max_neg])).mp ((Gen.old h).add ((Gen.unit 1).sup (.unit (-1)))), tends_norm w⟩

theorem induction {p : (Ends P e → ℝ) → Prop} (affine : ∀ w c, IsConvex w → p (join (fun x => w x.1 + c * x.2) (c * ·))) (sup : ∀ u v, p u → p v → p (u ⊔ v))
    (limit : ∀ u, (∀ ε > 0, ∃ v, p v ∧ ∀ x, |u x - v x| ≤ ε * majorant x) → p u) (h : IsConvex u) : p u := limit _ fun ε z => by
  obtain ⟨ι, _, _, A, s, c, net⟩ := exists_net h.1 ε z
  have k := Finset.sup'_induction Finset.univ_nonempty (fun i => join (e := e) (fun x => A i x.1 + s i * x.2) (s i * ·)) (p := fun v => p v ∧ Tends v)
    (fun _ a _ b => ⟨sup _ _ a.1 b.1, a.2.sup b.2⟩) fun i _ => ⟨affine _ _ (c i), tends_affine (A i) (s i)⟩
  exact ⟨_, k.1, (h.2.abs_sub k.2).le ((tends_norm majorant).smul ε) fun x => by rw [abs_sub_comm, Finset.sup'_apply]; exact net.abs_le x⟩

end Ends

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {pull : (P → ℝ) → P' → ℝ} {e : Prop}

open Ends

def Model.endVal (X : Model P d) (n) : Ends P e → Val (X.E n × ℚ) := Sum.elim (X.lineVal n) (pairVal 0 ·.1)

theorem Model.endVal_eq (n φ) : (X.endVal n · φ) = join (e := e) (fun x => X.val n x.1 φ.1 + φ.2 * x.2) (φ.2 * ·) := funext fun | old _ => rfl | far _ => zero_add _

theorem Model.tends_endVal (n φ) : Ends.Tends (e := e) (X.endVal n · φ) := (congrArg Ends.Tends (X.endVal_eq n φ)).mpr (tends_affine (X.val n · φ.1) _)

variable (X e) in
def Model.ends : Model (Ends P e) (d + 1) := { X.line with
  val := X.endVal
  unit n φ := ⟨X.line.unit n φ, X.tends_endVal n φ⟩
  mono {m n} l := let ⟨f, h, k⟩ := X.line.mono l
    ⟨f, h, fun p => AddMonoidHom.ext fun φ => congrFun ((X.tends_endVal n (f φ)).ext (X.tends_endVal m φ) (funext fun x => DFunLike.congr_fun (k x) φ)) p⟩
  weak := join X.line.weak (|·|)
  le_weak | old x => X.line.le_weak x | far _ => le_rfl
  dense c ε z := (X.line.dense c.1 ε z).imp fun n => .imp fun Q ⟨q, l⟩ => ⟨q, Ends.Tends.le (.abs_sub (by
    obtain ⟨s, ne, rfl⟩ := q
    exact (congrArg Ends.Tends (funext (Finset.sup'_apply ne fun φ => (X.endVal n · φ)))).mp
      (Finset.sup'_induction ne _ (fun _ a _ => a.sup) fun φ _ => X.tends_endVal n φ)) c.2) ((tends_norm X.weak).smul ε) l⟩
  vol u := X.line.vol (u ∘ old)
  vol_eq := X.line.vol_eq
  vol_near c ε z := (X.line.vol_near c.1 ε z).imp fun _ => .imp_right fun h _ k l => h _ k.1 (l <| old ·) }

variable (X e) in
def Model.toEnds : X.Hom (X.ends e) fun u => join (u ·.1) 0 :=
  ⟨⟨fun | old x => .inl ⟨x.1, fun _ => rfl⟩ | far _ => .inr fun _ => rfl, fun c => by simpa using! isConvex_affine (e := e) c 0⟩, X.toLine.change, X.toLine.exp, X.toLine.maps,
    fun n φ => (X.endVal_eq n (φ, 0)).trans (by simp [Pi.zero_def]), 1, one_pos, fun
      | old x => (le_add_of_nonneg_right (abs_nonneg x.2)).trans (one_mul _).ge | far υ => (abs_nonneg υ.1).trans (one_mul _).ge⟩

variable (pull) in
def IsPartial : Prop := ∃ p, ∀ u, pull u p = 0

namespace IsPull

open Classical in
def place (_ : IsPull pull) (x : P' × ℝ) : Option (Ends P (IsPartial pull)) :=
  if k : ∃ q, ∀ u, pull u x.1 = u q then some (old (k.choose, x.2)) else if z : x.2 = 0 then none else some (far ⟨x.2, z, _, (‹IsPull pull›.apply x.1).resolve_left k⟩)

variable (h : IsPull pull)

def onEnds (u : Ends P (IsPartial pull) → ℝ) (x : P' × ℝ) : ℝ := (h.place x).elim 0 u

theorem onEnds_join (w : P → ℝ) {s : ℝ → ℝ} (zero : s 0 = 0) : h.onEnds (join (fun x => w x.1 + s x.2) s) = fun x => pull w x.1 + s x.2 := funext fun x => by
  unfold onEnds place; split_ifs with k z
  · rw [k.choose_spec]; rfl
  all_goals simp [(h.apply x.1).resolve_left k, *]

theorem onEnds_majorant : h.onEnds majorant = fun x => pull majorant x.1 + |x.2| := h.onEnds_join majorant abs_zero

theorem onEnds_sup (u v) : h.onEnds (u ⊔ v) = h.onEnds u ⊔ h.onEnds v := funext fun x => by rw [Pi.sup_apply]; unfold onEnds; cases h.place x <;> simp

include h in
theorem abs_sub_le {u v w : P → ℝ} {ε : ℝ} (l : ∀ q, |u q - v q| ≤ ε * w q) (p) : |pull u p - pull v p| ≤ ε * pull w p := by
  obtain ⟨_, k⟩ | k := h.apply p <;> simp [k, l]

theorem ends : IsPull h.onEnds := by
  refine ⟨fun x => ?_, Ends.induction (p := (IsConvex <| h.onEnds ·)) (fun w c k => ?_) (fun u v a b => ?_) fun u near => Divisors.limit_mem fun ε z => ?_⟩
  · unfold onEnds; cases h.place x
    exacts [.inr fun _ => rfl, .inl ⟨_, fun _ => rfl⟩]
  · rw [h.onEnds_join w (s := (c * ·)) (mul_zero c)]; exact (Gen.old (h.convex k)).add (.unit c)
  · rw [h.onEnds_sup]; exact Divisors.sup_mem a b
  obtain ⟨M, l⟩ := Divisors.exists_le (h.convex Divisors.majorant_mem)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt z (|M| + 1)
  obtain ⟨v, c, near⟩ := near δ p
  refine ⟨_, c, fun x => le_trans (b := δ * h.onEnds majorant x) (by unfold onEnds; cases h.place x <;> simp [near]) ?_⟩
  have := majorant_pos x; have := majorant_pos x.1
  grw [← small, mul_right_comm, mul_comm _ δ, onEnds_majorant]
  refine mul_le_mul_of_nonneg_left (show _ + _ ≤ _ * (majorant x.1 + |x.2|) from ?_) p.le
  grw [le_of_abs_le (l x.1)]; nlinarith [le_abs_self M, abs_nonneg M, abs_nonneg x.2]

theorem onEnds_onto (onto : ∀ q, ∃ p, ∀ u, pull u p = u q) : ∀ q, ∃ p, ∀ u, h.onEnds u p = u q
  | old (q, υ) => (onto q).elim fun p k => ⟨(p, υ), fun u => by
    have m : ∃ q, ∀ u, pull u p = u q := ⟨q, k⟩
    have : m.choose = q := by classical simpa using (m.choose_spec (if · = q then 1 else 0)).symm.trans (k _)
    simp only [onEnds, place, m, ↓reduceDIte, this, Option.elim]⟩
  | far ⟨υ, z, k⟩ => k.elim fun p zero => ⟨(p, υ), fun u => by
    have m : ¬∃ q, ∀ u, pull u p = u q := fun ⟨_, k⟩ => one_ne_zero ((k 1).symm.trans (zero _))
    simp only [onEnds, place, m, z, ↓reduceDIte, Option.elim]⟩

end IsPull

def Model.Hom.ends (f : X.Hom X' pull) : (X.ends (IsPartial pull)).Hom X'.line f.isPull.onEnds where
  isPull := f.isPull.ends
  change := (rational X.k X.F ℚ).lift (rational X'.k X'.F ℚ) f.change
  exp n := (f.exp n).prodMap (.id ℚ)
  maps n := show (X.slow n).chart.Maps (X'.slow n).chart (Rational.lift ..).hom ((f.exp n).prodMap (.id ℚ)) from
    ⟨by simp [monomial, (f.maps n).x], ((X'.slow n).tendsto_emb_image_sections.comp (f.maps n).base).congr (by simp [Set.image_image])⟩
  val n (φ : X.E n × ℚ) := .symm <| (congrArg _ (X.endVal_eq n φ)).trans <| (f.isPull.onEnds_join (X.val n · φ.1) (s := (φ.2 * ·)) (mul_zero _)).trans <|
    funext fun p => congrArg (· + φ.2 * p.2) (congrFun (f.val n φ.1) p.1).symm
  weak := let ⟨C, z, l⟩ := f.weak; ⟨C + 1, by positivity, fun p => (congrFun (f.isPull.onEnds_join X.weak abs_zero) p).trans_le <| by
    rw [Model.line_weak]; nlinarith [l p.1, X'.weak_pos p.1, abs_nonneg p.2]⟩

end FormsAsCovers.Summit
