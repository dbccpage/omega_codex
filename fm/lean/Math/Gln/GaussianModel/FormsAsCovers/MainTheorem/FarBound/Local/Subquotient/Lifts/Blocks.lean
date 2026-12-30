import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.CoordinateRelation

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open Finset FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open Words (Pair length)
open Lift (Frac)
open Submodule (map_le_iff_le_comap mem_sup_left mem_sup_right)

inductive Block (α : Type) | main | sub | rel (a : α) | top deriving DecidableEq, Fintype

variable {N A α : Type} [Fintype α] [DecidableEq α] {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup A] [Module 𝒱.R A] {U V Z : Submodule 𝒱.R N}

theorem length_via (V : Submodule 𝒱.R N) : length 𝒱 U Z ≤ length 𝒱 U V + length 𝒱 (U ⊓ V) Z :=
  ((length 𝒱).triangle U (U ⊓ V) Z).trans (add_le_add (length_on fun _ => And.intro) le_rfl)

theorem length_sup (Z : Submodule 𝒱.R N) : length 𝒱 (U ⊔ Z) (V ⊔ Z) ≤ length 𝒱 U V :=
  ((length 𝒱).sup_le_add ..).trans (add_le_of_le_of_nonpos ((length 𝒱).anti_right le_sup_left) ((length 𝒱).eq_zero le_sup_right).le)

def Block.send (j : Block α) (g : Module.End 𝒱.R N) : Module.End 𝒱.R (Block α → N) := .single 𝒱.R (fun _ => N) Block.top ∘ₗ g ∘ₗ .proj j

theorem Block.commute (j : Block α) {g a : Module.End 𝒱.R N} (c : Commute g a) : Commute (j.send g) (a.compLeft _) := LinearMap.ext fun v => funext fun i => by
  cases i <;> simp [send, show g (a (v j)) = a (g (v j)) from LinearMap.congr_fun c _]

variable (W : Pair (Block α → N) 𝒱) (D : Module.End 𝒱.R N) (B : α → Module.End 𝒱.R N)

def formula : Bool → Module.End 𝒱.R (Block α → N)
  | true => Block.main.send D
  | false => Block.sub.send D + ∑ a, (Block.rel a).send (B a)

theorem formula_apply (v) : formula D B false v = Pi.single .top (D (v .sub) + ∑ a, B a (v (.rel a))) :=
  .trans (by simp only [formula, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]; rfl) (LinearMap.single_apply 𝒱.R ..)

structure Localises (G G' : Block α → Submodule 𝒱.R N) (η : NNReal) : Prop where
  le : .pi .univ G ≤ W.hi
  fills : length 𝒱 W.hi (.pi .univ G ⊔ W.lo) ≤ η
  pure : length 𝒱 (.pi .univ G ⊓ W.lo) (.pi .univ G') ≤ η

variable {W} in
theorem Localises.image {G G' η g} (h : Localises W G G' η) (s : Sends W W g) {Z} (l : .pi .univ G ≤ Submodule.comap g Z) : length 𝒱 (W.hi.map g) (Z ⊔ W.lo) ≤ η :=
  ((length 𝒱).map_left ..).trans_le (((length 𝒱).anti_right (sup_le (l.trans (Submodule.comap_mono le_sup_left)) (s.lo.trans (Submodule.comap_mono le_sup_right)))).trans h.fills)

variable {P P' ι V K Φ : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} {h : Deg H'} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray n deg (k.mid h) F) (φ : Φ →+* Module.End 𝒱.R N)
  (𝒰 : Set (Lift.Chart (X'.self.all.rich H'))) (ξ : Frac (X'.self.all.rich H') → Submonoid.center Φ) (L : ℕ) (e : NNReal) (M : Sheet A X H 𝒱)
  (G G' : Block α → Submodule 𝒱.R N) (coord : ℕ → N →ₗ[𝒱.R] A)

structure Spells : Prop where
  sub : G .sub ≤ G .main
  top : G .main ≤ (G .top).comap D ∧ ∀ a, G (.rel a) ≤ (G .top).comap (B a)
  inside : ∀ j ∈ Icc 1 L, G .main ≤ (M.row (k.mid (j • h))).hi.comap (coord j) ∧ G .sub ≤ (M.row (k.mid (j • h))).lo.comap (coord j)
  acts {i j : ℕ} {s} : i ∈ Icc 1 L → j ∈ Icc 1 L → s ∈ sectionsOfDegree X H (k.mid (j • h) - k.mid (i • h)) → letI a := φ (F.act (ρ.row i) (ρ.row j) s)
    G .main ≤ (G .main).comap a ∧ G' .top ≤ (G' .top).comap a ∧ Commute D a ∧ (∀ g, Commute (B g) a) ∧ ∀ x, coord j (a x) = M.u s (coord i x)
  onto : ∀ j ∈ Icc 1 L, length 𝒱 (M.row (k.mid (j • h))).hi ((G .main).map (coord j) ⊔ (M.row (k.mid (j • h))).lo) ≤ e
  formula : ∀ j ∈ Icc 1 L, letI p := φ (F.act (ρ.row j) (ρ.row j) 1); letI R := ⨆ g, (G (.rel g)).map (p * B g); letI Z := (M.row (k.mid (j • h))).lo.comap (coord j)
    length 𝒱 (G .main ⊓ (R ⊔ G' .top).comap (p * D)) Z ≤ e ∧ length 𝒱 (G .main ⊓ Z) (R.comap (p * D) ⊔ G .sub) ≤ e

variable (k h) in
def Absorbs : Prop := ∀ q : Frac (X'.self.all.rich H'), q.1 ∈ 𝒰 → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧
  Commute D (φ (ξ q)) ∧ (∀ g, Commute (B g) (φ (ξ q))) ∧ ∃ (u : Module.End 𝒱.R N) (Y : Submodule 𝒱.R N),
    (∀ x, coord (d' + 1) (u x) = M.u (f.low H' q.1.u.x) (coord (d' + 1) x) ∧ coord (d' + 1) (u (φ (ξ q) x)) = M.u (f.low H' (q.1.s q.2).x) (coord (d' + 1) x)) ∧
    length 𝒱 ((G .main).map (u * φ (ξ q))) ((G .main).map u ⊔ Y) = 0 ∧ Y.comap u ≤ W.lo.comap (.single 𝒱.R (fun _ => N) Block.main) ∧
    Y ≤ (M.row (k.mid ((d' + 1) • h + q.1.u.g))).lo.comap (coord (d' + 1))

variable {W D B ρ φ 𝒰 ξ L e M G G' coord} {ψ : Φ →+* Module.End 𝒱.R (Block α → N)} {η : NNReal}

set_option maxHeartbeats 800000 in
theorem Spells.codes (c : Spells D B ρ φ L e M G G' coord) (w : Localises W G G' η) (fracs : Absorbs W D B k h φ 𝒰 ξ M G coord) (eq : ∀ x, ψ x = (φ x).compLeft _)
    (sends : ∀ b, Sends W W (Subquotient₃.formula D B b)) (keeps : ∀ q, Sends W W (ψ (ξ q))) (word : IsWord F ψ W) (le : L ≤ n)
    (fin : length 𝒱 (G .main) ⊥ ≠ ⊤) :
    Nonempty (Codes ρ ψ W 𝒰 ξ L (e + 2 * η) (W.hi.map (Subquotient₃.formula D B false)) (W.hi.map (Subquotient₃.formula D B true) ⊔ W.hi.map (Subquotient₃.formula D B false)) M) := by
  let ins := LinearMap.single 𝒱.R fun _ : Block α => N
  set I := W.hi.map (Subquotient₃.formula D B false)
  have den := sends true
  have single {j x} (m : x ∈ G j) : ins j x ∈ Submodule.pi .univ G := Submodule.le_comap_single_pi G m
  have one {j} (m : j ∈ Icc 1 L) := c.acts m m ((sub_self (k.mid _)).symm ▸ ρ.one)
  have stable {a : Module.End 𝒱.R N} (s : W.hi ≤ W.hi.comap (a.compLeft _)) (x : Commute D a) (y : ∀ g, Commute (B g) a) : I ≤ I.comap (a.compLeft _) :=
    map_le_iff_le_comap.2 fun v m => ⟨_, s m, congr($((Block.sub.commute x).add_left (.sum_left univ _ _ fun g _ => (Block.rel g).commute (y g))) v)⟩
  have more {x} (l : x ≤ (e : ENNReal)) : x ≤ ↑(e + 2 * η) := l.trans (ENNReal.coe_le_coe.2 le_self_add)
  refine ⟨(G .main).map (ins .main), Block.main.send D, fun j => coord j ∘ₗ .proj (φ := fun _ => N) (Block.main : Block α), ?_, ⟨sup_le le_sup_right (le_sup_of_le_left (Submodule.map_mono
    (map_le_iff_le_comap.2 fun _ m => w.le (single m)))), sup_le (map_le_iff_le_comap.2 den.hi) (map_le_iff_le_comap.2 (sends _).hi)⟩,
    fun j m => map_le_iff_le_comap.2 (c.inside j m).1, fun {i j s} a b m => ?_, fun {q} m => ?_, ?_, fun j m => more ?_, fun j m => ?_, fun j m => more ?_⟩
  · exact ne_top_of_le_ne_top fin (((length 𝒱).map_left ..).trans_le ((length 𝒱).anti_right bot_le))
  · obtain ⟨x, -, y, z, same⟩ := c.acts a b m
    have := (word.keeps (F.mem (ρ.act_mem (Ray.isAt ((mem_Icc.1 a).2.trans le)) (Ray.isAt ((mem_Icc.1 b).2.trans le)) m))).hi
    rw [eq] at this ⊢
    exact ⟨map_le_iff_le_comap.2 fun v m => ⟨_, x m, funext fun i => by cases i <;> simp [ins]⟩, stable this y z, Block.commute _ y, fun _ => same _⟩
  · obtain ⟨cen, x, y, u, Y, same, null, lo, dead⟩ := fracs q m
    refine ⟨cen, keeps q, eq _ ▸ stable (eq _ ▸ (keeps q).hi) x y, bot_unique (le_trans ?_ null.le)⟩
    simp only [(length 𝒱).map_left]
    refine (length 𝒱).anti_right fun v i => ?_
    obtain ⟨_, ⟨a, m, rfl⟩, b, i, sum⟩ := Submodule.mem_sup.1 i
    obtain rfl : b = u (φ (ξ q) v - a) := (eq_sub_of_add_eq' sum).trans (u.map_sub ..).symm
    refine Submodule.mem_sup.2 ⟨_, ⟨_, ⟨a, m, rfl⟩, rfl⟩, (_, _), ⟨den.lo (lo i), dead i⟩, Prod.ext (funext fun j => ?_) (by simp [ins, (same _).2, (same a).1])⟩
    cases j <;> simp [eq, ins, Block.send, Subquotient₃.formula, show D (φ (ξ q) v) = φ (ξ q) (D v) from LinearMap.congr_fun x v]
  · refine le_trans (b := (η : ENNReal)) ?_ (ENNReal.coe_le_coe.2 (le_add_left (le_mul_of_one_le_left' one_le_two)))
    grw [(length 𝒱).sup_le_add, (length 𝒱).eq_zero (X := I) (le_sup_of_le_right le_sup_left), add_zero, ← sup_assoc]
    exact w.image den fun v m => mem_sup_left ⟨_, ⟨_, m .main trivial, rfl⟩, rfl⟩
  · rw [← Submodule.map_comp]; exact c.onto j m
  · obtain ⟨main, top, comm, -⟩ := one m
    have idem x := congr(φ $(F.mul (u := ρ.row j) (v := ρ.row j) (ρ.row j) 1 ((sub_self (deg _)).symm ▸ ρ.one)) x)
    have last := (c.formula j m).1
    simp only [φ.map_mul, mul_one, Module.End.mul_apply] at idem
    rw [Submodule.map_inf_eq_map_inf_comap, (length 𝒱).map_left, eq, ← Submodule.comap_comp]
    generalize φ (F.act (ρ.row j) (ρ.row j) 1) = p at *
    let R := ((G .sub).map D ⊔ ⨆ g, (G (.rel g)).map (B g)).map (ins .top)
    have plain : R ≤ .pi .univ G := map_le_iff_le_comap.2 (le_trans (sup_le (map_le_iff_le_comap.2 (c.sub.trans c.top.1))
      (iSup_le fun g => map_le_iff_le_comap.2 (c.top.2 g))) fun _ => single)
    have first : length 𝒱 (I ⊔ W.lo) (R ⊔ W.lo) ≤ η := by
      rw [← sup_right_idem R]
      exact (length_sup _).trans (w.image (sends _) fun v m => ⟨_, Submodule.add_mem_sup ⟨_, m .sub trivial, rfl⟩
        (Submodule.sum_mem_iSup fun g => ⟨_, m (.rel g) trivial, rfl⟩), (formula_apply D B v).symm⟩)
    have second : length 𝒱 (.pi .univ G ⊓ (I ⊔ W.lo)) (.pi .univ G' ⊔ R) ≤ 2 * η := by
      grw [length_via (R ⊔ W.lo), (length 𝒱).mono_left inf_le_right, first, (length 𝒱).mono_left (inf_le_inf_right _ inf_le_left), sup_comm R, ← inf_sup_assoc_of_le _ plain, length_sup, w.pure]
      exact (two_mul _).ge
    rw [ENNReal.coe_add, add_comm]
    refine (length_via (.comap ((p.compLeft _ * Block.main.send D) ∘ₗ ins .main) (.pi .univ G' ⊔ R))).trans (add_le_add (le_trans ?_ (second.trans_eq (by simp))) (le_trans ?_ last))
    · rw [← (length 𝒱).map_left]
      exact (length 𝒱).mono_left (map_le_iff_le_comap.2 fun v i => 
        ⟨Set.mem_of_eq_of_mem (LinearMap.congr_fun ((Block.main : Block α).commute comm).symm (ins .main v)) (single (j := .top) (c.top.1 (main i.1))), i.2⟩)
    refine le_trans ?_ (length_sup (G .sub))
    rw [sup_eq_left.2 (c.inside j m).2, inf_sup_assoc_of_le _ c.sub]
    refine (length 𝒱).mono_left (inf_le_inf inf_le_left fun v i => ?_)
    have all : (⨆ g, (G (.rel g)).map (B g)).map p = ⨆ g, (G (.rel g)).map (p * B g) := by simp only [Submodule.map_iSup, ← Submodule.map_comp]; rfl
    obtain ⟨a, x, _, ⟨_, y, rfl⟩, sum⟩ := Submodule.mem_sup.1 i
    obtain ⟨_, ⟨z, m, rfl⟩, b, y', rfl⟩ := Submodule.mem_sup.1 y
    refine (Submodule.sub_mem_iff_left _ (mem_sup_right m)).1 (mem_sup_left (Submodule.mem_sup.2 ⟨_, all.le ⟨b, y', rfl⟩, _, top (x .top trivial), ?_⟩))
    have : p (a .top + (D z + b)) = p (D v) := congr(p ($sum .top)).trans (idem _)
    rw [map_sub, Module.End.mul_apply, ← this]; simp; abel
  rw [Submodule.map_inf_eq_map_inf_comap, (length 𝒱).map_left]
  refine ((length 𝒱).anti_right ?_).trans (c.formula j m).2
  have keep := stable (eq _ ▸ (word.keeps (F.mem (v := ρ.row j) (w := ρ.row j) ((sub_self (deg _)).symm ▸ ρ.one))).hi) (one m).2.2.1 (one m).2.2.2.1
  rw [eq]; generalize φ (F.act (ρ.row j) (ρ.row j) 1) = p at *
  have pass x : p.compLeft _ (ins .top x) = ins .top (p x) := funext fun i => by cases i <;> simp [ins]
  refine sup_le (fun v i => mem_sup_left (Set.mem_of_eq_of_mem (pass (D v)) ?_)) fun v i => mem_sup_left (keep ⟨_, w.le (single i), by simp [formula_apply, ins, Block.send]⟩)
  refine (show ⨆ g, (G (.rel g)).map (p * B g) ≤ I.comap (ins .top) from iSup_le fun g => map_le_iff_le_comap.2 fun x i => ?_) i
  change ins .top (p (B g x)) ∈ I
  rw [← pass]; exact keep ⟨_, w.le (single i), by rw [formula_apply, Fintype.sum_eq_single g fun a n => by simp [ins, n]]; simp [ins]⟩

end FormsAsCovers.Summit.Far.Subquotient₃
