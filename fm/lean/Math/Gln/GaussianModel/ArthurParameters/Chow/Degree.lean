import Gln.GaussianModel.ArthurParameters.Chow.DirectImage
import Gln.GaussianModel.Ramanujan.Cycles.Product.SheafPullback
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ExternalProduct

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open Divisor
variable {k : Type} [Field k] [IsAlgClosed k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {S : Set X.Point} {x : X.Point} {V : X.Mod}
  {z z' : Cycle X} (l : List X.G) (f : Map Y X) [f.Linear]

def number : Cycle X →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun y => if l.length = y.dim then y.number l else 0

theorem number_single (x : X.Point) : number l (.single x 1) = if l.length = x.dim then (x.number l : ℂ) else 0 := by simp [number]

theorem isAdditive_fwdDiff (S : Set X.Point) (g) : IsAdditive S fun V : X.Mod => l.foldr fwdDiff V.euler g := by
  induction l generalizing g with
  | nil => exact isAdditive_euler S g
  | cons h l ih => exact (ih _).sub (ih _)

theorem fwdDiff_twist (V : X.Mod) (g h) : l.foldr fwdDiff (V.twist h).euler g = l.foldr fwdDiff V.euler (g + h) := by
  induction l generalizing g <;> simp [fwdDiff, add_right_comm, *]

theorem number_cycle (o : V.IsCoherentSupportedIn (upTo l.length)) : number l (cycle X l.length V) = (l.foldr fwdDiff V.euler 0 : ℤ) := .symm <|
  additive_eq_cycle ((isAdditive_fwdDiff l _ 0).map (Int.castAddHom ℂ)) isUpperSet_upTo le_rfl _ (fun x _ e => by simp [number_single, e, Point.number])
    (fun x _ lt => by simp [x.over.on.1.fwdDiff_euler l fun y m => (Point.dim_anti (x.over.on.2 m)).trans_lt lt]) o

theorem number_eq_zero (o : z ∈ on {x | l.length ≠ x.dim}) : number l z = 0 := on_eq _ 0 o fun x m => (number_single l x).trans (ite_eq_right_iff.2 (absurd · m))

theorem number_div {s : X.Form} (n : s.val ∉ x.ideal) : number l (div x s) = number (s.deg :: l) (.single x 1) := by
  rw [number_single]
  split_ifs with e
  · have := (isAdditive_fwdDiff l _ 0).ext (x.over.on.twist s.deg) (isExt_coker (x.sheaf.mul s) (smul_injective n))
    rw [div_eq_cycle e.symm, number_cycle l ((coker_on_Ioi x.over.on n).mono (Ioi_subset e.ge))]
    rw [fwdDiff_twist] at this
    exact congrArg _ (eq_sub_of_add_eq' this.symm)
  · exact number_eq_zero l (on_mono (div_on n) fun y h q => e (by simp [Point.dim_covBy h.1, q]))

theorem number_rat (r : z ≡ z' [SMOD rat S]) : number l z = number l z' :=
  SModEq.bot.1 (map_rat _ r fun _ _ _ _ a b e => by rw [number_div l a, number_div l b, e])

theorem number_meet (g) (z : Cycle X) : number l ((zero g).meet z) = number (g :: l) z := on_eq (number l ∘ₗ (zero g).meet) _ (on_univ z) fun x _ => by
  obtain ⟨r, p, h, e⟩ := exists_meet (D := zero g) (x := x) trivial
  simp only [LinearMap.comp_apply, e, map_sub, number_div l h.num, number_div l h.den, number_single, List.length_cons]
  split_ifs with e
  · have := x.over.on.1.fwdDiff_euler_const (g :: l) (fun y m => (Point.dim_anti (x.over.on.2 m)).trans e.ge) 0 p.deg
    simp only [Point.number, this]
    simp [fwdDiff, h.deg]
  · simp

variable (X) in
def operator : X.G →+ Module.End ℂ (Cycle X ⧸ rat (X := X) univ) := .mk' (fun g => Submodule.mapQ _ _ (zero g).meet fun z m => by
    simpa [SModEq.zero] using meet_rat (D := zero g) isUpperSet_univ le_rfl (SModEq.zero.2 m)) fun g h => by
  ext x
  have := meet_prod (S := univ) (x := x) (D := zero (g + h)) (E := ![zero g, zero h]) trivial (by simp) (by simp) one_ne_zero (absurd trivial)
  simpa [SModEq] using this

variable (X) in
def operators : Subalgebra ℂ (Module.End ℂ (Cycle X ⧸ rat (X := X) univ)) := Algebra.adjoin ℂ (range (operator X))

instance : CommRing (operators X) where
  mul_comm a b := Subtype.ext <| Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.2 <| forall_mem_range.2 fun g => .symm <|
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 <| forall_mem_range.2 fun h => LinearMap.ext <| (Submodule.mkQ_surjective _).forall.2 fun z =>
      (meet_comm (D := zero h) (E := zero g) isUpperSet_univ le_rfl le_rfl (on_univ z)).mono (rat_mono (subset_univ _))

variable (X) in
def act : Sym X.G →ₐ[ℂ] Module.End ℂ (Cycle X ⧸ rat (X := X) univ) :=
  (operators X).val.comp (Sym.lift ((operator X).codRestrict (operators X) fun g => Algebra.subset_adjoin ⟨g, rfl⟩))

@[irreducible] def degree : Cycle Y →ₗ[ℂ] Sym Y.G →ₗ[ℂ] ℂ :=
  ((act Y).toLinearMap.flip ∘ₗ Submodule.mkQ _).compr₂ (Submodule.liftQ _ (number []) fun _ m => by simpa using number_rat [] (SModEq.zero.2 m))

theorem degree_rat (r : z ≡ z' [SMOD rat S]) : degree z = degree z' := LinearMap.ext fun P => by
  simp [degree, SModEq.def.1 (r.mono (rat_mono (subset_univ _)))]

theorem degree_one (z : Cycle X) : degree z 1 = number [] z := by simp [degree]

theorem degree_meet (g : X.G) (z P) : degree ((zero g).meet z) P = degree z (c₁ g * P) := by
  have : act X (c₁ g) = operator X g := by simp [act]
  simp [degree, mul_comm _ P, this, operator]

theorem degree_prod (z : Cycle X) : degree z (l.map c₁).prod = number l z := by
  induction l generalizing z <;> simp [degree_one, ← degree_meet, number_meet, *]

theorem degree_single (y : Y.Point) (l : List Y.G) : degree (.single y 1) (l.map c₁).prod = if l.length = y.dim then y.number l else 0 := by
  simp [degree_prod, number_single]

theorem Sym.linear_ext {G M : Type} [AddCommGroup G] [AddCommGroup M] [Module ℂ M] {φ ψ : Sym G →ₗ[ℂ] M}
    (h : ∀ l : List G, φ (l.map c₁).prod = ψ (l.map c₁).prod) : φ = ψ := LinearMap.ext fun P => by
  suffices ∀ l : List G, φ (P * (l.map c₁).prod) = ψ (P * (l.map c₁).prod) by simpa using this []
  induction P using Sym.induction with
  | mul g P ih => exact fun l => by simpa [mul_comm _ P, mul_assoc] using ih (g :: l)
  | _ => simp [add_mul, *]

theorem degree_direct (z : Cycle Y) (P) : degree (direct f z) P = degree z (Sym.map f.deg P) := by
  induction P using Sym.induction generalizing z with
  | mul g P ih =>
    rw [map_mul (Sym.map _), Sym.map_c₁, ← degree_meet, ← degree_meet, ← ih]
    exact congr($(degree_rat (direct_meet f (D := zero g) (T := univ) (mapsTo_univ _ _) (fun _ _ _ => trivial) (on_univ z))) P).symm
  | one =>
    rw [map_one (Sym.map _), degree_one, degree_one]
    refine on_eq (number [] ∘ₗ direct f) _ (on_univ z) fun y _ => ?_
    have o := sheaf_on (x := y) isUpperSet_upTo (le_refl y.dim)
    have p := push_H_on f o (mapsTo_upTo f) 0
    rw [LinearMap.comp_apply, direct_eq, number_single]
    split_ifs with e
    · rw [← e] at o p ⊢
      refine (number_cycle [] p).trans ?_
      simpa [Point.number] using (o.1.euler_push f (r := 1) (fun i l => Mod.H_eq_zero_of_dim fun x m => (o.2 m).trans_lt l) 0).symm
    · exact number_eq_zero [] (on_mono (cycle_on p) fun _ m q => e (q.trans m.2))
  | _ => simp [*]

theorem eq_of_degree (a : z ∈ on {x}) (b : z' ∈ on {x}) (e : ∀ P, degree z P = degree z' P) : z = z' := by
  simp only [on, Finsupp.supported_eq_span_single, image_singleton, Submodule.mem_span_singleton] at a b
  obtain ⟨⟨c, rfl⟩, ⟨d, rfl⟩, h, amp⟩ := And.intro a (And.intro b X.exists_ample)
  have pos := x.number_pos (l := .replicate x.dim h) (by simp) (by simp [amp])
  have := e ((List.replicate x.dim h).map c₁).prod
  simp only [map_smul, LinearMap.smul_apply, degree_single] at this
  rw [show c = d by simpa [pos.ne'] using this]

theorem direct_comp (g : Map W Y) [g.Linear] (z) : direct (f.comp g) z = direct f (direct g z) := on_eq _ (direct f ∘ₗ direct g) (on_univ z) fun w _ =>
  have o := single_on (mem_singleton w) 1
  eq_of_degree (x := f.pt (g.pt w)) (direct_on _ (by simp) o) (direct_on f (S := {g.pt w}) (by simp) (direct_on g (by simp) o)) fun P => by
    simp [degree_direct, Sym.map_map]

theorem direct_id (z) : direct (.id X) z = z := on_eq _ .id (on_univ z) fun x _ =>
  have o := single_on (mem_singleton x) 1
  eq_of_degree (direct_on _ (by simp) o) o (by simp [degree_direct])

def box : Cycle X →ₗ[ℂ] Cycle Y →ₗ[ℂ] Cycle (X.prod Y) := Finsupp.linearCombination ℂ fun x => Finsupp.lmapDomain ℂ ℂ x.prod

theorem box_single (x : X.Point) (y : Y.Point) : box (.single x 1) (.single y 1) = .single (x.prod y) 1 := by simp [box]

theorem box_on {S : Set Y.Point} {T : Set X.Point} {z a} (o : a ∈ on T) (o' : z ∈ on S) : box a z ∈ on ((X.fst Y).pt ⁻¹' T ∩ (X.snd Y).pt ⁻¹' S) :=
  on_mem (box.flip z) o fun x m => on_mem (box _) o' fun y n => box_single x y ▸ single_on (by simp [m, n]) 1

theorem degree_box (a : Cycle X) (z : Cycle Y) (P Q) : degree (box a z) (Sym.map (X.fst Y).deg P * Sym.map (X.snd Y).deg Q) = degree a P * degree z Q := by
  refine on_induction (on_univ a) (by simp) (by simp +contextual [add_mul]) (by simp +contextual [mul_assoc]) fun x _ => ?_
  refine on_induction (on_univ z) (by simp) (by simp +contextual [mul_add]) (by simp +contextual [mul_left_comm]) fun y _ => ?_
  rw [box_single]
  let B := ((LinearMap.mul ℂ _).compl₁₂ (Sym.map (X.fst Y).deg).toLinearMap (Sym.map (X.snd Y).deg).toLinearMap).compr₂ (degree (.single (x.prod y) 1))
  suffices B = (LinearMap.mul ℂ ℂ).compl₁₂ (degree (.single x 1)) (degree (.single y 1)) from congr($this P Q)
  refine Sym.linear_ext fun l => Sym.linear_ext fun m => ?_
  let n := l.map (X.fst Y).deg ++ m.map (X.snd Y).deg
  have key (g : X.G × Y.G) : n.foldr fwdDiff (x.prod y).sheaf.euler g = l.foldr fwdDiff x.sheaf.euler g.1 * m.foldr fwdDiff y.sheaf.euler g.2 := by
    induction l generalizing g with
    | cons h l ih => exact (congrArg₂ (· - ·) (ih (g + (h, 0))) (ih g)).trans (by simp [fwdDiff, sub_mul])
    | nil => induction m generalizing g with
      | cons h l ih => exact (congrArg₂ (· - ·) (ih (g + (0, h))) (ih g)).trans (by simp [fwdDiff, mul_sub])
      | nil =>
        obtain ⟨u, b⟩ := Gysin.exists_box_quot x.ideal y.ideal (x.prod y).ideal rfl
        exact (congrFun (Mod.euler_congr u (.of_bijective b)) g).trans
          ((x.sheaf.isBox y.sheaf).euler (fun _ => x.over.on.1.finite_H ..) fun _ => y.over.on.1.finite_H ..)
  have zero {X : Variety k} [X.Projective] (x : X.Point) (l : List X.G) (lt : x.dim < l.length) : x.number l = 0 :=
    congrFun (x.over.on.1.fwdDiff_euler l fun y m => (Point.dim_anti (x.over.on.2 m)).trans_lt lt) 0
  trans degree (.single (x.prod y) 1) (n.map c₁).prod
  · simp [B, n, map_list_prod, Function.comp_def]
  change _ = degree _ _ * degree _ _
  simp only [degree_single, show (x.prod y).number n = x.number l * y.number m from key 0, show n.length = l.length + m.length by simp [n], Point.dim_prod]
  have := zero x l; have := zero y m
  norm_cast; grind

end ArthurParameters.Chow
