import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.FrameRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.PolynomialsAndScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.Flow

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Pairing FormsAsCovers.Summit.Far.Line Finset
open GaussianFoundations.TestsBoundedBy (even odd)

variable {P P' K Ψ α : Type} [Divisors P] [Divisors P'] {d d' : ℕ} (X : Summit.Model P d) (X' : Summit.Model P' d') [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ]
  [Fintype α] [DecidableEq α]

abbrev OwnSymbol := Option (Fin 6 × Fin 6 × X.self.Fn)
abbrev Shared := Fin 6 × Fin 6 × (Index → X.self.Fn)
abbrev WildSymbols (α : Type) := Block α × (Index → X'.self.Fn) ⊕ X.k

variable {X X'} (list : Option α → Terms X X')

def termOf (k : Block α) (t : Fin 6) (L : Terms X X') : FreeRing (WildSymbols X X' α ⊕ OwnSymbol X ⊕ Shared X) :=
  (L.map fun p => .of (.inr (.inr (t, 2, p.1))) * .of (.inl (.inl (k, p.2)))).sum

def polyOf : Bool → FreeRing (WildSymbols X X' α ⊕ OwnSymbol X ⊕ Shared X)
  | true => termOf .main 0 (list none)
  | false => termOf .sub 0 (list none) + ∑ a, termOf (.rel a) 1 (list (some a))

def usedBy : Set (WildSymbols X X' α ⊕ OwnSymbol X ⊕ Shared X) := {g | ∀ e, g = .inr (.inr e) → ∃ t ≤ 1, ∃ o, ∃ p ∈ list o, (t, 2, p.1) = e}

theorem made_poly : Orders.Made (usedBy list) ((Orders.Formula.map ⊤ (polyOf list false)).comap (polyOf list true)) :=
  have mem k {t} (l : t ≤ 1) o : termOf k t (list o) ∈ Orders.polys (usedBy list) := list_sum_mem <| List.forall_mem_map.2 fun p m =>
    mul_mem (Subring.subset_closure ⟨_, fun _ e => ⟨t, l, o, p, m, by simpa using e⟩, rfl⟩) (Subring.subset_closure ⟨_, fun _ e => by simp at e, rfl⟩)
  .comap (.map .top (add_mem (mem _ (by decide) _) (sum_mem fun _ _ => mem _ le_rfl _))) (mem _ (by decide) _)

variable {S : Pairing X'} {ℓ : Link X X'} {Λ₀ : Degrees K Ψ} (δ : ℓ.Lowering S Λ₀) {H : (Summit.convex P).Convex} (n : ℕ) (g : Deg H) (U : P' → ℝ)

structure Script where
  j : Index
  q : S.Rule
  a : ℝ
  D : Fin 6 → P → ℝ
  convex (v : Fin 6 × Fin (4 * n + 1)) : IsConvex (twists n D g v + 0)
  b : (δ.lattices convex).Basis
  (Z Q : Set Site)
  countable : Q.Countable
  subset : Z ⊆ .range odd ∧ Q ⊆ .range odd \ Z
  eq : q.den = (list none).value ℓ S j ∧ q.B = .range fun a => (list (some a)).value ℓ S j
  mem (o : Option α) : ∀ p ∈ list o, p.1 j ∈ sectionsOnSites X (.range odd) (a • majorant) ∧ p.2 j ∈ sectionsOnSites X' Q (a • U)
  gap : ∀ t ≤ 1, a • majorant ≤ D 2 - D t

def mapsInto {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (U V : Submodule R N) : AddSubmonoid (Module.End R N) :=
  ⟨⟨{f | U ≤ V.comap f}, fun a b _ m => V.add_mem (a m) (b m)⟩, fun _ _ => V.zero_mem⟩

theorem commute_ev {s : X.self.Fn} (l : Lies (.range odd) s) (t : X.self.Fn) : Commute s (ev t) :=
  (l.apart (lies_move even (Nominal.lies t)) (Set.disjoint_left.2 fun _ ⟨_, a⟩ ⟨_, _, b⟩ => TestsBoundedBy.even_ne_odd _ _ (b.trans a.symm))).commute

namespace Script
variable {list δ n g U} (s : Script list δ n g U) {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} (𝓢 : S.Scene c) {u v : Fin 6} {x : X.self.Fn}

abbrev rel (o : Option α) : S.E := (list o).value ℓ S s.j

def lists (f : S.E) := (list (s.rel.invFun f)).at s.j

theorem total_lists (o) : total S ((s.lists (s.rel o)).map (Prod.map ℓ.fn id)) = s.rel o := Function.invFun_eq (f := s.rel) ⟨o, rfl⟩

theorem mem_cross (m : x ∈ secs X (s.D v - s.D u)) (r) : x ∈ secs X (twists n s.D g (v, r) - twists n s.D g (u, r)) := by rwa [add_sub_add_right_eq_sub]

theorem mem_at (l : u ≤ 1) (o r) : ∀ p ∈ (list o).at s.j, p.1 ∈ secs X (twists n s.D g (2, r) - twists n s.D g (u, r)) :=
  List.forall_mem_map.2 fun p m => s.mem_cross (sections_mono₂ (s.gap u l) (s.mem o p m).1.1) r

open Classical in
def cross (Y : Set Site) (u v : Fin 6) (x : X.self.Fn) : s.b.frame.ring :=
  if m : x ∈ sectionsOnSites X Y (s.D v - s.D u) then ⟨∑ r, s.b.act (u, r) (v, r) x, sum_mem fun r _ => s.b.frame.mem (s.mem_cross m.1 r)⟩ else 0

def letter : OwnSymbol X ⊕ Shared X → s.b.frame.ring
  | .inl none => 1
  | .inl (some (u, v, x)) => s.cross s.Z u v x
  | .inr (u, v, x) => s.cross (.range odd) u v (x s.j)

theorem commute_letter {i j t} (m : ev t ∈ sectionsOfDegree X H (centred n g j - centred n g i)) (e) : Commute (s.letter e).1 (∑ k, s.b.act (k, i) (k, j) (ev t)) := by
  have key {Y} (sub : Y ⊆ .range odd) u v x : Commute (s.cross Y u v x).1 (∑ k, s.b.act (k, i) (k, j) (ev t)) := by
    unfold cross; split_ifs with h; swap; · exact .zero_left _
    have mem k : ev t ∈ secs X (twists n s.D g (k, j) - twists n s.D g (k, i)) := by rwa [twists_sub]
    have mul {u v} (v' w t) {x} (m : x ∈ secs X (twists n s.D g v - twists n s.D g u)) : s.b.act v' w t * s.b.act u v x = if v' = v then s.b.act u w (t * x) else 0 := by
      split_ifs with e; exacts [by rw [e]; exact s.b.frame.mul w t m, s.b.frame.orth _ _ x t e]
    simp [commute_iff_eq, sum_mul_sum, mul _ _ _ (mem _), mul _ _ _ (s.mem_cross h.1 _), ite_and, (commute_ev (h.2.mono sub) t).eq]
  obtain (_ | _) | _ := e
  exacts [.one_left _, key s.subset.1 .., key le_rfl ..]

structure IsTrue (κ : X.k →ₒ K) : Prop where
  lies {v w : Fin 6 × Fin (4 * n + 1)} {x : X.self.Fn} {T : Set Site} : x ∈ secs X (twists n s.D g w - twists n s.D g v) → Lies T x → Lies (s.b.frame.S ∪ even '' T) (s.b.act v w x)
  const (c : X.k) (v : Fin 6 × Fin (4 * n + 1)) : ev (emb K Ψ (κ c)) * s.b.act v v 1 = s.b.act v v (ground X c)

theorem off {T} (d : Disjoint T s.Q) : s.b.frame.S ∪ even '' T ⊆ (even '' s.Q)ᶜ := by
  rintro _ (m | ⟨t, m, rfl⟩) ⟨r, k, e⟩
  exacts [(s.b.frame.isRing.subset m).elim fun _ h => TestsBoundedBy.even_ne_odd _ _ (e.trans h.symm), Set.disjoint_left.1 d m (even.injective e ▸ k)]

theorem aside : Disjoint s.Q (.range even) := Set.disjoint_left.2 fun _ m ⟨_, e⟩ => (s.subset.2 m).1.elim fun _ h => TestsBoundedBy.even_ne_odd _ _ (e.trans h.symm)

variable [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R]

open Classical in
def wild (κ : X.k →ₒ K) : WildSymbols X X' α → Module.End 𝓢.R (Block α → 𝓢.N)
  | .inl (k, t) => if k ≠ .top ∧ t s.j ∈ sectionsOnSites X' s.Q (s.a • U) then k.send (𝒱 := valuesOf 𝓢) (s.b.wild 𝓢 (t s.j)) else 0
  | .inr c => if Lies s.Q c then (s.b.base 𝓢 (ev (emb K Ψ (κ c)))).compLeft _ else 0

abbrev onRows (t : Fin 6) (o : Option α) := onTwist 𝓢 s.b t (s.lists (s.rel o))

set_option maxHeartbeats 800000 in
theorem lift_poly (contracts : Contracts 𝓢) (κ b) : FreeRing.lift (Sum.elim (s.wild 𝓢 κ) fun e => (s.b.base 𝓢 (s.letter e)).compLeft _) (polyOf list b) =
    formula (𝒱 := valuesOf 𝓢) (s.onRows 𝓢 0 none) (s.onRows 𝓢 1 <| some ·) b := by
  have key (k : Block α) (t : Fin 6) (ne : k ≠ .top) (l : t ≤ 1) o : FreeRing.lift (Sum.elim (s.wild 𝓢 κ) fun e => (s.b.base 𝓢 (s.letter e)).compLeft _) (termOf k t (list o)) =
      k.send (𝒱 := valuesOf 𝓢) (s.onRows 𝓢 t o) := by
    have same : s.onRows 𝓢 t o = onTwist 𝓢 s.b t ((list o).at s.j) := sum_congr rfl fun r _ => LinearMap.ext fun x => s.b.coord_injective contracts <| funext fun p =>
      (s.b.coord_poly 𝓢 (s.mem_at l _ r) p x).trans (.trans (by rw [← lists, total_lists]; rfl) (s.b.coord_poly 𝓢 (s.mem_at l o r) p x).symm)
    rw [same, send_onTwist, termOf, map_list_sum, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun p m => ?_)
    obtain ⟨x, y⟩ := s.mem o p m
    simp only [Function.comp, RingHom.map_mul, FreeRing.lift_of, Sum.elim_inl, Sum.elim_inr, wild, letter, cross]
    rw [dite_eq_left ⟨sections_mono₂ (s.gap t l) x.1, x.2⟩, ite_eq_left ⟨ne, y⟩]; rfl
  cases b
  · rw [polyOf, RingHom.map_add, map_sum, key .sub 0 nofun (by decide)]; exact congrArg _ (sum_congr rfl fun a _ => key (.rel a) 1 nofun le_rfl _)
  exact key .main 0 nofun (by decide) _

end Script

namespace Script
variable {list δ n g U} {t : ℝ} (s : Script list δ n (t • g) U) {Λ Λ' : Degrees K Ψ} (k : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d) (fl : Flow X Λ t)
  (k' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d) {κ : X.k →ₒ K}

abbrev frame := fl.frame (rayFrame (D := s.D) (localFrame s.b.frame k)) Flow.centred_smul k'

variable {ι : Type} [Nonempty P] [Fintype ι] [DecidableEq ι] [NeZero d'] {f : Line.Product ι X X'} {H' : (Summit.convex P').Convex} {fits : f.lines.Fits H H'} {h : Deg H'}
  {k fl k'} (ρ : Ray n (centred n g) (fits.mid h) (s.frame k fl k')) (real : s.IsTrue κ)

def letters (T : ℕ+) {ξ : Lift.Frac (X'.self.all.rich H') → Submonoid.center Ψ} (far : d' + 1 ≤ n ∧ (Lift.numbers d').b ≤ n) (mem : ∀ q, ∃ c, (ξ q).1 ∈ Λ'.sec c) :
    Words.Letters (Lift.Sym (X'.self.all.rich H')) (OwnSymbol X) (Shared X) Λ' (even '' s.Q) :=
  ρ.letters T far mem even s.aside (fun e => ⟨fl.back (s.letter e), _, (s.letter e).2, rfl⟩) (fun e v w x m => by
    have eq := map_move even _ (map_smul fl.φ) x
    refine .map ?_ fl.back
    rw [sumFrame_act, eq]; exact s.commute_letter (Set.mem_of_eq_of_mem eq.symm ((fl.mem_iff Flow.centred_smul).2 m)) e) <| by
    refine fun e => lies_hom fl.back ?_
    obtain _ | ⟨u, v, x⟩ := e; · exact .of_fixed smul_one
    simp only [letter, cross]; split_ifs with m; swap; · exact .of_fixed smul_zero
    exact (lying Ψ _).sum_mem (t := univ) (f := fun r => s.b.act (u, r) (v, r) x) fun r _ => (real.lies (s.mem_cross m.1 r) m.2).mono (s.off (Set.disjoint_right.2 fun _ m => (s.subset.2 m).2))

variable {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} (acts : ∀ x, φ (fl.back x) = s.b.base 𝓢 x)
include acts

theorem commute_wild (e y) (l : Lies (even '' s.Q)ᶜ y) : Commute (s.wild 𝓢 κ e) ((φ y).compLeft _) := by
  obtain ⟨y, rfl⟩ := fl.onto.2 y
  replace l := fl.back.lies_iff.1 l
  obtain ⟨k, x⟩ | x := e <;> rw [acts, wild] <;> split_ifs with m <;> try exact .zero_left _
  · exact k.commute (𝒱 := valuesOf 𝓢) (s.b.commute_wild 𝓢 (l.apart (lies_move even m.2.2) disjoint_compl_left)).symm
  exact congrArg (LinearMap.compLeft · (Block α)) ((l.apart (lies_move even (lies_emb (lies_hom κ m))) disjoint_compl_left).commute.symm.map (s.b.base 𝓢))

variable (𝓢) in
abbrev plain (Y : Submodule 𝓢.R 𝓢.N) := word 𝓢.G (s.b.base 𝓢) s.b.frame.ring Y

set_option maxHeartbeats 800000 in
include real in
theorem spells {M : Sheet 𝓢.T.A X H (valuesOf 𝓢)} {𝓐 W N e} {θ : X.self.Cˣ} {Y Y' : Block α → Submodule 𝓢.R 𝓢.N} (blur : IsBlur ℓ 𝓢 M ((moveHom even).comp fl.φ.toRingHom) s.b.J 𝓐)
    (undo : ∀ f ∈ 𝓐, SemiconjBy (cst S ℓ θ) (moveHom s.b.J f) f) (same : 𝓢.G = Words.length (valuesOf 𝓢)) (stable : IsStable ℓ 𝓢 𝓐 W) (le : N ≤ n)
    (full : ∀ k, S.IsFull (Y k) ∧ 𝓢.G (s.plain 𝓢 (Y k)) ⊥ ≠ ⊤) (sub : Y .sub ≤ Y .main) (top : ∀ k ≠ .top, S.times (secs X' (s.a • U)) (Y k) ≤ Y .top)
    (rows : ∀ j ∈ Icc 1 N, IsSpelt θ (Y .main) (Y .sub) s.b s.q (s.rel <| some ·) s.lists (s.plain 𝓢 <| Y ·) (s.plain 𝓢 <| Y' ·) W e (ρ.row j) (M.row (fits.mid (j • h)))) :
    Spells (s.onRows 𝓢 0 none) (s.onRows 𝓢 1 <| some ·) ρ (φ.comp (moveHom (evenMap even))) N (e + e) (blur.corner undo s.b.off s.b.n) (s.plain 𝓢 <| Y ·) (s.plain 𝓢 <| Y' ·)
      fun j => coords 𝓢 s.b (0, ρ.row j) := by
  have inside k := s.b.word_le_iInf_comap_shut 𝓢 (full k).1 (full k).2
  have into (k : Block α) (u : Fin 6) (ne : k ≠ .top) (l : u ≤ 1) x : s.plain 𝓢 (Y k) ≤ (s.plain 𝓢 (Y .top)).comap (onTwist 𝓢 s.b u (s.lists x)) := by
    refine (mapsInto _ _).sum_mem fun r _ => list_sum_mem <| List.forall_mem_map.2 fun p m v i => mem_word (s.b.frame.mem (s.mem_at l _ r p m)) ?_
    replace m := List.mem_map.1 m
    obtain ⟨p, m, rfl⟩ := m
    exact s.b.frame.isRing.natural (φ' := s.b.base 𝓢) (s.b.wild 𝓢 _) (s.countable.image even) (Set.disjoint_left.2 fun _ m => s.off disjoint_bot_left (.inl m))
      (fun _ _ l => LinearMap.congr_fun (s.b.commute_wild 𝓢 (l.apart (lies_move even (s.mem _ p m).2.2) disjoint_compl_left)).symm) Set.countable_empty bot_le
      (s.b.isFull 𝓢 (full k).1) (full k).2 (fun _ i => top k ne (s.b.wild_mem 𝓢 (s.mem _ p m).2.1 i)) i
  rw [onRows, rel, ← s.eq.1]
  refine Subquotient₃.spells blur undo same stable le s.eq.2 ⟨le_word, inside _⟩ ⟨le_word, le_inf (inside _) (word_mono le_rfl sub)⟩ 
    ⟨into .main 0 nofun (by decide) _, fun a => into (.rel a) 1 nofun le_rfl _⟩
    (fun r => ⟨s.mem_at (by decide) _ r, fun _ => s.mem_at le_rfl _ r⟩) (fun i j x m => ?_) rows
  obtain ⟨γ, copy⟩ := exists_move_eq even (fl.φ x)
  have mem k : ev (fl.φ x) ∈ secs X (twists n s.D (t • g) (k, j) - twists n s.D (t • g) (k, i)) := by
    rw [twists_sub]; exact Set.mem_of_eq_of_mem copy (smul_mem_sections₃ γ ((fl.mem_iff Flow.centred_smul).2 m))
  have eq : φ.comp (moveHom (evenMap even)) ((s.frame k fl k').act i j x) = ∑ k, s.b.base 𝓢 (s.b.act (k, i) (k, j) (ev (fl.φ x))) := by
    rw [RingHom.comp_apply, moveHom_apply, move_act _ m, ← map_sum]
    exact (acts _).trans (congrArg _ ((congrArg _ (map_move even _ (map_smul fl.φ) x)).trans (sumFrame_act ..)))
  have keeps Z : s.plain 𝓢 Z ≤ (s.plain 𝓢 Z).comap (∑ k, s.b.base 𝓢 (s.b.act (k, i) (k, j) (ev (fl.φ x)))) := by
    rw [← map_sum]; exact fun _ => mem_word (sum_mem fun k _ => s.b.frame.mem (mem k))
  have comm {u} (l : u ≤ 1) o := commute_onTwist (𝓢 := 𝓢) s.b mem (s.mem_at l o) <| List.forall_mem_map.2 fun p m => ⟨commute_ev (s.mem o p m).1.2 _, fun k =>
    ((real.lies (mem k) (lies_move even (Nominal.lies _))).mono (s.off (s.aside.symm.mono_left (Set.image_subset_range ..)))).apart (lies_move even (s.mem o p m).2.2) disjoint_compl_left⟩
  rw [eq]; exact ⟨rfl, mem, keeps _, keeps _, comm (by decide) _, fun _ => comm le_rfl _⟩

end Script
end FormsAsCovers.Summit.Far.Subquotient₃
