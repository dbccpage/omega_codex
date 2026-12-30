import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Vertices
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx
open Lc
variable {n j : ℕ} {K : Type} [Field K] [NumberField K] {b : Bool} {v : FibreVertex₂ K (n + 1)} {s : List (FibreVertex₂ K (n + 1))} {E : CoordSubspace K n} {F : CoordSubspace K (n + 1)}

theorem flag_toLevi (h : (endSub n K b, j) ∈ v.fl) : (toLev b v).1.fl = Prod.map pr id '' v.fl := by
  simp only [toLev]; rw [if_pos ⟨_, h, rfl⟩]; rfl

theorem toLev_smul {γ} (h : γ ∈ par (endSub n K b)) (v : FibreVertex₂ K (n + 1)) :
    toLev b (γ • v) = ((split b γ).2.1 • (toLev b v).1, (split b γ).2.2 • (toLev b v).2) := by
  have k := End.leviVx_smul h (.plain v.g)
  refine Prod.ext (Vx.ext (congrArg (·.1.g) k) ?_) (congrArg (·.2) k)
  have e : endSub n K b ∈ Prod.fst '' (γ • v).fl ↔ endSub n K b ∈ Prod.fst '' v.fl := by simp [Cut.mem_smul, Cut.mem_par.1 h]
  simp only [toLev, e]
  refine (Set.image_image ..).trans ((Set.image_congr fun x m => ?_).trans (Set.image_image ..).symm)
  split_ifs with o
  · obtain ⟨y, o, e⟩ := o
    exact Prod.ext (End.map_funLeft_castSucc_move h (e ▸ (v.chain.total m o).imp (·.1) (·.1))) rfl
  · exact Prod.ext (Submodule.map_bot _).symm rfl

namespace ThetaLiftFlags

variable (b) in
def up : CoordSubspace K n →o CoordSubspace K (n + 1) :=
  ⟨fun E => E.comap (LinearMap.funLeft K K Fin.castSucc) ⊓ if b then endSub n K true else ⊤, fun _ _ l => inf_le_inf_right _ (Submodule.comap_mono l)⟩

theorem mem_up {x} : x ∈ up b E ↔ Fin.init x ∈ E ∧ (b → x (.last n) = 0) := and_congr .rfl (by cases b <;> simp [mem_endSub])

theorem proj_up₂ (E : CoordSubspace K n) : pr (up b E) = E :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun x m => ⟨Fin.snoc x 0, mem_up.2 (by simpa), by ext; simp⟩

theorem up_bot : up b (⊥ : CoordSubspace K n) = if b then ⊥ else endSub n K b := by
  ext x; cases b <;> simp [mem_up, mem_endSub, funext_iff, Fin.init, Fin.forall_fin_succ']

theorem up_top : up b (⊤ : CoordSubspace K n) = if b then endSub n K b else ⊤ := by ext x; cases b <;> simp [mem_up, mem_endSub]

variable (n K b) in
abbrev lab : CoordSubspace K (n + 1) × ℕ := (endSub n K b, if b then n else 0)

theorem labels (h : lab n K b ∈ v.fl) (m : (F, j) ∈ v.fl) (l : j ≤ n) : up b (pr F) = F ∨ (F, j) = if b then (⊤, n) else (⊥, 0) := by
  have c := v.chain.total m h
  cases b
  · by_cases le : endSub n K false ≤ F
    · exact .inl ((inf_top_eq _).trans (Submodule.comap_map_eq_self fun x e => le ((mem_endSub false).2 (congrFun e))))
    obtain ⟨a, c⟩ := c.resolve_right (le ·.1)
    refine .inr (Prod.ext (bot_unique fun x m => ?_) (Nat.le_zero.1 c))
    have e : ∀ i : Fin n, x i.castSucc = 0 := (mem_endSub false).1 (a m)
    refine funext (Fin.lastCases (by_contra fun z : x _ ≠ 0 => le fun y k => ?_) e)
    replace k : ∀ i : Fin n, y i.castSucc = 0 := (mem_endSub false).1 k
    convert F.smul_mem (y (.last n) / x (.last n)) m
    simp [funext_iff, Fin.forall_fin_succ', e, k, z]
  · by_cases le : F ≤ endSub n K true
    · refine .inl (le_antisymm (fun x ⟨⟨y, m, e⟩, k⟩ => ?_) (le_inf (Submodule.le_comap_map _ _) le))
      rwa [← show y = x from funext (Fin.lastCases (Eq.trans ((mem_endSub true).1 (le m)) (Eq.symm ((mem_endSub true).1 k))) (congrFun e))]
    obtain ⟨a, c⟩ := c.resolve_left (le ·.1)
    obtain ⟨x, m, z⟩ := SetLike.not_le_iff_exists.1 le
    replace z : x (.last n) ≠ 0 := mt (mem_endSub true).2 z
    exact .inr (Prod.ext (top_unique fun y _ => (F.sub_mem_iff_left (F.smul_mem (y (.last n) / x (.last n)) m)).1 (a (by simp [mem_endSub, z]))) (l.antisymm c))

theorem up_mem (h : lab n K b ∈ v.fl) (m : (F, j) ∈ v.fl) (l : j ≤ n) : (up b (pr F), j) ∈ v.fl := by
  obtain e | e := labels h m l
  · rwa [e]
  cases b <;> cases e
  · rwa [show pr (⊥ : CoordSubspace K (n + 1)) = ⊥ from Submodule.map_bot _, up_bot]
  · rwa [eq_top_mono (pr.mono le_top) (proj_up₂ (b := true) (⊤ : CoordSubspace K n)), up_top]

theorem shares (h : Shares s (lab n K b)) (l : j ≤ n) : Shares ((s.map (toLev b)).map Prod.fst) (E, j) ↔ Shares s (up b E, j) := by
  simp only [Shares, List.forall_mem_map]
  refine forall₂_congr fun v m => ?_
  rw [flag_toLevi (h v m)]
  exact ⟨by rintro ⟨⟨F, i⟩, k, ⟨⟩⟩; exact up_mem (h v m) k l, fun k => ⟨_, k, Prod.ext (proj_up₂ E) rfl⟩⟩

variable (n K) in
abbrev leviFibre := (fib K n n).prod (tits K 1)

theorem leviFibre_ok_iff {t} : (leviFibre n K).ok t ↔ (fib K n n).ok (t.map Prod.fst) := and_iff_left trivial

theorem bd_leviFibre {t} : (leviFibre n K).bd t ↔ (fib K n n).bd (t.map Prod.fst) :=
  or_iff_left fun ⟨F, a, b, _⟩ => a (by simpa using Submodule.finrank_lt b)

theorem face_admissible_iff_levi (h : Shares s (lab n K b)) : (faceFib n K b).ok s ↔ (leviFibre n K).ok (s.map (toLev b)) :=
  ⟨fun k => ⟨fun i lo hi => let ⟨_, m⟩ := k.1 i lo hi; ⟨_, (shares h hi.le).2 fun v o => up_mem (h v o) (m v o) hi.le⟩, trivial⟩,
    fun k => ⟨fun i lo hi => let ⟨_, m⟩ := k.1 i lo hi; ⟨_, (shares h hi.le).1 m⟩, h⟩⟩

theorem bd_iff (n0 : n ≠ 0) (h : Shares s (lab n K b)) (ne : s ≠ []) : (faceFib n K b).bd s ↔ (leviFibre n K).bd (s.map (toLev b)) := by
  rw [bd_leviFibre]
  have inj := Function.LeftInverse.injective (proj_up₂ (n := n) (K := K) (b := b))
  simp only [fib, shares h le_rfl, shares h n.zero_le, ← inj.ne_iff, up_bot, up_top]
  constructor
  · rintro ⟨⟨F, j⟩, m, l, k⟩
    have e := (labels (h _ (s.head_mem ne)) (m _ (s.head_mem ne)) (by dsimp at l; split_ifs at l <;> omega)).resolve_right (by cases b; exacts [k.1, k.2.2])
    refine ⟨pr F, ?_⟩
    rw [e]; clear * - m l k; grind
  · rintro ⟨E, ⟨a, m⟩ | ⟨a, m⟩⟩ <;> refine ⟨_, m, ?_⟩
    · have := ((up_bot.ge.trans ((up b).mono bot_le)).lt_of_ne' a).ne_bot
      clear * - this a n0; grind
    · have := ((((up b).mono le_top).trans up_top.le).lt_of_ne a).ne_top
      clear * - this a n0; grind

variable (b) in
theorem exists_up (u : FibreVertex₂ K n) : ∃ v : FibreVertex₂ K (n + 1), lab n K b ∈ v.fl ∧ ∀ E, ∀ j ≤ n, (E, j) ∈ u.fl → (E, j) ∈ (toLev b v).1.fl := by
  let w : FibreVertex₂ K n := ⟨1, {x ∈ u.fl | x.2 ≤ n}, u.chain.mono fun _ => And.left⟩
  refine ⟨⟨1, _, (w.map id ((up b).prodMap .id)).chain.insert (a := lab n K b) ?_⟩, .inl rfl, fun E j l m => ?_⟩
  · rintro _ ⟨x, m, rfl⟩ -
    cases b
    exacts [.inl ⟨up_bot.ge.trans ((up false).mono bot_le), Nat.zero_le _⟩, .inr ⟨inf_le_right, m.2⟩]
  · rw [flag_toLevi (Set.mem_insert _ _)]
    exact ⟨_, .inr ⟨_, ⟨m, l⟩, rfl⟩, Prod.ext (proj_up₂ E) rfl⟩

theorem carry {s t : List (FibreVertex₂ K n × SubspaceFlagVertex K 1)} (k : ∀ v ∈ t, ∃ u ∈ s, ∀ E, ∀ j ≤ n, (E, j) ∈ u.1.fl → (E, j) ∈ v.1.fl) :
    ((leviFibre n K).ok s → (leviFibre n K).ok t) ∧ ((leviFibre n K).bd s → (leviFibre n K).bd t) := by
  have sh {E j} (l : j ≤ n) (h : Shares (s.map Prod.fst) (E, j)) : Shares (t.map Prod.fst) (E, j) :=
    List.forall_mem_map.2 fun v m => let ⟨u, m, k⟩ := k v m; k E j l (h _ (List.mem_map_of_mem m))
  simp only [leviFibre_ok_iff, bd_leviFibre]
  exact ⟨fun k i a b => (k i a b).imp fun _ => sh b.le, Exists.imp fun _ => Or.imp (And.imp_right (sh n.zero_le)) (And.imp_right (sh le_rfl))⟩

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFlags
