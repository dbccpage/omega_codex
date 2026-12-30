import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass.Basic
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.Cx.Ab
open Ch Lc
open Kron (IsTest IsDist)
open ArtinSoluble.Z.K (prism cob_map cob_congr cob_add cob_prism prism_mem)
variable {p N : ℕ} {K R : Type} [Field K] [CommRing R]

theorem prism_zero {I V : Type} {f g : V → I} {c : List I → R} {s : List V} (h : ∀ t : List I, (∀ i ∈ t, ∃ x ∈ s, i = f x ∨ i = g x) → c t = 0) :
    prism f g c s = 0 := prism_mem (S := (⊥ : AddSubgroup R)) fun t k _ => h t k

def pairVertexAction (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Kx N N K → Kx N N K := Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2))

theorem mem_pairVertexAction {γ} {v : Kx N N K} {F} : F ∈ (pairVertexAction γ v).fl ↔ (Cut.pre γ.1 F.1, Cut.pre γ.2 F.2) ∈ v.fl := by
  simp [pairVertexAction, -CoordSubspace.move_coe, Cut.move_eq, Prod.ext_iff, OrderIso.symm_apply_eq]

def one (F : CoordSubspace K N × CoordSubspace K N) (g : GeneralLinearOver K N × GeneralLinearOver K N) : Kx N N K := ⟨g, {F}, .singleton⟩

theorem one_act {F : CoordSubspace K N × CoordSubspace K N} (e : F = (⊤, ⊥) ∨ F = (⊥, ⊤)) (γ g) : one F (γ * g) = pairVertexAction γ (one F g) :=
  Vx.ext rfl (Set.ext fun x => by rw [mem_pairVertexAction]; rcases e with rfl | rfl <;> simp [one, Prod.ext_iff])

theorem pairUp_act [NumberField K] (γ : GeneralLinearOver K N × GeneralLinearOver K N) (v : FibreVertex₂ K N × SubspaceFlagVertex K N) : pairUp (γ.1 • v.1, γ.2 • v.2) = pairVertexAction γ (pairUp v) :=
  Vx.ext rfl (Set.ext fun x => by
    rw [mem_pairVertexAction]
    exact and_congr (Cut.mem_smul.trans (iff_of_eq (congrArg (fun n => (_, n) ∈ v.1.fl) Cut.rk_pre.symm))) (by simp [Cut.mem_smul']))

def forgetAux : FibreVertex₂ K N → SubspaceFlagVertex K N := Vx.map id .fst

theorem mem_flag_forget {v : FibreVertex₂ K N} {F} : F ∈ (forgetAux v).fl ↔ ∃ i, (F, i) ∈ v.fl := by simp [forgetAux]

theorem forget_smul (γ : GeneralLinearOver K N) (v : FibreVertex₂ K N) : forgetAux (γ • v) = γ • forgetAux v := Vx.ext rfl (Set.ext fun _ => by simp only [mem_flag_forget, Cut.mem_smul, Cut.mem_smul'])

open Cut in
theorem equi_cut_tits_fgt (m) : IsPairHomotopyEquiv (cut m (⊤ : CoordSubspace K N) 0) (tits K N) forgetAux (parEquiv (.inr rfl)) := by
  have bd (s) (n : s ≠ []) (o : Shares s (⊤, 0)) (b : (cut m (⊤ : CoordSubspace K N) 0).bd s) : ∃ E, E ≠ ⊥ ∧ E ≠ ⊤ ∧ Shares s (E, 0) := by
    obtain ⟨⟨E, j⟩, h, p⟩ := b
    have := fun l => top_le_iff.1 (shares_le n o h l)
    exact ⟨E, by grind⟩
  let r (v : SubspaceFlagVertex K N) : FibreVertex₂ K N := ⟨v.g, {x | x.1 = ⊤ ∨ x.2 = 0 ∧ x.1 ∈ v.fl}, by
    rintro x (a | ⟨a, c⟩) y (b | ⟨b, e⟩) - <;> simp [Prod.le_def, a, b, Nat.le_total]
    exact v.chain.total c e⟩
  have ra (γ : GeneralLinearOver K N) v : r (γ • v) = γ • r v := Vx.ext rfl (Set.ext fun ⟨_, _⟩ => by rw [Cut.mem_smul]; simp [r, Cut.mem_smul'])
  have top (s : List (SubspaceFlagVertex K N)) j : Shares (s.map r) (⊤, j) := List.forall_mem_map.2 fun _ _ => .inl rfl
  exact ⟨valid_cut, valid_tits, ⟨fun _ => forget_smul _, fun _ _ _ => trivial,
      fun s n o b => (bd s n o.2 b).imp fun E ⟨a, b, h⟩ => ⟨a, b, sh₁ h fun _ k => ⟨_, k, rfl⟩⟩⟩, r,
    ⟨ra, fun s _ _ => ⟨fun j _ _ => ⟨_, top s j⟩, top s 0⟩, fun s _ _ ⟨E, a, b, h⟩ => ⟨(E, 0), sh₁ h fun _ k => .inr ⟨rfl, k⟩, by simp [a, b]⟩⟩,
    ⟨fun _ _ => rfl, fun _ _ => (congrArg r (forget_smul ..)).trans (ra ..),
      fun s n o => ⟨fun j a b => (o.1 j a b).imp fun E h => sh₂ h fun _ k => ⟨k, .inl (top_le_iff.1 (shares_le n o.2 h a))⟩, sh₂ o.2 fun _ k => ⟨k, .inl rfl⟩⟩,
      fun s n o b => (bd s n o.2 b).elim fun E ⟨a, b, h⟩ => ⟨(E, 0), sh₂ h fun _ k => ⟨k, .inr ⟨rfl, _, k, rfl⟩⟩, by simp [a, b]⟩⟩,
    ⟨fun _ _ => rfl, fun _ _ => (congrArg forgetAux (ra ..)).trans (forget_smul ..), fun _ _ => id,
      fun s _ _ ⟨E, a, b, h⟩ => ⟨E, a, b, sh₂ h fun _ k => ⟨k, (E, 0), .inr ⟨rfl, k⟩, rfl⟩⟩⟩⟩

def InFace (t : List (FibreVertex₂ K N)) : Prop := (cut N ⊤ 0).ok t ∧ ¬ (cut N ⊤ 0).bd t

variable [NumberField K] [NeZero N]

theorem dimX_sub_one_add_one : dimX K N - 1 + 1 = dimX K N := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by simp [dimX, NeZero.ne]))

variable [Fact p.Prime] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {c : Ker N N K R}

variable (N X) in
theorem exists_face : ∃ f, (tits K N).IsFund (dimX K N - 1) X.latAct X.good f ∧ PullbackFace.IsFace (fib K N N) (tits K N) (X.fund N N) InFace forgetAux f := by
  have := X.totallyComplex
  have v := Cut.valid_cut (m := N) (F := (⊤ : CoordSubspace K N)) (i := 0)
  refine ⟨_, (equi_cut_tits_fgt N).isFund (α := X.latAct) ((X.isFund N N).face (.inl ⟨rfl, top_ne_bot⟩)), Cut.valid_tits, forget_smul,
    fun γ t => and_congr (Fn.ok_map_act_iff v (γ := (Cut.parEquiv (.inr rfl)).symm γ)) (Fn.bd_mv v (γ := (Cut.parEquiv (.inr rfl)).symm γ)).not,
    fun t t' e => ?_, fun t h => ⟨⊤, .inl ⟨top_ne_bot, h.1.2⟩⟩, fun a u => ?_⟩
  · have a : t ⊆ t' := fun i => (e i).1
    have b : t' ⊆ t := fun i => (e i).2
    exact and_congr ⟨v.admissibleAnti₂ b, v.admissibleAnti₂ a⟩ (not_congr ⟨v.bd_anti b, v.bd_anti a⟩)
  by_cases b : (tits K N).bd u
  · simp [Fib.keep, b]
  rw [if_neg b, Fib.keep, if_pos ⟨trivial, b⟩, mul_finsum]
  refine finsum_congr fun r => ?_
  by_cases e : r.map forgetAux = u <;> simp [e, Fib.keep, InFace]

theorem isKer_site (h : X.IsKernel c) : IsKer X S pairVertexAction c :=
  ⟨fun r => (h.dist r trivial).mono (Set.subset_univ _), fun γ r U t => h.sym _ ⟨γ, rfl⟩ r U trivial t.univ⟩

theorem isKer_abs {e} (h : (X.absSite N R S).IsCochain e) : IsKer X S (· * ·) e := ⟨fun r => h.dist r trivial, fun γ r U => h.sym _ ⟨γ, rfl⟩ r U trivial⟩

variable (h : X.IsKernel c) (lev : IsLev p S)
include h lev

theorem ker_zero {F s U} (e : F = (⊤, ⊥) ∨ F = (⊥, ⊤)) (sh : Shares s F) (t : IsTest (invs N S) U) : c s U = 0 := by
  obtain ⟨v, m, a, b⟩ : ∃ v ∈ S, algebraMap K _ ∘ Pi.single 0 1 ∈ X.loc F.1 v ∧ X.loc F.2 v = ⊥ := by
    rcases e with rfl | rfl
    · obtain ⟨v, a, b⟩ := Set.exists_of_ssubset X.nonempty.2
      exact ⟨v, lev.wild a, Submodule.subset_span ⟨_, by simp [b], rfl⟩, by simp [Side.loc, b]⟩
    · obtain ⟨v, b⟩ := X.nonempty.1
      exact ⟨v, lev.wild (X.nonempty.2.1 b), Submodule.subset_span ⟨_, by simp [b], rfl⟩, by simp [Side.loc, b, dotProduct_eq_zero_iff]⟩
  refine h.supp s U trivial t.univ (Set.disjoint_left.2 fun y hy st => ?_)
  simpa using congrFun (eq_zero_of_mulVec_eq_zero (((ev v).map_det y).symm.trans_ne (t.sub hy v m)) (b.le (st F sh v trivial _ a))) 0

theorem _root_.ArtinAllFields.Cx.isCocycle_absKer : (X.absSite N R S).IsCocycle (dimX K N - 1) (absKer c) := by
  have k := (isKer_site (S := S) h).prism (act' := (· * ·)) _ _ (one_act (.inl rfl)) (one_act (.inr rfl))
  refine ⟨⟨rfl, fun s _ => k.dist s, fun s U _ _ e => ?_, ?_⟩, fun s l => funext fun U => ?_, fun s U _ t => ?_⟩
  · rw [Set.disjoint_univ.1 e]; exact (k.dist s).empty
  · rintro _ ⟨γ, rfl⟩ s U _; exact k.eqv γ s U
  · rw [dimX_sub_one_add_one] at l
    exact prism_mem (S := (⊥ : AddSubgroup R)) fun t _ e => congrFun (h.deg t (show _ ≠ dimX K N + 1 by omega)) U
  · unfold absKer
    rw [cob_prism, prism_zero fun r _ => h.closed r U trivial t.univ, ker_zero h lev (.inr rfl) (by exact List.forall_mem_map.2 fun _ _ => rfl) t,
      ker_zero h lev (.inl rfl) (by exact List.forall_mem_map.2 fun _ _ => rfl) t]; simp

theorem exists_prim {e} (ex : (X.absSite N R S).IsExact (e - absKer c)) : ∃ μ, IsKer X S pairVertexAction μ ∧ ∀ s U, IsTest (invs N S) U →
    cob (μ · U) s = -c s U ∧ (Shares s (⊤, ⊥) → μ s U = e (s.map Vx.g) U) ∧ (Shares s (⊥, ⊤) → μ s U = 0) := by
  obtain ⟨b, hb, ex⟩ := ex
  have k := isKer_site (S := S) h
  have kb := (isKer_abs hb).comap (act' := pairVertexAction) Vx.g fun _ _ => rfl
  let m (v : Kx N N K) := one (if (⊤, ⊥) ∈ v.fl then (⊤, ⊥) else (⊥, ⊤)) v.g
  have ma γ v : m (pairVertexAction γ v) = pairVertexAction γ (m v) := .trans (congrArg (one · _) (by simp [mem_pairVertexAction])) (one_act (ite_eq_or_eq ..) ..)
  have kb' : IsKer X S pairVertexAction fun s U => if Shares s (⊤, ⊥) then b (s.map Vx.g) U else 0 := by
    refine ⟨fun s => by split_ifs; exacts [kb.dist s, .zero], fun γ s U t => ?_⟩
    rw [mul_ite, kb.eqv γ s U t]; exact if_congr (by simp [Shares, mem_pairVertexAction]) rfl (mul_zero _)
  refine ⟨_, ((k.prism id m (fun _ _ => rfl) ma).add (k.prism m (one (⊥, ⊤) ·.g) ma fun _ _ => one_act (.inr rfl) ..)).add kb'.cob, fun s U t => ?_⟩
  have Z {F} (e : F = (⊤, ⊥) ∨ F = (⊥, ⊤)) (f g : Kx N N K → Kx N N K) (a : ∀ v ∈ s, F ∈ (f v).fl ∧ F ∈ (g v).fl) : prism f g (c · U) s = 0 :=
    prism_zero fun r k => ker_zero h lev e (fun i mi => by obtain ⟨x, m, rfl | rfl⟩ := k i mi; exacts [(a x m).1, (a x m).2]) t
  refine ⟨?_, fun sh => ?_, fun sh => ?_⟩
  · simp [cob_add, cob_prism, prism_zero fun r _ => h.closed r U trivial t.univ,
      ker_zero (s := s.map (one (⊥, ⊤) ·.g)) h lev (.inr rfl) (by exact List.forall_mem_map.2 fun _ _ => rfl) t]
    ring
  · rw [Z (.inl rfl) id m fun v k => by simp [m, one, sh v k], zero_add, sub_eq_iff_eq_add'.1 (ex (s.map Vx.g) U trivial t), cob_map, absKer,
      prism_nat (f' := m) (g' := (one (⊥, ⊤) ·.g)) _ id _ fun v k => by simp [m, one, sh v k]]
    simpa using cob_congr fun r l _ => if_pos (Cut.shares_anti l sh)
  · have no v (k : v ∈ s) : (⊤, ⊥) ∉ v.fl := fun a => by simpa using v.chain.total a (sh v k)
    rw [Z (.inr rfl) id m fun v k => by simp [m, one, sh v k, no v k], Z (.inr rfl) m _ fun v k => by simp [m, one, no v k], cob_congr (c' := fun _ => 0)]
    · simp
    rintro (_ | ⟨v, r⟩) l _
    · simp [hb.nil]
    · exact if_neg fun a => no v (l (by simp)) (a v (by simp))

end ArtinAllFields.Cx.Ab
