import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence.CharacterCaps
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamBasic
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamFibreDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Group
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Zeta.Tate
open Ch Sys ArtinAllFields.Cx AmalgamFibre
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))
  (χ : (Af K)ˣ →* Rˣ) (a : GA K n × GA K 1) (H : Subgroup (GeneralLinearOver K 1)) (T : Set (Fin (n + 1)))

def toU : grp X S a →* GeneralLinearOver K 1 := ⟨⟨(·.1.m.2), rfl⟩, fun _ _ => rfl⟩

abbrev fib := (uni X S χ a T).res (above H (fibGrp X S a) (toU X S a)).subtype

def Flat (s : List (AmalgamVertex n K)) : Prop := ∃ t, ∀ x ∈ s, x.t = t

abbrev mid := cut (fib X S χ a H T) Flat fun _ => False

variable (n) in
def homo : GeneralLinearOver K 1 →* GeneralLinearOver K n := onW.comp (.inr _ _)

variable (n) in
def inside : Sys R H (GeneralLinearOver K 1) ((Fin n → Af K) → R) :=
  ⟨(·.1 * ·), fun u φ w => χ (toH S u) * φ (Kron.act X.P (homo n u.1)⁻¹ w), fun _ => schwartzOnComponents n R S, ⊥⟩

@[simps] def fibreVertex (k : Fin (n + 1)) (u : GeneralLinearOver K 1) : AmalgamVertex n K := ⟨.plain 1, u, k, 0⟩

theorem fib_valid : (fib X S χ a H T).Valid := ParabolicAmalgam.uni_valid.res _ Subtype.val_injective

theorem flat_sub : IsSub (fib X S χ a H T).act Flat :=
  ⟨fun _ _ l => .imp fun _ h x m => h x (l m), fun γ _ ⟨t, h⟩ => ⟨γ.1.1.t + onRat γ.1.1.m t, List.forall_mem_map.2 fun x m => h x m ▸ rfl⟩⟩

theorem mid_le : IsSubsystem₃ (mid X S χ a H T) (fib X S χ a H T) := cut_le (fib_valid ..) (flat_sub X S χ a H T) ⟨by simp, by simp⟩

variable (n) in
theorem inside_valid : (inside n X S χ H).Valid := by
  constructor
  case lin => exact fun _ => ⟨fun _ _ => funext fun _ => mul_add .., fun _ _ => funext fun _ => mul_left_comm ..⟩
  case sub_act => exact fun u _ _ m => ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.2 (((ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 m).act X.P (homo n u.1)⁻¹).smul (χ (toH S u) : R))
  all_goals simp [inside, mul_assoc, Kron.act_mul, Pi.zero_def]

variable {X S} (lev : IsLev p S) (κ : X.KroneckerData R)
include lev

theorem mem_units {u} : u ∈ AmalgamFibre.units X S ↔ IsSUnit S (princ u.det) := by
  rw [← ParabolicAmalgam.fixes_one (X := X) (x := 1) lev.wild]
  simp [Fixes, AmalgamFibre.units]

theorem unit_mem {u} (m : u ∈ AmalgamFibre.units X S) : ⟨0, 1, u⟩ ∈ grp X S a :=
  (mem_grp a lev _).2 ⟨(ParabolicAmalgam.intGrp X S a).zero_mem, by simp [Fixes], (mem_units lev).1 m⟩

theorem units_le : AmalgamFibre.units X S ≤ (fibGrp X S a).map (toU X S a) := fun _ m => ⟨⟨_, unit_mem a lev m⟩, rfl, rfl⟩

theorem fib_cocycle : (fib X S χ a H T).IsCocycle (chS (χ.comp (toH S)) H) (down H _ _) AmalgamVertex.u (deg K * n) (val S a κ) := by
  obtain ⟨co, cl⟩ := val_cocycle a T κ lev (a₁ := a.1) fun i j => ParabolicAmalgam.idem_mem.2 (ParabolicAmalgam.lat_entry (p := p) (by simp) i j)
  have v : (uni (R := R) X S 1 a T).Valid := ParabolicAmalgam.uni_valid
  refine ⟨⟨fun _ _ => rfl, fun t _ => co.lin t, fun γ t _ φ m => ?_, by simp, fun s t le l φ m z => ?_⟩, fun s t le l φ m => ?_⟩
  · have k := v.sub_act γ.1 t φ m
    refine .trans (congrArg _ (funext fun w => ?_)) (((co.lin _).smul (χ (toH S γ.1.1.m.2) : R) _ k).trans (congrArg _ (co.inv ⟨γ.1, γ.2.1⟩ t φ m k)))
    simp [AmalgamFibre.wt, toH, mul_assoc]
  · have e := List.ne_nil_of_length_eq_add_one l
    exact co.null t φ (v.sub_anti e le m) (v.null_anti e le z)
  · exact cl t φ (v.sub_anti (List.ne_nil_of_length_eq_add_one l) le m)

variable {H T} (ch : (p : R) = 0) (le : H ≤ AmalgamFibre.units X S)
include ch le

set_option maxHeartbeats 600000 in
theorem inside_mid {k₀} (low : IsLeast T k₀) (con : T.OrdConnected) :
    ∃ j, (inside n X S χ H).IsMap (mid X S χ a H T) j (fibreVertex k₀) id ∧ IsQuasiIsomorphism ((inside n X S χ H).map (mid X S χ a H T) (fibreVertex k₀) id) := by
  have v := (mid_le X S χ a H T).left
  have w := inside_valid n X S χ H
  have wt (m : GeneralLinearOver K n × GeneralLinearOver K 1) : AmalgamFibre.wt X S χ m = χ (toH S m.2) := by simp [AmalgamFibre.wt, toH, RankOneMeasure.eps_eq_one (X := X) ch]
  have sub {s φ} : φ ∈ (mid X S χ a H T).sub s ↔ φ ∈ schwartzOnComponents n R S ∧ (φ = 0 ∨ Flat s ∧ Ok X S a T s) := by
    by_cases z : φ = 0 <;> simp [ParabolicAmalgam.mem_ite_bot, z]; tauto
  have null (s) : (mid X S χ a H T).null s = ⊥ := if_neg id
  have act (γ) : (mid X S χ a H T).act γ = .move γ := rfl
  have ρ (γ φ) : (mid X S χ a H T).ρ γ φ = fun w => χ (toH S γ.1.1.m.2) * φ (γ.1.1⁻¹.mv X w) := by rw [← wt]; rfl
  have one (γ : above H (fibGrp X S a) (toU X S a)) : γ.1.1.m.1 = 1 := γ.2.1
  generalize mid X S χ a H T = Φ at *
  have i : (inside n X S χ H).IsMap Φ (fun u => ⟨⟨_, unit_mem a lev (le u.2)⟩, rfl, u.2⟩) (fibreVertex k₀) id := by
    refine ⟨fun _ _ => by ext1 <;> simp [act, inside], fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => ?_,
      fun s _ φ m => sub.2 ⟨m, .inr ⟨⟨0, by simp⟩, ?_⟩⟩, fun _ _ _ _ z => (null _).ge z⟩
    · simp [ρ, inside, Aff.mv, homo, -Prod.inv_mk]
    · simp [Ok, low.1, show IsInt X S a 0 from (ParabolicAmalgam.intGrp X S a).zero_mem]
  refine ⟨_, i, ?_⟩
  let r (f : SubspaceFlagVertex K n → SubspaceFlagVertex K n) (e : Fin (n + 1) → Fin (n + 1)) (x : AmalgamVertex n K) : AmalgamVertex n K := ⟨f x.v, x.u, e x.k, x.t⟩
  let Nr (e e' : Fin (n + 1) → Fin (n + 1)) := ∀ k ∈ T, e k ∈ T ∧ ∀ l ∈ T, k.1 ≤ l + 1 → (e k).1 ≤ e' l + 1
  have mem (E : Set _) (h : ∀ e ∈ E, ∀ e' ∈ E, Nr e e') {s φ} (m : φ ∈ Φ.sub s) (s' : List _) (k : ∀ y ∈ s', ∃ f, ∃ e ∈ E, ∃ x ∈ s, r f e x = y) : φ ∈ Φ.sub s' := by
    refine sub.2 ((sub.1 m).imp_right (.imp_right fun ⟨⟨t, c⟩, o⟩ => ⟨⟨t, ?_⟩, ?_⟩)) <;> intro x m <;> obtain ⟨f, e, me, x, mx, rfl⟩ := k x m
    · exact c x mx
    refine ⟨(h e me e me _ (o x mx).1).1, (o x mx).2.1, fun y m => ?_⟩
    obtain ⟨_, e', me', y, my, rfl⟩ := k y m
    exact ⟨(h e me e' me' _ (o x mx).1).2 _ (o y my).1 ((o x mx).2.2 y my).1, by simp [r, c x mx, c y my]⟩
  have mp (f) {e} (h : Nr e e) : Φ.IsMap Φ id (r f e) id := ⟨fun _ _ => by ext1 <;> simp [act, r, one], fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl,
    fun s _ φ m => mem {e} (by simpa using h) m _ (List.forall_mem_map.2 fun x m => ⟨f, e, rfl, x, m, rfl⟩), by simp [null]⟩
  have ht (f f' e e') (h : (Nr e e ∧ Nr e e') ∧ Nr e' e ∧ Nr e' e') : Htpy R 0 (Φ.map Φ (r f e) id) (Φ.map Φ (r f' e') id) :=
    (mp f h.1.1).prism (mp f' h.2.2) v v fun s _ φ m => ⟨mem {e, e'} (by simpa using h) m _ (List.forall_mem_append.2
      ⟨List.forall_mem_map.2 fun x m => ⟨f, e, .inl rfl, x, m, rfl⟩, List.forall_mem_map.2 fun x m => ⟨f', e', .inr rfl, x, m, rfl⟩⟩), by simp [null]⟩
  have all (j) : Htpy R 0 (Φ.map Φ (r (fun _ => .plain 1) fun k => max k₀ (min k j)) id) id := by
    induction j using Fin.reverseInduction with
    | last =>
      have lo : ∀ k ∈ T, k₀ ≤ k := low.2
      refine (ht (fun _ => .plain 1) id (fun k => max k₀ (min k (.last n))) id (by simp +contextual [Nr, Fin.le_last, lo])).trans (.of_eq (g := id) (Ch.ind (fun s φ m => ?_) (by simp +contextual)))
      rw [(mp id (by simp +contextual [Nr])).map_of m]
      simp [r]
    | cast j ih =>
      refine (ht (fun _ => .plain 1) (fun _ => .plain 1) (fun k => max k₀ (min k j.castSucc)) (fun k => max k₀ (min k j.succ)) ?_).trans ih
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> refine fun k m => ⟨con.out low.1 m ⟨le_sup_left, sup_le (low.2 m) inf_le_left⟩, fun l _ h => ?_⟩ <;>
        simp only [Fin.coe_max, Fin.coe_min, Fin.val_succ, Fin.val_castSucc] <;> omega
  replace all := all 0
  simp only [Fin.zero_le, inf_of_le_right, sup_of_le_left] at all
  replace mp := mp (fun _ => .plain 1) (e := fun _ => k₀) (by simp [Nr, low.1])
  have sh {s φ} (m : φ ∈ Φ.sub s) (t) : (fun w => φ (t + w)) ∈ schwartzOnComponents n R S := ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.2 ((ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 (sub.1 m).1).shift t)
  let η (s : List (AmalgamVertex n K)) (φ : (Fin n → Af K) → R) := (inside n X S χ H).of (s.map AmalgamVertex.u) fun w => φ (Kron.pt X.P (s.head?.elim 0 AmalgamVertex.t) + w)
  have ηe {s t} (c : ∀ x ∈ s, AmalgamVertex.t x = t) (φ) : η s φ = (inside n X S χ H).of (s.map AmalgamVertex.u) fun w => φ (Kron.pt X.P t + w) := by
    cases s with
    | nil => simp [η]
    | cons x s => exact c x (by simp) ▸ rfl
  have η0 (s) : η s 0 = 0 := of_zero ..
  have co : Φ.IsCo η := by
    refine ⟨by simp [η], fun s => ⟨fun _ a _ b => ((inside n X S χ H).isCo_of.lin _).add _ (sh a _) _ (sh b _),
      fun c _ a => ((inside n X S χ H).isCo_of.lin _).smul c _ (sh a _)⟩, by simp +contextual [null, η0], fun γ s φ m _ => ?_⟩
    obtain rfl | ⟨⟨t, c⟩, -⟩ := (sub.1 m).2
    · rw [(v.lin γ).map_zero, η0, η0]
    rw [ηe c, ηe (t := γ.1.1.t + onRat γ.1.1.m t) (by simp +contextual [act, c]), ← w.of_act (down H _ _ γ) (sh m _), ρ, act, List.map_map, List.map_map]
    refine congrArg (of _ _) (funext fun y => congrArg (_ * φ ·) (.trans (congrArg _ ?_) (ParabolicAmalgam.inv_mv (X := X) (g := γ.1.1))))
    rw [show homo n (down H _ _ γ).1 = onW γ.1.1.m from congrArg onW (Prod.ext (one γ).symm rfl)]
    simp [Aff.mv, Kron.pt_add, Kron.act_add, Kron.act_pt, ParabolicAmalgam.onRat_apply, add_assoc]
  have left : LeftInverse (Φ.desc η) (Sys.map _ Φ (fibreVertex k₀) id) := Ch.ind' (by simp) (fun s e φ m => by
    rw [i.map_of m, co.desc_of (i.sub s e φ m), ηe (t := 0) (by simp)]
    simp [comp_def]) (by simp +contextual)
  have right : ∀ x, Sys.map _ Φ (fibreVertex k₀) id (Φ.desc η x) = Φ.map Φ (r (fun _ => .plain 1) fun _ => k₀) id x := by
    refine Ch.ind' (by simp) (fun s e φ m => ?_) (by simp +contextual)
    obtain rfl | ⟨⟨t, c⟩, o⟩ := (sub.1 m).2
    · simp
    have it : IsInt X S a t := c _ (s.head_mem e) ▸ (o _ (s.head_mem e)).2.1
    rw [co.desc_of m, ηe c, i.map_of (sh m _), mp.map_of m, ← v.of_act ⟨⟨_, ParabolicAmalgam.shift_mem it⟩, rfl, H.one_mem⟩⁻¹ (mp.sub s e φ m), act, ρ, List.map_map, List.map_map]
    exact congrArg₂ _ (List.map_congr_left fun x m => by ext1 <;> simp [r, c x m]) (by simp [Aff.mv])
  have comm (x) : d (Φ.desc η x) = Φ.desc η (d x) := left.injective (by rw [← (i.isHom w v).comm, right, right, (mp.isHom v v).comm])
  exact ⟨fun x y _ e => ⟨Φ.desc η y, by rw [comm, e, left]⟩, fun y c => ⟨Φ.desc η y, (all.cycle c).imp fun z e => ⟨by rw [comm, c, map_zero], (right y).trans e⟩⟩⟩

theorem tate_fib (pos : n ≠ 0) [Fintype H] [IsCyclic H] (P : Per R)
    (ins : ∀ k f, (inside n X S χ H).IsCocycle (chS (χ.comp (toH S)) H) f id (deg K * n) (fun s => val S a κ (s.map (fibreVertex k))) →
      IsQuasiIsomorphism (P.map ((inside n X S χ H).cap (chS (χ.comp (toH S)) H) id (deg K * n) fun s => val S a κ (s.map (fibreVertex k))))) :
    IsQuasiIsomorphism (P.map ((fib X S χ a H .univ).cap (chS (χ.comp (toH S)) H) AmalgamVertex.u (deg K * n) (val S a κ))) := by
  have w : (chS (χ.comp (toH S)) H).Valid := valid_chS
  have v := fib_valid X S χ a H
  have ml := mid_le X S χ a H
  have h (T) := fib_cocycle χ a H T lev κ
  have qm {T k₀} (low : IsLeast T k₀) (con : T.OrdConnected) : IsQuasiIsomorphism (P.map ((mid X S χ a H T).cap (chS (χ.comp (toH S)) H) AmalgamVertex.u (deg K * n) (val S a κ))) := by
    obtain ⟨j, i, q⟩ := inside_mid χ a lev ch le low con
    have u := inside_valid n X S χ H
    have c := ((ml T).pull (h T) w).1
    obtain ⟨k, e⟩ := pull i c u (ml T).left w
    have hi := i.isHom u (ml T).left
    refine .of_comp_right ?_ (P.qis q hi u.isDifferentialGraded₂ (ml T).left.isDifferentialGraded₂) (P.hom (c.isHom (ml T).left w).comm) (P.hom hi.comm)
    exact (congrArg (fun f => IsQuasiIsomorphism (P.map f)) e).mpr (ins k₀ _ k)
  have qe (b) := P.qis (quasiIso_cap_chS_of_isCyclic ParabolicAmalgam.uni_valid (fib_cocycle χ a · {endPos n b} lev κ) (le.trans (units_le a lev)) (by
    rw [show above ⊥ (fibGrp X S a) (toU X S a) = (Aff.levi.comp (grp X S a).subtype).ker from Subgroup.ext fun γ => (Prod.ext_iff (x := γ.1.m) (y := 1)).symm]
    exact isTrace_val χ a κ lev (ch ▸ .zero) pos b)) ((h _).isHom (v _) w) (v _).isDifferentialGraded₂ w.isDifferentialGraded₂
  have es (b) : IsSub (fib X S χ a H .univ).act (AtEnd b) := ⟨fun _ _ => ParabolicAmalgam.atEnd_mono, fun _ _ => ParabolicAmalgam.atEnd_move.2⟩
  have l := cut_le (v .univ) ((es false).or (flat_sub X S χ a H .univ)) (es false)
  have ok (b s) : Ok X S a {endPos n b} s ↔ AtEnd b s ∧ Ok X S a .univ s :=
    ⟨fun h => ⟨fun x m => (h x m).1, fun x m => ⟨trivial, (h x m).2⟩⟩, fun h x m => ⟨h.1 x m, (h.2 x m).2⟩⟩
  have dis (s : List (AmalgamVertex n K)) (e : s ≠ []) (t : AtEnd true s) : ¬ AtEnd false s := fun f =>
    pos (congrArg Fin.val ((t _ (s.head_mem e)).symm.trans (f _ (s.head_mem e))))
  refine glue P (h _) w l.left (v _) (es true) (ml {endPos n true}) ⟨(ml _).left, rfl, rfl, fun s e t => by simp [ok, t, dis s e t], ?_⟩
    ⟨v _, rfl, rfl, ?_, ?_⟩ (fun s t => ?main) (qm isLeast_singleton inferInstance) (qe true)
    (glue P (l.pull (h _) w).1 w (ml .univ).left l.left (es false) (ml {endPos n false}) ⟨(ml _).left, rfl, rfl, ?_, ?_⟩ ⟨v _, rfl, rfl, ?_, ?_⟩ ?_
      (qm isLeast_singleton inferInstance) (qe false) (qm isLeast_univ inferInstance))
  case main =>
    by_cases f : AtEnd false s
    · simp [f]
    refine ⟨?_, by ext; simp [f, t, supp, funext_iff]⟩
    by_cases o : Ok X S a .univ s
    · obtain ⟨y, my, -⟩ := not_forall₂.1 f
      exact if_pos (.inr ⟨y.t, fun x m => Prod.ext (((o x m).2.2 y my).2.1.resolve_right t) (((o x m).2.2 y my).2.2.resolve_right f)⟩)
    · simp [o]
  all_goals simp +contextual [ok]

end ArtinAllFields.Zeta.Tate
