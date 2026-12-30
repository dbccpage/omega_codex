import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSumLemmas
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.BoundedPairings
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeanWeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top Pair
variable {k : Type} [Field k] [NumberField k]

def HasSatakeParameterAt (v : Pl k) (g : Form k) : Prop := ∃ a, Sat v g.φ a
def sat (g : Form k) : Sys k := fun v => if h : HasSatakeParameterAt v g then h.choose else 0
def sy (A : Multiset (Form k)) : Sys k := fun v => A.bind (sat · v)
def Sim (g h : Form k) : Prop := sat g =ᶠ[cofinite] sat h

theorem HasSatakeParameterAt.sat {v : Pl k} {g : Form k} (h : HasSatakeParameterAt v g) : Sat v g.φ (sat g v) := by
  rw [FunctorialLifts₂.sat, dif_pos h]; exact h.choose_spec
theorem sat_eq {v : Pl k} {g : Form k} {a} (h : Sat v g.φ a) : sat g v = a := satake_uniqueness k g v _ _ (HasSatakeParameterAt.sat ⟨a, h⟩) h
theorem sy_cons_eq_sat_add (g : Form k) (A : Multiset (Form k)) : sy (g ::ₘ A) = sat g + sy A := funext fun _ => Multiset.cons_bind ..
theorem system_add_multiset (A B : Multiset (Form k)) (v : Pl k) : sy (A + B) v = sy A v + sy B v := Multiset.add_bind ..
theorem sy_map_univ_eq_sum_sat {r : ℕ} (f : Fin r → Form k) (v : Pl k) : sy (Finset.univ.val.map f) v = ∑ i, sat (f i) v := by
  rw [sy, Multiset.bind_map]; rfl

theorem exists_unitary_isobaric_sum₂ (A : Multiset (Form k)) : ∃ Y : RealIsobaricSum k, Y.Unitary ∧ ∀ v, (∀ g ∈ A, HasSatakeParameterAt v g) → Y.HasIsobaricSatakeParameters v (sy A v) := by
  induction A using Quotient.inductionOn with | h l => ?_
  refine ⟨⟨l.length, l.get, 0⟩, fun _ => rfl, fun v h => ⟨fun i => sat (l.get i) v, fun i => (h _ (List.get_mem l i)).sat, ?_⟩⟩
  have := sy_map_univ_eq_sum_sat l.get v
  rw [Fin.univ_val_map, List.ofFn_get] at this
  simpa using this

theorem members {Y : RealIsobaricSum k} (u : Y.Unitary) {v : Pl k} {a} (h : Y.HasIsobaricSatakeParameters v a) : (∀ g ∈ Finset.univ.val.map Y.f, HasSatakeParameterAt v g) ∧ sy (Finset.univ.val.map Y.f) v = a := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hg
    exact ⟨_, hb i⟩
  · rw [sy_map_univ_eq_sum_sat]
    exact Finset.sum_congr rfl fun i _ => by simp [u i, sat_eq (hb i)]

variable (M : PlaceMeanRules k) (ur : Main.Unramified k)
include ur

theorem norm_eq_one_of_mem_sy {A : Multiset (Form k)} {v : Pl k} (h : ∀ g ∈ A, HasSatakeParameterAt v g) : ∀ z ∈ sy A v, ‖z‖ = 1 := fun z hz => by
  obtain ⟨g, hg, hz⟩ := Multiset.mem_bind.1 hz
  exact ur g v _ (h g hg).sat z hz

include M

theorem pair {g h : Form k} (eg : Eigen g) (eh : Eigen h) : Bd (tr (sat g)) ∧ HasMeanInnerProduct (tr (sat g)) (tr (sat h)) (if Sim g h then 1 else 0) ∧
    (Sim g h → ∀ v, HasSatakeParameterAt v g → HasSatakeParameterAt v h → sat g v = sat h v) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl k), ∀ v, v ∉ S ↔ HasSatakeParameterAt v g ∧ HasSatakeParameterAt v h := ⟨(eventually_cofinite.1 (eg.and eh)).toFinset, fun v => by
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not, HasSatakeParameterAt]⟩
  have cg : IsUnimodularCuspidalOff S (sat g) := ⟨⟨g, fun v hv => ((hS v).1 hv).1.sat⟩, fun v hv => ur g v _ ((hS v).1 hv).1.sat⟩
  have ch : IsUnimodularCuspidalOff S (sat h) := ⟨⟨h, fun v hv => ((hS v).1 hv).2.sat⟩, fun v hv => ur h v _ ((hS v).1 hv).2.sat⟩
  have b := M.tm _ cg.tm
  have e : Sim g h → EqOff S (sat g) (sat h) := fun s => by_contra fun n => by
    have := unique (congr M b b .rfl (s.mono fun v hv => congrArg Multiset.sum hv) (cg.ip M cg)) (cg.ip M ch)
    rw [if_pos (show EqOff S (sat g) (sat g) from fun _ _ => rfl), if_neg n] at this
    exact one_ne_zero this
  refine ⟨b, ?_, fun s v h1 h2 => e s v ((hS v).2 ⟨h1, h2⟩)⟩
  convert cg.ip M ch using 2
  exact ⟨e, (ev_notMem S).mono⟩

theorem count {g : Form k} (eg : Eigen g) (B : Multiset (Form k)) (hB : ∀ h ∈ B, Eigen h) : Bd (tr (sy B)) ∧ HasMeanInnerProduct (tr (sat g)) (tr (sy B)) (B.countP (Sim g) : ℕ) := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨bd_const 0, by rw [Multiset.countP_zero, Nat.cast_zero]; exact hasDirichletMean_zero_of_eventually_zero (.of_forall fun v => by simp [tr, sy])⟩
  | cons h B ih =>
    obtain ⟨b, i⟩ := ih fun x hx => hB x (Multiset.mem_cons_of_mem hx)
    have eh := hB h (Multiset.mem_cons_self _ _)
    have bh := (pair M ur eh eh).1
    have t : tr (sy (h ::ₘ B)) = tr (sy B) + tr (sat h) := funext fun v => by simp [sy_cons_eq_sat_add, tr, add_comm]
    rw [t, Multiset.countP_cons]
    exact ⟨bd_add b bh, by simpa using add_r M (pair M ur eg eg).1 b bh i (pair M ur eg eh).2.1⟩

theorem cancel (A B : Multiset (Form k)) (hA : ∀ h ∈ A, Eigen h) (hB : ∀ h ∈ B, Eigen h) (e : sy A =ᶠ[cofinite] sy B) : Multiset.Rel Sim A B := by
  have key : ∀ A B : Multiset (Form k), (∀ h ∈ A, Eigen h) → (∀ h ∈ B, Eigen h) → sy A =ᶠ[cofinite] sy B → ∀ g ∈ A, ∃ h ∈ B, Sim g h := fun A B hA hB e g hg => by
    have eg := hA g hg
    have := unique (congr M (pair M ur eg eg).1 (count M ur eg A hA).1 .rfl (e.mono fun v hv => congrArg Multiset.sum hv) (count M ur eg A hA).2) (count M ur eg B hB).2
    exact Multiset.countP_pos.1 (Nat.cast_injective this ▸ Multiset.countP_pos.2 ⟨g, hg, .rfl⟩)
  induction A using Multiset.induction_on generalizing B with
  | empty => exact Multiset.rel_zero_left.2 (Multiset.eq_zero_of_forall_notMem fun g hg => by simpa using key _ _ hB hA e.symm g hg)
  | cons g A ih =>
    obtain ⟨h, hh, s⟩ := key _ _ hA hB e g (Multiset.mem_cons_self _ _)
    obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh
    refine .cons s (ih B (fun x hx => hA x (Multiset.mem_cons_of_mem hx)) (fun x hx => hB x (Multiset.mem_cons_of_mem hx)) ((e.and s).mono fun v ⟨h1, h2⟩ => ?_))
    rw [sy_cons_eq_sat_add, sy_cons_eq_sat_add, Pi.add_apply, Pi.add_apply, h2] at h1
    exact add_left_cancel h1

theorem rel_eq {A B : Multiset (Form k)} (r : Multiset.Rel Sim A B) {v : Pl k} (hA : ∀ h ∈ A, Eigen h ∧ HasSatakeParameterAt v h) (hB : ∀ h ∈ B, Eigen h ∧ HasSatakeParameterAt v h) : sy A v = sy B v := by
  induction r with
  | zero => rfl
  | cons s _ ih =>
    have a := hA _ (Multiset.mem_cons_self _ _)
    have b := hB _ (Multiset.mem_cons_self _ _)
    rw [sy_cons_eq_sat_add, sy_cons_eq_sat_add, Pi.add_apply, Pi.add_apply, (pair M ur a.1 b.1).2.2 s v a.2 b.2,
      ih (fun x hx => hA x (Multiset.mem_cons_of_mem hx)) fun x hx => hB x (Multiset.mem_cons_of_mem hx)]

end GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂
