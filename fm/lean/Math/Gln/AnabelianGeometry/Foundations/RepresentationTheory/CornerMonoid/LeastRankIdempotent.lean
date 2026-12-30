import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.FiniteLevelMonoid
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.MinimalIdempotentFamily
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.PeriodicPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type}
  (hd : Md.IsNonemptyWordModel) (hu : Mu.IsNonemptyWordModel) (ht : Mt.IsNonemptyWordModel) (hv : Mv.IsNonemptyWordModel)
  (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ)
  (hch : ∀ g d, ch g d ^ (qq X - 1) = 1) (hla : ∀ P d, la P d ^ (qq X - 1) = 1)

theorem wordClosure_first_component (Sl : Set (LetterTuple X)) (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ)
    (hg : FFa (JointLevelWordImage hd hu ht hv ch la hch hla) Sl g) : IsWordEndomorphismFamily Md Sl (fun κ => JointFirstComponent (g κ)) := by
  intro κ₀
  obtain ⟨u, h0, hS, hE⟩ := hg κ₀
  exact ⟨u, h0, hS, fun κ hκ y => by show ((JointFirstComponent (g κ) y : Md.L κ) : Md.A κ) = _; rw [hE κ hκ]; rfl⟩

theorem wordClosure_second_component (Sl : Set (LetterTuple X)) (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ)
    (hg : FFa (JointLevelWordImage hd hu ht hv ch la hch hla) Sl g) : IsWordEndomorphismFamily Mu Sl (fun κ => JointSecondComponent (g κ)) := by
  intro κ₀
  obtain ⟨u, h0, hS, hE⟩ := hg κ₀
  exact ⟨u, h0, hS, fun κ hκ y => by show ((JointSecondComponent (g κ) y : Mu.L κ) : Mu.A κ) = _; rw [hE κ hκ]; rfl⟩

theorem wordClosure_third_component (Sl : Set (LetterTuple X)) (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ)
    (hg : FFa (JointLevelWordImage hd hu ht hv ch la hch hla) Sl g) : IsWordEndomorphismFamily Mt Sl (fun κ => JointThirdComponent (g κ)) := by
  intro κ₀
  obtain ⟨u, h0, hS, hE⟩ := hg κ₀
  exact ⟨u, h0, hS, fun κ hκ y => by show ((JointThirdComponent (g κ) y : Mt.L κ) : Mt.A κ) = _; rw [hE κ hκ]; rfl⟩

theorem wordClosure_target_component (Sl : Set (LetterTuple X)) (j' : Fin X.J) (Sv : Set (SiV X))
    (hSv : ∀ d ∈ Sl, prj X j' d ∈ Sv) (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ)
    (hg : FFa (JointLevelWordImage hd hu ht hv ch la hch hla) Sl g) :
    IsWordEndomorphismFamily Mv Sv (fun κ => JointTargetComponent (g κ) j') := by
  intro κ₀
  obtain ⟨u, h0, hS, hE⟩ := hg κ₀
  refine ⟨u.map (prj X j'), by simpa using h0, ?_, fun κ hκ y => ?_⟩
  · intro d hdm
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hdm
    exact hSv d' (hS d' hd')
  · show ((JointTargetComponent (g κ) j' y : Mv.L κ) : Mv.A κ) = _
    rw [hE κ hκ]; rfl

def LevelOneTotalRank (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ) : ℕ :=
  Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointFirstComponent (g 1))) +
  Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointSecondComponent (g 1))) +
  Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointThirdComponent (g 1))) +
  ∑ j' : Fin X.J, Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (JointTargetComponent (g 1) j'))

def ConstantTopLetter [NeZero (qq X)] : LetterTuple X := fun _ => ⟨qq X - 1, by
  have := NeZero.ne (qq X); omega⟩

theorem constantTopLetter_mem [NeZero (qq X)] (j : Fin X.J) : ConstantTopLetter (X := X) ∈ Slj X j := by
  refine ⟨?_, fun j' _ => ?_⟩
  · right; right; right
    exact ⟨rfl, rfl, rfl⟩
  · right; right
    exact ⟨rfl, rfl⟩

theorem exists_idempotent_wordClosure_levelOneTotalRank [NeZero (qq X)] [∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)] (j : Fin X.J) :
    ∃ n, ∃ e : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ, FFa (JointLevelWordImage hd hu ht hv ch la hch hla) (Slj X j) e ∧
      (∀ κ, e κ * e κ = e κ) ∧ LevelOneTotalRank e = n := by
  have h4 := (FinitePowFactorialPeriod.idempotent_periodic_powers (LetterTuple X) (JointLevelMonoid Md Mu Mt Mv G PP) (JointLevelWordImage hd hu ht hv ch la hch hla)
    (jointLevelWordImage_append hd hu ht hv ch la hch hla) (Slj X j))
  obtain ⟨e, he, hee, -⟩ := h4.2.2.2 _ (h4.1 [ConstantTopLetter] (by simp)
    (fun d hd => by rw [List.mem_singleton.1 hd]; exact constantTopLetter_mem j))
  exact ⟨_, e, he, hee, rfl⟩

theorem group_eq_one_of_mul_self_eq {Mg : Type} [Group Mg] (x : Mg) (h : x * x = x) : x = 1 := mul_eq_left.1 h

variable (hfw : ∀ κ, 1 ≤ κ → Finite (Wkk X om κ) ∧ IsLocalRing (Wkk X om κ))
  (hf0 : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ))

include hfw hf0 in
theorem idempotent_eq_of_levelOneTotalRank_le (Sl : Set (LetterTuple X)) (e f : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ)
    (he : FFa (JointLevelWordImage hd hu ht hv ch la hch hla) Sl e) (hee : ∀ κ, e κ * e κ = e κ)
    (hf : FFa (JointLevelWordImage hd hu ht hv ch la hch hla) Sl f) (hff : ∀ κ, f κ * f κ = f κ)
    (hef : ∀ κ, e κ * f κ = f κ) (hfe : ∀ κ, f κ * e κ = f κ) (hrk : LevelOneTotalRank e ≤ LevelOneTotalRank f) :
    f = e := by
  have c1 := fun κ => congrArg JointFirstComponent (hee κ)
  have c2 := fun κ => congrArg JointFirstComponent (hff κ)
  have c3 := fun κ => congrArg JointFirstComponent (hef κ)
  have c4 := fun κ => congrArg JointFirstComponent (hfe κ)
  have u1 := fun κ => congrArg JointSecondComponent (hee κ)
  have u2 := fun κ => congrArg JointSecondComponent (hff κ)
  have u3 := fun κ => congrArg JointSecondComponent (hef κ)
  have u4 := fun κ => congrArg JointSecondComponent (hfe κ)
  have t1 := fun κ => congrArg JointThirdComponent (hee κ)
  have t2 := fun κ => congrArg JointThirdComponent (hff κ)
  have t3 := fun κ => congrArg JointThirdComponent (hef κ)
  have t4 := fun κ => congrArg JointThirdComponent (hfe κ)
  have v1 := fun j' κ => congrFun (congrArg JointTargetComponent (hee κ)) j'
  have v2 := fun j' κ => congrFun (congrArg JointTargetComponent (hff κ)) j'
  have v3 := fun j' κ => congrFun (congrArg JointTargetComponent (hef κ)) j'
  have v4 := fun j' κ => congrFun (congrArg JointTargetComponent (hfe κ)) j'
  simp only [jointFirstComponent_mul, jointSecondComponent_mul, jointThirdComponent_mul, jointTargetComponent_mul, Pi.mul_apply] at c1 c2 c3 c4 u1 u2 u3 u4 t1 t2 t3 t4 v1 v2 v3 v4
  have sd := wordClosure_first_component hd hu ht hv ch la hch hla Sl
  have su := wordClosure_second_component hd hu ht hv ch la hch hla Sl
  have st := wordClosure_third_component hd hu ht hv ch la hch hla Sl
  have sv := fun j' => wordClosure_target_component hd hu ht hv ch la hch hla Sl j' Set.univ (fun _ _ => trivial)
  have ld := finrank_range_level_one_le_of_mul_eq Md hd hfw Sl _ _ (sd e he) (sd f hf) c1 c2 c3
  have lu := finrank_range_level_one_le_of_mul_eq Mu hu hfw Sl _ _ (su e he) (su f hf) u1 u2 u3
  have lt := finrank_range_level_one_le_of_mul_eq Mt ht hfw Sl _ _ (st e he) (st f hf) t1 t2 t3
  have lv := fun j' => finrank_range_level_one_le_of_mul_eq Mv hv hf0 Set.univ _ _ (sv j' e he) (sv j' f hf) (v1 j') (v2 j') (v3 j')
  have lsum := Finset.sum_le_sum (s := Finset.univ) (fun j' _ => lv j')
  unfold LevelOneTotalRank at hrk
  have ed : Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointFirstComponent (f 1))) =
      Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointFirstComponent (e 1))) := by omega
  have eu : Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointSecondComponent (f 1))) =
      Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointSecondComponent (e 1))) := by omega
  have et : Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointThirdComponent (f 1))) =
      Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointThirdComponent (e 1))) := by omega
  have esum : ∑ j' : Fin X.J, Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (JointTargetComponent (f 1) j')) =
      ∑ j' : Fin X.J, Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (JointTargetComponent (e 1) j')) := by omega
  have ev := (Finset.sum_eq_sum_iff_of_le (fun j' _ => lv j')).1 esum
  have fd := idempotent_eq_of_finrank_range_eq Md hd hfw Sl _ _ (sd e he) (sd f hf) c1 c2 c3 c4 ed
  have fu := idempotent_eq_of_finrank_range_eq Mu hu hfw Sl _ _ (su e he) (su f hf) u1 u2 u3 u4 eu
  have ft := idempotent_eq_of_finrank_range_eq Mt ht hfw Sl _ _ (st e he) (st f hf) t1 t2 t3 t4 et
  have fv := fun j' => idempotent_eq_of_finrank_range_eq Mv hv hf0 Set.univ _ _ (sv j' e he) (sv j' f hf) (v1 j') (v2 j')
    (v3 j') (v4 j') (ev j' (Finset.mem_univ _))
  funext κ
  apply jointLevelMonoid_ext
  · exact fd κ
  · exact fu κ
  · exact ft κ
  · funext j'; exact fv j' κ
  · funext g
    have a1 := congrFun (congrArg JointGroupCharacterComponent (hee κ)) g
    have a2 := congrFun (congrArg JointGroupCharacterComponent (hff κ)) g
    simp only [jointGroupCharacterComponent_mul, Pi.mul_apply] at a1 a2
    rw [group_eq_one_of_mul_self_eq _ a1, group_eq_one_of_mul_self_eq _ a2]
  · funext P
    have a1 := congrFun (congrArg JointPointCharacterComponent (hee κ)) P
    have a2 := congrFun (congrArg JointPointCharacterComponent (hff κ)) P
    simp only [jointPointCharacterComponent_mul, Pi.mul_apply] at a1 a2
    rw [group_eq_one_of_mul_self_eq _ a1, group_eq_one_of_mul_self_eq _ a2]

end

end Hzk
end G
end PadicSections
