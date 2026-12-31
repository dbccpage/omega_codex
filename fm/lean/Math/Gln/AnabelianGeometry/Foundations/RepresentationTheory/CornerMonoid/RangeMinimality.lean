import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Hypotheses
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.CornerGroup
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.FactorialPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def WordRepeat (n : ℕ) (u : List Sg) : List Sg := (List.replicate n u).flatten

theorem wordOperator_wordRepeat (Md : Model W p Sg) (κ : ℕ) (u : List Sg) :
    ∀ n, Md.ModelWordOperator κ (WordRepeat n u) = Md.ModelWordOperator κ u ^ n
  | 0 => by simp [WordRepeat, Model.ModelWordOperator]
  | n + 1 => by
    rw [WordRepeat, List.replicate_succ, List.flatten_cons, lattice_wordOperator_append, ← WordRepeat,
      wordOperator_wordRepeat Md κ u n, pow_succ]

theorem wordRepeat_ne (n : ℕ) (hn : 1 ≤ n) (u : List Sg) (hu : u ≠ []) : WordRepeat n u ≠ [] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [WordRepeat, List.replicate_succ, List.flatten_cons]
  simp [hu]

theorem wordRepeat_mem (n : ℕ) (u : List Sg) (d : Sg) (hd : d ∈ WordRepeat n u) : d ∈ u := by
  rw [WordRepeat, List.mem_flatten] at hd
  obtain ⟨l, hl, hdl⟩ := hd
  rw [(List.mem_replicate.1 hl).2] at hdl
  exact hdl

theorem wordRepeat_map {Sg' : Type} (f : Sg → Sg') (n : ℕ) (u : List Sg) :
    (WordRepeat n u).map f = WordRepeat n (u.map f) := by
  rw [WordRepeat, WordRepeat, List.map_flatten, List.map_replicate]

theorem surjOn_wordOperator_level_one (Md : Model W p Sg) (Lr : Submodule (PowerQuotientRing W p 1) (Md.A 1)) (Sv : Set Sg)
    (hb : ∀ d ∈ Sv, Set.BijOn (Md.T d 1) Lr Lr) (u : List Sg) (hu : ∀ d ∈ u, d ∈ Sv) :
    Set.SurjOn (Md.ModelWordOperator 1 u) Lr Lr := by
  induction u using List.reverseRecOn with
  | nil =>
    intro y hy
    exact ⟨y, hy, by simp [Model.ModelWordOperator]⟩
  | append_singleton u d ih =>
    have h1 := ih (fun d' hd' => hu d' (List.mem_append_left _ hd'))
    have h2 := (hb d (hu d (by simp))).surjOn
    have : Md.ModelWordOperator 1 (u ++ [d]) = Md.T d 1 * Md.ModelWordOperator 1 u := by
      rw [lattice_wordOperator_append]; simp [Model.ModelWordOperator]
    rw [this, Module.End.coe_mul]
    exact h2.comp h1

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} [NeZero (qq X)]

def LetterLiftAt (j : Fin X.J) (d : SiV X) : LetterTuple X := fun i => match i with
  | Sum.inl jw => if jw.1 = j then d jw.2 else ConstantTopLetter (X := X) (Sum.inl jw)
  | Sum.inr t => ConstantTopLetter (X := X) (Sum.inr t)

def LetterLiftOff (j : Fin X.J) (d : SiV X) : LetterTuple X := fun i => match i with
  | Sum.inl jw => if jw.1 = j then ConstantTopLetter (X := X) (Sum.inl jw) else d jw.2
  | Sum.inr t => ConstantTopLetter (X := X) (Sum.inr t)

theorem letterLiftAt_j (j : Fin X.J) (d : SiV X) : prj X j (LetterLiftAt j d) = d := by
  funext w; simp [prj, LetterLiftAt]

theorem letterLiftAt_o (j j' : Fin X.J) (h : j' ≠ j) (d : SiV X) :
    prj X j' (LetterLiftAt j d) = prj X j' (ConstantTopLetter (X := X)) := by
  funext w; simp [prj, LetterLiftAt, h]

theorem letterLiftOff_j (j : Fin X.J) (d : SiV X) :
    prj X j (LetterLiftOff j d) = prj X j (ConstantTopLetter (X := X)) := by
  funext w; simp [prj, LetterLiftOff]

theorem letterLiftOff_o (j j' : Fin X.J) (h : j' ≠ j) (d : SiV X) : prj X j' (LetterLiftOff j d) = d := by
  funext w; simp [prj, LetterLiftOff, h]

theorem letterLiftAt_mem (j : Fin X.J) (d : SiV X) (hd : d ∈ GapLetters X) : LetterLiftAt j d ∈ Slj X j := by
  refine ⟨by rw [letterLiftAt_j]; exact hd, fun j' hj' => ?_⟩
  rw [letterLiftAt_o j j' hj']
  exact (constantTopLetter_mem j).2 j' hj'

theorem letterLiftOff_mem (j : Fin X.J) (d : SiV X) (hd : d ∈ BackgroundLetterSet X) : LetterLiftOff j d ∈ Slj X j := by
  refine ⟨by rw [letterLiftOff_j]; exact (constantTopLetter_mem j).1, fun j' hj' => ?_⟩
  rw [letterLiftOff_o j j' hj']
  exact hd

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la)

theorem jointTargetComponent_pow {κ : ℕ} (x : JointLevelMonoid Md Mu Mt Mv G PP κ) (j' : Fin X.J) :
    ∀ n, JointTargetComponent (x ^ n) j' = JointTargetComponent x j' ^ n
  | 0 => rfl
  | n + 1 => by rw [pow_succ, jointTargetComponent_mul, Pi.mul_apply, jointTargetComponent_pow x j' n, pow_succ]

theorem range_minRankIdempotent_le_map_range [NeZero (qq X)] (j j' : Fin X.J) (z : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ)
    (hz : FFa (JointWordImage H) (Slj X j) z) :
    LinearMap.range (JointTargetComponent (MinRankIdempotent H j 1) j') ≤
      (LinearMap.range (JointTargetComponent (z 1) j')).map (JointTargetComponent (MinRankIdempotent H j 1) j') := by
  obtain ⟨he, hee, -⟩ := minRankIdempotent_spec H j
  have hG := isMinimalIdempotentFamily_minRankIdempotent H j
  set e := MinRankIdempotent H j
  set g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ := fun κ => e κ * z κ * e κ with hgdef
  have hg : FFa (JointWordImage H) (Slj X j) g :=
    FinitePowFactorialPeriod.FFa_mul_of_FFa _ _ hG.1 _ _ (FinitePowFactorialPeriod.FFa_mul_of_FFa _ _ hG.1 _ _ he hz) he
  have hgu : ∀ κ, e κ * g κ * e κ = g κ := fun κ => by
    simp only [hgdef]
    rw [show e κ * (e κ * z κ * e κ) * e κ = (e κ * e κ) * z κ * (e κ * e κ) by simp only [mul_assoc],
      hee κ]
  haveI := H.fin
  obtain ⟨N₀, hN⟩ := eventually_pow_factorial_eq_minimalIdempotent hG g hg hgu 1
  have h1 := hN N₀ le_rfl
  obtain ⟨m, hm⟩ : ∃ m, Nat.factorial N₀ = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos N₀)).symm⟩
  rw [hm] at h1
  have hE := congrFun (congrArg JointTargetComponent h1) j'
  rw [jointTargetComponent_pow] at hE
  simp only [hgdef, jointTargetComponent_mul, Pi.mul_apply] at hE
  set E := JointTargetComponent (e 1) j'
  set Z := JointTargetComponent (z 1) j'
  rintro _ ⟨y, rfl⟩
  refine ⟨Z (E (((E * Z * E) ^ m) y)), ⟨_, rfl⟩, ?_⟩
  conv_rhs => rw [← hE]
  rw [pow_succ' (E * Z * E) m]
  rfl

end

end Hzk
end G
end PadicSections
