import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.JointEndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.RankMonotone
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.FiniteMonoidFamilies

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
variable (Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
  (G PP : Type)

def JointLevelMonoid (κ : ℕ) : Type :=
  (Md.L κ →ₗ[Wkk X om κ] Md.L κ) × (Mu.L κ →ₗ[Wkk X om κ] Mu.L κ) × (Mt.L κ →ₗ[Wkk X om κ] Mt.L κ) ×
  (Fin X.J → (Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ)) × (G → rootsOfUnity (qq X - 1) (WittRingOfSource X om)) ×
  (PP → rootsOfUnity (qq X - 1) (WittRingOfSource X om))

instance JointLevelMonoid_monoid (κ : ℕ) : Monoid (JointLevelMonoid Md Mu Mt Mv G PP κ) := by
  unfold JointLevelMonoid; infer_instance

instance JointLevelMonoid_top (κ : ℕ) : TopologicalSpace (JointLevelMonoid Md Mu Mt Mv G PP κ) := ⊥

instance JointLevelMonoid_disc (κ : ℕ) : DiscreteTopology (JointLevelMonoid Md Mu Mt Mv G PP κ) := ⟨rfl⟩

variable {Md Mu Mt Mv G PP}

def JointFirstComponent {κ : ℕ} (x : JointLevelMonoid Md Mu Mt Mv G PP κ) : Md.L κ →ₗ[Wkk X om κ] Md.L κ := Prod.fst x
def JointSecondComponent {κ : ℕ} (x : JointLevelMonoid Md Mu Mt Mv G PP κ) : Mu.L κ →ₗ[Wkk X om κ] Mu.L κ := x.2.1
def JointThirdComponent {κ : ℕ} (x : JointLevelMonoid Md Mu Mt Mv G PP κ) : Mt.L κ →ₗ[Wkk X om κ] Mt.L κ := x.2.2.1
def JointTargetComponent {κ : ℕ} (x : JointLevelMonoid Md Mu Mt Mv G PP κ) : Fin X.J → (Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) :=
  x.2.2.2.1
def JointGroupCharacterComponent {κ : ℕ} (x : JointLevelMonoid Md Mu Mt Mv G PP κ) : G → rootsOfUnity (qq X - 1) (WittRingOfSource X om) :=
  x.2.2.2.2.1
def JointPointCharacterComponent {κ : ℕ} (x : JointLevelMonoid Md Mu Mt Mv G PP κ) : PP → rootsOfUnity (qq X - 1) (WittRingOfSource X om) :=
  x.2.2.2.2.2

def JointLevelMonoidMk {κ : ℕ} (a : Md.L κ →ₗ[Wkk X om κ] Md.L κ) (b : Mu.L κ →ₗ[Wkk X om κ] Mu.L κ)
    (c : Mt.L κ →ₗ[Wkk X om κ] Mt.L κ) (d : Fin X.J → (Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ))
    (x : G → rootsOfUnity (qq X - 1) (WittRingOfSource X om)) (y : PP → rootsOfUnity (qq X - 1) (WittRingOfSource X om)) :
    JointLevelMonoid Md Mu Mt Mv G PP κ := (a, b, c, d, x, y)

theorem jointLevelMonoid_ext {κ : ℕ} (x y : JointLevelMonoid Md Mu Mt Mv G PP κ) (h1 : JointFirstComponent x = JointFirstComponent y)
    (h2 : JointSecondComponent x = JointSecondComponent y) (h3 : JointThirdComponent x = JointThirdComponent y) (h4 : JointTargetComponent x = JointTargetComponent y)
    (h5 : JointGroupCharacterComponent x = JointGroupCharacterComponent y) (h6 : JointPointCharacterComponent x = JointPointCharacterComponent y) : x = y :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (Prod.ext h5 h6))))

section
variable {κ : ℕ} (x y : JointLevelMonoid Md Mu Mt Mv G PP κ)
theorem jointFirstComponent_mul : JointFirstComponent (x * y) = JointFirstComponent x * JointFirstComponent y := rfl
theorem jointSecondComponent_mul : JointSecondComponent (x * y) = JointSecondComponent x * JointSecondComponent y := rfl
theorem jointThirdComponent_mul : JointThirdComponent (x * y) = JointThirdComponent x * JointThirdComponent y := rfl
theorem jointTargetComponent_mul : JointTargetComponent (x * y) = JointTargetComponent x * JointTargetComponent y := rfl
theorem jointGroupCharacterComponent_mul : JointGroupCharacterComponent (x * y) = JointGroupCharacterComponent x * JointGroupCharacterComponent y := rfl
theorem jointPointCharacterComponent_mul : JointPointCharacterComponent (x * y) = JointPointCharacterComponent x * JointPointCharacterComponent y := rfl
end

theorem jointLevelMonoid_fin (hd : Md.IsNonemptyWordModel) (hu : Mu.IsNonemptyWordModel) (ht : Mt.IsNonemptyWordModel) (hv : Mv.IsNonemptyWordModel) [Finite G] [Finite PP]
    [NeZero (qq X - 1)] (κ : ℕ) [Finite (Wkk X om κ)] [Finite (PowerQuotientRing W0 (p : W0) κ)] :
    Finite (JointLevelMonoid Md Mu Mt Mv G PP κ) := by
  have := finite_model_lattice_end Md hd κ
  have := finite_model_lattice_end Mu hu κ
  have := finite_model_lattice_end Mt ht κ
  have := finite_model_lattice_end Mv hv κ
  unfold JointLevelMonoid
  infer_instance

theorem chw_mem_rootsOfUnity {Gg : Type} (ch : Gg → LetterTuple X → (WittRingOfSource X om)ˣ) (g : Gg) (u : List (LetterTuple X))
    (h : ∀ d, ch g d ^ (qq X - 1) = 1) : wordCharacterProduct ch g u ∈ rootsOfUnity (qq X - 1) (WittRingOfSource X om) := by
  rw [mem_rootsOfUnity]
  unfold wordCharacterProduct
  induction u with
  | nil => simp
  | cons d u ih => rw [List.map_cons, List.prod_cons, mul_pow, h d, ih, one_mul]

theorem chw_append_eq_mul_rev {Gg : Type} (ch : Gg → LetterTuple X → (WittRingOfSource X om)ˣ) (g : Gg) (u v : List (LetterTuple X)) :
    wordCharacterProduct ch g (u ++ v) = wordCharacterProduct ch g v * wordCharacterProduct ch g u := by
  unfold wordCharacterProduct
  rw [List.map_append, List.prod_append, mul_comm]

variable (hd : Md.IsNonemptyWordModel) (hu : Mu.IsNonemptyWordModel) (ht : Mt.IsNonemptyWordModel) (hv : Mv.IsNonemptyWordModel)
  (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ)
  (hch : ∀ g d, ch g d ^ (qq X - 1) = 1) (hla : ∀ P d, la P d ^ (qq X - 1) = 1)

def JointLevelWordImage (κ : ℕ) (u : List (LetterTuple X)) : JointLevelMonoid Md Mu Mt Mv G PP κ :=
  JointLevelMonoidMk (LatticeWordOperator Md hd κ u) (LatticeWordOperator Mu hu κ u) (LatticeWordOperator Mt ht κ u)
    (fun j' => LatticeWordOperator Mv hv κ (u.map (prj X j')))
    (fun g => ⟨wordCharacterProduct ch g u, chw_mem_rootsOfUnity ch g u (hch g)⟩)
    (fun P => ⟨wordCharacterProduct la P u, chw_mem_rootsOfUnity la P u (hla P)⟩)

theorem jointLevelWordImage_append (κ : ℕ) (u v : List (LetterTuple X)) :
    JointLevelWordImage hd hu ht hv ch la hch hla κ (u ++ v) =
      JointLevelWordImage hd hu ht hv ch la hch hla κ v * JointLevelWordImage hd hu ht hv ch la hch hla κ u := by
  apply jointLevelMonoid_ext
  · exact latticeWordOperator_append Md hd κ u v
  · exact latticeWordOperator_append Mu hu κ u v
  · exact latticeWordOperator_append Mt ht κ u v
  · funext j'
    show LatticeWordOperator Mv hv κ ((u ++ v).map (prj X j')) = _
    rw [List.map_append]
    exact latticeWordOperator_append Mv hv κ _ _
  · funext g
    exact Subtype.ext (chw_append_eq_mul_rev ch g u v)
  · funext P
    exact Subtype.ext (chw_append_eq_mul_rev la P u v)

def ToJointFamily (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ) : JointEndomorphismFamily X om Md Mu Mt Mv G PP where
  Bd κ := JointFirstComponent (g κ)
  Bu κ := JointSecondComponent (g κ)
  Bt κ := JointThirdComponent (g κ)
  TargetEndomorphism j κ := JointTargetComponent (g κ) j
  cg x := (JointGroupCharacterComponent (g 0) x : (WittRingOfSource X om)ˣ)
  cp P := (JointPointCharacterComponent (g 0) P : (WittRingOfSource X om)ˣ)

theorem toJointFamily_mul (g g' : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ) :
    ToJointFamily (fun κ => g κ * g' κ) = (ToJointFamily g).mul (ToJointFamily g') := rfl

theorem jointLevelMonoid_isInJointWordClosure (Sl : Set (LetterTuple X)) (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ)
    (hg : FFa (JointLevelWordImage hd hu ht hv ch la hch hla) Sl g) : IsInJointWordClosure ch la Sl (ToJointFamily g) := by
  intro κ₀
  obtain ⟨u, hu0, hS, hE⟩ := hg κ₀
  refine ⟨u, hu0, hS, fun x => ?_, fun P => ?_, fun κ hκ => ⟨fun y => ?_, fun y => ?_, fun y => ?_,
    fun j' y => ?_⟩⟩
  · show ((JointGroupCharacterComponent (g 0) x : _) : (WittRingOfSource X om)ˣ) = wordCharacterProduct ch x u
    rw [hE 0 (Nat.zero_le _)]; rfl
  · show ((JointPointCharacterComponent (g 0) P : _) : (WittRingOfSource X om)ˣ) = wordCharacterProduct la P u
    rw [hE 0 (Nat.zero_le _)]; rfl
  · show ((JointFirstComponent (g κ) y : Md.L κ) : Md.A κ) = _
    rw [hE κ hκ]; rfl
  · show ((JointSecondComponent (g κ) y : Mu.L κ) : Mu.A κ) = _
    rw [hE κ hκ]; rfl
  · show ((JointThirdComponent (g κ) y : Mt.L κ) : Mt.A κ) = _
    rw [hE κ hκ]; rfl
  · show ((JointTargetComponent (g κ) j' y : Mv.L κ) : Mv.A κ) = _
    rw [hE κ hκ]; rfl

theorem exists_toJointFamily_eq_of_isInJointWordClosure (Sl : Set (LetterTuple X)) (B : JointEndomorphismFamily X om Md Mu Mt Mv G PP) (hB : IsInJointWordClosure ch la Sl B) :
    ∃ g, FFa (JointLevelWordImage hd hu ht hv ch la hch hla) Sl g ∧ ToJointFamily g = B := by
  obtain ⟨u0, -, -, hc0, hp0, -⟩ := hB 0
  have mc : ∀ x, B.cg x ∈ rootsOfUnity (qq X - 1) (WittRingOfSource X om) := fun x => by
    rw [hc0 x]; exact chw_mem_rootsOfUnity ch x u0 (hch x)
  have mp : ∀ P, B.cp P ∈ rootsOfUnity (qq X - 1) (WittRingOfSource X om) := fun P => by
    rw [hp0 P]; exact chw_mem_rootsOfUnity la P u0 (hla P)
  refine ⟨fun κ => JointLevelMonoidMk (B.Bd κ) (B.Bu κ) (B.Bt κ) (fun j => B.TargetEndomorphism j κ) (fun x => ⟨B.cg x, mc x⟩)
    (fun P => ⟨B.cp P, mp P⟩), ?_, rfl⟩
  intro κ₀
  obtain ⟨u, hu0, hS, hc, hp, hL⟩ := hB κ₀
  refine ⟨u, hu0, hS, fun κ hκ => ?_⟩
  apply jointLevelMonoid_ext
  · exact LinearMap.ext fun y => Subtype.ext ((hL κ hκ).1 y)
  · exact LinearMap.ext fun y => Subtype.ext ((hL κ hκ).2.1 y)
  · exact LinearMap.ext fun y => Subtype.ext ((hL κ hκ).2.2.1 y)
  · funext j'
    exact LinearMap.ext fun y => Subtype.ext ((hL κ hκ).2.2.2 j' y)
  · funext x
    exact Subtype.ext (hc x)
  · funext P
    exact Subtype.ext (hp P)

end

end Hzk
end G
end PadicSections
