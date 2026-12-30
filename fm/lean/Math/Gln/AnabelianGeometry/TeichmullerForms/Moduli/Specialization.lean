import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Twists

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer

variable {g : ℕ} {P : ProfiniteGrp.{0}}

def Slice.HasFrame {G : Type} [Group G] [Fintype G] (S : Slice Qbar g G) (t : S.A →ₐ[Qbar] Qbar)
    {C : Curve g} (q : C.Frame) : Prop :=
  t S.boundary ≠ 0 ∧ ∃ j : C.F →ₐ[Qbar] Series G S.n Qbar,
    j.range.toSubmodule = (S.fibre t).fractions.toSubmodule ⊓ Series.invariants G S.n Qbar ∧
    j q.x = Series.coord ∧ ∀ i, j (q.u i) = Series.map (t : S.A →+* Qbar) (S.frame i)

namespace GenericCurve
variable (𝒳 : GenericCurve g P) {N : OpenNormalSubgroup P}

structure Specialization (w : Point 𝒳.K) (X : MarkedCurve g P) where
  ring : ValuationSubring 𝒳.curve.E
  reduce : ring →+* X.E
  surjective : Function.Surjective reduce
  reduce_const : ∀ a ∈ w.ring, ∃ h : algebraMap 𝒳.K _ a ∈ ring, reduce ⟨_, h⟩ = algebraMap Qbar _ (w a)
  reduce_smul : ∀ (γ : P) (f : ring), ∃ h : γ • f.1 ∈ ring, reduce ⟨_, h⟩ = γ • reduce f

variable {𝒳}

def Specialization.Reduces {w : Point 𝒳.K} {X : MarkedCurve g P} (r : 𝒳.Specialization w X)
    (M : 𝒳.LocalModel N) (s : Series (Deck N) M.n M.A) (y : X.E) : Prop :=
  ∃ (f : (𝒳.curve.level N).F) (h : 𝒳.curve.inclusion N f ∈ r.ring),
    M.presentation.expand f = Series.map (M.embed : M.A →+* 𝒳.K) s ∧ r.reduce ⟨_, h⟩ = y

def Specialization.HasFrame {w : Point 𝒳.K} {X : MarkedCurve g P} (r : 𝒳.Specialization w X)
    (M : 𝒳.LocalModel N) (q : X.Frame) : Prop :=
  r.Reduces M Series.coord (algebraMap _ _ q.x) ∧ ∀ i, r.Reduces M (M.frame i) (algebraMap _ _ (q.u i))

variable (C : Coordinates 𝒳.K (3 * g - 3))

def LocalModel.logForm (M : 𝒳.LocalModel N) : 𝒳.K :=
  C.jacobian (M.embed ∘ M.coordinate) / M.embed M.boundary

def IsRegular (k : ℕ) (f : 𝒳.F) : Prop :=
  ∀ (N) (M : 𝒳.LocalModel N) w t, M.HasCentre w t → t M.boundary ≠ 0 → 𝒳.val f / M.logForm C ^ k ∈ w.ring

def IsCuspidal (k : ℕ) (f : 𝒳.F) : Prop :=
  ∀ (N) (M : 𝒳.LocalModel N) w t, M.HasCentre w t →
    𝒳.val f / M.logForm C ^ k ∈ w.ring ∧ (t M.boundary = 0 → w (𝒳.val f / M.logForm C ^ k) = 0)

def Represents (k : ℕ) (f : 𝒳.F) (φ : Rule g P) : Prop :=
  IsRegular C k f ∧ ∀ (N) (M : 𝒳.LocalModel N) w t X (r : 𝒳.Specialization w X) q, M.HasCentre w t →
    r.HasFrame M q → φ X q = w (𝒳.val f / M.logForm C ^ k)

variable (𝒳) in
def supNormOn {𝕜 : Type} [NormedField 𝕜] (ι : Qbar →+* 𝕜) (φ : Rule g P) : ENNReal :=
  ⨆ (w) (X) (_ : 𝒳.Specialization w X), ⨅ (q : X.Frame) (_ : q.InUnitBall ι), ‖ι (φ X q)‖ₑ

end GenericCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
