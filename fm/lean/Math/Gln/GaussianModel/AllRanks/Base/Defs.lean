import Gln.GaussianModel.AllRanks.Theta.GeneralPoints
import Gln.GaussianModel.MaassForms.Descent.TameElements.Oscillation

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent (HalfOscillationLe)

variable {Ω Ω' L : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [World L] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P]
  [MulAction G P'] [Points G P'] {C : Curve Ω G P} {C' : Curve Ω' G P'} {v : C.Var} {v' : C'.Var} {ι : Type} [Finite ι] {I : Type*}

structure TargetLe (v : C.Var) (B : Ω.Sub ι) (b : ℝ) : Prop where
  bdl : v.Subbundle₃ B
  le ⦃X : Ω.Sub ι⦄ : v.Subbundle₃ X → B ≤ X → v.ht B - v.ht X ≤ b * (rk X - rk B)

def UniformlyNearlyConstantOnCells (v : C.Var) (𝓑 : Set (Ω.Sub ι)) : Prop := ∀ η > 0, ∀ᶠ α : Profile G in thin G, ∀ B ∈ 𝓑, HalfOscillationLe v B α (η * α.mass)

structure IsBase (H : General v L) (c w : ℝ) (l : Filter I) (T : I → Frame Ω G P) : Prop where
  pos : 0 < w
  one_le : 1 ≤ c
  frame : ∀ᶠ i in l, T i ∈ v.frames ∧ (T i).width = w ∧ (T i).K 0 = ⊤
  tilt {ι : Type} [Finite ι] {𝓑 : Set (Ω.Sub ι)} {t Λ ε : ℝ} : UniformlyNearlyConstantOnCells v 𝓑 → 1 ≤ t → 0 < Λ → 0 < ε → ∀ᶠ i in l, ∀ B ∈ 𝓑, ∀ s,
    On (T i).sitesᶜ B → TargetLe v B (t * w) → H.Le (H.tilt Λ B) s → tiltHt Λ (H.emb (v.Γ (T i) B)) ≤ c * t * (s + w * Nat.card ι) + ε

namespace Base

structure Flow (v : C.Var) where
  neutral : SubField Ω
  rich : neutral.Rich
  le_const : neutral ≤ v.const
  le_old : v.const ≤ old neutral
  emb : ℝ → PartialFieldEmb v.field Ω
  emb_one {ι : Type} [Finite ι] {X : Ω.Sub ι} : v.field X → emb 1 X = X
  emb_mul {ι : Type} [Finite ι] {s t : ℝ} {X : Ω.Sub ι} : 0 < s → 0 < t → v.field X → emb (s * t) X = emb s (emb t X)
  emb_neutral {ι : Type} [Finite ι] {t : ℝ} {X : Ω.Sub ι} : 0 < t → neutral X → emb t X = X
  const {ι : Type} [Finite ι] {t : ℝ} {X : Ω.Sub ι} : 0 < t → v.const X → v.const (emb t X)
  wide {t : ℝ} (p : 0 < t) (w : ℝ) : ∃ T ∈ v.frames, ∃ T' ∈ v.frames, w ≤ T.width ∧ (HaarGroup.Level.ofEquiv (.refl G) t p).Maps (emb t ·) T v.pt T' v.pt

@[simps] def Flow.hom (φ : Flow v) {t : ℝ} (p : 0 < t) : v.Hom v (.ofEquiv (.refl G) t p) := ⟨φ.emb t, φ.const p, φ.wide p⟩

structure View (φ : Flow v) where
  {field : Lin}
  [tensor : Tensor field]
  [complete : Complete field]
  [rich : IsRich field]
  {Pt : Type}
  [action : MulAction G Pt]
  [points : Points G Pt]
  {curve : Curve field G Pt}
  {var : curve.Var}
  {L : Lin}
  [world : World L]
  height : General var L
  hom : v.Hom var (.refl G)
  neutral {ι : Type} [Finite ι] {X : Ω.Sub ι} : φ.neutral X → Neutral (height.emb (hom.emb X))
  exists_frame {t : ℝ} (p : 0 < t) {T : Frame Ω G P} : T ∈ v.frames →
    ∃ T' ∈ var.frames, (HaarGroup.Level.ofEquiv (.refl G) t p).Maps (fun X => hom.emb (φ.emb t X)) T v.pt T' var.pt

attribute [instance] View.tensor View.complete View.rich View.action View.points View.world

namespace View
variable {φ : Flow v} (h : View φ)

structure Tame (X : Ω.Sub ι) (s : ℝ) : Prop where
  bdl : v.Subbundle₃ X
  size {t : ℝ} : 0 < t → h.height.Size (h.hom.emb (φ.emb t X)) (t * s) 0

structure Takes {t : ℝ} (p : 0 < t) (T : Frame Ω G P) (T' : Frame h.field G h.Pt) : Prop where
  mem : T' ∈ h.var.frames
  maps : (HaarGroup.Level.ofEquiv (.refl G) t p).Maps (fun X => h.hom.emb (φ.emb t X)) T v.pt T' h.var.pt

def IsBase (c : ℝ) (l : Filter I) (T : I → Frame Ω G P) : Prop :=
  ∀ ⦃t⦄ (p : 0 < t) ⦃T' : I → Frame h.field G h.Pt⦄, (∀ᶠ i in l, h.Takes p (T i) (T' i)) → Grand.IsBase h.height c t l T'

end View

variable (v) in
def fresh : Filter (Frame Ω G P) := 𝓟 {T ∈ v.frames | T.width = 1 ∧ T.K 0 = ⊤} ⊓ ⨅ S : {S : Set Site // S.Countable}, 𝓟 {T | Disjoint T.sites S}

theorem fresh_frame : ∀ᶠ T in fresh v, T ∈ v.frames ∧ T.width = 1 ∧ T.K 0 = ⊤ := mem_inf_of_left (mem_principal_self _)

theorem fresh_disjoint {S : Set Site} (c : S.Countable) : ∀ᶠ T in fresh v, Disjoint T.sites S :=
  mem_inf_of_right (mem_iInf_of_mem ⟨S, c⟩ (mem_principal_self _))

theorem fresh_off {K : Lin} [Sited K] (X : K.Sub ι) : ∀ᶠ T in fresh v, On T.sitesᶜ X :=
  let ⟨_, c, o⟩ := exists_on X; (fresh_disjoint c).mono fun _ => On.compl o

end Base
end Grand
