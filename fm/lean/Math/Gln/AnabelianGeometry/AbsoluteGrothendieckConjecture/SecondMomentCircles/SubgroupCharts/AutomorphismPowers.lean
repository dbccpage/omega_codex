import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SubgroupCharts.Chart
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
open AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem gc_aut_pow_apply (σ : MulAut F) (k : ℕ) (x : F) : (σ ^ k) x = (⇑σ)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ, MulAut.mul_apply, ih, Function.iterate_succ_apply]

theorem gc_aut_pow_cont (σ : MulAut F) (hσ : Continuous σ) (k : ℕ) : Continuous (σ ^ k) := by
  have e : ⇑(σ ^ k) = (⇑σ)^[k] := funext fun x => gc_aut_pow_apply σ k x
  rw [e]; exact hσ.iterate k

theorem gc_funLeft_pow (f : F → F) (k : ℕ) (g : F → ℤ_[p]) (x : F) :
    ((LinearMap.funLeft ℤ_[p] ℤ_[p] f) ^ k) g x = g (f^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.funLeft_apply, ih,
      Function.iterate_succ_apply]

variable {h : ℕ} {V : Subgroup F} {π : F → Lat p (Fin h)}

theorem gc_iter_rel (T : F → F) (Ψ : Module.End ℤ_[p] (Lat p (Fin h)))
    (hT : ∀ x ∈ V, T x ∈ V) (hrel : ∀ x ∈ V, π (T x) = Ψ (π x)) (k : ℕ) :
    ∀ x ∈ V, π (T^[k] x) = (Ψ ^ k) (π x) := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply, ih _ (hT x hx), hrel x hx, pow_succ, Module.End.mul_apply]

theorem gc_aeval_rel (T : F → F) (Ψ : Module.End ℤ_[p] (Lat p (Fin h)))
    (hT : ∀ x ∈ V, T x ∈ V) (hrel : ∀ x ∈ V, π (T x) = Ψ (π x)) (P : ℤ_[p][X]) (j : Fin h) :
    ∀ x ∈ V, (aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] T : Module.End ℤ_[p] (F → ℤ_[p])) P)
      (fun y => π y j) x = (aeval Ψ P) (π x) j := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    intro x hx
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply,
      Pi.add_apply, hP x hx, hQ x hx]
  | monomial k a =>
    intro x hx
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, Pi.smul_apply, Pi.smul_apply,
      gc_funLeft_pow, gc_iter_rel T Ψ hT hrel k x hx]

end Group

theorem chartPowersCongruentOne_of (hU : AuxiliaryLinearStatement p) : ChartPowersCongruentOne p := by
  intro F _ _ _ _ _ _ φ Q V h π μ hφ hV hch hO
  obtain ⟨hadd, hsurj, hcoord, hlin, -⟩ := hch
  obtain ⟨c, hc⟩ := hO
  obtain ⟨hK0, S, hS, hP⟩ := hc 0
  set T0 : MulAut F := φ ^ p ^ (0 + c) with hT0
  have hT0V : ∀ x ∈ V, T0 x ∈ V := fun x hx => (hK0 x).2 hx
  have hT0c : Continuous T0 := gc_aut_pow_cont φ hφ _
  have hhom : ∀ i, IsHom p V fun x => π (T0 x) i := by
    intro i
    refine ⟨(hcoord i).1.comp hT0c.continuousOn fun x hx => hT0V x hx, fun x hx y hy => ?_⟩
    show π (T0 (x * y)) i = π (T0 x) i + π (T0 y) i
    rw [map_mul, hadd _ (hT0V x hx) _ (hT0V y hy), Pi.add_apply]
  choose l hl using fun i => hlin _ (hhom i)
  let Ψ0 : Module.End ℤ_[p] (Lat p (Fin h)) := LinearMap.pi l
  have hrel : ∀ x ∈ V, π (T0 x) = Ψ0 (π x) := fun x hx =>
    funext fun i => by rw [hl i x hx]; rfl
  have hNN0 : NN p 0 V = (V : Set F) := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, fun lam _ => by simpa using PadicInt.norm_le_one (lam x)⟩
  have hNS : LevelKernelClosure p 0 V = V := by
    unfold LevelKernelClosure; rw [hNN0]; exact Subgroup.closure_eq V
  have hP0 : aeval Ψ0 (∏ v ∈ S, (X - C v)) = 0 := by
    refine LinearMap.ext fun a => funext fun j => ?_
    rw [LinearMap.zero_apply, Pi.zero_apply]
    obtain ⟨x, hx, rfl⟩ := hsurj a
    rw [← gc_aeval_rel T0 Ψ0 hT0V hrel _ j x hx]
    refine hP _ ?_ x ?_
    · rw [hNS]; exact hcoord j
    · rw [hNN0]; exact hx
  obtain ⟨e, he⟩ := hU (Fin h) Ψ0 S hS hP0
  refine ⟨c + e, fun n => ⟨?_, Ψ0 ^ p ^ (e + n), ?_, fun x i => he n x i⟩⟩
  · have : n + (c + e) = (n + e) + c := by omega
    rw [this]; exact (hc (n + e)).1
  · intro x hx
    have : (φ ^ p ^ (n + (c + e)) : MulAut F) = T0 ^ p ^ (e + n) := by
      rw [hT0, ← pow_mul, ← pow_add]; congr 2; omega
    rw [this, gc_aut_pow_apply]
    exact gc_iter_rel T0 Ψ0 hT0V hrel _ x hx

end
end AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
