import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.GaussPoint
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.KidaCongruence
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
open Lines Function
open Rep (Chain)
open PowerSeries (constantCoeff)
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A A₀ P O κ ι ν : Type} [CommRing A] [CA.IsCNL A] [CommRing A₀] [CA.IsCNL A₀] [CommRing P] [Field κ]
  [CommRing O] [IsLocalRing O] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

theorem exists_arc [PComplete p A] {B : Base p} [B.Over K.toSubgroup] (x : KuriharaNumbers.BoundaryTwist B K A κ) {Q : ι → Marked p} {T : KuriharaNumbers.KuriharaLevel K}
    (f : Lead.Free (Lead.plus x.T.lev Q) T.lev B) (le : x.T ≤ T) (n : IsNew K x.T.S Q) (one : ∀ i, x.ch (Q i).φ = 1) (α β : ι → κ) :
    ∃ F : KuriharaNumbers.Rg B A T →+* PowerSeries κ, (∀ r, constantCoeff (F r) = x.f (KuriharaNumbers.lower le r)) ∧
      (∀ i, F (algebraMap _ _ (Iwasawa.of A (cl K T.S (Q i).τ))) = 1 + .C (α i) * .X) ∧ ∀ i, F (algebraMap _ _ (Iwasawa.of A (cl K T.S (Q i).φ))) = 1 - .C (β i) * .X := by
  obtain ⟨F, h⟩ := Lead.exists_arc (𝒢 := Lead.full K) (B := B) (A := A) (S := x.T.lev) (V := T.lev) (x := x.f) f.onto Set.diff_subset n Lead.mem_plus le one α β
    fun i n => (n (f.le (Lead.mem_plus i))).elim
  exact ⟨F, h.const, h.tau, h.phi⟩

open ArtinSoluble.R.Setting in
theorem infinite {D : R.Setting p} {X : R.SliceRing p D.d} {f : Iwasawa X.Λbar D.Γ →+* κ} (h : Injective f) : Infinite κ := ⟨fun _ => by
  obtain ⟨x, n⟩ := (memOpenSet_bot (D := D) (X := X)).axis
  obtain ⟨k, k0, e⟩ := (isOfFinOrder_of_finite ((f.toMonoidHom.comp (D.bracket X)).toHomUnits (x, 1))).exists_pow_eq_one
  rw [← MonoidHom.map_pow] at e
  exact n ((pow_mem_ptKer k0.ne').1 (mem_ptKer.2 (Ideal.mem_bot.2 (sub_eq_zero.2 (h ((congrArg Units.val e).trans f.map_one.symm))))))⟩

open Expansion in
theorem balance (f : P →+* κ) {Θ Ξ : Bool → P} {e : P} (ass : ∀ t, Associated (Θ t) (Ξ t)) (pr : ∏ t, Θ t = e * ∏ t, Ξ t) {d d' : Bool → Finset ι → κ}
    (_ : Infinite κ) (ne : ∀ t, ∃ J, d t J ≠ 0) (H : ∀ α β, ∃ F : P →+* PowerSeries κ, (∀ r, constantCoeff (F r) = f r) ∧
      (∀ t, Expansion.Lead (Fintype.card ι) (F (Θ t)) (form (d t) α β)) ∧ ∀ t, Expansion.Lead (Fintype.card ι) (F (Ξ t)) (form (d' t) α β)) :
    ∃ w : Bool → κ, w true * w false = f e ∧ ∀ t J, d t J = w t * d' t J := by
  choose w hw using fun t => (ass t).symm
  have k (t α β) : form (d t) α β = f (w t) * form (d' t) α β := by
    obtain ⟨F, c, a, b⟩ := H α β
    exact (a t).unique (by simpa [← hw, c, mul_comm] using (Expansion.Lead.zero (F (w t))).mul (b t))
  refine ⟨fun t => f (w t), ?_, fun t => congrFun (form_injective fun α β => by rw [k, mul_form])⟩
  obtain ⟨α, β, n⟩ : ∃ α β, form (d true) α β * form (d false) α β ≠ 0 := by
    let q (t) : MvPolynomial (ι ⊕ ι) κ := form (.C <| d t ·) (.X <| .inl ·) (.X <| .inr ·)
    have ev (t v) : MvPolynomial.eval v (q t) = form (d t) (v <| .inl ·) (v <| .inr ·) := by simp [q, map_form]
    have n (t) : q t ≠ 0 := fun z => (ne t).elim fun J h => h ((form_indicator _ J).symm.trans ((ev t (Sum.elim _ _)).symm.trans (by simp [z])))
    by_contra! z
    exact mul_ne_zero (n true) (n false) (MvPolynomial.funext fun v => by rw [map_mul, ev, ev, z, map_zero])
  obtain ⟨F, c, a, b⟩ := H α β
  have := (Expansion.Lead.zero (F e)).mul ((b true).mul (b false))
  rw [Fintype.prod_bool, Fintype.prod_bool] at pr
  rw [← F.map_mul, ← F.map_mul, ← pr, F.map_mul, zero_add, c] at this
  have := ((a true).mul (a false)).unique this
  rw [k, k, mul_mul_mul_comm] at this n
  exact mul_right_cancel₀ (right_ne_zero_of_mul n) this

open Rep.Point in
theorem volume [Algebra A O] [Algebra A κ] [Algebra A₀ P] {V : MatRep K.toSubgroup ν A₀} {c : ι → Chain K P ν} (v : Rep.IsVolume V c) {T} (hV : V.IsRep A₀ T)
    (hT : IsPrimeSet K T) (j : A₀ →+* A) [IsLocalHom j] {W} (eW : V.map ((algebraMap A O).comp j) = W) (ed : ∀ _ : Algebra A₀ O, Rep.HasNoResidualInvariantsAboveP A₀ W) (g : O →ₐ[A] κ)
    (x : P →+* κ) (hx : ∀ r, x (algebraMap _ _ r) = algebraMap A κ (j r)) : ∃ (e : ι → Chain K O ν) (a : Matrix ι ι κ), Rep.Indep A W e ∧ a.det = 1 ∧
      ∀ h ∈ (W.map g.toRingHom).cocycles A T, ∀ i, Rep.Point.ev ((c i).map x) h = ∑ k, a i k * Rep.Point.ev ((e k).map g.toRingHom) h := by
  subst eW
  let _ := j.toAlgebra; let _ := ((algebraMap A O).comp j).toAlgebra; let _ := ((algebraMap A κ).comp j).toAlgebra
  have : IsScalarTower A₀ A κ := .of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap A₀ A) := ‹_›
  obtain ⟨e, i, H⟩ := v O (ed _)
  obtain ⟨a, a1, a2⟩ := H κ ⟨g.toRingHom, fun _ => g.commutes _⟩ ⟨x, hx⟩
  have i := i.map j (.id O) fun _ => rfl
  rw [show Chain.map (K := K) (ν := ν) (.id O) = id from funext fun _ => Finsupp.ext fun _ => rfl] at i
  refine ⟨e, a, i, a1, fun h m => a2 T h ?_⟩
  rwa [show (V.map ((algebraMap A O).comp j)).map g.toRingHom = V.base κ from MonoidHom.ext fun _ => Matrix.ext fun _ _ => g.commutes _, (hV.base κ).cocycles_extend A hT] at m

end ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
