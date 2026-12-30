import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.DerivedSection

namespace AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {La : Matrix (Fin m) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

structure torsionValueProperties (β : (Fin h → ℤ_[p]) → CC) (v : PowerSeries CC → CC) : Prop where
  add : ∀ {f g}, Hol β f → Hol β g → v (f + g) = v f + v g
  mul : ∀ {f g}, Hol β f → Hol β g → v (f * g) = v f * v g
  C : ∀ c, v (PowerSeries.C c) = c
  X : v PowerSeries.X = 0

def holomorphicSubring₂ (H : holomorphicClosureProperties₂ β) : Subring (PowerSeries CC) where
  carrier := {f | Hol β f}
  mul_mem' := H.mul
  one_mem' := hol_one_of_closure H
  add_mem' := H.add
  zero_mem' := hol_zero_of_closure H
  neg_mem' := hol_neg_of_closure H

variable {v : PowerSeries CC → CC}
def torsionValueRingHom (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) : holomorphicSubring₂ H →+* CC where
  toFun f := v f
  map_one' := by simpa using V.C 1
  map_mul' f g := V.mul f.2 g.2
  map_zero' := by simpa using V.C 0
  map_add' f g := V.add f.2 g.2

theorem torsionValue_sum (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) {ι : Type} (t : Finset ι) {f : ι → PowerSeries CC}
    (hf : ∀ i, Hol β (f i)) : v (∑ i ∈ t, f i) = ∑ i ∈ t, v (f i) := by
  have := map_sum (torsionValueRingHom H V) (fun i => ⟨f i, hf i⟩) t
  refine Eq.trans ?_ this
  show _ = v _
  rw [AddSubmonoidClass.coe_finset_sum]

theorem torsionValue_sub (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) {f f' : PowerSeries CC} (hf : Hol β f) (hf' : Hol β f') :
    v (f - f') = v f - v f' := map_sub (torsionValueRingHom H V) ⟨f, hf⟩ ⟨f', hf'⟩

theorem torsionValue_det (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) {n : ℕ} (M : Matrix (Fin n) (Fin n) (PowerSeries CC))
    (hM : ∀ i j, Hol β (M i j)) : Hol β M.det ∧ v M.det = (M.map v).det := by
  let M' : Matrix (Fin n) (Fin n) (holomorphicSubring₂ H) := fun i j => ⟨M i j, hM i j⟩
  have h1 : ((M'.det : holomorphicSubring₂ H) : PowerSeries CC) = M.det := RingHom.map_det (holomorphicSubring₂ H).subtype M'
  rw [← h1]
  exact ⟨M'.det.2, RingHom.map_det (torsionValueRingHom H V) M'⟩

theorem v_mv (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) {n n' : ℕ} {A : Matrix (Fin n) (Fin n') (PowerSeries CC)}
    (hA : ∀ i j, Hol β (A i j)) {u : Fin n' → PowerSeries CC} (hu : ∀ j, Hol β (u j)) (i : Fin n) :
    v (A.mulVec u i) = ∑ j, v (A i j) * v (u j) :=
  (torsionValue_sum H V Finset.univ fun j => H.mul (hA i j) (hu j)).trans
    (Finset.sum_congr rfl fun j _ => V.mul (hA i j) (hu j))

theorem torsionValue_eigensection_eq_zero (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) (hT : ∀ i j, Hol β (T i j)) (hS : Sub p β T E La g Γ) (hg : v g ≠ 0)
    {x : CC} {w : Fin R → PowerSeries CC} (hw : IsEigensectionInSubspace p β T E La g x w) (r : Fin R) : v (w r) = 0 := by
  have hφ := hol_mulVec_of_closure H hS.2.2.2.1 hw.1.1
  have h1 := congrFun (smul_Th_mulVec_eq hS (La.mulVec w)) r
  have h2 : ThetaConnection T w = (1 + PowerSeries.C x * s) • w := funext fun i => hw.1.2 i
  rw [← hw.2, Th_smul_leibniz, h2, mul_comm g s, mul_smul s g, ← smul_add s, Matrix.mulVec_smul] at h1
  have h3 : g * g * w r = s * (E.mulVec (g • (fun j => ∂ (La.mulVec w j)) + Γ.mulVec (La.mulVec w)) r -
      (g * ∂ g + g * g * PowerSeries.C x) * w r) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linear_combination h1
  have h4 := congrArg v h3
  have hgg := H.mul hS.2.1 hS.2.1
  rw [V.mul hgg (hw.1.1 r), V.mul hS.2.1 hS.2.1, V.mul H.X (hol_sub_of_closure H (hol_mulVec_of_closure H hS.2.2.1 (v := g • (fun j => ∂ (La.mulVec w j)) + Γ.mulVec (La.mulVec w)) (fun j =>
    H.add (H.mul hS.2.1 (H.der (hφ j))) (hol_mulVec_of_closure H hS.2.2.2.2.1 hφ j)) r) (H.mul (H.add (H.mul hS.2.1
    (H.der hS.2.1)) (H.mul hgg (H.C x))) (hw.1.1 r))), V.X, zero_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hg hg)

theorem eigensection_eq_zero_of_val_derivative (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) (hS : Sub p β T E La g Γ)
    (ψ : AddChar (Fin h → ℤ_[p]) CC) (hψ : Tors β ψ) (V : torsionValueProperties β (val β ψ))
    (hes : ∀ a, val β ψ (es (β a)) = ψ a) (hg : val β ψ g ≠ 0)
    {x : CC} {w : Fin R → PowerSeries CC} (hw : IsEigensectionInSubspace p β T E La g x w)
    (h0 : ∀ j, val β ψ (∂ (La.mulVec w j)) = 0) : w = 0 := by
  have hφ := hol_mulVec_of_closure H hS.2.2.2.1 hw.1.1
  have hw0 := torsionValue_eigensection_eq_zero H V hB.1.1 hS hg hw
  have hφ0 : ∀ j, val β ψ (La.mulVec w j) = 0 := fun j => by
    rw [v_mv H V hS.2.2.2.1 hw.1.1]; simp [hw0]
  have hw1 : ∀ r, val β ψ (∂ (w r)) = 0 := by
    intro r
    have h1 := congrArg (fun f => val β ψ (∂ f)) (congrFun hw.2 r)
    have e : ∂ (E.mulVec (La.mulVec w) r) = E.mulVec (fun j => ∂ (La.mulVec w j)) r +
        (E.map ∂).mulVec (La.mulVec w) r := by
      generalize La.mulVec w = u
      simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
        Matrix.map_apply, mul_comm (u _)]
    have hE' : ∀ i j, Hol β ((E.map ∂) i j) := fun i j => H.der (hS.2.2.1 i j)
    simp only [e, Pi.smul_apply, smul_eq_mul, Derivation.leibniz] at h1
    rw [V.add (H.mul hS.2.1 (H.der (hw.1.1 r))) (H.mul (hw.1.1 r) (H.der hS.2.1)), V.mul hS.2.1 (H.der (hw.1.1 r)),
      V.mul (hw.1.1 r) (H.der hS.2.1), hw0, V.add (hol_mulVec_of_closure H hS.2.2.1 (fun j => H.der (hφ j)) r)
      (hol_mulVec_of_closure H hE' hφ r), v_mv H V hS.2.2.1 (fun j => H.der (hφ j)), v_mv H V hE' hφ] at h1
    simpa [h0, hφ0, hg] using h1
  obtain ⟨c, h4, -, h9⟩ := eigensection_key H hB x w 1 hw.1.1 (hol_one_of_closure H) one_ne_zero (by
    funext r; simp [hw.1.2 r])
  rw [one_smul] at h9
  have hc : ∀ i, Hol β (PowerSeries.C (c i) * es (x - xs i)) := fun i => by
    by_cases hi : c i = 0
    · simpa [hi] using hol_zero_of_closure H
    · obtain ⟨a, ha⟩ := h4 i hi
      rw [ha, zero_add]
      exact H.mul (H.C _) (H.es a)
  have hws := fun i => (hB.1.2.2.1 i).1
  have hd : ∀ i r, Hol β (∂ (ws i r) - PowerSeries.C (xs i) * ws i r) :=
    fun i r => hol_sub_of_closure H (H.der (hws i r)) (H.mul (H.C _) (hws i r))
  have hla := hB.2.2.2.1 ψ hψ (fun i => val β ψ (PowerSeries.C (c i) * es (x - xs i))) (fun r => by
    have := hw0 r
    rw [h9, Finset.sum_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [torsionValue_sum H V _ fun i => H.mul (hc i) (hws i r)] at this
    simpa only [fun i => V.mul (hc i) (hws i r)] using this) (fun r => by
    have e : ∂ (w r) - PowerSeries.C x * w r =
        ∑ i, PowerSeries.C (c i) * es (x - xs i) * (∂ (ws i r) - PowerSeries.C (xs i) * ws i r) := by
      rw [h9]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum, Derivation.leibniz,
        derivative_expSeries_eq, PowerSeries.derivative_C, map_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have := congrArg (val β ψ) e
    rw [torsionValue_sub H V (H.der (hw.1.1 r)) (H.mul (H.C _) (hw.1.1 r)), V.mul (H.C _) (hw.1.1 r), hw1, hw0,
      torsionValue_sum H V _ fun i => H.mul (hc i) (hd i r)] at this
    simp only [fun i => V.mul (hc i) (hd i r)] at this
    rw [← this]; simp)
  have hc0 : ∀ i, c i = 0 := fun i => by
    by_contra hi
    obtain ⟨a, ha⟩ := h4 i hi
    have := congrFun hla i
    simp only [Pi.zero_apply] at this
    rw [ha, zero_add, V.mul (H.C _) (H.es a), V.C, hes] at this
    exact mul_ne_zero hi (ψ.val_isUnit a).ne_zero this
  rw [h9]
  simp [hc0]

end
end AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
