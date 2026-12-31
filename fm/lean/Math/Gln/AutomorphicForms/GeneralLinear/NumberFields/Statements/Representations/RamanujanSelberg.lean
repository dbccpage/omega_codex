import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.FieldExtensionLifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ExteriorSymmetricPowers

open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground (Sys Eigen ten)
open GeneralLinearForms.Local (LocalRootRules HasHalfIntegralWeights lr)
open GeneralLinearForms.Link (ExactLifts)
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂
namespace Lifts
open Extension
variable {K : Type} [Field K] [NumberField K]

theorem sat (l : CuspidalRepLevelProperties K) (π : CuspidalRep K) (v b) : Sat v π.form.φ b ↔ Satake {π} v b := by simp [l.sat, Satake, Isobaric.conductor, Isobaric.roots]

theorem eigen (a : IsobaricSumProperties K) (l : CuspidalRepLevelProperties K) (π : CuspidalRep K) : Eigen π.form := (ae a {π}).mono fun v h => ⟨_, (sat l π v _).2 h⟩

theorem exact (a : IsobaricSumProperties K) {p : Pl K → Prop} {γ : Sys K} (hp : ∀ᶠ v in cofinite, p v) (h : ∃ Q, ∀ v, p v → Satake Q v (γ v)) (v) (k : p v) : Satake (ofRoots γ) v (γ v) :=
  have ⟨_, h⟩ := h
  (of_eq a (hp.mono fun v k => (h v k).2)).symm ▸ h v k

theorem members {p : Pl K → Prop} (Φ : Pl K → Multiset ℂ →+ Multiset ℂ) (h : ∀ π : CuspidalRep K, ∃ Q, ∀ v, p v → π.conductor v = 0 → Satake Q v (Φ v (π.roots v))) (P : Isobaric K) :
    ∃ Q, ∀ v, p v ∧ P.conductor v = 0 → Satake Q v (Φ v (P.roots v)) := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, fun v _ => ⟨rfl, (map_zero _).symm⟩⟩
  | cons π P ih =>
    obtain ⟨Q, i⟩ := h π
    obtain ⟨R, j⟩ := ih
    exact ⟨Q + R, fun v k => by simpa only [Isobaric.roots, Multiset.cons_bind, map_add] using add (i v k.1 (cons k.2).1) (j v ⟨k.1, (cons k.2).2⟩)⟩

theorem functor (a : IsobaricSumProperties K) (l : CuspidalRepLevelProperties K) (r : LocalRootRules K) (x : ExactLifts K) {Φ} (h : LanglandsGroupTheory.Forms.IsFunctor Φ) (π : CuspidalRep K) :
    ∃ Q, ∀ v, π.conductor v = 0 → Satake Q v (Φ (π.roots v)) :=
  have ⟨_, u, s⟩ := x.functor h _ (eigen a l π)
  have t v k := s v _ ((l.sat π v _).2 ⟨k, rfl⟩)
  have ⟨Q, k⟩ := sum a r ⟨u, (l.invariants π).unramified.mono fun v k => t v k.1⟩
  ⟨Q, fun v j => k.2.2 v _ (t v j)⟩

theorem isFunctor_conj : LanglandsGroupTheory.Forms.IsFunctor (·.map conj) := fun n =>
  ⟨Fin n, inferInstance, inferInstance, (starRingEnd ℂ).mapMatrix.toMonoidHom, continuous_id.matrix_map Complex.continuous_conj, fun _ => rfl,
    fun l => ⟨fun i => conj (l i), diagonal_map (map_zero _), (Multiset.map_map ..).symm⟩⟩

theorem lift' (a : IsobaricSumProperties K) (l : CuspidalRepLevelProperties K) (r : LocalRootRules K) (x : ExactLifts K) (s m : ℕ) (π : Fin s → CuspidalRep K) (ρ : UnitaryRep (Compact π) m) : ∃! P, IsLift π ρ P := by
  obtain ⟨e, h⟩ := x s (fun i => (π i).form) fun i => eigen a l _
  obtain ⟨Y, -, u, h⟩ := h m ρ
  obtain ⟨U, hU⟩ := ((eventually_all.2 fun i => eigen a l (π i)).mono e).choice
  obtain ⟨Q, -, -, k⟩ := sum a r ⟨u, hU.mono fun v => h v _⟩
  have j (P) (i : IsLift π ρ P) : ofRoots (fun v => unitaryMatrixEigenvalues (ρ (U v))) = P := of_eq a (hU.mono fun v k => (i v _ fun _ => (sat l ..).1 (k _)).2)
  have i : IsLift π ρ Q := fun v V c => k v _ (h v V fun _ => (sat l ..).2 (c _))
  exact ⟨Q, i, fun P c => (j P c).symm.trans (j Q i)⟩

theorem core (a : IsobaricSumProperties K) (l : CuspidalRepLevelProperties K) (r : LocalRootRules K) (x : ExactLifts K) (t : Main.Products K) : Lifts K := by
  have c (P : Isobaric K) : ∀ᶠ v in cofinite, P.conductor v = 0 := (ae a P).mono fun _ h => h.1
  refine ⟨lift' a l r x, fun v => ?_, ?_, ?_, fun π k v b h => ?_⟩
  · obtain ⟨Q, h, -⟩ := lift' a l r x 0 1 Fin.elim0 1
    refine exact a (p := fun _ => True) (.of_forall fun _ => trivial) ⟨Q, fun v _ => ?_⟩ v trivial
    simpa [unitaryMatrixEigenvalues, charpoly_one, ← Polynomial.C_1, - map_one] using h v 1 (·.elim0)
  · rintro P v _ ⟨h, rfl⟩
    exact exact a ((c P).mono fun _ h => ⟨trivial, h⟩) (members (fun _ => Multiset.mapAddMonoidHom conj)
      (fun π => (functor a l r x isFunctor_conj π).imp fun _ h v _ => h v) P) v ⟨trivial, h⟩
  · rintro P Q v _ _ ⟨h, rfl⟩ ⟨k, rfl⟩
    refine exact a ((c Q).and (c P)) (members (fun v => ⟨⟨(ten · (Q.roots v)), rfl⟩, fun _ _ => Multiset.add_bind ..⟩) (fun π => ?_) P) v ⟨k, h⟩
    refine (members (p := (π.conductor · = 0)) (fun v => ⟨⟨ten (π.roots v), by simp [ten]⟩, by simp [ten]⟩) (fun π' => ?_) Q).imp fun _ h v i j => h v ⟨j, i⟩
    obtain ⟨Y, -, u, s, -⟩ := t π.form π'.form
    have s v i j := s v _ _ ((l.sat π v _).2 ⟨i, rfl⟩) ((l.sat π' v _).2 ⟨j, rfl⟩)
    obtain ⟨R, -, -, k⟩ := sum a r ⟨u, ((l.invariants π).unramified.and (l.invariants π').unramified).mono fun v k => s v k.1.1 k.2.1⟩
    exact ⟨R, fun v i j => k v _ (s v i j)⟩
  · obtain ⟨j, rfl⟩ := (l.sat ..).1 ((sat l ..).2 h)
    have u := (l.invariants π).unramified.mono fun _ h => h.1
    exact ⟨exact a u (functor a l r x (LanglandsGroupTheory.Forms.isFunctor_symmetric k) π) v j, exact a u (functor a l r x (LanglandsGroupTheory.Forms.isFunctor_exterior k) π) v j⟩

theorem ramanujan (f : FormProperties K) (l : CuspidalRepLevelProperties K) (a : IsobaricSumProperties K) (p : KunzeStein.Plain K) (b : ∀ g : RamanujanSelberg.Form K, g.Bounds)
    (h : ∀ (γ : Sys K) v, LanglandsGroupStatements.IsWeaklyAutomorphic γ → HasHalfIntegralWeights (q v) (lr γ v)) (π : CuspidalRep K) : Ramanujan π :=
  ⟨fun φ k => p (π.toForm ⟨φ, k⟩), fun v k => (b π.form).1 v _ ((l.sat ..).2 ⟨k, rfl⟩),
    fun v => single π ▸ (a.max {π} _ _ (a.has _).1 .rfl).2.2.1 ▸ h _ v (a.has {π}).2.1, fun τ => (b π.form).2.2 τ _ (f.inf π τ)⟩

end Lifts

theorem s_lifts : St_lifts := fun S _ =>
  have liftingCondition := Twisted.liftingCondition S.M
  ⟨fun F _ _ => Lifts.core (S.sum F) (S.level F) (liftingCondition.rules F).1 (S.par.functoriality.2.2 F).1 (S.M.ev F).2.2.1,
    fun F _ _ => ⟨Lifts.ramanujan (S.form F) (S.level F) (S.sum F) (KunzeStein.final S.t F).1 (fun g => ((S.M.ev F).1 g).2.2.2)
      fun γ v w => have ⟨p, t, h⟩ := (liftingCondition.named F).1 v; (liftingCondition.isRec.factor F p t v γ w h).1, (S.M.ev F).2.1⟩⟩

end GeneralLinearForms.MainStatements₂
