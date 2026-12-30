import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace CurveWithGaloisAction

open B

section Ex

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
  (l : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)

def IsCompatibleGaloisAction : Prop :=
  (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
  (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L (g₁ x)) ∧
  (∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x}) ∧
  (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1)

abbrev CurveTowerField : Type := ↥(twT (HE.Cl K) L A l (Set.range S))

variable {mA}

omit [Algebra (HE.Cl K) L] in
theorem action_one_apply_of_mul₃ (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (y : L) : mA 1 y = y := by
  have h := hm 1 1 y
  rw [mul_one] at h
  exact (mA 1).injective h.symm

def sub (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) :
    Subgroup (HE.GK K × RingAut (CurveTowerField (A := A) l S)) where
  carrier := {x | ∀ y : L, x.2 (algebraMap L _ y) = algebraMap L _ (mA x.1 y)}
  one_mem' := fun y => by
    show algebraMap L _ y = algebraMap L _ (mA 1 y)
    rw [action_one_apply_of_mul₃ hm]
  mul_mem' := fun {x z} hx hz y => by
    show x.2 (z.2 _) = _
    rw [hz y, hx, ← hm]
    rfl
  inv_mem' := fun {x} hx y => by
    show x.2.symm (algebraMap L _ y) = algebraMap L _ (mA x.1⁻¹ y)
    rw [RingEquiv.symm_apply_eq, hx, ← hm, mul_inv_cancel, action_one_apply_of_mul₃ hm]

variable (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x))

abbrev TowerExtensionGroup : Type := ↥(sub (A := A) l S hm)

def emb (e : TowerExtensionGroup (A := A) l S hm) : HE.GK K × (CurveTowerField (A := A) l S → CurveTowerField (A := A) l S) := (e.1.1, fun z => e.1.2 z)

@[reducible] def towerPointwiseTopology₂ : TopologicalSpace (CurveTowerField (A := A) l S → CurveTowerField (A := A) l S) :=
  @Pi.topologicalSpace (CurveTowerField (A := A) l S) (fun _ => CurveTowerField (A := A) l S) (fun _ => ⊥)

instance topE : TopologicalSpace (TowerExtensionGroup (A := A) l S hm) :=
  TopologicalSpace.induced (emb l S hm) (@instTopologicalSpaceProd _ _ _ (towerPointwiseTopology₂ (A := A) l S))

def galoisProjection : TowerExtensionGroup (A := A) l S hm →* HE.GK K := (MonoidHom.fst _ _).comp (sub l S hm).subtype

def jx : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) →* (galoisProjection (A := A) l S hm).ker where
  toFun σ := ⟨⟨(1, σ.toRingEquiv), fun y => by
      show σ (algebraMap L _ y) = algebraMap L _ (mA 1 y)
      rw [action_one_apply_of_mul₃ hm, σ.commutes]⟩, MonoidHom.mem_ker.mpr rfl⟩
  map_one' := Subtype.ext (Subtype.ext (Prod.ext rfl (RingEquiv.ext fun _ => rfl)))
  map_mul' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext (mul_one 1).symm (RingEquiv.ext fun _ => rfl)))

end Ex


section Lv

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
  (p g l : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L) {mA : HE.GK K → L ≃+* L}
  (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x))

structure Leaves : Prop where
  tg : IsTopologicalGroup (TowerExtensionGroup (A := A) l S hm)
  cpt : CompactSpace (TowerExtensionGroup (A := A) l S hm)
  t2 : T2Space (TowerExtensionGroup (A := A) l S hm)
  td : TotallyDisconnectedSpace (TowerExtensionGroup (A := A) l S hm)
  lift : ∀ g₁ : HE.GK K, ∃ gh : RingAut (CurveTowerField (A := A) l S),
    ∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (mA g₁ y)
  j_bijective : Function.Bijective (jx (A := A) l S hm)
  jcont : Continuous (jx (A := A) l S hm)
  jopen : IsOpenMap (jx (A := A) l S hm)
  inert : ∀ i : Fin n, ∃ W : towerPlace (HE.Cl K) L A l (Set.range S),
    twOverSet (HE.Cl K) L {S i} _ W.1 ∧
    ∃ σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S), twStab W = (Subgroup.zpowers σ).topologicalClosure
  den : ∀ (N : Subgroup (HE.GK K)), IsOpen (N : Set (HE.GK K)) → N.Normal → ∀ (g₀ : HE.GK K)
    (S' : Set (ValuationSubring K)), S'.Finite →
    ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S' ∧ ∃ (ph : HE.GK K) (d : ℕ),
      HE.DegIs p u d ∧ HE.Fr p ph u d ∧ g₀⁻¹ * ph ∈ N
  red : ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧ HR.InertiaInnerOutside (galoisProjection (A := A) l S hm) S₀ ∧
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
    ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L' A' : Type) (_ : Field L') (_ : Field A') (_ : Algebra (HR.kF (K := K) p) L') (_ : Algebra L' A')
      (S' : Fin n → HPlace (HR.kF (K := K) p) L'), HR.IsHyperbolicCurveData (HR.kF (K := K) p) L' A' g S' ∧
    ∃ sp : towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S') ≃ₜ* (galoisProjection (A := A) l S hm).ker,
      (∀ (i : Fin n) (W' : towerPlace (HE.Cl K) L A l (Set.range S)), twOverSet (HE.Cl K) L {S i} _ W'.1 →
        ∃ W : towerPlace (HR.kF (K := K) p) L' A' l (Set.range S'),
          twOverSet (HR.kF (K := K) p) L' {S' i} _ W.1 ∧
          ∃ f : (galoisProjection (A := A) l S hm).ker, (twStab W).map sp.toMulEquiv.toMonoidHom =
            MulAut.conj f • (twStab W').map (jx (A := A) l S hm)) ∧
    ∃ ph : twT (HR.kF (K := K) p) L' A' l (Set.range S') ≃+* twT (HR.kF (K := K) p) L' A' l (Set.range S'),
      twFrob (p ^ d) ph ∧ HR.KeepsS l S' ph ∧
      ∃ e : TowerExtensionGroup (A := A) l S hm, HE.Fr p (galoisProjection l S hm e) u d ∧ HR.MarkingIntertwinesConj (galoisProjection (A := A) l S hm).ker l S' ph sp e

end Lv

def CurveWithActionIsSolution : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, IsCompatibleGaloisAction S mA →
  ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K),
  Continuous π ∧ Function.Surjective π ∧
  ∃ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite ∧ HR.InertiaInnerOutside π S₀ ∧
  ∃ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) ∧ HR.IsDensePlaceSet p PL ∧
    HR.FrG p l n g π c PL ∧
  ∃ al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker, HR.IsInertiaMarking π.ker c l S al ∧
    ∀ (g₁ : HE.GK K) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, π e = g₁ ∧ HR.MarkingIntertwinesConj π.ker l S gh al e

def CurveWithActionProperties : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ (mA : HE.GK K → L ≃+* L) (hA : IsCompatibleGaloisAction S mA), Leaves (A := A) p g l S hA.1

theorem map_cl {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (f : G ≃ₜ* H) (σ : G) :
    (Subgroup.zpowers σ).topologicalClosure.map f.toMulEquiv.toMonoidHom =
      (Subgroup.zpowers (f σ)).topologicalClosure := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
    show Subgroup.zpowers (f σ) = (Subgroup.zpowers σ).map f.toMulEquiv.toMonoidHom from
      (MonoidHom.map_zpowers f.toMulEquiv.toMonoidHom σ).symm, Subgroup.coe_map]
  exact f.toHomeomorph.image_closure _

theorem below_act {K : Type} [Field K] (g₁ : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act g₁ u) = HE.below u := by
  ext x
  show g₁.symm (algebraMap K (HE.Cl K) x) ∈ u ↔ algebraMap K (HE.Cl K) x ∈ u
  rw [AlgEquiv.commutes]

theorem curveWithActionIsSolution_of (hL : CurveWithActionProperties) : CurveWithActionIsSolution := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK L A _ _ _ _ S hC mA hA
  have Lv := hL p l n g hp hl hpl hn ka K hK L A S hC mA hA
  have hm := hA.1
  have := Lv.tg; have := Lv.cpt; have := Lv.t2; have := Lv.td
  let j := jx (A := A) l S hm
  let m : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃* (galoisProjection (A := A) l S hm).ker := MulEquiv.ofBijective j Lv.j_bijective
  let hme : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ (galoisProjection (A := A) l S hm).ker :=
    m.toEquiv.toHomeomorphOfContinuousOpen Lv.jcont Lv.jopen
  let al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* (galoisProjection (A := A) l S hm).ker :=
    { m with continuous_toFun := Lv.jcont, continuous_invFun := by exact hme.continuous_invFun }
  have hj : al.toMulEquiv.toMonoidHom = j := MonoidHom.ext fun _ => rfl
  choose W hW σ hσ using Lv.inert
  have hcl : ∀ i, (twStab (W i)).map j = (Subgroup.zpowers (j (σ i))).topologicalClosure := by
    intro i
    have ha : al (σ i) = j (σ i) := rfl
    have hc := map_cl al (σ i)
    rw [← hσ i, hj, ha] at hc
    exact hc
  obtain ⟨S₀, hS₀, hinn, hred⟩ := Lv.red
  refine ⟨TowerExtensionGroup (A := A) l S hm, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, galoisProjection l S hm, ?_, ?_, fun i => j (σ i), S₀, hS₀, hinn,
    {u | u ≠ ⊤ ∧ HE.below u ∉ S₀}, fun _ hu => hu.2, ?_, ?_, al, ?_, ?_⟩
  · let _ : TopologicalSpace (CurveTowerField (A := A) l S → CurveTowerField (A := A) l S) := towerPointwiseTopology₂ l S
    exact (continuous_fst.comp continuous_induced_dom :
      Continuous (fun e : TowerExtensionGroup (A := A) l S hm => (emb l S hm e).1))
  · intro g₁
    obtain ⟨gh, h1⟩ := Lv.lift g₁
    exact ⟨⟨(g₁, gh), h1⟩, rfl⟩
  · refine ⟨fun h => h.1 rfl, fun g₁ u hu => ⟨?_, by rw [below_act]; exact hu.2⟩, ?_⟩
    · intro h
      apply hu.1
      ext x
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have h2 : g₁ x ∈ HE.act g₁ u := by rw [h]; exact ValuationSubring.mem_top _
      have h3 := (ValuationSubring.mem_comap).mp h2
      simpa using h3
    · intro N hN hNn g₀ S' hS'
      obtain ⟨u, hu, hbS, ph, d, hd, hf, hg⟩ := Lv.den N hN hNn g₀ (S' ∪ S₀) (hS'.union hS₀)
      exact ⟨u, ⟨hu, fun h => hbS (Or.inr h)⟩, fun h => hbS (Or.inl h), ph, d, hd, hf, hg⟩
  · intro u hu
    obtain ⟨d, hd, L', A', _, _, _, _, S', hC', sp, hM, ph, hph, hk, e, hfr, hrel⟩ := hred u hu.1 hu.2
    refine ⟨d, hd, L', A', inferInstance, inferInstance, inferInstance, inferInstance, S', hC', sp, ?_,
      ph, hph, hk, e, hfr, hrel⟩
    intro i
    have hMi := hM i (W i) (hW i)
    obtain ⟨W0, hW0, f, hf⟩ := hMi
    exact ⟨W0, hW0, f, hf.trans (congrArg (fun H => MulAut.conj f • H) (hcl i))⟩
  · intro i
    refine ⟨W i, hW i, 1, ?_⟩
    rw [hj, hcl i, map_one, one_smul]
  · intro g₁ gh hgh
    refine ⟨⟨(g₁, gh), hgh⟩, rfl, fun s1 s2 hc => ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · show (1 : HE.GK K) = g₁ * 1 * g₁⁻¹
      simp
    · apply RingEquiv.ext
      intro x
      exact hc x

end CurveWithGaloisAction
end G
end PadicSections
