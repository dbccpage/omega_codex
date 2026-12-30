import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem umap_ucls_eq_ucls_map₂ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {x y : Y} (p : Path x y) : umap f (discretePathClass p) = discretePathClass (p.map f.continuous) :=
  PathGroupoidUniversalGroup.lift_apply_ucls _ _ _ p

private theorem valueMap_eq_of_signedTranslate (e : El) {K : Type} [Finite K] (x : X K) (u : K) (y : MovingPointFibre x u) (s : ℤˣ)
    (t : Fin 2 → ℤ) (h : y.1.1.2 u = ((s : ℤ) : ℝ) • x.1.2 u + (2 : ℝ) • rv t) :
    e.Wm K y.1 = e.Wm K x := by
  refine ((e.cov.fib K x y.1).2 ⟨1, Function.update 1 u s, Function.update 0 u t, ?_, ?_, ?_⟩).symm
  · intro i j; simp
  · rw [one_smul, y.2.1]
  · intro i
    have hr : rm (x.1.2 i) 1 = x.1.2 i := by simp [rm]
    rw [hr]
    by_cases hi : i = u
    · subst hi
      rw [h]; funext k; simp [rv]
    · rw [y.2.2 i hi]; funext k; simp [Function.update_of_ne hi]

theorem ql2_of_k1_k2_df_ql0 (l : BaseFacts) (hK1 : K1) (hK2 : K2) (hDF : DiscreteSetFilling) (hQL0 : DivisionClosedGroup) : DivisionFact2 := by
  intro e K _ L x x' u hS b hb
  obtain ⟨h, hh⟩ := (hQL0 e K L x x' hS).1
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.1.pos.ne'
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.1.pos.ne'
  have hc : ∀ (z : X K) (k : K), z.1.2 k = (L : ℝ) • (h z).1.2 k := fun z k => congrFun (hh z).2.2 k
  have hx : ∀ k : K, x.1.2 k = (L : ℝ) • x'.1.2 k := fun k => congrFun hS.2.2 k
  let i : C(MovingPointFibre x u, MovingPointFibre x' u) :=
    ⟨fun y => ⟨h y.1, (hh y.1).2.1.symm.trans (y.2.1.trans hS.2.1), fun k hk =>
      smul_right_injective V hL ((hc y.1 k).symm.trans ((y.2.2 k hk).trans (hx k)))⟩,
      (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hi : ∀ (y : MovingPointFibre x u) (y' : MovingPointFibre x' u), y.1.1.2 u = (L : ℝ) • y'.1.1.2 u → i y = y' := by
    intro y y' H
    apply (hK1 e K x' u).1.injective
    have : (h y.1).1.2 u = y'.1.1.2 u := smul_right_injective V hL ((hc y.1 u).symm.trans H)
    exact congrArg (zz Complex.I) this
  have hD := (hDF (MovingPointFibre x u) (MovingPointFibre x' u) (fun y => zz Complex.I (y.1.1.2 u))
    (fun y => (L : ℂ) * zz Complex.I (y.1.1.2 u)) i (hK1 e K x u).1
    ((Homeomorph.mulLeft₀ (L : ℂ) hLc).isEmbedding.comp (hK1 e K x' u).1)
    (fun y => by
      show (L : ℂ) * zz Complex.I ((h y.1).1.2 u) = zz Complex.I (y.1.1.2 u)
      rw [hc y.1 u]; simp only [zz, Pi.smul_apply, smul_eq_mul]; push_cast; ring)
    (hK1 e K x u).2.1).2 (fb0 x u)
  have hP := (hK2 e K x u).2.2
  have hcl : IsClosed (Prod.snd '' (Prod.fst ⁻¹' {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} ∩ e.DivisionRelation L x x')) := by
    refine (IsCompact.image (IsClosed.isCompact (IsClosed.inter ?_ isClosed_closure))
      continuous_snd).isClosed
    rw [hP]; exact isClosed_closure.preimage continuous_fst
  have hb' : b ∈ closure {q | ∃ s t, e.PointMovesAlone x' u s t q} := by
    rw [← (hK2 e K x' u).2.2]; exact hb
  have key : {q | ∃ s t, e.PointMovesAlone x' u s t q} ⊆
      Prod.snd '' (Prod.fst ⁻¹' {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} ∩ e.DivisionRelation L x x') := by
    rintro q ⟨s, t, y', p', hy', rfl⟩
    obtain ⟨_, y, -, hy, -⟩ := (hK2 e K x u).1 s ((L : ℤ) • t)
    have e1 : i y = y' := hi y y' (by
      rw [hy, hy', hx u]; funext k; simp [rv]; ring)
    have e0 : i (fb0 x u) = fb0 x' u := hi _ _ (hx u)
    have hs := hD.1 y
    rw [e0, e1] at hs
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hs ⟨p', rfl⟩
    rw [umap_ucls_eq_ucls_map₂] at hp
    have hq : cls p' = cls ((p.map i.continuous).cast e0.symm e1.symm) := by
      rw [cls_cast]; exact congrArg Hat.of hp.symm
    refine ⟨(e.w (profinitePathMap (fb x u) (cls p)), _), ⟨?_, subset_closure ⟨y.1, y'.1,
      p.map (fb x u).continuous,
      ((p.map i.continuous).cast e0.symm e1.symm).map (fb x' u).continuous,
      fun r => (hh (p r).1).2, valueMap_eq_of_signedTranslate e x' u y' s t hy', ?_⟩⟩, rfl⟩
    · rw [hP]; exact subset_closure ⟨s, _, y, p, hy, rfl⟩
    · rw [hq, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]; rfl
  obtain ⟨⟨a, _⟩, ⟨h1, h2⟩, rfl⟩ := closure_minimal key hcl hb'
  exact ⟨a, h1, h2⟩

end PadicSections.GrothendieckTeichmullerTheory.R
