import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part08

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
open K

theorem ts_holds₂ : TransportedSquare := by
  intro Bs sq B Z Z' T J _ _ _ _ τ τ' w v w' v' φ φ' h h' y b y' b' π hπ π' hπ' c1 c2 c3 c4
    x1 x2 x1' x2' u1 u2 u1' u2' a1 a2 a3 a4 a5 a6 a7 a8 R p hp
  obtain ⟨q, hq, e⟩ := sq Bs Z T τ w v (fun z => (h z).1) (fun z => (h z).2) b y u1 u2 x1 x2 a5 a6 a1 a2 _ (P.inv hπ) p hp
  obtain ⟨q', hq', r1, r2⟩ := R q hq
  obtain ⟨p', hp', e'⟩ := sq Bs Z' T τ' w' v' (fun z => (h' z).1) (fun z => (h' z).2) y' b' x1' x2' u1' u2' a3 a4 a7 a8
    _ hπ' q' hq'
  have key : ∀ (L : Type) (ψ : C(PuncturedLineFamily τ, M L)) (ψ' : C(PuncturedLineFamily τ', M L)) c d,
      tr B c d (profinitePathMap (ψ.comp (PuncturedLineFamily.fib τ y)) q) = profinitePathMap (ψ'.comp (PuncturedLineFamily.fib τ' y')) q' →
      tr B (mv B c (profinitePathMap (ψ.comp w) π) (profinitePathMap (ψ'.comp w') π')) (mv B d (profinitePathMap (ψ.comp v) π) (profinitePathMap (ψ'.comp v') π'))
        (profinitePathMap (ψ.comp (PuncturedLineFamily.fib τ b)) p) = profinitePathMap (ψ'.comp (PuncturedLineFamily.fib τ' b')) p' := by
    intro L ψ ψ' c d r
    have f1 : profinitePathMap (PuncturedLineFamily.fib τ y) q = (profinitePathMap v π)⁻¹ * profinitePathMap (PuncturedLineFamily.fib τ b) p * profinitePathMap w π := by
      rw [← map_inv, e, map_inv]; group
    have f2 : profinitePathMap (PuncturedLineFamily.fib τ' b') p' = profinitePathMap v' π' * profinitePathMap (PuncturedLineFamily.fib τ' y') q' * (profinitePathMap w' π')⁻¹ := by rw [e']; group
    simp only [profinitePathMap_comp, tr, mv] at r ⊢
    rw [f1] at r
    rw [f2]
    simp only [map_mul, map_inv] at r ⊢
    rw [← r]; group
  exact ⟨p', hp', key _ (PuncturedLineFamily.up τ) (PuncturedLineFamily.up τ') c1 c2 r1, key _ φ φ' c3 c4 r2⟩

theorem rep_eq {X J : Type} [TopologicalSpace X] {l l' : C(X, M J)} {h : X → J → ℂ} (r : Rep l h) (r' : Rep l' h) :
    l = l' := ContinuousMap.ext fun x => by
  obtain ⟨a, e, t⟩ := r x
  obtain ⟨a', e', t'⟩ := r' x
  rw [t, t', Subtype.ext (e.trans e'.symm)]

theorem cv_unique₂ {J : Type} {h : ℝ → J → ℂ} {g g' : G (M J)} (r : Cv h g) (r' : Cv h g') : g = g' := by
  obtain ⟨γ, a, rfl⟩ := r
  obtain ⟨γ', a', rfl⟩ := r'
  rw [rep_eq a a']

theorem cv_comp_gmap_fg {I J : Type} (j : J ↪ I) {h : ℝ → I → ℂ} {g : G (M I)} (r : Cv h g) :
    Cv (fun s k => h s (j k)) (profinitePathMap (fg j) g) := by
  obtain ⟨γ, a, rfl⟩ := r
  refine ⟨(fg j).comp γ, fun s => ?_, by rw [curveClass₂, gmap_cls_eq_cls_map]; rfl⟩
  obtain ⟨b, e, t⟩ := a s
  exact ⟨forgetConfiguration j b, funext fun k => congrFun e (j k), congrArg (fg j) t⟩

theorem mem_P_of_cv {J : Type} {h : ℝ → J → ℂ} {g : G (M J)} (r : Cv h g) {a b : PlaneConfiguration J} (ha : a.1 = h 0) (hb : b.1 = h 1) :
    g ∈ P (mk a) (mk b) := by
  obtain ⟨γ, r, rfl⟩ := r
  obtain ⟨a', e, t⟩ := r 0
  obtain ⟨b', e', t'⟩ := r 1
  rw [Subtype.ext (ha.trans e.symm), Subtype.ext (hb.trans e'.symm), ← t, ← t']
  exact cls_mem _

theorem fg_opt {I T : Type} (k : I ↪ T) (g : G (M (Option T))) :
    profinitePathMap (fg .some) (profinitePathMap (fg k.optionMap) g) = profinitePathMap (fg k) (profinitePathMap (fg .some) g) := by
  rw [← profinitePathMap_comp, ← profinitePathMap_comp, ← fg_trans, ← fg_trans]; rfl

theorem polynomialFamily_l1 : L1 := by
  intro Bs p3 sq pu lu fa l0 m B sy I T J _ _ k s s' c1 m1 c2 m2 c3 c4 d1 n1 d2 n2 o1 o2 z1 z2 R q0 h0
  have : Finite I := Finite.of_injective k k.injective
  have : Nontrivial T := k.injective.nontrivial
  obtain ⟨q, hq, a1, a2, a3⟩ := l0 Bs sq I T J k s q0 h0
  obtain ⟨q', hq', r1, r2⟩ := R q hq
  obtain ⟨κ, hκ⟩ := lu m B sy
  have f1 : s'.z2 = profinitePathMap (inc _) q' * s'.z1 * (profinitePathMap (inc _) q')⁻¹ := by
    have : lp s'.z2 m = lp (profinitePathMap (inc _) q' * s'.z1 * (profinitePathMap (inc _) q')⁻¹) m := by
      rw [lp_conj, ← z1, ← z2, ← r1, eq_mul_inv_of_mul_eq a1]
      simp only [tr, map_mul, map_inv]; group
    exact (hκ (ProfiniteGrp.of _) _).symm.trans ((congrArg (fun g => zp g κ) this).trans (hκ (ProfiniteGrp.of _) _))
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := s'.ha
  have ρ1 : s'.ρ1 ∈ P (fg k.optionMap (inc _ s'.x1)) (inc _ s'.x0) :=
    mem_P_of_cv s'.hρ.1 (a := forgetConfiguration k.optionMap (lineToConf _ s'.x1)) (b := lineToConf _ s'.x0)
      (by funext o; cases o <;> simp [forgetConfiguration, lineToConf, b1, b3]) (by funext o; cases o <;> simp [lineToConf, b2, b5])
  have ρ2 : s'.ρ2 ∈ P (fg k.optionMap (inc _ s'.y1)) (inc _ s'.y0) :=
    mem_P_of_cv s'.hρ.2.1 (a := forgetConfiguration k.optionMap (lineToConf _ s'.y1)) (b := lineToConf _ s'.y0)
      (by funext o; cases o <;> simp [forgetConfiguration, lineToConf, b1, b4]) (by funext o; cases o <;> simp [lineToConf, b2, b6])
  have ρe : profinitePathMap (fg .some) s'.ρ1 = profinitePathMap (fg .some) s'.ρ2 := cv_unique₂ (cv_comp_gmap_fg .some s'.hρ.1) (cv_comp_gmap_fg .some s'.hρ.2.1)
  obtain ⟨p', hp', e⟩ := (Bs.ex I _ s'.x0 s'.y0).surjOn
    (a := s'.ρ2 * profinitePathMap (fg k.optionMap) (profinitePathMap (inc _) q') * s'.ρ1⁻¹)
    ⟨P.mul (P.mul ρ2 (P.map _ (P.map _ hq'))) (P.inv ρ1), by
      rw [map_mul, map_mul, map_inv, fg_opt, fg_inc_one, map_one, ρe]; group⟩
  obtain ⟨t, ht, g1, g2, g3⟩ := l0 Bs sq I T J k s' p' hp'
  have tq : t = q' := by
    refine (Bs.ex T _ s'.x1 s'.y1).injOn ht hq' (inv_mul_eq_one.1 ?_)
    refine fa p3 I T k _ _ s'.ac.1 (lineToConf _ s'.x1) _ (by funext o; cases o <;> simp [lineToConf, b1, b3]) s'.hz.1 _
      (mem_Pi.2 (P.mul (P.inv (P.map (inc _) ht)) (P.map (inc _) hq'))) ?_ ?_ ?_
    · rw [f1] at g1
      calc _ = (profinitePathMap (inc _) t)⁻¹ * (profinitePathMap (inc _) q' * s'.z1 * (profinitePathMap (inc _) q')⁻¹ * profinitePathMap (inc _) t) *
            (profinitePathMap (inc _) t)⁻¹ * profinitePathMap (inc _) q' := by group
        _ = _ := by rw [g1]; group
    · rw [map_mul, map_inv, fg_inc_one, fg_inc_one]; group
    · rw [e, inv_mul_cancel_right] at g2
      rw [map_mul, map_inv, mul_left_cancel g2, inv_mul_cancel]
  subst tq
  refine ⟨p', hp', ?_, ?_⟩
  · have := (pu m B sy _ _ k.optionMap _ _ _ _).2.1 c1 m1 c2 m2 d1 n1 d2 n2 o1 o2 _ (P.map (inc _) hq)
    rw [e, ← r1, this, eq_mul_inv_of_mul_eq a2]
    simp only [tr, mv, map_mul, map_inv]; group
  · rw [eq_mul_inv_of_mul_eq g3, ← r2, eq_mul_inv_of_mul_eq a3]
    simp only [tr, mv, map_mul, map_inv]; group

end PadicSections.GrothendieckTeichmullerTheory.X.D
