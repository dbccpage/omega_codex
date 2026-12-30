import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.ClosedSurface

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem naturality_lemma1 : IsCoef p ℤ_[p] :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem na_zero (hA : Alg_Cut) (hL : LinkStatement p) (hS : Sec_Cut p) {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {g g' : ℕ} (hg : 0 < g)
    (s : Gen g 0 → V) (s' : Gen g' 0 → V) (d : ℤ_[p]) (hP : ProP p V) (hs : Pres p s) (hs' : surfaceRelator₄ s' = 1)
    (hom : ∀ l l' : V → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p s' l l' = d * omG p s l l')
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R] (hR : IsCoef p R)
    (ψ : V →* Rˣ) (hψ : Continuous fun v : V => (ψ v : R)) (φ φ' : V → R)
    (hφ : IsCoc ψ φ) (hφ' : IsCoc ψ⁻¹ φ') :
    (ev (ψ ∘ s') (φ ∘ s') (φ' ∘ s')).z = d • (ev (ψ ∘ s) (φ ∘ s) (φ' ∘ s)).z := by
  have hTR := hR.2.1
  have hCS := hR.2.2.2.2.2
  have h1 := hφ.2
  have h2 := hφ'.2
  have hLk := hL V g 0 s hP hs ℤ_[p] naturality_lemma1 1
    (by simp only [MonoidHom.one_apply, Units.val_one]; exact continuous_const)
  have hf0 : ∀ a : Gen g 0 → ℤ_[p], foxRelatorValue ((1 : V →* ℤ_[p]ˣ) ∘ s) a = 0 := fun a => fox_one_eq_zero_of_closed_surface hA a
  obtain ⟨l1, ⟨hl1, hl1s⟩, -⟩ := hLk.2 (Pi.single (ga (⟨0, hg⟩ : Fin g)) 1) (hf0 _)
  obtain ⟨l2, ⟨hl2, hl2s⟩, -⟩ := hLk.2 (Pi.single (gb (⟨0, hg⟩ : Fin g)) 1) (hf0 _)
  have hl1r : ∀ v w : V, l1 (v * w) = l1 v + l1 w := fun v w => by simpa using hl1.2 v w
  have hl2r : ∀ v w : V, l2 (v * w) = l2 v + l2 w := fun v w => by simpa using hl2.2 v w
  have hI1 : IsHom p ⊤ l1 := ⟨hl1.1.continuousOn, fun x _ y _ => hl1r x y⟩
  have hI2 : IsHom p ⊤ l2 := ⟨hl2.1.continuousOn, fun x _ y _ => hl2r x y⟩
  have homs : omG p s l1 l2 = 1 := by
    have e1 := congrFun hl1s
    have e2 := congrFun hl2s
    simp only [Function.comp_apply] at e1 e2
    simp [omG, e1, e2, Pi.single_apply]
  have homs' : omG p s' l1 l2 = d := by rw [hom l1 l2 hI1 hI2, homs, mul_one]
  have hl10 : l1 1 = 0 := by simpa using hl1r 1 1
  set am := algebraMap ℤ_[p] R with ham
  set A0 := (ev (ψ ∘ s) (φ ∘ s) (φ' ∘ s)).z with hA0
  have hQa : ∀ v w : V, am (l2 (v * w)) = am (l2 v) + ((1 : V →* Rˣ) v : R) * am (l2 w) := by
    intro v w; simp [hl2r]
  have hQb : ∀ v w : V, am (l1 (v * w)) = am (l1 v) + (((1 : V →* Rˣ)⁻¹ v : Rˣ) : R) * am (l1 w) := by
    intro v w; simp [hl1r]
  have hY2 : ∀ {g'' : ℕ} (S : Gen g'' 0 → V) (v w : FreeGroup (Gen g'' 0)),
      -(A0 * (FreeGroup.lift (fun j => (⟨(1 : V →* Rˣ) (S j), am (l2 (S j)), am (l1 (S j)), 0⟩ : TwistedHeisenbergMatrix R))
        (v * w)).z) =
      -(A0 * (FreeGroup.lift (fun j => (⟨(1 : V →* Rˣ) (S j), am (l2 (S j)), am (l1 (S j)), 0⟩ : TwistedHeisenbergMatrix R)) v).z) +
      -(A0 * (FreeGroup.lift (fun j => (⟨(1 : V →* Rˣ) (S j), am (l2 (S j)), am (l1 (S j)), 0⟩ : TwistedHeisenbergMatrix R)) w).z) +
      -(am (l1 (FreeGroup.lift S v) * l2 (FreeGroup.lift S w)) * A0) := by
    intro g'' S v w
    have hv := freeGroup_lift_heisenberg_entries (1 : V →* Rˣ) (fun v => am (l2 v)) (fun v => am (l1 v)) hQa hQb S (fun _ => (0 : R)) v
    have hw := freeGroup_lift_heisenberg_entries (1 : V →* Rˣ) (fun v => am (l2 v)) (fun v => am (l1 v)) hQa hQb S (fun _ => (0 : R)) w
    beta_reduce at hv hw
    rw [map_mul, TwistedHeisenbergMatrix.mul_def]
    simp only
    rw [hv.1, hv.2.2, hw.2.1, map_mul]
    simp only [MonoidHom.one_apply, Units.val_one]
    ring
  have hQev : ∀ {g'' : ℕ} (S : Gen g'' 0 → V),
      (FreeGroup.lift (fun j => (⟨(1 : V →* Rˣ) (S j), am (l2 (S j)), am (l1 (S j)), 0⟩ : TwistedHeisenbergMatrix R))
        (surfaceRelator₄ fun j : Gen g'' 0 => FreeGroup.of j)).z = am (omG p S l1 l2) := by
    intro g'' S
    rw [map_surfaceRelator₅]
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
    have := ev_one_z_closed_surface hA (fun j => am (l2 (S j))) (fun j => am (l1 (S j)))
    refine this.trans ?_
    simp only [omG, map_sum, map_sub, map_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hκ1 : -(am (l1 1 * l2 1) * A0) = 0 := by simp [hl10]
  have hPr : ∀ v w : FreeGroup (Gen g 0),
      (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), 0⟩ : TwistedHeisenbergMatrix R)) (v * w)).z =
        (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), 0⟩ : TwistedHeisenbergMatrix R)) v).z +
        (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), 0⟩ : TwistedHeisenbergMatrix R)) w).z +
        φ' (FreeGroup.lift s v) * ψ (FreeGroup.lift s v) * φ (FreeGroup.lift s w) := by
    intro v w
    have hv := freeGroup_lift_heisenberg_entries ψ φ φ' h1 h2 s (fun _ => (0 : R)) v
    have hw := freeGroup_lift_heisenberg_entries ψ φ φ' h1 h2 s (fun _ => (0 : R)) w
    beta_reduce at hv hw
    rw [map_mul, TwistedHeisenbergMatrix.mul_def]
    simp only
    rw [hv.1, hv.2.2, hw.2.1]
  have hPev : (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), 0⟩ : TwistedHeisenbergMatrix R))
      (surfaceRelator₄ fun j : Gen g 0 => FreeGroup.of j)).z = A0 := by
    rw [map_surfaceRelator₅]
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
    rfl
  have hc : Continuous fun q : V × V => φ' q.1 * ψ q.1 * φ q.2 + -(am (l1 q.1 * l2 q.2) * A0) :=
    (((hφ'.1.comp continuous_fst).mul (hψ.comp continuous_fst)).mul (hφ.1.comp continuous_snd)).add
      ((((continuous_algebraMap ℤ_[p] R).comp
        ((hl1.1.comp continuous_fst).mul (hl2.1.comp continuous_snd))).mul continuous_const).neg)
  obtain ⟨z, -, hz, -⟩ := hS V g 0 s hP hs R hR 1
    (by simp only [MonoidHom.one_apply, Units.val_one]; exact continuous_const)
    (fun v w => φ' v * ψ v * φ w + -(am (l1 v * l2 w) * A0)) hc
    (by simp [crossedHom_map_one_eq_zero ψ φ h1, hl10])
    (fun v w x => by
      have hU : (((ψ v)⁻¹ : Rˣ) : R) * (ψ v : R) = 1 := Units.inv_mul _
      simp only [MonoidHom.one_apply, Units.val_one, one_mul, h1, h2, map_mul, Units.val_mul,
        MonoidHom.inv_apply, hl1r, hl2r, map_add]
      linear_combination (φ' w * (ψ w : R) * φ x) * hU)
    (fun w => (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), 0⟩ : TwistedHeisenbergMatrix R)) w).z +
      -(A0 * (FreeGroup.lift (fun j => (⟨(1 : V →* Rˣ) (s j), am (l2 (s j)), am (l1 (s j)), 0⟩ : TwistedHeisenbergMatrix R)) w).z))
    (fun v w => by
      rw [hPr, hY2]
      simp only [MonoidHom.one_apply, Units.val_one, one_mul]
      ring)
    (by rw [hPev, hQev, homs, map_one]; ring)
  have hz' : ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w + -(am (l1 v * l2 w) * A0) := by
    intro v w
    have := hz v w
    simp only [MonoidHom.one_apply, Units.val_one, one_mul] at this
    rw [this]
    ring
  have key := rel_z ψ φ φ' z h1 h2 (fun v w => -(am (l1 v * l2 w) * A0)) hκ1 hz' s' hs'
    (fun w => -(A0 * (FreeGroup.lift
      (fun j => (⟨(1 : V →* Rˣ) (s' j), am (l2 (s' j)), am (l1 (s' j)), 0⟩ : TwistedHeisenbergMatrix R)) w).z))
    (hY2 s')
  beta_reduce at key
  rw [hQev s', homs', Fin.sum_univ_zero] at key
  rw [Algebra.smul_def]
  linear_combination -key
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
