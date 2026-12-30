import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem exists_monodromy_of_free_deck_cocycle {E Y N : Type} [TopologicalSpace E] [TopologicalSpace Y] [Monoid N] (f : C(E, Y))
    (cov : IsCoveringMap f) (hs : Function.Surjective f) (R : E → E → N → Prop)
    (ex : ∀ x y, f x = f y ↔ ∃ A, R x y A)
    (cp : ∀ x y z A B, R x y A → R y z B → R x z (A * B))
    (tv : ∀ x A, R x x A → A = 1)
    (dk : ∀ x y A, R x y A → ∃ φ : E → E, Continuous φ ∧ (∀ z, R z (φ z) A) ∧ φ x = y) (x0 : E) :
    ∃ F : PathGroupoidUniversalGroup Y →* Nˣ, ∀ y (p : Path x0 y) A, R x0 y A → (F (discretePathClass (p.map f.continuous)) : N) = A := by
  have un : ∀ x y A B, R x y A → R x y B → A = B := fun x y A B hA hB => by
    obtain ⟨C, hC⟩ := (ex y x).1 ((ex x y).2 ⟨A, hA⟩).symm
    rw [← mul_one A, ← tv _ _ (cp _ _ _ _ _ hC hB), ← mul_assoc, tv _ _ (cp _ _ _ _ _ hA hC), one_mul]
  have eu : ∀ x y, f x = f y → ∃ A : Nˣ, R x y A := fun x y h => by
    obtain ⟨A, hA⟩ := (ex x y).1 h
    obtain ⟨C, hC⟩ := (ex y x).1 h.symm
    exact ⟨⟨A, C, tv _ _ (cp _ _ _ _ _ hA hC), tv _ _ (cp _ _ _ _ _ hC hA)⟩, hA⟩
  have sg : ∀ a, ∃ e, f e = a ∧ (a = f x0 → e = x0) := fun a => by
    by_cases h : a = f x0
    · exact ⟨x0, h.symm, fun _ => rfl⟩
    · obtain ⟨e, he⟩ := hs a
      exact ⟨e, he, fun h' => (h h').elim⟩
  choose σ hσ hσ0 using sg
  have lf : ∀ (a b : Y) (p : Path a b), ∃ A : Nˣ, ∀ (y : E) (Γ : Path (σ a) y) (q : Path a b),
      p.Homotopic q → (∀ s, f (Γ s) = q s) → R (σ b) y A := fun a b p => by
    have h0 : ∀ q : Path a b, (q : C(unitInterval, Y)) 0 = f (σ a) := fun q => by simp [hσ]
    have h1 : f (σ b) = f (cov.liftPath p (σ a) (h0 p) 1) := by
      have := congrFun (cov.liftPath_lifts p (σ a) (h0 p)) 1
      rw [hσ]
      simpa using this.symm
    obtain ⟨A, hA⟩ := eu _ _ h1
    refine ⟨A, fun y Γ q H hq => ?_⟩
    have e1 := cov.liftPath_apply_one_eq_of_homotopicRel H (σ a) (h0 p) (h0 q)
    have e2 : (Γ : C(unitInterval, E)) = cov.liftPath q (σ a) (h0 q) :=
      (cov.eq_liftPath_iff' _).2 ⟨funext hq, Γ.source⟩
    have e3 : cov.liftPath p (σ a) (h0 p) 1 = y := e1.trans (by
      have := congrArg (fun g : C(unitInterval, E) => g 1) e2
      exact this.symm.trans Γ.target)
    rwa [e3] at hA
  have lx : ∀ (a b : Y) (p : Path a b), ∃ (y : E) (Γ : Path (σ a) y), ∀ s, f (Γ s) = p s := fun a b p => by
    obtain ⟨Γ, h1, h2⟩ := cov.exists_path_lifts p (σ a) (by simp [hσ])
    exact ⟨Γ 1, ⟨Γ, h2, rfl⟩, congrFun h1⟩
  choose φ hφ using lf
  refine ⟨PathGroupoidUniversalGroup.lift φ ?_ ?_, ?_⟩
  · intro a b c p q
    obtain ⟨y, Γ, hΓ⟩ := lx a b p
    obtain ⟨z, Δ, hΔ⟩ := lx b c q
    have hp := hφ a b p y Γ p (.refl _) hΓ
    have hq := hφ b c q z Δ q (.refl _) hΔ
    obtain ⟨ψ, hc, hR, rfl⟩ := dk _ _ _ hp
    have := hφ a c (p.trans q) _ (Γ.trans (Δ.map hc)) _ (.refl _) (fun s => by
      simp only [Path.trans_apply]
      split_ifs
      · exact hΓ _
      · exact ((ex _ _).2 ⟨_, hR _⟩).symm.trans (hΔ _))
    exact Units.ext (un _ _ _ _ this (cp _ _ _ _ _ hq (hR z)))
  · intro a b p q H
    obtain ⟨y, Γ, hΓ⟩ := lx a b q
    exact Units.ext (un _ _ _ _ (hφ a b p y Γ q H hΓ) (hφ a b q y Γ q (.refl _) hΓ))
  · intro y p A hA
    rw [PathGroupoidUniversalGroup.lift_apply_ucls]
    have := hφ _ _ (p.map f.continuous) y (p.cast (hσ0 _ rfl) rfl) _ (.refl _) (fun s => rfl)
    rw [hσ0 (f y) ((ex _ _).2 ⟨A, hA⟩).symm] at this
    exact un _ _ _ _ this hA

private def am (g : SL(2, ℤ)) (s : ℤˣ) (t : Fin 2 → ℤ) : M3 :=
  aff ((s : ℤ) • g.1.map Int.cast) fun k => ((2 * t k : ℤ) : ProfiniteIntegerRing₂)

private theorem am_mul (g g' : SL(2, ℤ)) (s s' : ℤˣ) (t t' : Fin 2 → ℤ) :
    am (g * g') (s * s') ((s' : ℤ) • t ᵥ* g'.1 + t') = am g s t * am g' s' t' := by
  unfold am aff
  rw [fromBlocks_multiply]
  congr 1
  · refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, -zsmul_eq_mul]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · simp
  · refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, vecMul, dotProduct, -zsmul_eq_mul]
    simp only [zsmul_eq_mul]
    ring
  · simp

private theorem isDeckRelated_trans₂ {K : Type} {x y z : X K} {g g' s s' t t'} (h : IsDeckRelated x y g s t) (h' : IsDeckRelated y z g' s' t') :
    IsDeckRelated x z (g * g') (s * s') fun i => (s' i : ℤ) • t i ᵥ* g'.1 + t' i := by
  refine ⟨fun i j => ?_, by rw [h.2.1, h'.2.1, mul_smul], fun i => ?_⟩
  · have e : (g * g').1 - 1 = (g.1 - 1) * g'.1 + (g'.1 - 1) := by
      rw [Matrix.SpecialLinearGroup.coe_mul]; noncomm_ring
    have e' := congrFun (congrFun e i) j
    rw [Matrix.sub_apply] at e'
    rw [e', Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => (h.1 i k).mul_right _) (h'.1 i j)
  · rw [h'.2.2, h.2.2]
    funext k
    simp [rm, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem am_eq_one_of_isDeckRelated_self {K : Type} {x : X K} {g s t} (h : IsDeckRelated x x g s t) (i : K) : am g (s i) (t i) = 1 := by
  have e := h.2.2 i
  have r1 : ∀ v, rm v 1 = v := fun v => by simp [rm]
  have r2 : ∀ v, rm v (-1) = -v := fun v => by
    funext k
    fin_cases k <;> simp [rm, vecMul, dotProduct]
  have bad : ¬ ∀ k, x.1.2 i k = -x.1.2 i k + 2 * t i k := fun hb =>
    x.2.1 i fun k => ⟨t i k, by have := hb k; push_cast; linarith⟩
  have good : (∀ k, (t i k : ℝ) = 0) → ((s i : ℤ) • g.1.map Int.cast : M2) = 1 → am g (s i) (t i) = 1 := fun h1 h2 => by
    have : t i = 0 := funext fun k => by exact_mod_cast h1 k
    rw [am, h2, this, aff, ← fromBlocks_one]
    congr 1
  rcases eq_one_or_neg_one_of_smul_eq h.1 h.2.1.symm with rfl | rfl <;> rcases Int.units_eq_one_or (s i) with hs | hs
  · refine good (fun k => ?_) (by simp [hs])
    have := congrFun e k
    simpa [r1, hs] using this
  · refine (bad fun k => ?_).elim
    have := congrFun e k
    simpa [r1, hs] using this
  · refine (bad fun k => ?_).elim
    have := congrFun e k
    simpa [r2, hs] using this
  · refine good (fun k => ?_) ?_
    · have := congrFun e k
      simpa [r2, hs] using this
    · rw [hs]
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp

private instance : CompactSpace M3 := inferInstanceAs (CompactSpace (_ → _ → ProfiniteIntegerRing₂))
private instance : TotallyDisconnectedSpace M3 := inferInstanceAs (TotallyDisconnectedSpace (_ → _ → ProfiniteIntegerRing₂))
private instance : TotallyDisconnectedSpace M3ˣ :=
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem ro : UniformizationPathLifting := by
  intro W Wm hA hC
  have H : ∀ (K : Type) [Finite K] (x : X K) (i : K), ∃ F : G (MM K) →ₜ* M3ˣ,
      ∀ y (p : Path x y) g s t, IsDeckRelated x y g s t → (F (profinitePathMap (Wm K) (cls p)) : M3) = am g (s i) (t i) := by
    intro K _ x i
    obtain ⟨F, hF⟩ := exists_monodromy_of_free_deck_cocycle (Wm K) (hC.cov K).1 (hC.cov K).2.1
      (fun x y A => ∃ g s t, IsDeckRelated x y g s t ∧ A = am g (s i) (t i))
      (fun x y => (hC.fib K x y).trans ⟨fun ⟨g, s, t, h⟩ => ⟨_, g, s, t, h, rfl⟩,
        fun ⟨_, g, s, t, h, _⟩ => ⟨g, s, t, h⟩⟩)
      (by
        rintro x y z _ _ ⟨g, s, t, h, rfl⟩ ⟨g', s', t', h', rfl⟩
        exact ⟨_, _, _, isDeckRelated_trans₂ h h', (am_mul ..).symm⟩)
      (by
        rintro x _ ⟨g, s, t, h, rfl⟩
        exact am_eq_one_of_isDeckRelated_self h i)
      (by
        rintro x y _ ⟨g, s, t, h, rfl⟩
        obtain ⟨φ, h1, h2, h3⟩ := exists_continuous_deck_of_isDeckRelated h
        exact ⟨φ, h1, fun z => ⟨g, s, t, h2 z, rfl⟩, h3⟩) x
    refine ⟨Hat.lift F, fun y p g s t h => ?_⟩
    rw [gmap_cls_eq_cls_map, cls, Hat.lift_of]
    exact hF y p _ ⟨g, s, t, h, rfl⟩
  choose F hF using H
  obtain ⟨a, ha, -⟩ := hC.rep Empty ⟨(I, Empty.elim), fun i => i.elim, fun i => i.elim⟩
  refine ⟨⟨W, Wm, fun {K} _ x i c => F K x i c, mk (forgetConfiguration .inl a), hA, hC, fun K _ x hx => ?_,
    fun K _ x i => ⟨(Units.continuous_val.comp (F K x i).continuous).continuousOn,
      fun a _ b _ => by simp only [map_mul, Units.val_mul]⟩,
    fun K _ x y p g s t i h => hF K x i y p g s t h⟩⟩
  obtain ⟨b, hb, e⟩ := hC.rep K x
  rw [e]
  change mk (forgetConfiguration .inl b) = _
  congr 1
  refine Subtype.ext (funext fun k => ?_)
  change b.1 (.inl k) = a.1 (.inl k)
  rw [ha, hb]
  simp [hx]

end PadicSections.GrothendieckTeichmullerTheory.R
