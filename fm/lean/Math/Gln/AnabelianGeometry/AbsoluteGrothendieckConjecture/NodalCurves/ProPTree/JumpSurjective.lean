import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.Normalisation

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ SemidirectProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] {m k : ℕ} {D : Fin m → Subgroup F} {vo vt : Fin k → Fin m}
  {yo yt t : Fin k → F}

theorem edge_function_eq_jump_of_presentation (hP : ProP p F) (hyo : ∀ e, yo e ∈ D (vo e)) (hyt : ∀ e, yt e ∈ D (vt e))
    (hrel : ∀ e : Fin k, t e * yo e * (t e)⁻¹ * yt e = 1)
    (hconn : ∀ b : Fin m → F → ZMod p, (∀ v : Fin m, IsLocallyConstant (b v)) →
      (∀ (v : Fin m) (f : F), ∀ d ∈ D v, b v (f * d) = b v f) →
      (∀ (e : Fin k) (f : F), b (vo e) (f * t e) = b (vt e) f) → ∀ (v v' : Fin m) (f f' : F), b v f = b v' f')
    (hpres : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ (φ : ∀ v : Fin m, D v →* P) (s : Fin k → P),
      (∀ v : Fin m, IsLocallyConstant (φ v)) →
      (∀ e : Fin k, s e * φ _ ⟨yo e, hyo e⟩ * (s e)⁻¹ * φ _ ⟨yt e, hyt e⟩ = 1) →
      ∃ (ψ : F →* P) (q : Fin m → P), IsLocallyConstant ψ ∧
        (∀ (v : Fin m) (d : D v), ψ d = q v * φ v d * (q v)⁻¹) ∧
        ∀ e : Fin k, ψ (t e) = q (vt e) * s e * (q (vo e))⁻¹)
    (hO : ∀ e, ∀ c ∈ Cyc (yt e), (t e)⁻¹ * c * t e ∈ D (vo e)) (hT : ∀ e, Cyc (yt e) ≤ D (vt e))
    (h : locallyConstantModP p (procyclicCosetSpace yt)) :
    ∃ f : locallyConstantModP p (pt_V D), ∀ z, f (pt_t D vt yt hT z) - f (pt_o D vo yt t hO z) = h z := by
  classical
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨v0⟩⟩
  · exact ⟨0, fun z => (hm.false (vo z.1)).elim⟩
  have : CompactSpace (procyclicCosetSpace yt) := pt_sig_cpt (A := F) fun e => Cyc (yt e)
  have : ContinuousSMul F (procyclicCosetSpace yt) := pt_sig_cs (A := F) fun e => Cyc (yt e)
  obtain ⟨N, hNo, hNn, hN⟩ := pt_unif (A := F) (h : procyclicCosetSpace yt → ZMod p) h.isLocallyConstant
  have := hNn
  obtain ⟨a, ha⟩ := hP N hNo hNn
  have hcard : Nat.card (F ⧸ N) = p ^ a := ha
  have : Finite (F ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hQ : IsPGroup p (F ⧸ N) := IsPGroup.of_card hcard
  have : Finite (pt_P p (F ⧸ N)) := pt_fin p _
  let hq : Fin k → F ⧸ N → ZMod p := fun e x => h ⟨e, ((Quotient.out x : F) : F ⧸ Cyc (yt e))⟩
  have hqmk : ∀ e (x : F), hq e (x : F ⧸ N) = h ⟨e, (x : F ⧸ Cyc (yt e))⟩ := by
    intro e x
    have h1 : ((Quotient.out (x : F ⧸ N) : F) : F ⧸ N) = x := QuotientGroup.out_eq' _
    have hx := QuotientGroup.eq.1 h1
    set y := Quotient.out (x : F ⧸ N)
    have hn : y * x⁻¹ ∈ N := by
      have := hNn.conj_mem _ (inv_mem hx) y
      convert this using 1
      group
    have hz : ((y * x⁻¹) • (⟨e, (x : F ⧸ Cyc (yt e))⟩ : procyclicCosetSpace yt)) = ⟨e, (y : F ⧸ Cyc (yt e))⟩ := by
      show (⟨e, ((y * x⁻¹ * x : F) : F ⧸ Cyc (yt e))⟩ : procyclicCosetSpace yt) = _
      rw [inv_mul_cancel_right]
    show h ⟨e, (y : F ⧸ Cyc (yt e))⟩ = _
    rw [← hz, hN _ hn]
  have hmemC : ∀ e, yt e ∈ Cyc (yt e) := fun e => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hqinv : ∀ e (x : F ⧸ N), hq e (x * ((yt e : F) : F ⧸ N)⁻¹) = hq e x := by
    intro e x
    induction x using QuotientGroup.induction_on with | _ g => ?_
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, hqmk, hqmk,
      QuotientGroup.mk_mul_of_mem g (inv_mem (hmemC e))]
  let φ : ∀ v, D v →* pt_P p (F ⧸ N) := fun v =>
    (SemidirectProduct.inr).comp ((QuotientGroup.mk' N).comp (D v).subtype)
  have hφv : ∀ v (d : D v), φ v d = inr ((d : F) : F ⧸ N) := fun _ _ => rfl
  let s : Fin k → pt_P p (F ⧸ N) := fun e => ⟨Multiplicative.ofAdd (hq e), ((t e : F) : F ⧸ N)⟩
  have hSl : ∀ e y, Multiplicative.toAdd (s e).left y = hq e y := fun _ _ => rfl
  have hSr : ∀ e, (s e).right = ((t e : F) : F ⧸ N) := fun _ => rfl
  have hφ : ∀ v, IsLocallyConstant (φ v) := fun v => by
    show IsLocallyConstant fun d : D v => (inr ((d : F) : F ⧸ N) : pt_P p (F ⧸ N))
    exact ((pt_mk_lc N hNo).comp_continuous continuous_subtype_val).comp _
  have hk : ∀ e, ((t e : F) : F ⧸ N) * ((yo e : F) : F ⧸ N) * ((t e : F) : F ⧸ N)⁻¹ =
      ((yt e : F) : F ⧸ N)⁻¹ := by
    intro e
    have := congrArg (fun z : F => (z : F ⧸ N)) (eq_inv_of_mul_eq_one_left (hrel e))
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this
  have hcmp : ∀ e, s e * φ _ ⟨yo e, hyo e⟩ * (s e)⁻¹ * φ _ ⟨yt e, hyt e⟩ = 1 := by
    intro e
    rw [hφv, hφv]
    refine SemidirectProduct.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      funext x
      rw [pt_mul_left, pt_mul_left, pt_inv_left, pt_mul_left]
      simp only [pt_inr_left, hSl, hSr, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
        SemidirectProduct.one_left, toAdd_one, Pi.zero_apply, add_zero]
      rw [mul_assoc x, hk, hqinv]
      ring
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.right_inr,
        hSr, SemidirectProduct.one_right]
      rw [hk]
      exact inv_mul_cancel _
  obtain ⟨ψ, q, hψ, hov1, hov2⟩ := hpres (pt_P p (F ⧸ N)) (isPGroup_functionSemidirectProduct hQ) φ s hφ hcmp
  obtain ⟨f, hf⟩ := pt_norm p N hNo hq ψ hψ q v0 (fun v d hd => hov1 v ⟨d, hd⟩) hov2 hconn
  refine ⟨f, fun z => ?_⟩
  obtain ⟨e, y⟩ := z
  induction y using QuotientGroup.induction_on with | _ x => ?_
  rw [pt_t_mk, pt_o_mk, hf, hqmk]
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
