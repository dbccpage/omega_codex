import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.FiltrationModuloConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Antisymmetry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.LeadingTerms

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} {Λ : KernelMeasureFiltration A}

def shuffleSumTestFn {j k : ℕ} (a : ℕ) (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) : LocallyConstant (Fin j → F) (ZMod (p ^ k)) :=
  ∑ π ∈ BlockShuffles j a, φ.comap ⟨fun t => t ∘ π, continuous_pi fun i => continuous_apply (π i)⟩
omit [Group F] [Pf F] in
theorem shuffleSumTestFn_apply {j k : ℕ} (a : ℕ) (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) (t) : shuffleSumTestFn a φ t = ∑ π ∈ BlockShuffles j a, φ (t ∘ π) :=
  map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k)) t) _ _

theorem Pm_boundingMeasure (bm : FilledCuspLemma3) (tl : ProcyclicSubgroupLemma) (h1 : Λ.J1) (c : Multiplicative ℤ_[p] →ₜ* F) (hc : Function.Injective c) {j : ℕ} {b : lastCuspAutGroup A}
    (h : b ∈ trivialModFiltrationAut Λ (j + 1)) : KillsShuffles (boundingMeasure Λ j b) := by
  obtain ⟨m1, m2⟩ := boundsLeadingCocycle_boundingMeasure bm h
  intro a a1 a2 k φ ψ hψ
  rw [show ψ = shuffleSumTestFn a φ from LocallyConstant.ext fun t => by rw [hψ, shuffleSumTestFn_apply]]
  refine tl p F c j (fun k φ => boundingMeasure Λ j b k (shuffleSumTestFn a φ)) hc ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => m1.2 k k' θ _ _ fun t => ?_⟩ (fun k φ ψ hT => ?_) k φ
  · refine Eq.trans (congrArg (boundingMeasure Λ j b k) ?_) (m1.1 k _ _)
    ext t
    simp [shuffleSumTestFn_apply, Finset.sum_add_distrib]
  · simp only [shuffleSumTestFn_apply, map_sum, h]
  · obtain ⟨q, hq⟩ := A.onto (c (ofAdd 1))
    have e := m2 q k (shuffleSumTestFn a φ) (shuffleSumTestFn a ψ) fun t => by
      simp only [shuffleSumTestFn_apply, hT _, map_one, one_mul, hq]; rfl
    rw [(h1 j _ (Λ.ms _ _ (h.2 q))).2 ⟨_, h.2 q, rfl⟩ a a1 a2 k φ _ (shuffleSumTestFn_apply a φ)] at e
    exact (sub_eq_zero.1 e.symm).symm

theorem relator_eq_castSucc_mul_last {D : Type} [Group D] (a b : Fin g → D) (c : Fin (n + 1) → D) :
    rel a b c = rel a b (fun i => c i.castSucc) * c (Fin.last n) := by
  simp only [rel, List.ofFn_succ_last, List.prod_append, List.prod_singleton, mul_assoc]

theorem map_relator_eq_one_of_map_cusps_eq_one {D R : Type} [Group D] [CommGroup R] (κ : D →* R) (a b : Fin g → D) (c : Fin n → D) (h : ∀ i, κ (c i) = 1) : κ (rel a b c) = 1 := by
  simp only [rel, map_mul, map_list_prod]
  rw [List.prod_eq_one, List.prod_eq_one, one_mul] <;> simp [h]

theorem pr_mul_cusp_inv_eq_zero_of_invariant (cu : HyperbolicSurfaceCuspLemma) (tl : ProcyclicSubgroupLemma) (S : ProPSurfaceGroup p g n F) (Sc : ∀ i t, S.c i t = A.φ (A.T.c i.castSucc t)) (j : ℕ) (i : Fin n) (l : Fin (n + 1)) (w : P)
    (h4 : IsConj (A.T.c l (ofAdd 1)) w) (hβ : w * (A.T.c i.castSucc (ofAdd 1))⁻¹ ∈ Λ.H (j + 1)) (k) (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)))
    (hφ : ∀ (x : F) t, φ (x • t) = φ t) : Λ.pr (j + 1) (w * (A.T.c i.castSucc (ofAdd 1))⁻¹) k φ = 0 := by
  obtain ⟨c1', c2, c3⟩ := (cu p g n F S A.hyp).2.2 i
  have b2 : A.φ w = A.φ (A.T.c i.castSucc (ofAdd 1)) := by
    have := filtration_antitone₂ Λ (show 1 ≤ j + 1 by omega) hβ
    rw [Λ.one] at this
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]; exact this
  have h5 : IsConj (A.φ (A.T.c l (ofAdd 1))) (S.c i (ofAdd 1)) := by
    rw [Sc, ← b2]
    exact A.φ.toMonoidHom.map_isConj h4
  have h6 : l = i.castSucc := by
    revert h5
    refine Fin.lastCases (fun h5 => ?_) (fun l h5 => ?_) l
    · rw [show A.φ (A.T.c (Fin.last n) (ofAdd 1)) = 1 from map_lastCusp_eq_one A 1, isConj_one_right] at h5
      have : (1 : ℤ_[p]) = 0 := c1' (h5.trans (map_one _).symm)
      exact absurd this one_ne_zero
    · rw [← Sc] at h5
      rw [(c3 l 1 h5).1]
  rw [h6] at h4
  obtain ⟨y, hy⟩ := isConj_iff.1 h4
  set d := A.T.c i.castSucc (ofAdd 1) with hd
  obtain ⟨t, ht⟩ := c2 (A.φ y) (by
    have := congrArg A.φ hy
    rw [b2, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at this
    rw [Sc]; exact this)
  let z := y * (A.T.c i.castSucc t)⁻¹
  have hz : w * d⁻¹ = z * (d * z⁻¹ * d⁻¹) := by
    have : d * A.T.c i.castSucc t = A.T.c i.castSucc t * d := by rw [hd, ← map_mul, ← map_mul, mul_comm]
    rw [← hy]; simp only [z, mul_inv_rev, inv_inv]
    rw [← mul_assoc d, this]; group
  have key : ∀ l, z ∈ Λ.H l → ∀ k φ ψ, IsScaledPullback 1 (S.c i (ofAdd 1) • ·) φ ψ → Λ.pr l (w * d⁻¹) k φ = Λ.pr l z⁻¹ k ψ - Λ.pr l z⁻¹ k φ := fun l hl k φ ψ h => by
    rw [Sc] at h
    rw [hz, Λ.mul _ _ _ _ hl _ ((Λ.no _).conj_mem _ (inv_mem hl) d), filtration_pr_conj₂ Λ _ _ _ _ _ _ (inv_mem hl) h, filtration_pr_inv₂ Λ _ _ φ _ hl]
    ring
  have hl : ∀ l, l ≤ j → z ∈ Λ.H (l + 1) := fun l => by
    induction l with
    | zero =>
      intro _
      rw [zero_add, Λ.one]
      change A.φ _ = 1
      simp only [z]
      rw [map_mul, map_inv, ht, Sc, mul_inv_cancel]
    | succ l ih =>
      intro h
      have h1 := ih (by omega)
      refine inv_mem_iff.1 ((Λ.ker _ _ (inv_mem h1)).2 (tl p F (S.c i) l _ c1' (Λ.ms _ _ (inv_mem h1)) fun k φ ψ h2 => ?_))
      have := key _ h1 k φ ψ h2
      rw [(Λ.ker _ _ (filtration_antitone₂ Λ (by omega) hβ)).1 (filtration_antitone₂ Λ (by omega) hβ)] at this
      exact (sub_eq_zero.1 this.symm).symm
  rw [key _ (hl j le_rfl) k φ φ fun t => by simp [hφ], sub_self]

theorem boundingMeasure_snoc_sub_cons_eq_zero (bm : FilledCuspLemma3) (cu : HyperbolicSurfaceCuspLemma) (tl : ProcyclicSubgroupLemma) (h2 : Λ.J2) (S : ProPSurfaceGroup p g n F) (Sc : ∀ i t, S.c i t = A.φ (A.T.c i.castSucc t)) {j : ℕ} {b : lastCuspAutGroup A}
    (h : b ∈ trivialModFiltrationAut Λ (j + 1)) {f : P} (hf : f ∈ Λ.H (j + 1)) (e : Λ.pr (j + 1) f = boundingMeasure Λ j b) (k) (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k)))
    (ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) (hφ : ∀ (x : F) t, φ (x • t) = φ t) (hψ : ∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) :
    boundingMeasure Λ j b k ψ = 0 := by
  have hq : ∀ q, f * b.1.1 q * f⁻¹ * q⁻¹ ∈ Λ.H (j + 2) := fun q => by
    have h3 := (Λ.no _).conj_mem _ (inv_mem hf) q
    rw [show f * b.1.1 q * f⁻¹ * q⁻¹ = f * (b.1.1 q * q⁻¹) * (q * f⁻¹ * q⁻¹) by group]
    refine (Λ.ker _ _ (mul_mem (mul_mem hf (h.2 q)) h3)).2 fun k φ => ?_
    have hT : IsScaledPullback 1 (A.φ q • ·) φ (gsT 1 _ (continuous_const_smul (A.φ q)) φ) := fun _ => rfl
    rw [Λ.mul _ _ _ _ (mul_mem hf (h.2 q)) _ h3, Λ.mul _ _ _ _ hf _ (h.2 q), filtration_pr_conj₂ Λ _ _ _ _ _ _ (inv_mem hf) hT, filtration_pr_inv₂ Λ _ _ _ _ hf,
      (boundsLeadingCocycle_boundingMeasure bm h).2 q k φ _ hT, e]
    ring
  let κ : P →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk' (fun q => ofAdd (Λ.pr (j + 2) (f * b.1.1 q * f⁻¹ * q⁻¹) k φ)) fun x y => by
    rw [show f * b.1.1 (x * y) * f⁻¹ * (x * y)⁻¹ = f * b.1.1 x * f⁻¹ * x⁻¹ * (x * (f * b.1.1 y * f⁻¹ * y⁻¹) * x⁻¹) by rw [map_mul]; group,
      Λ.mul _ _ _ _ (hq x) _ ((Λ.no _).conj_mem _ (hq y) x), filtration_pr_conj₂ Λ _ _ φ φ _ _ (hq y) fun t => by simp [hφ], ofAdd_add]
  obtain ⟨-, -, b3, s, b4⟩ := Bl_of_mem_trivialModFiltrationAut h
  have h3 := congrArg κ A.T.one
  rw [relator_eq_castSucc_mul_last, map_mul, map_relator_eq_one_of_map_cusps_eq_one κ _ _ _ fun i => congrArg ofAdd (pr_mul_cusp_inv_eq_zero_of_invariant cu tl S Sc (j + 1) i (s i.castSucc) _
    ((b4 i.castSucc).trans (isConj_iff.2 ⟨f, rfl⟩)) (hq _) k φ hφ), one_mul, κ.map_one] at h3
  have h4 : Λ.pr (j + 2) (f * b.1.1 (A.c 1) * f⁻¹ * (A.c 1)⁻¹) k φ = 0 := congrArg toAdd h3
  rw [show b.1.1 (A.c 1) = A.c 1 by simpa using b3 1, h2 j f hf 1 k φ ψ hψ, e] at h4
  simpa using h4

theorem exists_boundingMeasure_eq_leadingMeasure (bm : FilledCuspLemma3) (qs : FilledCuspLemma1) (h2 : Λ.J2) (h4 : Λ.J4) {j : ℕ} {f : P} (hf : f ∈ Λ.H (j + 1))
    (h : ∀ k (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))) (ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))),
      (∀ (x : F) t, φ (x • t) = φ t) → (∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) → Λ.pr (j + 1) f k ψ = 0) :
    ∃ b ∈ trivialModFiltrationAut Λ (j + 1), boundingMeasure Λ j b = Λ.pr (j + 1) f := by
  obtain ⟨S, Sa, Sb, Sc⟩ := qs p g n P F A
  have hN : ∀ l, Λ.H (l + 1) ≤ A.N := fun l => Λ.one ▸ filtration_antitone₂ Λ (by omega)
  have hc : f * A.c 1 * f⁻¹ * (A.c 1)⁻¹ ∈ Λ.H (j + 2) := by
    have := inv_mem (Λ.comm _ _ (map_lastCusp_eq_one A 1) _ hf)
    simpa [mul_assoc] using this
  let y : Fin (n + 1) → P := Fin.snoc (fun _ => 1) f
  let z : Fin (n + 1) → P := fun i => y i * A.T.c i (ofAdd 1) * (y i)⁻¹
  have z1 : ∀ i : Fin n, z i.castSucc = A.T.c i.castSucc (ofAdd 1) := fun i => by simp [z, y]
  have z2 : z (Fin.last n) = f * A.c 1 * f⁻¹ := by simp [z, y, FilledCuspSurfaceGroup.c]
  have hr : rel A.T.a A.T.b z = (A.c 1)⁻¹ * (f * A.c 1 * f⁻¹ * (A.c 1)⁻¹) * (A.c 1)⁻¹⁻¹ := by
    have := A.T.one
    rw [relator_eq_castSucc_mul_last, mul_eq_one_iff_eq_inv] at this
    rw [relator_eq_castSucc_mul_last, funext z1, this, z2]
    simp [FilledCuspSurfaceGroup.c, mul_assoc]
  obtain ⟨a, b, c, hab, hc', hrel⟩ := h4 S A.T.a A.T.b z 1 (j + 1) (fun i => (Sa i).symm) (fun i => (Sb i).symm) (fun i => by rw [z1, Sc])
    ⟨f, hN _ hf, z2⟩ (hr ▸ (Λ.no _).conj_mem _ hc _) fun k φ hφ => by
      let ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
        φ.comap ⟨fun t => Fin.snoc t 1, by fun_prop⟩ - φ.comap ⟨fun t => Fin.cons 1 t, by fun_prop⟩
      rw [hr, filtration_pr_conj₂ Λ _ _ φ φ _ _ hc fun t => by simp [hφ], h2 j f hf 1 k φ ψ fun _ => rfl, h k φ ψ hφ fun _ => rfl, mul_zero]
  obtain ⟨t, ⟨ta, tb, tc⟩, -⟩ := surfaceUniversalProperty_holds p g (n + 1) P A.T P A.T.pro _ _ _ hrel
  have := Λ.no (j + 2)
  have := Λ.cl (j + 2)
  have hq : ∀ q, t q * q⁻¹ ∈ Λ.H (j + 2) := fun q => by
    have := continuous_hom_ext_of_topological_generators (liftingFiniteQuotients_DN_holds p g (n + 1) P A.T) ((QuotientGroup.mk' (Λ.H (j + 2))).comp t.toMonoidHom) (QuotientGroup.mk' _)
      (QuotientGroup.continuous_mk.comp t.continuous_toFun) QuotientGroup.continuous_mk fun x hx => by
        refine (QuotientGroup.eq_iff_div_mem (x := t x) (y := x)).2 ?_
        rw [div_eq_mul_inv]
        rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · simpa [ta] using (hab i).1
        · simpa [tb] using (hab i).2
        · have h5 : z i * (A.T.c i (ofAdd 1))⁻¹ ∈ Λ.H (j + 2) := by
            refine Fin.lastCases ?_ (fun i => ?_) i
            · rw [z2]; exact hc
            · rw [z1, mul_inv_cancel]; exact one_mem _
          have := mul_mem (mul_mem (hc' i) ((Λ.no _).conj_mem _ (inv_mem (hc' i)) (z i))) h5
          simpa [tc, mul_assoc] using this
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.1 (DFunLike.congr_fun this q)
  have tl : t (A.c 1) = c (Fin.last n) * f * A.c 1 * (c (Fin.last n) * f)⁻¹ := by
    rw [FilledCuspSurfaceGroup.c, tc, z2]; simp [mul_assoc, FilledCuspSurfaceGroup.c]
  have hs : Function.Surjective t := by
    have hd := (finite_quotients_auxiliary_lemma_holds p P A.T.pro t.toMonoidHom.range).1 fun l hl h0 => by
      have h1 : ∀ q, l (t q) = 1 := fun q => h0 _ ⟨q, rfl⟩
      have h5 : l (A.c 1) = 1 := by
        have := h1 (A.c 1)
        rw [tl, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
        exact this
      ext q
      have h6 : t q * q⁻¹ ∈ (l.ker : Set P) := closure_minimal (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 h5))
        (hl.isClosed_fiber 1) (A.ker.le (hN _ (hq q)))
      simpa [h1] using h6
    intro q
    exact ((isCompact_range t.continuous_toFun).isClosed.closure_subset (hd q) :)
  obtain ⟨τ, hτ⟩ := surfaceGroupHopfian_holds p g (n + 1) P A.T t hs
  set e := c (Fin.last n) * f with he
  have e1 : e ∈ Λ.H (j + 1) := mul_mem (Λ.anti _ (hc' _)) hf
  have e2 : Λ.pr (j + 1) e = Λ.pr (j + 1) f := by
    funext k φ
    rw [he, Λ.mul _ _ _ _ (Λ.anti _ (hc' _)) _ hf, (Λ.ker _ _ (Λ.anti _ (hc' _))).1 (hc' _), zero_add]
  let β : MulAut P := MulAut.conj e⁻¹ * τ.toMulEquiv
  have hβ : ∀ q, β q = e⁻¹ * t q * e := fun q => by
    change e⁻¹ * τ q * e⁻¹⁻¹ = _
    rw [hτ, inv_inv]
  have hβ' : ∀ q, β q * q⁻¹ = e⁻¹ * (t q * q⁻¹) * (q * e * q⁻¹) := fun q => by rw [hβ]; group
  have hm : ∀ q, β q * q⁻¹ ∈ Λ.H (j + 1) := fun q => hβ' q ▸ mul_mem (mul_mem (inv_mem e1) (Λ.anti _ (hq q))) ((Λ.no _).conj_mem _ e1 q)
  have bc : Continuous β := by rw [show (β : P → P) = _ from funext hβ]; fun_prop
  have hB : A.IsLastCuspAutomorphism (β, 1, 1) := by
    refine ⟨bc, fun q => ?_, fun s => ?_, 1, fun i => ?_⟩
    · change A.φ (β q) = A.φ q
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]; exact hN _ (hm q)
    · have := map_apply_ofAdd_eq_conj_of_one (A.T.c (Fin.last n)) (A.T.c (Fin.last n)) β.toMonoidHom bc 1 1 (by
        change β (A.c 1) = 1 * A.c 1 * 1⁻¹
        rw [hβ, tl]; group) s
      simpa [FilledCuspSurfaceGroup.c] using this
    · refine isConj_iff.2 ⟨e⁻¹ * c i * y i, ?_⟩
      change _ * A.T.c i (ofAdd 1) * _ = β _
      rw [hβ, tc]; simp only [z]; group
  refine ⟨⟨(β, 1, 1), hB⟩, ⟨rfl, hm⟩, boundingMeasure_eq_of_boundsLeadingCocycle bm ⟨rfl, hm⟩ ⟨Λ.ms _ _ hf, fun q k φ ψ hT => ?_⟩⟩
  change Λ.pr _ (β q * q⁻¹) k φ = _
  rw [hβ', Λ.mul _ _ _ _ (mul_mem (inv_mem e1) (Λ.anti _ (hq q))) _ ((Λ.no _).conj_mem _ e1 q), Λ.mul _ _ _ _ (inv_mem e1) _ (Λ.anti _ (hq q)),
    filtration_pr_conj₂ Λ _ _ _ _ _ _ e1 hT, filtration_pr_inv₂ Λ _ _ _ _ e1, (Λ.ker _ _ (Λ.anti _ (hq q))).1 (hq q), e2]
  ring

theorem Nj_iff_exists_mem_filtration (bm : FilledCuspLemma3) (qs : FilledCuspLemma1) (cu : HyperbolicSurfaceCuspLemma) (tl : ProcyclicSubgroupLemma) (h1 : Λ.J1) (h2 : Λ.J2) (h4 : Λ.J4) (c : Multiplicative ℤ_[p] →ₜ* F) (hc : Function.Injective c)
    (h0 : ∀ j, ∀ b ∈ filtrationModLastCuspConj Λ j, M0 (gsR Λ j b)) (j : ℕ) (m : TestFunctionFunctional p (Fin (j + 1) → F)) : IsAutomorphismLeadingTerm m ↔ ∃ b ∈ filtrationModLastCuspConj Λ (j + 1), gsR Λ (j + 1) b = m := by
  constructor
  · rintro ⟨⟨m1, m2⟩, m3, m4⟩
    obtain ⟨f, hf, rfl⟩ := (h1 j m m1).1 m3
    obtain ⟨b, hb, e⟩ := exists_boundingMeasure_eq_leadingMeasure bm qs h2 h4 hf m4
    have hb' : lastCuspConj A 0 * b ∈ trivialModFiltrationAut Λ (j + 1) := by rwa [lastCuspConj_zero, one_mul]
    refine ⟨b, ⟨0, hb'⟩, ?_⟩
    rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm hb', lastCuspConj_zero, one_mul]
    funext k φ
    rw [massRemovedBoundingMeasure, e, m2, sub_zero]
  · rintro ⟨b, ⟨t, ht⟩, rfl⟩
    have hp := Pm_boundingMeasure bm tl h1 c hc ht
    have hm := (boundsLeadingCocycle_boundingMeasure bm ht).1
    refine ⟨h0 _ b ⟨t, ht⟩, ?_⟩
    rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm ht]
    refine ⟨fun a a1 a2 k φ ψ hψ => ?_, fun k φ ψ hφ hψ => ?_⟩
    · rw [massRemovedBoundingMeasure, hp a a1 a2 k φ ψ hψ, hp a a1 a2 k (LocallyConstant.const _ (φ 1)) _ fun _ => hψ 1, sub_self]
    · obtain ⟨f, hf, e⟩ := (h1 j _ hm).1 hp
      obtain ⟨S, -, -, Sc⟩ := qs p g n P F A
      obtain ⟨a, ha⟩ := Mz_exists_total_mass hm
      have : ψ 1 = 0 := by
        rw [hψ, sub_eq_zero]
        congr 1
        refine Eq.trans (b := 1) (funext fun i => ?_) (funext fun i => ?_)
        · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
        · refine Fin.cases ?_ (fun i => ?_) i <;> simp
      rw [massRemovedBoundingMeasure, boundingMeasure_snoc_sub_cons_eq_zero bm cu tl h2 S Sc ht hf e k φ ψ hφ hψ, ha, this, mul_zero, sub_self]
end ProPGrothendieck.CuspidalExtension
