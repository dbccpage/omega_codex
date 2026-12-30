import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.CrystallineComposites
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Points
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Residues
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.PeriodSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Matrix ProP.Family ProP.Family.Varieties Two.Model
open ProP.Comparison (Torsion IsRootSystem evalAt integers)
open ProP.Comparison.Fontaine (Labels exists_labels labels_zero)
open ProP.Count (Mat IsLocal tate)
open ProP.Reduction.Fock (toReal)

variable {ι : ℂ ≃+* ℂ_[2]} {g k : ℕ} {Ω Ω' : Mat g ℂ} {M : Model ι Ω} {m m' : Fin (g + g) → ℤ}
  {s t : Fin (g + g) → ℤ_[2]} {σ : ℂ ≃+* ℂ} {γ : Mat (g + g) ℤ_[2]}

def divisionPoint (k : ℕ) : (Fin (g + g) → ℤ) →+ Fin (g + g) → ℚ :=
  .mk' (fun m i => 8 * m i / 2 ^ k) fun _ _ => by ext; simp; ring

theorem divisionPoint_apply (m : Fin (g + g) → ℤ) (i) : divisionPoint k m i = 8 * m i / 2 ^ k := rfl

theorem carries_divisionPoint (hγ : IsTateMatrix σ Ω Ω' γ) (h : Labels k m t) (h' : Labels k m' (γ *ᵥ t)) :
    Carries σ Ω Ω' (toReal (divisionPoint k m)) (toReal (divisionPoint k m')) := by
  have := hγ k m m' <| funext fun i => by
    rw [h' i, funext h]
    exact RingHom.map_mulVec ..
  simpa [Carries, torsionPoint, toReal, divisionPoint] using this

def weilRoot (k : ℕ) : ℂ := (Complex.exp (2 * Real.pi * .I / (2 ^ k : ℕ)))⁻¹

theorem isPrimitiveRoot_weilRoot (k : ℕ) : IsPrimitiveRoot (weilRoot k) (2 ^ k) :=
  (Complex.isPrimitiveRoot_exp _ (NeZero.ne _)).inv

theorem isRootSystem_weilRoot (ι : ℂ ≃+* ℂ_[2]) : IsRootSystem fun k => ι (weilRoot k) := fun k =>
  ⟨(isPrimitiveRoot_weilRoot k).map_of_injective ι.injective, by
    simp only [← map_pow, weilRoot, inv_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf⟩

theorem weilRoot_zpow (h : Labels k m s) (h' : Labels k m' t) :
    weilRoot k ^ (m ⬝ᵥ riemannForm ℤ g *ᵥ m') =
      weilRoot k ^ (PadicInt.toZModPow k (s ⬝ᵥ riemannForm ℤ_[2] g *ᵥ t)).val := by
  have cast : (riemannForm ℤ g).map Int.cast = riemannForm ℤ_[2] g :=
    ProP.Comparison.Transport.map_riemannForm (Int.castRingHom ℤ_[2])
  have root := isPrimitiveRoot_weilRoot k
  rw [← cast, ← h.dotProduct (h'.mulVec _), ← zpow_natCast, ZMod.val_intCast, Int.emod_def,
    zpow_sub₀ (root.ne_zero (NeZero.ne _)), _root_.zpow_mul, root.zpow_eq_one, _root_.one_zpow, div_one]

variable (M) in
theorem form_weil (k : ℕ) (m m' : Fin (g + g) → ℤ) :
    letI ϑ n := M.form none (toComplex (divisionPoint k n))
    ϑ ((2 : ℤ) ^ k • m + m') * ϑ m * ϑ ((2 : ℤ) ^ k • m') = ϑ (m + (2 : ℤ) ^ k • m') * ϑ m' *
      ϑ ((2 : ℤ) ^ k • m) * weilRoot k ^ ((8 : ℤ) • m ⬝ᵥ riemannForm ℤ g *ᵥ (8 : ℤ) • m') := by
  have point (n : Fin (g + g) → ℤ) : toComplex (divisionPoint k n) = (8 / 2 ^ k : ℂ) • Int.cast ∘ n := by
    ext i
    simp [toComplex, divisionPoint_apply]
    ring
  have period (n n' : Fin (g + g) → ℤ) : M.form none (toComplex (divisionPoint k (n + (2 : ℤ) ^ k • n'))) =
      Complex.exp (64 * Real.pi * .I / 2 ^ k * (Int.cast ∘ n ⬝ᵥ riemannForm ℂ g *ᵥ Int.cast ∘ n')) *
        M.form none (toComplex (divisionPoint k n)) := by
    have H := (thetaForm_mem_thetaFunctions M.isPeriodMatrix (M.r none)).2.2 (2 • n')
      (toComplex (divisionPoint k n))
    have e : (fun i => (4 * (2 • n') i : ℂ)) = (8 : ℂ) • Int.cast ∘ n' := by ext; simp; ring
    have e' : toComplex (divisionPoint k ((2 : ℤ) ^ k • n')) = (8 : ℂ) • Int.cast ∘ n' := by
      ext; simp [point]; field_simp
    rw [form, ← H, e, map_add, map_add, e', cocycle_riemannForm, ← mul_assoc, ← Complex.exp_add]
    refine (one_mul _).symm.trans (congrArg (· * _) (Complex.exp_zero.symm.trans (congrArg _ ?_)))
    simp only [point, riemannForm_eq, _root_.map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have one (n) : M.form none (toComplex (divisionPoint k ((2 : ℤ) ^ k • n))) = 1 := by
    rw [← zero_add (_ • n), period]
    simp [form_none_zero, Function.comp_def]
  have cast : ((m ⬝ᵥ riemannForm ℤ g *ᵥ m' : ℤ) : ℂ) = Int.cast ∘ m ⬝ᵥ riemannForm ℂ g *ᵥ Int.cast ∘ m' := by
    simp [dotProduct, mulVec, ProP.Comparison.Transport.intCast_riemannForm]
  beta_reduce
  rw [add_comm _ m', period, period, one, one, mul_one, mul_one, mul_comm _ (weilRoot k ^ _), ← mul_assoc,
    ← mul_assoc, mul_right_comm, weilRoot, ← Complex.exp_neg, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 3
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Int.cast_mul, cast, riemannForm_eq]
  push_cast
  ring

variable (M) in
def tatePoint (k : ℕ) (t : Fin (g + g) → ℤ_[2]) : Fin g → ℂ_[2] :=
  M.point (divisionPoint k (exists_labels k t).choose)

variable (H : HasPoints M)

include H in
theorem point_congr (h : ∀ i, (m i : ZMod (2 ^ k)) = m' i) :
    M.point (divisionPoint k m') = M.point (divisionPoint k m) := by
  choose n hn using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (h i)
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (H.periodic _ (2 • n)).2
  simp [divisionPoint_apply, eq_add_of_sub_eq (hn i)]
  field_simp
  ring

include H in
theorem tatePoint_eq (h : Labels k m t) : tatePoint M k t = M.point (divisionPoint k m) :=
  point_congr H fun i => (h i).trans ((exists_labels k t).choose_spec i).symm

def formalLabels (k : ℕ) : AddSubgroup (Fin (g + g) → ℤ) := .comap (divisionPoint k)
  { carrier := {x | ReducesToZero ι Ω x}
    zero_mem' := H.zero.1
    add_mem' hu hv := (H.add _ _ hu hv).1
    neg_mem' hu := by simpa using (H.add _ _ H.zero.1 hu).2.1 }

def connectedPart : Submodule ℤ_[2] (Fin (g + g) → ℤ_[2]) where
  carrier := {t | ∀ k, ∃ m, Labels k m t ∧ m ∈ formalLabels H k}
  zero_mem' _ := ⟨0, labels_zero, zero_mem _⟩
  add_mem' hs ht k := let ⟨_, h, hm⟩ := hs k; let ⟨_, h', hm'⟩ := ht k; ⟨_, h.add h', add_mem hm hm'⟩
  smul_mem' c _ ht k := let ⟨_, h, hm⟩ := ht k; ⟨_, h.smul c, nsmul_mem hm _⟩

theorem exists_torsion_connectedPart_weilPairing : ∃ (D : Torsion (fun k => ι (weilRoot k)) M.law) (e : connectedPart H →ₗ[ℤ_[2]] D.T),
    (∀ t, (e t).1 = (8 : ℤ) • t.1) ∧ ∀ k t, D.point k (e t) = tatePoint M k t := by
  obtain ⟨T, e, he⟩ : ∃ (T : Submodule ℤ_[2] _) (e : connectedPart H ≃ₗ[ℤ_[2]] T),
      ∀ t, (e t).1 = (8 : ℤ) • t.1 :=
    ⟨_, Submodule.equivMapOfInjective ((8 : ℤ) • LinearMap.id)
      (smul_right_injective _ (by decide : (8 : ℤ) ≠ 0)) _, fun _ => rfl⟩
  refine ⟨⟨T, fun k t => tatePoint M k (e.symm t), ?_, ?_, ?_, ?_, ?_⟩, e, he, by simp⟩ <;>
    simp only [e.surjective.forall, map_add, map_nsmul, map_zsmul, e.symm_apply_apply, he]
  · intro k t
    obtain ⟨m, h, hm⟩ := t.2 k
    exact tatePoint_eq H h ▸ (H.norm _ hm).1
  · intro t
    have h : Labels 0 0 t.1 := fun _ => Subsingleton.elim (α := ZMod 1) _ _
    rw [tatePoint_eq H h, map_zero, H.zero.2]
  · intro k t
    obtain ⟨m, h⟩ := exists_labels (k + 1) t.1
    rw [two_nsmul, Submodule.coe_add, tatePoint_eq H (h.add h), tatePoint_eq H h.of_succ]
    exact congrArg _ (funext fun i => by simp [divisionPoint_apply]; ring)
  · intro k s t
    obtain ⟨m, h, hm⟩ := s.2 k
    obtain ⟨m', h', hm'⟩ := t.2 k
    rw [Submodule.coe_add, tatePoint_eq H (h.add h'), tatePoint_eq H h, tatePoint_eq H h', map_add]
    exact (H.add _ _ hm hm').2.2.1
  intro k s t
  obtain ⟨m, h, hm⟩ := s.2 k
  obtain ⟨m', h', hm'⟩ := t.2 k
  obtain ⟨x, hx⟩ : ∃ x : ℤ × ℤ →+ Fin (g + g) → ℤ, ∀ v, x v = v.1 • m + v.2 • m' :=
    ⟨(zmultiplesHom _ _).coprod (zmultiplesHom _ _), fun _ => rfl⟩
  have formal (v) : x v ∈ formalLabels H k := hx v ▸ add_mem (zsmul_mem hm _) (zsmul_mem hm' _)
  have point (v : ℤ × ℤ) : tatePoint M k (v.1 • s + v.2 • t).1 = M.point (divisionPoint k (x v)) :=
    hx v ▸ tatePoint_eq H ((h.zsmul v.1).add (h'.zsmul v.2))
  refine ⟨fun v => ι (M.form none (toComplex (divisionPoint k (x v)))),
    fun v => norm_ne_zero_iff.1 ((H.norm _ (formal v)).2.trans_ne one_ne_zero), by simp [form_none_zero],
    fun v w => ?_, ?_⟩
  · simp only [point, map_add x, map_sub x, map_add (divisionPoint k), map_sub (divisionPoint k)]
    exact (H.add _ _ (formal v) (formal w)).2.2.2
  · simp only [hx, one_smul, zero_smul, add_zero, zero_add, ← map_pow, ← map_mul,
      ← weilRoot_zpow (h.zsmul 8) (h'.zsmul 8)]
    exact congrArg ι (form_weil M k m m')

theorem log_tatePoint (I : FormalGroupHypotheses₂ ι) (t : connectedPart H) (k : ℕ) (a : Fin g) :
    evalAt (tatePoint M k t) (M.law.log a) = 0 := by
  obtain ⟨m, h, hm⟩ := t.2 k
  have ring : integers (p := 2) ⊤ = ProP.Comparison.Periods.unitBall ℂ_[2] :=
    Subring.ext fun _ => and_iff_right trivial
  have law := law_isOver_top M I.law
  rw [ring] at law
  let log : formalLabels H k →+ ℂ_[2] :=
    .mk' (fun u => evalAt (M.point (divisionPoint k u)) (M.law.log a)) fun u v => by
      rw [AddSubgroup.coe_add, map_add, funext (H.add _ _ u.2 v.2).2.2.1]
      exact ProP.Comparison.Periods.formalLog_addAt law 2 (H.norm _ u.2).1 (H.norm _ v.2).1 a
  have : log (2 ^ k • ⟨_, hm⟩) = log 0 := congrArg (evalAt · (M.law.log a)) <|
    point_congr H (m := 0) (m' := 2 ^ k • m) fun i => by
      rw [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self]
      simp
  rw [map_nsmul, map_zero, nsmul_eq_mul] at this
  rw [tatePoint_eq H h]
  exact (mul_eq_zero.1 this).resolve_left (by simp)

theorem exists_conjugate_tatePoint (I : FormalGroupHypotheses₂ ι) {M' : Model ι Ω'} (H' : HasPoints M') (hσ : IsLocal ι σ)
    (conj : M.Conjugates σ M') (hγ : IsTateMatrix σ Ω Ω' γ) (s : connectedPart H) :
    ∃ t : connectedPart H', t.1 = γ *ᵥ s.1 ∧
      ∀ k a, ι (σ (ι.symm (tatePoint M k s a))) = tatePoint M' k t a := by
  choose m hm formal using id s.2
  choose m' hm' using fun k => exists_labels k (γ *ᵥ s.1)
  have image (k) := (I.conjugateLaws _ _ _ M M' σ hσ conj).2.2 _ _ _
    (carries_divisionPoint hγ (hm k) (hm' k)).choose_spec
  refine ⟨⟨_, fun k => ⟨_, hm' k, (image k).1 (formal k)⟩⟩, rfl, fun k a => ?_⟩
  rw [tatePoint_eq H (hm k), tatePoint_eq H' (hm' k)]
  exact congrFun (image k).2 a

theorem exists_map_tatePoint {φ : Mat (g + g) ℤ} (hφ : IsIntegralMap M M φ) (s : connectedPart H) :
    ∃ t : connectedPart H, t.1 = φ.map (Int.cast : ℤ → ℤ_[2]) *ᵥ s.1 ∧
      ∀ k a, tatePoint M k t a = evalAt (tatePoint M k s) (M.mapSeries M φ a) := by
  choose m hm formal using id s.2
  have image (k) := hφ.point _ (formal k)
  have eq (k) : φ.map Int.cast *ᵥ divisionPoint k (m k) = divisionPoint k (φ *ᵥ m k) := by
    ext i
    simp [mulVec, dotProduct, divisionPoint_apply, Finset.mul_sum, Finset.sum_div, mul_div, mul_left_comm]
  simp only [eq] at image
  refine ⟨⟨_, fun k => ⟨_, (hm k).mulVec φ, (image k).1⟩⟩, rfl, fun k a => ?_⟩
  rw [tatePoint_eq H ((hm k).mulVec φ), tatePoint_eq H (hm k)]
  exact (image k).2 a

theorem exists_commutator_mem (I : FormalGroupHypotheses₂ ι) : ∃ S : Finset ℂ, (∀ c ∈ S, IsAlgebraic ℚ c) ∧
    ∀ G : Subgroup (ℂ ≃+* ℂ), (∀ σ ∈ G, IsLocal ι σ ∧ IsConjugate σ Ω Ω ∧ ∀ c ∈ S, σ c = c) →
      ∀ σ ∈ G, ∀ τ ∈ G, ∀ v,
        (tate 2 Ω σ * tate 2 Ω τ - tate 2 Ω τ * tate 2 Ω σ) *ᵥ v ∈ connectedPart H := by
  obtain ⟨S, hS, trivial⟩ := I.unramified g Ω M.isPeriodMatrix M.good
  refine ⟨S, hS, fun G hG σ hσ τ hτ v k => ?_⟩
  have hγ := isTateMatrix_tate 2 M.isPeriodMatrix (hG σ hσ).2.1
  have hδ := isTateMatrix_tate 2 M.isPeriodMatrix (hG τ hτ).2.1
  choose m hm using exists_labels (p := 2) (κ := Fin (g + g)) k
  rw [sub_mulVec]
  refine ⟨_, (hm _).sub (hm _), ?_⟩
  obtain ⟨c, hc⟩ := proportional_mul (carries_divisionPoint (isTateMatrix_mul hγ hδ) (hm v) (hm _))
    (proportional_inv (coord_ne_zero M.isPeriodMatrix _)
      (carries_divisionPoint (isTateMatrix_mul hδ hγ) (hm v) (hm _)))
  have mem := hG _ (mul_mem (mul_mem hσ hτ) (inv_mem (mul_mem hτ hσ)))
  rw [formalLabels, AddSubgroup.mem_comap, map_sub]
  refine (trivial _ mem.2.2 mem.2.1 fun x _ hx => ?_).1 _ _ c hc
  simpa using ProP.Comparison.Fontaine.norm_commutator_lt (hG σ hσ).1 (hG τ hτ).1
    (((hG _ (inv_mem (mul_mem hτ hσ))).1 x).trans_le hx)

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
