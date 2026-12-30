import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SecondCohomology.Inertia
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.Basic
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.Two
open Tate FrobeniusEquationRadii HerrComplex
set_option maxHeartbeats 600000
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J : Ivl} {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ : weil K} {γ : inertia K}

variable [FiniteDimensional ℚ_[p] K]

theorem inertiaTwist_periodRestrict (g : inertia K) (x) : twI J ρ g (rs J x) = rs J (tw ρ (ofI g) x) := by simp [twI]

theorem op_inertiaTwist {w : weil K} (f : Fits w J I) (g : inertia K) (x) : op ρ w J I f (twI J ρ g x) = twI I ρ (cj w g) (op ρ w J I f x) :=
  denseRange_periodRestrict.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun x => by
    simp only [inertiaTwist_periodRestrict, op_periodRestrict, ← tw_mul, ofInertia_conj, inv_mul_cancel_right]

theorem kills_cocycle (G : Gen γ) (h : Fund Φ I J) {r : R} (k : ∀ x, ∃ y, (HerrComplex.sq ρ γ h).d₁ y = r • x) {z} (hz : z ∈ InertiaCocycles I ρ) : ∃ a ∈ InertiaCocycles J ρ, ∃ u, ∀ g,
    r • z (cj Φ g) + (op ρ Φ J I h.fits (a g) - op ρ 1 J I (fits_one h.le) (a (cj Φ g))) = inertiaCoboundary₃ I ρ (rs I u) (cj Φ g) := by
  obtain ⟨x, hx⟩ := exists_eq_inertiaCoboundary I ρ isClosed_inertia le_rfl hz
  have m : z - inertiaCoboundary₃ I ρ x ∈ CyclotomicQuotientCocycles I ρ := ⟨sub_mem hz (FrobeniusEquationRadii.inertiaCoboundary_mem_inertiaCocycles x), fun g e => sub_eq_zero.2 (hx g (mem_ker e))⟩
  obtain ⟨⟨a₀, y⟩, e⟩ := k ⟨_, CyclotomicQuotientCocycles.mem m γ⟩
  obtain ⟨a, ha, e₀⟩ := G.exists_cocycle a₀.2
  have o (w f) : (fun g => op ρ w J I f (a g)) ∈ InertiaCocycles I ρ :=
    ⟨(op ρ w J I f).2.comp ha.1.1, fun g g' => by simp only [ha.1.2, map_add, inertiaTwist_op_comm g f (CyclotomicQuotientCocycles.mem ha g')]⟩
  have e := G.ext (add_mem ((InertiaCocycles I ρ).smul_mem r m.1) (sub_mem (o Φ h.fits) (o 1 (fits_one h.le)))) (FrobeniusEquationRadii.inertiaCoboundary_mem_inertiaCocycles y.1)
    (fun g c => by rw [Pi.add_apply, Pi.smul_apply, CyclotomicQuotientCocycles.zero m g c]; simp [CyclotomicQuotientCocycles.zero ha g c, inertiaCoboundary_apply, y.2 g c])
    (by simpa [Sq.d₁_apply, coe_del, coe_mv, inertiaCoboundary_apply, e₀, eq_sub_iff_add_eq] using congrArg Subtype.val e.symm)
  obtain ⟨u, t, eu⟩ := mittag (ρ := ρ) (Int.cast_pos.2 h.frob.1) h.fst h.snd h.fits (fits_one h.le) (y.1 + r • x)
  refine ⟨a + inertiaCoboundary₃ J ρ t, add_mem ha.1 (FrobeniusEquationRadii.inertiaCoboundary_mem_inertiaCocycles t), u, fun g => ?_⟩
  rw [eu, map_add (inertiaCoboundary₃ I ρ), map_add (inertiaCoboundary₃ I ρ), ← e]
  simp [inertiaCoboundary_apply, inertiaTwist_eq_op, ofInertia_conj, smul_sub, CyclotomicQuotientCocycles.congr (a := cj Φ g) (b := g) ha (by simp [cj])]; abel

variable {c : weil K → weil K → n → Per p R} (cc : Continuous c.uncurry)
  (hc : ∀ u v w, c (u * v) w + c u v = tw ρ u (c v w) + c u (v * w))
include cc hc

theorem splits (h : IsFrob Φ) {x : inertia K → n → Per p R} (cx : Continuous x)
    (mx : ∀ g g', x (g * g') = x g + tw ρ (ofI g) (x g') - c (ofI g) (ofI g')) (u)
    (e : ∀ g, x (cj Φ g) + tw ρ (ofI (cj Φ g)) u - c (ofI (cj Φ g)) Φ = u + tw ρ Φ (x g) - c Φ (ofI g)) :
    ∃ b : weil K → n → Per p R, Continuous b ∧ ∀ u v, c u v = tw ρ u (b v) - b (u * v) + b u := by
  obtain ⟨af, ha⟩ : ∃ af : weil K → (n → Per p R) → Equiv.Perm ((n → Per p R) × weil K), ∀ w a y, af w a y = (tw ρ w y.1 + (c w y.2 - a), w * y.2) :=
    ⟨fun w a => ⟨fun y => (tw ρ w y.1 + (c w y.2 - a), w * y.2), fun y => (tw ρ w⁻¹ (y.1 - (c w (w⁻¹ * y.2) - a)), w⁻¹ * y.2),
      fun _ => by simp [← tw_mul], fun _ => by simp [← tw_mul]⟩, fun _ _ _ => rfl⟩
  have mul (u v a b) : af u a * af v b = af (u * v) (a + tw ρ u b - c u v) := Equiv.ext fun y => by
    simp only [Equiv.Perm.mul_apply, ha, mul_assoc, Prod.mk.injEq, and_true, map_add, map_sub, tw_mul]
    linear_combination -hc u v y.2
  have inj {w a b} (e : af w a = af w b) : a = b := by simpa [ha] using Equiv.congr_fun e (0, 1)
  obtain ⟨s, s1, s2⟩ := exists_hom h (.mk' (fun g => af (ofI g) (x g)) fun g g' => by rw [mul, mx, map_mul]) (af Φ u)
    fun g => by simp only [MonoidHom.mk'_apply, mul, e]; simp [ofInertia_conj]
  choose b hb using weil_ind h (P := fun w => ∃ a, s w = af w a) (fun g => ⟨x g, s1 g⟩) ⟨u, s2⟩
    (fun v w ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [map_mul, a, b, mul]⟩) fun w ⟨a, k⟩ => ⟨x 1 + c w⁻¹ w - tw ρ w⁻¹ a, by
      rw [map_inv, k]; exact inv_eq_of_mul_eq_one_left (by simpa [mul] using (s1 1).symm)⟩
  have key (u v) : b (u * v) = b u + tw ρ u (b v) - c u v := inj (w := u * v) (by simp only [← mul, ← hb, map_mul])
  refine ⟨b, continuous_iff_continuousAt.2 fun w => ?_, fun u v => by linear_combination key u v⟩
  have o : IsOpenEmbedding (ofI (K := K)) := .inclusion (X := Weil p) (s := inertia K) (t := weil K) (fun _ h => h.1) (isOpen_inertia.preimage continuous_subtype_val)
  simpa using (((Homeomorph.mulLeft w).isOpenEmbedding.comp o).continuousAt_iff (g := b) (x := 1)).1
    ((by fun_prop : Continuous fun g => b w + tw ρ w (x g) - c w (ofI g)).congr fun g => by rw [← inj (b := x g) ((hb _).symm.trans (s1 g)), ← key]; rfl).continuousAt

theorem kills (G : Gen γ) (h : Fund Φ I J) {r : R} (k : ∀ x, ∃ y, (HerrComplex.sq ρ γ h).d₁ y = r • x) :
    ∃ b : weil K → n → Per p R, Continuous b ∧ ∀ u v, r • c u v = tw ρ u (b v) - b (u * v) + b u := by
  obtain ⟨b, cb, hb⟩ := Z2.exact G (ρ := ρ) (c := fun u v => rs J (c (ofI u) (ofI v))) ⟨by fun_prop, fun u v w => by
    simp only [inertiaTwist_eq_op, op_periodRestrict, ← map_add, map_mul, hc]⟩
  have hb (u v) : b (u * v) = b u + twI J ρ u (b v) - rs J (c (ofI u) (ofI v)) := by linear_combination hb u v
  have cjm (u v : inertia K) : cj Φ (u * v) = cj Φ u * cj Φ v := by simp [cj]
  have cjc := continuous_inertiaConj₂ (w := Φ)
  obtain ⟨z, cz, hz⟩ : ∃ z : inertia K → n → Ann p R I, Continuous z ∧ ∀ g, z (cj Φ g) =
      op ρ Φ J I h.fits (b g) - op ρ 1 J I (fits_one h.le) (b (cj Φ g)) - rs I (c Φ (ofI g)) + rs I (c (ofI (cj Φ g)) Φ) := by
    have ex {f : inertia K → n → Ann p R I} (h : Continuous f) : ∃ z : inertia K → _, Continuous z ∧ ∀ g, z (cj Φ g) = f g :=
      ⟨f ∘ cj Φ⁻¹, h.comp continuous_inertiaConj₂, by simp [inertiaConj_inertiaConj]⟩
    exact ex (by fun_prop)
  obtain ⟨a, ha, u, e⟩ := kills_cocycle G h k (z := z) ⟨cz, Function.Surjective.forall₂ (f := cj Φ) (cjH Φ).surjective |>.2 fun u v => by
    have H (u v w) := congrArg (rs I) (hc u v w)
    have e1 := H Φ (ofI u) (ofI v)
    have e2 := H (ofI (cj Φ u)) Φ (ofI v)
    have e3 := H (ofI (cj Φ u)) (ofI (cj Φ v)) Φ
    have comm (g) : ofI (cj Φ g) * Φ = Φ * ofI g := by simp [ofInertia_conj]
    rw [← cjm, hz, hz, hz]
    simp only [cjm, hb, map_add, map_sub, op_inertiaTwist, inertiaConj_one₂, inertiaTwist_periodRestrict, op_periodRestrict, tw_one, map_mul, mul_one, one_mul, comm] at e1 e2 e3 ⊢
    linear_combination e1 - e2 + e3⟩
  have sm (J) (x : n → Per p R) : rs J (r • x) = r • rs J x := by ext; simp [periodRestrict_apply]
  have key (g) : op ρ Φ J I h.fits (r • b g + a g) - op ρ 1 J I (fits_one h.le) (r • b (cj Φ g) + a (cj Φ g)) =
      rs I (cob ρ u (ofI (cj Φ g)) + r • c Φ (ofI g) - r • c (ofI (cj Φ g)) Φ) := by
    have := e g
    simp only [hz, inertiaCoboundary_apply, cob_apply, inertiaTwist_eq_op, op_periodRestrict, map_add, map_sub, map_smul, smul_add, smul_sub, sm] at this ⊢
    linear_combination (norm := abel) this
  have cu := (cob_mem ρ u).1
  obtain ⟨x, cx, ex⟩ := spread (Int.cast_pos.2 h.frob.1) h.fst h.snd (cjH Φ) (y := fun g => r • b g + a g) ((cb.const_smul r).add ha.1)
    (by fun_prop) h.fits (fits_one h.le) key
  refine splits (c := fun u v => r • c u v) (by fun_prop) (fun u v w => by simp only [map_smul, ← smul_add, hc]) h.frob cx
    (fun g g' => periodRestrict_injective J ?_) u fun g => periodRestrict_injective I ?_
  · simp only [map_sub, map_add, show ∀ y, rs J (tw ρ (ofI g) y) = twI J ρ g (rs J y) by simp [inertiaTwist_eq_op], ex, hb, ha.2, sm, map_smul, smul_add, smul_sub]; abel
  · simp only [← ex, op_periodRestrict, tw_one] at key
    simp only [cob_apply, map_add, map_sub] at key ⊢
    linear_combination -key g

end ArtinSoluble.L.Blk.Two
