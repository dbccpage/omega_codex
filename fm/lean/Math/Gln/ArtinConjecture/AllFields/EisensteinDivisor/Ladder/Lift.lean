import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicCochains.MatrixUnits
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GramDeterminant.Minors
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TraceLifting.Perturbation
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FirstOrderTraces.TraceLaw
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FormalArcs.Existence
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open PowerSeries
variable {n : ℕ} {Ω Γ Λ : Type} [Field Ω] [Monoid Γ]

abbrev ArcCone (n : ℕ) (Ω : Type) [Field Ω] := Cone n (X : Ω⟦X⟧)
def red : ArcCone n Ω →+* Cone n (0 : Ω) := Cone.map constantCoeff constantCoeff_X

structure IsArc (x : ConeRepresentation n Γ Ω) (T : Γ → Ω⟦X⟧) (m : ℕ) : Prop where
  spans : ∃ f, frameDet (full x) f ≠ 0
  trace : IsTrace T
  const : ∀ g, constantCoeff (T g) = (x g).m.trace
  cyc : ∃ (g : Γ) (δ : Fin (n+1) → Ω⟦X⟧), Function.Injective (fun i => constantCoeff (δ i)) ∧
    ∀ k : ℕ, X ^ m ∣ T (g ^ k) - ∑ i, δ i ^ k

structure LiftsBy (x : ConeRepresentation n Γ Ω) (T : Γ → Ω⟦X⟧) (m : ℕ) (r : Γ → ArcCone n Ω) : Prop where
  red_eq : ∀ g, red (r g) = x g
  dvd : ∀ w : List Γ, X ^ m ∣ T w.prod - (w.map r).prod.m.trace

def IsInner {ι : Type} [Fintype ι] (x : ConeRepresentation n (FreeMonoid Λ) Ω) (c : FreeMonoid Λ → ι → Ω)
    (e : FreeMonoid Λ → Ω) : Prop :=
  ∃ (a b : Ω) (D : Λ → ι → Ω), ∀ w : List Λ,
    e (.ofList w) = a * (x (.ofList w)).m.trace + b * (x (.ofList w)).m (Fin.last n) (Fin.last n) +
      ∑ i : Fin w.length, ∑ j, D w[i] j * c (.ofList (w.drop (i + 1) ++ w.take i)) j

theorem isInner_levi (x : ConeRepresentation n (FreeMonoid Λ) Ω) (hx : ∃ f, frameDet (full x) f ≠ 0) {e : FreeMonoid Λ → Ω}
    (he : IsTrace e) (h : ∀ g h, pairing (levi x) e g h = 0) : IsInner x (levi x) e :=
  ArtinAllFieldsProofs.CyclicCochainMatrixUnits.inner_levi x hx he h

theorem isInner_full (x : ConeRepresentation n (FreeMonoid Λ) Ω) (hx : ∃ f, frameDet (full x) f ≠ 0) {e : FreeMonoid Λ → Ω}
    (he : IsTrace e) (h : ∀ g h, pairing (full x) e g h = 0) : IsInner x (full x) e :=
  ArtinAllFieldsProofs.CyclicCochainMatrixUnits.inner_full x hx he h

theorem gram_levi (n : ℕ) : ∃ ε : ℤˣ, ∀ {Ω Γ : Type} [Field Ω] [Monoid Γ] (x : ConeRepresentation n Γ Ω) (T : Γ → Ω⟦X⟧),
    (∀ g, constantCoeff (T g) = (x g).m.trace) → ∀ g h : Option (Levi n) → Γ,
      constantCoeff (gram T g h) = 0 ∧
      coeff 1 (gram T g h) = (ε : ℤ) * pairing (levi x) (fun g => coeff 1 (T g)) g h :=
  ⟨Equiv.Perm.sign (ArtinAllFieldsProofs.GramMinors.swapLevi n), fun x T hT g h => ArtinAllFieldsProofs.GramMinors.levi_case x T hT g h⟩

theorem gram_full (x : ConeRepresentation n Γ Ω) (r : Γ →* ArcCone n Ω) (hr : ∀ g, red (r g) = x g) (e : Γ → Ω⟦X⟧)
    {m : ℕ} (hm : 2 ≤ m) : ∃ ε : ℤˣ, ∀ g h : Option (Full n) → Γ, ∃ G : Ω⟦X⟧,
      gram (fun g => (r g).m.trace + X ^ m * e g) g h = X ^ (m + 2 * n) * G ∧
      constantCoeff G = (ε : ℤ) * pairing (full x) (fun g => constantCoeff (e g)) g h :=
  ⟨Equiv.Perm.sign (Equiv.prodComm (Fin (n+1)) (Fin (n+1))), fun g h =>
    ArtinAllFieldsProofs.GramMinors.full_case x r (fun g i k => congrFun (congrFun (congrArg Cone.m (hr g)) i) k) e hm g h⟩

variable [CharZero Ω] {x : ConeRepresentation n Γ Ω} {T : Γ → Ω⟦X⟧}

theorem trace_part_eq_zero (hn : 0 < n) {m : ℕ} (hm : 0 < m) (y : ArcCone n Ω) (δ : Fin (n+1) → Ω⟦X⟧)
    (hδ : Function.Injective fun i => constantCoeff (δ i)) {a b : Ω}
    (h : ∀ k : ℕ, X ^ (m + 1) ∣ (y ^ k).m.trace - ∑ i, δ i ^ k +
      X ^ m * C (a * (red y ^ k).m.trace + b * (red y ^ k).m (Fin.last n) (Fin.last n))) :
    a = 0 ∧ b = 0 :=
  ArtinAllFieldsProofs.TraceLiftingSteps.trace_part hn hm y δ hδ h

theorem lifts_two (hn : 0 < n) (hT : IsArc x T 2) (r : Γ →* ArcCone n Ω) (hr : ∀ g, red (r g) = x g)
    (h : ∀ g h : Option (Levi n) → Γ, coeff 1 (gram T g h) = coeff 1 (gram (fun g => (r g).m.trace) g h)) :
    ∃ r', LiftsBy x T 2 r' := by
  obtain ⟨ε, hε⟩ := gram_levi n
  let π : FreeMonoid Γ →* Γ := FreeMonoid.lift id
  have hπ : ∀ w : List Γ, π (.ofList w) = w.prod := fun w => by simp [π, FreeMonoid.lift_apply]
  let x' : ConeRepresentation n (FreeMonoid Γ) Ω := x.comp π
  let e : Γ → Ω := fun g => coeff 1 (T g - (r g).m.trace)
  have hc : ∀ g, constantCoeff (r g).m.trace = (x g).m.trace := fun g => by
    rw [← hr g]; exact (ArtinAllFieldsProofs.TraceLiftingSteps.red_trace _).symm
  have he : ∀ g g', pairing (levi x) e g g' = 0 := fun g g' => by
    have h1 := h g g'
    rw [(hε x T hT.const g g').2, (hε x (fun g => (r g).m.trace) hc g g').2] at h1
    have h2 := mul_left_cancel₀ (Int.cast_ne_zero.2 ε.ne_zero) h1
    simpa [e, pairing, onRel, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using h2
  obtain ⟨f, hf⟩ := hT.spans
  have hx' : ∃ f, frameDet (full x') f ≠ 0 := by
    refine ⟨fun a => .of (f a), ?_⟩
    have : frameDet (full x') (fun a => .of (f a)) = frameDet (full x) f := by
      rfl
    rwa [this]
  have htr : IsTrace fun w => e (π w) := fun u v => by
    simp only [e, map_mul, hT.trace (π u) (π v), ArtinAllFieldsProofs.TraceLiftingSteps.trace_mul_comm (r (π u))]
  obtain ⟨a, b, D, hD⟩ := isInner_levi x' hx' htr fun u v => by
    rw [← he (fun i => π (u i)) (fun i => π (v i))]
    simp only [pairing, onRel, map_mul]
    rfl
  have hw : ∀ w : List Γ, (w.map r).prod = r w.prod := fun w => (map_list_prod r w).symm
  obtain ⟨r', h1, h2, -⟩ := ArtinAllFieldsProofs.TraceLiftingSteps.step hn x T (m := 1) (p := 1) one_pos le_rfl (by norm_num) (by norm_num)
    r hr (fun w => by
      rw [pow_one, X_dvd_iff, hw, map_sub, hc, hT.const, sub_self])
    hT.cyc a b (fun g j => if hj : Same j.1 j.2 then D g ⟨j, hj⟩ else 0)
    (Or.inr fun g i k hik => dif_neg hik) (fun w => by
      have := hD w
      simp only [e, hπ, levi, x', MonoidHom.comp_apply] at this
      rw [hw, this]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Full n => Same j.1 j.2),
        Finset.sum_eq_zero (f := fun j : {j : Full n // ¬ Same j.1 j.2} => _) (fun j _ => by rw [dif_neg j.2, zero_mul]),
        add_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [dif_pos j.2])
  exact ⟨r', h1, h2⟩

theorem LiftsBy.gram_dvd {m : ℕ} {r} (h : LiftsBy x T m r) (hm : 2 ≤ m) (g g' : Option (Full n) → Γ) :
    X ^ (m + 2 * n) ∣ gram T g g' := by
  let π : FreeMonoid Γ →* Γ := FreeMonoid.lift id
  let R : FreeMonoid Γ →* ArcCone n Ω := FreeMonoid.lift r
  have hdiv : ∀ w, X ^ m ∣ T (π w) - (R w).m.trace := fun w => by
    simpa [π, R, FreeMonoid.lift_apply] using h.dvd (FreeMonoid.toList w)
  choose E hE using hdiv
  have hR : ∀ w, red (R w) = (x.comp π) w :=
    fun w => DFunLike.congr_fun (show red.toMonoidHom.comp R = x.comp π from
      FreeMonoid.hom_eq fun a => by simpa [π, R] using h.red_eq a) w
  obtain ⟨ε, hε⟩ := gram_full (x.comp π) R hR E hm
  obtain ⟨G, hG, -⟩ := hε (fun i => .of (g i)) (fun i => .of (g' i))
  refine ⟨G, ?_⟩
  rw [← hG, gram, gram]
  congr 1
  ext i j
  simp only [Matrix.of_apply, ← hE]
  simp [π]

theorem LiftsBy.succ (hn : 0 < n) {m : ℕ} {r} (h : LiftsBy x T m r) (hm : 2 ≤ m) (hT : IsArc x T (m + 1))
    (hG : ∀ g g' : Option (Full n) → Γ, X ^ (m + 1 + 2 * n) ∣ gram T g g') :
    ∃ r', LiftsBy x T (m + 1) r' ∧ ∀ g i k, X ^ (m - 1) ∣ (r' g).m i k - (r g).m i k := by
  let π : FreeMonoid Γ →* Γ := FreeMonoid.lift id
  let R : FreeMonoid Γ →* ArcCone n Ω := FreeMonoid.lift r
  let x' : ConeRepresentation n (FreeMonoid Γ) Ω := x.comp π
  have hπ : ∀ w : List Γ, π (.ofList w) = w.prod := fun w => by simp [π, FreeMonoid.lift_apply]
  have hRw : ∀ w : List Γ, R (.ofList w) = (w.map r).prod := fun w => by simp [R, FreeMonoid.lift_apply]
  have hdiv : ∀ w, X ^ m ∣ T (π w) - (R w).m.trace := fun w => by
    simpa [π, R, FreeMonoid.lift_apply] using h.dvd (FreeMonoid.toList w)
  choose E hE using hdiv
  have hR : ∀ w, red (R w) = x' w :=
    fun w => DFunLike.congr_fun (show red.toMonoidHom.comp R = x' from
      FreeMonoid.hom_eq fun a => by simpa [π, R, x'] using h.red_eq a) w
  obtain ⟨ε, hε⟩ := gram_full x' R hR E hm
  have he : ∀ u v, pairing (full x') (fun w => constantCoeff (E w)) u v = 0 := fun u v => by
    obtain ⟨G, hG1, hG2⟩ := hε u v
    have h1 : X ^ (m + 1 + 2 * n) ∣ X ^ (m + 2 * n) * G := by
      rw [← hG1]
      convert hG (fun i => π (u i)) (fun i => π (v i)) using 1
      simp only [gram, ← hE, map_mul π]
      congr 1
      ext i j
      simp
    rw [show m + 1 + 2 * n = (m + 2 * n) + 1 by omega, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff, hG2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 ε.ne_zero)
  have hcoeff : ∀ w, coeff m (T (π w) - (R w).m.trace) = constantCoeff (E w) := fun w => by
    simp [hE w, coeff_X_pow_mul']
  obtain ⟨f, hf⟩ := hT.spans
  have hx' : ∃ f, frameDet (full x') f ≠ 0 := by
    refine ⟨fun a => .of (f a), ?_⟩
    have : frameDet (full x') (fun a => .of (f a)) = frameDet (full x) f := by
      rfl
    rwa [this]
  have htr : IsTrace fun w => constantCoeff (E w) := fun u v => by
    simp only [← hcoeff, map_mul, hT.trace (π u) (π v), ArtinAllFieldsProofs.TraceLiftingSteps.trace_mul_comm (R u)]
  obtain ⟨a, b, D, hD⟩ := isInner_full x' hx' htr he
  obtain ⟨r', h1, h2, h3⟩ := ArtinAllFieldsProofs.TraceLiftingSteps.step hn x T (m := m) (p := m - 1) (by omega) (by omega)
    (by omega) (by omega) r h.red_eq h.dvd hT.cyc a b D (Or.inl (by omega)) (fun w => by
      have := hD w
      simp only [← hcoeff, hπ, hRw, full, x', MonoidHom.comp_apply] at this
      exact this)
  exact ⟨r', ⟨h1, h2⟩, h3⟩

theorem LiftsBy.exists_rep (hn : 0 < n) {r} (h : LiftsBy x T 2 r) (hT : ∀ m, IsArc x T m)
    (hG : ∀ g g' : Option (Full n) → Γ, gram T g g' = 0) :
    ∃ r : Γ →* ArcCone n Ω, (∀ g, red (r g) = x g) ∧ ∀ g, T g = (r g).m.trace :=
  ArtinAllFieldsProofs.TraceLiftingSteps.exists_limit x (hT 2).spans T r ⟨h.red_eq, h.dvd⟩ fun m hm s hs => by
    obtain ⟨s', h1, h2⟩ := LiftsBy.succ hn ⟨hs.1, hs.2⟩ hm (hT (m + 1)) fun g g' => by rw [hG]; exact dvd_zero _
    exact ⟨s', ⟨h1.red_eq, h1.dvd⟩, h2⟩

theorem exists_character (x : ConeRepresentation n Γ Ω) (hu : ∀ g, IsUnit (x g))
    (hx : ∃ f, frameDet (full x) f ≠ 0) {e : Γ → Ω} (he : IsTrace e)
    (h : ∀ g h, pairing (levi x) e g h = 0) :
    ∃ ω : Γ → Ω, (∀ g h, ω (g * h) = ω g + ω h) ∧
      ∀ {D : Type} [Monoid D] (j : D →* Γ) (χ : Fin (n+1) → D →* Ω) (d : Fin (n+1) → D → Ω),
        Function.Injective χ → (∀ i g h, d i (g * h) = χ i g * d i h + d i g * χ i h) →
        (∀ g, (x (j g)).m.trace = ∑ i, χ i g) → (∀ g, (x (j g)).m (Fin.last n) (Fin.last n) = χ (Fin.last n) g) →
        (∀ g, e (j g) = ∑ i, d i g) → ∀ g, d (Fin.last n) g = χ (Fin.last n) g * ω (j g) := ArtinAllFieldsProofs.TraceCharacterZeroPairing.exists_character x hu hx he h

theorem law (hn : 0 < n) (hu : ∀ g, IsUnit (x g)) (hT : IsArc x T 2)
    (r : Γ →* ArcCone n Ω) (hr : ∀ g, red (r g) = x g)
    (hΦ : ∀ g h g' h' : Option (Levi n) → Γ,
      coeff 1 (gram T g h) * e0 x g' h' = coeff 1 (gram T g' h') * e0 x g h) :
    ∃ (lam : Ω) (ω : Γ → Ω), (∀ g h, ω (g * h) = ω g + ω h) ∧ (lam = 1 → ∃ r', LiftsBy x T 2 r') ∧
      ∀ {D : Type} [Monoid D] (j : D →* Γ) (δ δ' : Fin (n+1) → D →* Ω⟦X⟧),
        (∀ i g, constantCoeff (δ i g) = constantCoeff (δ' i g)) →
        Function.Injective (fun i g => constantCoeff (δ i g)) →
        (∀ g, constantCoeff (δ (Fin.last n) g) = (x (j g)).m (Fin.last n) (Fin.last n)) →
        (∀ g, X ^ 2 ∣ T (j g) - ∑ i, δ i g) → (∀ g, (r (j g)).m.trace = ∑ i, δ' i g) →
        ∀ g, coeff 1 (δ (Fin.last n) g) - lam * coeff 1 (δ' (Fin.last n) g) =
          constantCoeff (δ (Fin.last n) g) * ω (j g) := by
  obtain ⟨ε, hε⟩ := gram_levi n
  have hεne : ((ε : ℤ) : Ω) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero ε)
  have hgT := fun g h => (hε x T hT.const g h).2
  have hcr : ∀ g, constantCoeff (r g).m.trace = (x g).m.trace := fun g => by
    rw [← hr g]
    simp [red, Matrix.trace]
  have hgr := fun g h => (hε x (fun g => (r g).m.trace) hcr g h).2
  obtain ⟨lam, ω, hω, hone, hD⟩ := ArtinAllFieldsProofs.TraceCharacterZeroPairing.law_core hn x hu hT.spans T hT.trace r hr
    (fun g h g' h' => mul_left_cancel₀ hεne (by
      have := hΦ g h g' h'
      rw [hgT, hgT] at this
      linear_combination this))
  refine ⟨lam, ω, hω, fun hl => lifts_two hn hT r hr fun g h => ?_, hD⟩
  rw [hgT, hgr, hone hl g h]

theorem exists_arc {O : Type} [CommRing O] {t : O} (ht : t ∈ nonZeroDivisors O) (φ : O →+* Ω)
    (hφ : ∀ a, φ a = 0 ↔ t ∣ a) (c : Ω) :
    ∃ arc : O →+* Ω⟦X⟧, (∀ a, constantCoeff (arc a) = φ a) ∧ arc t = C c * X :=
  ArtinAllFieldsProofs.FormalArcExtension.exists_arc ht φ hφ c

end ArtinAllFields.EisensteinLadder
