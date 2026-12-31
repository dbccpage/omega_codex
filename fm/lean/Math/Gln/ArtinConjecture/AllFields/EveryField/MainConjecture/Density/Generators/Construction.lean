import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Generators.DualBases
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.PlusMinusDualBases
open ArtinSoluble ArtinSoluble.CA Filter Topology Module CMFieldCohomologyBounds
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem conj_sq : Qb.conj * Qb.conj = 1 := AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj])
theorem conj_inv : Qb.conj⁻¹ = Qb.conj := inv_eq_of_mul_eq_one_right conj_sq

omit [Fact p.Prime] in
theorem complexConjugation_eq : complexConjugation p = ofSeq p (fun _ => Qb.conj) := rfl

theorem ofSeq_conj_inv {s : ℕ → GQ} (h : ∀ m, Qb.conj * s m * Qb.conj⁻¹ = (s m)⁻¹) :
    complexConjugation p * ofSeq p s * (complexConjugation p)⁻¹ = (ofSeq p s)⁻¹ := by
  have : (fun _ => Qb.conj) * s * (fun _ => Qb.conj)⁻¹ = s⁻¹ := funext h
  rw [complexConjugation_eq, ← map_inv, ← map_mul, ← map_mul, this, map_inv]

theorem ofSeq_conj_mul {s z : ℕ → GQ} (h : ∀ m, Qb.conj * s m * Qb.conj⁻¹ = s m * z m) :
    complexConjugation p * ofSeq p s * (complexConjugation p)⁻¹ = ofSeq p s * ofSeq p z := by
  have : (fun _ => Qb.conj) * s * (fun _ => Qb.conj)⁻¹ = s * z := funext h
  rw [complexConjugation_eq, ← map_inv, ← map_mul, ← map_mul, this, map_mul]

theorem quo_map_inv {H : Subgroup (𝔾 p)} {G : Type} [Group G] {T : Set (Place p)} {f : 𝔾 p → G}
    (hf : IsQuo H T f) {x : 𝔾 p} (hx : x ∈ H) : f x⁻¹ = (f x)⁻¹ := by
  have := hf.mul x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, quo_map_one hf] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem eig_minus {X : 𝔾 p} (hX : X ∈ D.k) (e : complexConjugation p * X * (complexConjugation p)⁻¹ = X⁻¹) : IsEig D.k false X := by
  intro G _ _ f _ hf
  rw [e, quo_map_inv hf hX]; rfl

def Tame' (p : ℕ) (z : GQ) : Prop := ∀ U : Subgroup GQ, U.Normal → IsOpen (U : Set GQ) → ∃ j, Nat.Coprime j p ∧ z ^ j ∈ U

theorem eig_plus {X : 𝔾 p} (hX : X ∈ D.k) {z : ℕ → GQ} (hz : ∀ m, Tame' p (z m))
    (e : complexConjugation p * X * (complexConjugation p)⁻¹ = X * ofSeq p z) : IsEig D.k true X := by
  intro G _ _ f pG hf
  have hc : complexConjugation p * X * (complexConjugation p)⁻¹ ∈ D.k := D.galois_k.conj_mem _ D.c_mem _ hX
  have hZ : ofSeq p z ∈ D.k := by
    have := mul_mem (inv_mem hX) hc
    rwa [e, inv_mul_cancel_left] at this
  rw [e, hf.mul _ hX _ hZ, quo_eq_one D.k.isOpen pG hf (fun m => hz m) hZ, mul_one]; rfl

theorem pow_factorial_mem {U : Subgroup GQ} (hU : U.Normal) (hUo : IsOpen (U : Set GQ)) {B : ℕ} (hB : U.index ≤ B) (x : GQ) :
    x ^ B.factorial ∈ U := by
  have hfin : Finite (GQ ⧸ U) := U.quotient_finite_of_isOpen hUo
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_natCard _).trans (Nat.dvd_factorial Nat.card_pos hB)

theorem ofSeq_mem_of_pow (K : LimitField p) {h y : ℕ → GQ} (hh : ofSeq p h ∈ K)
    (hy : ∀ m (U : Subgroup GQ), U.Normal → IsOpen (U : Set GQ) → ∃ e : ℕ, (y m)⁻¹ * h m ^ e ∈ U) : ofSeq p y ∈ K := by
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset (K.isOpen.mem_nhds K.one_mem)
  obtain ⟨B, hB⟩ := M.bdd_index
  have red : ∀ m, ∃ e : Fin B.factorial, (y m)⁻¹ * h m ^ (e : ℕ) ∈ M.U m := fun m => by
    obtain ⟨e, he⟩ := hy m (M.U m) (M.normal m) (M.isOpen m)
    have hpow := pow_factorial_mem (M.normal m) (M.isOpen m) (hB m) (h m)
    refine ⟨⟨e % B.factorial, Nat.mod_lt _ (Nat.factorial_pos B)⟩, ?_⟩
    have e1 : h m ^ e = h m ^ (e % B.factorial) * (h m ^ B.factorial) ^ (e / B.factorial) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have := mul_mem he (inv_mem (pow_mem hpow (e / B.factorial)))
    rwa [e1, ← mul_assoc, mul_inv_cancel_right] at this
  choose E hE using red
  obtain ⟨j, hj⟩ := (Ultrafilter.map E NatHyperfilter).eq_pure_of_finite
  have hev : ∀ᶠ m in (NatHyperfilter : Filter ℕ), E m = j := by
    have : ({j} : Set (Fin B.factorial)) ∈ (Ultrafilter.map E NatHyperfilter : Filter (Fin B.factorial)) := by
      rw [hj]; exact Filter.mem_pure.2 rfl
    exact this
  have h1 : ofSeq p (y⁻¹ * h ^ (j : ℕ)) ∈ M.field :=
    (M.ofSeq_mem_field _).2 (hev.mono fun m hm => by simpa [hm] using hE m)
  have h2 : (ofSeq p y)⁻¹ * ofSeq p h ^ (j : ℕ) ∈ K := by rw [← map_inv, ← map_pow, ← map_mul]; exact hM h1
  have := mul_mem (pow_mem hh (j : ℕ)) (inv_mem h2)
  simpa [mul_inv_rev, mul_assoc] using this

theorem conj_gen_inv {G : Type} [Group G] (c g : G) (hc : c * c = 1) :
    c * (g⁻¹ * (c * g * c⁻¹)) * c⁻¹ = (g⁻¹ * (c * g * c⁻¹))⁻¹ := by
  have hc' : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  simp only [mul_inv_rev, inv_inv, hc', mul_assoc, hc, mul_one]

open Classical in
def ext (D : Setting p) (η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p) (g : 𝔾 p) : Multiplicative (ZMod p) :=
  if h : g ∈ D.k then Multiplicative.ofAdd (η ⟨g, h⟩) else 1

theorem ext_of_mem {η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p} {g : 𝔾 p} (h : g ∈ D.k) :
    ext D η g = Multiplicative.ofAdd (η ⟨g, h⟩) := by simp [ext, h]

theorem ext_quo {T : Set (Place p)} {η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p} (h : η ∈ Homs D T) : IsQuo D.k T (ext D η) := by
  refine ⟨fun g hg g' hg' => ?_, ?_, fun w hw g hg => ?_⟩
  · rw [ext_of_mem hg, ext_of_mem hg', ext_of_mem (mul_mem hg hg'), ← ofAdd_add]
    exact congrArg _ (h.1 ⟨g, hg⟩ ⟨g', hg'⟩)
  · have : (fun g : ↥(D.k : Subgroup (𝔾 p)) => ext D η g) = Multiplicative.ofAdd ∘ η := funext fun g => ext_of_mem g.2
    rw [this]; exact h.2.1.comp _
  · rw [ext_of_mem hg.2, h.2.2 w hw ⟨g, hg.2⟩ hg.1]; rfl

theorem pGroup_mult : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)

theorem homs_tame {T : Set (Place p)} {η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p} (h : η ∈ Homs D T) {z : ℕ → GQ}
    (hz : ∀ m, Tame' p (z m)) (hZ : ofSeq p z ∈ D.k) : η ⟨ofSeq p z, hZ⟩ = 0 := by
  have := quo_eq_one D.k.isOpen pGroup_mult (ext_quo h) (fun m => hz m) hZ
  rwa [ext_of_mem hZ, ofAdd_eq_one] at this

theorem homs_of_quo {T : Set (Place p)} {f : 𝔾 p → Multiplicative (ZMod p)} (hf : IsQuo D.k T f) :
    (fun a : ↥(D.k : Subgroup (𝔾 p)) => Multiplicative.toAdd (f a)) ∈ Homs D T :=
  ⟨fun a b => by simp only [Subgroup.coe_mul, hf.mul _ a.2 _ b.2, toAdd_mul], hf.lc.comp _,
    fun w hw a ha => by simp only [hf.unr w hw a ⟨ha, a.2⟩, toAdd_one]⟩

theorem exists_minus_gen {γ : ℕ → GQ} (hG : ofSeq p γ ∈ D.k) : ∃ b : ℕ → GQ, ∃ hX : ofSeq p b ∈ D.k,
    (∀ m, Qb.conj * b m * Qb.conj⁻¹ = (b m)⁻¹) ∧ ∀ {T : Set (Place p)} (η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p), η ∈ Homs D T →
      η ⟨ofSeq p b, hX⟩ = -η ⟨_, hG⟩ + η (cj D ⟨_, hG⟩) := by
  set b : ℕ → GQ := fun m => (γ m)⁻¹ * (Qb.conj * γ m * Qb.conj⁻¹) with hb
  have e : ofSeq p b = (ofSeq p γ)⁻¹ * (complexConjugation p * ofSeq p γ * (complexConjugation p)⁻¹) := by
    rw [complexConjugation_eq, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]; rfl
  have hX : ofSeq p b ∈ D.k := e ▸ mul_mem (inv_mem hG) (D.galois_k.conj_mem _ D.c_mem _ hG)
  refine ⟨b, hX, fun m => conj_gen_inv _ _ conj_sq, fun η hη => ?_⟩
  have : (⟨ofSeq p b, hX⟩ : ↥(D.k : Subgroup (𝔾 p))) = (⟨_, hG⟩ : ↥(D.k : Subgroup (𝔾 p)))⁻¹ * cj D ⟨_, hG⟩ := Subtype.ext e
  rw [this, hη.1, homs_map_inv hη]

theorem exists_plus_gen (odd : p ≠ 2) {γ : ℕ → GQ} (hG : ofSeq p γ ∈ D.k) : ∃ b z : ℕ → GQ, ∃ hX : ofSeq p b ∈ D.k,
    (∀ m, Tame' p (z m)) ∧ (∀ m, Qb.conj * b m * Qb.conj⁻¹ = b m * z m) ∧
    ∀ {T : Set (Place p)} (η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p), η ∈ Homs D T →
      2 * (η ⟨ofSeq p b, hX⟩ - η ⟨_, hG⟩) = -η ⟨_, hG⟩ + η (cj D ⟨_, hG⟩) := by
  set h : ℕ → GQ := fun m => (γ m)⁻¹ * (Qb.conj * γ m * Qb.conj⁻¹) with hh
  have hc : ∀ m, Qb.conj * h m * Qb.conj⁻¹ = (h m)⁻¹ := fun m => conj_gen_inv _ _ conj_sq
  choose y hy1 hy2 hy3 using fun m => exists_half odd (h m) Qb.conj (hc m)
  set z : ℕ → GQ := fun m => h m * (y m * y m)⁻¹ with hz
  set b : ℕ → GQ := fun m => γ m * y m with hb
  have eH : ofSeq p h = (ofSeq p γ)⁻¹ * (complexConjugation p * ofSeq p γ * (complexConjugation p)⁻¹) := by
    rw [complexConjugation_eq, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]; rfl
  have hH : ofSeq p h ∈ D.k := eH ▸ mul_mem (inv_mem hG) (D.galois_k.conj_mem _ D.c_mem _ hG)
  have hY : ofSeq p y ∈ D.k := ofSeq_mem_of_pow D.k hH fun m U hU hUo => (hy3 m U hU hUo).1
  have eb : ofSeq p b = ofSeq p γ * ofSeq p y := by rw [← map_mul]; rfl
  have hX : ofSeq p b ∈ D.k := eb ▸ mul_mem hG hY
  have ehz : ∀ m, h m = z m * (y m * y m) := fun m => by simp only [hz, inv_mul_cancel_right]
  have eZ : ofSeq p h = ofSeq p z * (ofSeq p y * ofSeq p y) := by
    rw [← map_mul, ← map_mul]; exact congrArg _ (funext ehz)
  have hZ : ofSeq p z ∈ D.k := by
    have := mul_mem hH (inv_mem (mul_mem hY hY))
    rwa [eZ, mul_inv_cancel_right] at this
  have tz : ∀ m, Tame' p (z m) := fun m U hU hUo => (hy3 m U hU hUo).2
  refine ⟨b, z, hX, tz, fun m => ?_, fun η hη => ?_⟩
  · have e1 : Qb.conj * γ m * Qb.conj⁻¹ = γ m * h m := by simp only [hh, mul_inv_cancel_left]
    calc Qb.conj * b m * Qb.conj⁻¹ = (Qb.conj * γ m * Qb.conj⁻¹) * (Qb.conj * y m * Qb.conj⁻¹) := by simp only [hb]; group
      _ = γ m * h m * (y m)⁻¹ := by rw [e1, hy1]
      _ = γ m * (h m * y m) * (y m)⁻¹ * (y m)⁻¹ := by group
      _ = γ m * (y m * h m) * (y m)⁻¹ * (y m)⁻¹ := by rw [hy2]
      _ = b m * z m := by simp only [hb, hz]; group
  · have e1 : (⟨ofSeq p b, hX⟩ : ↥(D.k : Subgroup (𝔾 p))) = ⟨_, hG⟩ * ⟨_, hY⟩ := Subtype.ext eb
    have e2 : (⟨ofSeq p h, hH⟩ : ↥(D.k : Subgroup (𝔾 p))) = ⟨_, hZ⟩ * (⟨_, hY⟩ * ⟨_, hY⟩) := Subtype.ext eZ
    have e3 : (⟨ofSeq p h, hH⟩ : ↥(D.k : Subgroup (𝔾 p))) = (⟨_, hG⟩ : ↥(D.k : Subgroup (𝔾 p)))⁻¹ * cj D ⟨_, hG⟩ :=
      Subtype.ext eH
    have v1 := congrArg η e1
    have v2 := congrArg η e2
    have v3 := congrArg η e3
    rw [hη.1] at v1
    rw [hη.1, hη.1, homs_tame hη tz hZ] at v2
    rw [hη.1, homs_map_inv hη] at v3
    rw [v1]; linear_combination -(v3.symm.trans v2)

theorem noSha {S : D.K.Lev} (h : S.L1) : ShaVanishes S := by
  intro η hη loc
  obtain ⟨c, rfl⟩ := h η hη (fun w hw _ g hg => loc w hw g hg)
  obtain ⟨x, m, e⟩ := D.f1 _ D.E.v_mem
  have := loc _ (S.isLevel.pPlaces_subset D.E.v_mem) x m
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at this
  rcases this with rfl | h0
  · simp
  · exact absurd h0 e

omit [Fact p.Prime] in
theorem ofAbsGaloisRat_eq (x : GQ) : ofAbsGaloisRat p x = ofSeq p (fun _ => x) := rfl

theorem exists_gen (odd : p ≠ 2) {T : Set (Place p)} {ι : Type} (ev : ι → ↥(D.k : Subgroup (𝔾 p)) → ZMod p)
    (hev : ∀ j, ev j ∈ Homs D T) (sgn : ι → Bool) (hsg : ∀ j, sgn j = true → ev j ∈ Even D)
    (hsg' : ∀ j, sgn j = false → ev j ∈ Odd D) (i : ι) [DecidableEq ι] {γ : ℕ → GQ} (hG : ofSeq p γ ∈ D.k)
    (hγ : ∀ j, ev j ⟨_, hG⟩ = if j = i then (if sgn i then 1 else -(2 : ZMod p)⁻¹) else 0) :
    ∃ b : ℕ → GQ, ∃ hX : ofSeq p b ∈ D.k, (∀ j, ev j ⟨_, hX⟩ = if j = i then 1 else 0) ∧
      IsEig D.k (sgn i) (ofSeq p b) ∧ ∀ m, ofAbsGaloisRat p (b m) ∈ D.k → IsEig D.k (sgn i) (ofAbsGaloisRat p (b m)) := by
  have two0 := two_ne_zero' odd
  cases hi : sgn i
  · obtain ⟨b, hX, hc, hv⟩ := exists_minus_gen hG
    refine ⟨b, hX, fun j => ?_, eig_minus hX (ofSeq_conj_inv hc), fun m hm => ?_⟩
    · rw [hv _ (hev j)]
      cases hj : sgn j
      · rw [(mem_odd.1 (hsg' j hj)) _, hγ j]
        by_cases e : j = i
        · subst e; rw [hi] at hj ⊢; simp only [if_true, Bool.false_eq_true, if_false]
          field_simp; ring
        · simp [e]
      · rw [(mem_even.1 (hsg j hj)) _, neg_add_cancel]
        have : j ≠ i := fun e => by rw [e, hi] at hj; exact Bool.false_ne_true hj
        simp [this]
    · rw [ofAbsGaloisRat_eq] at hm ⊢
      exact eig_minus hm (ofSeq_conj_inv (s := fun _ => b m) fun _ => hc m)
  · obtain ⟨b, z, hX, tz, hcz, hv⟩ := exists_plus_gen odd hG
    refine ⟨b, hX, fun j => ?_, eig_plus hX tz (ofSeq_conj_mul hcz), fun m hm => ?_⟩
    · have h2 := hv _ (hev j)
      cases hj : sgn j
      · rw [(mem_odd.1 (hsg' j hj)) _] at h2
        have : j ≠ i := fun e => by rw [e, hi] at hj; exact Bool.false_ne_true hj.symm
        rw [hγ j, if_neg this] at h2
        simp only [neg_zero, add_zero, sub_zero, mul_eq_zero, two0, false_or] at h2
        rw [h2, if_neg this]
      · rw [(mem_even.1 (hsg j hj)) _, neg_add_cancel, mul_eq_zero, sub_eq_zero] at h2
        rw [h2.resolve_left two0, hγ j]
        by_cases e : j = i
        · subst e; simp [hi]
        · simp [e]
    · rw [ofAbsGaloisRat_eq] at hm ⊢
      exact eig_plus hm (z := fun _ => z m) (fun _ => tz m)
        (ofSeq_conj_mul (s := fun _ => b m) (z := fun _ => z m) fun _ => hcz m)

theorem eventually_ofAbsGaloisRat_mem (K : LimitField p) (hK : IsFixedField (K : Subgroup (𝔾 p))) {s : ℕ → GQ} (hs : ofSeq p s ∈ K) :
    ∀ᶠ m in (NatHyperfilter : Filter ℕ), ofAbsGaloisRat p (s m) ∈ K := by
  set U : Subgroup GQ := (K : Subgroup (𝔾 p)).map (toAbsoluteGalois p).toMonoidHom with hU
  have sat : ∀ g, toAbsoluteGalois p g ∈ U → g ∈ K := fun g ⟨g', hg', e⟩ => by
    have : toAbsoluteGalois p (g'⁻¹ * g) = 1 := by rw [map_mul, map_inv]; exact inv_mul_eq_one.2 e
    simpa using mul_mem hg' (hK _ this)
  have Uc : IsClosed (U : Set GQ) :=
    ((K.isClosed.isCompact).image (toAbsoluteGalois p).continuous).isClosed
  have Uf : U.FiniteIndex := ⟨fun h0 => (K : Subgroup (𝔾 p)).index_ne_zero_of_finite
    (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_map_dvd _ toAbsGaloisRat_surjective))⟩
  have Uo : IsOpen (U : Set GQ) := U.isOpen_of_isClosed_of_finiteIndex Uc
  have : ulim s ∈ U := ⟨_, hs, toAbsGaloisRat_ofSeq s⟩
  have hev : ∀ᶠ m in (NatHyperfilter : Filter ℕ), s m ∈ U := tendsto_ultralimit s (Uo.mem_nhds this)
  exact hev.mono fun m hm => sat _ (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hm)

theorem exists_gens' {S : D.K.Lev} {A : D.Cls} (lev : D.IsLevel A.set S) (h : S.L1) (M : Mark D S) :
    ShaVanishes S ∧ ∃ (x y : ℕ) (b : Fin x ⊕ Fin y → ℕ → GQ),
    Fintype.card M.U + Fintype.card M.V + Fintype.card M.Q ≤ y ∧ 1 + Fintype.card M.U + 2 * (Fintype.card M.V + Fintype.card M.Q) ≤ x + y ∧
    IsGens D.k S.set (fun i => ofSeq p (b i)) ∧ ∀ i, IsEig D.k i.isLeft (ofSeq p (b i)) ∧ ∀ᶠ m in NatHyperfilter, IsEig D.k i.isLeft (ofAbsGaloisRat p (b i m)) := by
  classical
  have odd : p ≠ 2 := D.K.odd
  refine ⟨noSha h, ?_⟩
  have cl := card_le lev h M
  have ml := minus_le lev h M
  have : FiniteDimensional (ZMod p) (Homs D S.set) := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional (ZMod p) (Plus D S.set) := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional (ZMod p) (Minus D S.set) := Submodule.finiteDimensional_of_le inf_le_left
  have hsup : Plus D S.set ⊔ Minus D S.set = Homs D S.set :=
    le_antisymm (sup_le inf_le_left inf_le_left) (le_plus_sup_minus lev.stable)
  have hdim : finrank (ZMod p) (Plus D S.set) + finrank (ZMod p) (Minus D S.set) = finrank (ZMod p) (Homs D S.set) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (Plus D S.set) (Minus D S.set)
    rw [hsup, (disjoint_plus_minus S.set).eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  set x := finrank (ZMod p) (Plus D S.set)
  set y := finrank (ZMod p) (Minus D S.set)
  let bP := Module.finBasis (ZMod p) (Plus D S.set)
  let bM := Module.finBasis (ZMod p) (Minus D S.set)
  set vP : Fin x → ↥(D.k : Subgroup (𝔾 p)) → ZMod p := (Plus D S.set).subtype ∘ bP with hvP
  set vM : Fin y → ↥(D.k : Subgroup (𝔾 p)) → ZMod p := (Minus D S.set).subtype ∘ bM with hvM
  set ev : Fin x ⊕ Fin y → ↥(D.k : Subgroup (𝔾 p)) → ZMod p := Sum.elim vP vM with hevd
  have hev : ∀ j, ev j ∈ Homs D S.set := by
    rintro (j | j)
    · exact (bP j).2.1
    · exact (bM j).2.1
  have spP : Submodule.span (ZMod p) (Set.range vP) = Plus D S.set := by
    rw [hvP, Set.range_comp, Submodule.span_image, bP.span_eq, Submodule.map_subtype_top]
  have spM : Submodule.span (ZMod p) (Set.range vM) = Minus D S.set := by
    rw [hvM, Set.range_comp, Submodule.span_image, bM.span_eq, Submodule.map_subtype_top]
  have liP : LinearIndependent (ZMod p) vP := bP.linearIndependent.map' _ (Submodule.ker_subtype _)
  have liM : LinearIndependent (ZMod p) vM := bM.linearIndependent.map' _ (Submodule.ker_subtype _)
  have li : LinearIndependent (ZMod p) ev := by
    rw [hevd]
    refine LinearIndependent.sum_type liP liM ?_
    rw [spP, spM]; exact disjoint_plus_minus S.set
  have hspan : Homs D S.set ≤ Submodule.span (ZMod p) (Set.range ev) := by
    rw [← hsup, ← spP, ← spM]
    exact sup_le (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩))
      (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨.inr j, rfl⟩))
  let sgn : Fin x ⊕ Fin y → Bool := fun i => i.isLeft
  have hsg : ∀ j, sgn j = true → ev j ∈ Even D := by
    rintro (j | j) hj
    · exact (bP j).2.2
    · exact absurd hj (by simp [sgn])
  have hsg' : ∀ j, sgn j = false → ev j ∈ Odd D := by
    rintro (j | j) hj
    · exact absurd hj (by simp [sgn])
    · exact (bM j).2.2
  have hgen : ∀ i, ∃ b : ℕ → GQ, ∃ hX : ofSeq p b ∈ D.k, (∀ j, ev j ⟨_, hX⟩ = if j = i then 1 else 0) ∧
      IsEig D.k (sgn i) (ofSeq p b) ∧ ∀ m, ofAbsGaloisRat p (b m) ∈ D.k → IsEig D.k (sgn i) (ofAbsGaloisRat p (b m)) := by
    intro i
    obtain ⟨a, ha⟩ := exists_values ev hev li (fun j => if j = i then (if sgn i then 1 else -(2 : ZMod p)⁻¹) else 0)
    obtain ⟨γ, hγ, hv⟩ := exists_ofSeq_values ev hev a
    exact exists_gen odd ev hev sgn hsg hsg' i hγ fun j => (hv j).trans (ha j)
  choose b hX hval heig hstage using hgen
  have gens : IsGens D.k S.set (fun i => ofSeq p (b i)) := by
    refine ⟨hX, fun yv => ?_, fun f hf h1 g hg => ?_⟩
    · set η := ∑ j, Multiplicative.toAdd (yv j) • ev j with hη
      have hη' : η ∈ Homs D S.set := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hev j)
      refine ⟨ext D η, ext_quo hη', fun i => ?_⟩
      rw [ext_of_mem (hX i)]
      simp only [hη, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hval, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, ofAdd_toAdd]
    · have hη := homs_of_quo hf
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 (hspan hη)
      have c0 : ∀ i, c i = 0 := fun i => by
        have := congrFun hc ⟨_, hX i⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hval, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
        rw [this, h1 i, toAdd_one]
      have := congrFun hc ⟨g, hg⟩
      simp only [c0, zero_smul, Finset.sum_const_zero, Pi.zero_apply] at this
      exact toAdd_eq_zero.1 this.symm
  refine ⟨x, y, b, ml, hdim ▸ cl, gens, fun i => ⟨heig i, ?_⟩⟩
  exact (eventually_ofAbsGaloisRat_mem D.k (fun g hg => D.L₀_le_k (D.fixed g hg)) (hX i)).mono fun m hm => hstage i m hm

end ArtinAllFields.EF.MC.ParallelDensity.PlusMinusDualBases
