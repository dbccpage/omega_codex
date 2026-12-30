import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.FirstOrderClasses
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.TowerImage
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def firstJet {n : ℕ} (a : Mat n (ZMod p)) : Mat n (PowerSeries (ZMod p)) :=
  1 + (PowerSeries.X : PowerSeries (ZMod p)) • a.map PowerSeries.C

theorem firstJet_zero {n : ℕ} : firstJet (0 : Mat n (ZMod p)) = 1 := by
  ext s t
  simp [firstJet]

theorem firstJet_transpose {n : ℕ} (a : Mat n (ZMod p)) : (firstJet a).transpose = firstJet a.transpose := by
  simp [firstJet, Matrix.transpose_map]

theorem firstJet_add {n : ℕ} (a b : Mat n (ZMod p)) :
    firstJet (a + b) = firstJet a * firstJet b + (PowerSeries.X : PowerSeries (ZMod p)) ^ 2 • -(a.map PowerSeries.C * b.map PowerSeries.C) := by
  simp only [firstJet, Matrix.map_add _ (map_add _), mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq,
    smul_add, smul_neg]
  abel

theorem firstJet_coeff {n : ℕ} (a : Mat n (ZMod p)) : (firstJet a).map (PowerSeries.coeff 1) = a := by
  ext s t
  by_cases h : s = t <;> simp [firstJet, h, PowerSeries.coeff_one]

theorem firstJet_res {n : ℕ} (a : Mat n (ZMod p)) : IsResiduallyTrivial (firstJet a) := fun s t => by
  simp [firstJet, PowerSeries.isUnit_iff_constantCoeff]

theorem firstJet_isUnit {n : ℕ} (a : Mat n (ZMod p)) : IsUnit (firstJet a) := by
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have e : (PowerSeries.constantCoeff).mapMatrix (firstJet a) = 1 := by
    ext s t
    by_cases h : s = t <;> simp [firstJet, Matrix.one_apply, h]
  simp [e]

theorem firstJet_det {n : ℕ} {a : Mat n (ZMod p)} (h : a.trace = 0) :
    (firstJet a).det - 1 ∈ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ 2} := by
  have t : (a.map PowerSeries.C).trace = 0 := by
    simpa [Matrix.trace, map_sum] using congrArg (PowerSeries.C : ZMod p →+* PowerSeries (ZMod p)) h
  rw [firstJet, Matrix.det_one_add_smul, t, zero_mul, add_zero, add_sub_cancel_left]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem first_cong {n : ℕ} {a b M : Mat n (PowerSeries (ZMod p))} (hb : IsUnit b)
    (e : a = b + (PowerSeries.X : PowerSeries (ZMod p)) ^ 2 • M) : Cong ((Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ 2}) • ⊤) a b := by
  obtain ⟨u, rfl⟩ := hb
  refine ⟨(PowerSeries.X : PowerSeries (ZMod p)) ^ 2 • (M * ↑u⁻¹), Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial, ?_⟩
  rw [e, add_mul, one_mul, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

theorem first_lift_one {G R : Type} [Group G] [TopologicalSpace G] [CommRing R] [IsLocalRing R] {n : ℕ} {x : G → Mat n R} (h : IsLift x) :
    x 1 = 1 := by
  have u : IsUnit (x 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_of_map_unit (IsLocalRing.residue R) _ ?_
    have e : (IsLocalRing.residue R).mapMatrix (x 1) = 1 := by
      ext s t
      have b : IsLocalRing.residue R ((x 1 - 1) s t) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).2 (h.res 1 s t)
      rw [Matrix.sub_apply, map_sub, sub_eq_zero] at b
      by_cases c : s = t <;> simpa [c, Matrix.one_apply] using b
    simp [RingHom.map_det, e]
  exact u.mul_left_cancel (by rw [mul_one, ← h.mul, one_mul])

theorem first_fixed {K : LimitField p} (hK : IsFixedField K.toSubgroup) {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} {r : 𝔾 p → Mat n R} (hr : IsLift fun g : K.toSubgroup => r g)
    (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ K.toSubgroup, r g = 1) {g : 𝔾 p} (hg : g ∈ K) (e : toAbsoluteGalois p g = 1) : r g = 1 := by
  refine sub_eq_zero.1 (IsCont.krull (N := (⊤ : Submodule R (Mat n R))) Module.Finite.fg_top fun m => ?_)
  let J := Ring.jacobson R ^ m
  let f : K.toSubgroup →* Mat n (R ⧸ J) :=
    { toFun := fun x => (Ideal.Quotient.mk J).mapMatrix (r x)
      map_one' := by rw [first_lift_one hr, map_one]
      map_mul' := fun x y => by rw [hr.mul, map_mul] }
  have lc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => (hr.cont.eventually_mem_top m x).mono fun y hy => ?_
    ext s t
    refine Ideal.Quotient.eq.2 ?_
    have : ∀ z ∈ J • (⊤ : Submodule R (Mat n R)), z s t ∈ J := fun z hz => by
      induction hz using Submodule.smul_induction_on' with
      | smul a ha b _ => exact J.mul_mem_right _ ha
      | add a _ b _ ha hb => exact J.add_mem ha hb
    exact this _ hy
  let L : LimitField p := ⟨f.ker.map K.toSubgroup.subtype, K.isOpen.isOpenMap_subtype_val _ (lc {1})⟩
  have fxL : IsFixedField L.toSubgroup :=
    isFixedField_of_unramOutside hK (isLevel_pPlaces _).toIsPrimeSet (fun w hw => ⟨p, hw⟩) fun w hw x hx =>
      ⟨⟨x, hx.2⟩, MonoidHom.mem_ker.2 (by simp [f, unr w hw x hx]), rfl⟩
  obtain ⟨x, hx, rfl⟩ := fxL g e
  have d : ∀ s t, (r x - 1) s t ∈ J := fun s t => by
    refine Ideal.Quotient.eq.1 ?_
    have c : (Ideal.Quotient.mk J).mapMatrix (r x) = (Ideal.Quotient.mk J).mapMatrix 1 := by
      rw [map_one]; exact hx
    exact congrFun (congrFun c s) t
  rw [Matrix.matrix_eq_sum_single (r (K.toSubgroup.subtype x) - 1)]
  refine Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ => ?_
  have q := Submodule.smul_mem_smul (d s t) (Submodule.mem_top : Matrix.single s t (1 : R) ∈ (⊤ : Submodule R (Mat n R)))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at q

theorem first_order {D : Setting p} {T T' : Finset ℕ} {n : ℕ} {ι : Type} [Finite ι] (G : Guards D T T')
    {E : PField p} [FiniteDimensional ℚ_[p] E] {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (hr : IsLift fun g : D.K.G => r g)
    (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) :
    ∃ D', Further D T T' D' ∧ ∃ y : ι → Arc p n, (∀ i, IsFirstOrderSurjectiveSolution D' (pPlaces p) 2 (.span {PowerSeries.X ^ 2}) (y i)) ∧
      Indep D' y ∧ ∀ D'', Further D' T T' D'' → ∀ i, Apart D'' r (y i) := by
  have := Fintype.ofFinite ι
  obtain ⟨A, Q, pQ, dQ, lc, add, tr, pol, fxA, dec, unrA, span⟩ := first_classes (ι := ι) G hr unr
  have one : ∀ i, A i 1 = 0 := fun i => by
    have h := add i 1 (one_mem _) 1 (one_mem _)
    rwa [one_mul, left_eq_add] at h
  have inv : ∀ i, ∀ g ∈ D.k, A i g = 0 → A i g⁻¹ = 0 := fun i g hg h => by
    have e := add i g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, one, h, zero_add] at e
    exact e.symm
  let M : LimitField p :=
    ⟨{ carrier := {g | g ∈ D.k ∧ ∀ i, A i g = 0}
       one_mem' := ⟨one_mem _, one⟩
       mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun i => by rw [add i a ha.1 b hb.1, ha.2 i, hb.2 i, add_zero]⟩
       inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun i => inv i a ha.1 (ha.2 i)⟩ }, by
      have o : IsOpen (Subtype.val '' ⋂ i, {g : D.k | A i g = 0}) :=
        D.k.isOpen.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun i => lc i {0})
      convert o using 1
      ext g
      simp [and_comm]⟩
  have fxk : IsFixedField D.k.toSubgroup := fun g e => D.L₀_le_k (D.fixed g e)
  have fxM : IsFixedField M.toSubgroup := fun g e => ⟨fxk g e, fun i => fxA i g (fxk g e) e⟩
  have G' : Guards D T (T' ∪ Q) := guards_mono Finset.subset_union_left G
  obtain ⟨D', a, abs, -⟩ := exists_further G' fxM
  have b : Further D T T' D' := further_mono Finset.subset_union_left a
  have kle : ∀ g ∈ D'.k, g ∈ D.k := by
    obtain ⟨F', h, -, rfl⟩ := a
    exact fun g hg => ⟨h.le hg.1, hg.2⟩
  have Kle : ∀ g ∈ D'.K.G, g ∈ D.K.G := by
    obtain ⟨F', h, -, rfl⟩ := a
    exact fun g hg => hg.1
  have unr' : ∀ i, ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D'.k → A i g = 0 := by
    intro i w hw g hI hg
    by_cases hT : w ∈ above p T
    · obtain ⟨l, hl, e⟩ := hT
      refine unrA i w ⟨l, e⟩ (fun ⟨l', hl', e'⟩ => ?_) g ⟨hI, kle g hg⟩
      have ll : l = l' := Filter.Germ.const_inj.1 (e.symm.trans e')
      subst ll
      rcases Finset.mem_insert.1 hl' with h | h
      · exact G.notMem (h ▸ hl)
      · exact Finset.disjoint_left.1 dQ h hl
    · exact (abs w (fun o => o.elim hw hT) ⟨hI, hg.1⟩).2 i
  let f : 𝔾 p → Mat n (IntegerSubring₂ E) × (ι → Multiplicative (Mat n (ZMod p))) := fun g => (r g, fun i => Multiplicative.ofAdd (A i g))
  have fmul : ∀ g ∈ D.K.G, ∀ h ∈ D.K.G, f (g * h) = f g * f h := fun g hg h hh => by
    refine Prod.ext (hr.mul ⟨g, hg⟩ ⟨h, hh⟩) (funext fun i => ?_)
    simp [f, add i g (D.K_le_k hg) h (D.K_le_k hh)]
  have fone : ∀ g, r g = 1 → (∀ i, A i g = 0) → f g = 1 := fun g e e' => Prod.ext e (funext fun i => by simp [f, e' i])
  have fcl : IsClosed {g : D.K.G | f g = 1} := by
    have e : {g : D.K.G | f g = 1} = {g : D.K.G | r g = 1} ∩ ⋂ i, {g : D.K.G | A i g = 0} := by
      ext g
      simp [f, Prod.ext_iff, funext_iff]
    rw [e]
    exact (hr.cont.isClosed_eq (IsCont.const 1)).inter (isClosed_iInter fun i =>
      ((lc i).isClosed_fiber 0).preimage (f := fun g : D.K.G => (⟨g.1, D.K_le_k g.2⟩ : D.k)) (continuous_subtype_val.subtype_mk _))
  have keep : f '' D'.Γ = f '' D.Γ := by
    refine image_keep G' a fmul fcl (fun g hg e => fone g (first_fixed D.fixed_K hr unr hg e) fun i => fxA i g (D.K_le_k hg) e) ?_
    intro w fw hw g hg
    refine fone g (unr w (fun o => hw ⟨p, Finset.mem_union_left _ G.mem, o⟩) g hg) fun i =>
      unrA i w fw (fun ⟨l, hl, e⟩ => hw ⟨l, ?_, e⟩) g ⟨hg.1, D.K_le_k hg.2⟩
    rcases Finset.mem_insert.1 hl with h | h
    · exact Finset.mem_union_left _ (h ▸ G.mem)
    · exact Finset.mem_union_right _ h
  have wit : ∀ X : ι → Mat n (ZMod p), (∀ i, (X i).trace = 0) → ∃ g ∈ D'.Γ, r g = 1 ∧ ∀ i, A i g = X i := by
    intro X hX
    obtain ⟨g, hg, e, e'⟩ := span X hX
    obtain ⟨g', hg', h⟩ : f g ∈ f '' D'.Γ := keep ▸ ⟨g, hg, rfl⟩
    exact ⟨g', hg', (congrArg Prod.fst h).trans e, fun i =>
      (Multiplicative.ofAdd.injective (congrFun (congrArg Prod.snd h) i)).trans (e' i)⟩
  let y : ι → Arc p n := fun i g => firstJet (A i g)
  have cong0 : ∀ i g, A i g = 0 → y i g = 1 := fun i g e => by simp only [y, e, firstJet_zero]
  have cst : IsCont (PowerSeries (ZMod p)) fun _ : Unit => (1 : Mat n (PowerSeries (ZMod p))) := .const 1
  refine ⟨D', b, y, fun i => ?_, fun X hX => ?_, fun D'' c i X hX => ?_⟩
  · exact
      { cont := by
          have : CompactSpace D.k := isCompact_iff_compactSpace.1 D.k.isClosed.isCompact
          exact (IsCont.of_isLocallyConstant ((lc i).comp firstJet)).comp
            (f := fun g : D'.k.toSubgroup => (⟨g.1, kle g g.2⟩ : D.k)) (continuous_subtype_val.subtype_mk _)
        res := fun g _ => firstJet_res _
        mul := fun g hg h hh => first_cong ((firstJet_isUnit _).mul (firstJet_isUnit _))
          (show firstJet (A i (g * h)) = _ by rw [add i g (kle g hg) h (kle h hh), firstJet_add])
        pol := fun g hg => first_cong (M := (-(A i g).transpose).map PowerSeries.C * (A i g).transpose.map PowerSeries.C) isUnit_one (by
          show firstJet (A i (complexConjugation p * g * complexConjugation p)) * (firstJet (A i g)).transpose = _
          have h := firstJet_add (-(A i g).transpose) (A i g).transpose
          rw [neg_add_cancel, firstJet_zero, smul_neg, ← sub_eq_add_neg] at h
          rw [pol i g (kle g hg), firstJet_transpose]
          exact eq_add_of_sub_eq' (by rw [h]; abel))
        unr := fun w hw g hI hg => ⟨0, zero_mem _, by rw [cong0 i g (unr' i w hw g hI hg)]; simp⟩
        chart := fun q hq o => absurd ⟨p, hq⟩ o.moving
        det := fun g hg => firstJet_det (tr i g (kle g hg))
        wild := fun w hw g hD hg => cong0 i g (dec i w hw g ⟨hD, kle g hg⟩)
        onto := fun X hX => by
          obtain ⟨g, hg, -, e⟩ := wit (fun _ => X) fun _ => hX
          exact ⟨g, hg, (firstJet_coeff _).trans (e i)⟩ }
  · obtain ⟨g, hg, -, e⟩ := wit X hX
    exact ⟨g, hg, fun i => (firstJet_coeff _).trans (e i)⟩
  · obtain ⟨g, hg, e, e'⟩ := wit (fun _ => X) fun _ => hX
    have im : f '' D''.Γ = f '' D'.Γ := by
      refine c.image (b.guards G) (fun x hx z hz => fmul x (Kle x hx) z (Kle z hz)) ?_ fun w hw x hx =>
        fone x (unr w hw x ⟨hx.1, Kle x hx.2⟩) fun i => unr' i w hw x hx.1 (D'.K_le_k hx.2)
      exact fcl.preimage (f := fun x : D'.K.G => (⟨x.1, Kle x x.2⟩ : D.K.G)) (continuous_subtype_val.subtype_mk _)
    obtain ⟨g', hg', h⟩ : f g ∈ f '' D''.Γ := im ▸ ⟨g, hg, rfl⟩
    exact ⟨g', hg', (congrArg Prod.fst h).trans e,
      (firstJet_coeff _).trans ((Multiplicative.ofAdd.injective (congrFun (congrArg Prod.snd h) i)).trans (e' i))⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
