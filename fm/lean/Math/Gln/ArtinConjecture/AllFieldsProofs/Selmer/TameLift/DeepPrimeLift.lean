import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.SetTheoreticLift
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Cyclic.Power
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.IdeleCompletion
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.RestrictionAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TameLiftDecompositionGroup
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.CorrectedLiftSolution Polynomial
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem p_mem_max {p : ℕ} [Fact p.Prime] {E : PField p} (L : Dom E) (m : ℕ) :
    ((p : ℕ) : MvPowerSeries (Fin m) L) ∈ maximalIdeal (MvPowerSeries (Fin m) L) := by
  have hInts : ¬ IsUnit ((p : ℕ) : IntegerSubring₂ E) := by
    rintro ⟨u, hu⟩
    have h1 : ((u * u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) = 1 := by simp
    have hn : ‖(((p : ℕ) : IntegerSubring₂ E) : PadicAlgCl p)‖ < 1 := by
      have h := PadicAlgCl.norm_extends p ((p : ℕ) : ℚ_[p])
      rw [map_natCast] at h
      push_cast
      rw [h]; exact Padic.norm_p_lt_one
    have hv : ‖(((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) : PadicAlgCl p)‖ ≤ 1 := (((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)).2.2
    have e : ((((u : IntegerSubring₂ E) * ((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) : IntegerSubring₂ E) : PadicAlgCl p) = 1 := by
      rw [Units.mul_inv]; rfl
    rw [hu, Subring.coe_mul] at e
    have := congrArg norm e
    rw [norm_mul, norm_one] at this
    have hpos : 0 ≤ ‖(((p : ℕ) : IntegerSubring₂ E) : PadicAlgCl p)‖ := norm_nonneg _
    nlinarith
  have hL : ¬ IsUnit ((p : ℕ) : L.R) := by
    intro h
    apply hInts
    have : algebraMap (IntegerSubring₂ E) L.R ((p : ℕ) : IntegerSubring₂ E) = ((p : ℕ) : L.R) := map_natCast _ _
    rw [← this] at h
    exact isUnit_of_map_unit (algebraMap (IntegerSubring₂ E) L.R) _ h
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro h
  apply hL
  have := h.map (MvPowerSeries.constantCoeff (σ := Fin m) (R := L.R))
  simpa using this

theorem mapMatrix_smul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (r : A) (M : Mat n A) :
    f.mapMatrix (r • M) = f r • f.mapMatrix M := by
  ext i k; simp

theorem uSol_chart (L : Dom E) {E₁ : ImagQuad p} {F : Fld E₁} (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (v : TamePrime F) :
    (uSol c S).x (tau v.1) = 1 + ∑ i, (uSol c S).η v i • ((uSol c S).x (frob v.1) - 1) ^ i.1 := by
  classical
  have hnt : Nontrivial (U c S) := inferInstance
  have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 hnt
  have hQ := (univ L c hc S hne).2.2 ⊥ bot_ne_top
  have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal (U c S))) := fun a b h => by
    rw [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at h; exact h
  have hm : Function.Injective (fun M : Mat n (U c S) => M.map (Ideal.Quotient.mk (⊥ : Ideal (U c S)))) :=
    Matrix.map_injective hinj
  apply hm
  have h := hQ.chart v
  simp only [Sol.map] at h
  show ((uSol c S).x (tau v.1)).map _ = (1 + ∑ i, (uSol c S).η v i • ((uSol c S).x (frob v.1) - 1) ^ i.1).map _
  rw [h]
  symm
  rw [← RingHom.mapMatrix_apply, map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mapMatrix_smul, map_pow, map_sub, map_one, RingHom.mapMatrix_apply]

section Deep
variable {E₁ : ImagQuad p} {F : Fld E₁}

theorem dec_mem {v : F.Prime} (d : Deep v) (M : Submonoid (Dec v)) (c : IsClosed (M : Set (Dec v)))
    (a : (⟨frob v, frob_mem v⟩ : Dec v) ∈ M) (b : (⟨_, tau_mem d.not_wild⟩ : Dec v) ∈ M) (g : Dec v) : g ∈ M := by
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1
    (show IsClosed (Dec v : Set F.G) from v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  obtain ⟨H, rfl⟩ : ∃ H : Subgroup (Dec v), H.toSubmonoid = M :=
    ⟨(Subgroup.closure (M : Set (Dec v))).topologicalClosure, SetLike.coe_injective <|
      (closure_submonoidClosure_eq_closure_subgroupClosure _).symm.trans (by rw [M.closure_eq, c.closure_eq])⟩
  have c' : IsClosed (H.map (Dec v).subtype : Set F.G) := (c.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨_, ⟨y, m, rfl⟩, e⟩ := d.marked.toIsOver.D_le (isClosed_map_subtype c') ⟨_, ⟨_, b, rfl⟩, rfl⟩ ⟨_, ⟨_, a, rfl⟩, rfl⟩ ⟨g.2, g.1.2⟩
  exact (Subtype.ext (Subtype.ext e) : y = g) ▸ m

theorem deep_lift {v : F.Prime} (d : Deep v) {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] (hp : (p : B) ∈ maximalIdeal B)
    {Φ : Mat n B} (hΦ : IsResiduallyTrivial Φ) {η : Fin (n + 1) → B} (hη : ∀ i, ¬ IsUnit (η i)) :
    ∃ y : Dec v →* Mat n B, IsCont B y ∧ y ⟨frob v, frob_mem v⟩ = Φ ∧
      y ⟨tau v, tau_mem d.not_wild⟩ = 1 + ∑ i, η i • (Φ - 1) ^ i.1 := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = (Φ - 1).charpoly := ⟨_, rfl⟩
  have mo : χ.Monic := hχ ▸ Matrix.charpoly_monic _
  have dg : χ.natDegree = n + 1 := by simp [hχ]
  have mem : ∀ i < n + 1, χ.coeff i ∈ maximalIdeal B := fun i lt => hχ ▸ Ideal.pow_le_self (by simp; omega)
    (Matrix.coeff_charpoly_mem_ideal_pow (M := Φ - 1) (I := maximalIdeal B) (fun i k => hΦ i k) i)
  have di : χ.IsDistinguishedAt (maximalIdeal B) := ⟨⟨fun h => mem _ (dg ▸ h)⟩, mo⟩
  have := mo.finite_adjoinRoot
  let ρ : AdjoinRoot χ →+* ResidueField B := AdjoinRoot.lift (residue B) 0 (by simpa using mem 0 n.succ_pos)
  have := ρ.domain_nontrivial
  have : IsLocalRing (AdjoinRoot χ) := .of_surjective' (S := AdjoinRoot χ) (di.algEquivQuotient.symm.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _))
    (di.algEquivQuotient.symm.surjective.comp Ideal.Quotient.mk_surjective)
  have := ArtinSoluble.CA.isCNL_of_finite_of_isLocalRing (algebraMap B (AdjoinRoot χ)) (RingHom.finite_algebraMap.2 ‹_›)
  have nu : ∀ x, ρ x = 0 → x ∈ maximalIdeal (AdjoinRoot χ) := fun x h u => (u.map ρ).ne_zero h
  have hpC : (p : AdjoinRoot χ) ∈ maximalIdeal (AdjoinRoot χ) :=
    nu _ (by rw [map_natCast, ← map_natCast (residue B)]; exact (residue_eq_zero_iff _).2 hp)
  let r := AdjoinRoot.root χ
  have hr : ρ r = 0 := by simp [ρ, r]
  let b := ∑ i, η i • r ^ i.1
  have hb : ρ b = 0 := by
    simp only [b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e : ρ (algebraMap B (AdjoinRoot χ) (η i)) = 0 := by
      rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      exact (residue_eq_zero_iff _).2 (hη i)
    rw [Algebra.smul_def, map_mul, e, zero_mul]
  obtain ⟨a₁, o₁, c₁, -⟩ := MC.TupleFiniteness.CyclicFiniteness.exists_padic_power_addChar (p := p) hpC (u := 1 + b) (by rw [add_sub_cancel_left]; exact nu _ hb)
  obtain ⟨a₂, o₂, c₂, -⟩ := MC.TupleFiniteness.CyclicFiniteness.exists_padic_power_addChar (p := p) hpC (u := 1 + r) (by rw [add_sub_cancel_left]; exact nu _ hr)
  obtain ⟨e, he⟩ : ∃ e : AdjoinRoot χ →ₐ[B] Mat n B, e r = Φ - 1 := by
    let φ : AdjoinRoot χ →+* Mat n B := Ideal.Quotient.lift (.span {χ}) (aeval (Φ - 1)).toRingHom fun q m => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 m; simp [hχ, Matrix.aeval_self_charpoly]
    have hφ : ∀ q, φ (AdjoinRoot.mk χ q) = aeval (Φ - 1) q := fun _ => rfl
    exact ⟨⟨φ, fun b => by simpa using hφ (Polynomial.C b)⟩, (hφ X).trans (aeval_X _)⟩
  obtain ⟨f, fτ, fφ, -⟩ := Marked.IsDeep.exists_coords (K := F.K) d.marked
  let ι : Dec v → ↥(v.place.D ⊓ (F.K : Subgroup (𝔾 p))) := fun g => ⟨g.1.1, g.2, g.1.2⟩
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let z : Dec v → ℤ_[p] × ℤ_[p] := fun g => Multiplicative.toAdd (f (ι g))
  have hz : Continuous z := continuous_toAdd.comp ((map_continuous f).comp hι)
  have zmul : ∀ g h, z (g * h) = z g + z h := fun g h => by
    show Multiplicative.toAdd (f (ι (g * h))) = _
    rw [show ι (g * h) = ι g * ι h from rfl, map_mul, toAdd_mul]
  have zone : z 1 = 0 := by
    have h := zmul 1 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  let κ : Dec v →* AdjoinRoot χ :=
    { toFun := fun g => a₁ (z g).1 * a₂ (z g).2
      map_one' := by simp [zone]
      map_mul' := fun g h => by
        simp only [zmul, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
        rw [mul_mul_mul_comm] }
  have hκ : IsCont (AdjoinRoot χ) κ :=
    (c₁.comp (continuous_fst.comp hz)).mul (c₂.comp (continuous_snd.comp hz))
  refine ⟨(e : AdjoinRoot χ →* Mat n B).comp κ, ?_, ?_, ?_⟩
  · have : IsLocalHom (algebraMap B (AdjoinRoot χ)) := ⟨fun x hx => by
      by_contra h
      exact (hx.map ρ).ne_zero (by rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]; exact (residue_eq_zero_iff _).2 h)⟩
    have hκB : IsCont B κ := (ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps.isCont_finite (X := AdjoinRoot χ) (φ := algebraMap B (AdjoinRoot χ))
      (RingHom.finite_algebraMap.2 ‹_›) fun b x => (Algebra.smul_def b x).symm).1 hκ
    exact hκB.map e.toLinearMap
  · show e (a₁ (z _).1 * a₂ (z _).2) = Φ
    rw [show z ⟨frob v, frob_mem v⟩ = (0, 1) from congrArg Multiplicative.toAdd (fφ _ rfl), AddChar.map_zero_eq_one, o₂, one_mul, map_add, map_one, he]
    abel
  · show e (a₁ (z _).1 * a₂ (z _).2) = _
    rw [show z ⟨tau v, tau_mem d.not_wild⟩ = (1, 0) from congrArg Multiplicative.toAdd (fτ _ rfl), AddChar.map_zero_eq_one, o₁, mul_one, map_add, map_one]
    simp only [b, map_sum, map_smul, map_pow, he]

end Deep

theorem exists_localLift {D : Setting p} {A : D.Cls} {S : D.K.Lev} (hSA : D.IsLevel A.set S) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) [ArtinSoluble.CA.IsCNL (U c S)] {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S) (hπ : Function.Surjective π)
    {x : D.K.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime D.K → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime D.K → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η)
    (hxc : IsCont (MvPowerSeries (Fin m) L) x) (v : TamePrime D.K) (hv : v.1 ∈ S.primes) :
    ∃ y : D.K.G → Mat n (MvPowerSeries (Fin m) L),
      (∀ g ∈ Dec v.1, (y g).map π = (uSol c S).x g) ∧
      (∀ g ∈ Dec v.1, ∀ h ∈ Dec v.1, y (g * h) = y g * y h) ∧
      y (tau v.1) = 1 + ∑ i, η v i • (y (frob v.1) - 1) ^ i.1 ∧
      IsCont (MvPowerSeries (Fin m) L) (fun g : Dec v.1 => y ↑g) := by
  classical
  have d : Deep v.1 := ((hSA.mem _ ((Fld.Lev.mem_primes S).1 hv)).imp id fun h => Setting.Cls.isDeep h D.K.G).resolve_left v.2
  have : ArtinSoluble.CA.IsCNL L.R := L.cnl
  have : ArtinSoluble.CA.IsCNL (MvPowerSeries (Fin m) L) := {}
  have : IsLocalHom π := hπ.isLocalHom
  have hΦ : IsResiduallyTrivial (x (frob v.1)) := res1_of_map π (by rw [hx.x_map]; exact (uSol_res L c hc S).1 _)
  have hη : ∀ i, ¬ IsUnit (η v i) := fun i u => (uSol_res L c hc S).2.1 v i (hx.η_map v i ▸ u.map π)
  obtain ⟨y₀, cy, yφ, yτ⟩ := deep_lift d (p_mem_max L m) hΦ hη
  let M : Submonoid (Dec v.1) :=
    { carrier := {g | (y₀ g).map π = (uSol c S).x g}
      one_mem' := by
        show (y₀ 1).map π = (uSol c S).x ↑(1 : Dec v.1)
        rw [map_one, Subgroup.coe_one, ← hx.x_map, hx.one]
      mul_mem' := fun {g h} (hg : _ = _) (hh : _ = _) => by
        show (y₀ (g * h)).map π = (uSol c S).x ↑(g * h)
        rw [map_mul, Matrix.map_mul, hg, hh, Subgroup.coe_mul, (uSol_alg L c hc S).1] }
  have closed : IsClosed (M : Set (Dec v.1)) := by
    have e : (M : Set (Dec v.1)) = ⋂ i, ⋂ k, {g : Dec v.1 | π (y₀ g i k) = π (x ↑g i k)} := by
      ext g
      show (y₀ g).map π = (uSol c S).x ↑g ↔ _
      simp only [Set.mem_iInter, ← hx.x_map, ← Matrix.ext_iff, Matrix.map_apply, Set.mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun k => IsCont.isClosed_eq
      ((cy.map (Matrix.entryLinearMap (MvPowerSeries (Fin m) L) (MvPowerSeries (Fin m) L) i k)).localHom π)
      (((hxc.comp continuous_subtype_val).map (Matrix.entryLinearMap (MvPowerSeries (Fin m) L) (MvPowerSeries (Fin m) L) i k)).localHom π)
  have mφ : (⟨frob v.1, frob_mem v.1⟩ : Dec v.1) ∈ M := by
    show (y₀ _).map π = _
    rw [yφ, hx.x_map]
  have mτ : (⟨tau v.1, tau_mem d.not_wild⟩ : Dec v.1) ∈ M := by
    show (y₀ _).map π = _
    rw [yτ, ← RingHom.mapMatrix_apply, map_add, map_one, map_sum, uSol_chart L c hc S v]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mapMatrix_smul, map_pow, map_sub, map_one, RingHom.mapMatrix_apply, hx.x_map, hx.η_map]
  refine ⟨fun g => if h : g ∈ Dec v.1 then y₀ ⟨g, h⟩ else 1, fun g hg => ?_, fun g hg h hh => ?_, ?_, ?_⟩
  · simp only [dif_pos hg]; exact dec_mem d M closed mφ mτ ⟨g, hg⟩
  · simp only [dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh)]; exact map_mul y₀ ⟨g, hg⟩ ⟨h, hh⟩
  · simp only [dif_pos (tau_mem d.not_wild), dif_pos (frob_mem v.1)]; rw [yτ, yφ]
  · have e : (fun g : Dec v.1 => if h : (g : D.K.G) ∈ Dec v.1 then y₀ ⟨g, h⟩ else 1) = y₀ := funext fun g => dif_pos g.2
    rw [e]; exact cy

end ArtinAllFieldsProofs.TameLiftDecompositionGroup
