import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ArtinianLifting.LiftingPointsKey
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.LocalConditionsCongruence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open IsLocalRing ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble.L ArtinAllFieldsProofs.CrystallinePath

namespace ArtinAllFieldsProofs.ArtinianPointLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem crys_congr {H : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p n} (e : ∀ g ∈ H, ρ g = ρ' g)
    (h : PadicHodge.Crys H ρ) : PadicHodge.Crys H ρ' := by
  obtain ⟨W, hW⟩ := h.2
  refine ⟨DeRhamReciprocity.N.LocalConditionCongr.isRepL_congr e h.1, W, fun g hg => ?_⟩
  have := hW g hg
  unfold PadicHodge.act at this ⊢
  rwa [e g hg] at this

theorem isCrys_congr {𝒦 : PField p} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {V V' : PadicHodge.LRep p (n + 1)}
    (e : ∀ g ∈ 𝒦.fixingSubgroup, V g = V' g) (h : IsCrys 𝒦 m V) : IsCrys 𝒦 m V' :=
  ⟨crys_congr e h.1, fun γ => DeRhamReciprocity.N.LocalConditionCongr.hasHodgeTateWeights_congr e (h.2 γ)⟩

theorem pts_ext {E : LocalLiftingRing.Cf p} (fd : FiniteDimensional ℚ_[p] E) {H : Subgroup CharactersWithLocalConditions.G}
    {ρb : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.kl p)} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep n R.R} (hU : LocalLiftingRing.IsUniv E H ρb R ρ)
    (x y : R.R →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p)
    (h : ∀ g ∈ H, ∀ a b, x ((ρ g).val a b) = y ((ρ g).val a b)) : x = y := by
  obtain ⟨c, c1, c0, hc⟩ := LocalLiftingRing.pt_pow R x
  obtain ⟨d, d1, d0, hd⟩ := LocalLiftingRing.pt_pow R y
  refine AlgHom.ext fun r => eq_of_forall_dist_le fun ε he => ?_
  obtain ⟨N₁, h₁⟩ := exists_pow_lt_of_lt_one (half_pos he) c1
  obtain ⟨N₂, h₂⟩ := exists_pow_lt_of_lt_one (half_pos he) d1
  obtain ⟨a, ha, hr⟩ := LocalLiftingRing.A.univ_gen fd hU r (N₁ + N₂)
  have exy : x a = y a := by
    clear hr
    induction ha using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨g, hg, a, b, rfl⟩ := hz; exact h g hg a b
    | algebraMap o => rw [x.commutes, y.commutes]
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | mul u v _ _ hu hv => rw [map_mul, map_mul, hu, hv]
  have i1 := hc N₁ _ (Ideal.pow_le_pow_right (Nat.le_add_right _ _) hr)
  have i2 := hd N₂ _ (Ideal.pow_le_pow_right (Nat.le_add_left _ _) hr)
  rw [dist_eq_norm, show x r - y r = x (r - a) - y (r - a) by rw [map_sub, map_sub, exy]; ring]
  exact (norm_sub_le _ _).trans (by linarith)

section
variable {𝒦 : PField p} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

def integersComparisonHom₂ (E : PField p) : LocalLiftingRing.OE E →+* IntegerSubring₂ E where
  toFun o := ⟨o.1, LocalLiftingRing.mem_coefficientRing_iff.1 o.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ofI (o : IntegerSubring₂ E) : LocalLiftingRing.OE E := ⟨o.1, LocalLiftingRing.mem_coefficientRing_iff.2 o.2⟩

theorem integersComparisonHom₂_ofI (o : IntegerSubring₂ E) : integersComparisonHom₂ E (ofI o) = o := rfl

variable (kr : KisinCrystallineLiftingRing 𝒦 n m E)

theorem entry_sub (s : 𝒦.fixingSubgroup) (i j : Fin (n + 1)) :
    kr.ρ s i j - (1 : ArtinAllFields.Gal.Mat n kr.R) i j ∈ maximalIdeal kr.R := by
  have := kr.lift.res s i j
  rw [Matrix.sub_apply] at this
  exact this

theorem adjoin_const (a : kr.R) : ∃ o : IntegerSubring₂ E, a - algebraMap (IntegerSubring₂ E) kr.R o ∈ maximalIdeal kr.R := by
  obtain ⟨q, hq, hr⟩ := kr.gen a 1
  rw [pow_one] at hr
  suffices ∃ o : IntegerSubring₂ E, q - algebraMap (IntegerSubring₂ E) kr.R o ∈ maximalIdeal kr.R by
    obtain ⟨o, ho⟩ := this
    exact ⟨o, by simpa using add_mem hr ho⟩
  clear hr
  induction hq using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨s, i, j, rfl⟩ := hz
    refine ⟨(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (IntegerSubring₂ E)) i j, ?_⟩
    have := entry_sub kr s i j
    rw [Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;> simpa using this
  | algebraMap o => exact ⟨o, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨o, ho⟩ := hu; obtain ⟨o', ho'⟩ := hv
    exact ⟨o + o', by rw [map_add, add_sub_add_comm]; exact add_mem ho ho'⟩
  | mul u v _ _ hu hv =>
    obtain ⟨o, ho⟩ := hu; obtain ⟨o', ho'⟩ := hv
    refine ⟨o * o', ?_⟩
    rw [map_mul, show u * v - algebraMap _ kr.R o * algebraMap _ kr.R o' =
      u * (v - algebraMap _ kr.R o') + algebraMap _ kr.R o' * (u - algebraMap _ kr.R o) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ ho') (Ideal.mul_mem_left _ _ ho)

def kisinRingAsCompleteLocal : LocalLiftingRing.CompleteNoetherianLocalAlgebra E where
  R := kr.R
  alg := ((algebraMap (IntegerSubring₂ E) kr.R).comp (integersComparisonHom₂ E)).toAlgebra
  complete := inferInstance
  lam o ho := by
    intro hu
    obtain ⟨w, hw⟩ := (kr.loc.map_nonunit (integersComparisonHom₂ E o) hu).exists_right_inv
    have h1 : ‖(o : AutomorphyLiftingStatement.Ql p)‖ * ‖(w : PadicAlgCl p)‖ = 1 := by
      rw [← norm_mul, show (o : AutomorphyLiftingStatement.Ql p) * (w : PadicAlgCl p) = 1 from congrArg Subtype.val hw]
      exact norm_one
    have h2 : ‖(o : AutomorphyLiftingStatement.Ql p)‖ * ‖(w : PadicAlgCl p)‖ < 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) w.2.2).trans_lt ho
    exact h2.ne h1
  res a := (adjoin_const kr a).elim fun o ho => ⟨ofI o, ho⟩

end

theorem kisinRing_artLift {𝒦 : PField p} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p} {k : DworkFamily.St.Fld}
    {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p} {h : LocalLiftingRing.HodgeTateWeightFamily p} (hA : ArtinGalois.Loc.IsPadicPlace p k P)
    (hj : PadicHodge.Ind j P) (hH : PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup)
    (dict : ∀ σ : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
      (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 m (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))))
    (fd : FiniteDimensional ℚ_[p] E) (L : LocalLiftingRing.Large E k P) (kr : KisinCrystallineLiftingRing 𝒦 n m E) : HasArtinianLifting kr := by
  obtain ⟨R, ρ, I, c⟩ := ArtinGaloisProofs.KisinCrystallineQuotient.exists_ring (n := n + 1) E k P h hA fd L
  have t : LocalLiftingRing.At p k P := ⟨hA.1, hA.2.1, hA.2.2⟩
  let ρb : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.kl p) := fun _ => 1
  let e : 𝒦.fixingSubgroup → CharactersWithLocalConditions.G := fun s => PadicHodge.res j s.1
  obtain ⟨resInj, resCont, -⟩ := (PadicHodge.trans p).inj j
  have einj : Function.Injective e := fun a b hab => Subtype.ext (resInj hab)
  have emem : ∀ s, e s ∈ AutomorphyLiftingStatement.loc k P := fun s => by
    exact (hH.ge s.2 :)
  have esurj : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∃ s, e s = g := fun g hg => by
    have : g ∈ (PadicHodge.res j).range := by rw [(PadicHodge.trans p).range P j hj]; exact hg.1
    obtain ⟨γ, rfl⟩ := this
    exact ⟨⟨γ, hH ▸ (hg : γ ∈ PadicHodge.localGaloisComap j k P)⟩, rfl⟩
  have e_map_mul : ∀ a b, e (a * b) = e a * e b := fun a b => map_mul (PadicHodge.res j) a.1 b.1
  have uρ : ∀ s, IsUnit (kr.ρ s) := fun s => by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (residue kr.R), RingHom.map_det]
    have : (residue kr.R).mapMatrix (kr.ρ s) = 1 := by
      ext i l
      have h' := (residue_eq_zero_iff _).2 (entry_sub kr s i l)
      rw [map_sub, sub_eq_zero] at h'
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, h', Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [this, Matrix.det_one]
    exact isUnit_one
  let A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E := kisinRingAsCompleteLocal kr
  letI : Algebra (LocalLiftingRing.OE E) kr.R := A.alg
  let σ : AutomorphyLiftingStatement.Rep (n + 1) kr.R := Function.extend e (fun s => (uρ s).unit) 1
  have σe : ∀ s, (σ (e s)).val = kr.ρ s := fun s => by
    change (Function.extend e (fun s => (uρ s).unit) 1 (e s)).val = _
    rw [einj.extend_apply]
    rfl
  have one_e : e 1 = 1 := map_one (PadicHodge.res j)
  have one_ρ : kr.ρ 1 = 1 := by
    have := kr.lift.mul 1 1
    rw [mul_one] at this
    exact (uρ 1).mul_left_cancel (this.symm.trans (mul_one _).symm)
  have lift : LocalLiftingRing.IsLift E (AutomorphyLiftingStatement.loc k P) ρb (maximalIdeal kr.R) σ := by
    refine ⟨fun a ha b hb => ?_, fun N => ?_, fun g hg a b => ?_⟩
    · obtain ⟨s, rfl⟩ := esurj a ha
      obtain ⟨s', rfl⟩ := esurj b hb
      refine Units.ext ?_
      rw [← e_map_mul, Units.val_mul, σe, σe, σe]
      exact kr.lift.mul s s'
    · obtain ⟨M, -, -, hc⟩ := kr.lift.cont
      have hind : Topology.IsInducing e :=
        ((resCont.isClosedEmbedding resInj).isInducing).comp Topology.IsInducing.subtypeVal
      have h1 := hc N 1
      rw [Filter.eventually_iff, hind.nhds_eq_comap, Filter.mem_comap] at h1
      obtain ⟨U, hU, hsub⟩ := h1
      refine ⟨U, one_e ▸ hU, fun g hgU hg a b => ?_⟩
      obtain ⟨s, rfl⟩ := esurj g hg
      have h2 := hsub hgU
      rw [Set.mem_ofPred_eq] at h2
      rw [σe, ← one_ρ]
      refine Submodule.smul_induction_on (p := fun x => x a b ∈ maximalIdeal kr.R ^ N) h2 ?_ ?_
      · intro r hr x _
        rw [Matrix.smul_apply, smul_eq_mul]
        refine Ideal.mul_mem_right _ _ ?_
        simpa [IsLocalRing.ringJacobson_eq_maximalIdeal] using hr
      · intro x y hx hy
        rw [Matrix.add_apply]
        exact add_mem hx hy
    · obtain ⟨s, rfl⟩ := esurj g hg
      refine ⟨(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (LocalLiftingRing.OE E)) a b, ?_, ?_⟩
      · have := entry_sub kr s a b
        rw [σe]
        rw [Matrix.one_apply] at this ⊢
        split_ifs at this ⊢ <;> simp only [map_one, map_zero] <;> exact this
      · simp only [ρb, Units.val_one, Matrix.one_apply]
        split_ifs <;> simp
  obtain ⟨u₀, hu, -⟩ := c.univ.2 A σ lift
  let u : R.R →+* kr.R := u₀.toRingHom
  have hue : ∀ s a b, u ((ρ (e s)).val a b) = kr.ρ s a b := fun s a b => by
    have := congrArg (fun M : GL (Fin (n + 1)) kr.R => M.val a b) (hu (e s) (emem s))
    rw [← σe s]
    exact this
  have ucomm : ∀ o : LocalLiftingRing.OE E, u (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (IntegerSubring₂ E) kr.R (integersComparisonHom₂ E o) :=
    fun o => u₀.commutes o
  have hrange : ∀ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c | ∃ s a b, c = kr.ρ s a b}, ∃ r, u r = q := fun q hq => by
    induction hq using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨s, a, b, rfl⟩ := hz; exact ⟨_, hue s a b⟩
    | algebraMap o => exact ⟨algebraMap _ R.R (ofI o), ucomm _⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, rfl⟩ := hx; obtain ⟨r', rfl⟩ := hy; exact ⟨r + r', map_add u r r'⟩
    | mul x y _ _ hx hy =>
      obtain ⟨r, rfl⟩ := hx; obtain ⟨r', rfl⟩ := hy; exact ⟨r * r', map_mul u r r'⟩
  have hmap : (maximalIdeal R.R).map u = maximalIdeal kr.R := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => LocalLiftingRing.A.map_max u₀ hx) ?_
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal kr.R)
      (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) fun a ha => ?_
    obtain ⟨q, hq, hr⟩ := kr.gen a 2
    obtain ⟨r, rfl⟩ := hrange q hq
    have hr1 : u r ∈ maximalIdeal kr.R := by
      have := sub_mem ha (Ideal.pow_le_self two_ne_zero hr)
      simpa using this
    have hr2 : r ∈ maximalIdeal R.R := fun hu' => hr1 (hu'.map u)
    refine Submodule.mem_sup.2 ⟨u r, Ideal.mem_map_of_mem _ hr2, a - u r, ?_, add_sub_cancel _ _⟩
    rwa [smul_eq_mul, ← pow_two]
  have usurj : Function.Surjective u := by
    have : IsPrecomplete (maximalIdeal R.R) R.R := R.complete.toIsPrecomplete
    have : IsHausdorff ((maximalIdeal R.R).map u) kr.R := by
      rw [hmap]; infer_instance
    refine surjective_of_mk_map_comp_surjective (I := maximalIdeal R.R) u fun a => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨o, ho⟩ := adjoin_const kr a
    refine ⟨algebraMap _ R.R (ofI o), ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, hmap]
    have e1 : u (algebraMap _ R.R (ofI o)) = algebraMap (IntegerSubring₂ E) kr.R o := ucomm _
    rw [e1, ← neg_sub]
    exact neg_mem ho
  let J : Ideal R.R := RingHom.ker u
  have q : LocalLiftingRing.IsQuot (AutomorphyLiftingStatement.loc k P) R ρ (PadicHodge.D.S k k P h) J := by
    refine ⟨?_, fun r hr => ?_, fun x τ hx => ?_⟩
    · have := kr.reduced
      exact isReduced_of_injective (RingHom.kerLift u) (RingHom.kerLift_injective _)
    · have h0 : u ((p : R.R) * r) = 0 := hr
      rw [map_mul, map_natCast] at h0
      exact kr.flat _ h0
    have hxe : ∀ s a b, x ((ρ (e s)).val a b) = (AutomorphyLiftingStatement.gen τ (e s)).val a b := fun s a b =>
      congrArg (fun M : GL (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p) => M.val a b) (hx (e s) (emem s))
    constructor
    · intro hle
      let f₀ : kr.R →+* AutomorphyLiftingStatement.Ql p :=
        RingHom.liftOfSurjective u usurj ⟨(x : R.R →+* AutomorphyLiftingStatement.Ql p), hle⟩
      have hf : ∀ r, f₀ (u r) = x r := fun r =>
        RingHom.liftOfRightInverse_comp_apply u _ _ ⟨(x : R.R →+* AutomorphyLiftingStatement.Ql p), hle⟩ r
      let f : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p := ⟨f₀, fun o => by
        change f₀ (algebraMap (IntegerSubring₂ E) kr.R o) = _
        rw [← integersComparisonHom₂_ofI o, ← ucomm, hf]
        exact x.commutes _⟩
      have ev : ∀ g ∈ 𝒦.fixingSubgroup,
          toL (fun s => (kr.ρ s).map f) g = DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen τ) g := fun g hg => by
        have em : (kr.ρ ⟨g, hg⟩).map f = (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen τ) g).val := by
          ext a b
          show f₀ _ = _
          rw [← hue, hf]
          exact hxe ⟨g, hg⟩ a b
        have hu' : IsUnit ((kr.ρ ⟨g, hg⟩).map f).det := by
          rw [em]; exact Matrix.isUnits_det_units _
        rw [toL, dif_pos hg, dif_pos hu']
        exact Units.ext em
      have cr : IsCrys 𝒦 m (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen τ)) := isCrys_congr ev (kr.crys f)
      have hrep : AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) τ := PadicHodge.isRep_of hj (by rw [hH]; exact cr.1.1)
      exact (dict τ hrep).2 cr
    · intro hS r hr
      have cr : IsCrys 𝒦 m (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen τ)) := (dict τ hS.2.1.2.2.2).1 hS
      have rep := cr.1.1
      have lq : IsLiftQ (fun s : 𝒦.fixingSubgroup => (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen τ) s.1).val) :=
        ⟨fun a b => by
          show (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen τ) (a.1 * b.1)).val = _
          rw [rep.2.1 a.1 a.2 b.1 b.2, Units.val_mul],
          rep.2.2.domRestrict, fun s a b => by
          show ‖((AutomorphyLiftingStatement.gen τ (e s)).val - 1) a b‖ < 1
          have hm : (ρ (e s)).val a b - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R) a b ∈ maximalIdeal R.R := by
            intro hu'
            apply entry_sub kr s a b
            convert hu'.map u using 1
            rw [map_sub, hue, Matrix.one_apply, Matrix.one_apply]
            split_ifs <;> simp <;> rfl
          have := LocalLiftingRing.pt_lt x hm
          rw [map_sub, hxe, Matrix.one_apply] at this
          rw [Matrix.sub_apply, Matrix.one_apply]
          split_ifs at this ⊢ <;> simpa using this⟩
      obtain ⟨f, hf⟩ := kr.ofRep _ cr lq
      let y : R.R →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p := ⟨f.toRingHom.comp u, fun o => by
        change f (u (algebraMap _ R.R o)) = _
        rw [ucomm, f.commutes]
        rfl⟩
      have exy : x = y := pts_ext fd c.univ x y fun g hg a b => by
        obtain ⟨s, rfl⟩ := esurj g hg
        change _ = f (u _)
        rw [hxe, hue]
        exact (congrArg (fun M => M a b) (hf s)).symm
      rw [RingHom.mem_ker, exy]
      change f (u r) = 0
      rw [show u r = 0 from hr, map_zero]
  have qIS := (PerfectRingCohomology.CrystallineLiftingDimension.cl' (n := n + 1) p k k P E ρb R ρ h t fd L c.univ le_rfl t.1).1
  have eJ : J = BreuilKisin.CrystallineQuotientIdeal R ρ k k P h := le_antisymm (PerfectRingCohomology.CrystallineLiftingDimension.quot_le fd c.univ qIS q fun _ x => x)
    (PerfectRingCohomology.CrystallineLiftingDimension.quot_le fd c.univ q qIS fun _ x => x)
  intro B C _ _ _ _ _ _ _ _ _ _ φ hφ f hf
  obtain ⟨f₁, h1, h2, h3⟩ := exists_artinian_lift_ringHom t fd L c.univ φ hφ (f.comp u)
    (fun o => by
      change f (u _) = _
      rw [ucomm, hf]
      rfl)
    (fun r hr => by
      have : u r = 0 := eJ.ge hr
      change f (u r) = 0
      rw [this, map_zero])
  have hk : RingHom.ker u ≤ RingHom.ker f₁ := eJ.le.trans h3
  let f' : kr.R →+* B := RingHom.liftOfSurjective u usurj ⟨f₁, hk⟩
  have hf' : ∀ r, f' (u r) = f₁ r := fun r =>
    RingHom.liftOfRightInverse_comp_apply u _ _ ⟨f₁, hk⟩ r
  refine ⟨f', fun a => ?_, RingHom.ext fun a => ?_⟩
  · rw [← integersComparisonHom₂_ofI a, ← ucomm, hf', h1]
    rfl
  · obtain ⟨r, rfl⟩ := usurj a
    change φ (f' (u r)) = _
    rw [hf']
    exact RingHom.congr_fun h2 r

end ArtinAllFieldsProofs.ArtinianPointLifting
