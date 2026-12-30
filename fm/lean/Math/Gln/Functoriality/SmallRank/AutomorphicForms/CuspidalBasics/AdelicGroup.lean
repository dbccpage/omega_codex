import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.GroupIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
def adelicDetHom : GA K ι →* IdeleGroup₃ K := MonoidHom.mk' adelicDet fun _ _ =>
  Prod.ext (Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)) (map_mul _ _ _)
theorem adelicDet_mul (a b : GA K ι) : adelicDet (a * b) = adelicDet a * adelicDet b := adelicDetHom.map_mul a b
theorem adelicDet_one : adelicDet (1 : GA K ι) = 1 := adelicDetHom.map_one
theorem adelicDet_inv (a : GA K ι) : adelicDet a⁻¹ = (adelicDet a)⁻¹ := adelicDetHom.map_inv a
theorem det_cont {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (GeneralLinearGroup.det : GL ι A → Aˣ) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, by
    simp only [← map_inv]; exact Units.continuous_coe_inv.matrix_det⟩
theorem scalar_cont {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (GeneralLinearGroup.scalar ι : Aˣ → GL ι A) :=
  Continuous.units_map _ ((continuous_pi fun _ => continuous_id).matrix_diagonal)
theorem continuous_adelicDet : Continuous (adelicDet : GA K ι → IdeleGroup₃ K) :=
  ((continuous_pi fun w => det_cont.comp ((continuous_apply w).comp continuous_fst.fst)).prodMk
    (continuous_pi fun w => det_cont.comp ((continuous_apply w).comp continuous_fst.snd))).prodMk
    (det_cont.comp continuous_snd)
def scH : IdeleGroup₃ K →* GA K ι := MonoidHom.mk' scA fun _ _ =>
  Prod.ext (Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)) (map_mul _ _ _)
theorem adelicScalar_mul (a b : IdeleGroup₃ K) : (scA (a * b) : GA K ι) = scA a * scA b := scH.map_mul a b
theorem adelicScalar_one : (scA 1 : GA K ι) = 1 := scH.map_one
theorem adelicScalar_inv (a : IdeleGroup₃ K) : (scA a⁻¹ : GA K ι) = (scA a)⁻¹ := scH.map_inv a
theorem continuous_adelicScalar : Continuous (scA : IdeleGroup₃ K → GA K ι) :=
  ((continuous_pi fun w => scalar_cont.comp ((continuous_apply w).comp continuous_fst.fst)).prodMk
    (continuous_pi fun w => scalar_cont.comp ((continuous_apply w).comp continuous_fst.snd))).prodMk
    (scalar_cont.comp continuous_snd)
theorem scalar_comm {A : Type} [CommRing A] (z : Aˣ) (g : GL ι A) :
    GeneralLinearGroup.scalar ι z * g = g * GeneralLinearGroup.scalar ι z :=
  Units.ext (Matrix.scalar_commute z.val (fun _ => Commute.all _ _) g.val)
theorem adelicScalar_comm (z : IdeleGroup₃ K) (g : GA K ι) : scA z * g = g * scA z :=
  Prod.ext (Prod.ext (funext fun _ => scalar_comm _ _) (funext fun _ => scalar_comm _ _)) (scalar_comm _ _)
theorem det_scalar' {A : Type} [CommRing A] (z : Aˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar ι z) = z ^ Fintype.card ι :=
  Units.ext (by simp [GeneralLinearGroup.scalar])
theorem adelicDet_adelicScalar (z : IdeleGroup₃ K) : adelicDet (scA z : GA K ι) = z ^ Fintype.card ι :=
  Prod.ext (Prod.ext (funext fun _ => det_scalar' _) (funext fun _ => det_scalar' _)) (det_scalar' _)
theorem det_map' {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : GL ι A) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f g) = Units.map f.toMonoidHom (GeneralLinearGroup.det g) :=
  Units.ext (f.map_det g.val).symm
theorem adelicDet_rational (γ : GL ι K) : adelicDet (rationalToAdelicGL₄ K ι γ) = principalIdele₂ K (GeneralLinearGroup.det γ) :=
  Prod.ext (Prod.ext (funext fun _ => det_map' _ _) (funext fun _ => det_map' _ _)) (det_map' _ _)
theorem scalar_map' {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Aˣ) :
    GeneralLinearGroup.scalar ι (Units.map f.toMonoidHom z) =
      GeneralLinearGroup.map f (GeneralLinearGroup.scalar ι z) :=
  Units.ext (by simp [GeneralLinearGroup.scalar, GeneralLinearGroup.map])
theorem adelicScalar_principalIdele (a : Kˣ) : scA (principalIdele₂ K a) = rationalToAdelicGL₄ K ι (GeneralLinearGroup.scalar ι a) :=
  Prod.ext (Prod.ext (funext fun w => scalar_map' (reE w) a) (funext fun w => scalar_map' (coE w) a))
    (scalar_map' (algebraMap K (FiniteAdeles₄ K)) a)
theorem idelicNorm_pow (x : IdeleGroup₃ K) (n : ℕ) : abI (x ^ n) = abI x ^ n := by
  induction n with
  | zero => simp [ideleNorm_one₂]
  | succ n ih => rw [pow_succ, ideleNorm_mul₃, ih, pow_succ]
theorem mem_normOneSubgroup {g : GA K ι} : g ∈ G1 K ι ↔ abI (adelicDet g) = 1 := by
  let S : Subgroup (GA K ι) :=
    { carrier := {g | abI (adelicDet g) = 1}
      mul_mem' := fun {a b} ha hb => by
        change abI _ = 1
        rw [adelicDet_mul, ideleNorm_mul₃, ha, hb, mul_one]
      one_mem' := by change abI _ = 1; rw [adelicDet_one, ideleNorm_one₂]
      inv_mem' := fun {a} ha => by change abI _ = 1; rw [adelicDet_inv, ideleNorm_inv, ha, inv_one] }
  exact SetLike.ext_iff.1 S.closure_eq g
theorem abDet_cont : Continuous fun g : GA K ι => abI (adelicDet g) := continuous_ideleNorm₃.comp continuous_adelicDet
theorem isClosed_normOneSubgroup : IsClosed (G1 K ι : Set (GA K ι)) := by
  convert isClosed_eq (abDet_cont (K := K) (ι := ι)) continuous_const (g := fun _ => 1) using 1
  ext g; exact mem_normOneSubgroup
instance g1Borel : BorelSpace (G1 K ι) := ⟨rfl⟩
instance locallyCompactSpace_adelic_group : LocallyCompactSpace (GA K ι) := inferInstance
instance secondCountable_adelic_group : SecondCountableTopology (GA K ι) := inferInstance
instance t2Space_adelic_group : T2Space (GA K ι) := inferInstance
instance locallyCompactSpace_ideles : LocallyCompactSpace (IdeleGroup₃ K) := inferInstance
instance secondCountable_units₂ {A : Type} [Monoid A] [TopologicalSpace A] [SecondCountableTopology A] :
    SecondCountableTopology Aˣ :=
  haveI : SecondCountableTopology Aᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology
instance secondCountable_ideles : SecondCountableTopology (IdeleGroup₃ K) := inferInstance
instance locallyCompactSpace_normOne_adelic_group : LocallyCompactSpace (G1 K ι) := SymplecticTransfer.locallyCompactSpace_closed_subgroup isClosed_normOneSubgroup
theorem rat_mem (γ : GL ι K) : rationalToAdelicGL₄ K ι γ ∈ G1 K ι := mem_normOneSubgroup.2 (by rw [adelicDet_rational, ideleNorm_principal_eq_one])
theorem mem_Γ1 {g : G1 K ι} : g ∈ Γ1 K ι ↔ ∃ γ, rationalToAdelicGL₄ K ι γ = g.1 := Iff.rfl
theorem glCount : Countable (GL ι K) :=
  haveI : Countable (Matrix ι ι K) := inferInstanceAs (Countable (_ → _ → K))
  Units.val_injective.countable
instance glCountRing {R : Type} [CommRing R] [Countable R] : Countable (GL ι R) :=
  haveI : Countable (Matrix ι ι R) := inferInstanceAs (Countable (_ → _ → R))
  Units.val_injective.countable
instance Γ1count : Countable (Γ1 K ι) :=
  haveI : Countable (rationalToAdelicGL₄ K ι).range := (Set.countable_range _).to_subtype
  SymplecticTransfer.countSubOf _ _
theorem rat_finite {C : Set (GA K ι)} (hC : IsCompact C) : {γ : GL ι K | rationalToAdelicGL₄ K ι γ ∈ C}.Finite := by
  have h (i j) := K_discrete (hC.image (f := fun g : GA K ι =>
      ((fun w => (g.1.1 w).val i j, fun w => (g.1.2 w).val i j), g.2.val i j))
      (((continuous_pi fun w => (SymplecticTransfer.gl_entry_cont i j).comp ((continuous_apply w).comp continuous_fst.fst)).prodMk
        (continuous_pi fun w => (SymplecticTransfer.gl_entry_cont i j).comp ((continuous_apply w).comp continuous_fst.snd))).prodMk
        ((SymplecticTransfer.gl_entry_cont i j).comp continuous_snd)))
  refine Set.Finite.of_finite_image (f := fun γ : GL ι K => γ.val) ?_ Units.val_injective.injOn
  refine (Set.Finite.pi' fun i => Set.Finite.pi' fun j => h i j).subset ?_
  rintro _ ⟨γ, hγ, rfl⟩ i j
  exact ⟨_, hγ, rfl⟩
instance Γ1disc : DiscreteTopology (Γ1 K ι) := SymplecticTransfer.disc_of_inter fun C hC =>
  Set.Finite.of_finite_image (f := Subtype.val)
    (((rat_finite (hC.image continuous_subtype_val)).image (rationalToAdelicGL₄ K ι)).subset (by
      rintro _ ⟨x, ⟨h, γ, e⟩, rfl⟩; exact ⟨γ, ⟨x, h, e.symm⟩, e⟩)) Subtype.val_injective.injOn
theorem mem_adelicUnipotentRadical {wt : ι → ℤ} {g : GA K ι} : g ∈ adelicUnipotentRadical K ι wt ↔
    (∀ w, SymplecticTransfer.Rad wt (g.1.1 w).val) ∧ (∀ w, SymplecticTransfer.Rad wt (g.1.2 w).val) ∧ SymplecticTransfer.Rad wt g.2.val := by
  let S : Subgroup (GA K ι) := ((Subgroup.pi Set.univ fun _ => SymplecticTransfer.unipotentRadicalGL wt ℝ).prod
    (Subgroup.pi Set.univ fun _ => SymplecticTransfer.unipotentRadicalGL wt ℂ)).prod (SymplecticTransfer.unipotentRadicalGL wt (FiniteAdeles₄ K))
  have e : ∀ g, g ∈ S ↔ (∀ w, SymplecticTransfer.Rad wt (g.1.1 w).val) ∧ (∀ w, SymplecticTransfer.Rad wt (g.1.2 w).val) ∧
      SymplecticTransfer.Rad wt g.2.val := fun g => by
    simp [S, Subgroup.mem_prod, Subgroup.mem_pi, SymplecticTransfer.mem_unipotentRadicalGL, and_assoc]
  rw [← e, adelicUnipotentRadical, ← S.closure_eq]
  exact SetLike.ext_iff.1 (congrArg _ (Set.ext fun g => (e g).symm)) g
theorem adelicDet_eq_one_of_mem_unipotentRadical {wt : ι → ℤ} {g : GA K ι} (h : g ∈ adelicUnipotentRadical K ι wt) : adelicDet g = 1 := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicUnipotentRadical.1 h
  exact Prod.ext (Prod.ext (funext fun w => Units.ext (h1 w).det) (funext fun w => Units.ext (h2 w).det))
    (Units.ext h3.det)
theorem abDet_a (t : ℝ) : abI (adelicDet (scA (aI t) : GA K ι)) = Real.exp (Fintype.card ι * dK K * t) := by
  rw [adelicDet_adelicScalar, ← aI_nat_mul_eq_pow, ideleNorm_archimedeanScalar]; congr 1; ring
def tG (g : GA K ι) : ℝ := Real.log (abI (adelicDet g)) / (Fintype.card ι * dK K)
theorem continuous_logNormDet : Continuous (tG : GA K ι → ℝ) := (abDet_cont.log fun _ => (ideleNorm_pos₂ _).ne').div_const _
theorem logNormDet_mul (a b : GA K ι) : tG (a * b) = tG a + tG b := by
  rw [tG, adelicDet_mul, ideleNorm_mul₃, Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne', add_div]; rfl
theorem tG_eq_zero_of_mem_G1 (g : G1 K ι) : tG g.1 = 0 := by rw [tG, mem_normOneSubgroup.1 g.2]; simp
theorem exp_logNormDet (g : GA K ι) : Real.exp (Fintype.card ι * dK K * tG g) = abI (adelicDet g) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [show g = 1 from Subsingleton.elim _ _, adelicDet_one, ideleNorm_one₂]; simp
  · have := (dK_pos (K := K)).ne'
    rw [tG, mul_div_cancel₀ _ (by positivity), Real.exp_log (ideleNorm_pos₂ _)]
theorem tG_scA_aI [Nonempty ι] (t : ℝ) : tG (scA (aI t) : GA K ι) = t := by
  have := (dK_pos (K := K)).ne'
  rw [tG, abDet_a, Real.log_exp, mul_div_cancel_left₀ _ (by positivity)]
def pj (g : GA K ι) : G1 K ι := ⟨scA (aI (-tG g)) * g, mem_normOneSubgroup.2 (by
  rw [adelicDet_mul, ideleNorm_mul₃, abDet_a, ← exp_logNormDet, ← Real.exp_add]; simp)⟩
theorem adelicScalar_mul_normOneProj (g : GA K ι) : scA (aI (tG g)) * (pj g).1 = g := by
  rw [pj, ← mul_assoc, ← adelicScalar_mul, ← archimedeanScalarIdele_add, add_neg_cancel, archimedeanScalarIdele_zero, adelicScalar_one, one_mul]
theorem continuous_normOneProj : Continuous (pj : GA K ι → G1 K ι) :=
  ((continuous_adelicScalar.comp (continuous_archimedeanScalarIdele.comp continuous_logNormDet.neg)).mul continuous_id).subtype_mk _
theorem normOneProj_coe (g : G1 K ι) : pj g.1 = g := Subtype.ext (by simp [pj, tG_eq_zero_of_mem_G1, archimedeanScalarIdele_zero, adelicScalar_one])
theorem normOneProj_mul (a b : GA K ι) : pj (a * b) = pj a * pj b := Subtype.ext (by
  change scA _ * (a * b) = scA _ * a * (scA _ * b)
  rw [logNormDet_mul, neg_add, archimedeanScalarIdele_add, adelicScalar_mul, mul_assoc, mul_assoc, ← mul_assoc a, ← adelicScalar_comm, mul_assoc])
variable [LinearOrder ι] {V : Submodule ℂ (GA K ι → ℂ)}
theorem Cen.eq {s} (h : Cen V s) {φ} (hφ : φ ∈ V) (g) : φ g = Complex.exp (s * tG g) * φ (pj g).1 := by
  rw [← h φ hφ, adelicScalar_mul_normOneProj]
section tr
variable {L : Type} [Field L] [NumberField L] {κ : Type} [Fintype κ] [DecidableEq κ] [LinearOrder κ]
theorem isCusp_iso (E : GA L κ ≃ₜ* GA K ι) (h1 : ∀ g, g ∈ G1 L κ ↔ E g ∈ G1 K ι)
    (hΓ : ∀ g, g ∈ (rationalToAdelicGL₄ L κ).range ↔ E g ∈ (rationalToAdelicGL₄ K ι).range)
    (hN : ∀ c : κ, (∃ b, c < b) → ∃ c' : ι, (∃ b, c' < b) ∧ ∀ u,
      u ∈ (adelicUnipotentRadical L κ fun a => if a ≤ c then 1 else 0) ↔ E u ∈ adelicUnipotentRadical K ι fun a => if a ≤ c' then 1 else 0)
    (hN' : ∀ c' : ι, (∃ b, c' < b) → ∃ c : κ, (∃ b, c < b) ∧ ∀ u,
      u ∈ (adelicUnipotentRadical L κ fun a => if a ≤ c then 1 else 0) ↔ E u ∈ adelicUnipotentRadical K ι fun a => if a ≤ c' then 1 else 0)
    (ε : ℝ) (hA : ∀ t, E (scA (aI t)) = scA (aI (ε * t))) (h : IsCusp V) :
    IsCusp (V.map (LinearMap.funLeft ℂ ℂ E)) := by
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, h⟩ := h
  let e := restrictContinuousMulEquiv E h1
  refine ⟨⟨s * ε, ?_⟩, μ.map e.symm, e.symm '' D, e.symm.isHaarMeasure_map μ,
    fd_iso e.symm (fun x => ?_) hD, ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩ t g
    simp only [LinearMap.funLeft_apply, map_mul, hA, hs φ hφ]
    push_cast; rw [mul_assoc]
  · exact ((hΓ (e.symm x).1).trans (by rw [show E (e.symm x).1 = x.1 from E.apply_symm_apply _]; rfl)).symm
  have := cusp_iso (Γ := Γ1 K ι) (Γ' := Γ1 L κ) (𝒩' := 𝒩 L κ) e (fun x => hΓ x.1) (by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c', a, b⟩ := hN c hc
    exact ⟨_, ⟨c', a, rfl⟩, fun u => b u.1⟩) (by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c', a, b⟩ := hN' c hc
    exact ⟨_, ⟨c', a, rfl⟩, fun u => b u.1⟩) h
  rw [← Submodule.map_comp] at this ⊢
  exact this
end tr
theorem isCusp_mul (c : IdeleGroup₃ K → ℂ) (hc : Continuous c) (hm : ∀ x y, c (x * y) = c x * c y)
    (hn : ∀ x, abI x = 1 → ‖c x‖ = 1) (hr : ∀ a, c (principalIdele₂ K a) = 1) {s' : ℂ}
    (hA : ∀ t : ℝ, c (aI t) = Complex.exp (s' * t)) {s} (hs : Cen V s) (h : IsCusp V) :
    IsCusp (V.map (mulFn fun g => c (adelicDet g))) ∧
      Cen (V.map (mulFn fun g => c (adelicDet g))) (s + Fintype.card ι * s') := by
  obtain ⟨-, μ, D, hμ, hD, h⟩ := h
  have hC : Cen (V.map (mulFn fun g => c (adelicDet g))) (s + Fintype.card ι * s') := by
    rintro _ ⟨φ, hφ, rfl⟩ t g
    change c _ * φ _ = _ * (c _ * φ _)
    rw [hs φ hφ, adelicDet_mul, hm, adelicDet_adelicScalar, ← aI_nat_mul_eq_pow, hA, add_mul, Complex.exp_add]
    push_cast; ring_nf
  refine ⟨⟨⟨_, hC⟩, μ, D, hμ, hD, ?_⟩, hC⟩
  have := cusp_mul (c := fun g : G1 K ι => c (adelicDet g.1)) (hc.comp (continuous_adelicDet.comp continuous_subtype_val))
    (fun x y => by rw [Subgroup.coe_mul, adelicDet_mul, hm]) (fun x => hn _ (mem_normOneSubgroup.1 x.2))
    (by rintro x ⟨γ, e⟩; rw [show x.1 = rationalToAdelicGL₄ K ι γ from e.symm, adelicDet_rational, hr]) (by
      rintro _ ⟨b, -, rfl⟩ u hu
      rw [adelicDet_eq_one_of_mem_unipotentRadical (g := u.1) hu, ← map_one (principalIdele₂ K), hr]) (mulFn _) (fun _ _ => rfl) h
  rw [← Submodule.map_comp] at this ⊢
  exact this
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology WithZero
open scoped WithZeroTopology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
theorem strongApproximation_finiteAdeles : DenseRange (algebraMap K (FiniteAdeles₄ K)) := fun x => by
  classical
  choose q h1 h2 using fun p : Finset (Pl K) × ℕ =>
    SymplecticTransfer.IteratedFiniteDifferences.strong_approx (fun v => ev v x) (ev_int x) p.1 (ε := 1 / ((p.2 : ℝ) + 1)) Nat.one_div_pos_of_nat
  have t : Tendsto (fun p => x - algebraMap K _ (q p)) atTop (𝓝 0) :=
    isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun p v => by
      rw [map_sub]
      by_cases h : v ∈ p.1
      · exact (h1 p v h).trans (div_le_one_of_le₀ (by simp) (by positivity))
      · exact h2 p v h) fun y _ hy => ext_ev fun v => by
      have a := hy.continuousAt_comp (ev_cont v).continuousAt
      have b : Tendsto (ev v ∘ fun p => x - algebraMap K _ (q p)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (f := fun p : Finset (Pl K) × ℕ => p.2) (by rw [← prod_atTop_atTop_eq]; exact tendsto_snd))
        filter_upwards [eventually_ge_atTop (({v}, 0) : Finset (Pl K) × ℕ)] with p hp
        rw [Function.comp, map_sub]
        exact h1 p v (hp.1 (Finset.mem_singleton_self v))
      rw [map_zero]
      exact eq_of_nhds_neBot (a.clusterPt.mono b)
  refine mem_closure_of_tendsto (f := fun p => algebraMap K _ (q p)) (b := atTop) ?_ (.of_forall fun p => ⟨_, rfl⟩)
  simpa using t.const_sub x
theorem dense_inf : DenseRange fun a : K => ((fun w => reE w a, fun w => coE w a) : (RP K → ℝ) × (CP K → ℂ)) := by
  let b := mixedEmbedding.latticeBasis K
  have := b.equivFun.symm.surjective.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
    b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  refine this.mono ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨∑ i, (q i : K) * integralBasis K i, ?_⟩
  change mixedEmbedding K _ = _
  simp only [Function.comp, Module.Basis.equivFun_symm_apply, map_sum, map_mul, b,
    mixedEmbedding.latticeBasis_apply, Pi.map_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext <;> simp
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem gl_emb {𝕜 : Type} [RCLike 𝕜] : IsEmbedding (Units.val : GL ι 𝕜 → Matrix ι ι 𝕜) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det A).1 hA
    exact e ▸ NormedRing.inverse_continuousAt u)).continuousWithinAt) fun u => (coe_units_inv u).symm
theorem dense_GL : DenseRange fun γ : GL ι K => (rationalToAdelicGL₄ K ι γ).1 := fun g => by
  classical
  have d := DenseRange.piMap fun _ : ι => DenseRange.piMap fun _ : ι => dense_inf (K := K)
  obtain ⟨M, hM⟩ := mem_closure_iff_seq_limit.1 (d fun i j => (fun w => (g.1 w).val i j, fun w => (g.2 w).val i j))
  choose N hN using hM.1
  let γ : ℕ → GL ι K := fun k => if h : (of (N k)).det = 0 then 1 else GeneralLinearGroup.mkOfDetNeZero _ h
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] (f : K →+* 𝕜) (x : GL ι 𝕜),
      (∀ i j, Tendsto (fun k => f (N k i j)) atTop (𝓝 (x.val i j))) →
      Tendsto (fun k => GeneralLinearGroup.map f (γ k)) atTop (𝓝 x) := fun f x h => by
    have t : Tendsto (fun k => (of (N k)).map f) atTop (𝓝 x.val) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j
    rw [gl_emb.tendsto_nhds_iff]
    refine t.congr' ?_
    filter_upwards [((continuous_id.matrix_det.tendsto _).comp t).eventually_ne x.det_ne_zero] with k hk
    have : (of (N k)).det ≠ 0 := fun e => hk (by
      change ((of (N k)).map f).det = 0
      rw [← RingHom.mapMatrix_apply, ← f.map_det, e, map_zero])
    simp only [Function.comp, γ, dif_neg this]; rfl
  have t := fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hM.2 i) j
  simp only [← hN] at t
  refine mem_closure_of_tendsto (f := fun k => (rationalToAdelicGL₄ K ι (γ k)).1) (b := atTop) ?_ (.of_forall fun p => ⟨_, rfl⟩)
  exact (tendsto_pi_nhds.2 fun w => key (reE w) _ fun i j => tendsto_pi_nhds.1 (t i j).fst_nhds w).prodMk_nhds
    (tendsto_pi_nhds.2 fun w => key (coE w) _ fun i j => tendsto_pi_nhds.1 (t i j).snd_nhds w)
theorem hom_ext {X : Type} [Monoid X] [TopologicalSpace X] [T2Space X] {f f' : GA K ι → X}
    (m : ∀ a b, f (a * b) = f a * f b) (m' : ∀ a b, f' (a * b) = f' a * f' b) (c : Continuous f) (c' : Continuous f')
    (h1 : ∀ γ, f ((rationalToAdelicGL₄ K ι γ).1, 1) = f' ((rationalToAdelicGL₄ K ι γ).1, 1)) (h2 : ∀ h, f (1, h) = f' (1, h)) : f = f' :=
  funext fun g => by
    have : f (g.1, 1) = f' (g.1, 1) := dense_GL.induction_on g.1
      (isClosed_eq (c.comp (continuous_id.prodMk continuous_const)) (c'.comp (continuous_id.prodMk continuous_const))) h1
    rw [show g = (g.1, 1) * (1, g.2) by simp, m, m', this, h2]
theorem ring_ext {X : Type} [TopologicalSpace X] [T2Space X] {f f' : FiniteAdeles₄ K → X} (c : Continuous f)
    (c' : Continuous f') (h : ∀ a, f (algebraMap K _ a) = f' (algebraMap K _ a)) : f = f' :=
  strongApproximation_finiteAdeles.equalizer c c' (funext h)
def Over (σ : K ≃+* L) (v : Pl K) (w : Pl L) : Prop :=
  ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom σ.toRingHom a ∈ w.asIdeal
def plE (σ : K ≃+* L) : Pl L ≃ Pl K := (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)).symm
theorem over_placeTransport (σ : K ≃+* L) (w : Pl L) : Over σ (plE σ w) w := fun _ => Iff.rfl
variable {σ : K ≃+* L} {v : Pl K} {w : Pl L}
theorem Over.eq (h : Over σ v w) : v = plE σ w := HeightOneSpectrum.ext (Ideal.ext h)
theorem Over.symm (h : Over σ v w) : Over σ.symm w v := fun a => by
  rw [h]; exact iff_of_eq (congrArg (· ∈ w.asIdeal) ((RingOfIntegers.mapRingEquiv σ).apply_symm_apply a).symm)
theorem Over.val (h : Over σ v w) (e : K) : w.valuation L (σ e) = v.valuation K e := by
  obtain rfl := h.eq
  have H : ∀ r : 𝓞 K, w.valuation L (σ (algebraMap _ K r)) = (plE σ w).valuation K (algebraMap _ K r) := fun r => by
    let s := RingOfIntegers.mapRingEquiv σ
    change w.valuation L (algebraMap _ L (s r)) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    have key : ∀ n : ℕ, w.intValuation (s r) ≤ exp (-(n : ℤ)) ↔
        (plE σ w).intValuation r ≤ exp (-(n : ℤ)) := fun n => by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, ← Ideal.mem_comap, ← Ideal.map_symm,
        Ideal.map_pow, Ideal.map_symm]
      rfl
    by_cases hr : r = 0
    · simp [hr]
    have h1 := w.intValuation_if_neg (r := s r) (by simpa using hr)
    have h2 := (plE σ w).intValuation_if_neg hr
    exact le_antisymm (h2.ge.trans' ((key _).2 h2.le)) (h1.ge.trans' ((key _).1 h1.le))
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) e
  simp only [map_div₀, H]
theorem Over.residue_card_eq_of_over (h : Over σ v w) : SymplecticTransfer.qv w = SymplecticTransfer.qv v := by
  obtain rfl := h.eq
  rw [SymplecticTransfer.residueCard_eq_card_quotient₂, SymplecticTransfer.residueCard_eq_card_quotient₂]
  exact congrArg _ (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ)
    (Ideal.map_comap_eq_self_of_equiv _ _).symm).toEquiv).symm
theorem Over.norm (h : Over σ v w) (e : K) : ‖toV w (σ e)‖ = ‖toV v e‖ := by
  by_cases z : e = 0
  · simp [z]
  have a : Valued.v (toV v e) = exp (log (v.valuation K e)) := by
    rw [exp_log ((v.valuation K).ne_zero_iff.2 z)]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v e
  have b : Valued.v (toV w (σ e)) = exp (log (v.valuation K e)) := by
    rw [exp_log ((v.valuation K).ne_zero_iff.2 z), ← h.val]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
  rw [SymplecticTransfer.norm_of_val _ a, SymplecticTransfer.norm_of_val _ b, h.residue_card_eq_of_over]
theorem Over.hom (h : Over σ v w) : ∃ φ : Fv K v →+* Fv L w, Isometry φ ∧ ∀ e, φ (toV v e) = toV w (σ e) := by
  let f : WithVal (v.valuation K) →+* w.adicCompletion L :=
    ((algebraMap L _).comp σ.toRingHom).comp (WithVal.equiv _).toRingHom
  have hv : ∀ e : L, Valued.v (algebraMap L (w.adicCompletion L) e) = w.valuation L e :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f fun s hs => ?_
    rw [map_zero] at hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
    have hc : Continuous (Valued.v : WithVal (v.valuation K) → _) :=
      Valued.continuous_valuation_of_surjective (.of_comp (g := (WithVal.equiv _).symm)
        (v.valuation_surjective K))
    have := (hc.tendsto' 0 0 (map_zero _))
      (WithZeroTopology.Iio_mem_nhds_zero (γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) (by simp))
    refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 this) fun x hx => hγ ?_)
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact ((hv _).trans (h.val _)).trans_lt hx
  let φ := (UniformSpace.Completion.extensionHom f hf).comp
    (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom
  have h1 : Continuous φ := UniformSpace.Completion.continuous_extension.comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v)
  have h2 : ∀ e : K, φ (toV v e) = toV w (σ e) := fun e =>
    UniformSpace.Completion.extensionHom_coe f hf ((WithVal.equiv _).symm e)
  refine ⟨φ, AddMonoidHomClass.isometry_of_norm φ fun x => ?_, h2⟩
  exact (SymplecticTransfer.denseRange_toCompletion₃ v).induction_on x (isClosed_eq h1.norm continuous_norm) fun e => by rw [h2, h.norm]
theorem Over.equiv (h : Over σ v w) : ∃ c : Fv K v ≃+* Fv L w, Isometry c ∧ ∀ e, c (toV v e) = toV w (σ e) := by
  obtain ⟨φ, a, b⟩ := h.hom
  obtain ⟨ψ, a', b'⟩ := h.symm.hom
  exact ⟨RingEquiv.ofRingHom φ ψ (RingHom.ext fun x => (SymplecticTransfer.denseRange_toCompletion₃ w).induction_on x
      (isClosed_eq (a.continuous.comp a'.continuous) continuous_id) fun e => by simp [b, b'])
    (RingHom.ext fun x => (SymplecticTransfer.denseRange_toCompletion₃ v).induction_on x
      (isClosed_eq (a'.continuous.comp a.continuous) continuous_id) fun e => by simp [b, b']), a, b⟩
def completionTransportEquiv (σ : K ≃+* L) (w : Pl L) : Fv K (plE σ w) ≃+* Fv L w := (over_placeTransport σ w).equiv.choose
theorem norm_completionTransportEquiv (w : Pl L) (x) : ‖completionTransportEquiv σ w x‖ = ‖x‖ :=
  (over_placeTransport σ w).equiv.choose_spec.1.norm_map_of_map_zero (map_zero _) x
theorem continuous_completionTransportEquiv (w : Pl L) : Continuous (completionTransportEquiv σ w) := (over_placeTransport σ w).equiv.choose_spec.1.continuous
theorem completionTransportEquiv_toV (w : Pl L) (e) : completionTransportEquiv σ w (toV _ e) = toV w (σ e) := (over_placeTransport σ w).equiv.choose_spec.2 e
def afH (σ : K ≃+* L) : FiniteAdeles₄ K →+* FiniteAdeles₄ L where
  toFun x := FiniteAdeles₄.mk' (fun w => completionTransportEquiv σ w (ev _ x)) (((plE σ).injective.tendsto_cofinite.eventually
    (ev_int x)).mono fun w hw => (norm_completionTransportEquiv w _).trans_le hw)
  map_one' := ext_ev fun w => by simp
  map_zero' := ext_ev fun w => by simp
  map_mul' x y := ext_ev fun w => by simp
  map_add' x y := ext_ev fun w => by simp
theorem ev_finiteAdeleTransport (w) (x) : ev w (afH σ x) = completionTransportEquiv σ w (ev _ x) := rfl
theorem finiteAdeleTransport_algebraMap (a) : afH σ (algebraMap K _ a) = algebraMap L _ (σ a) := ext_ev fun w => completionTransportEquiv_toV w a
theorem continuous_finiteAdeleTransport : Continuous (afH σ) := by
  refine continuous_of_continuousAt_zero (afH σ) (ContinuousOn.continuousAt ?_ (isOpen_integralFiniteAdeles₄.mem_nhds (zero_mem _)))
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_finiteAdeles_of_components₃ ∅ (fun x w _ => (norm_completionTransportEquiv w _).trans_le (x.2 _)) fun w =>
    (continuous_completionTransportEquiv w).comp ((ev_cont _).comp continuous_subtype_val)
theorem finiteAdeleTransport_symm_apply (x) : afH σ.symm (afH σ x) = x :=
  congrFun (ring_ext (continuous_finiteAdeleTransport.comp continuous_finiteAdeleTransport) continuous_id fun a => by simp [finiteAdeleTransport_algebraMap]) x
def finiteAdeleRingEquiv (σ : K ≃+* L) : FiniteAdeles₄ K ≃+* FiniteAdeles₄ L :=
  RingEquiv.ofRingHom (afH σ) (afH σ.symm) (RingHom.ext (finiteAdeleTransport_symm_apply (σ := σ.symm))) (RingHom.ext finiteAdeleTransport_symm_apply)
theorem finiteIdelicNorm_finiteAdeleTransport (x : (FiniteAdeles₄ K)ˣ) : abF (Units.map (afH σ).toMonoidHom x) = abF x := by
  rw [abF, abF, ← finprod_comp_equiv (plE σ)]
  exact finprod_congr fun w => norm_completionTransportEquiv w _
end AutomorphicRepresentationsGL
end
end
