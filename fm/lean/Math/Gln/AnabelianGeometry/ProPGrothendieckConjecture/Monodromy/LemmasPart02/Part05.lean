import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part06

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset MvPowerSeries ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂ twistedCocycle_rel exists_cocycle_with_values₂ onePlusXMulPderiv)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor ac PreservesLinesSemilinearly od lf wg)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : Pt p h} {D : CharacterVariety.DerivationFamily p h}
theorem vecMul_J_dotProduct_eq_neg_mu {R : Type} [CommRing R] {g} (ρ w : Fin g ⊕ Fin g → R) : ρ ᵥ* Matrix.J _ _ ⬝ᵥ w = -SurfaceGroupOuterActions.mu ρ w := by simp [Matrix.J, Matrix.vecMul_fromBlocks, dotProduct, SurfaceGroupOuterActions.mu, Matrix.vecMul_neg, sub_eq_add_neg, sum_add_distrib]
theorem map_comp_vecMul_J {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) {g} (ρ : Fin g ⊕ Fin g → R) : e ∘ (ρ ᵥ* Matrix.J _ _) = (e ∘ ρ) ᵥ* Matrix.J _ _ := funext fun i => by rw [Function.comp, e.map_vecMul, Matrix.map_J]
section
variable {U : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {x} (hx : x = Sum.elim U.a U.b) {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {χ : U.Q →* R}
theorem cocycle_comp_mulAut₃ {c} {ψ : U.Q →* R} (z : c ∈ ContinuousTwistedCocycles χ) {k : MulAut U.Q} (o : Continuous k) (q : ∀ y, χ (k y) = ψ y) : c ∘ k ∈ ContinuousTwistedCocycles ψ := Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ z).1.comp o, by simp [(continuous_and_cocycle_of_mem_Zc₂ z).2, q]⟩
theorem ringHom_comp_cocycle {S : Type} [CommRing S] [TopologicalSpace S] {c} (z : c ∈ ContinuousTwistedCocycles χ) (e : R →+* S) (o : Continuous e) : e ∘ c ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ) := Submodule.subset_span ⟨o.comp (continuous_and_cocycle_of_mem_Zc₂ z).1, by simp [(continuous_and_cocycle_of_mem_Zc₂ z).2]⟩
include hx
theorem mem_of_isClosed_of_generators_mem₂ (S : Subgroup U.Q) (c : IsClosed (S : Set U.Q)) (m : ∀ i, x i ∈ S) (y) : y ∈ S := SurfaceGroupOuterActions.M.mk_dense (fun N o _ => U.pro ⟨N, o⟩) U.sf S c (hx ▸ m) y
theorem cocycle_ext_generators {c c'} (z : c ∈ ContinuousTwistedCocycles χ) (z' : c' ∈ ContinuousTwistedCocycles χ) (q : c ∘ x = c' ∘ x) : c = c' := funext (mem_of_isClosed_of_generators_mem₂ hx ⟨⟨⟨{y | c y = c' y}, fun a b => by simp_all [(continuous_and_cocycle_of_mem_Zc₂ z).2, (continuous_and_cocycle_of_mem_Zc₂ z').2]⟩, (IR.twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ z).2).trans (IR.twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ z').2).symm⟩,
  fun a => by simp_all [IR.twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ z).2, IR.twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ z').2]⟩ (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ z).1 (continuous_and_cocycle_of_mem_Zc₂ z').1) (congrFun q))
theorem cocycle_symplectic_relation {c} (z : c ∈ ContinuousTwistedCocycles χ) : (χ ∘ x - 1) ᵥ* Matrix.J _ _ ⬝ᵥ c ∘ x = 0 := by rw [vecMul_J_dotProduct_eq_neg_mu, neg_eq_zero, ← IR.twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ z).2, ← U.sf.2.1, twistedCocycle_rel (continuous_and_cocycle_of_mem_Zc₂ z).2, hx]; rfl
variable [CompactSpace R]
theorem exists_cocycle_of_symplectic_relation [TotallyDisconnectedSpace R] (c : Continuous χ) (t : Tendsto (fun n => (p : R) ^ n) atTop (nhds 0)) {w} (o : (χ ∘ x - 1) ᵥ* Matrix.J _ _ ⬝ᵥ w = 0) : ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w :=
  have : CompactSpace (⊤ : AddSubgroup R) := isCompact_iff_compactSpace.1 isCompact_univ
  exists_cocycle_with_values₂ (A := ⊤) (fun _ _ _ => trivial) c t (fun N o _ => U.pro ⟨N, o⟩) (hx ▸ U.sf) (⟨w ·, trivial⟩) (neg_eq_zero.1 ((vecMul_J_dotProduct_eq_neg_mu ..).symm.trans o))
variable (χ) in
theorem exists_fox_vector : ∀ y, ∃ a : _ → R, ∀ (S : Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] (e : R →+* S), Continuous e → ∀ c ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), c y = ∑ i, e (a i) * c (x i) := by
  let Γ : Set (U.Q × (_ → R)) := {z | ∀ (S : Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] (e : R →+* S), Continuous e → ∀ c ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), c z.1 = ∑ i, e (z.2 i) * c (x i)}
  refine mem_of_isClosed_of_generators_mem₂ hx ⟨⟨⟨{y | ∃ a, (y, a) ∈ Γ}, fun {y _} u v => u.elim fun a u => v.elim fun b v => ⟨a + χ y • b, fun S _ _ _ _ e k c z => by simp [(continuous_and_cocycle_of_mem_Zc₂ z).2, u S e k c z, v S e k c z, add_mul, sum_add_distrib, mul_sum, mul_assoc, -Fintype.sum_sum_type]⟩⟩, 0, fun S _ _ _ _ e k c z => by simp [IR.twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ z).2]⟩,
    fun {y} u => u.elim fun a u => ⟨-(χ y⁻¹ • a), fun S _ _ _ _ e k c z => by simp [IR.twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ z).2, u S e k c z, mul_sum, mul_assoc, -Fintype.sum_sum_type]⟩⟩ ?_ fun i => ⟨Pi.single i 1, fun S _ _ _ _ e k c z => by simp [Pi.single_apply, apply_ite e]⟩
  convert isClosedMap_fst_of_compactSpace Γ ⟨isOpen_iff_mem_nhds.2 fun z n => ?_⟩ using 1
  · ext; simp
  obtain ⟨S, _, _, _, _, e, k, c, m, n⟩ := by simpa only [Γ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] using n
  have := (continuous_and_cocycle_of_mem_Zc₂ m).1
  exact mem_of_superset ((isOpen_ne_fun (f := fun z => c z.1) (g := fun z : U.Q × (_ → R) => ∑ i, e (z.2 i) * c (x i)) (by fun_prop) (by fun_prop)).mem_nhds n) fun z n o => n (o S e k c m)
theorem exists_trivial_cocycle_eq_on_generators (w) : ∃ c ∈ ContinuousTwistedCocycles (1 : U.Q →* ℤ_[p]), c ∘ x = w := exists_cocycle_of_symplectic_relation hx continuous_const (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.mem_nonunits.1 PadicInt.p_nonunit)) (by simp [vecMul_J_dotProduct_eq_neg_mu, SurfaceGroupOuterActions.mu])
end
instance instCompactSpacePadicIntMvPowerSeries_iP : CompactSpace (padicIntMvPowerSeries p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
theorem exists_powerSeries_cocycle_of_relation {U : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {x} (hx : x = Sum.elim U.a U.b) {χ : U.Q →* padicIntMvPowerSeries p h} (c : Continuous χ) {w} : (χ ∘ x - 1) ᵥ* Matrix.J _ _ ⬝ᵥ w = 0 → ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w :=
  have : TotallyDisconnectedSpace (padicIntMvPowerSeries p h) := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  exists_cocycle_of_symplectic_relation hx c (by simpa [Function.comp_def] using ((WithPiTopology.continuous_C (σ := Fin h)).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.mem_nonunits.1 (PadicInt.p_nonunit (p := p)))))
theorem constantCoeff_linearCoeff_groupLike (a : Fin h → ℤ_[p]) : constantCoeff (th p a) = 1 ∧ ∀ i, coeff (.single i 1) (th p a) = a i := by
  have o : constantCoeff (th p a) = 1 := IR.padicInt_to_padicComplex_injective (by simpa using (level_zero_iff_constantCoeff.2 rfl).2 a)
  obtain ⟨D, d, -⟩ := exists_dr_proj_eq_klD (p := p) (h := h)
  exact ⟨o, fun i => by simpa [(d _).2, o, Pi.single_apply] using (coeff_derivation_eq_sum d (.proj i) (th p a) 0).symm⟩
theorem IsPrimitiveVector.vm {n : Type} [Fintype n] [DecidableEq n] {v : n → padicIntMvPowerSeries p h} (o : IsPrimitiveVector v) {A : Matrix n n _} (u : IsUnit A) : IsPrimitiveVector (v ᵥ* A) := fun P m => u.exists_right_inv.elim fun B e => o P fun i => by
  rw [← Matrix.vecMul_one v, ← e, ← Matrix.vecMul_vecMul]; exact dvd_sum (s := univ) fun j _ => (m j).mul_right (B j i)
theorem character_sub_one_mem_cocycles {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} (c : Continuous ψ) : ⇑ψ - 1 ∈ ContinuousTwistedCocycles ψ := Submodule.subset_span ⟨c.sub continuous_const, fun u v => by simp; ring⟩
theorem pv_vecMul_J_of_character {U : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {x} (hx : x = Sum.elim U.a U.b) (h2 : 2 ≤ h) {χ : U.Q →* padicIntMvPowerSeries p h} (c : Continuous χ) (s : ∀ a, ∃ y, χ y = th p a) : IsPrimitiveVector ((χ ∘ x - 1) ᵥ* Matrix.J _ _) := IsPrimitiveVector.vm (fun P m => by
  choose f e using fun i => (s (Pi.single i 1)).elim fun y o => (exists_fox_vector hx χ y).elim fun a q => show P ∣ X i by simpa [o, groupElement_single_eq_one_add_X] using (dvd_sum fun j _ => (m j).mul_left _).trans (q _ (.id _) continuous_id _ (character_sub_one_mem_cocycles c)).symm.dvd
  obtain ⟨i, j, n⟩ := Fin.nontrivial_iff_two_le.2 h2
  have q : X j * f i = X i * f j := by rw [e, e i]; ring
  obtain ⟨c, o⟩ : X i ∣ f i := X_dvd_iff.2 fun d o => by
    have := X_dvd_iff.1 (Dvd.intro _ q.symm) (.single j 1 + d) (by rw [Finsupp.add_apply, o, Finsupp.single_eq_of_ne n])
    rwa [X_def, coeff_add_monomial_mul, one_mul] at this
  exact .of_mul_eq_one c (mul_left_cancel₀ (a := X i) (fun z => by simpa using congrArg (coeff (.single i 1)) z) (by rw [mul_left_comm, ← o, ← e, mul_one]))) (.of_mul_eq_one (-Matrix.J _ _) (by rw [mul_neg, Matrix.J_squared, neg_neg]))
theorem framesExist_holds : FramesExist₂ := fun p h _ G _ _ _ W U α τ h2 cα cτ sτ st wt => by
  have ca e : Continuous (α e) := cα.comp (.prodMk_right e)
  have : ∀ e, ∃ L : End ℤ_[p] (Fin h → ℤ_[p]), ∀ y, (τ (α e y)).toAdd = L (τ y).toAdd := fun e => by
    obtain ⟨ψ, q⟩ : ∃ ψ : _ →* _, ∀ y, ψ (τ y) = τ (α e y) := ⟨_, τ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sτ) ⟨τ.comp (α e).toMonoidHom, st e⟩⟩
    let L := Fintype.linearCombination ℤ_[p] fun i => (ψ (ofAdd (Pi.single i 1))).toAdd
    exact ⟨L, fun y => (q y).symm.trans (DFunLike.congr_fun (padicInt_pi_monoidHom_ext_of_continuous (ψ' := L.toAddMonoidHom.toMultiplicative) ((cτ.isClosedMap.isQuotientMap cτ sτ).continuous_iff.2 ((cτ.comp (ca e)).congr fun y => (q y).symm)) L.continuous_on_pi fun i => by simp [L]; congr!) _)⟩
  choose L q using this
  have s : Function.Surjective fun y => (τ y).toAdd := sτ
  obtain ⟨g, q⟩ : ∃ g : G →* (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin h → ℤ_[p], ∀ e y, (τ (α e y)).toAdd = g e (τ y).toAdd := ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp
    (MonoidHom.toHomUnits ⟨⟨L, LinearMap.ext (s.forall.2 (by simp [← q]))⟩, fun a b => LinearMap.ext (s.forall.2 (by simp [← q]))⟩), q⟩
  obtain ⟨σ, cσ, r⟩ : ∃ σ : G →* RingAut (padicIntMvPowerSeries p h), (∀ e, Continuous (σ e)) ∧ ∀ e a, σ e (th p a) = th p (g e a) := ⟨.mk' (pushforwardRingEquiv <| g ·) fun a b => RingEquiv.ext (RingHom.congr_fun
    (AbsoluteGrothendieck.SurfaceGroupFreeCover.up_ext p (pushforwardRingEquiv (g (a * b))).toRingHom (pushforwardRingEquiv (g a) * pushforwardRingEquiv (g b)).toRingHom (continuous_pushforwardRingEquiv _) ((continuous_pushforwardRingEquiv _).comp (continuous_pushforwardRingEquiv _)) fun c => by simp [pushforwardRingEquiv_groupElement])), fun _ => continuous_pushforwardRingEquiv _, fun _ => pushforwardRingEquiv_groupElement _⟩
  obtain ⟨χ, k⟩ : ∃ χ : U.Q →* padicIntMvPowerSeries p h, ∀ y, χ y = th p (τ y).toAdd := ⟨(ktH p h).comp τ, fun _ => rfl⟩
  have cχ : Continuous χ := (continuous_th.comp cτ).congr fun y => (k y).symm
  have k' e y : σ e (χ (α e⁻¹ y)) = χ y := by rw [k, r, ← q, k]; simp
  obtain ⟨x, hx⟩ : ∃ x, Sum.elim U.a U.b = x := ⟨_, rfl⟩
  choose a fx using exists_fox_vector hx.symm χ
  obtain ⟨J, j⟩ : ∃ J : G → GL _ _, ∀ e, (J e).1 = .of fun i j => σ e (a (α e⁻¹ (x i)) j) := ⟨_, fun e => IsUnit.unit_spec ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_constantCoeff.2 (by
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    exact fun w => (exists_trivial_cocycle_eq_on_generators hx.symm w).elim fun c z => ⟨(c ∘ α e) ∘ x, funext fun i => (fx (α e⁻¹ (x i)) _ (constantCoeff.comp (σ e : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h)) ((WithPiTopology.continuous_constantCoeff _).comp (cσ e)) _ (cocycle_comp_mulAut₃ z.1 (ca e) fun y => by simp [k, r, constantCoeff_linearCoeff_groupLike])).symm.trans (by simp [← z.2])⟩)))⟩
  replace j e (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : padicIntMvPowerSeries p h →+* R) (o : Continuous ev) c (z : c ∈ ContinuousTwistedCocycles ((ev.comp (σ e)).toMonoidHom.comp χ)) : c ∘ α e⁻¹ ∘ x = (J e).1.map ev *ᵥ (c ∘ x) := by
    rw [j e]; exact funext fun i => fx _ _ (ev.comp (σ e : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h)) (o.comp (cσ e)) c z
  have j' e c (z : c ∈ ContinuousTwistedCocycles χ) : (σ e ∘ c) ∘ α e⁻¹ ∘ x = (J e).1 *ᵥ (σ e ∘ c ∘ x) := j e _ (.id _) continuous_id _ (ringHom_comp_cocycle z ((RingHom.id _).comp (σ e : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h)) (cσ e))
  have := uniqueFactorizationMonoid_series_ring (p := p) (h := h)
  have pv := pv_vecMul_J_of_character hx.symm h2 cχ fun a => (s a).imp fun y o => (k y).trans (congrArg _ o)
  obtain ⟨i, n⟩ := not_forall.1 (mt (pv 0) not_isUnit_zero)
  generalize hd : (χ ∘ x - 1) ᵥ* Matrix.J _ _ = d at pv n
  choose u _ hu using fun e => exists_unit_mul_of_primitive (δ := σ e ∘ d) (u := σ e (d i)) (v := (d ᵥ* (J e).1) i) (fun P m => by simpa using (pv ((σ e).symm P) fun y => by simpa using map_dvd (σ e).symm (m y)).map (σ e)) (pv.vm (J e).isUnit) (by simpa using n) fun l => by
    obtain ⟨c, z, o⟩ := exists_powerSeries_cocycle_of_relation hx.symm cχ (w := wedgeCovector d (i, l)) (by rw [hd, dotProduct_wedgeCovector])
    have := cocycle_symplectic_relation hx.symm (cocycle_comp_mulAut₃ (ringHom_comp_cocycle z (σ e : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h) (cσ e)) (ca e⁻¹) (k' e))
    rw [hd, show _ ∘ x = _ from j' e c z, o, Matrix.dotProduct_mulVec, show σ e ∘ wedgeCovector d (i, l) = wedgeCovector (σ e ∘ d) (i, l) from funext fun t => by simp [wedgeCovector, Pi.single_apply, apply_ite (σ e)], dotProduct_comm, wedgeCovector_dotProduct] at this
    exact sub_eq_zero.1 this
  exact ⟨χ, g, σ, x, _, d, J, u, ⟨cα, cτ, sτ, fun y => ⟨k y, (q · y)⟩, s.forall.2 fun y => ⟨(cτ.comp (cα.comp (.prodMk_left y))).congr (q · y), fun i => by
    simpa only [q] using (wt ⊤ (fun y => zC p ((τ y).toAdd i)) y ⟨(AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous.comp ((continuous_apply i).comp cτ), by simp, by simp⟩).1, fun e => ⟨cσ e, r e _⟩⟩, hx.symm, rfl, hd.symm,
    fun e => ⟨⟨(j' e _ (character_sub_one_mem_cocycles cχ)).symm.trans (funext fun i => by simp [k', -map_inv]), funext (hu e)⟩, j e⟩, wt⟩, rfl⟩
variable {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : Fd p W)
theorem Fd.ad : IsWeightOneDiscAction W X.g X.σ := X.ok.2.2.2.2.1
theorem Fd.hx : X.x = Sum.elim X.U.a X.U.b := X.ok.2.2.2.2.2.1
theorem Fd.hr : X.ρ = X.χ ∘ X.x - 1 := X.ok.2.2.2.2.2.2.1
theorem Fd.hd : X.d = X.ρ ᵥ* Matrix.J _ _ := X.ok.2.2.2.2.2.2.2.1
theorem Fd.k (y) : X.χ y = th p (X.τ y).toAdd := (X.ok.2.2.2.1 y).1
theorem Fd.c : Continuous X.χ := (continuous_th.comp X.ok.2.1).congr fun y => (X.k y).symm
theorem Fd.ca (e) : Continuous (X.α e) := X.ok.1.comp (.prodMk_right e)
theorem Fd.s (e y) : X.χ (X.α e y) = X.σ e (X.χ y) := by rw [X.k, X.k, ((X.ad _).2.2 e).2, (X.ok.2.2.2.1 y).2]
theorem Fd.z (w) : X.d ⬝ᵥ w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles X.χ, c ∘ X.x = w := by rw [X.hd, X.hr]; exact ⟨exists_powerSeries_cocycle_of_relation X.hx X.c, fun ⟨c, z, o⟩ => o ▸ cocycle_symplectic_relation X.hx z⟩
theorem Fd.j (e) {c} (z : c ∈ ContinuousTwistedCocycles X.χ) : (X.J e).1 *ᵥ (X.σ e ∘ c ∘ X.x) = ((X.σ e ∘ c) ∘ X.α e⁻¹) ∘ X.x ∧ (X.σ e ∘ c) ∘ X.α e⁻¹ ∈ ContinuousTwistedCocycles X.χ := have z := ringHom_comp_cocycle z ((RingHom.id _).comp (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) ((X.ad 0).2.2 e).1
  ⟨((X.ok.2.2.2.2.2.2.2.2.1 e).2 _ (.id _) continuous_id _ z).symm, cocycle_comp_mulAut₃ z (X.ca _) fun y => (X.s e _).symm.trans (by simp)⟩
theorem Fd.l (e e') {w} (o : X.d ⬝ᵥ w = 0) : (X.J 1).1 *ᵥ w = w ∧ (X.J (e * e')).1 *ᵥ (X.σ (e * e') ∘ w) = (X.J e).1 *ᵥ (X.σ e ∘ ((X.J e').1 *ᵥ (X.σ e' ∘ w))) := by
  obtain ⟨c, z, rfl⟩ := (X.z w).1 o
  rw [(X.j _ z).1, (X.j _ z).1, (X.j _ (X.j _ z).2).1]
  exact ⟨by simpa using (X.j 1 z).1, funext (by simp)⟩
theorem Fd.ak {T} (H : K.ForAllNonisotropicChains T) (n : X.LayerChainCondition) : T ℂ_[p] _ _ _ X.φ (Matrix.J _ _) X.a X.ρ X.d := by
  have := uniqueFactorizationMonoid_series_ring (p := p) (h := X.h)
  have o l : 2 ≤ (X.φ (X.ρ l) - ∑ i, X.a i l • MvPowerSeries.X i).order := nat_le_order (n := 2) fun e m => by
    obtain rfl | ⟨i, rfl⟩ : e = 0 ∨ ∃ i, .single i 1 = e := (em _).imp (Finsupp.degree_eq_zero_iff e).1 fun _ => Finsupp.range_single_one.ge (show e.degree = 1 by omega)
    all_goals simp [X.hr, X.k, constantCoeff_linearCoeff_groupLike, coeff_one, coeff_X, Finsupp.single_left_inj, Fd.a]
  have := (AddMonoidHomClass.isometry_of_norm _ (SenTheoryCharts.norm_zC₂ (p := p))).continuous
  have := X.ok.2.1
  refine H _ _ _ _ _ _ _ _ _ (fun a b q => MvPowerSeries.ext fun e => IR.padicInt_to_padicComplex_injective (congrArg (coeff e) q)) (Matrix.J_transpose ..) (Matrix.isUnit_det_J ..).ne_zero (Fintype.linearIndependent_iff.2 fun ξ q i => (X.ok.2.2.1 (ofAdd (Pi.single i 1))).elim fun y r => ?_) n.2 (by simp [X.hd, vecMul_J_dotProduct_eq_neg_mu, SurfaceGroupOuterActions.mu, mul_comm]) fun l => ⟨o l, ?_⟩
  · simpa [r, Pi.single_apply, apply_ite (zC p)] using congrFun (cocycle_ext_generators X.hx (χ := 1) (c := fun y => ∑ i, ξ i * zC p ((X.τ y).toAdd i)) (Submodule.subset_span ⟨by fun_prop, by simp [mul_add, sum_add_distrib]⟩) (zero_mem _) (funext fun l => by simpa [Fd.a] using congrFun q l)) y
  rcases l with l | l
  exacts [by simpa [X.hd, Matrix.J, Matrix.vecMul_fromBlocks] using o (.inr l), by rw [← order_neg]; simpa [X.hd, Matrix.J, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg, sub_eq_add_neg, add_comm] using o (.inl l)]
variable {X} {ev : Pt p X.h} (t : Tq ev)
include t
theorem Fd.e0 (o : ev ∘ X.ρ = 0) : ev.toMonoidHom.comp X.χ = 1 := MonoidHom.ext (mem_of_isClosed_of_generators_mem₂ X.hx (MonoidHom.ker _) (isClosed_singleton.preimage (t.choose_spec.1.comp X.c)) fun i => by simpa [X.hr, sub_eq_zero] using congrFun o i)
theorem Fd.l0 : IsPointOfLevel ev 0 ↔ ev ∘ X.ρ = 0 := ⟨fun o => funext fun i => by simpa [X.hr, X.k, sub_eq_zero] using o.2 _, fun o => ⟨t.choose_spec.1, fun a => (X.ok.2.2.1 (ofAdd a)).elim fun y r => by simpa [X.k, r] using DFunLike.congr_fun (Fd.e0 t o) y⟩⟩
theorem Fd.d0 (z : ev ∘ X.ρ ≠ 0) : ev ∘ X.d ≠ 0 := fun q => z (Matrix.eq_zero_of_vecMul_eq_zero (Matrix.isUnit_det_J ..).ne_zero (by rwa [← map_comp_vecMul_J, ← X.hd]))
theorem Fd.ze (w) : (ev ∘ X.d) ⬝ᵥ w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ), c ∘ X.x = w := by
  refine ⟨fun o => show w ∈ (ContinuousTwistedCocycles _).map (LinearMap.funLeft _ _ X.x) from ?_, fun ⟨c, z, o⟩ => by rw [X.hd, map_comp_vecMul_J, ← o, ← cocycle_symplectic_relation X.hx z, X.hr]; congr 2; exact funext (by simp)⟩
  by_cases z : ev ∘ X.ρ = 0
  · rw [Fd.e0 t z, pi_eq_sum_univ' w]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ ((exists_trivial_cocycle_eq_on_generators X.hx (Pi.single i 1)).elim fun c q => ⟨zC p ∘ c, by simpa using ringHom_comp_cocycle q.1 _ (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous, funext fun t => (congrArg (zC p) (congrFun q.2 t)).trans (by simp [Pi.single_apply, apply_ite (zC p)])⟩)
  refine mem_of_wedgeCovector_mem (Fd.d0 t z) (fun i => ((X.z _).1 (dotProduct_wedgeCovector i)).elim fun c q => ?_) o
  exact ⟨_, ringHom_comp_cocycle q.1 ev t.choose_spec.1, funext fun t => (congrArg ev (congrFun q.2 t)).trans (by simp [wedgeCovector, Pi.single_apply, apply_ite ev])⟩
omit t in
theorem coneFrameCocycles_holds : ConeFrameCocycles := fun p _ G _ _ _ W X => ⟨fun _ => X.ak, fun ψ => ⟨fun ⟨n, o⟩ => by
    obtain ⟨θ, q⟩ : ∃ θ : _ →* ℂ_[p]ˣ, ∀ y, θ (X.τ y) = ψ.toHomUnits y := ⟨_, X.τ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv X.ok.2.2.1) ⟨_, fun y m => Units.ext (o y (by simp [show X.τ y = 1 from m]))⟩⟩
    obtain ⟨ev, ⟨l, r⟩, -⟩ := existsUnique_point_of_character (n := n) ((Units.coeHom _).comp θ) (MonoidHom.ext (X.ok.2.2.1.forall.2 fun y => by simpa [q] using o (y ^ p ^ n) (by simp)))
    exact ⟨ev, ⟨n, l⟩, MonoidHom.ext fun y => by simp [X.k, r, q]⟩, fun ⟨ev, ⟨n, l⟩, o⟩ => ⟨n, fun y m => by simpa [o, X.k, groupElement_zero] using ev_th_eq_of_pow_dvd_sub l (b := 0) (by simpa using m)⟩⟩,
  fun w => (X.z w).trans ⟨(existsUnique_of_exists_of_unique · fun _ _ a b => cocycle_ext_generators X.hx a.1 b.1 (a.2.trans b.2.symm)), (·.exists)⟩,
  fun _ t => ⟨Fd.l0 t, fun w => (Fd.ze t w).trans ⟨(existsUnique_of_exists_of_unique · fun _ _ a b => cocycle_ext_generators X.hx a.1 b.1 (a.2.trans b.2.symm)), (·.exists)⟩⟩, fun e e' _ => X.l e e'⟩
end ProPGrothendieck.MonodromyTensorLemmas.D
