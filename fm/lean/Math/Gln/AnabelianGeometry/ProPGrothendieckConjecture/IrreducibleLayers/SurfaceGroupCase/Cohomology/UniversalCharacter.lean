import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Trace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
theorem mem_Zc_iff_continuous_cocycle {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} {c : V → R} :
    c ∈ ContinuousTwistedCocycles ψ ↔ Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add a b _ _ h h' => exact ⟨h.1.add h'.1, fun u v => by simp only [Pi.add_apply, h.2, h'.2]; ring⟩
  | smul r a _ h => exact ⟨continuous_const.mul h.1, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, h.2]; ring⟩
theorem character_sub_one_mem_Zc {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} (c : Continuous ψ) :
    (fun u => ψ u - 1) ∈ ContinuousTwistedCocycles ψ := mem_Zc_iff_continuous_cocycle.2 ⟨c.sub continuous_const, fun u v => by rw [map_mul]; ring⟩
theorem symplecticForm_comp_ringHom {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (f : R →+* S) (ξ w : Fin h ⊕ Fin h → R) : mu (f ∘ ξ) (f ∘ w) = f (mu ξ w) := by
  simp [mu]
theorem exists_symplecticForm_mulVec_eq_mul {S : Type} [CommRing S] [IsDomain S] {h : ℕ} (h0 : 0 < h) (J : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (MvPowerSeries (Fin h ⊕ Fin h) S)) (c : J.map constantCoeff = 1) (H : ∀ w, mu X w = 0 → mu X (J *ᵥ w) = 0) :
    ∃ m, constantCoeff m = 1 ∧ ∀ w, mu X (J *ᵥ w) = m * mu X w := by
  let i : Fin h := ⟨0, h0⟩
  let φ := kaPhi (X : _ → MvPowerSeries (Fin h ⊕ Fin h) S)
  let a := φ ∘ₗ toLin' J
  have ha : ∀ w, a w = mu X (J *ᵥ w) := fun w => by simp [a, φ, koszulMap_eq_mu]
  have b : φ (Pi.single (.inr i) 1) = X (.inl i) := by simp [φ, koszulMap_eq_mu, mu, Pi.single_apply]
  have b' : φ (Pi.single (.inl i) 1) = -X (.inr i) := by simp [φ, koszulMap_eq_mu, mu, Pi.single_apply]
  have k : ∀ w, X (.inl i) * a w = φ w * a (Pi.single (.inr i) 1) := fun w => by
    have : a ((X (.inl i) : MvPowerSeries (Fin h ⊕ Fin h) S) • w - φ w • Pi.single (.inr i) 1) = 0 := (ha _).trans (H _ (by rw [← koszulMap_eq_mu, map_sub, map_smul, map_smul, b, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]))
    rwa [map_sub, map_smul, map_smul, sub_eq_zero] at this
  obtain ⟨m, hm⟩ : X (.inl i) ∣ a (Pi.single (.inr i) 1) := X_dvd_iff.2 fun d hd => by
    have := X_dvd_iff.1 ⟨_, (k (Pi.single (.inl i) 1)).symm⟩ (.single (.inr i) 1 + d) (by simpa using hd)
    rwa [b', neg_mul, map_neg, neg_eq_zero, X_def, coeff_add_monomial_mul, one_mul] at this
  have cx : ∀ s t (f : MvPowerSeries (Fin h ⊕ Fin h) S), coeff (.single s 1) (X t * f) = if t = s then constantCoeff f else 0 := fun s t f => by
    split_ifs with e
    · simpa [e, X_def] using coeff_add_monomial_mul (.single s 1) 0 f 1
    · exact X_dvd_iff.1 (dvd_mul_right _ _) _ (by simp [e])
  refine ⟨m, ?_, fun w => mul_left_cancel₀ (a := X (.inl i)) (fun e => ?_) (by rw [← ha, k, hm, koszulMap_eq_mu]; ring)⟩
  · have := congrArg (coeff (.single (.inl i) 1)) hm
    have e := congrFun (congrFun c (.inr i)) (.inr i)
    simp only [map_apply, one_apply_eq] at e
    simpa [ha, mu, cx, e] using this.symm
  · simpa [e] using cx (.inl i) (.inl i) 1
theorem universal_character_eq_of_padicInt_homs_eq {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ)
    (f4 : ∀ ψ : O →* SurfacePowerSeriesRing p h, Continuous ψ → (∀ y, constantCoeff (ψ y) = 1) → ∃ ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ) {y z : O}
    (H : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l y = l z) : χ y = χ z := by
  classical
  choose f cf hf using exists_padic_power_one_add_X (p := p) (I := Fin h ⊕ Fin h)
  choose l cl h1 h2 using fun i : Fin h ⊕ Fin h => FinitelyGeneratedFields.et_ex u.2.1 (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, l i (x k) = .ofAdd (if i = k then 1 else 0) := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  have f1 : ∀ i a, constantCoeff (f i (.ofAdd a)) = 1 := fun i => congrFun (PadicInt.denseRange_natCast.equalizer (h := fun _ => 1)
    ((WithPiTopology.continuous_constantCoeff _).comp ((cf i).comp continuous_ofAdd)) continuous_const (funext fun n => by
      show constantCoeff (f i (.ofAdd (n : ℤ_[p]))) = 1
      rw [← nsmul_one, ofAdd_nsmul, map_pow, hf]; simp))
  obtain ⟨ev, c, e⟩ := f4 (∏ i, (f i).comp (l i)) (Continuous.congr (by exact continuous_finsetProd _ fun i _ => (cf i).comp (cl i)) fun y => (MonoidHom.finsetProd_apply _ _ y).symm) fun y => by
    rw [MonoidHom.finsetProd_apply, map_prod]
    exact Finset.prod_eq_one fun i _ => f1 i _
  obtain rfl : ev = .id _ := continuous_eval_mvPowerSeries_ext c continuous_id fun k => by
    have := DFunLike.congr_fun e (x k)
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single k (fun i _ n => by simp [hl, n]) (by simp)] at this
    simpa [hl, hf, u.2.2.2] using this
  rw [show χ = _ from e]
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, H _ (cl _)]
theorem foxMatrixStatement_of_foxVector (fx : FX) : SurfaceCohomologyMatrixStatement := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf hi hG O h x χ cr u k ⟨⟨_, ⟨κ, hκ, rfl⟩, hk⟩, hl⟩
  obtain ⟨f1, f2, -, f4⟩ := fx p Q g a b G hp pp sf hi hG O h x χ cr u
  have kc : Continuous k := continuous_induced_rng.2 (((hG κ hκ).1.comp continuous_subtype_val).congr fun y => (hk y).symm)
  have km : ∀ y z, k (y * z) = k y * k z := fun y z => Subtype.ext (by simp [hk])
  have kχ : ∀ y, χ (k y) = χ y := fun y => universal_character_eq_of_padicInt_homs_eq u (fun ψ c e => (f4 _ ψ c e).exists) fun l c => hl l c y
  have kz : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ev : SurfacePowerSeriesRing p h →+* R} {c}, c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) → c ∘ k ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) :=
    fun m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp kc, fun y z => by simp [km, (mem_Zc_iff_continuous_cocycle.1 m).2, kχ]⟩
  choose α a1 a2 using f1
  constructor
  · have c0 : (of fun i => α (k (x i))).map constantCoeff = 1 := by
      ext i j
      have cc := WithPiTopology.continuous_constantCoeff (σ := Fin h ⊕ Fin h) ℤ_[p]
      obtain ⟨c, m, e⟩ := (f2 _ _ cc (Pi.single j 1)).1 (by simp [mu])
      have c1 : ∀ y, constantCoeff (χ y) = 1 := fun y => by simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff (a2 y)
      have e1 : c (k (x i)) = c (x i) := hl (MonoidHom.mk' (fun y => .ofAdd (c y)) fun y z => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, c1]) (continuous_ofAdd.comp (mem_Zc_iff_continuous_cocycle.1 m).1) (x i)
      have e2 : ∀ i, c (x i) = (Pi.single j 1 : _ → ℤ_[p]) i := congrFun e
      rw [a1 _ _ _ cc c m] at e1
      simpa [e2, Pi.single_apply, one_apply] using e1
    obtain ⟨m, m1, m2⟩ := exists_symplecticForm_mulVec_eq_mul (zero_lt_two.trans_le u.2.1.1) _ c0 fun w hw => by
      obtain ⟨c, m, rfl⟩ := (f2 _ (.id _) continuous_id w).1 hw
      exact (f2 _ (.id _) continuous_id _).2 ⟨_, kz m, funext fun i => a1 _ _ _ continuous_id c m⟩
    obtain ⟨n, hn⟩ := (isUnit_iff_constantCoeff.2 (m1 ▸ isUnit_one)).exists_right_inv
    exact ⟨_, _, n * _, fun i => a1 _, c0, m, m1, m2, rfl, by rw [← mul_assoc, hn, one_mul]⟩
  rintro J _ δ ⟨j1, -, m, m1, m2, rfl, m3⟩ R _ _ _ _ _ ev _ ce rfl hu
  have vx : ((fun y => (ev.toMonoidHom.comp χ) y - 1) ∘ x) = ev ∘ X := funext fun i => by simp [u.2.2.2]
  have jk : ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (c ∘ k) ∘ x = J.map ev *ᵥ (c ∘ x) := fun c m => funext fun i => j1 i _ _ ce c m
  have mb := character_sub_one_mem_Zc (ψ := ev.toMonoidHom.comp χ) (ce.comp u.2.2.1)
  obtain ⟨⟨B⟩, hA⟩ := koszulMiddleHomologyFree_holds R h (ev ∘ X) hu
  obtain ⟨A, A1, A2, A3⟩ := hA (J.map ev) (ev m) (by rw [← vx, ← jk _ mb]; exact funext fun i => by simp [kχ]) fun w => by
    refine LinearMap.congr_fun (f := kaPhi _ ∘ₗ toLin' (J.map ev)) (g := ev m • kaPhi _) ((Pi.basisFun R _).ext fun i => ?_) w
    have := congrArg ev (m2 (Pi.single i 1))
    rw [map_mul, ← symplecticForm_comp_ringHom, ← symplecticForm_comp_ringHom] at this
    convert this using 1
    · exact congrArg (mu _) (funext fun j => by simp)
    · exact congrArg (ev m * mu (ev ∘ X) ·) (funext fun j => by simp [Pi.single_apply, apply_ite ev])
  let r : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) →ₗ[R] SymplecticOrthogonal (ev ∘ X) := ((LinearMap.funLeft R R x).domRestrict _).codRestrict _ fun c => (mem_symplecticOrthogonal_iff _ _).2 ((f2 _ _ ce _).2 ⟨_, c.2, rfl⟩)
  have ri : Function.Injective r := fun c c' e => Subtype.ext (funext fun y => by
    have : ∀ i, c.1 (x i) = c'.1 (x i) := congrFun (congrArg Subtype.val e)
    simp only [a1 y _ _ ce _ c.2, a1 y _ _ ce _ c'.2, this])
  let E := LinearEquiv.ofBijective r ⟨ri, fun w => by
    obtain ⟨c, m, e⟩ := (f2 _ _ ce _).1 ((mem_symplecticOrthogonal_iff _ _).1 w.2)
    exact ⟨⟨c, m⟩, Subtype.ext e⟩⟩
  let F : TwistedFirstCohomology (ev.toMonoidHom.comp χ) ≃ₗ[R] OrthogonalModSpan (ev ∘ X) := Submodule.Quotient.equiv _ _ E (by
    ext w
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, TwistedCoboundaries, Submodule.mem_span_singleton, Submodule.subtype_apply]
    constructor
    · rintro ⟨c, ⟨s, e⟩, rfl⟩
      exact ⟨s, (congrArg (s • ·) vx).symm.trans (congrArg (· ∘ x) e)⟩
    · rintro ⟨s, e⟩
      exact ⟨s • ⟨_, mb⟩, ⟨s, rfl⟩, Subtype.ext ((congrArg (s • ·) vx).trans e)⟩)
  refine ⟨⟨B.map F.symm⟩, F.symm.conj A, fun c => ⟨⟨_, kz c.2⟩, rfl, ?_⟩, ?_, ?_⟩
  · obtain ⟨w, w1, w2⟩ := A1 (r c)
    refine F.symm_apply_eq.2 (w2.trans (congrArg Submodule.Quotient.mk (Subtype.ext (w1.trans (jk _ c.2).symm))))
  · rw [LinearMap.trace_conj', A2, map_sub, map_sub, map_one, AddMonoidHom.map_trace ev]
  · apply ((isUnit_iff_constantCoeff.2 (m1 ▸ isUnit_one)).map ev).mul_left_cancel
    rw [← map_mul, m3, ev.map_det, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, A3]
    rfl
end ProPGrothendieck.IR
