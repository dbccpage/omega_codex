import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.PointData

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
theorem t4_mp {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {h : ℕ} (u v : Fin h ⊕ Fin h → R) : f (SurfaceGroupOuterActions.mu u v) = SurfaceGroupOuterActions.mu (f ∘ u) (f ∘ v) := by simp [SurfaceGroupOuterActions.mu]
theorem mulVec_eq_zero_of_mu_map_eq_zero {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {h : ℕ} {ξ : Fin h ⊕ Fin h → R} {D : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) R'} {i} (u : IsUnit (ξ i)) (k : ∀ w, SurfaceGroupOuterActions.mu ξ w = 0 → D *ᵥ (f ∘ w) = 0) {v} (o : SurfaceGroupOuterActions.mu (f ∘ ξ) v = 0) : D *ᵥ v = 0 := by
  obtain ⟨w, e⟩ : ∃ w, muBilinForm R h ξ w = 1 := by
    obtain ⟨c, e⟩ := u.exists_right_inv
    rcases i with i | i
    · exact ⟨Pi.single (.inr i) c, by simpa [muBilinForm, SurfaceGroupOuterActions.mu, Pi.single_apply] using e⟩
    · exact ⟨Pi.single (.inl i) (-c), by simpa [muBilinForm, SurfaceGroupOuterActions.mu, Pi.single_apply] using e⟩
  have s b : D *ᵥ Pi.single b 1 = muBilinForm R' h (f ∘ ξ) (Pi.single b 1) • D *ᵥ (f ∘ w) := by
    have q : f ∘ (Pi.single b 1 : _ → R) = Pi.single b 1 := funext fun j => by simp [Pi.single_apply, apply_ite f]
    have := k (Pi.single b 1 - muBilinForm R h ξ (Pi.single b 1) • w) (show muBilinForm R h ξ _ = 0 by rw [map_sub, map_smul, e, smul_eq_mul, mul_one, sub_self])
    rwa [show f ∘ (Pi.single b 1 - muBilinForm R h ξ (Pi.single b 1) • w) = Pi.single b 1 - muBilinForm R' h (f ∘ ξ) (Pi.single b 1) • (f ∘ w) from funext fun j => by
      rw [← q]; simp only [Function.comp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]; exact congrArg (_ - · * _) (t4_mp ..), mulVec_sub, mulVec_smul, sub_eq_zero] at this
  have := LinearMap.congr_fun (LinearMap.pi_ext' (f := toLin' D) (g := (muBilinForm R' h (f ∘ ξ)).smulRight (D *ᵥ (f ∘ w))) fun b => LinearMap.ext_ring (s b)) v
  exact this.trans (by rw [LinearMap.smulRight_apply, show muBilinForm R' h (f ∘ ξ) v = 0 from o, zero_smul])
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {θ d : MulAut Q →₀ ℂ_[p]} {x : Q → ℂ_[p]} {a a' : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]}
  {h : ℕ} {z : Fin h ⊕ Fin h → U} {L : (Q → ℂ_[p]) → Q → ℂ_[p]} {A B A' B' : U → Fin h ⊕ Fin h → PolynomialPowerSeries ℂ_[p]⟦X⟧}
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem t4_x0 : cf 0 0 0 ∘ (PlaneCharacter x a t ∘ z - 1) = t ∘ z - 1 := funext fun e => by simp [cf_Ex_eq, show cf 0 0 0 (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 1 by simp [cf]]
omit [IsTopologicalGroup Q] in
theorem t4_p0 (hx : IsZeroExtendedHom U x) : t4P U x 0 := ⟨hx, ⟨0, by simp⟩, fun _ => ⟨by simpa using continuous_const, by simp, by simp⟩⟩
variable (K : cocyclePointHypotheses p G z) (n : t4P U x a) (ht : t ∈ FiniteOrderCharacters₂ p U)
include K ht
omit [IsTopologicalGroup Q] in
theorem exists_cocycle_comp_eq_of_mu_eq_zero {u} (o : SurfaceGroupOuterActions.mu (t ∘ z - 1) u = 0) : ∃ c ∈ ContinuousTwistedCocycles t, c ∘ z = u := by
  have z0 : IsZeroExtendedHom U (0 : Q → ℂ_[p]) := ⟨continuous_const, by simp, by simp⟩
  have e (y) : PlaneCharacter 0 0 t y = algebraMap _ _ (t y) := polynomialPowerSeries_coeff_ext fun i n j => by
    rw [Algebra.algebraMap_eq_smul_one, polynomialPowerSeries_coeff_smul, ← Ex_one 1 z0 (t4_p0 z0).2.2, cf_Ex_eq, cf_Ex_eq]; simp; ring
  have c0 (r : ℂ_[p]) (f : PolynomialPowerSeries ℂ_[p]⟦X⟧) : cf 0 0 0 (algebraMap _ _ r * f) = r * cf 0 0 0 f := by rw [← Algebra.smul_def, polynomialPowerSeries_coeff_smul]
  obtain ⟨c, m, q⟩ := ((K.2.2.2.2.2 0 0 (t4_p0 z0) t ht).1 (algebraMap _ _ ∘ u)).1 (by
    rw [show PlaneCharacter 0 0 t ∘ z - 1 = algebraMap _ _ ∘ (t ∘ z - 1) from funext fun i => by simp [e], ← t4_mp, o, map_zero])
  exact ⟨cf 0 0 0 ∘ c, mem_continuousTwistedCocycles_iff₂.2 ⟨continuous_iff_continuous_cf.1 (mem_planeCocycles_iff.1 m).1 0 0 0, fun y w => by simp only [Function.comp, (mem_planeCocycles_iff.1 m).2, polynomialPowerSeries_coeff_add, e, c0]⟩, funext fun i => (congrArg (cf 0 0 0) (congrFun q i)).trans (by simpa [cf] using c0 (u i) 1)⟩
include n
omit [IsTopologicalGroup Q] in
theorem t4_q0 (a1 : t4R x a t z (lw θ) A) (b1 : t4R x a t z (lw d) B) (a2 : t4R x a' t z (lw θ) A') (b2 : t4R x a' t z (lw d) B') :
    GeneratorValueData.AgreeAfterMaps ⟨PlaneCharacter x a t ∘ z - 1, of (A ∘ z), of (B ∘ z)⟩ ⟨PlaneCharacter x a' t ∘ z - 1, of (A' ∘ z), of (B' ∘ z)⟩ constantCoeff constantCoeff := by
  have e a y : constantCoeff (PlaneCharacter x a t y) = constantCoeff (PlaneCharacter x 0 t y) := by rw [t4_e0 a, constantCoeff_C]
  refine ⟨funext fun i => by simp [e a, e a'], fun v o => ?_⟩
  obtain ⟨b, m, q⟩ := ((K.2.2.2.2.2 x 0 (t4_p0 n.1) t ht).1 (C ∘ v)).1 (by
    rw [← map_zero C, ← o, t4_mp]; exact congrArg (SurfaceGroupOuterActions.mu · _) (funext fun i => by simp [t4_e0 a]))
  have r {a L M} (r : t4R x a t z L M) e k i : coeff i ((((of (M ∘ z)).map constantCoeff *ᵥ v) e).coeff k) = L (xt i k 0 b) (z e) := by
    rw [(r _).2.2.2 b m]; simp [cf, mulVec, dotProduct, show ∀ e, b (z e) = C (v e) from congrFun q]
  exact ⟨funext fun e => Polynomial.ext fun k => PowerSeries.ext fun i => (r a1 e k i).trans (r a2 e k i).symm, funext fun e => Polynomial.ext fun k => PowerSeries.ext fun i => (r b1 e k i).trans (r b2 e k i).symm⟩
omit [IsTopologicalGroup Q] in
theorem point_data_eq_at_one_and_generic_point (t1 : t ≠ 1) {R : Type} [CommRing R] {f f' : PolynomialPowerSeries ℂ_[p]⟦X⟧ →+* R} (a1 : t4R x a 1 z (lw θ) A) (b1 : t4R x a 1 z (lw d) B) (a2 : t4R x a t z (lw θ) A') (b2 : t4R x a t z (lw d) B')
    (l : f ∘ PlaneCharacter x a (1 : U →* _) = f' ∘ PlaneCharacter x a t ∧ ∃ S : Set ((U → _) × (U → _)), (∀ c ∈ PlaneCocycles (PlaneCharacter x a t), c ∈ Submodule.span (PolynomialPowerSeries ℂ_[p]⟦X⟧) (Prod.snd '' S) ∨ t = 1) ∧
      ∀ c ∈ S, c.1 ∈ PlaneCocycles (PlaneCharacter x a 1) ∧ c.2 ∈ PlaneCocycles (PlaneCharacter x a t) ∧ f ∘ c.1 = f' ∘ c.2 ∧ ∀ L ∈ ({θ, d} : Set _), ∀ b b', ActsOnCoefficients (lw L) c.1 b → ActsOnCoefficients (lw L) c.2 b' → f ∘ b = f' ∘ b') :
    GeneratorValueData.AgreeAfterMaps ⟨PlaneCharacter x a 1 ∘ z - 1, of (A ∘ z), of (B ∘ z)⟩ ⟨PlaneCharacter x a t ∘ z - 1, of (A' ∘ z), of (B' ∘ z)⟩ f f' := by
  obtain ⟨l, S, s1, s2⟩ := l
  have e : f ∘ (PlaneCharacter x a 1 ∘ z - 1) = f' ∘ (PlaneCharacter x a t ∘ z - 1) := funext fun i => by simpa using congrFun l (z i)
  obtain ⟨i, o⟩ := not_forall.1 fun o => t1 (K.2.2.2.1 t o ht)
  have u : IsUnit ((PlaneCharacter x a t ∘ z - 1) i) := by
    rw [isUnit_iff_constantCoeff, show constantCoeff _ = Polynomial.C (t (z i) • rescale (x (z i)) (exp ℂ_[p]) - 1) by simp [PlaneCharacter, Polynomial.smul_C], Polynomial.isUnit_C, isUnit_iff_constantCoeff]
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, map_smul, coeff_rescale]
    simpa [sub_eq_zero] using o
  have r {L M M'} (m : L ∈ ({θ, d} : Set _)) (r1 : t4R x a 1 z (lw L) M) (r2 : t4R x a t z (lw L) M') v (o : SurfaceGroupOuterActions.mu (f ∘ (PlaneCharacter x a 1 ∘ z - 1)) v = 0) : (of (M ∘ z)).map f *ᵥ v = (of (M' ∘ z)).map f' *ᵥ v := by
    rw [← sub_eq_zero, ← sub_mulVec]
    refine mulVec_eq_zero_of_mu_map_eq_zero f' u (fun w o => ?_) (e ▸ o)
    obtain ⟨c, k, rfl⟩ := ((K.2.2.2.2.2 x a n t ht).1 w).1 o
    replace k := (s1 c k).resolve_right t1
    clear o
    induction k using Submodule.span_induction with
    | mem _ k =>
      obtain ⟨c, k, rfl⟩ := k
      obtain ⟨k1, k2, k3, k4⟩ := s2 c k
      have := k4 L m _ _ (fun i n j y => ((r1 y).2.2.1 _ k1 i n j).symm) fun i n j y => ((r2 y).2.2.1 _ k2 i n j).symm
      rw [sub_mulVec, sub_eq_zero]
      exact funext fun e => by simpa [mulVec, dotProduct, show ∀ y, f (c.1 y) = f' (c.2 y) from congrFun k3] using congrFun this (z e)
    | zero => rw [show f' ∘ (0 : U → _) ∘ z = 0 from funext fun _ => map_zero _, mulVec_zero]
    | add b c _ _ i j => rw [show f' ∘ (b + c) ∘ z = f' ∘ b ∘ z + f' ∘ c ∘ z from funext fun _ => map_add .., mulVec_add, i, j, add_zero]
    | smul r c _ i => rw [show f' ∘ (r • c) ∘ z = f' r • (f' ∘ c ∘ z) from funext fun _ => map_mul .., mulVec_smul, i, smul_zero]
  exact ⟨e, fun v o => ⟨r (.inl rfl) a1 a2 v o, r (.inr rfl) b1 b2 v o⟩⟩
theorem t4_go (t1 : t ≠ 1) {s : MulAut Q} {e : ℂ_[p]} (e0 : e ≠ 0) (m1 : s ∈ G) (m2 : ∀ k ∈ d.support, k ∈ G) (a1 : t4R x a t z (lw (.single s e⁻¹)) A) (b1 : t4R x a t z (lw d) B)
    (g : ∀ c ∈ ContinuousTwistedCocycles t, ∀ c₀ c₁, c₀ = Function.extend Subtype.val c (0 : Q → ℂ_[p]) → c₁ = lw d c₀ ∘ Subtype.val → (∀ γ, (∃ m : ℕ, (fun f => lg s f - (γ * e) • f)^[m] c₀ = 0) → γ = 0 ∨ γ = 1 ∨ γ = 2 ∨ c₁ ∈ TwistedCoboundaries t) ∧
      (c₁ ∈ TwistedCoboundaries t → ∃ b ∈ PlaneCocycles (PlaneCharacter x 0 t), ∃ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, cf 0 0 0 ∘ b = c ∧ ActsOnCoefficients (lw d) b (f • (PlaneCharacter x 0 t - 1)))) : GeneratorValueData.IsGoodGeneratorPoint ⟨PlaneCharacter x a t ∘ z - 1, of (A ∘ z), of (B ∘ z)⟩ := by
  have zc {φ} (m : φ ∈ adX t) : φ ∘ Subtype.val ∈ ContinuousTwistedCocycles t := mem_continuousTwistedCocycles_iff₂.2 ⟨m.1.comp continuous_subtype_val, m.2.2⟩
  have ex {φ} (m : φ ∈ adX t) : Function.extend Subtype.val (φ ∘ Subtype.val) 0 = φ := funext fun y => (em (y ∈ U)).elim (fun o => ad_e1 _ ⟨y, o⟩) fun o => (ad_e0 _ o).trans (m.2.1 y o).symm
  have r {L M φ} (r : t4R x a t z L M) (m : φ ∈ adX t) : (L φ ∘ Subtype.val) ∘ z = c0 (of (M ∘ z)) *ᵥ ((φ ∘ Subtype.val) ∘ z) := funext fun i => (congrArg (L · (z i)) (ex m).symm).trans ((r _).2.1 _ (zc m))
  unfold GeneratorValueData.IsGoodGeneratorPoint
  simp only [t4_x0]
  refine ⟨fun o => t1 (K.2.2.2.1 t (fun i => sub_eq_zero.1 (congrFun o i)) ht), fun u o => ?_⟩
  obtain ⟨c, m, rfl⟩ := exists_cocycle_comp_eq_of_mu_eq_zero K ht o
  obtain ⟨g1, g2⟩ := g c m _ _ rfl rfl
  have m0 := ad_ex K.2.1 m
  have c1 : Function.extend Subtype.val c (0 : Q → ℂ_[p]) ∘ Subtype.val = c := funext (ad_e1 c)
  have r2 := r b1 m0
  rw [c1] at r2
  refine ⟨fun γ k q => (g1 γ ⟨k, ?_⟩).imp_right (.imp_right (.imp_right fun o => ?_)), fun o => ?_⟩
  · have (k : ℕ) : (fun f => lg s f - (γ * e) • f)^[k] (Function.extend Subtype.val c 0) ∈ adX t ∧ ((fun f => lg s f - (γ * e) • f)^[k] (Function.extend Subtype.val c 0) ∘ Subtype.val) ∘ z = e ^ k • (c0 (of (A ∘ z)) - γ • 1) ^ k *ᵥ (c ∘ z) := by
      induction k with
      | zero => exact ⟨m0, by simp [c1]⟩
      | succ k i =>
        rw [Function.iterate_succ_apply']
        refine ⟨sub_mem (log_mem_of_finiteOrderCharacter K.1 K.2.1 ht m1 i.1) (Submodule.smul_mem _ _ i.1), ?_⟩
        have := r a1 i.1
        rw [pow_succ' _ k, pow_succ' _ k, ← mulVec_mulVec, mul_smul e, ← mulVec_smul _ (e ^ k), ← i.2, sub_mulVec, ← this]
        exact funext fun j => by simp [lw, smul_mulVec, mul_sub, e0]; ring
    rw [← ex (this k).1, K.2.2.2.2.1 t _ (zc (this k).1) (by rw [(this k).2, q, smul_zero])]
    exact Function.extend_zero _
  · obtain ⟨w, o⟩ := Submodule.mem_span_singleton.1 o
    exact Submodule.mem_span_singleton.2 ⟨w, r2 ▸ congrArg (· ∘ z) o⟩
  obtain ⟨w, o⟩ := Submodule.mem_span_singleton.1 o
  obtain ⟨b, b2, f, b3, b4⟩ := g2 (Submodule.mem_span_singleton.2 ⟨w, sub_eq_zero.1 (K.2.2.2.2.1 t _ (sub_mem (Submodule.smul_mem _ w (mem_continuousTwistedCocycles_iff₂.2 ⟨(IsLocallyConstant.continuous ht).sub continuous_const, fun y v => by simp; ring⟩))
    (zc (logCombination_mem_of_finiteOrderCharacter K.1 K.2.1 ht m2 m0))) (sub_eq_zero.2 (o.trans r2.symm)))⟩)
  have q (i) : PlaneCharacter x 0 t (z i) - 1 = C (constantCoeff (PlaneCharacter x a t (z i) - 1)) := by simp [t4_e0 a]
  refine ⟨b ∘ z, f, congrArg (· ∘ z) b3, X_dvd_iff.2 ?_, fun i => X_dvd_iff.2 (Polynomial.ext fun k => PowerSeries.ext fun j => ?_)⟩
  · have := congrArg constantCoeff (((K.2.2.2.2.2 x 0 (t4_p0 n.1) t ht).1 _).2 ⟨b, b2, rfl⟩)
    rw [t4_mp, map_zero] at this
    rw [t4_mp]
    exact Eq.trans (congrArg (SurfaceGroupOuterActions.mu · _) (funext fun i => by simp [t4_e0 a])) this
  have := ((b1 (z i)).2.2.2 b b2 j k).symm.trans (b4 j k 0 (z i)).symm
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, Pi.sub_apply, Pi.one_apply, q, t4_c0, mul_comm, ← sub_eq_zero, ← polynomialPowerSeries_coeff_sub] at this
  simpa [cf, mulVec, dotProduct] using this
end ProPGrothendieck.SO.F
