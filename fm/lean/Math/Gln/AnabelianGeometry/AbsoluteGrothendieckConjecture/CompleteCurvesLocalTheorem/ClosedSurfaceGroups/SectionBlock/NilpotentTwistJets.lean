import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.GradedSenMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.TaylorSeries

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js
noncomputable section

theorem unipotent_polynomial_of_nilpotent {CC V : Type} [Field CC] [AddCommGroup V] [Module CC V] (N : Module.End CC V) {L : ℕ}
    (hN : N ^ L = 0) (e : ℕ → CC) (e0 : e 0 = 1) :
    Function.Injective (∑ i ∈ Finset.range L, e i • N ^ i : Module.End CC V) ∧
      ∀ n, N n = 0 → (∑ i ∈ Finset.range L, e i • N ^ i : Module.End CC V) n = n := by
  rcases L with _ | L
  · have h0 : ∀ v : V, v = 0 := fun v => by simpa using LinearMap.congr_fun hN v
    exact ⟨fun a b _ => (h0 a).trans (h0 b).symm, fun n _ => (h0 _).trans (h0 n).symm⟩
  rw [Finset.sum_range_succ', e0, pow_zero, one_smul]
  refine ⟨(Module.End.isUnit_iff _).1 (IsNilpotent.isUnit_add_one ?_) |>.1, fun n hn => ?_⟩
  · refine Commute.isNilpotent_sum (fun i _ => IsNilpotent.smul (IsNilpotent.pow_succ _ ⟨_, hN⟩) _) fun i j _ _ => ?_
    exact ((Commute.pow_pow_self N _ _).smul_left _).smul_right _
  · simp [LinearMap.sum_apply, pow_succ, hn]

theorem coeff_eq_mul_of_nilpotent_twist_mem {CC V : Type} [Field CC] [AddCommGroup V] [Module CC V] (Y : Submodule CC V) (N : Module.End CC V)
    (hNY : ∀ f ∈ Y, N f ∈ Y) {m L : ℕ} (x : Fin m → V) (hL : ∀ l, (N ^ L) (x l) ∈ Y)
    (hsp : Y ⊔ Submodule.span CC (Set.range x) = ⊤) (n : V) (hn : N n ∈ Y) :
    ∃ (κ : Type) (_ : Fintype κ) (b : κ → Fin m) (lam : κ → CC), n - ∑ t, lam t • x (b t) ∈ Y ∧
      ∀ (a : CC) (mu : κ → CC) (e : ℕ → CC), e 0 = 1 →
        ∑ t, mu t • ∑ i ∈ Finset.range L, e i • (N ^ i) (x (b t)) - a • n ∈ Y → ∀ t, mu t = a * lam t := by
  have hs : ∀ v, Y.mkQ v ∈ Submodule.span CC (Set.range fun l => Y.mkQ (x l)) := fun v => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hsp.ge (Submodule.mem_top (x := v)))
    have h1 := Submodule.mem_map_of_mem (f := Y.mkQ) hz
    rw [Submodule.map_span, ← Set.range_comp] at h1
    rwa [map_add, show Y.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).2 hy, zero_add]
  let N' : Module.End CC (V ⧸ Y) := Y.mapQ Y N hNY
  have h1 : ∀ i v, (N' ^ i) (Y.mkQ v) = Y.mkQ ((N ^ i) v) := fun i => by
    induction i with
    | zero => intro v; rfl
    | succ i ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  have h2 : N' ^ L = 0 := LinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := Y.mkQ_surjective v
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun CC).1 (hs v)
    rw [← hb, map_sum]
    exact Finset.sum_eq_zero fun l _ => by
      rw [map_smul, h1, show Y.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero _).2 (hL l), smul_zero]
  obtain ⟨κ, _, b, lam, hlam, huniq⟩ := exists_subfamily_unique_coefficients _ _ (hs n)
  refine ⟨κ, inferInstance, b, lam, (Submodule.Quotient.eq _).1 ?_, fun a mu e e0 h => huniq _ _ ?_⟩
  · change Y.mkQ _ = Y.mkQ _
    simp only [map_sum, map_smul, hlam]
  obtain ⟨h3, h4⟩ := unipotent_polynomial_of_nilpotent N' h2 e e0
  refine h3 ?_
  have h5 : Y.mkQ _ = Y.mkQ _ := (Submodule.Quotient.eq _).2 h
  rw [map_smul _ a, h4 _ ((h1 1 n).trans ((Submodule.Quotient.mk_eq_zero _).2 hn)), ← map_smul, ← h5]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h1]

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

def supJetKernel (k : ℕ) (Z : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)) :
    Submodule CC (Fin R → PowerSeries CC) := Z.restrictScalars CC ⊔ LinearMap.ker (vectorJetTruncation k)

theorem mem_supJetKernel_iff {k : ℕ} {Z : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} {f : Fin R → PowerSeries CC} :
    f ∈ supJetKernel k Z ↔ ∃ z ∈ Z, ∀ r, seriesVanishesToOrder k (f r - z r) := by
  rw [supJetKernel, Submodule.mem_sup]
  constructor
  · rintro ⟨z, hz, u, hu, rfl⟩
    exact ⟨z, hz, vanishingCoeffs_sub_of_truncation_eq (by rw [map_add, show vectorJetTruncation k u = 0 from hu, add_zero])⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨z, hz, f - z, by rw [LinearMap.mem_ker, map_sub, vectorJetTruncation_eq_of_seriesVanishesToOrder e, sub_self], add_sub_cancel _ _⟩

theorem map_mem_supJetKernel {k : ℕ} {Z : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)}
    (F : (Fin R → PowerSeries CC) → Fin R → PowerSeries CC)
    (h1 : ∀ f g r, F f r - F g r = F (f - g) r) (h2 : ∀ f, (∀ r, seriesVanishesToOrder k (f r)) → ∀ r, seriesVanishesToOrder k (F f r))
    (h3 : ∀ f ∈ Z, F f ∈ Z) {f : Fin R → PowerSeries CC} (hf : f ∈ supJetKernel k Z) : F f ∈ supJetKernel k Z := by
  obtain ⟨z, hz, e⟩ := mem_supJetKernel_iff.1 hf
  exact mem_supJetKernel_iff.2 ⟨F z, h3 z hz, fun r => by rw [h1]; exact h2 _ e r⟩

def rankOneBoundaryEnd (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p]) (y : Fin R → PowerSeries CC) :
    Module.End CC (Fin R → PowerSeries CC) where
  toFun v := dd β δ v • y
  map_add' v w := by simp [dd, add_mul, Finset.sum_add_distrib, add_smul]
  map_smul' a v := by simp [dd, ← Finset.smul_sum]

def vectorRestrictToSigma (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) : (Fin R → padicComplexPowerSeries p h) →+* (Fin R → PowerSeries CC) :=
  (restrictionToSigmaHom io β).compLeft (Fin R)

theorem vectorRestrictToSigma_apply (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (v : Fin R → padicComplexPowerSeries p h) :
    vectorRestrictToSigma io β v = fun r => onS io β (v r) := funext fun _ => restrictionToSigmaHom_apply _ _ _

theorem vectorRestrictToSigma_smul (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (a : padicComplexPowerSeries p h) (v : Fin R → padicComplexPowerSeries p h) :
    vectorRestrictToSigma io β (a • v) = onS io β a • vectorRestrictToSigma io β v := funext fun r => by
  simp only [vectorRestrictToSigma_apply, Pi.smul_apply, smul_eq_mul, onS_mul₂]

theorem vectorRestrictToSigma_C_smul (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (a : ℂ_[p]) (v : Fin R → padicComplexPowerSeries p h) :
    vectorRestrictToSigma io β ((MvPowerSeries.C a : padicComplexPowerSeries p h) • v) = io a • vectorRestrictToSigma io β v := by
  rw [vectorRestrictToSigma_smul, onS_C]
  exact funext fun r => (PowerSeries.smul_eq_C_mul _ _).symm

theorem vectorRestrictToSigma_mem_supJetKernel (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) {S : Set (Fin R → padicIntMvPowerSeries p h)}
    {Z : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} (hS : ∀ m ∈ S, (fun r => onZ io β (m r)) ∈ Z)
    {k : ℕ} {u : Fin R → padicComplexPowerSeries p h} (hu : ClosedSurfaceClasses.VanishesToOrderModuloSpan p S 1 k u) : vectorRestrictToSigma io β u ∈ supJetKernel k Z := by
  obtain ⟨n, f, m, hm, e⟩ := hu
  refine mem_supJetKernel_iff.2 ⟨∑ i, onS io β (f i) • fun r => onZ io β (m i r),
    Z.sum_mem fun i _ => Z.smul_mem _ (hS _ (hm i)), fun r => ?_⟩
  have h1 := onS_Z io β (k := k) (e r)
  simp only [← restrictionToSigmaHom_apply, map_sub, map_sum, map_mul, ClosedSurfaceClasses.vectorAtPoint, TransportRankOne.Res.shift_one_eq_self] at h1
  simp only [vectorRestrictToSigma_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, onZ, ← restrictionToSigmaHom_apply]
  exact h1

theorem vectorRestrictToSigma_nil_iterate (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p])
    (hth : ∀ a, onZ io β (th p a) = es (β a)) {la : padicComplexPowerSeries p h} (hla : onS io β la = 0) (y : Fin R → padicComplexPowerSeries p h) :
    (∀ v, vectorRestrictToSigma io β (ClosedSurfaceClasses.dz p δ 1 v • y) = rankOneBoundaryEnd β δ (vectorRestrictToSigma io β y) (vectorRestrictToSigma io β v)) ∧ ∀ i v,
      vectorRestrictToSigma io β ((ClosedSurfaceClasses.Nil p δ 1 la y)^[i] v) = (rankOneBoundaryEnd β δ (vectorRestrictToSigma io β y) ^ i) (vectorRestrictToSigma io β v) := by
  have h1 : ∀ v, vectorRestrictToSigma io β (ClosedSurfaceClasses.dz p δ 1 v • y) = rankOneBoundaryEnd β δ (vectorRestrictToSigma io β y) (vectorRestrictToSigma io β v) := fun v => by
    rw [vectorRestrictToSigma_smul]
    refine (congrArg (· • vectorRestrictToSigma io β y) ?_ : _ = dd β δ (vectorRestrictToSigma io β v) • vectorRestrictToSigma io β y)
    simp only [ClosedSurfaceClasses.dz, TransportRankOne.Res.shift_one_eq_self, dd, vectorRestrictToSigma_apply, ← hth, onZ, ← restrictionToSigmaHom_apply, map_sum, map_mul, map_sub,
      map_one]
    rfl
  refine ⟨h1, fun i => ?_⟩
  induction i with
  | zero => intro v; rfl
  | succ i ih =>
    intro v
    rw [Function.iterate_succ_apply, ih, pow_succ, Module.End.mul_apply, ClosedSurfaceClasses.Nil, map_sub, h1, vectorRestrictToSigma_smul, hla,
      zero_smul, sub_zero]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
