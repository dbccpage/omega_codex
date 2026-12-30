import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B Topology Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring T.KK}
  {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {W : ResidueDisc₂ T.KK} {s x : T.KK} {t : Y.Q →* Y.Q}
theorem lead_logDeriv_parameter_of_firstCusp_residue (X : d0K T v D W s x t) (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (c : AreCuspPlaces T S V)
    (m1 : ∀ i k W, IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V i) → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V k) → k = i) (z0 : PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W.W (V 0)) (re : RetractsOnUnramifiedPart S t)
    (un : ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → IsParameterAt (fx (Qb p) T.af U) W.W s) (rc : ClassesWithTwoPoles₂) (b0 : A.P.B0) (a0 : A.P.A0) (lu : ProPGrothendieck.CurveTowers.T.K.SmoothLayersFormModPower) (ri : PassageToBoundary) :
    ∃ u : ℤ_[p], ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → HoldsNearBoundary T W s fun w => ∀ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e → (∀ q (d : U.toSubgroup), d = cu S 0 q → (p : ℤ_[p]) ∣ (e d).toAdd - u) →
      IsLeadApproximation T w D ζ e (D s / s) (w (D s / s)) := by
  obtain ⟨y, hy, ey⟩ : ∃ y, y ∈ W.W ∧ (y = x ∨ y = x⁻¹) := (W.W.mem_or_inv_mem x).elim (fun h => ⟨x, h, .inl rfl⟩) fun h => ⟨x⁻¹, h, .inr rfl⟩
  obtain ⟨U₀, y₀, β, b', R1, R2, R2', R3, R4, R5, R6⟩ := exists_class_simple_pole_unit_residue X hz c m1 z0 re un rc b0 hy ey
  have cI : ∀ i q, cu S i q ∈ DistinguishedElements T v := fun i q => X.tk.le (re.2.2.1 i q)
  have smx : IsSmoothWithCoordinate v D (fx (Qb p) T.af ⊤) x := (X.gd ⊤ (Set.subset_univ _)).1
  obtain ⟨sms, vds⟩ := disc_parameter_abv_derivation_eq Y.odd X.na X.vc smx X.dk
  rw [X.dx, map_one] at vds
  have cm := (lu p Y T v D ζ ⊤ x X.na X.vc hz smx).2.1
  obtain ⟨A1, A2⟩ := ri p Y T v D ζ ⊤ s X.na X.vc hz sms W X.dk fun d _ a => X.iv d a
  have Fa := (A2 ⊤ le_rfl).1 (fun u _ => ⟨1, X.tk.le (one_mem t.ker), trivial⟩) x smx (5 / 4) (by rw [X.dx, map_one]; norm_num)
  have Fb := (A1 (D s)⁻¹).1 (5 / 4) (by rw [map_inv₀, vds]; norm_num)
  have Fc := (A1 _).1 1 R6
  refine ⟨β, fun U iU => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U ⊓ U₀).isOpen (one_mem _)
  let U' : OpenSubgroup Y.Q := ⟨N.toSubgroup ⊔ t.ker, Subgroup.isOpen_mono le_sup_left N.isOpen⟩
  have nU : U'.toSubgroup.Normal := (inferInstance : (N.toSubgroup ⊔ t.ker).Normal)
  have leU : U'.toSubgroup ≤ (U ⊓ U₀).toSubgroup := sup_le hN fun q hq => ⟨iU (X.tk.le hq), R1 (X.tk.le hq)⟩
  have i' : DistinguishedElements T v ⊆ U' := fun q hq => (le_sup_right : t.ker ≤ N.toSubgroup ⊔ t.ker) (X.tk.ge hq)
  unfold HoldsNearBoundary at Fa Fb Fc ⊢
  filter_upwards [Fa, Fb, Fc, self_mem_nhdsWithin] with ρ ha hb hc ρ1 ϖ w hϖ h e ce he
  obtain ⟨q, h', cn⟩ := exists_translate_circle_over_disc X.na X.vc X.dk ρ1 h
  obtain ⟨-, s'', sm, f1⟩ := ha ϖ _ hϖ h'
  let φ : U'.toSubgroup →* U.toSubgroup := MonoidHom.mk' (fun d => ⟨q * d.1 * q⁻¹, (leU (nU.conj_mem d.1 d.2 q)).1⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  have cφ : Continuous φ := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have L := lead_logDeriv_parameter_of_residue X hz c m1 z0 cI un a0 lu hy ey R2 R2' R3 R4 R5 ρ1 h' cn sm f1 (hb ϖ _ hϖ h') (hc ϖ _ hϖ h') U' i' (fun a m => (leU m).2) (e.comp φ) (ce.comp cφ) fun q' d hd =>
    he (q * q') (φ d) (by show q * d.1 * q⁻¹ = _; rw [hd]; simp [cu, mul_assoc])
  have fq : ∀ a ∈ fx (Qb p) T.af ⊤, T.af q a = a := fun a m => (tower_mem_fixedField_iff T ⊤ a).1 m q trivial
  have mξ : D s / s ∈ fx (Qb p) T.af ⊤ := div_mem (sms.2.2.2.2 s X.dk.2.1.1).1 X.dk.2.1.1
  refine ⟨ce, L.2.mono fun m a y' k' => ?_⟩
  have := a (T.af q⁻¹ y') ⟨by simpa using k'.1, fun d => by
    have e1 := congrArg (T.af q⁻¹) (k'.2 (φ d))
    have e2 : T.af q⁻¹ (T.af (φ d).1 y') = T.af d.1 (T.af q⁻¹ y') := by
      rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
      congr 2
      show q⁻¹ * (q * d.1 * q⁻¹) = _
      group
    rw [e2, Algebra.smul_def, map_mul, T.lin.1, ← Algebra.smul_def] at e1
    exact e1⟩
  change w (T.af q _) < w (T.af q _) at this
  have e3 : T.af q (T.af q⁻¹ y') = y' := by rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
  rwa [fq _ mξ, map_sub, fq _ mξ, map_div₀, map_mul, map_pow, map_natCast, ← cm q trivial, e3] at this
end ProPGrothendieck.CurveTowers.W
