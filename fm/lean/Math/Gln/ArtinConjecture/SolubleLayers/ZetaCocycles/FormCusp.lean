import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Form
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
noncomputable section
namespace ArtinSoluble.Z.Form
open Polynomial Filter Matrix
variable {K : IntermediateField ℚ Qb} [NumberField K] {n : ℕ}

namespace FC
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LF} {U V T : WD x n} {y : Fin n → ℂ}

theorem llc : LocalCorrespondence.LLC := RegularReciprocity.LocalGlobal₂.locSan.1
theorem exists_frob (x : LF) : ∃ Φ : x.W, deg Φ = -1 := (llc.2.1.1 x).2.2
theorem one_lt_q (x : LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
theorem q_ne (x : LF) : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (one_lt_q x).ne_bot
theorem iso_refl (V : WD x n) : V.Iso V := ⟨1, by simp⟩
theorem iso_trans : U.Iso V → V.Iso T → U.Iso T := fun ⟨X, a, b⟩ ⟨Y, c, d⟩ =>
  ⟨Y * X, (SemiconjBy.mul_left c.symm a.symm).symm, fun w => (SemiconjBy.mul_left (d w).symm (b w).symm).symm⟩
theorem iso_symm : U.Iso V → V.Iso U := fun ⟨X, a, b⟩ =>
  ⟨X⁻¹, (SemiconjBy.units_inv_symm_left a.symm).symm, fun w => (SemiconjBy.units_inv_symm_left (b w).symm).symm⟩

theorem mem_inv : y ∈ V.inv ↔ ∀ w, deg w = 0 → V.ρ w *ᵥ y = y := by
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem mem_inertiaInvariants_ker_monodromy₂ : y ∈ V.inertiaInvariantsKerMonodromy ↔ (∀ w, deg w = 0 → V.ρ w *ᵥ y = y) ∧ V.N *ᵥ y = 0 := mem_inv.and .rfl
theorem act_congr (h : y ∈ V.inv) {a b : x.W} (e : deg a = deg b) : V.ρ a *ᵥ y = V.ρ b *ᵥ y := by
  rw [← mul_inv_cancel_left b a, map_mul, ← mulVec_mulVec, mem_inv.1 h (b⁻¹ * a) (neg_add_eq_zero.2 e.symm)]
theorem stable (Φ : x.W) (h : y ∈ V.inertiaInvariantsKerMonodromy) : V.ρ Φ *ᵥ y ∈ V.inertiaInvariantsKerMonodromy := by
  refine mem_inertiaInvariants_ker_monodromy₂.2 ⟨fun w hw => ?_, ?_⟩
  · rw [mulVec_mulVec, ← map_mul]; exact act_congr h.1 (add_eq_right.2 hw)
  · simpa only [smul_mulVec, ← mulVec_mulVec, (mem_inertiaInvariants_ker_monodromy₂.1 h).2, mulVec_zero, smul_eq_zero, nrm, Complex.cpow_eq_zero_iff,
      q_ne, false_and, false_or] using congrArg (· *ᵥ y) (V.rel Φ).symm

def frob (V : WD x n) (Φ : x.W) : Module.End ℂ V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict fun _ => stable Φ
theorem frob_val (Φ : x.W) (y : V.inertiaInvariantsKerMonodromy) : (frob V Φ y).1 = V.ρ Φ *ᵥ y := rfl

theorem linv_eq_det_one_sub_frobenius (V : WD x n) (Φ : x.W) (s : ℂ) : V.WeilDeligneLFactorInv Φ s = LinearMap.det (1 - (x.q : ℂ) ^ (-s) • frob V Φ) := by
  rw [WD.WeilDeligneLFactorInv, detOn, dif_pos fun a ha => by
    simpa [sub_mulVec, smul_mulVec] using sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem ((x.q : ℂ) ^ (-s)) (stable Φ ha))]
  exact congrArg _ (LinearMap.ext fun y => Subtype.ext (by simp [frob_val]))

theorem det_tw (X : GL (Fin n) ℂ) {c : x.W → ℂ} (hN : U.N * X.val = X.val * V.N)
    (hX : ∀ w, U.ρ w * X.val = c w • (X.val * V.ρ w)) (hc : ∀ w, deg w = 0 → c w = 1) {Φ' Φ : x.W} (d : deg Φ' = deg Φ)
    (t : ℂ) : LinearMap.det (1 - t • frob U Φ') = LinearMap.det (1 - (t * c Φ) • frob V Φ) := by
  let e := (GeneralLinearGroup.toLin X).toLinearEquiv
  have he : ∀ y, e y = X.val *ᵥ y := fun _ => rfl
  have h1 : ∀ y, U.N *ᵥ e y = e (V.N *ᵥ y) := by simp [he, hN]
  have h2 : ∀ w y, U.ρ w *ᵥ e y = c w • e (V.ρ w *ᵥ y) := by simp [he, hX, smul_mulVec]
  let f := e.ofSubmodules V.inertiaInvariantsKerMonodromy U.inertiaInvariantsKerMonodromy (by
    ext y
    obtain ⟨y, rfl⟩ := e.surjective y
    simp +contextual [mem_inertiaInvariants_ker_monodromy₂, h1, h2, hc])
  rw [← LinearMap.det_conj _ f]
  refine congrArg _ (LinearMap.ext (f.surjective.forall.2 fun y => ?_))
  have : frob U Φ' (f y) = c Φ • f (frob V Φ y) := Subtype.ext ((act_congr (f y).2.1 d).trans (h2 Φ y))
  simp [this, mul_smul]

theorem exists_poly (V : WD x n) (Φ : x.W) (c : ℂ) : ∃ H : ℂ[X], ∀ t, H.eval t = LinearMap.det (1 - (t * c) • frob V Φ) := by
  let b := Module.finBasis ℂ V.inertiaInvariantsKerMonodromy
  refine ⟨(c • LinearMap.toMatrix b b (frob V Φ)).charpolyRev, fun t => ?_⟩
  rw [← LinearMap.det_toMatrix b, charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  simp only [map_sub, map_one, map_smul, LinearMap.toMatrix_one]
  congr 2; ext i j; simp; ring

theorem cusp_eq_of_satake_eventually_eq₂ {P Q : AutomorphicRepresentationsGL.Cusp K (Fin n)} (n0 : 0 < n) (h : ∀ᶠ v in cofinite, RamanujanSelberg.satR P v = RamanujanSelberg.satR Q v) : P = Q := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => P) (fun _ => Q) (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n P).unr, (LocalHarmonicAnalysis.flathAll K n Q).unr] with v e a b
    obtain ⟨-, l, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n P v
    obtain ⟨-, l', s', t'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n Q v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u

theorem link {P : AutomorphicRepresentationsGL.Cusp K (Fin n)} (n0 : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (c : RamanujanSelberg.IsCuspForm φ)
    (h : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR P v)) : RamanujanSelberg.Link φ P := by
  obtain ⟨Q, -, l⟩ := RamanujanSelberg.down K ⟨n, n0, φ, c⟩
  rwa [cusp_eq_of_satake_eventually_eq₂ n0 (h.mono fun v s => ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n φ Q v l).1 _ s).2)] at l

theorem up (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (u : P.Unitary) (n0 : 0 < n) : ∃ φ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR P v)) ∧ ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ φ (P.inf σ) := by
  obtain ⟨⟨m, _, φ, c⟩, rfl : m = n, s, i⟩ := RamanujanSelberg.up K ⟨⟨n, P⟩, n0, u⟩
  exact ⟨φ, c, (LocalHarmonicAnalysis.flathAll K _ P).unr.mono fun v h => s v (h _ (RamanujanSelberg.satakeLocalComponentProperties_holds K _ P v).2.1), i⟩
end FC
open FC

structure IsCusp (π : Form) (P : AutomorphicRepresentationsGL.Cusp π.K (Fin π.f.n)) : Prop where
  unitary : P.Unitary
  sat : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v π.f.φ (RamanujanSelberg.satR P v)

theorem exists_isCusp (π : Form) : ∃ P, π.IsCusp P := by
  obtain ⟨P, u, l⟩ := RamanujanSelberg.down π.K π.f
  exact ⟨P, u, π.sph.mono fun v ⟨a, s⟩ => ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ P v l).1 _ s).2 ▸ s⟩

@[reducible] def ofCusp (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (u : P.Unitary) (o : Odd n) (x : ℝ) (wts : (K →+* ℂ) → Finset ℤ)
    (h : ∀ σ, P.inf σ = (wts σ).val.map fun k : ℤ => (k : ℂ) - x) : Form where
  K := K
  f := ⟨n, o.pos, _, (up P u o.pos).choose_spec.1⟩
  x := x
  odd := o
  sph := (up P u o.pos).choose_spec.2.1.mono fun _ s => ⟨_, s⟩
  weights := wts
  inf σ := ⟨_, (up P u o.pos).choose_spec.1, .of_forall fun _ _ => id, h σ ▸ (up P u o.pos).choose_spec.2.2 σ⟩

theorem isCusp_ofCusp (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (u o x wts h) : (ofCusp P u o x wts h).IsCusp P :=
  ⟨u, (up P u o.pos).choose_spec.2.1⟩

variable {π : Form} {P : AutomorphicRepresentationsGL.Cusp π.K (Fin π.f.n)} {w : RamanujanSelberg.Pl π.K} {V V' : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n} {Φ : (LocalCorrespondence.lf w).W}

theorem IsCusp.inf (h : π.IsCusp P) (σ) : P.inf σ = (π.weights σ).val.map fun k : ℤ => (k : ℂ) - π.x := by
  obtain ⟨ψ, c, s, i⟩ := π.inf σ
  exact (link π.f.pos c (by filter_upwards [s, h.sat] with v a b using a _ b)).2 _ _ i

theorem IsPar.unique (h : π.IsPar w V) (h' : π.IsPar w V') : V.Iso V' := by
  obtain ⟨a, ε, r, σ, L, l, i⟩ := h
  obtain ⟨a', ε', r', σ', L', l', i'⟩ := h'
  exact iso_trans (iso_symm i) (iso_trans ((L.2.2.inj _ _ _ _).1 (((RegularReciprocity.LocalGlobal₂.locSan.2 π.K w).1 π.f π.sph).2 _ _ l l'))
    (iso_trans (llc.2.2.2.2.2.1 _ _ _ _ _ _ L L' _ _ _) i'))

theorem IsCusp.par (h : π.IsCusp P) {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (w : RamanujanSelberg.Pl π.K) :
    ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) π.f.n, AutomorphicRepresentationsGL.IsIsomorphicRep (RegularReciprocity.WeilDeligneComparison₂.underlyingRep₂ σ) (P.loc w) ∧ ∀ V, π.IsPar w V ↔ (r _ _ σ).Iso V := by
  obtain ⟨σ, l⟩ := ((RegularReciprocity.LocalGlobal₂.locSan.2 π.K w).1 π.f π.sph).1
  exact ⟨σ, RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds π.f.pos π.sph l P (link π.f.pos π.f.cusp h.sat),
    fun V => ⟨IsPar.unique ⟨a, ε, r, σ, L, l, iso_refl _⟩, fun i => ⟨a, ε, r, σ, L, l, i⟩⟩⟩

theorem exists_isPar (π : Form) (w : RamanujanSelberg.Pl π.K) : ∃ V, π.IsPar w V := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨σ, l⟩ := ((RegularReciprocity.LocalGlobal₂.locSan.2 π.K w).1 π.f π.sph).1
  exact ⟨_, a, ε, r, σ, L, l, iso_refl _⟩

theorem IsPar.euler_spec (h : π.IsPar w V) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = V.WeilDeligneLFactorInv Φ (s + π.x) := by
  obtain ⟨H, hH⟩ := exists_poly V Φ (((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ))
  obtain ⟨U, Ψ, hU, hΨ, e⟩ := Classical.epsilon_spec (p := fun H : ℂ[X] => ∃ V Φ, π.IsPar w V ∧ LocalCorrespondence.LF.deg Φ = -1 ∧
    ∀ s : ℂ, H.eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = V.WeilDeligneLFactorInv Φ (s + π.x))
    ⟨H, V, Φ, h, hΦ, fun s => by rw [hH, linv_eq_det_one_sub_frobenius, neg_add, Complex.cpow_add _ _ (q_ne _)]⟩
  obtain ⟨X, a, b⟩ := h.unique hU
  refine (e s).trans ?_
  rw [linv_eq_det_one_sub_frobenius, linv_eq_det_one_sub_frobenius, det_tw X (c := fun _ => 1) a (by simpa only [one_smul] using b) (fun _ _ => rfl)
    (hΨ.trans hΦ.symm), mul_one]

theorem IsPar.eval_euler (h : π.IsPar w V) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (t : ℂ) :
    (π.euler w).eval t = LinearMap.det (1 - (t * ((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ)) • frob V Φ) := by
  obtain ⟨H, hH⟩ := exists_poly V Φ (((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ))
  rw [← hH]
  refine congrArg _ (eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (Nat.cast_injective.comp (Nat.pow_right_injective (one_lt_q (LocalCorrespondence.lf w)))) fun m => ?_))
  have := h.euler_spec hΦ (-m)
  rw [linv_eq_det_one_sub_frobenius, neg_add, Complex.cpow_add _ _ (q_ne _), ← hH] at this
  simpa using this

end ArtinSoluble.Z.Form
