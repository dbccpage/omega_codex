import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.EigenclassPairing
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.HarmonicCochainEigenvectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.HeckeStable
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.ClassMap
noncomputable section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
namespace ArtinSoluble.X.F3
namespace Pair
open AutomorphicCohomology AutomorphicCohomology.ConjugateStarOnVectors AutomorphicCohomology.ConjugateStarInnerProduct AutomorphicCohomology.CompactSupportRepresentative AutomorphicCohomology.WeakSolutionFixedForm
open LocallySymmetricDeRham (Cusps latticeImage OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.ConjugateHodgeStar (dl dualLevel_dualLevel openLev_dl)

theorem exists_average {H Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup Y] [Module ℂ Y]
    (π : Representation ℂ H Y) {K : Subgroup H} (hK : IsCompact (K : Set H)) {P : Submodule ℂ Y} {z : Y} (hz : ∀ u, π u z ∈ P)
    (sm : ∀ᶠ u in 𝓝 1, π u z = z) :
    ∃ y ∈ P, (∀ u ∈ K, π u y = y) ∧ ∀ l : Y →+ ℂ, (∀ u ∈ K, l (π u z) = l z) → (l y = 0 ↔ l z = 0) := by
  have := isCompact_iff_compactSpace.1 hK
  have lc : IsLocallyConstant (π · z) := (IsLocallyConstant.iff_eventually_eq _).2 fun u =>
    (((continuous_const.mul continuous_id).tendsto' u 1 (inv_mul_cancel u)).eventually sm).mono fun v (e : π (u⁻¹ * v) z = z) => by
      simpa using congrArg (π u) e
  obtain ⟨s, hs⟩ := (lc.comp_continuous (continuous_subtype_val (p := (· ∈ (K : Set H))))).range_finite.exists_finset
  have st (u) (hu : u ∈ K) (v) (hv : v ∈ s) : π u v ∈ s := by
    obtain ⟨k, rfl⟩ := (hs v).1 hv
    exact (hs _).2 ⟨⟨u * k, K.mul_mem hu k.2⟩, by simp⟩
  refine ⟨∑ v ∈ s, v, P.sum_mem fun v hv => ?_, fun u hu => ?_, fun l hl => ?_⟩
  · obtain ⟨k, rfl⟩ := (hs v).1 hv; exact hz k
  · rw [map_sum]
    exact Finset.sum_nbij' (π u) (π u⁻¹) (st u hu) (st _ (K.inv_mem hu)) (by simp) (by simp) fun _ _ => rfl
  · rw [map_sum, Finset.sum_eq_card_nsmul (b := l z) fun v hv => by obtain ⟨k, rfl⟩ := (hs v).1 hv; exact hl k k.2]
    simp [Finset.ne_empty_of_mem ((hs _).2 ⟨⟨1, K.one_mem⟩, rfl⟩)]

variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {b c c' c'' : Frm G Gf ι δ} {k : ℕ}

variable (g c) in
structure Tame : Prop where
  cont : Continuous c
  bdd : IsBoundedForm c
  inv : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x

def move (u : Gf) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x => c (x * (1, u))

theorem move_apply (u x) : move u c x = c (x.1, x.2 * u) := congrArg c (Prod.ext (mul_one _) rfl)

theorem hecke_induction₂ {P : (Frm G Gf ι δ → Frm G Gf ι δ) → Prop} (t : MonoidAlgebra ℂ Gf) (zero : P fun _ => 0)
    (step : ∀ (s : ℂ) u F, P F → P fun c => s • move u c + F c) : P (heckeActionForm t) := by
  suffices ∀ F, P F → P fun c => heckeActionForm t c + F c by simpa using this _ zero
  induction t using MonoidAlgebra.induction_linear with
  | zero => intro F h; convert h using 1; funext c x; simp [heckeActionForm]
  | add s t hs ht => intro F h; convert hs _ (ht F h) using 1; funext c x; simp [heckeActionForm, add_assoc]
  | single u s => intro F h; convert step s u F h using 1; funext c x; simp [heckeActionForm, ArithmeticGroupCohomology.transl_single, move_apply]

namespace Tame
theorem zero : Tame g (0 : Frm G Gf ι δ) := ⟨continuous_const, ⟨0, by simp⟩, by simp⟩

theorem lin (h : Tame g c) (h' : Tame g c') (s : ℂ) : Tame g (s • c + c') := by
  obtain ⟨B, hB⟩ := h.bdd
  obtain ⟨B', hB'⟩ := h'.bdd
  exact ⟨(h.cont.const_smul s).add h'.cont, ⟨‖s‖ * B + B', fun x =>
    norm_add_le_of_le ((norm_smul_le s _).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg s))) (hB' x)⟩,
    fun γ m x => by simp [h.inv γ m, h'.inv γ m]⟩

protected theorem move (h : Tame g c) (u) : Tame g (move u c) :=
  ⟨h.cont.comp (continuous_id.mul continuous_const), h.bdd.imp fun _ h _ => h _, fun γ m x => by simp only [move, mul_assoc, h.inv γ m]⟩

theorem left (hb : Tame g b) (h : Tame g c) (h' : Tame g c') (s : ℂ) : formInnerProduct g (s • c + c') b = s * formInnerProduct g c b + formInnerProduct g c' b :=
  formInnerProduct_smul_add_left_of_hasBoundedPairing s (pi2_of_bdd h.1 hb.1 h.2 hb.2) (pi2_of_bdd h'.1 hb.1 h'.2 hb.2)

theorem right (hb : Tame g b) (h : Tame g c) (h' : Tame g c') (s : ℂ) : formInnerProduct g b (s • c + c') = conj s * formInnerProduct g b c + formInnerProduct g b c' := by
  rw [formInnerProduct_conj_symm₂, hb.left h h', map_add, map_mul, ← formInnerProduct_conj_symm₂, ← formInnerProduct_conj_symm₂]

theorem sub (hb : Tame g b) (h : Tame g c) (h' : Tame g c') : formInnerProduct g (c - c') b = formInnerProduct g c b - formInnerProduct g c' b := by
  simpa [neg_add_eq_sub] using hb.left h' h (-1)

theorem inner_move_move₂ (h : Tame g c) (h' : Tame g c') (u) : formInnerProduct g (move u c) (move u c') = formInnerProduct g c c' := by
  obtain ⟨a, ha⟩ := g.e.surjective (1, u)
  have fd := g.hD.preimage_of_equiv (measurePreserving_mul_right g.μ a).quasiMeasurePreserving (e := id) Function.bijective_id
    fun γ x => mul_assoc γ.1 x a
  refine (g.hD.setIntegral_eq fd fun γ x => ?_).trans
    (.trans ?_ ((measurePreserving_mul_right g.μ a).setIntegral_preimage_emb (MeasurableEquiv.mulRight a).measurableEmbedding _ _))
  · have m : g.e γ.1 ∈ latticeImage g := ⟨_, γ.2, rfl⟩
    rw [show γ • x = γ.1 * x from rfl, map_mul, (h.move u).inv _ m, (h'.move u).inv _ m]
  · simp only [move, map_mul g.e, ha]
end Tame

variable {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ} {y : M.Y}

variable (w L i h) in
structure Data : Prop where
  groupCondition : HasCompactOpenSubgroupBasis Gf
  auxiliaryHypothesis₆ : g.SmoothedCuspFormsBounded₃ S
  harm : AutomorphicCohomology.Harm w g M i
  rep : HarmonicRepresentatives w g i h
  lev : OpenLev L
  cpt : IsCompact (L.K : Set Gf)
  triv : ∀ u, (L.χ u : ℂ) = 1
  cusps : ∃ (Kf m : _) (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormRapidDecay g C ∧ L.K ≤ Kf

variable (w g L k c) in
def Cpt : Prop := AutomorphicCohomology.Form w (latticeImage g) L c ∧ HasFormDegree k c ∧ dExt w c = 0 ∧ HasCompactSupportModLattice (latticeImage g) c

namespace Data
variable (H : Data w L i h)
include H

theorem facts : (∀ y, IsBoundedForm (h y) ∧ ∀ Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormRapidDecay g C → AutomorphicCohomology.Dec C (h y)) ∧ (∀ y Z, IsBoundedForm (rightDerivative S Z (h y))) ∧
    (∀ y, IsIsotypicVector L M y → AutomorphicCohomology.Form w (latticeImage g) L (h y)) ∧ (∀ t y, h (M.π.asAlgebraHom t y) = heckeActionForm t (h y)) ∧
    ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ ∀ y, formSmoothing w g.μG Φ (h y) = h y := by
  obtain ⟨EA, -, CA, -, SM, -, -, -, HR, -⟩ := id deRhamInputs_holds
  obtain ⟨h₀, r, bd, dR, ⟨V, o, kV, fx⟩, -, iso, hk, -⟩ := HR EA CA SM G A ι κ Gf δ S w H.groupCondition g M i H.auxiliaryHypothesis₆ H.harm
  obtain rfl : h = h₀ := LinearMap.ext fun y => funext₂ fun x P => congrFun (LocallySymmetricDeRham.ConjugateHodgeStar.repr_uniq g (H.rep.rep y P) (r.rep y P)) x
  have := g.hG
  obtain ⟨Φ, hΦ, s⟩ := (EA.1 G A ι κ S g.μG inferInstance inferInstance).1 V o kV
  exact ⟨bd, dR, fun y => (iso L y).1, hk, Φ, hΦ, fx Φ hΦ s⟩

theorem tame (y) : Tame g (h y) := by
  choose φ _ e using H.rep.rep y
  refine ⟨continuous_pi fun p => ?_, (H.facts.1 y).1, ?_⟩
  · exact ((φ p).2.1.comp g.e.symm.continuous).congr fun x => (e p _).trans (congrArg (h y · p) (g.e.apply_symm_apply x))
  · rintro _ ⟨γ, m, rfl⟩ x
    obtain ⟨x, rfl⟩ := g.e.surjective x
    refine (congrArg _ (map_mul g.e γ x).symm).trans (funext fun p => ?_)
    exact (e p _).symm.trans (((φ p).2.2.1 γ m x).trans (e p x))

theorem tame_of {w : S.CoefficientSystem δ} {L} (o : OpenLev L) (f : AutomorphicCohomology.Form w (latticeImage g) L c) (s : HasCompactSupportModLattice (latticeImage g) c) : Tame g c := by
  have ct := cont_form deRhamInputs_holds.2.2.1 H.groupCondition o f
  obtain ⟨Q, hQ, s⟩ := s
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn ct.continuousOn
  refine ⟨ct, ⟨max B 0, fun x => ?_⟩, f.1.inv⟩
  by_cases e : c x = 0
  · simp [e]
  obtain ⟨γ, m, q, hq, rfl⟩ := s x e
  rw [f.1.inv γ m]; exact le_max_of_le_left (hB q hq)

theorem tame_cpt (hc : Cpt w g L c k) : Tame g c := H.tame_of H.lev hc.1 hc.2.2.2

theorem cpt_lin (hc : Cpt w g L c k) (hc' : Cpt w g L c' k) (s : ℂ) : Cpt w g L (s • c + c') k := by
  obtain ⟨f, d, z, Q, hQ, q⟩ := hc
  obtain ⟨f', d', z', Q', hQ', q'⟩ := hc'
  obtain ⟨a, b, -⟩ := (deRhamInputs_holds.2.2.1 G A ι κ Gf δ S w H.groupCondition _ L).1 c c' s f f'
  refine ⟨a, fun x p n => by simp [d x p n, d' x p n], by simp [b, z, z'], _, hQ.union hQ', fun x n => ?_⟩
  by_cases e : c x = 0
  · obtain ⟨γ, m, q, hq, e⟩ := q' x (by simpa [e] using n); exact ⟨γ, m, q, .inr hq, e⟩
  · obtain ⟨γ, m, q, hq, e⟩ := q x e; exact ⟨γ, m, q, .inl hq, e⟩

theorem compactSupport_hecke (hc : Cpt w g L c k) {t} (ht : t ∈ L.hecke) : Cpt w g L (heckeActionForm t c) k := by
  obtain ⟨a, b, -, s⟩ := ((deRhamInputs_holds.2.2.1 G A ι κ Gf δ S w H.groupCondition _ L).2.1 c hc.1).2.2.2.2.2.2.2.1 t ht
  refine ⟨a, hecke_induction₂ (P := fun F => HasFormDegree k (F c)) t (fun _ _ _ => rfl) fun s u F d x p n => ?_, ?_, s hc.2.2.2⟩
  · simp [move, d x p n, hc.2.1 _ p n]
  · rw [b, hc.2.2.1]; exact funext fun x => congrFun (map_zero (ArithmeticGroupCohomology.transl _ t)) x.2

theorem inner_harmonic_eq_zero_of_exact (hc : Cpt w g L c k) (ex : IsExactForm w (latticeImage g) L c) (hy : IsIsotypicVector L M y) (dy : HasFormDegree k (h y)) : formInnerProduct g c (h y) = 0 := by
  obtain ⟨⟨EX, ID, SP, -⟩, FLT, CA, FL, SM, CU, DE, -⟩ := id deRhamInputs_holds
  obtain ⟨bd, dR, iso, -⟩ := H.facts
  obtain ⟨Kf, m, C, hA, hK⟩ := H.cusps
  have := g.hG
  obtain ⟨st, s, hst⟩ := LocallySymmetricDeRham.ConjugateHodgeStar.star_of LocallySymmetricDeRham.star_holds ι
  obtain ⟨⟨w', hD⟩, -⟩ := FLT G A ι κ Gf δ S w H.groupCondition
  obtain ⟨V, o, kV, fx⟩ := fix_form (g := g) (w := w') EX SP ID SM H.groupCondition H.auxiliaryHypothesis₆
  obtain ⟨Φ, hΦ, sΦ⟩ := (EX G A ι κ S g.μG inferInstance inferInstance).1 V o kV
  have fy := iso y hy
  have ol := openLev_dl H.lev
  have f := J_form hD hst H.lev.1 fy
  have b0 := J_bdd (st := st) (bd y).1
  have b1 (Z) : IsBoundedForm (rightDerivative S Z (J st (h y))) := by
    rw [show rightDerivative S Z (J st (h y)) = J st (rightDerivative S Z (h y)) from funext (rightDerivative_J fy.2 Z)]; exact J_bdd (dR y Z)
  have c1 := J_closed hD hst fy.2 (H.rep.cl y).2
  have c2 := J_coclosed hD hst fy.2 (H.rep.cl y).1
  obtain ⟨β, fb, -, cb, clb, -, η, fη, dη⟩ := comp_rep CA FL SM CU DE H.groupCondition hΦ C ol hK f (J_phiModuleDegree hst dy) (J_dec C ((bd y).2 _ _ C hA))
    b0 b1 c1 c2 (fx _ _ ol f b0 b1 c1 c2 (repr_J st fun q => ⟨_, H.rep.rep y q⟩) Φ hΦ sΦ)
  have fc := J_form hD hst H.lev.1 hc.1
  have z1 : formInnerProduct g c (J stᵀ β) = 0 := by
    obtain ⟨α, fα, rfl⟩ := ex
    have := J_form (dual_symm hD) hst.tr ol.1 fb
    rw [dualLevel_dualLevel] at this
    rw [((CA G A ι κ Gf δ S w H.groupCondition _ L).2.2.2.2 g rfl H.lev).1 _ _ fα this (.inr (J_cpt cb)),
      J_coclosed (dual_symm hD) hst.tr fb.2 clb, formInnerProduct_zero_right]
  have z2 := ((CA G A ι κ Gf δ S w' H.groupCondition _ _).2.2.2.2 g rfl ol).1 _ _ fη fc (.inr (J_cpt hc.2.2.2))
  rwa [dη, J_coclosed hD hst hc.1.2 hc.2.2.1, formInnerProduct_zero_right,
    (H.tame_of ol fc (J_cpt hc.2.2.2)).sub ⟨cont_form CA H.groupCondition ol f, b0, f.1.inv⟩ (H.tame_of ol fb cb), formInnerProduct_conj_symm₂ (J st c),
    formInnerProduct_conj_symm₂ (J st c) β, formInnerProduct_J_left, formInnerProduct_J_left, J_tr hst, Complex.conj_conj, Complex.conj_conj, z1, sub_zero] at z2

theorem exists_cpt (hy : IsIsotypicVector L M y) (dy : HasFormDegree k (h y)) :
    ∃ c, Cpt w g L c k ∧ IsExactForm w (latticeImage g) L (h y - c) ∧ ∀ z, IsIsotypicVector L M z → formInnerProduct g c (h z) = formInnerProduct g (h y) (h z) := by
  obtain ⟨-, -, CA, FL, SM, CU, DE, -⟩ := id deRhamInputs_holds
  obtain ⟨bd, dR, iso, -, Φ, hΦ, fx⟩ := H.facts
  obtain ⟨Kf, m, C, hA, hK⟩ := H.cusps
  have := g.hG
  obtain ⟨T, hT⟩ := DE CA FL SM CU G A ι κ Gf δ S w H.groupCondition g.μG Φ hΦ _ L Kf m C hK H.lev 0
  obtain ⟨c, γ, f, d, v, fγ, bγ, e⟩ := hT _ k (iso y hy) dy ((bd y).2 _ _ C hA) fun _ x _ => congrFun (H.rep.cl y).1 x
  rw [Function.iterate_fixed (fx y)] at e
  have sm := SM G A ι κ Gf δ S w H.groupCondition g.μG
  have ca := CA G A ι κ Gf δ S w H.groupCondition (latticeImage g) L
  have f' := ((sm.1 Φ hΦ _ L).1 γ fγ).1
  have hc : Cpt w g L c k := ⟨f, d, by
    simpa [neg_add_eq_sub, ← e, (ca.2.1 _ f').2.2.1, H.rep.cl y] using (ca.1 _ _ (-1) (ca.2.1 _ f').1 (iso y hy)).2.1,
    (((CU G A ι κ Gf δ S w H.groupCondition _ Kf).2.2 m C).2.2 c f.1.inv).2 ⟨T, v⟩⟩
  refine ⟨c, hc, ⟨_, f', by simp [e]⟩, fun z hz => (sub_eq_zero.1 ?_).symm⟩
  rw [← (H.tame z).sub (H.tame y) (H.tame_cpt hc), e, sub_sub_cancel]
  exact sm.2.1 Φ hΦ g L rfl H.lev γ _ fγ bγ (iso z hz) (bd z).1 (dR z) (H.rep.cl z).2

theorem eq_zero (hy : IsIsotypicVector L M y) (e : formInnerProduct g (h y) (h y) = 0) : y = 0 :=
  have f := H.facts.2.2.1 y hy
  (map_eq_zero_iff h H.rep.inj).1 (((deRhamInputs_holds.2.2.1 G A ι κ Gf δ S w H.groupCondition _ L).2.2.2.2 g rfl H.lev).2 _
    ⟨f.1, fun y => (f.2 y).cont⟩ (sq_of_bdd (H.tame y).1 (H.tame y).2) e)

theorem inner_hecke_eq_zero (hc : Cpt w g L c k) {P : Submodule ℂ M.Y} (hP : ∀ y ∈ P, ∀ u, M.π u y ∈ P) {t}
    (ht : ∀ y ∈ P, IsIsotypicVector L M y → M.π.asAlgebraHom t y = 0) (hy : y ∈ P) : formInnerProduct g (heckeActionForm t c) (h y) = 0 := by
  have adj {c} (hc : Tame g c) (u y) : formInnerProduct g (move u c) (h (M.π u y)) = formInnerProduct g c (h y) := by
    rw [← hc.inner_move_move₂ (H.tame y) u]
    exact congrArg _ (funext fun x => by rw [H.rep.eqv, move_apply])
  obtain ⟨z, hz, e⟩ := hecke_induction₂ (P := fun F => ∃ z ∈ P, ∀ c, Tame g c → Tame g (F c) ∧ formInnerProduct g (F c) (h y) = formInnerProduct g c (h z)) t
    ⟨0, P.zero_mem, fun _ _ => ⟨.zero, by simp [formInnerProduct]⟩⟩ fun s u F ⟨z, hz, e⟩ =>
    ⟨_, P.add_mem (P.smul_mem (conj s) (hP y hy u⁻¹)) hz, fun c hc => ⟨(hc.move u).lin (e c hc).1 s, by
      rw [(H.tame y).left (hc.move u) (e c hc).1, map_add, map_smul, hc.right (H.tame _) (H.tame _), (e c hc).2, ← adj hc u (M.π _ y)]
      simp⟩⟩
  obtain ⟨x, hx, fix, av⟩ := exists_average M.π H.cpt (hP z hz)
    ((eventually_all.2 fun p => (((H.harm.range _).1 ⟨z, rfl⟩).2 p).1).mono fun u e =>
      H.harm.inj (funext fun p => (H.harm.eqv u z p).trans (e p)))
  have ix : IsIsotypicVector L M x := fun u => by rw [H.triv, one_smul, fix u u.2]
  have key {c} (hc : Tame g c) (f : AutomorphicCohomology.Form w (latticeImage g) L c) : formInnerProduct g c (h x) = 0 ↔ formInnerProduct g (heckeActionForm t c) (h y) = 0 := by
    rw [(e c hc).2]
    refine av (.mk' (fun y => formInnerProduct g c (h y)) fun a b => by simpa using hc.right (H.tame a) (H.tame b) 1) fun u hu => .trans ?_ (adj hc u z)
    exact congrArg (formInnerProduct g · _) (funext fun x => by rw [move_apply, f.1.lev ⟨u, hu⟩, H.triv, one_smul])
  have : x = 0 := H.eq_zero ix (by rw [key (H.tame x) (H.facts.2.2.1 x ix), ← H.facts.2.2.2.1, ht x hx ix]; simp [formInnerProduct])
  rw [← key (H.tame_cpt hc) hc.1, this, map_zero, formInnerProduct_zero_right]

variable {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} {cl : Frm G Gf ι δ → latticeCoefficientCohomology w (latticeImage g) a k} (hcl : ClMap w (latticeImage g) a k cl)
  (hy : IsIsotypicVector L M y) (dy : HasFormDegree k (h y)) (hc : Cpt w g L c k)
include hcl hy dy hc

theorem pair_congr (hc' : Cpt w g L c' k) (e : cl c = cl c') : formInnerProduct g c (h y) = formInnerProduct g c' (h y) := by
  have d := H.cpt_lin hc hc' (-1)
  have := H.inner_harmonic_eq_zero_of_exact d ((hcl.ker _ d.1 d.2.1 d.2.2.1).1 (by
    rw [hcl.lin _ _ _ hc.1 hc.2.1 hc.2.2.1 hc'.1 hc'.2.1 hc'.2.2.1, e, map_neg, map_one, neg_one_smul, neg_add_cancel])) hy dy
  rwa [(H.tame y).left (H.tame_cpt hc) (H.tame_cpt hc'), neg_one_mul, neg_add_eq_zero] at this

theorem pair_lin (hc' : Cpt w g L c' k) (hc'' : Cpt w g L c'' k) {s : ℂ} (e : cl c'' = algebraMap ℂ T s • cl c + cl c') :
    formInnerProduct g c'' (h y) = s * formInnerProduct g c (h y) + formInnerProduct g c' (h y) :=
  (H.pair_congr hcl hy dy hc'' (H.cpt_lin hc hc' s) (e.trans (hcl.lin _ _ _ hc.1 hc.2.1 hc.2.2.1 hc'.1 hc'.2.1 hc'.2.2.1).symm)).trans
    ((H.tame y).left (H.tame_cpt hc) (H.tame_cpt hc') s)

theorem pair_harm {z} (hz : IsIsotypicVector L M z) (dz : HasFormDegree k (h z)) (e : cl c = cl (h z)) : formInnerProduct g c (h y) = formInnerProduct g (h z) (h y) := by
  obtain ⟨b, hb, ex, p⟩ := H.exists_cpt hz dz
  refine (H.pair_congr hcl hy dy hc hb (e.trans (.symm ?_))).trans (p y hy)
  have fz := H.facts.2.2.1 z hz
  obtain ⟨f, d, -⟩ := (deRhamInputs_holds.2.2.1 G A ι κ Gf δ S w H.groupCondition _ L).1 _ _ (-1) hb.1 fz
  have := (hcl.ker _ f (fun x p n => by simp [dz x p n, hb.2.1 x p n]) (by rw [d, hb.2.2.1, (H.rep.cl z).1]; simp)).2
    (by rwa [neg_one_smul, neg_add_eq_sub])
  rwa [hcl.lin _ _ _ hb.1 hb.2.1 hb.2.2.1 fz dz (H.rep.cl z).1, map_neg, map_one, neg_one_smul, neg_add_eq_zero] at this

theorem pair_smul (hc' : Cpt w g L c' k) {P : Submodule ℂ M.Y} (hP : ∀ y ∈ P, ∀ u, M.π u y ∈ P) (θ : T →ₐ[ℂ] ℂ)
    (eig : ∀ y ∈ P, IsIsotypicVector L M y → ∀ t, M.π.asAlgebraHom (a.op t) y = θ t • y) (m : y ∈ P) {t : T} (e : cl c' = t • cl c) :
    formInnerProduct g c' (h y) = θ t * formInnerProduct g c (h y) := by
  rw [H.pair_lin hcl hy dy hc (H.compactSupport_hecke hc (a.mem (t - algebraMap ℂ T (θ t)))) hc' (s := θ t)
    (by rw [hcl.hk _ _ hc.1 hc.2.1 hc.2.2.1, ← add_smul, add_sub_cancel, e]), H.inner_hecke_eq_zero hc hP (fun y a b => by simp [eig y a b]) m, add_zero]

omit hcl hy dy hc in
theorem exists_part {Z} (hZ : g.π.IrrSub Z) (k : ℕ) : ∃ P : Submodule ℂ M.Y, (∀ y ∈ P, ∀ u, M.π u y ∈ P) ∧ (∀ y ∈ P, HasFormDegree k (h y)) ∧
    ∀ y, y ∈ (Submodule.pi Set.univ fun _ => Z).comap i ⊓ (⨅ (p : Finset ι × δ) (_ : p.1.card ≠ k), LinearMap.ker ((LinearMap.proj p).comp i)) ⊓
      (⨅ k : L.K, LinearMap.ker (M.π k.1 - (L.χ k : ℂ) • LinearMap.id)) ↔ y ∈ P ∧ IsIsotypicVector L M y := by
  refine ⟨_, ?_, ?_, fun y => Submodule.mem_inf.trans (and_congr_right' ((Submodule.mem_iInf _).trans (forall_congr' fun u => sub_eq_zero)))⟩ <;>
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_pi, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.proj_apply, H.harm.eqv]
  · exact fun y hy u => ⟨fun p m => hZ.1.2 _ _ (hy.1 p m), fun p n => by rw [hy.2 p n, map_zero]⟩
  · exact fun y hy x p n => congrFun (LocallySymmetricDeRham.ConjugateHodgeStar.repr_uniq g (H.rep.rep y p) (show LocallySymmetricDeRham.Repr g _ 0 from ⟨0, by rw [hy.2 p n, map_zero], fun _ => rfl⟩)) x

end Data
end Pair

open scoped ArtinGalois.ArchimedeanStandardDatum Matrix.Norms.Operator
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem Pair.data (hIn : ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath) {B} {D : ArtinGalois.Fam.Datum B} {Uw S A} (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {h}
    (hh : AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i h) : Pair.Data M.u.w (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.i h := by
  obtain ⟨⟨⟨-, -, -, -, -, hCohN, -⟩, -, hCusp, -⟩, -⟩ := hIn
  obtain ⟨oL, cL, kL, -⟩ := hCohN AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds D.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨C, F, hC⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 D.K M.n M.u.d M.u.lie
  exact ⟨M.u.groupStructure₃, M.u.symmetricSpaceStructure, M.u.harm, hh, oL, cL, ArtinGaloisProofs.c3.lev_chi M, _, _, C, hC.dec, kL⟩

theorem harmonic_compactSupport_pairing : ArtinGalois.HarmonicCochainModel.CompactSupportHarmonicPairing := by
  intro hIn B D Uw S A M k cl h hcl hh
  have H := Pair.data hIn M hh
  obtain ⟨P, hP, dg, mem⟩ := H.exists_part (M.u.spectralCorrespondence₂.irr _ _ M.cor).1 k
  replace mem : ∀ {y}, y ∈ ArtinGalois.HarmonicCochainModel.X3 M k ↔ _ := @mem
  exact ⟨fun c c' c'' s a b d e y m => H.pair_lin hcl (mem.1 m).2 (dg y (mem.1 m).1) a b d e,
    fun c a z n e y m => H.pair_harm hcl (mem.1 m).2 (dg y (mem.1 m).1) a (mem.1 n).2 (dg z (mem.1 n).1) e,
    fun c c' t a b e y m => H.pair_smul hcl (mem.1 m).2 (dg y (mem.1 m).1) a b hP _
      (fun y a b => ArtinGalois.HarmonicCochainModel.harmonicCochain_eigenvectors_holds D Uw S A M k y (mem.2 ⟨a, b⟩)) (mem.1 m).1 e,
    fun c a y _ z _ s => by rw [map_add, map_smul]; exact (H.tame_cpt a).right (H.tame y) (H.tame z) s, fun y m => H.eq_zero (mem.1 m).2⟩

end ArtinSoluble.X.F3
