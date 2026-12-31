import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.IsobaricSigmaCompact
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.WhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.X.A12.Tr
open ArtinGalois.Aut ArtinGalois.Pair ArtinGaloisProofs.sm2_count XMeas Filter
open ArtinGalois.AdelicMeasuresSpectralDensities (IsDatumOfIsobaricSum)
open LocalCorrespondence (lf)
variable {k : DworkFamily.St.Fld} [NumberField k] {Sg : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k} {f g : RamanujanSelberg.Form k} {n r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k} {x : Dat k}

theorem has_eq (s : Sph f.φ) {a b} (h : Has f v a) (hb : RamanujanSelberg.Sat v f.φ b) : b = a := by
  obtain ⟨⟨⟨n, π⟩, pos, u⟩, e, hπ, -⟩ := RamanujanSelberg.dnF k f
  obtain rfl : n = f.n := e
  obtain ⟨ψ, m, ne, sat⟩ := h
  obtain ⟨φ, c, hv, hu⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span m ne sat
  obtain ⟨⟨⟨n, ρ⟩, _⟩, e, hρ, -⟩ := RamanujanSelberg.dnF k ⟨_, f.pos, φ, c⟩
  obtain rfl : n = f.n := e
  obtain rfl : π = ρ := Z.Form.FC.cusp_eq_of_satake_eventually_eq₂ f.pos ((hu.and s).mono fun w ⟨k, a, h⟩ => (hπ w a h).2.trans (hρ w a (k a h)).2.symm)
  exact (hπ v _ hb).2.symm.trans (hρ v _ hv).2

theorem ps_sum (a : Fin n → Multiset ℂ) (m) : ps (∑ j, a j) m = ∑ j, ps (a j) m := map_sum (AddMonoidHom.mk' (ps · m) (by simp [ps])) _ _

theorem isX_ae (h : IsDatumOfIsobaricSum Sg r S x) : ∀ᶠ w in cofinite, isobaricSumDatum S w = x w := by
  filter_upwards [Sg.eventually_cofinite_notMem, eventually_all.2 h.1.2] with w n s
  obtain ⟨_, ⟨b, hb, rfl⟩, e⟩ := h.2.2.2 w n
  have eq (j) : sat (S.f j).φ w = b j := (dif_pos (s j)).trans (has_eq (h.1.2 j) (hb j) (s j).choose_spec)
  ext m; simp [e, isobaricSumDatum, cuspFormDatum, h.1.1 _, eq, ps_sum]

open Classical in
def datum (i : Fin n → Idx Sg) (t : Fin n → ℝ) : Dat k := fun v m => if v ∈ Sg then 0 else ∑ j, ps (par Sg (i j) (t j) v) m

theorem continuous_datum (i : Fin n → Idx Sg) : Continuous (datum i) := by
  classical
  refine continuous_pi fun v => continuous_pi fun m => .if_const _ continuous_const ?_
  simp only [ps, par, Multiset.map_map, Function.comp_def]
  exact continuous_finset_sum _ fun j _ => continuous_multiset_sum _ fun a _ =>
    (continuous_const.mul (.const_cpow (by fun_prop) (.inl (mod_cast q_ne v)))).pow m

theorem exists_index (h : IsDatumOfIsobaricSum Sg r S x) : ∃ (i : Fin S.r → Idx Sg) (t : _), ∑ j, (i j).1.1 = r ∧ datum i t = x := by
  obtain ⟨s, rfl, z, h⟩ := h
  choose a h hx using h
  choose b h ha using h
  choose i t e hb using fun j => down Sg _ (s.2 j) _ (h · · j)
  refine ⟨i, t, Fintype.sum_congr _ _ e, funext₂ fun v m => ?_⟩
  by_cases n : v ∈ Sg
  · rw [z v n]; exact if_pos n
  · simp [datum, n, hx v n, ha, hb, s.1 _, ps_sum]

theorem exists_sum (i : Fin n → Idx Sg) (t : Fin n → ℝ) : ∃ f : Fin n → RamanujanSelberg.Form k,
    (∀ j, (f j).n = (i j).1.1 ∧ ∀ v ∉ Sg, Has (f j) v (par Sg (i j) (t j) v)) ∧ IsDatumOfIsobaricSum Sg (∑ j, (i j).1.1) ⟨n, f, 0⟩ (datum i t) := by
  choose f s h using fun j => up Sg (i j) (t j)
  exact ⟨f, h, ⟨fun _ => rfl, s⟩, Fintype.sum_congr _ _ fun j => (h j).1, fun v n => funext fun _ => if_pos n,
    fun v n => ⟨_, ⟨_, fun j => (h j).2 v n, rfl⟩, fun _ => by simp [datum, n, ps_sum]⟩⟩

variable (v) in
abbrev R (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)) : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k v) := AutomorphicRepresentationsGL.rec' (WeilDeligneTheory.ptV k v) _ ρ

theorem R_loc (P : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems) {i : Idx Sg} {t} (e : f.n = i.1.1) (h : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w f.φ (par Sg i t w)) {σ} (l : Loc v f.φ σ) :
    R v σ.rp = AutomorphicRepresentationsGL.Lc.twP (-(t * Complex.I)) (R v (i.2.1.1.loc v)) := by
  obtain ⟨⟨n, pos⟩, ⟨π, tr⟩, sph⟩ := i
  obtain rfl : f.n = n := e
  obtain ⟨ψ, π', link, s, iso⟩ := ArtinGaloisProofs.FormLocalComponentsFinite.loc_iso f.pos l
  obtain rfl : π' = π.twAbs (-(t * Complex.I)) := Z.Form.FC.cusp_eq_of_satake_eventually_eq₂ f.pos (by
    filter_upwards [h, s, Sg.eventually_cofinite_notMem] with w a b n
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k _ ψ π' w link).1 _ (b _ a)).2, par, satake_eq_map_satake_twistAbs π (-(t * Complex.I)) w (sph w n), Multiset.map_map]
    refine (Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id _)
    rw [Function.comp_apply, Complex.cpow_neg]
    exact inv_mul_cancel_right₀ (b := (RamanujanSelberg.q w : ℂ) ^ (t * Complex.I)) (by simp [q_ne]) z)
  have g := (RamanujanSelberg.satakeLocalComponentProperties_holds k _ π v).1
  exact (AutomorphicRepresentationsGL.Lc.rec_iso (x := WeilDeligneTheory.ptV k v) P (LocalCorrespondence.generic_induced_data_holds.good _ _ σ) iso).trans ((AutomorphicRepresentationsGL.Lc.rec_iso (x := WeilDeligneTheory.ptV k v) P (AutomorphicRepresentationsGL.Lc.good_tw (x := WeilDeligneTheory.ptV k v) g _)
    ((LocalCoefficients.locF_holds k _ (π.twAbs _) v).2.2.1 _ ((LocalCoefficients.locF_holds k _ π v).2.2.2.2.1 _))).symm.trans (AutomorphicRepresentationsGL.Lc.rec_tw (x := WeilDeligneTheory.ptV k v) LocalCoefficients.wlf P g _))

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (Sch : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (smo : ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)

include Sch L in
theorem isSum_iff {d : Fin n → ℕ} {τ : ∀ j, LocalCorrespondence.Irr (lf v) (d j)} {V : ∀ j, LocalCorrespondence.WD (lf v) (d j)} (h : ∀ j, (rec _ _ (τ j)).Iso (V j))
    (σ : LocalCorrespondence.Irr (lf v) r) : LocalCorrespondence.WD.IsSum V (fun _ => (0 : ℝ)) (rec _ r σ) ↔ R v σ.rp = ∑ j, R v (τ j).rp := by
  obtain ⟨⟨pt, c', tp, ι, alg, ind, θ, eq, deg, q, sm⟩, e, hc⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (lf v) (WeilDeligneTheory.ptV k v) (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at e; subst e; dsimp only at hc; subst hc
  let M : LocalCorrespondence.LocalFieldModel (lf v) := ⟨_, _, tp, ι, alg, ind, θ, eq, deg, q, sm⟩
  have m (n) (σ : LocalCorrespondence.Irr (lf v) n) : M.par (rec _ n σ) = R v σ.rp := (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists Sch a ε rec L _ M).2.2 n σ
  exact (WeilDeligneDictionary.Fin1.pSum _ M _ d V 0 r _).trans (Eq.congr (m r σ) (Finset.sum_congr rfl fun j _ =>
    (SymmetricPowerDeduction.Loc.shift_zero _).trans ((((WeilDeligneDictionary.pIso _ M _).1 _ _).1 (h j)).symm.trans (m _ _))))

include Sch smo L in
theorem satakeParams_iff (ex : ∀ f : RamanujanSelberg.Form k, Sph f.φ → ∃ σ, Loc v f.φ σ) {i : Fin n → Idx Sg} {t} (h : IsDatumOfIsobaricSum Sg r S (datum i t)) (σ : LocalCorrespondence.Irr (lf v) r) :
    IsobaricHasFiniteParameter rec v S (rec _ r σ) ↔ R v σ.rp = ∑ j, AutomorphicRepresentationsGL.Lc.twP (-(t j * Complex.I)) (R v ((i j).2.1.1.loc v)) := by
  obtain ⟨f, hf, h'⟩ := exists_sum i t
  obtain ⟨e, he⟩ := smo k _ _ h.1.2 h'.1.2 (((isX_ae h).and (isX_ae h')).mono fun w k m _ => by rw [k.1, k.2])
  have key {τ : ∀ j, LocalCorrespondence.Irr (lf v) (S.f j).n} (l : ∀ j, Loc v (S.f j).φ (τ j)) :
      ∑ j, R v (τ j).rp = ∑ j, AutomorphicRepresentationsGL.Lc.twP (-(t j * Complex.I)) (R v ((i j).2.1.1.loc v)) := Fintype.sum_equiv e _ _ fun j =>
    R_loc (LocalCoefficients.Det.locP Sch) ((ArtinGaloisProofs.sameFam.near_n _ _ (h.1.2 j) (h'.1.2 _) (he j).2).symm.trans (hf _).1) (by
      filter_upwards [ArtinGaloisProofs.sameFam.near_sat _ _ (h.1.2 j) (h'.1.2 _) (he j).2, Sg.eventually_cofinite_notMem] with w ⟨b, s, s'⟩ n
      rwa [← has_eq (h'.1.2 _) ((hf _).2 w n) s']) (l j)
  simp only [IsobaricHasFiniteParameter, h.1.1 _]
  constructor
  · rintro ⟨V, hV, s⟩
    choose τ l iso using hV
    exact ((isSum_iff Sch L iso σ).1 s).trans (key l)
  · choose τ l using fun j => ex _ (h.1.2 j)
    have iso (j) : (rec _ _ (τ j)).Iso (rec _ _ (τ j)) := ⟨1, by simp, by simp⟩
    exact fun s => ⟨_, fun j => ⟨_, l j, iso j⟩, (isSum_iff Sch L iso σ).2 (s.trans (key l).symm)⟩

end ArtinSoluble.X.A12.Tr
