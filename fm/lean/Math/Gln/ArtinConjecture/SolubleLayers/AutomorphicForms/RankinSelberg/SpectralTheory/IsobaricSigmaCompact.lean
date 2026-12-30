import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.NormCharacterForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CountabilityOfCuspForms.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.SeparationFromSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CuspFormClasses
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
noncomputable section
namespace ArtinSoluble.X.A12
namespace XMeas
open ArtinGalois.Aut ArtinGalois.Pair ArtinGaloisProofs.sm2_count
variable {k : DworkFamily.St.Fld} [NumberField k] (Sg : Finset (RamanujanSelberg.Pl k))

abbrev Idx := Σ m : {m : ℕ // 0 < m}, {π : {π : AutomorphicRepresentationsGL.Cusp k (Fin m.1) // SimpleTraceFormula.Triv 1 π} // ∀ v ∉ Sg, (π.1.loc v).Sph}

instance : Countable (Idx Sg) :=
  have := fun m : {m : ℕ // 0 < m} => countable_triv k m.1 m.2 one_pos
  inferInstance

def par (i : Idx Sg) (t : ℝ) (v : RamanujanSelberg.Pl k) : Multiset ℂ := (RamanujanSelberg.satR i.2.1.1 v).map (· * (RamanujanSelberg.q v : ℂ) ^ (t * Complex.I))

def Has (f : RamanujanSelberg.Form k) (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) : Prop := ∃ ψ ∈ SatakeSpan f.φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat v ψ a

theorem q_ne (v : RamanujanSelberg.Pl k) : RamanujanSelberg.q v ≠ 0 := fun e => ArtinGaloisProofs.e_tw.sqrt_q_ne v (by simp [e])

theorem down (f : RamanujanSelberg.Form k) (s : Sph f.φ) (b : ∀ v ∉ Sg, Multiset ℂ) (h : ∀ v n, Has f v (b v n)) :
    ∃ (i : Idx Sg) (t : ℝ), i.1.1 = f.n ∧ ∀ v n, b v n = par Sg i t v := by
  obtain ⟨⟨⟨n, π⟩, pos, u⟩, e, hπ, -⟩ := RamanujanSelberg.dnF k f
  obtain rfl : n = f.n := e
  have key (v n) : (π.loc v).Sph ∧ RamanujanSelberg.satR π v = b v n := by
    obtain ⟨ψ, m, ne, sat⟩ := h v n
    obtain ⟨φ, c, hv, hu⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span m ne sat
    obtain ⟨⟨⟨n, ρ⟩, _⟩, e, hρ, -⟩ := RamanujanSelberg.dnF k ⟨_, f.pos, φ, c⟩
    obtain rfl : n = f.n := e
    obtain rfl : π = ρ := Z.Form.FC.cusp_eq_of_satake_eventually_eq₂ f.pos ((hu.and s).mono fun w ⟨k, a, h⟩ => (hπ w a h).2.trans (hρ w a (k a h)).2.symm)
    exact hρ v _ hv
  obtain ⟨t, ht⟩ := exists_triv π pos u 1
  exact ⟨⟨⟨f.n, pos⟩, ⟨_, ht⟩, fun v n => sph_tw _ _ _ (key v n).1⟩, t, rfl, fun v n => (key v n).2.symm.trans (satake_eq_map_satake_twistAbs π _ v (key v n).1)⟩

theorem up (i : Idx Sg) (t : ℝ) : ∃ f : RamanujanSelberg.Form k, Sph f.φ ∧ f.n = i.1.1 ∧ ∀ v ∉ Sg, Has f v (par Sg i t v) := by
  obtain ⟨f, e, h, -⟩ := RamanujanSelberg.up k (⟨⟨i.1.1, i.2.1.1⟩, i.1.2, unitary_of k _ one_pos i.2.1.2⟩ : AutomorphicRepresentationsGL.UC k)
  let g : RamanujanSelberg.Form k := ⟨f.n, f.pos, _, ArtinGaloisProofs.e_tw.cusp_twist (ArtinGaloisProofs.i1.chF t).cusp f.cusp⟩
  have s : ∀ v ∉ Sg, RamanujanSelberg.Sat v g.φ (par Sg i t v) := fun v n =>
    (congrArg _ (Multiset.map_congr rfl fun _ _ => mul_comm _ _)).mp (ArtinGaloisProofs.e_tw.sat_twist (ArtinGaloisProofs.i1.chF t).cusp (h v (i.2.2 v n)) (ArtinGaloisProofs.i1.normCharacterForm_satake t v))
  have sph : Sph g.φ := Sg.eventually_cofinite_notMem.mono fun v n => ⟨_, s v n⟩
  exact ⟨g, sph, e, fun v n => ⟨_, Submodule.subset_span ⟨sph, g.cusp, .of_forall fun _ _ => id⟩, g.cusp.ne, s v n⟩⟩

theorem meas (r : ℕ) {c : ℝ → ℝ} (hc : Continuous c) : MeasurableSet {x : Dat k | ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, ∃ y, S.x i = c y) ∧ (∀ i, Sph (S.f i).φ) ∧
    S.rank = r ∧ (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m} := by
  classical
  have : Countable (RamanujanSelberg.Pl k) := ArtinGaloisProofs.sm2_L3.countable_finitePlaces₄
  let F (n) (i : Fin n → Idx Sg) (z : (Fin n → ℝ) × (Fin n → ℝ)) : Dat k := fun v m =>
    if v ∈ Sg then 0 else ps (∑ j, (par Sg (i j) (z.1 j) v).map fun a : ℂ => a * (RamanujanSelberg.q v ^ (-c (z.2 j)) : ℝ)) m
  have cont (n i) : Continuous (F n i) := continuous_pi fun v => continuous_pi fun m => .if_const _ continuous_const (by
    have (a : Fin n → Multiset ℂ) : ps (∑ j, a j) m = ∑ j, ps (a j) m := map_sum (AddMonoidHom.mk' (ps · m) (by simp [ps])) _ _
    simp only [this]; simp only [ps, par, Multiset.map_map, Function.comp_def]
    exact continuous_finset_sum _ fun j _ => continuous_multiset_sum _ fun a _ => ((continuous_const.mul (.const_cpow (by fun_prop)
      (.inl (mod_cast q_ne v)))).mul (Complex.continuous_ofReal.comp ((Real.continuous_const_rpow (q_ne v)).comp (by fun_prop)))).pow m)
  have : MeasurableSet (⋃ (n) (i : Fin n → Idx Sg) (_ : ∑ j, (i j).1.1 = r), Set.range (F n i)) := .iUnion fun n => .iUnion fun i => .iUnion fun _ =>
    let ⟨K, h, e⟩ := isSigmaCompact_range (cont n i); e ▸ .iUnion fun j => (h j).measurableSet
  refine this.congr (Set.ext fun x => ?_)
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, i, rfl, z, rfl⟩
    choose f s e h using fun j => up Sg (i j) (z.1 j)
    exact ⟨⟨n, f, c ∘ z.2⟩, fun _ => ⟨_, rfl⟩, s, Fintype.sum_congr _ _ e, fun v n => funext fun _ => if_pos n,
      fun v n => ⟨_, ⟨_, (h · v n), rfl⟩, fun _ => if_neg n⟩⟩
  · rintro ⟨S, hy, s, rfl, z, h⟩
    choose y hy using hy
    choose a h hx using h
    choose b h ha using h
    choose i t e hb using fun j => down Sg _ (s j) _ (h · · j)
    refine ⟨_, i, Fintype.sum_congr _ _ e, (t, y), funext₂ fun v m => ?_⟩
    by_cases n : v ∈ Sg
    · rw [z v n]; exact if_pos n
    · simp only [F, if_neg n, hx v n, ha, hb, hy]

end XMeas

theorem CXMeas_holds : ArtinGalois.BaseChangeLemmaOfInputs.CXMeas := fun _ _ _ _ r Sg =>
  ⟨by simpa only [ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum, ArtinGalois.Pair.IsSum, RamanujanSelberg.RealIsobaricSum.Unitary, exists_const, and_assoc] using XMeas.meas Sg r (continuous_const (y := 0)),
    (XMeas.meas Sg r continuous_id).congr (Set.ext fun _ =>
      ⟨fun ⟨S, _, a, b, c, d⟩ => ⟨c, S, a, b, d⟩, fun ⟨c, S, a, b, d⟩ => ⟨S, fun _ => ⟨_, rfl⟩, a, b, c, d⟩⟩)⟩

end ArtinSoluble.X.A12
