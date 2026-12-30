import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.WhittakerMeasure.Moments
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.InverseRootsEigenvalue
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.LocalSatake
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
noncomputable section
open MeasureTheory Filter NumberField
open scoped ComplexConjugate
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.Fr.WhittakerMeasure
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Pair
variable {k : DworkFamily.St.Fld} [NumberField k] {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k}

def Unit (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) : Prop := (∀ z ∈ a, z ≠ 0 ∧ ‖z‖ ≤ √(SymplecticTransfer.qv v)) ∧ a.map conj = a.map (·⁻¹)

theorem unit_of_sat (f : RamanujanSelberg.Form k) (sph : ArtinGalois.Aut.Sph f.φ) {ψ} (m : ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ) (ne : ψ ≠ 0) {a} (h : RamanujanSelberg.Sat v ψ a) : Unit v a := by
  obtain ⟨e, E⟩ := RamanujanSelberg.exists_adelicModelComparison k f.n
  obtain ⟨ρ, -, R⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds k _ e f.pos E).1 _ f.cusp sph
  obtain ⟨π, u, L⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin f.n), π.Unitary ∧ RamanujanSelberg.Link ψ π := RamanujanSelberg.down k ⟨_, f.pos, ψ, ArtinGaloisProofs.B3span.isCuspForm_of_mem_spanOfForm e E ρ R m ne⟩
  have D (v) := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k _ ψ π v L).1
  have fin : {v | ¬ (π.loc v).Sph}.Finite := eventually_cofinite.1 (by
    filter_upwards [sph, ArtinGaloisProofs.B3span.eventually_satake_of_mem_spanOfForm m] with v ⟨a, h⟩ k using (D v a (k a h)).1)
  choose! α hα using fun v => (RamanujanSelberg.satakeLocalComponentProperties_holds k _ π v).2.2.1.1
  have S : RankinSelbergTheory.Sat π fin.toFinset α := fun v n => hα v (not_not.1 (mt fin.mem_toFinset.2 n))
  obtain ⟨s, rfl⟩ := D v a h
  have n : v ∉ fin.toFinset := fun m => fin.mem_toFinset.1 m s
  rw [(RamanujanSelberg.satakeLocalComponentProperties_holds k _ π v).2.2.2 _ (hα v s)]
  refine ⟨Multiset.forall_mem_map_iff.2 fun i _ => ?_, by rw [Multiset.map_map, Multiset.map_map]; exact RankinSelbergTheory.HeckeEigenvalueBound.sat_conj u S v n⟩
  have lt := ((show RankinSelbergTheory.JacquetShalikaBound₂ by first | exact RankinSelbergTheory.Main.js | exact RS.js) k _ π _ α f.pos u S).1 v n i
  obtain ⟨-, z, -, e⟩ := hα v s
  exact ⟨by rw [e]; exact Complex.cpow_ne_zero_iff.2 (.inl (by exact_mod_cast ((sq_nonneg _).trans_lt lt).ne')), Real.le_sqrt_of_sq_le lt.le⟩

theorem exists_roots {x : Dat k} (h : ∃ S, IsDatumOfIsobaricSum Sg r S x) (n : v ∉ Sg) :
    ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0 ∧ ‖t i‖ ≤ √(SymplecticTransfer.qv v)) ∧ ∀ m, x v m = ∑ i, t i ^ m ∧ conj (x v m) = ∑ i, (t i)⁻¹ ^ m := by
  obtain ⟨S, sum, rk, -, h⟩ := h
  obtain ⟨a, ⟨b, hb, e⟩, hx⟩ := h v n
  choose ψ m ne sat using hb
  simp only [sum.1 _, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id'] at e
  have U : Unit v a := e ▸ Finset.sum_induction _ (Unit v) (fun a b h k => ⟨fun z m => (Multiset.mem_add.1 m).elim (h.1 z) (k.1 z), by
    rw [Multiset.map_add, Multiset.map_add, h.2, k.2]⟩) (by simp [Unit]) fun i _ => unit_of_sat _ (sum.2 i) (m i) (ne i) (sat i)
  have c : a.card = r := by rw [e, Multiset.card_sum, ← rk]; exact Finset.sum_congr rfl fun i _ => (sat i).1
  obtain ⟨t, rfl⟩ : ∃ t : Fin r → ℂ, a = Finset.univ.val.map t := by
    rw [← c, ← a.length_toList]; exact ⟨a.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, a.coe_toList]⟩
  refine ⟨t, fun i => U.1 _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i)), fun m => ?_⟩
  simpa only [hx, ps, Multiset.map_map, Function.comp_def, Finset.sum_map_val, true_and, map_sum, map_pow] using congrArg (ps · m) U.2

open MvPolynomial in
theorem psum_mem {X : Type} (A : Subalgebra ℂ (X → ℂ)) (r0 : 0 < r) (t : X → Fin r → ℂ) (ne : ∀ x i, t x i ≠ 0) (h : ∀ g, (fun x => sphericalHeckeEigenvalue₂ v (t x) g) ∈ A) (m : ℕ) :
    (fun x => ∑ i, t x i ^ m) ∈ A := by
  have key (p : MvPolynomial (Fin r) ℂ) : (fun x => aeval (t x) (aeval (fun i : Fin r => esymm (Fin r) ℂ (i + 1)) p)) ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, AlgHom.commutes]; exact A.algebraMap_mem a
    | add p q a b => simp only [map_add]; exact A.add_mem a b
    | mul_X p i a =>
      simp only [map_mul, aeval_X, aeval_esymm_eq_multiset_esymm]
      have := h (_root_.UnitaryTraceFormula.tk v r (i + 1))
      simp only [fun x => ArtinGaloisProofs.EigenfunctionCuspidalSupport.satakeEigenvalue_heckeElement_eq_esymm v _ (ne x) r0 (k := i + 1) i.2] at this
      have q : 0 < RamanujanSelberg.q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
      exact A.mul_mem a ((A.toSubmodule.smul_mem_iff (x := fun x => (Finset.univ.val.map (t x)).esymm (i + 1))
        (Complex.ofReal_ne_zero.2 (pow_pos (Real.sqrt_pos.2 q) ((i + 1) * (r - (i + 1)))).ne')).1 this)
  obtain ⟨p, e⟩ := esymmAlgHom_surjective (σ := Fin r) ℂ (n := r) (by simp) ⟨_, psum_isSymmetric (Fin r) ℂ m⟩
  have := key p
  rw [← esymmAlgHom_apply, e] at this
  simpa only [psum, map_sum, map_pow, aeval_X] using this

theorem isWhittakerSpectralMeasure_unique {Z : Fix k r} (r0 : 0 < r) {w ν d ν' d'} (h : Z.IsWhittakerSpectralMeasure Sg w ν d) (h' : Z.IsWhittakerSpectralMeasure Sg w ν' d') {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) :
    ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν' := by
  obtain ⟨_, m, b, ae, mom⟩ := h
  obtain ⟨_, m', b', ae', mom'⟩ := h'
  have : Countable (Ideal (𝓞 k)) := Set.Countable.of_preimage_singleton (f := Ideal.absNorm) fun n => (Ideal.finite_setOf_absNorm_eq n).countable
  have : Countable (RamanujanSelberg.Pl k) := Function.Injective.countable (f := fun v : RamanujanSelberg.Pl k => v.asIdeal) fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext
  let X := {x : Dat k // ∃ S, IsDatumOfIsobaricSum Sg r S x}
  let M : Submonoid (X → ℂ) := ⟨⟨{f | ∃ l : LocalElementWord k r, (∀ p ∈ l, p.1 ∉ Sg) ∧ ∀ x : X, f x = evW l x.1}, fun ⟨l, o, e⟩ ⟨l', o', e'⟩ =>
    ⟨l ++ l', List.forall_mem_append.2 ⟨o, o'⟩, fun x => by simp [e, e', evW]⟩⟩, [], List.forall_mem_nil _, fun _ => rfl⟩
  let A := Algebra.adjoin ℂ (M : Set (X → ℂ))
  have key (f) (k' : f ∈ A) : ∃ P : Dat k → ℂ, (∀ x : X, f x = P x) ∧ Integrable (fun x => P x * d x) ν ∧ Integrable (fun x => P x * d' x) ν' ∧
      ∫ x, P x * d x ∂ν = ∫ x, P x * d' x ∂ν' := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, M.closure_eq] at k'
    induction k' using Submodule.span_induction with
    | mem f h =>
      obtain ⟨l, o, e⟩ := h
      exact ⟨evW l, e, (mom l o).1.mul_bdd m.aestronglyMeasurable (.of_forall b), (mom' l o).1.mul_bdd m'.aestronglyMeasurable (.of_forall b'), (mom l o).2.trans (mom' l o).2.symm⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨⟨P, e, i, j, h⟩, Q, e', i', j', h'⟩ := p, q
      refine ⟨fun x => P x + Q x, fun x => by simp [e, e'], ?_⟩
      simp only [add_mul]; exact ⟨i.add i', j.add j', by rw [integral_add i i', integral_add j j', h, h']⟩
    | smul c _ _ p =>
      obtain ⟨P, e, i, j, h⟩ := p
      refine ⟨fun x => c * P x, fun x => by simp [e], ?_⟩
      simp only [mul_assoc, integral_const_mul]; exact ⟨i.const_mul c, j.const_mul c, by rw [h]⟩
  have co (v n) : (fun x : X => x.1 v n) ∈ A ∧ (fun x : X => conj (x.1 v n)) ∈ A := by
    by_cases s : v ∈ Sg
    · simp only [fun x : X => x.2.choose_spec.2.2.1 v s, Pi.zero_apply, map_zero]; exact ⟨A.zero_mem, A.zero_mem⟩
    choose t ht e e' using fun x : X => exists_roots x.2 s
    have ne (x i) := (ht x i).1
    have g (g) : (fun x => sphericalHeckeEigenvalue₂ v (fun i => (t x i)⁻¹) g) ∈ A := Algebra.subset_adjoin ⟨[⟨v, g⟩], List.forall_mem_singleton.2 s, fun x =>
      (ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants.sphericalEigenvalue_inverseRoots_holds k r v x _ g (fun i => inv_ne_zero (ne x i)) (by simpa only [inv_inv] using e x)).symm.trans (mul_one _).symm⟩
    simp only [e']; simp only [e]
    exact ⟨psum_mem (v := v) A r0 t ne (fun y => by simpa only [fun x => ArtinGaloisProofs.SphericalEigenvalueInverseRoots.sphericalEigenvalue_inv_inv v (t := t x) (ne x) y] using g y⁻¹) n,
      psum_mem A r0 _ (fun x i => inv_ne_zero (ne x i)) g n⟩
  refine unique m m' b b' (isCompact_univ_pi fun v : RamanujanSelberg.Pl k => isCompact_univ_pi fun n : ℕ => isCompact_closedBall (0 : ℂ) (∑ _ : Fin r, √(SymplecticTransfer.qv v) ^ n))
    ((ae_add_measure_iff.2 ⟨ae, ae'⟩).mono fun x h v _ n _ => mem_closedBall_zero_iff.2 ?_)
    ((A.restrictScalars ℝ).comap (Pi.algHom ℝ _ fun x : X => Complex.ofRealAm.comp (ContinuousMap.evalAlgHom ℝ ℝ x.1))) (fun x y ne => ?_) (fun a k => ?_)
    (let ⟨m, B, b⟩ := hF; .of_bound m.aestronglyMeasurable B (.of_forall b))
  · by_cases s : v ∈ Sg
    · rw [h.choose_spec.2.2.1 v s, Pi.zero_apply, norm_zero]; positivity
    obtain ⟨t, l, e⟩ := exists_roots h s
    rw [(e n).1]; exact norm_sum_le_of_le _ fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (l i).2 n
  · obtain ⟨v, n, ne⟩ : ∃ v n, x v n ≠ y v n := by simpa [funext_iff] using ne
    refine ⟨_, ⟨⟨fun z => Complex.normSq (z v n - y v n), by fun_prop⟩, ?_, rfl⟩, by simpa [sub_eq_zero]⟩
    show (fun z : X => (Complex.normSq (z.1 v n - y v n) : ℂ)) ∈ A
    simp only [← Complex.mul_conj, map_sub]
    exact A.mul_mem (A.sub_mem (co v n).1 (A.algebraMap_mem (y v n))) (A.sub_mem (co v n).2 (A.algebraMap_mem (conj (y v n))))
  · obtain ⟨P, e, -, -, h⟩ := key (fun x => a x.1) k
    exact (integral_congr_ae (ae.mono fun x h => congrArg (· * d x) (e ⟨x, h⟩))).trans (h.trans (integral_congr_ae (ae'.mono fun x h => congrArg (· * d' x) (e ⟨x, h⟩).symm)))

end ArtinSoluble.X.Fr.WhittakerMeasure
