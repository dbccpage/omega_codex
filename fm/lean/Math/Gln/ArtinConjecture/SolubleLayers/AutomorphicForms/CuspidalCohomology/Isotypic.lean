import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AutomorphicDefs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology.IsotypicFinitePart
open NumberField Filter Representation
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL)

theorem sep_mod {R S M : Type} [Ring R] [AddCommGroup S] [Module R S] [AddCommGroup M] [Module R M] [IsSimpleModule R S]
    (gen : ∀ W : Submodule R M, (∀ (j : S →ₗ[R] M) y, j y ∈ W) → ∀ x, x ∈ W) {x : M} (h : ∀ p : M →ₗ[R] S, p x = 0) : x = 0 := by
  let q : ((S →ₗ[R] M) →₀ S) →ₗ[R] M := Finsupp.lsum ℕ id
  obtain ⟨s, e⟩ := IsSemisimpleModule.lifting_property q (gen q.range fun j y => ⟨.single j y, by simp [q]⟩) .id
  have : s x = 0 := Finsupp.ext fun j => h (Finsupp.lapply j ∘ₗ s)
  simpa [this] using (LinearMap.congr_fun e x).symm

theorem sep {G A S M : Type} [Group G] [Group A] [AddCommGroup S] [Module ℂ S] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ G S) (π : Representation ℂ A M) [ρ.IsIrreducible] (irr : π.IsIrreducible) (l : G →* A)
    (fac : ∀ a, ∃ g, ∀ h, Commute (a * (l g)⁻¹) (l h)) (j : S →ₗ[ℂ] M) (j0 : j ≠ 0) (je : ∀ g y, j (ρ g y) = π (l g) (j y))
    {x : M} (h : ∀ p : M →ₗ[ℂ] S, (∀ g y, p (π (l g) y) = ρ g (p y)) → p x = 0) : x = 0 := by
  let τ : Representation ℂ G M := π.comp l
  let U := Submodule.span ℂ {x | ∃ j : S →ₗ[ℂ] M, (∀ g y, j (ρ g y) = π (l g) (j y)) ∧ ∃ y, j y = x}
  have st (a) : U ≤ U.comap (π a) := Submodule.span_le.2 (by
    rintro _ ⟨j, je, y, rfl⟩
    obtain ⟨g, c⟩ := fac a
    refine Submodule.subset_span ⟨π (a * (l g)⁻¹) ∘ₗ j, fun h y => ?_, ρ g y, by simp [je]⟩
    rw [LinearMap.comp_apply, je]; exact LinearMap.congr_fun ((c h).map π).eq _)
  have top := (irr.eq_bot_or_eq_top ⟨U, fun a _ h => st a h⟩).resolve_left fun b =>
    j0 (LinearMap.ext fun y => b.le (Submodule.subset_span ⟨j, je, y, rfl⟩))
  refine sep_mod (R := MonoidAlgebra ℂ G) (S := ρ.asModule) (M := τ.asModule) (fun W hW x => ?_) fun p => ?_
  · let W' : Submodule ℂ τ.asModule := W.restrictScalars ℂ
    let W'' : Submodule ℂ M := W'
    refine Submodule.span_le (p := W'').2 ?_ (top.ge (x := x) trivial)
    rintro _ ⟨j, je, y, rfl⟩
    exact hW (IntertwiningMap.equivLinearMapAsModule ρ τ ⟨j, fun g => LinearMap.ext (je g)⟩) y
  · let q := (IntertwiningMap.equivLinearMapAsModule τ ρ).symm p
    exact h q.1 fun g => LinearMap.congr_fun (q.2 g)

section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {w : RamanujanSelberg.Pl E} {P : AutomorphicRepresentationsGL.Cusp E (Fin N)} {H : AutomorphicComparison.Rp (ArithmeticGroupCohomology.GLa E N)}

theorem localEmbedding_eq_locGL (g : GL (Fin N) (w.adicCompletion E)) : ArtinGalois.Z.finitePlaceInclusion₂ w g = localToAdelicGL w g := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison E N
  exact (he _).2.2.symm.trans (congrArg Prod.snd ((RamanujanSelberg.isoB E N e he).2.1 w g))

theorem away (a : ArithmeticGroupCohomology.GLa E N) (h) : Commute (a * (localToAdelicGL w (localComponentGL w a))⁻¹) (localToAdelicGL w h) := by
  have ext {g g' : ArithmeticGroupCohomology.GLa E N} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
    Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => congrArg (fun x : AutomorphicComparison.GLv (Fin N) w => x.val a b) (h w))
  refine ext fun v => ?_
  obtain rfl | e := eq_or_ne v w
  · have (x : AutomorphicComparison.GLv (Fin N) v) : localComponentGL v (localToAdelicGL v x) = x := Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
    simp [this]
  · have (x : AutomorphicComparison.GLv (Fin N) w) : localComponentGL v (localToAdelicGL w x) = 1 :=
      Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne e _ _).trans (by simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev v)]))
    simp [this]

theorem eq_zero (h : IsFin P H) (w) {x : H.Y}
    (z : ∀ p : H.Y →ₗ[ℂ] (P.loc w).Y, (∀ g y, p (H.π (localToAdelicGL w g) y) = (P.loc w).π g (p y)) → p x = 0) : x = 0 := by
  have : (P.loc w).π.IsIrreducible := (LocalCorrespondence.GenericIrreducibleCharacters.mk (x := LocalCorrespondence.lf w) (P.loc w) (LocalCoefficients.locF_holds _ _ P w).1.1).irr
  obtain ⟨j, j0, je⟩ := h.loc w
  exact sep _ _ h.irr _ (fun a => ⟨_, away a⟩) j j0 je z

theorem sph (h : IsFin P H) {x : H.Y} (x0 : x ≠ 0) (fix : ∀ g ∈ RamanujanSelberg.KO w N, H.π (ArtinGalois.Z.finitePlaceInclusion₂ w g) x = x) : (P.loc w).Sph := by
  by_contra n
  exact x0 (eq_zero h w fun p e => by_contra fun z => n ⟨p x, z, fun k hk => by rw [← e, ← localEmbedding_eq_locGL, fix k ((RamanujanSelberg.hkL E N w).1.ge hk)]⟩)

theorem exists_fix (h : IsFin P H) (s : (P.loc w).Sph) : ∃ x ≠ 0, ∀ g ∈ RamanujanSelberg.KO w N, H.π (ArtinGalois.Z.finitePlaceInclusion₂ w g) x = x := by
  obtain ⟨j, j0, je⟩ := h.loc w
  obtain ⟨y, y0, fix⟩ := s
  refine ⟨j y, fun z => ?_, fun k hk => by rw [localEmbedding_eq_locGL, ← je, fix k ((RamanujanSelberg.hkL E N w).1.le hk)]⟩
  obtain b | t := (RamanujanSelberg.satakeLocalComponentProperties_holds E N P w).1.2.2 j.ker fun g y (hy : j y = 0) => (je g y).trans (by rw [hy, map_zero])
  exacts [y0 (b.le z), j0 (LinearMap.ker_eq_top.1 t)]

theorem hecke (h : IsFin P H) {x : H.Y} (x0 : x ≠ 0) (fix : ∀ g ∈ RamanujanSelberg.KO w N, H.π (ArtinGalois.Z.finitePlaceInclusion₂ w g) x = x) {ϖ} (u : RamanujanSelberg.Unif w ϖ) {j} (hj : j ≤ N) :
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N), H.π (ArtinGalois.Z.finitePlaceInclusion₂ w h.out) x = UnitaryTraceFormula.ev w N j (RamanujanSelberg.satR P w) • x := by
  obtain ⟨-, -, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds E N P w
  obtain ⟨α, hα⟩ := s.1 (sph h x0 fix)
  obtain ⟨fin, ev⟩ := (RamanujanSelberg.hkL E N w).2.2.2 ϖ u j hj
  refine sub_eq_zero.1 (eq_zero h w fun p e => ?_)
  have k := ev _ α (p x) hα fun k hk => by rw [← e, ← localEmbedding_eq_locGL, fix k hk]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at k ⊢
  simp only [map_sub, map_sum, map_smul, localEmbedding_eq_locGL, e, sub_eq_zero]
  refine k.trans ?_
  rw [t α hα, UnitaryTraceFormula.ev, Real.sqrt_eq_rpow, Complex.ofReal_cpow (show 0 ≤ RamanujanSelberg.q w from Nat.cast_nonneg _), ← Complex.cpow_nat_mul]
  simp [div_eq_mul_inv, RamanujanSelberg.q, SymplecticTransfer.qv]

variable (P w) in
theorem tw_iso (z : ℂ) : ∃ e : (P.loc w).Y ≃ₗ[ℂ] ((P.twAbs z).loc w).Y,
    ∀ g y, ((P.twAbs z).loc w).π g (e y) = (‖g.val.det‖ : ℂ) ^ z • e ((P.loc w).π g y) := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds E N (P.twAbs z) w).2.2.1 _ ((LocalCoefficients.locF_holds E N P w).2.2.2.2.1 z)
  exact ⟨e, fun g y => (he g y).symm.trans (e.map_smul _ _)⟩

theorem sph_tw {z : ℂ} : ((P.twAbs z).loc w).Sph ↔ (P.loc w).Sph := by
  obtain ⟨e, he⟩ := tw_iso w P z
  refine e.surjective.exists.trans (exists_congr fun y => and_congr e.map_ne_zero_iff (forall₂_congr fun k hk => ?_))
  simp [he, SymplecticTransfer.norm_det_integralGLSubgroup hk]
end

open Polynomial Z Z.Form.FC
theorem coeff_roots (a : Multiset ℂ) (k : ℕ) : (ofRoots a).coeff k = (-1) ^ k * a.esymm k := by
  induction a using Multiset.induction generalizing k with
  | empty => cases k <;> simp [ofRoots, Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons x a ih =>
    rw [show ofRoots (x ::ₘ a) = ofRoots a - .C x * (.X * ofRoots a) by simp [ofRoots]; ring]
    cases k <;> simp [ih, Multiset.esymm, Multiset.sum_map_mul_left]; ring

variable {f : Z.Form} {P : AutomorphicRepresentationsGL.Cusp f.K (Fin f.f.n)} (hP : f.IsCusp P) {w : RamanujanSelberg.Pl f.K}
include hP

theorem unr_iff (v) : f.Unr v ↔ (P.loc (f.pl v)).Sph := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨σ, i, par⟩ := hP.par L (f.pl v)
  exact .trans ⟨fun ⟨V, p, u⟩ => ArtinGaloisProofs.StrongMultiplicityOneSatake₂.unr_of_iso (iso_symm ((par V).1 p)) u, fun u => ⟨_, (par _).2 (iso_refl _), u⟩⟩
    (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.rec_unr L σ P i).1

theorem coeff_euler (s : (P.loc w).Sph) (j) : (f.euler w).coeff j = (-1) ^ j * (RamanujanSelberg.satR P w).esymm j * (((LocalCorrespondence.lf w).q : ℂ) ^ (-f.x : ℂ)) ^ j := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨σ, i, par⟩ := hP.par L w
  obtain ⟨u, e⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.rec_unr L σ P i
  generalize r _ _ σ = V at par u e
  replace u := u.2 s
  obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf w)
  rw [← coeff_roots, ← comp_C_mul_X_coeff, ← e s Φ hΦ]
  refine congrArg (coeff · j) (Polynomial.funext fun t => ?_)
  rw [((par V).2 (iso_refl _)).eval_euler hΦ, eval_comp, eval_mul, eval_C, eval_X, mul_comm _ t]
  generalize t * _ = t
  have k : (V.ρ Φ ^ 1).charpolyRev = ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) := Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
  simp only [pow_one, Multiset.map_id'] at k
  have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det := (RingHom.map_det (Polynomial.evalRingHom t) _).trans (congrArg _ (by
    ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
  rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop V.inertiaInvariantsKerMonodromy (by simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, u.1, u.2])), map_sub, map_smul, Matrix.toLin'_one]
  rfl

theorem natDegree_euler (s : (P.loc w).Sph) : (f.euler w).natDegree = f.f.n := by
  obtain ⟨-, -, i, e⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds _ _ P w
  obtain ⟨α, hα⟩ := i.1 s
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_) ?_ <;>
    rw [coeff_euler hP s, e α hα, Finset.esymm_map_val]
  · rw [Finset.powersetCard_eq_empty.2 (by simpa using hj)]; simp
  · obtain ⟨-, z, -, q⟩ := hα
    have := (Finset.univ : Finset (Fin f.f.n)).powersetCard_self
    rw [Finset.card_fin] at this
    simp [this, Finset.prod_eq_zero_iff, q, (SymplecticTransfer.residueCard_pos₃ w).ne', Nat.ne_zero_of_lt (one_lt_q (LocalCorrespondence.lf w))]

theorem eigen_eq (s : (P.loc w).Sph) {j} (hj : j ≤ f.f.n) :
    L.Op.eigen w (f.euler w) j = UnitaryTraceFormula.ev w f.f.n j (RamanujanSelberg.satR (P.twAbs (f.x + (f.f.n - 1) / 2 : ℝ)) w) := by
  generalize hz : ((f.x + (f.f.n - 1) / 2 : ℝ) : ℂ) = z
  obtain ⟨-, -, i, e⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds _ _ P w
  obtain ⟨-, -, i', e'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds _ _ (P.twAbs z) w
  obtain ⟨α, hα⟩ := i.1 s
  obtain ⟨β, hβ⟩ := i'.1 ((sph_tw (E := f.K)).2 s)
  have sc (c : ℂ) : (AutomorphicRepresentationsGL.ms fun i => β i * c).esymm j = c ^ j * (AutomorphicRepresentationsGL.ms β).esymm j := by
    rw [← smul_eq_mul, Multiset.pow_smul_esymm, Multiset.map_map]; simp only [mul_comm _ c]; rfl
  have q0 := q_ne (LocalCorrespondence.lf w)
  rw [L.Op.eigen, UnitaryTraceFormula.ev, coeff_euler hP s, e α hα, e' β hβ, RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs hα hβ, sc,
    show ((j * (f.f.n - j) : ℕ) : ℂ) / 2 = j * z + j * (-f.x) - j.choose 2 by rw [← hz, Nat.cast_choose_two]; push_cast [hj]; ring,
    show (SymplecticTransfer.qv w : ℂ) = (LocalCorrespondence.lf w).q from rfl, show Ideal.absNorm w.asIdeal = (LocalCorrespondence.lf w).q from rfl,
    Complex.cpow_sub _ _ q0, Complex.cpow_add _ _ q0, Complex.cpow_nat_mul, Complex.cpow_nat_mul, Complex.cpow_natCast]
  obtain h | h := neg_one_pow_eq_or ℂ j <;> rw [h] <;> ring

end ArtinSoluble.X.CuspidalCohomology.IsotypicFinitePart
