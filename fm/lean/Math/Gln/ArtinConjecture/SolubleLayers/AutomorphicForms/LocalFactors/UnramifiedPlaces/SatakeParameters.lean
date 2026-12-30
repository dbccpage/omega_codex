import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.RankOneCompatibility
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Dual
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalFactorsStrongLifting
noncomputable section
namespace ArtinSoluble.X.D10.UnramifiedCharacters₂
open Filter ArtinSoluble.Z ArtinSoluble.Z.Form ArtinSoluble.Z.Form.FC Matrix
open LocalCorrespondence (WD LF lf)
open LocalCorrespondence.LF (deg nrm)
variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {π π' : Form} {v : QPlace} {χ ω : GQ → ℂ_[p]}

open Polynomial in
theorem roots_ofRoots (s : Multiset ℂ) : ofRoots s ≠ 0 ∧ ofRoots (s.map (·⁻¹)) = ofRoots (ofRoots s).roots ∧ (0 ∉ s → (ofRoots s).roots = s.map (·⁻¹)) := by
  have c (z : ℂ) (s) : ofRoots (z ::ₘ s) = (1 - .C z * X) * ofRoots s := by simp [ofRoots]
  induction s using Multiset.induction with
  | empty => simp [ofRoots]
  | cons z s ih =>
    obtain rfl | h := eq_or_ne z 0
    · simp [c, ih.1, ih.2.1]
    have e : ofRoots (z ::ₘ s) = .C (-z) * ((X - .C z⁻¹) * ofRoots s) := by rw [c, ← mul_assoc, mul_sub, ← C_mul]; simp [h, neg_add_eq_sub]
    have n := mul_ne_zero (X_sub_C_ne_zero z⁻¹) ih.1
    rw [e, roots_C_mul _ (neg_ne_zero.2 h), roots_mul n]
    exact ⟨mul_ne_zero (by simpa) n, by simp [c, ih.2.1], by simp +contextual [ih.2.2]⟩

theorem ofRoots_inv {s u : Multiset ℂ} (e : ofRoots s = ofRoots u) : ofRoots (s.map (·⁻¹)) = ofRoots (u.map (·⁻¹)) := by
  rw [(roots_ofRoots s).2.1, e, (roots_ofRoots u).2.1]

theorem dual_iso {H : Type} [Group H] {ρ ρ' σ σ' : AutomorphicComparison.Rp H} : AutomorphicRepresentationsGL.IsDual ρ ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep σ ρ → AutomorphicRepresentationsGL.IsIsomorphicRep σ' ρ' → AutomorphicRepresentationsGL.IsDual σ σ' :=
  fun ⟨b, n, h⟩ ⟨e, he⟩ ⟨f, hf⟩ => ⟨b.compl₁₂ e.toLinearMap f.toLinearMap,
    fun z => n (LinearMap.ext₂ fun x y => by simpa using LinearMap.congr_fun₂ z (e.symm x) (f.symm y)), by simp [he, hf, h]⟩

theorem loc_dual (x : WeilDeligneTheory.Pt) {n} (P : AutomorphicRepresentationsGL.Cusp x.k (Fin n)) : AutomorphicRepresentationsGL.IsDual (P.loc x.v) (P.dual.loc x.v) :=
  dual_iso (AutomorphicRepresentationsGL.gk' LocalCoefficients.wlf (LocalCoefficients.ht' LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) x n _ ⟨_, (P.loc x.v).π.comp SymplecticTransfer.starGLHom⟩ (LocalCoefficients.locF_holds _ _ P _).1.1 ⟨.refl _ _, fun _ _ => rfl⟩) ⟨.refl _ _, fun _ _ => rfl⟩
    (RegularReciprocity.WeilDeligneComparison₂.repIso_symm ((LocalCoefficients.locF_holds _ _ _ _).2.2.1 _ ((LocalCoefficients.locF_holds _ _ P _).2.2.2.2.2.2.1 _ ⟨.refl _ _, fun _ _ => rfl⟩)))

section
variable {x : LF} {n : ℕ} {V U : WD x n} {d : Fin n → ℂˣ} {Φ u : x.W} {s : ℂ}

variable (x d) in
def unr : WD x n where
  ρ := ⟨⟨fun u => diagonal fun i => (d i).val ^ (-deg u), by simp [deg]⟩, fun a b => by
    simp only [diagonal_mul_diagonal, Weil.deg_mul, neg_add, zpow_add₀ (Units.ne_zero _)]⟩
  N := 0
  smooth := (isOpen_discrete {k : Multiplicative ℤ | (diagonal fun i => (d i).val ^ (-k.toAdd)) = 1}).preimage (continuous_snd.comp continuous_subtype_val)
  nil := .zero
  rel := by simp
  ss _ := WeilDeligneDictionary.WeilDeligneSpecial.isSemisimple_diagonal _

theorem unr_ρ : (unr x d).ρ u = diagonal fun i => (d i).val ^ (-deg u) := rfl
@[simp] theorem unr_N : (unr x d).N = 0 := rfl

theorem unr_iff : V.Unr ↔ V.N = 0 ∧ ∀ u, deg u = 0 → V.ρ u = 1 := and_congr_right fun _ =>
  ⟨fun h u d => ext_iff_mulVec.2 fun y => (FC.mem_inv.1 (h.ge trivial) u d).trans (one_mulVec y).symm,
    fun h => eq_top_iff.2 fun y _ => FC.mem_inv.2 fun u d => by simp [h u d]⟩

theorem unr_unr : (unr x d).Unr := unr_iff.2 ⟨rfl, fun u h => by simp [unr_ρ, h]⟩

theorem exists_diag {A : Matrix (Fin n) (Fin n) ℂ} (h : Module.End.IsSemisimple A.mulVecLin) : ∃ (X : GL (Fin n) ℂ) (d : _), A * X.val = X.val * diagonal d := by
  have top := h.iSup_eigenspace_eq_top.ge
  rw [Submodule.iSup_eq_span] at top
  let b := (Module.Basis.ofSpan top).reindex ((Module.Basis.ofSpan top).indexEquiv (Pi.basisFun ℂ (Fin n)))
  have (i : Fin n) : ∃ c : ℂ, A *ᵥ b i = c • b i := by
    simpa using Module.Basis.ofSpan_subset top (a := b i) ⟨_, (Module.Basis.reindex_apply ..).symm⟩
  choose d e using this
  obtain ⟨X, hX⟩ : IsUnit (Matrix.of fun i j => b j i) := linearIndependent_cols_iff_isUnit.1 b.linearIndependent
  exact ⟨X, d, Matrix.ext fun i j => by rw [mul_diagonal, hX, mul_comm _ (d j)]; exact congrFun (e j) i⟩

theorem exists_unr (h : V.Unr) : ∃ d, (unr x d).Iso V := by
  obtain ⟨Φ, f⟩ := exists_frob x
  obtain ⟨X, d, e⟩ := exists_diag (V.ss Φ)
  have : IsUnit d := isUnit_diagonal.1 ((X.isUnit_units_mul _).1 (e ▸ ((Group.isUnit Φ).map V.ρ).mul X.isUnit))
  choose c hc using Pi.isUnit_iff.1 this
  refine ⟨c, X, by simp [h.1], fun u => ?_⟩
  obtain ⟨i, k, z, rfl⟩ := Weil.decomp f u
  rw [V.ρ.map_mul, (unr x c).ρ.map_mul, (unr_iff.1 h).2 i z, (unr_iff.1 unr_unr).2 i z, one_mul, one_mul]
  have : SemiconjBy X.val ((unr x c).ρ.toHomUnits Φ) (V.ρ.toHomUnits Φ) := by simpa [SemiconjBy, unr_ρ, f, hc] using e.symm
  have := this.units_zpow_right k
  rw [← MonoidHom.map_zpow, ← MonoidHom.map_zpow] at this
  exact this.symm

theorem unr_dual (h : (unr x d).Iso V) (k : V.IsDual U) : U.Iso (unr x d⁻¹) := by
  obtain ⟨X, hN, hX⟩ := h
  obtain ⟨Y, kN, hY⟩ := k
  have z : V.N = 0 := by simpa using hN
  have z : U.N = 0 := by simpa [z] using kN
  obtain ⟨Z, hZ⟩ := ((isUnit_transpose _).2 X.isUnit).mul Y.isUnit
  refine ⟨Z, by simp [z], fun u => ?_⟩
  have e : Z.1 = (unr x d).ρ u * (Z * U.ρ u) := by
    simp only [mul_assoc] at hY
    simpa only [transpose_mul, mul_assoc, hY, unr_ρ, diagonal_transpose, hZ] using congrArg (·ᵀ * Y.1 * U.ρ u) (hX u)
  refine (congrArg _ e).trans ?_
  rw [← mul_assoc, unr_ρ, unr_ρ, diagonal_mul_diagonal]
  simp only [← _root_.mul_zpow]; simp

variable (x s d) in
def sat : Multiset ℂ := Finset.univ.val.map fun i => (x.q : ℂ) ^ (-s) * d i

theorem card_sat : (sat x d s).card = n := by simp [sat]
theorem zero_sat : 0 ∉ sat x d s := by simp [sat, q_ne x]

theorem sat_inv (s : ℝ) : sat x d⁻¹ (-s : ℝ) = (sat x d s).map (·⁻¹) :=
  (Multiset.map_congr rfl fun i _ => by simp [Complex.cpow_neg, mul_comm]).trans (Multiset.map_map ..).symm

theorem nrm_eq : nrm s u = ((x.q : ℂ) ^ (-s)) ^ (-deg u) := by rw [← Complex.cpow_int_mul]; simp [nrm]

theorem det_unr : ((unr x d).ρ u).det * nrm (n * s) u = (sat x d s).prod ^ (-deg u) := by
  rw [unr_ρ, det_diagonal, nrm_eq, Finset.prod_zpow, ← _root_.mul_zpow, sat, Finset.prod_map_val, Finset.prod_mul_distrib, Fin.prod_const,
    ← mul_neg, Complex.cpow_nat_mul, mul_comm]

theorem det_frob (f : deg Φ = -1) (t : ℂ) : LinearMap.det (1 - (t * (x.q : ℂ) ^ (-s)) • frob (unr x d) Φ) = (ofRoots (sat x d s)).eval t := by
  have top : (unr x d).inertiaInvariantsKerMonodromy = ⊤ := by simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, unr_unr.2]
  rw [← LinearMap.det_conj _ (.ofTop _ top)]
  refine .trans (b := (1 - (t * (x.q : ℂ) ^ (-s)) • (unr x d).ρ Φ).det) ?_ ?_
  · rw [← LinearMap.det_toLin']
    exact congrArg _ (LinearMap.ext fun y => by simp [frob_val])
  · rw [unr_ρ, ← diagonal_smul, ← diagonal_one, diagonal_sub, det_diagonal, ofRoots, sat, Multiset.map_map, Finset.prod_map_val, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ => by simp [f]; ring

theorem norm_artinMap_cpow {a} (A : LocalCorrespondence.IsArt a) (u : x.W) (s) : (‖(a x u).val‖ : ℂ) ^ s = nrm s u := by
  rw [(A x).2.1, ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]; rfl

theorem norm_artinMap_eq_one_iff {a} (A : LocalCorrespondence.IsArt a) (u : x.W) : ‖(a x u).val‖ = 1 ↔ deg u = 0 := by
  rw [(A x).2.1]; exact zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (Nat.cast_ne_one.2 (one_lt_q x).ne')

theorem map_unr (ι : ℂ →+* ℂ_[p]) : (nrm s u • (unr x d).ρ u).map ι = diagonal fun i => ι (((x.q : ℂ) ^ (-s) * d i) ^ (-deg u)) := by
  rw [unr_ρ, ← diagonal_smul, diagonal_map ι.map_zero, nrm_eq]
  simp only [_root_.mul_zpow]; rfl

end

theorem exists_sat : π.Unr v → ∃ d, π.IsPar (π.pl v) (unr _ d) := fun ⟨_, ⟨a, ε, r, σ, L, l, i⟩, u⟩ =>
  (exists_unr u).imp fun _ h => ⟨a, ε, r, σ, L, l, iso_trans i (iso_symm h)⟩

theorem euler_sat {w d} (h : π.IsPar w (unr _ d)) : π.euler w = ofRoots (sat (lf w) d π.x) :=
  let ⟨_, f⟩ := exists_frob (lf w)
  Polynomial.funext fun z => (h.eval_euler f z).trans (det_frob f z)

theorem top_sat {w d} (h : π.IsPar w (unr _ d)) : (π.euler w).coeff π.N = -(sat (lf w) d π.x).prod := by
  have := ofRoots_top (sat (lf w) d π.x)
  rwa [card_sat, π.odd.neg_one_pow, neg_one_mul, ← euler_sat h] at this

variable (π) in
theorem exists_dual_sat : ∃ π₁ : Form, π₁.G = π.G ∧ ∀ v d, π.IsPar (π.pl v) (unr _ d) →
    π₁.Unr v ∧ π₁.euler (π₁.pl v) = ofRoots ((sat (lf (π.pl v)) d π.x).map (·⁻¹)) := by
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  have i σ : P.dual.inf σ = ((π.weights σ).map ⟨_, neg_injective⟩).val.map fun k : ℤ => (k : ℂ) - (-π.x : ℝ) := by
    simp [CyclicBaseChange.A.UnitaryCuspFormDual.inf_dual, hP.inf, neg_add_eq_sub]
  have key w d (h : π.IsPar w (unr _ d)) : (ofCusp _ hP.unitary.dual π.odd _ _ i).IsPar w (unr _ d⁻¹) := by
    obtain ⟨σ, e, hσ⟩ := hP.par L w
    obtain ⟨τ, j, hτ⟩ := (isCusp_ofCusp _ hP.unitary.dual π.odd _ _ i).par L w
    exact (hτ _).2 (unr_dual (iso_symm ((hσ _).1 h)) (L.2.2.dual _ _ σ τ (dual_iso (loc_dual (WeilDeligneTheory.ptV π.K w) P) e j)))
  exact ⟨ofCusp _ hP.unitary.dual π.odd _ _ i, rfl, fun v d h => ⟨⟨_, key _ _ h, unr_unr⟩, (euler_sat (key _ _ h)).trans (congrArg _ (sat_inv _))⟩⟩

theorem dual_sat (W : ArtinGalois.ZZ.LocWell) (tc : ArtinGalois.ZZ.IsOverTotallyComplexField π) (c : GQ) (field : ∀ g, c * g * c⁻¹ ∈ π'.G ↔ g ∈ π.G)
    (ae : ∀ᶠ v in almostAll, ∃ a, π.euler (π.pl v) = ofRoots a ∧ π'.euler (π'.pl (c • v)) = ofRoots (a.map (·⁻¹))) {d} (h : π.IsPar (π.pl v) (unr _ d)) :
    π'.Unr (c • v) ∧ π'.euler (π'.pl (c • v)) = ofRoots ((sat (lf (π.pl v)) d π.x).map (·⁻¹)) := by
  obtain ⟨π₁, G, k⟩ := exists_dual_sat π
  obtain ⟨e, -, -, u⟩ := (W.2.2.2 π₁ π' c (by rwa [ArtinGalois.ZZ.IsOverTotallyComplexField, G]) ⟨G ▸ field, by
    filter_upwards [ae, W.2.2.1 π tc] with v ⟨a, e, f⟩ u
    obtain ⟨d, h⟩ := exists_sat u
    rw [f, (k v d h).2, ofRoots_inv (e.symm.trans (euler_sat h))]⟩).2.2 v
  rw [e, u]; exact k v d h

variable (π) in
theorem exists_det {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) : ∃ (η : AutomorphicRepresentationsGL.Hecke π.K) (k : _), LocalCoefficients.Alg η k ∧
    ∀ w V, π.IsPar w V → ∀ u, η.loc w (a (lf w) u) = (V.ρ u).det * nrm (π.f.n * π.x) u := by
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨η, cc⟩ := P.exists_cc
  refine ⟨unit η (-(π.f.n * π.x)), -fun σ => ∑ k ∈ π.weights σ, k, alg_iff.2 fun σ => ?_, fun w V hV u => (unit_loc ..).trans
    (congrArg₂ _ (.symm ?_) ((norm_artinMap_cpow L.1 u _).trans (congrArg (nrm · u) (by simp))))⟩
  · have : (π.weights σ).card = π.f.n := by obtain ⟨g, rfl⟩ := C.Zeta.emb_onto π.K σ; exact PartialLFunctionIdentity.card_wt π g
    simp [unit_inf, CyclicBaseChange.A.UnitaryCuspFormDual.inf_cc cc, hP.inf, this]
  obtain ⟨σ, ⟨e, he⟩, hσ⟩ := hP.par L w
  obtain ⟨X, -, hX⟩ := (hσ V).1 hV
  have act : ∀ z y, (P.loc w).π (RamanujanSelberg.blockScalarDiagonal π.f.n z) y = (η.loc w z : ℂ) • y := fun z y => by
    rw [show RamanujanSelberg.blockScalarDiagonal π.f.n z = Matrix.GeneralLinearGroup.scalar (Fin π.f.n) z by ext : 1; simp [RamanujanSelberg.blockScalarDiagonal],
      (LocalHarmonicAnalysis.locAll.1 _ _ P w).2.2.2.2.2.1 _ cc z]; rfl
  refine Eq.trans ?_ (L.2.2.cc _ _ σ (η.loc w) (fun z y => e.injective ((he _ _).trans ((act z _).trans (e.map_smul _ _).symm))) u)
  rw [← Matrix.det_units_conj X ((r _ _ σ).ρ u), ← hX, Units.mul_inv_cancel_right]

variable (ι π) in
theorem exists_cc_sat : ∃ ω : GQ → ℂ_[p], IsChar π.G .univ ω ∧ ∀ v d, v.char ≠ p → π.IsPar (π.pl v) (unr _ d) →
    (∀ i ∈ π.G, i ∈ v.I → ω i = 1) ∧ ∀ φ, IsFrob π.G v φ → ω φ = ι (sat (lf (π.pl v)) d π.x).prod := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨η, k, al, det⟩ := exists_det π L
  obtain ⟨ω, av⟩ := exists_padicAvatar ι al
  refine ⟨ω, av.char, fun v d ne h => ?_⟩
  have e u := (det _ _ h u).trans det_unr
  have un : η.Unr (π.pl v) := (L.1 (lf (π.pl v))).1.forall.2 fun u n => Units.ext ((e u).trans (by rw [(norm_artinMap_eq_one_iff L.1 u).1 n]; simp))
  obtain ⟨Φ, f⟩ := exists_frob (lf (π.pl v))
  have n := (L.1 _).2.1 Φ
  rw [f, _root_.zpow_neg_one] at n
  exact ⟨(av.unr_iff ne).1 un, fun φ fr => (av.frob ne un fr n).trans (congrArg ι ((e Φ).trans (by rw [f, neg_neg, zpow_one])))⟩

theorem exists_sum (iso : ∀ z, ∃ x : PadicAlgCl p, ι z = x) {d} (h : π.IsPar (π.pl v) (unr _ d)) (one : ∀ z ∈ sat (lf (π.pl v)) d π.x, ‖ι z‖ = 1) :
    ∃ γ : Fin π.N → GQ → ℂ_[p], π.IsSumAt ι v γ ∧ ∀ j, ∀ i ∈ π.G, i ∈ v.I → γ j i = 1 := by
  obtain ⟨W⟩ : Nonempty (Weil π.K v (π.pl v)) := Weil.nonempty π.K v
  have key (z : ℂ) (h : ‖ι z‖ = 1) : ∃ γ, IsChar (v.D ⊓ π.G) .univ γ ∧ ∀ u, γ (W.θ u) = ι (z ^ (-deg u)) := by
    obtain ⟨Φ, f⟩ := exists_frob (lf (π.pl v))
    obtain ⟨x, e : _ = algebraMap _ _ x⟩ := iso z
    obtain ⟨n, c, lt⟩ := PhiModuleTheory.T.TameResidues.near (x := x) (by rwa [e, norm_algebraMap'] at h)
    refine (W.exists_char_pro ι (unr _ fun _ => .mk0 z fun e => by simp [e] at h) f (a := n)
      (Nat.pos_of_ne_zero fun e => (Fact.out : p.Prime).ne_one (by simpa [e] using c)) ?_).imp fun _ h => h.1
    rw [unr_ρ, diagonal_apply_eq, f, neg_neg, zpow_one, Units.val_mk0, e]
    rwa [← norm_algebraMap' ℂ_[p], map_sub, map_pow, map_one] at lt
  choose γ ch e using fun j : Fin π.f.n => key _ (one _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)))
  refine ⟨γ, ⟨ch, _, W.i, .refl _, h, W.isOver, rfl, fun u g m => ?_⟩, fun j i a b => ?_⟩
  · obtain rfl := W.eq_θ m
    exact ⟨(W.mem u).1, (map_unr ι).trans (congrArg _ (funext fun j => (e j u).symm))⟩
  · obtain ⟨u, z, rfl⟩ := W.inertia i ⟨b, a⟩
    exact (e j u).trans (by simp [z])

theorem avatar_eq_of_img {η : AutomorphicRepresentationsGL.Hecke π.K} (av : IsPadicAvatar₂ ι η χ) (ne : v.char ≠ p) {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {i} (o : RegularReciprocity.St.Over (π.pl v) i) {u g} (m : RegularReciprocity.St.IsWeilGroupImage i u g) :
    χ g = ι (η.loc (π.pl v) (a (lf (π.pl v)) u)) := by
  have aut {A : Type} [Field A] (i j : Qb →+* A) : ∃ σ : GQ, ∀ x, j (σ x) = i x := by
    let _ := j.toAlgebra
    have := charZero_of_injective_ringHom j.injective
    exact ⟨i.toRatAlgHom.restrictNormal' Qb, i.toRatAlgHom.restrictNormal_commutes Qb⟩
  obtain ⟨j, o', H⟩ := exists_weil L (PadicHeckeCharacter.pt π.K v)
  obtain ⟨g', m', e⟩ := H u
  obtain ⟨σ, h⟩ := aut i j
  have s : σ ∈ C.Zeta.grp π.K := fun x => j.injective ((h x).trans ((o x).trans (o' x).symm))
  obtain rfl : g = σ⁻¹ * (g'.1 * σ) := eq_inv_mul_of_mul_eq <| AlgEquiv.ext fun x =>
    j.injective ((h _).trans ((m x).trans ((congrArg _ (h x).symm).trans (m' _).symm)))
  have t := PadicHeckeCharacter.mem_grp g'
  rw [av.char.mul _ (inv_mem s) _ (mul_mem t s), av.char.mul _ t _ s, mul_left_comm, ← av.char.mul _ (inv_mem s) _ s, inv_mul_cancel, av.char.one,
    mul_one, av.loc v ne g']
  exact congrArg (fun z => ι (η.loc (π.pl v) z)) e

theorem nrm_tw {x : LF} (u : x.W) (s t : ℝ) (c : ℂ) {n} {A : LocalCorrespondence.Mat n} {γ} (h : (nrm t u • A).map ι = diagonal γ) :
    (nrm s u • (c * nrm (-(s - t : ℝ)) u) • A).map ι = diagonal fun j => γ j * ι c := by
  have : nrm s u * nrm (-(s - t : ℝ)) u = nrm t u := by rw [nrm, nrm, ← Complex.cpow_add _ _ (q_ne _), ← mul_add]; simp [nrm]
  rw [smul_smul, mul_left_comm, this, mul_smul, Matrix.map_smul' _ _ _ ι.map_mul, h, ← diagonal_smul]
  exact congrArg _ (funext fun _ => mul_comm _ _)

theorem field_eq (h : π'.G = π.G) : π'.K = π.K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup π.K, ← InfiniteGalois.fixedField_fixingSubgroup π'.K]; exact congrArg _ h

set_option maxHeartbeats 800000 in
theorem twist_loc (t : π.IsTwist ι χ π') (ne : v.char ≠ p) : (∀ (n : Type) (γ : n → GQ → ℂ_[p]), π.IsSumAt ι v γ → π'.IsSumAt ι v fun i => γ i * χ) ∧
    ((∀ i ∈ π.G, i ∈ v.I → χ i = 1) → π.Unr v → π'.Unr v) := by
  obtain ⟨η, av⟩ : ∃ η : AutomorphicRepresentationsGL.Hecke π.K, IsPadicAvatar₂ ι η χ := by
    obtain ⟨⟨K, _⟩, e, a⟩ := t.alg
    obtain rfl : K = π.K := field_eq e
    exact a.exists_hecke.imp fun _ ⟨_, _, h⟩ => h
  obtain ⟨K, φ, x, o, s, k, i⟩ := π'
  obtain rfl : K = π.K := field_eq t.field
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨P', hQ⟩ := exists_isCusp ⟨π.K, φ, x, o, s, k, i⟩
  obtain ⟨hn, eq⟩ := t.cusp hP av hQ
  obtain ⟨n, _⟩ := φ
  obtain rfl : π.f.n = n := hn
  obtain rfl := eq_of_heq eq
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  have key {w V} (par : π.IsPar w V) : ∃ W : WD (lf w) π.f.n, IsPar ⟨π.K, _, x, o, s, k, i⟩ w W ∧ W.N = V.N ∧
      ∀ u, W.ρ u = (η.loc w (a (lf w) u) * nrm (-(x - π.x : ℝ)) u) • V.ρ u := by
    obtain ⟨Y, hN, hY⟩ := TwistParameter.tw P w L (unit η (x - π.x))
    obtain ⟨W, iso, WN, Wρ⟩ := TwistParameter.exists_iso (((unit η (x - π.x)).loc w).comp (a (lf w))) (iso_symm ((TwistParameter.par_iff L hP).1 par)) Y hN hY
    exact ⟨W, (TwistParameter.par_iff L hQ (w := w)).2 iso, WN, fun u => (Wρ u).trans
      (congrArg (fun c : ℂ => c • V.ρ u) ((unit_loc η _ w (a (lf w) u)).trans (congrArg _ (norm_artinMap_cpow L.1 u _))))⟩
  refine ⟨fun n γ ⟨ch, V, j, e, par, ov, N, h⟩ => ?_, fun un ⟨V, par, h⟩ => ?_⟩ <;> obtain ⟨W, par, WN, Wρ⟩ := key par
  · suffices ∀ u g, RegularReciprocity.St.IsWeilGroupImage j u g → g ∈ v.D ∧ (nrm x u • W.ρ u).map ι = diagonal fun j => γ (e j) g * χ g from
      ⟨fun j => PadicHeckeCharacter.char_mul (ch j) (PadicHeckeCharacter.char_res av.char inf_le_right), W, j, e, par, ov, WN.trans N, this⟩
    exact fun u g m => (h u g m).imp_right fun h => by rw [Wρ, avatar_eq_of_img av ne L ov m]; exact nrm_tw u _ _ _ h
  · suffices W.Unr from ⟨W, par, this⟩
    refine unr_iff.2 ⟨WN.trans h.1, fun u z => ?_⟩
    rw [Wρ, (unr_iff.1 h).2 u z, show η.loc (π.pl v) (a (lf (π.pl v)) u) = 1 from (av.unr_iff ne).2 un _ ((norm_artinMap_eq_one_iff L.1 u).2 z), nrm, z]; simp

end ArtinSoluble.X.D10.UnramifiedCharacters₂
