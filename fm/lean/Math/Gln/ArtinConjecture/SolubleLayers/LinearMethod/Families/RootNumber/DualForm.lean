import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.EpsilonFactorTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Tame
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalFactorsStrongLifting

noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
open WeilDeligneTheory.F (CompletionUnits od)
open Z.Form Z.Form.FC Polynomial Matrix LocalCorrespondence LocalCorrespondence.LF
variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {P : AutomorphicRepresentationsGL.Cusp π.K (Fin π.f.n)}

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

section
variable {x : WeilDeligneTheory.Pt} {n : ℕ} {V U : WD (lf x.v) n} {s : ℂ} {μ : Fin n → x.Kˣ →* ℂˣ}

theorem od_eq_neg_deg (A : IsArt a) (u : (lf x.v).W) : od (show x.Kˣ from a (lf x.v) u) = -deg u := by
  have := om_artin_eq_nrm (x := x) (t := 1) A u
  rw [C.Zeta.FunctionalEquation₂.unramifiedChar_val, nrm, ClassFieldsTheory.H.q_eq, show x.v.asIdeal.absNorm = (lf x.v).q from rfl] at this
  have := congrArg norm this
  simp only [Complex.norm_natCast_cpow_of_pos (one_lt_q _).le] at this
  rw [Real.rpow_right_inj (Nat.cast_pos.2 (one_lt_q _).le) (Nat.cast_ne_one.2 (one_lt_q _).ne')] at this
  exact Int.cast_injective (α := ℝ) (by simpa [neg_eq_iff_eq_neg] using this)

theorem sum_dual (h : FamilyFunctionalEquation.Sum a V s μ) (d : V.IsDual U) : FamilyFunctionalEquation.Sum a U (-s) fun i => (μ i)⁻¹ := by
  obtain ⟨Y, hN, hY⟩ := d
  obtain ⟨X, hX⟩ := h.diag
  obtain ⟨Z, hZ⟩ := ((isUnit_transpose _).2 X.isUnit).mul Y.isUnit
  refine ⟨fun i => (h.cont i).inv, by simpa [h.nil] using hN, Z⁻¹, fun u => ?_⟩
  have e : nrm s u • Z.1 = diagonal (fun i => (μ i (a (lf x.v) u) : ℂ)) * Z * U.ρ u := by
    have := congrArg (·ᵀ * Y.1 * U.ρ u) (hX u)
    simp only [mul_assoc] at hY
    simpa only [transpose_smul, transpose_mul, smul_mul_assoc, mul_assoc, hY, diagonal_transpose, hZ] using this
  have o : nrm (-s) u * nrm s u = 1 := by simp [nrm, ← Complex.cpow_add _ _ (q_ne _)]
  have i (M) : diagonal (fun i => ((μ i)⁻¹ (a (lf x.v) u) : ℂ)) * (diagonal (fun i => (μ i (a (lf x.v) u) : ℂ)) * M) = (M : Mat n) := by
    rw [← mul_assoc, diagonal_mul_diagonal]; simp
  have := congrArg (fun M => nrm (-s) u • (Z⁻¹.1 * diagonal (fun i => ((μ i)⁻¹ (a (lf x.v) u) : ℂ)) * M * Z⁻¹.1)) e.symm
  simpa only [mul_assoc, i, Units.inv_mul_cancel_left, smul_mul_assoc, mul_smul_comm, smul_smul, o, one_smul, Units.mul_inv, mul_one] using this

theorem det_sum (A : IsArt a) (h : FamilyFunctionalEquation.Sum a V s μ) (un : ∀ i, ∀ u ∈ CompletionUnits x.v, μ i u = 1) {Φ} (f : deg Φ = -1) {ϖ : x.Kˣ} (o : od ϖ = 1) (z : ℂ) :
    LinearMap.det (1 - (z * ((lf x.v).q : ℂ) ^ (-s)) • frob V Φ) = (ofRoots (Finset.univ.val.map fun i => (μ i ϖ : ℂ))).eval z := by
  have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ => mem_inertiaInvariants_ker_monodromy₂.2 ⟨fun u d => by
    rw [(h.scalar d 1).2 fun i => un i _ (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 ((od_eq_neg_deg A u).trans (neg_eq_zero.2 d)))]; simp, by simp [h.nil]⟩
  have e (i) {b : x.Kˣ} (h : od b = 1) : μ i b = μ i ϖ := by
    rw [← mul_inv_eq_one, ← (μ i).map_inv, ← (μ i).map_mul]
    exact un i _ (by rw [WeilDeligneTheory.F.mem_completionUnits_iff_ord, WeilDeligneTheory.F.completion_ord_mul, ← _root_.zpow_neg_one, WeilDeligneTheory.F.completion_ord_zpow, h, o]; rfl)
  obtain ⟨X, hX⟩ := h.diag
  have hX : nrm s Φ • (V.ρ Φ * X.1) = X.1 * diagonal fun i => (μ i ϖ : ℂ) := (hX Φ).trans
    (congrArg (X.1 * diagonal ·) (funext fun i => congrArg _ (e i ((od_eq_neg_deg A Φ).trans (neg_eq_iff_eq_neg.2 f)))))
  generalize (fun i => (μ i ϖ : ℂ)) = m at hX
  rw [show ((lf x.v).q : ℂ) ^ (-s) = nrm s Φ by simp [nrm, f], ← LinearMap.det_conj _ (.ofTop _ top)]
  refine .trans (b := (1 - (z * nrm s Φ) • V.ρ Φ).det) ?_ (.trans (b := (1 - z • diagonal m).det) ?_ ?_)
  · rw [← LinearMap.det_toLin']
    exact congrArg _ (LinearMap.ext fun y => by simp [frob_val])
  · rw [← det_units_conj X (1 - z • _), mul_sub, mul_smul_comm, ← hX]
    simp only [sub_mul, mul_one, smul_mul_assoc, mul_assoc, Units.mul_inv, smul_smul]
  · rw [← diagonal_smul, ← diagonal_one, diagonal_sub, det_diagonal, ofRoots, Multiset.map_map, Finset.prod_map_val, eval_prod]
    simp [mul_comm z]
end

section
variable {w : RamanujanSelberg.Pl π.K} {μ : Fin π.f.n → (WeilDeligneTheory.ptV π.K w).Kˣ →* ℂˣ} (A : IsArt a) {V : WD (lf w) π.f.n} (hV : π.IsPar w V)
  (h : FamilyFunctionalEquation.Sum (x := WeilDeligneTheory.ptV π.K w) a V π.x μ)
include A hV h

theorem sum_unr : (∃ V, π.IsPar w V ∧ V.Unr) → ∀ i, ∀ u ∈ CompletionUnits w, μ i u = 1 := fun ⟨_, hU, _, top⟩ i u m => (pow_one _).symm.trans <|
  (h.iso (hV.unique hU)).pow A (fun u d => (pow_one _).trans (ext_iff_mulVec.2 fun y => (FC.mem_inv.1 (top.ge trivial) u d).trans (one_mulVec y).symm)) i u m

theorem euler_sum (un : ∀ i, ∀ u ∈ CompletionUnits w, μ i u = 1) : π.euler w = ofRoots (Finset.univ.val.map fun i => (μ i (SymplecticTransfer.unif w) : ℂ)) :=
  let ⟨_, f⟩ := exists_frob (lf w)
  Polynomial.funext fun z => (hV.eval_euler f z).trans (det_sum A h un f (LocalCoefficients.Loc.od_uniformizer (WeilDeligneTheory.ptV π.K w)) z)
end

@[reducible] def dual (h : π.IsCusp P) : Form := ofCusp P.dual h.unitary.dual π.odd (-π.x) (fun σ => (π.weights σ).map ⟨_, neg_injective⟩) fun σ => by
  simp [CyclicBaseChange.A.UnitaryCuspFormDual.inf_dual, h.inf, neg_add_eq_sub]

theorem dual_iso {H : Type} [Group H] {ρ ρ' σ σ' : AutomorphicComparison.Rp H} : AutomorphicRepresentationsGL.IsDual ρ ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep σ ρ → AutomorphicRepresentationsGL.IsIsomorphicRep σ' ρ' → AutomorphicRepresentationsGL.IsDual σ σ' :=
  fun ⟨b, n, h⟩ ⟨e, he⟩ ⟨f, hf⟩ => ⟨b.compl₁₂ e.toLinearMap f.toLinearMap,
    fun z => n (LinearMap.ext₂ fun x y => by simpa using LinearMap.congr_fun₂ z (e.symm x) (f.symm y)), by simp [he, hf, h]⟩

theorem loc_dual (x : WeilDeligneTheory.Pt) {n} (P : AutomorphicRepresentationsGL.Cusp x.k (Fin n)) : AutomorphicRepresentationsGL.IsDual (P.loc x.v) (P.dual.loc x.v) :=
  dual_iso (AutomorphicRepresentationsGL.gk' LocalCoefficients.wlf (LocalCoefficients.ht' LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) x n _ ⟨_, (P.loc x.v).π.comp SymplecticTransfer.starGLHom⟩ (LocalCoefficients.locF_holds _ _ P _).1.1 ⟨.refl _ _, fun _ _ => rfl⟩) ⟨.refl _ _, fun _ _ => rfl⟩
    (RegularReciprocity.WeilDeligneComparison₂.repIso_symm ((LocalCoefficients.locF_holds _ _ _ _).2.2.1 _ ((LocalCoefficients.locF_holds _ _ P _).2.2.2.2.2.2.1 _ ⟨.refl _ _, fun _ _ => rfl⟩)))

theorem par_dual (L : IsLocalLanglandsData a ε r) (hP : π.IsCusp P) {w V μ} (hV : π.IsPar w V) (h : FamilyFunctionalEquation.Sum (x := WeilDeligneTheory.ptV π.K w) a V π.x μ) :
    ∃ U : WD (lf w) π.f.n, (dual hP).IsPar w U ∧ FamilyFunctionalEquation.Sum (x := WeilDeligneTheory.ptV π.K w) a U (-π.x : ℝ) fun i => (μ i)⁻¹ := by
  obtain ⟨σ, e, hσ⟩ := hP.par L w
  obtain ⟨τ, i, hτ⟩ := IsCusp.par (π := dual hP) (isCusp_ofCusp ..) L w
  rw [Complex.ofReal_neg]
  exact ⟨_, (hτ _).2 (iso_refl _), sum_dual (h.iso (iso_symm ((hσ _).1 hV))) (L.2.2.dual _ _ σ τ (dual_iso (loc_dual (WeilDeligneTheory.ptV π.K w) P) e i))⟩

theorem isDual (hP : π.IsCusp P) {M} (tor : ∀ v, ToralAt π v M) (un : ∀ᶠ v in almostAll, π.Unr v) : ArtinGalois.Z.IsDual π (dual hP) := by
  obtain ⟨a, ε, r, L⟩ := FC.llc.2.2.1
  refine ⟨rfl, un.mono fun v un => ?_⟩
  obtain ⟨V, hV, nil, d, -⟩ := tor v
  obtain ⟨μ, s⟩ := exists_sum (x := WeilDeligneTheory.ptV π.K (π.pl v)) L nil d π.x
  obtain ⟨U, hU, k⟩ := par_dual L hP hV s
  have un := sum_unr L.1 hV s un
  refine ⟨_, euler_sum L.1 hV s un, (euler_sum (π := dual hP) L.1 hU k fun i u m => inv_eq_one.2 (un i u m)).trans (congrArg _ ?_)⟩
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => Units.val_inv_eq_inv_val _

end ArtinSoluble.L.Fam.RootNumber₂
