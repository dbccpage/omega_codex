import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsProduct
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Loc
open C.Rec
open scoped C.Rec.Symb
variable {p : ℕ} [hp : Fact p.Prime]

namespace CoverRankOne
variable {K ι : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Fintype ι] [DecidableEq ι] {G : Cover p K ι}

theorem isBase_perm {I v} (h : G.IsBase I v) (π : Equiv.Perm ι) : G.IsBase (I ∘ π) v where
  inj := h.inj.comp π.injective
  ne := by rw [π.surjective.range_comp]; exact h.ne
  zeros := { h.zeros with
    mem := fun _ => h.zeros.mem _, zero := fun _ => h.zeros.zero _, near := fun ρ a l b c => h.zeros.near ρ a l b (π.surjective.forall.2 c) }

theorem rationalFractionSymbol_eq {I v Ψ k} (ok : G.FractionHypotheses I v Ψ k) {ω : C.Rec.Emb p K → ℂ_[p]} (h : ∀ τ, ω τ ≠ 0) :
    G.D.rationalFractionSymbol (fun i => ((ω (I i))⁻¹ • G.q (I i)) ^ (k (I i)).toNat) (fun a : K => a • v) Ψ
      (fun x => ∏ τ ∈ (Finset.univ.image I)ᶜ, ((ω τ)⁻¹ * G.q τ x) ^ (-k τ)) = (∏ τ, ω τ ^ k τ) • G.frac I v Ψ k := by
  have o := ok.toDisc
  have o' := Disc.FractionHypotheses.mk (CoverLemmas.zeros_smul o.1 fun i => pow_ne_zero (k (I i)).toNat (inv_ne_zero (h (I i)))) o.2 o.3
    (CoverLemmas.smul_hol (∏ τ ∈ (Finset.univ.image I)ᶜ, ω τ ^ k τ) o.4) o.5 o.6
  have sp (f : C.Rec.Emb p K → ℂ_[p]) : ∏ τ, f τ = (∏ i, f (I i)) * ∏ τ ∈ (Finset.univ.image I)ᶜ, f τ := by
    rw [← Finset.prod_image ok.base.inj.injOn, Finset.prod_mul_prod_compl]
  simp only [smul_pow]
  refine (o'.rationalFractionSymbol_eq fun x hx => ?_).trans (CoverLemmas.frac_scale o o' fun x => ?_)
  · have e i : (-k (I i)).toNat = 0 := by have := ok.pos i; omega
    simp only [Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, smul_eq_mul, sp, e, pow_zero, Finset.prod_const_one, one_mul, ← Finset.prod_mul_distrib] at hx ⊢
    refine Finset.prod_congr rfl fun τ hτ => ?_
    have := Finset.prod_ne_zero_iff.1 hx τ hτ
    obtain ⟨n, e | e⟩ := (k τ).eq_nat_or_neg
    · rw [e, Int.toNat_natCast] at this; simp [e, mul_pow]; field_simp
    · simp [e, mul_pow]
  · rw [sp, ← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one (s := .univ (α := ι)) fun i _ => ?_, one_mul]; · rfl
    rw [← zpow_natCast, Int.toNat_of_nonneg (zero_le_one.trans (ok.pos i)), ← mul_zpow, inv_mul_cancel₀ (h _), one_zpow]

theorem dfrac_eq {I v Ψ k} (ok : G.FractionHypotheses I v Ψ k) {ω : C.Rec.Emb p K → ℂ_[p]} (h : ∀ τ, ω τ ≠ 0) :
    G.D.dfrac (fun i => (ω (I i))⁻¹ • G.q (I i)) (fun a : K => a • v) Ψ (fun x => ∏ τ ∈ (Finset.univ.image I)ᶜ, ((ω τ)⁻¹ * G.q τ x) ^ (-k τ))
      (∏ i, .X i ^ (k (I i) - 1).toNat) = ((∏ i, ((k (I i) - 1).toNat.factorial : ℂ_[p])) * ∏ τ, ω τ ^ k τ) • G.frac I v Ψ k := by
  have e i : (k (I i) - 1).toNat + 1 = (k (I i)).toNat := by have := ok.pos i; omega
  have m (n : ι → ℕ) : ∏ i, .X i ^ n i = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm n) (1 : ℂ_[p]) := by simp [MvPolynomial.monomial_eq]
  simp only [m, Disc.dfrac_monomial, Finsupp.coe_equivFunOnFinite_symm, e, rationalFractionSymbol_eq ok h, one_mul, smul_smul]
end CoverRankOne

variable {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]

variable (𝔈) in
theorem Curve.isPeriod (le : Q2 p ≤ K) (s) (k : Q2 p) : 𝔈.D.IsPeriod 𝔈.toRoots (CompletedUnramifiedField p K) (𝔈.q s) (k • 𝔈.ξ s) (e2 s k * (𝔈.per s s)⁻¹) := by
  have q0 s := (𝔈.q_ξ_eq_zero s s).2 rfl
  have qm := 𝔈.q_mem_Wf le
  have W := unramifiedQuadratic_integers_le le
  obtain ⟨F⟩ := LocalModelProperties.nonempty 𝔈 le
  have em s a : e2 s a ∈ CompletedUnramifiedField p K := by rw [← F.side_emb s 0, ← embIn_inclusion le]; exact LF.emb_mem_Wf (cEmb _) _
  choose ω hω using fun s => (Disc.existsUnique_isPeriod 𝔈.toRoots (qm s) (q0 s)).exists
  suffices 𝔈.per s s * ω s = 1 by
    obtain ⟨c, hc, -⟩ := Disc.existsUnique_isPeriod 𝔈.toRoots (qm s) (x := k • 𝔈.ξ s) (by rw [𝔈.q_smul, q0, mul_zero])
    have h := hc.comp ((𝔈.smul_mor k).mono W)
    rw [show 𝔈.q s ∘ (k • ·) = (fun _ : 𝔈.X => e2 s k) * ⇑(𝔈.q s) from funext (𝔈.q_smul s k)] at h
    rwa [inv_eq_of_mul_eq_one_right this, ← h.unique ((hω s).mul (Disc.const_mem (em s k)))]
  let e := Equiv.ofBijective _ (e2_bijective (p := p))
  obtain ⟨τ, rfl⟩ := e.symm.surjective s
  refine sub_eq_zero.1 (ReciprocityPeriods.indep (fun τ => 𝔈.per (e.symm τ) (e.symm τ) * ω (e.symm τ) - 1) (fun a ha => ?_) τ)
  have m (a : Q2 p) : (fun x => 𝔈.E (a • x.1) x.2) ∈ (𝔈.D.prod 𝔈.D).holIn (CompletedUnramifiedIntegers p K) :=
    Disc.holIn_mono W ((((𝔈.smul_mor a).comp Disc.isMor_fst).prod Disc.isMor_snd).comp_mem 𝔈.E_mem)
  obtain ⟨y, hy, ey⟩ := ReciprocityPeriods.mu_spec 𝔈.toRoots
  let f (n : ℕ) : (𝔈.D.prod 𝔈.D).holIn (CompletedUnramifiedField p K) := ⟨_, Disc.holIn_mono inf_le_left (m ((1 / (p : ℚ_[p]) ^ n) • a))⟩
  have pw x y : 𝔈.E (p • x) y = 𝔈.E x y ^ p := AddChar.map_nsmul_eq_pow ⟨(𝔈.E · y), 𝔈.E_zero y, fun _ _ => 𝔈.E_add ..⟩ p x
  have t := Disc.lift_teich (x := (𝔈.ξ true, 𝔈.ξ false)) f y (fun n => Subtype.ext <| funext fun x => by
    change 𝔈.E _ _ ^ p = 𝔈.E _ _
    rw [← pw, ← smul_assoc, ← smul_assoc, nsmul_eq_mul, pow_succ, ← div_div, mul_div_cancel₀ _ (NeZero.ne _)])
    (by simpa only [f, 𝔈.E_ξ, psi, LinearMap.map_smul, ha, smul_eq_mul, mul_one, P.Roots.ζ] using hy)
  have H := Disc.IsPeriod.isPeriod_plog (K := K) (f := (f 0).1) (z := 𝔈.toRoots) (x := (𝔈.ξ true, 𝔈.ξ false))
    (Disc.isPeriod_iff.2 ⟨f 0 - 1, 1, rfl, map_one _, by rw [map_sub, t, ey, map_one, mul_one]⟩) (Disc.holIn_mono inf_le_right (m _))
  have H' := (((hω true).comp (E := 𝔈.D.prod 𝔈.D) (y := (𝔈.ξ true, 𝔈.ξ false)) (φ := Prod.fst) Disc.isMor_fst).mul
    (mul_mem (Disc.const_mem (em true a)) (Disc.isMor_snd.comp_mem (qm true)))).add
    (((hω false).comp (E := 𝔈.D.prod 𝔈.D) (y := (𝔈.ξ true, 𝔈.ξ false)) (φ := Prod.snd) Disc.isMor_snd).mul
    (mul_mem (Disc.const_mem (em false (a / p))) (Disc.isMor_fst.comp_mem (qm false))))
  have uq {g h x c d} (a : (𝔈.D.prod 𝔈.D).IsPeriod 𝔈.toRoots (CompletedUnramifiedField p K) g x c) (b : (𝔈.D.prod 𝔈.D).IsPeriod 𝔈.toRoots (CompletedUnramifiedField p K) h x d)
    (e : ∀ x, g x = h x) : c = d := a.unique (funext e ▸ b)
  have := uq H' H fun x => by simp [f, 𝔈.log_E, 𝔈.q_smul]; ring
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, ← trace_eq_sum_embeddings, ha, map_one]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  simp [e, Curve.per] at this ⊢
  linear_combination this

namespace Model
variable (F : Model 𝔈 K)

theorem cover_per (s σ) : F.cover.per 𝔈.toRoots (F.xS s) (cEmb σ) = (𝔈.per s (side σ))⁻¹ := by
  obtain rfl | h := eq_or_ne (side σ) s; swap
  · rw [Cover.per_of_ne _ (by rwa [quasiLog_basePoint, Ne, 𝔈.q_ξ_eq_zero]), quasiLog_basePoint, Curve.per, if_neg h, inv_inv]
  refine (F.cover.isPeriod_per 𝔈.toRoots (by rw [quasiLog_basePoint, 𝔈.q_ξ_eq_zero])).unique ?_
  have := Disc.IsPeriod.sum .univ fun i => ((𝔈.isPeriod F.le (side σ) (F.repr 1 i)).comp (E := 𝔈.disc (Fin F.a)) (φ := (· i))
    (y := 𝔈.pt (side σ) (F.repr 1)) fun _ => Disc.T_mem i).mul (Disc.const_mem (c := embIn ℂ_[p] σ (F.b i)) (LF.emb_mem_Wf (cEmb σ) _))
  simp only [← mul_assoc, ← Finset.sum_mul, F.sum_embIn_repr, map_one, one_mul, Finset.sum_fn] at this
  rw [cover_q]; exact this

def idxOne : F.Idx 1 ≃ Fin F.a := ⟨Prod.fst, (·, 0), fun _ => Prod.ext rfl (Subsingleton.elim ..), fun _ => rfl⟩

theorem cover_act_rename (g : GL (Fin 1) K) (β) : F.cover.act (g 0 0) (LocalModelAction.renameVariables F.idxOne β) = LocalModelAction.renameVariables F.idxOne (F.pull g 1 β) := by
  have g0 : g 0 0 ≠ 0 := by simpa using g.det_ne_zero
  have ad := 𝔈.isAdic_lin (F.isUnit_mulMat g 1)
  refine Symb.clm_ext (F.cover.act _ ∘L LocalModelAction.renameVariables _) (LocalModelAction.renameVariables _ ∘L F.pull g 1) (fun a => ?_) β
  simp only [ContinuousLinearMap.comp_apply, LocalModelAction.rename_single]
  rw [← F.cover.D.inv_pows, ← (𝔈.disc _).inv_pows, Cover.act, (F.cover.isAdic g0).pull_inv (Disc.isSys_pows _), pull, Curve.pull,
    ad.pull_inv (Disc.isSys_pows _), LocalModelAction.renameVariables_inv (D := F.cover.D) (φ := fun x i => x i.1) (fun _ _ => rfl) (ad.isSys (Disc.isSys_pows _))]
  refine congrArg _ (funext₂ fun i x => congrArg (𝔈.D.T · () _) ?_)
  change ∑ j, F.mulM _ i j • x j = _
  simp [Curve.lin, mulM, mulMat, Fintype.sum_prod_type, idxOne]
  exact Finset.sum_congr rfl fun j _ => congrArg (F.repr · i • x j) (mul_one _).symm

theorem cover_act_p (n : ℕ) (α : M p (Fin F.a)) (i) : F.cover.act ((p : K) ^ n) α i = dilate n α i := by
  have : F.mulM (p ^ n) = .diagonal fun _ => (p : Q2 p) ^ (n : ℤ) := Matrix.ext fun i j =>
    congrFun (g := fun i => if i = j then (p : Q2 p) ^ (n : ℤ) else 0) (F.repr_eq_iff.2 (by
      rw [Fintype.sum_eq_single j fun i h => by simp [h]]; simp)) i
  rw [cover_act, this, ← 𝔈.op_zpow, 𝔈.op_eq_pull]
  exact Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => (zpow_ne_zero _ (LF.p_ne p _)).isUnit)

theorem rename_pol {s Ψ k} (ok : F.cover.FractionHypotheses (fun i => cEmb (F.emb (s, i))) (F.xS s) Ψ k) (h0 : Ψ 0 = 0) :
    LocalModelAction.renameVariables F.idxOne (F.pol s (fun g => Ψ (g 0 0)) (fun _ => 1) fun σ => k (cEmb σ)) =
      ((∏ i, ((k (cEmb (F.emb (s, i))) - 1).toNat.factorial : ℂ_[p])) * ∏ τ, F.cover.per 𝔈.toRoots (F.xS s) τ ^ k τ) •
        F.cover.frac (fun i => cEmb (F.emb (s, i))) (F.xS s) Ψ k := by
  let e : K ≃ₜ Matrix (Fin 1) (Fin 1) K := ((Homeomorph.funUnique (Fin 1) _).trans (Homeomorph.funUnique (Fin 1) K)).symm
  have un (A : Matrix (Fin 1) (Fin 1) K) (h : Ψ (A 0 0) ≠ 0) : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]; exact fun e => h (e ▸ h0)
  have hΨ : ext0 (fun g : GL (Fin 1) K => Ψ (g 0 0)) = Ψ ∘ e.symm := LocalModelProperties.extendByZeroFromUnits_eq (fun _ => rfl) fun A h => not_not.1 (mt (un A) h)
  have ne : ∀ τ, F.cover.per 𝔈.toRoots (F.xS s) τ ≠ 0 := cEmb_bijective.2.forall.2 fun σ => by simp [cover_per, 𝔈.per_ne_zero]
  have lc := ok.schwartz.1.comp_continuous e.symm.continuous
  have cc : IsCc fun g : GL (Fin 1) K => Ψ (g 0 0) := ⟨lc.comp_continuous Units.continuous_val,
    .intro ((Units.isEmbedding_val_mk' (f := Inv.inv) (fun A h => (continuousAt_matrix_inv A (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det A).1 h).ne_zero)).continuousWithinAt)
      fun u => (Matrix.coe_units_inv u).symm).isInducing.isCompact_preimage'
      ((ok.schwartz.2.comp_homeomorph e.symm).of_isClosed_subset (lc.isOpen_fiber 0).isClosed_compl subset_closure) un) fun _ => not_not.1⟩
  rw [← CoverRankOne.dfrac_eq ok ne, pol, cls, ← FProd.dfrac_rename (D := F.cover.D) (e := F.idxOne) (φ := fun x i => x i.1) (fun _ _ => rfl) e
    (funext fun a => by rw [comp_apply, F.smul_basePoint]; rfl) (ok_ext0_num (F := F) (s := s) cc _ _)
    (CoverLemmas.zeros_smul (F.isBase s).zeros fun i => inv_ne_zero (ne (cEmb (F.emb (s, i))))) fun i => by simp only [cover_per, inv_inv, cover_q]; rfl, hΨ]
  refine DFunLike.congr (congrArg (F.cover.D.dfrac _ _ Ψ) (funext fun x => ?_)) (by simp [weightDetPolynomial, idxOne])
  refine Finset.prod_bij (s := .univ) (t := (Finset.univ.image fun i => cEmb (F.emb (s, i)))ᶜ)
    (fun i _ => cEmb (F.emb (!s, i))) (by simp [cEmb_bijective.1.eq_iff]) (fun _ _ _ _ h => (F.isBase _).inj h) (fun τ => ?_) fun i _ => ?_
  · obtain ⟨⟨u, j⟩, rfl⟩ := cEmb_bijective.2.comp F.emb.surjective τ
    cases s <;> cases u <;> simp [cEmb_bijective.1.eq_iff]
  · simp only [map_one, one_mul, Matrix.det_fin_one, cover_per, inv_inv, cover_q]; rfl
end Model
end ArtinSoluble.L.Loc
