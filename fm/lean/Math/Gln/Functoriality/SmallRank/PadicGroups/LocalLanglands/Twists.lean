import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InductionInStages
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.FlatSections
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc WeilDeligneTheory
variable {x : Pt} {n : ℕ}
theorem isRec (h : LocalLanglandsGL) (x : Pt) : IsRec x (rec' x) := (Classical.epsilon_spec h).1 x
def twI (t : ℝ) (a : BoundedIrreducibleWeilCharacter x.k x.P) : BoundedIrreducibleWeilCharacter x.k x.P := ⟨_, isIrr_tw weil a (z := t * Complex.I) (by simp)⟩
def tw1 (z : ℂ) (a : IrrF x × ℝ) : IrrF x × ℝ := ((twI z.im a.1.1, a.1.2), a.2 + z.re)
def twP (z : ℂ) (φ : Par x) : Par x := φ.map (tw1 z)
theorem twistIrr_zero (a : BoundedIrreducibleWeilCharacter x.k x.P) : twI 0 a = a := Subtype.ext (by simp [twI])
theorem twistParameter_singleton (z) (a : IrrF x × ℝ) : twP z {a} = {tw1 z a} := rfl
theorem unramified_twistIrr_iff {t} {a : BoundedIrreducibleWeilCharacter x.k x.P} : IsUnramifiedIrreducible (twI t a) ↔ IsUnramifiedIrreducible a := forall₂_congr fun g hg => by
  simp [twI, nrm_I weil x _ hg]
theorem unramified_twistParameter_iff {z} {φ : Par x} : Unr (twP z φ) ↔ Unr φ := by
  exact Multiset.forall_mem_map_iff.trans (forall₂_congr fun a _ => and_congr_right fun _ => unramified_twistIrr_iff)
theorem twistParameter_real_add (t : ℝ) (w) (φ : Par x) : twP (t + w) φ = shift t (twP w φ) := by
  exact (Multiset.map_congr rfl fun a _ => by simp [tw1]; ring).trans (Multiset.map_map ..).symm
theorem tenP_normCharacter_eq_twist (φ : Par x) (z : ℂ) : tenP φ (parameterOfCharacter x (nrm x.k x.P z * WeilDeligneTheory.triv x.W)) = twP z φ := by
  have h1 := (IsUnramifiedIrreducible.isB (a := trivialIrreducibleWeilCharacter x.k x.P) fun g hg => trivialIrreducibleWeilCharacter_apply ((weil.le x).1 hg))
  have h2 := (isWeilCharacter_iff.1 h1.isWeilCharacter₂).tw weil (z := z) False.elim
  rw [mul_comm] at h2
  refine Z_inj weil x (funext fun t => funext fun g => ?_)
  rw [z_tenP weil, show Z x (parameterOfCharacter x (nrm x.k x.P z * WeilDeligneTheory.triv x.W)) t g = _ from invariant_parameterOfCharacter weil x h2 t g, Z_apply, Z_apply,
    ← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum ((Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_map ..).symm)
  by_cases hg : g ∈ x.W
  · conv_lhs => rw [← Complex.re_add_im z]
    simp only [Function.comp, TwistedIrreducibleInvariant, tw1, twI, Complex.ofReal_add, nrm_add weil, Pi.mul_apply, trivialIrreducibleWeilCharacter_apply hg]; ring
  · simp [TwistedIrreducibleInvariant, BoundedIrreducibleWeilCharacter.not_mem _ hg]
theorem q_eq (x : Pt) : SymplecticTransfer.qv x.v = x.q := congrArg Nat.cast (weil.phi x).2.2.2.symm
theorem zpow_cpow {q : ℝ} (h : 0 < q) (k : ℤ) (z : ℂ) : ((q ^ k : ℝ) : ℂ) ^ z = (q : ℂ) ^ (k * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (zpow_pos h k).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 h.ne'), ← Complex.ofReal_log (zpow_pos h k).le,
    ← Complex.ofReal_log h.le, Real.log_zpow]
  congr 1; push_cast; ring
theorem om_eq_norm_cpow (z) (a : x.Kˣ) : (E.om x z a : ℂ) = (‖a.val‖ : ℂ) ^ z := by
  rw [SymplecticTransfer.norm_of_val x.v (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ a), zpow_cpow (SymplecticTransfer.residueCard_pos₃ _), q_eq, E.coe_normQuasicharacter]; simp
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem tw_eq (ρ : Rp (GLv ι x.v)) (z) : ρ.tw z = twC ρ ((E.om x z).comp GeneralLinearGroup.det) :=
  congrArg (Rp.mk ρ.Y) (MonoidHom.ext fun g => congrArg (· • ρ.π g) (om_eq_norm_cpow z (GeneralLinearGroup.det g)).symm)
theorem good_tw {ρ : Rp (GLv ι x.v)} (h : ρ.Good) (z) : (ρ.tw z).Good := by
  rw [tw_eq]
  refine ⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => ?_, LocalHarmonicAnalysis.Jac.irr_tw h.2⟩
  filter_upwards [LocalHarmonicAnalysis.Jac.smooth_iff.1 h.1 y, SymplecticTransfer.integralGLSubgroup_open.mem_nhds (SymplecticTransfer.IntegralGLSubgroup x.v ι).one_mem] with g a b
  show ((E.om x z (GeneralLinearGroup.det g) : ℂ) • ρ.π g) y = y
  rw [om_eq_norm_cpow, GeneralLinearGroup.val_det_apply, SymplecticTransfer.norm_det_integralGLSubgroup b]; simpa using a
theorem sph_tw {ρ : Rp (GLv ι x.v)} (h : ρ.Sph) (z) : (ρ.tw z).Sph := h.imp fun y h => ⟨h.1, fun k hk => by
  show ((‖k.val.det‖ : ℂ) ^ z • ρ.π k) y = y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup hk]; simpa using h.2 k hk⟩
theorem chQ_one_eq_triv : chQ x 1 = WeilDeligneTheory.triv x.W := rfl
theorem good_triv : (triv (GLv ι x.v)).Good :=
  ⟨fun _ => by convert isOpen_univ; exact Set.eq_univ_of_forall fun _ => rfl, (inferInstance : Nontrivial ℂ), fun W _ => (eq_bot_or_eq_top (α := Submodule ℂ ℂ) W)⟩
theorem prec_lt {a b : IrrF x × ℝ} (h : ZelevinskySegmentPrecedes (l := locOf x) a b) : a.2 < b.2 := by
  obtain ⟨-, k, k1, -, e, k3⟩ := h
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k3 : ((locOf x).len a.1 : ℝ) < k + (locOf x).len b.1 := by exact_mod_cast k3
  linarith
theorem card_borel (i : Fin (borel n).r) : Fintype.card ((borel n).B i) = 1 := by convert Fintype.card_subtype_eq i; rfl
theorem rho_borel (i : Fin n) : (borel n).rho i = rhoB n i := by
  have h1 : (Finset.univ.filter fun a : Fin n => i < a) = Finset.Ioi i := by ext; simp
  have h2 : (Finset.univ.filter fun a : Fin n => a < i) = Finset.Iio i := by ext; simp
  have h3 : (i : ℕ) ≤ n - 1 := by omega
  show (((Finset.univ.filter fun a : Fin n => i < a).card : ℂ) - (Finset.univ.filter fun a : Fin n => a < i).card) / 2 = _
  rw [h1, h2, Fin.card_Ioi, Fin.card_Iio, Nat.cast_sub h3, Nat.cast_sub i.pos, rhoB]; push_cast; ring
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems)
include P
theorem rec_iso {ρ ρ' : Rp (GLv ι x.v)} (h : ρ.Good) (e : IsIsomorphicRep ρ ρ') : rec' x ι ρ = rec' x ι ρ' :=
  (isRec P.ht x).iso ι ι (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y => by
    have : rx (.refl ι) g = g := Units.ext rfl
    rw [reidx_pi, this]; exact he g y⟩)
theorem rec_reidx (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : ρ.Good) : rec' x ι' (reidx e ρ) = rec' x ι ρ :=
  ((isRec P.ht x).iso ι ι' e ρ _ h RIso.refl).symm
include W
theorem rec_tw {ρ : Rp (GLv ι x.v)} (h : ρ.Good) (z) : rec' x ι (ρ.tw z) = twP z (rec' x ι ρ) := by
  rw [tw_eq, (isRec P.ht x).tw ι ρ _ h (E.continuous_normQuasicharacter z), ← tenP_normCharacter_eq_twist, parameterOfQuasicharacter, ← one_mul (E.om x z), E.character_mul_normQuasicharacter W.rc, chQ_one_eq_triv,
    mul_comm]
theorem rec_triv (h : Fintype.card ι = 1) : rec' x ι (triv _) = {((trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} := by
  have e := (Fintype.equivFinOfCardEq h).symm
  rw [(isRec P.ht x).iso ι (Fin 1) e _ (twC (triv _) ((1 : x.Kˣ →* ℂˣ).comp GeneralLinearGroup.det)) good_triv
    ⟨.refl ℂ ℂ, fun g y => (one_smul ℂ y).symm⟩, (isRec P.ht x).gl1 1 continuous_const, parameterOfQuasicharacter, chQ_one_eq_triv]
  have := tenP_normCharacter_eq_twist (x := x) {((trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} 0
  rw [twistParameter_singleton, nrm_zero, one_mul] at this
  simp only [tw1, Complex.zero_im, twistIrr_zero, Complex.zero_re, add_zero] at this
  rw [← this]
  refine Eq.trans ?_ (Multiset.singleton_bind _ _).symm
  refine (Multiset.map_id _).symm.trans ((Multiset.bind_singleton _ _).symm.trans (Multiset.bind_congr fun b _ => ?_))
  show _ = ((locOf x).ten (locOf x).one b.1).map _
  rw [(W.laws x).oneTensor]; simp
end AutomorphicRepresentationsGL.Lc
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc WeilDeligneTheory SymplecticTransfer
variable {x : Pt} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem sup_sum {α : Type} [Fintype α] (f : α → Par x) : sup (∑ i, f i) = ∑ i, sup (f i) :=
  map_sum (⟨⟨sup, rfl⟩, fun a b => Multiset.add_bind a b _⟩ : Par x →+ Par x) f Finset.univ
theorem sup_unr {φ : Par x} (h : Unr φ) : sup φ = φ := by
  refine (Multiset.bind_congr fun a ha => ?_).trans ((Multiset.bind_singleton _ id).trans (Multiset.map_id _))
  obtain ⟨⟨a, j⟩, t⟩ := a
  obtain rfl : j = 0 := (h _ ha).1
  simp [locOf]
theorem ne_B (β : Blocks n) (i) : Nonempty (β.B i) := let ⟨a, h⟩ := β.surj i; ⟨⟨a, h⟩⟩
theorem induced_twist_zero_eq {β : Blocks n} (π : ∀ i, Rp (GLv (β.B i) x.v)) (z) : ParabolicInducedSpace β (fun i => (π i).tw (z i)) 0 = ParabolicInducedSpace β π z :=
  (ind_tw 0).trans (by rw [add_zero])
def IsCuspidalSupport (φ S : Par x) : Prop := ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (β : Blocks n) (σ : ∀ i, Rp (GLv (β.B i) x.v)),
  ρ.Good ∧ rec' x _ ρ = φ ∧ (∀ i, (σ i).Good ∧ SCusp (σ i)) ∧ IsSubquotientRep (ParabolicInducedSpace β σ 0) ρ ∧ S = ∑ i, rec' x _ (σ i)
theorem noPrec {r : ℕ} {a : Fin r → IrrF x × ℝ} (h : Antitone fun i => (a i).2) (i j) (e : i < j) :
    ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j) := fun p => (prec_lt p).not_ge (h e.le)
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems)
include P
theorem cs_uniq {φ S S' : Par x} : IsCuspidalSupport φ S → IsCuspidalSupport φ S' → S = S' := by
  rintro ⟨n, ρ, β, σ, g, rfl, c, s, rfl⟩ ⟨n', ρ', β', σ', g', e, c', s', rfl⟩
  obtain rfl : n' = n := by simpa [e, (isRec P.ht x).dim _ ρ g] using ((isRec P.ht x).dim _ ρ' g').symm
  obtain ⟨o, ho⟩ := P.bz x _ ρ β β' σ σ' g c c' s (subquotient_of_iso s' ((isRec P.ht x).inj _ _ _ g' g e))
  rw [← Equiv.sum_comp o]
  exact Finset.sum_congr rfl fun i _ => let ⟨f, hf⟩ := ho i; (isRec P.ht x).iso _ _ f _ _ (c i).1 hf
include W
theorem emb_sc {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) : ∃ (β : Blocks n) (σ : ∀ i, Rp (GLv (β.B i) x.v)),
    (∀ i, (σ i).Good ∧ SCusp (σ i)) ∧ Emb (ParabolicInducedSpace β σ 0) ρ := by
  obtain ⟨𝔤, sc, z, T, a, b, c, -⟩ := LocalHarmonicAnalysis.exists_emb ρ.π h.1 h.2
  refine ⟨𝔤.β, fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (z i), fun i => ⟨good_tw (AutomorphicComparison.sq_good _) _, ?_⟩, T, a, fun y => ?_, c⟩
  · have : SCusp (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)) := fun c ⟨b, hb⟩ y =>
      (LocalHarmonicAnalysis.Jac.sq_cusp _ (sc i) (fun a => if a ≤ c then 1 else 0) trivial fun e => by
        simpa [hb.not_ge] using e c b trivial).ge (Submodule.mem_top (x := y))
    obtain ⟨a, t, e⟩ := ((isRec P.ht x).sc _ _ (ne_B _ i) (AutomorphicComparison.sq_good _)).1 this
    exact ((isRec P.ht x).sc _ _ (ne_B _ i) (good_tw (AutomorphicComparison.sq_good _) _)).2
      ⟨_, _, by rw [rec_tw W P (AutomorphicComparison.sq_good _), e]; rfl⟩
  · rw [induced_twist_zero_eq]; exact b y
theorem exists_isCuspidalSupport_sum_of_subquotient {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {ρ} (h : ∀ i, (π i).Good) (g : Rp.Good ρ)
    (s : IsSubquotientRep (ParabolicInducedSpace β π 0) ρ) : ∃ S : Fin β.r → Par x, (∀ i, IsCuspidalSupport (rec' x _ (π i)) (S i)) ∧ IsCuspidalSupport (rec' x _ ρ) (∑ i, S i) := by
  let e := fun i => monoEquivOfFin (β.B i) rfl
  choose β' σ c m using fun i => emb_sc W P (good_reidx (e i).toEquiv (h i))
  obtain ⟨γ, o, f, L⟩ := stage h e β' σ m
  refine ⟨fun i => ∑ j, rec' x _ (σ i j), fun i => ⟨_, _, _, _, good_reidx _ (h i), rec_reidx P _ (h i), c i,
    (m i).subquotient_of_embedding, rfl⟩, n, ρ, γ, _, g, rfl, fun k => ⟨good_reidx _ (c _ _).1, ?_⟩, L.subquotient_mono s, ?_⟩
  · rw [(isRec P.ht x).sc _ _ (ne_B _ k) (good_reidx _ (c _ _).1), rec_reidx P _ (c _ _).1]
    exact ((isRec P.ht x).sc _ _ (ne_B _ _) (c _ _).1).1 (c _ _).2
  · simp only [fun k => rec_reidx P (f k) (c _ _).1]
    rw [Equiv.sum_comp o fun k => rec' x _ (σ k.1 k.2), Fintype.sum_sigma]
theorem cs_seg (a : IrrF x × ℝ) : IsCuspidalSupport {a} (sup {a}) := by
  obtain ⟨⟨a, j⟩, t⟩ := a
  obtain ⟨β, u, e, c, -⟩ := AutomorphicComparison.exists_blocks (Multiset.replicate (j + 1) ()) (fun _ => (locOf x).dim (a, 0))
    (fun _ => 0) (fun _ _ => (W.laws x).dim_pos _) rfl
  have hr : β.r = j + 1 := by simpa using (congrArg Multiset.card e).symm
  choose π g hπ using fun i => (isRec P.ht x).surj (β.B i) {((a, 0), t)} (by simp [parameterDim, c])
  obtain ⟨ρ, gρ, q⟩ := (P.z1 x _ β π).1 a t fun i => ⟨g i, hπ i⟩
  obtain ⟨b, -⟩ := β.surj ⟨0, by omega⟩
  have e2 : ∀ i, rec' x _ ((π i).tw (-rhoB β.r i)) = {((a, 0), t - ((j : ℝ) / 2 - i))} := fun i => by
    have : -rhoB β.r i = ((-((j : ℝ) / 2 - i) : ℝ) : ℂ) := by simp [rhoB, hr]
    rw [rec_tw W P (g i), hπ, this, twistParameter_singleton, tw1, Complex.ofReal_im, Complex.ofReal_re, twistIrr_zero, sub_eq_add_neg t]
  refine ⟨_, ρ, β, fun i => (π i).tw (-rhoB β.r i), gρ, ?_, fun i => ⟨good_tw (g i) _,
    ((isRec P.ht x).sc _ _ (ne_B _ _) (good_tw (g i) _)).2 ⟨_, _, e2 i⟩⟩, ?_, ?_⟩
  · rw [(isRec P.ht x).seg _ β π a t ρ b.pos (fun i => ⟨g i, hπ i⟩) gρ q, hr]; rfl
  · rw [induced_twist_zero_eq]; exact subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q
  · simp only [e2]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ({((a, 0), t - ((j : ℝ) / 2 - i))} : Par x)), hr, ← Finset.sum_range_reflect]
    refine (Multiset.singleton_bind _ _).trans ((Multiset.bind_singleton _ _).symm.trans (Finset.sum_congr (s₁ := Finset.range (j + 1)) rfl fun i hi => ?_))
    have : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    simp [locOf, this]; ring
theorem std {φ : Par x} (h : parameterDim φ = n) : ∃ (β : Blocks n) (a : Fin β.r → IrrF x × ℝ) (π : ∀ i, Rp (GLv (β.B i) x.v)),
    φ = ∑ i, {a i} ∧ (∀ i, (π i).Good ∧ rec' x _ (π i) = {a i}) ∧ ∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j) := by
  obtain ⟨β, a, e, c, m⟩ := AutomorphicComparison.exists_blocks φ (fun a => (locOf x).dim a.1) Prod.snd (fun _ _ => (W.laws x).dim_pos _) h
  choose π g using fun i => (isRec P.ht x).surj (β.B i) {a i} (by simp [parameterDim, c])
  exact ⟨β, a, π, e, g, noPrec m⟩
theorem cs_sup {φ S : Par x} (h : IsCuspidalSupport φ S) : S = sup φ := by
  obtain ⟨β, a, π, e, g, m⟩ := std W P (φ := φ) rfl
  obtain ⟨ρ, gρ, q⟩ := ((P.z1 x _ β π).2 a g m).1
  obtain ⟨S, h1, h2⟩ := exists_isCuspidalSupport_sum_of_subquotient W P (fun i => (g i).1) gρ (subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q)
  rw [(isRec P.ht x).lang _ β π a ρ g m gρ q, ← e] at h2
  rw [cs_uniq P h h2]
  conv_rhs => rw [e, sup_sum]
  exact Finset.sum_congr rfl fun i _ => cs_uniq P ((g i).2 ▸ h1 i) (cs_seg W P (a i))
theorem supp (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (z ρ) (h : ∀ i, (π i).Good) (g : Rp.Good ρ)
    (s : IsSubquotientRep (ParabolicInducedSpace β π z) ρ) : sup (rec' x _ ρ) = sup (∑ i, rec' x _ ((π i).tw (z i))) := by
  obtain ⟨S, h1, h2⟩ := exists_isCuspidalSupport_sum_of_subquotient W P (fun i => good_tw (h i) (z i)) g (by rw [induced_twist_zero_eq]; exact s)
  rw [← cs_sup W P h2, sup_sum]
  exact Finset.sum_congr rfl fun i _ => cs_sup W P (h1 i)
theorem sq_tw (δ : SqInt x.v ι) (h : Nonempty ι) (z : ℂ) : ∃ a, rec' x ι ((AutomorphicComparison.squareIntegrableRep δ).tw z) = {(a, z.re)} := by
  obtain ⟨a, e⟩ := (P.z93 x ι _ h (AutomorphicComparison.sq_good δ)).1 ⟨δ, RIso.refl⟩
  exact ⟨_, by rw [rec_tw W P (AutomorphicComparison.sq_good δ), e, twistParameter_singleton, tw1, zero_add]⟩
theorem lang (𝔣 : Fam n x.v) (z : Fin 𝔣.β.r → ℂ) (ρ : Rp (GLv (Fin n) x.v)) (hz : Antitone fun i => (z i).re)
    (g : ρ.Good) (q : Quo (𝔣.InducedFamilySpace z) ρ) : rec' x _ ρ = ∑ i, rec' x _ ((AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i)) := by
  choose a ha using fun i => sq_tw W P (𝔣.δ i) (ne_B _ i) (z i)
  simp only [ha]
  exact (isRec P.ht x).lang _ _ _ _ ρ (fun i => ⟨good_tw (AutomorphicComparison.sq_good _) _, ha i⟩) (noPrec hz) g
    (by rw [induced_twist_zero_eq]; exact q)
theorem zelevinsky_irreducible_induced_and_rec_eq_sum {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} (h : ∀ i, (π i).Good)
    (u : Unlinked (∑ i, rec' x _ (π i))) : IrrFn (ParabolicInducedSpace β π 0) ∧
    ∀ ρ : Rp (GLv (Fin n) x.v), ρ.Good → Quo (ParabolicInducedSpace β π 0) ρ → rec' x _ ρ = ∑ i, rec' x _ (π i) := by
  let e := fun i => monoEquivOfFin (β.B i) rfl
  choose β' a σ e1 g m using fun i => std W P ((isRec P.ht x).dim _ _ (h i))
  have mem : ∀ i, ∀ b ∈ rec' x _ (π i), b ∈ ∑ i, rec' x _ (π i) := fun i b hb =>
    Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hb⟩
  obtain ⟨γ, o, f, L⟩ := stage h e β' σ fun i => by
    obtain ⟨⟨ρ, gρ, q⟩, ir⟩ := (P.z1 x _ (β' i) (σ i)).2 (a i) (g i) (m i)
    have := gρ.2.1
    refine emb_iso (quo_emb (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (ir.2 ?_) q) ((isRec P.ht x).inj _ _ _ gρ (good_reidx _ (h i)) ?_)
    · rw [← e1]; exact fun b hb c hc => u b (mem i b hb) c (mem i c hc)
    · rw [rec_reidx P _ (h i), (isRec P.ht x).lang _ _ _ _ ρ (g i) (m i) gρ q, e1]
  have e2 : ∑ k, ({a (o k).1 (o k).2} : Par x) = ∑ i, rec' x _ (π i) := by
    simp only [e1]
    rw [Equiv.sum_comp o fun k => ({a k.1 k.2} : Par x), Fintype.sum_sigma]
  have g2 : ∀ k, (reidx (f k) (σ _ _)).Good ∧ rec' x _ (reidx (f k) (σ _ _)) = {a (o k).1 (o k).2} := fun k =>
    ⟨good_reidx _ (g _ _).1, (rec_reidx P _ (g _ _).1).trans (g _ _).2⟩
  have m2 : ∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a (o i).1 (o i).2) (a (o j).1 (o j).2) := fun i j _ =>
    u _ (e2 ▸ AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩) _ (e2 ▸ AutomorphicComparison.mem_sum_sing.2 ⟨j, rfl⟩)
  obtain ⟨i1, i2⟩ := L.irr (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (ind_ne h) (((P.z1 x _ γ _).2 _ g2 m2).2.2 (e2 ▸ u))
  exact ⟨i1, fun ρ gρ q => ((isRec P.ht x).lang _ _ _ _ ρ g2 m2 gρ (i2 ρ q)).trans e2⟩
end AutomorphicRepresentationsGL.Lc
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc WeilDeligneTheory SymplecticTransfer
variable {x : Pt} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem ex_cpow (x : Pt) {c : ℂ} (h : c ≠ 0) : ∃ z : ℂ, (x.q : ℂ) ^ z = c ∧ z.re = Real.log ‖c‖ / Real.log x.q := by
  have h1 : (1 : ℝ) < x.q := by exact_mod_cast (weil.phi x).2.2.1
  have h2 : ((Real.log x.q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos h1).ne'
  refine ⟨Complex.log c / (Real.log x.q : ℝ), ?_, by rw [Complex.div_ofReal_re, Complex.log_re]⟩
  rw [Complex.cpow_def_of_ne_zero (q_ne weil x), ← Complex.natCast_log, mul_div_cancel₀ _ h2, Complex.exp_log h]
def un (x : Pt) (z : ℂ) : IrrF x × ℝ := tw1 z ((trivialIrreducibleWeilCharacter x.k x.P, 0), 0)
theorem twistPoint_twistPoint (z w) (a : IrrF x × ℝ) : tw1 w (tw1 z a) = tw1 (z + w) a :=
  Prod.ext (Prod.ext (Subtype.ext (by simp [tw1, twI, add_mul, nrm_add weil, mul_assoc])) rfl) (by simp [tw1, add_assoc])
theorem unramified_unramifiedPoint (z) : (locOf x).unr (un x z).1 := ⟨rfl, unramified_twistIrr_iff.2 fun _ hg => trivialIrreducibleWeilCharacter_apply ((weil.le x).1 hg)⟩
theorem satake_unramifiedPoint (z) : (locOf x).ev (un x z).1 * ((locOf x).q : ℂ) ^ (-((un x z).2 : ℂ)) = (x.q : ℂ) ^ (-z) := by
  show ((trivialIrreducibleWeilCharacter x.k x.P).1 _ * nrm x.k x.P _ _) * ((x.q : ℝ) : ℂ) ^ (-((0 + z.re : ℝ) : ℂ)) = _
  rw [trivialIrreducibleWeilCharacter_apply (weil.phi x).1, P.nrm_Phi, one_mul, Complex.ofReal_natCast, ← Complex.cpow_add _ _ (q_ne weil x)]
  congr 1; conv_rhs => rw [← Complex.re_add_im z]
  simp only [zero_add]; ring
theorem exists_unramifiedPoint_eq {a : BoundedIrreducibleWeilCharacter x.k x.P} (h : IsUnramifiedIrreducible a) (t : ℝ) : ∃ z, un x z = ((a, 0), t) := by
  have h1 := h.norm weil x
  obtain ⟨z, e, r⟩ := ex_cpow x (c := (a.1 (Phi x.k x.P))⁻¹) (inv_ne_zero (norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)))
  have : z = z.im * Complex.I := Complex.ext (by simpa [h1] using r) (by simp)
  refine ⟨t + z.im * Complex.I, Prod.ext (Prod.ext (Subtype.ext (funext fun g => ?_)) rfl) (by simp [un, tw1])⟩
  by_cases hg : g ∈ x.W
  · show (trivialIrreducibleWeilCharacter x.k x.P).1 g * nrm x.k x.P _ g = a.1 g
    rw [trivialIrreducibleWeilCharacter_apply hg, h.val weil x hg, nrm, Complex.cpow_int_mul]
    simp [← this, e]
  · exact (BoundedIrreducibleWeilCharacter.not_mem _ hg).trans (BoundedIrreducibleWeilCharacter.not_mem _ hg).symm
theorem sat_sum (z : Fin n → ℂ) : sat (l := locOf x) (∑ a, {un x (z a)}) = Finset.univ.val.map fun a => (x.q : ℂ) ^ (-z a) := by
  rw [AutomorphicComparison.sum_sing, sat, Multiset.map_map]; exact Multiset.map_congr rfl fun a _ => satake_unramifiedPoint _
theorem twistParameter_sum_unramified (w) (z : Fin n → ℂ) : twP w (∑ a, {un x (z a)}) = ∑ a, {un x (z a + w)} := by
  rw [AutomorphicComparison.sum_sing, AutomorphicComparison.sum_sing, twP, Multiset.map_map]; exact Multiset.map_congr rfl fun a _ => twistPoint_twistPoint _ _ _
theorem HasBorelExponent.conj {ρ ρ' : Rp (GLv (Fin n) x.v)} {w} (σ : ℂ ≃+* ℂ) (e : ρ.Y ≃+ ρ'.Y) (h1 : ∀ (c : ℂ) y, e (c • y) = σ c • e y)
    (h2 : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) : HasBorelExponent ρ w → ∃ w', HasBorelExponent ρ' w' ∧ ∀ a, (x.q : ℂ) ^ w' a = σ ((x.q : ℂ) ^ w a) :=
    fun ⟨q, q0, hq⟩ => by
  choose w' hw _ using fun a => ex_cpow x (c := σ ((x.q : ℂ) ^ w a)) (σ.map_ne_zero_iff.2 fun e =>
    q_ne weil x ((Complex.cpow_eq_zero_iff _ _).1 e).1)
  refine ⟨w', ⟨⟨⟨fun y => σ (q (e.symm y)), by simp⟩, fun c y => ?_⟩, fun h => q0 (LinearMap.ext fun y => ?_),
    fun b hb y => ?_⟩, hw⟩
  · obtain ⟨y, rfl⟩ := e.surjective y; obtain ⟨c, rfl⟩ := σ.surjective c
    simp [← h1]
  · simpa using LinearMap.congr_fun h (e y)
  · show σ (q (e.symm (ρ'.π b y))) = _ * σ (q (e.symm y))
    rw [show e.symm (ρ'.π b y) = ρ.π b (e.symm y) from e.injective (by simp [h2]), hq b hb, map_mul, map_prod]
    refine congrArg (· * σ (q (e.symm y))) (Finset.prod_congr rfl fun a _ => ?_)
    obtain ⟨k, hk⟩ := exists_norm_zpow (hb.ne a)
    rw [hk, zpow_cpow (residueCard_pos₃ _), zpow_cpow (residueCard_pos₃ _), q_eq, Complex.cpow_int_mul, Complex.cpow_int_mul,
      Complex.ofReal_natCast, hw, map_zpow₀]
theorem good_conj {ρ ρ' : Rp (GLv (Fin n) x.v)} (σ : ℂ ≃+* ℂ) (e : ρ.Y ≃+ ρ'.Y) (h1 : ∀ (c : ℂ) y, e (c • y) = σ c • e y)
    (h2 : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) (h : ρ.Good) : ρ'.Good := by
  let E : ρ.Y →ₛₗ[σ.toRingHom] ρ'.Y := ⟨e.toAddMonoidHom.toAddHom, h1⟩
  have := h.2.1
  refine ⟨fun y => ?_, e.injective.nontrivial, fun W hW => (h.2.2 (W.comap E) fun g y hy => ?_).imp (fun h => ?_) fun h => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective y
    simpa [← h2] using h.1 y
  · show e _ ∈ W
    rw [h2]; exact hW g _ hy
  · refine eq_bot_iff.2 fun y hy => ?_
    obtain ⟨y, rfl⟩ := e.surjective y
    simp [show y = 0 from h.le (show y ∈ W.comap E from hy)]
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨y, rfl⟩ := e.surjective y
    exact h.ge (Submodule.mem_top (x := y))
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems)
include P W
theorem rec_nu (h : Fintype.card ι = 1) (z) : rec' x ι ((triv _).tw z) = {un x z} := by
  rw [rec_tw W P good_triv, rec_triv W P h]; rfl
theorem card_eq_one_and_norm_det_cpow_of_rec_eq_un {ρ : Rp (GLv ι x.v)} {z} (g : ρ.Good) (h : rec' x ι ρ = {un x z}) : Fintype.card ι = 1 ∧
    ∀ g, ρ.π g = (‖g.val.det‖ : ℂ) ^ z • 1 := by
  have c : Fintype.card ι = 1 := by
    rw [← (isRec P.ht x).dim ι ρ g, h]; simpa [parameterDim] using ((W.laws x).unr_dim _ (unramified_unramifiedPoint z)).1
  obtain ⟨e, he⟩ := (isRec P.ht x).inj ι _ _ g (good_tw good_triv z) (h.trans (rec_nu W P c z).symm)
  exact ⟨c, fun g => LinearMap.ext fun y => e.injective ((he g y).trans (map_smul e _ y).symm)⟩
theorem exists_hasBorelExponent {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (u : Unr (sup (rec' x _ ρ))) : ∃ w, HasBorelExponent ρ w := by
  obtain ⟨β, σ, c, m⟩ := emb_sc W P g
  rw [← cs_sup W P ⟨n, ρ, β, σ, g, rfl, c, m.subquotient_of_embedding, rfl⟩, AutomorphicComparison.unr_sum] at u
  choose a t ha using fun i => ((isRec P.ht x).sc _ _ (ne_B _ i) (c i).1).1 (c i).2
  choose z hz using fun i => exists_unramifiedPoint_eq (u i _ (ha i ▸ Multiset.mem_singleton_self _)).2 (t i)
  have k := fun i => card_eq_one_and_norm_det_cpow_of_rec_eq_un W P (c i).1 ((ha i).trans (congrArg _ (hz i).symm))
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 m
  obtain ⟨y, hy⟩ := not_forall.1 fun e => q0 (LinearMap.ext e)
  obtain ⟨l0, h0⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  refine ⟨fun a => β.rho (β.blk a) + z (β.blk a), l0 ∘ₗ q, fun e => ?_, fun b hb y => ?_⟩
  · simpa [h0] using LinearMap.congr_fun e y
  · obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := b) fun a c h => hb a c (β.mono.reflect_lt h)
    have bi : Function.Bijective β.blk := ⟨fun a c h => congrArg Subtype.val
      (Fintype.card_le_one_iff.1 (k _).1.le (⟨a, h⟩ : β.B (β.blk c)) ⟨c, rfl⟩), β.surj⟩
    rw [LinearMap.comp_apply, hq l b y hl, act]
    simp only [(k _).2, map_smul', PiTensorProduct.map_one, LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine (Fintype.prod_bijective _ bi _ _ fun a => ?_).symm
    rw [det_eq_elem_of_card_eq_one (k _).1 ⟨a, rfl⟩, ← hl.2, Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hb.ne a)))]; simp
theorem support_eq_sum_of_hasBorelExponent {ρ : Rp (GLv (Fin n) x.v)} {w} (g : ρ.Good) (h : HasBorelExponent ρ w) :
    sup (rec' x _ ρ) = ∑ a, {un x (w a - rhoB n a)} := by
  rw [supp W P _ _ _ ρ (fun _ => good_triv) g (h.emb g rho_borel).subquotient_of_embedding]
  simp only [rec_nu W P (card_borel _)]
  exact sup_unr (AutomorphicComparison.unr_sum.2 fun i a ha => Multiset.mem_singleton.1 ha ▸ unramified_unramifiedPoint _)
theorem st_iff {ρ : Rp (GLv (Fin n) x.v)} (hn : 0 < n) (g : ρ.Good) :
    IsSt ρ ↔ ∃ a t, IsUnramifiedIrreducible a ∧ rec' x _ ρ = {((a, n - 1), t)} := by
  have e : ∀ z : ℂ, ParabolicInducedSpace (borel n) (fun _ => (triv _).tw z) (fun i => -rhoB n i) =
      ParabolicInducedSpace (v := x.v) (borel n) (fun _ => triv _) fun i : Fin n => z - rhoB n i := fun z =>
    (ind_tw (β := borel n) (π := fun _ => triv _) (z := fun _ => z) _).trans (congrArg _ (funext fun i => (sub_eq_add_neg _ _).symm))
  have k : ∀ z (i : Fin (borel n).r), ((triv (GLv ((borel n).B i) x.v)).tw z).Good ∧
      rec' x _ ((triv (GLv ((borel n).B i) x.v)).tw z) = {(((un x z).1.1, 0), (un x z).2)} :=
    fun z i => ⟨good_tw good_triv z, rec_nu W P (card_borel i) z⟩
  constructor
  · rintro ⟨-, z, q⟩
    exact ⟨_, _, (unramified_unramifiedPoint z).2, (isRec P.ht x).seg n (borel n) _ _ _ ρ hn (k z) g (by rw [← e] at q; exact q)⟩
  · rintro ⟨a, t, u, h⟩
    obtain ⟨z, hz⟩ := exists_unramifiedPoint_eq u t
    obtain ⟨ρ', g', q⟩ := (P.z1 x n (borel n) _).1 _ _ (k z)
    refine ⟨g, z, ?_⟩
    rw [← e]
    refine quo_iso q ((isRec P.ht x).inj _ _ _ g' g ?_)
    rw [(isRec P.ht x).seg n (borel n) _ _ _ ρ' hn (k z) g' q, h, hz]; rfl
theorem sat_sph {ρ : Rp (GLv (Fin n) x.v)} {w} (g : ρ.Good) (s : ρ.Sph) (h : HasBorelExponent ρ w) :
    sat (rec' x _ (ρ.tw ((1 - (n : ℂ)) / 2))) =
      Finset.univ.val.map fun a : Fin n => ((x.q : ℂ) ^ w a)⁻¹ * (x.q : ℂ) ^ ((n : ℤ) - 1 - a) := by
  rw [rec_tw W P g, ← sup_unr ((P.cas x _ ρ g).1 s), support_eq_sum_of_hasBorelExponent W P g h, twistParameter_sum_unramified, sat_sum]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [← Complex.cpow_neg, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ (q_ne weil x), rhoB]
  congr 1; push_cast; ring
theorem sq (a : IrrF x) (h : Fintype.card ι = (locOf x).dim a) : ∃ δ : SqInt x.v ι, rec' x ι (AutomorphicComparison.squareIntegrableRep δ) = {(a, 0)} := by
  obtain ⟨ρ, g, e⟩ := (isRec P.ht x).surj ι {(a, 0)} (by simpa [parameterDim] using h.symm)
  obtain ⟨δ, d⟩ := (P.z93 _ ι ρ (Fintype.card_pos_iff.1 (h ▸ (W.laws x).dim_pos a)) g).2 ⟨a, e⟩
  exact ⟨δ, (rec_iso P g d).symm.trans e⟩
theorem unramified_char_of_rec (ρ : Rp (GLv ι x.v)) (a : IrrF x) (g : ρ.Good) (h : rec' x ι ρ = {(a, 0)}) (u : (locOf x).unr a) :
    (∀ k ∈ IntegralGLSubgroup x.v ι, ρ.π k = 1) ∧ ∀ g : GLv ι x.v, g.val.det = (unif x.v).val → ρ.π g = (locOf x).ev a • 1 := by
  obtain ⟨a, j⟩ := a
  obtain rfl : j = 0 := u.1
  obtain ⟨z, hz⟩ := exists_unramifiedPoint_eq u.2 0
  have k := (card_eq_one_and_norm_det_cpow_of_rec_eq_un W P g (h.trans (congrArg _ hz.symm))).2
  refine ⟨fun g hg => by simp [k, norm_det_integralGLSubgroup hg], fun g hg => ?_⟩
  have := satake_unramifiedPoint (x := x) z
  rw [hz] at this
  rw [k, hg, norm_unif, ← _root_.zpow_neg_one, zpow_cpow (residueCard_pos₃ _), q_eq]
  congr 1
  simpa using this.symm
theorem zelevinsky (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (z) (g : ∀ i, (π i).Good)
    (u : Unlinked (∑ i, rec' x _ ((π i).tw (z i)))) : ParabolicInducedSpace β π z ≠ ⊥ ∧
    (∀ I ≤ ParabolicInducedSpace β π z, IsRightInvariantSpace I → I = ⊥ ∨ I = ParabolicInducedSpace β π z) ∧
    ∀ ρ : Rp (GLv (Fin n) x.v), ρ.Good → Quo (ParabolicInducedSpace β π z) ρ → rec' x _ ρ = ∑ i, rec' x _ ((π i).tw (z i)) := by
  have := zelevinsky_irreducible_induced_and_rec_eq_sum W P (fun i => good_tw (g i) (z i)) u
  rw [induced_twist_zero_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩
end Lc
open SymmetricPowerDeduction.Loc WeilDeligneTheory SymplecticTransfer Lc
theorem recX (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) : T.LocalLanglandsCompatibilities := fun x => by
  refine ⟨fun ι _ _ ρ z g => ⟨good_tw g z, by rw [rec_tw W P g, tenP_normCharacter_eq_twist]⟩, fun n ρ hn g => ⟨st_iff W P hn g, ?_⟩,
    fun n β π z ρ => supp W P β π z ρ, fun n ρ ρ' σ g s ⟨e, h1, h2⟩ => ?_⟩
  · rintro (h | ⟨y, h0, h⟩)
    · obtain ⟨a, t, u, e⟩ := (st_iff W P hn g).1 h
      obtain ⟨w, hw⟩ := exists_hasBorelExponent W P g (by
        rw [e]; intro b hb
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (Multiset.singleton_bind _ _).le hb)
        exact ⟨rfl, u⟩)
      exact hw.fixes_iwahori_of_borelExponent g.1
    · exact ⟨y, h0, fun k hk => h k ((Subgroup.closure_le _).2 (fun _ h => h.1) hk)⟩
  · have g' := good_conj σ e h1 h2 g
    have s' : ρ'.Sph := let ⟨y, a, b⟩ := s; ⟨e y, by simpa, fun k hk => by rw [← h2, b k hk]⟩
    obtain ⟨w, hw⟩ := exists_hasBorelExponent W P g (by rw [sup_unr ((P.cas x _ ρ g).1 s)]; exact (P.cas x _ ρ g).1 s)
    obtain ⟨w', hw', e⟩ := hw.conj σ e h1 h2
    refine ⟨g', s', ?_⟩
    rw [sat_sph W P g s hw, sat_sph W P g' s' hw', Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by simp [e]
def localLanglandsCorrespondence₂ [Fact CharCusp] (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (X : GaloisHodgeTateData) : AutomorphicComparison.LLC (world X) where
  rec' {K v ι} _ _ ρ := rec' (pt K v) ι ρ
  dim {K v} _ _ _ ρ := (isRec P.ht (pt K v)).dim _ ρ
  inj {K v} _ _ _ ρ ρ' := (isRec P.ht (pt K v)).inj _ ρ ρ'
  sq {K v} _ _ _ := sq (x := pt K v) W P
  tw {K v} _ _ _ _ _ _ g := (rec_tw (x := pt K v) W P g _).trans
    ((twistParameter_real_add _ _ _).trans (congrArg _ (rec_tw (x := pt K v) W P g _).symm))
  sph {K v} _ _ _ ρ z g := (iff_of_eq (congrArg Unr (rec_tw (x := pt K v) W P g z))).trans
    (unramified_twistParameter_iff.trans (P.cas (pt K v) _ ρ g).symm)
  cft {K v} _ _ _ := unramified_char_of_rec (x := pt K v) W P
  supp {K v} _ := supp (x := pt K v) W P
  lang {K v} _ := lang (x := pt K v) W P
  zelevinsky {K v} _ := zelevinsky (x := pt K v) W P
theorem localLanglandsCorrespondence₂_squareIntegrableParameterBounded [Fact CharCusp] (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (X : GaloisHodgeTateData) : AutomorphicComparison.SquareIntegrableParameterBounded (localLanglandsCorrespondence₂ W P X) :=
  fun K v ι _ _ δ t h => let ⟨a, e⟩ := sq_tw (x := pt K v) W P δ h (t * Complex.I)
    ⟨a, e.trans (congrArg (fun s : ℝ => ({(a, s)} : Par (pt K v))) (by simp))⟩
theorem llc (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) : T.LocalLanglandsCorrespondence₆ := fun {_} X => ⟨localLanglandsCorrespondence₂ W P X, fun _ _ _ _ _ _ => rfl, localLanglandsCorrespondence₂_squareIntegrableParameterBounded W P X⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
theorem adm : Adm := fun x => LocalHarmonicAnalysis.inIrrAdm x.v
namespace Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc WeilDeligneTheory SymplecticTransfer
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
variable (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskySegmentProducts) (B : SupercuspidalSupportUnique)
include P
theorem rec_iso {ρ ρ' : Rp (GLv ι x.v)} (h : ρ.Good) (e : IsIsomorphicRep ρ ρ') : rec' x ι ρ = rec' x ι ρ' :=
  (isRec P x).iso ι ι (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y => by
    have : rx (.refl ι) g = g := Units.ext rfl
    rw [reidx_pi, this]; exact he g y⟩)
theorem rec_reidx (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : ρ.Good) : rec' x ι' (reidx e ρ) = rec' x ι ρ :=
  ((isRec P x).iso ι ι' e ρ _ h RIso.refl).symm
include W
theorem rec_tw {ρ : Rp (GLv ι x.v)} (h : ρ.Good) (z) : rec' x ι (ρ.tw z) = twP z (rec' x ι ρ) := by
  rw [tw_eq, (isRec P x).tw ι ρ _ h (E.continuous_normQuasicharacter z), ← tenP_normCharacter_eq_twist, parameterOfQuasicharacter, ← one_mul (E.om x z), E.character_mul_normQuasicharacter W.rc, chQ_one_eq_triv,
    mul_comm]
theorem rec_triv (h : Fintype.card ι = 1) : rec' x ι (triv _) = {((trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} := by
  have e := (Fintype.equivFinOfCardEq h).symm
  rw [(isRec P x).iso ι (Fin 1) e _ (twC (triv _) ((1 : x.Kˣ →* ℂˣ).comp GeneralLinearGroup.det)) good_triv
    ⟨.refl ℂ ℂ, fun g y => (one_smul ℂ y).symm⟩, (isRec P x).gl1 1 continuous_const, parameterOfQuasicharacter, chQ_one_eq_triv]
  have := tenP_normCharacter_eq_twist (x := x) {((trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} 0
  rw [twistParameter_singleton, nrm_zero, one_mul] at this
  simp only [tw1, Complex.zero_im, twistIrr_zero, Complex.zero_re, add_zero] at this
  rw [← this]
  refine Eq.trans ?_ (Multiset.singleton_bind _ _).symm
  refine (Multiset.map_id _).symm.trans ((Multiset.bind_singleton _ _).symm.trans (Multiset.bind_congr fun b _ => ?_))
  show _ = ((locOf x).ten (locOf x).one b.1).map _
  rw [(W.laws x).oneTensor]; simp
theorem emb_sc {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) : ∃ (β : Blocks n) (σ : ∀ i, Rp (GLv (β.B i) x.v)),
    (∀ i, (σ i).Good ∧ SCusp (σ i)) ∧ Emb (ParabolicInducedSpace β σ 0) ρ := by
  obtain ⟨𝔤, sc, z, T, a, b, c, -⟩ := LocalHarmonicAnalysis.exists_emb ρ.π h.1 h.2
  refine ⟨𝔤.β, fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (z i), fun i => ⟨good_tw (AutomorphicComparison.sq_good _) _, ?_⟩, T, a, fun y => ?_, c⟩
  · have : SCusp (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)) := fun c ⟨b, hb⟩ y =>
      (LocalHarmonicAnalysis.Jac.sq_cusp _ (sc i) (fun a => if a ≤ c then 1 else 0) trivial fun e => by
        simpa [hb.not_ge] using e c b trivial).ge (Submodule.mem_top (x := y))
    obtain ⟨a, t, e⟩ := ((isRec P x).sc _ _ (ne_B _ i) (AutomorphicComparison.sq_good _)).1 this
    exact ((isRec P x).sc _ _ (ne_B _ i) (good_tw (AutomorphicComparison.sq_good _) _)).2
      ⟨_, _, by rw [rec_tw W P (AutomorphicComparison.sq_good _), e]; rfl⟩
  · rw [induced_twist_zero_eq]; exact b y
theorem exists_cuspidalSupport_sum_of_subquotient {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {ρ} (h : ∀ i, (π i).Good) (g : Rp.Good ρ)
    (s : IsSubquotientRep (ParabolicInducedSpace β π 0) ρ) : ∃ S : Fin β.r → Par x, (∀ i, IsCuspidalSupport (rec' x _ (π i)) (S i)) ∧ IsCuspidalSupport (rec' x _ ρ) (∑ i, S i) := by
  let e := fun i => monoEquivOfFin (β.B i) rfl
  choose β' σ c m using fun i => emb_sc W P (good_reidx (e i).toEquiv (h i))
  obtain ⟨γ, o, f, L⟩ := stage h e β' σ m
  refine ⟨fun i => ∑ j, rec' x _ (σ i j), fun i => ⟨_, _, _, _, good_reidx _ (h i), rec_reidx P _ (h i), c i,
    (m i).subquotient_of_embedding, rfl⟩, n, ρ, γ, _, g, rfl, fun k => ⟨good_reidx _ (c _ _).1, ?_⟩, L.subquotient_mono s, ?_⟩
  · rw [(isRec P x).sc _ _ (ne_B _ k) (good_reidx _ (c _ _).1), rec_reidx P _ (c _ _).1]
    exact ((isRec P x).sc _ _ (ne_B _ _) (c _ _).1).1 (c _ _).2
  · simp only [fun k => rec_reidx P (f k) (c _ _).1]
    rw [Equiv.sum_comp o fun k => rec' x _ (σ k.1 k.2), Fintype.sum_sigma]
theorem std {φ : Par x} (h : parameterDim φ = n) : ∃ (β : Blocks n) (a : Fin β.r → IrrF x × ℝ) (π : ∀ i, Rp (GLv (β.B i) x.v)),
    φ = ∑ i, {a i} ∧ (∀ i, (π i).Good ∧ rec' x _ (π i) = {a i}) ∧ Antitone fun i => (a i).2 := by
  obtain ⟨β, a, e, c, m⟩ := AutomorphicComparison.exists_blocks φ (fun a => (locOf x).dim a.1) Prod.snd (fun _ _ => (W.laws x).dim_pos _) h
  choose π g using fun i => (isRec P x).surj (β.B i) {a i} (by simp [parameterDim, c])
  exact ⟨β, a, π, e, g, m⟩
include Z
theorem cs_seg (a : IrrF x × ℝ) : IsCuspidalSupport {a} (sup {a}) := by
  obtain ⟨⟨a, j⟩, t⟩ := a
  obtain ⟨β, u, e, c, -⟩ := AutomorphicComparison.exists_blocks (Multiset.replicate (j + 1) ()) (fun _ => (locOf x).dim (a, 0))
    (fun _ => 0) (fun _ _ => (W.laws x).dim_pos _) rfl
  have hr : β.r = j + 1 := by simpa using (congrArg Multiset.card e).symm
  choose π g hπ using fun i => (isRec P x).surj (β.B i) {((a, 0), t)} (by simp [parameterDim, c])
  obtain ⟨ρ, gρ, q⟩ := (Z x _ β π).1 a t fun i => ⟨g i, hπ i⟩
  obtain ⟨b, -⟩ := β.surj ⟨0, by omega⟩
  have e2 : ∀ i, rec' x _ ((π i).tw (-rhoB β.r i)) = {((a, 0), t - ((j : ℝ) / 2 - i))} := fun i => by
    have : -rhoB β.r i = ((-((j : ℝ) / 2 - i) : ℝ) : ℂ) := by simp [rhoB, hr]
    rw [rec_tw W P (g i), hπ, this, twistParameter_singleton, tw1, Complex.ofReal_im, Complex.ofReal_re, twistIrr_zero, sub_eq_add_neg t]
  refine ⟨_, ρ, β, fun i => (π i).tw (-rhoB β.r i), gρ, ?_, fun i => ⟨good_tw (g i) _,
    ((isRec P x).sc _ _ (ne_B _ _) (good_tw (g i) _)).2 ⟨_, _, e2 i⟩⟩, ?_, ?_⟩
  · rw [(isRec P x).seg _ β π a t ρ b.pos (fun i => ⟨g i, hπ i⟩) gρ q, hr]; rfl
  · rw [induced_twist_zero_eq]; exact subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q
  · simp only [e2]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ({((a, 0), t - ((j : ℝ) / 2 - i))} : Par x)), hr, ← Finset.sum_range_reflect]
    refine (Multiset.singleton_bind _ _).trans ((Multiset.bind_singleton _ _).symm.trans (Finset.sum_congr (s₁ := Finset.range (j + 1)) rfl fun i hi => ?_))
    have : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    simp [locOf, this]; ring
omit W Z in
include B in
theorem cs_uniq {φ S S' : Par x} : IsCuspidalSupport φ S → IsCuspidalSupport φ S' → S = S' := by
  rintro ⟨n, ρ, β, σ, g, rfl, c, s, rfl⟩ ⟨n', ρ', β', σ', g', e, c', s', rfl⟩
  obtain rfl : n' = n := by simpa [e, (isRec P x).dim _ ρ g] using ((isRec P x).dim _ ρ' g').symm
  obtain ⟨o, ho⟩ := B x _ ρ β β' σ σ' g c c' s (subquotient_of_iso s' ((isRec P x).inj _ _ _ g' g e))
  rw [← Equiv.sum_comp o]
  exact Finset.sum_congr rfl fun i _ => let ⟨f, hf⟩ := ho i; (isRec P x).iso _ _ f _ _ (c i).1 hf
include B
theorem cs_sup {φ S : Par x} (h : IsCuspidalSupport φ S) : S = sup φ := by
  obtain ⟨β, a, π, e, g, m⟩ := std W P (φ := φ) rfl
  replace m := noPrec m
  obtain ⟨ρ, gρ, q⟩ := ((Z x _ β π).2 a g m).1
  obtain ⟨S, h1, h2⟩ := exists_cuspidalSupport_sum_of_subquotient W P (fun i => (g i).1) gρ (subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q)
  rw [(isRec P x).lang _ β π a ρ g m gρ q, ← e] at h2
  rw [cs_uniq P B h h2]
  conv_rhs => rw [e, sup_sum]
  exact Finset.sum_congr rfl fun i _ => cs_uniq P B ((g i).2 ▸ h1 i) (cs_seg W P Z (a i))
theorem supp (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (z ρ) (h : ∀ i, (π i).Good) (g : Rp.Good ρ)
    (s : IsSubquotientRep (ParabolicInducedSpace β π z) ρ) : sup (rec' x _ ρ) = sup (∑ i, rec' x _ ((π i).tw (z i))) := by
  obtain ⟨S, h1, h2⟩ := exists_cuspidalSupport_sum_of_subquotient W P (fun i => good_tw (h i) (z i)) g (by rw [induced_twist_zero_eq]; exact s)
  rw [← cs_sup W P Z B h2, sup_sum]
  exact Finset.sum_congr rfl fun i _ => cs_sup W P Z B (h1 i)
end Red
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
theorem integral_haarN_comp_equiv {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
    [BorelSpace H] [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [CompactSpace H'] [MeasurableSpace H']
    [BorelSpace H'] [SecondCountableTopology H'] (e : H ≃ₜ* H') (f : H' → ℂ) :
    ∫ k, f (e k) ∂normalizedHaar H Set.univ = ∫ k, f k ∂normalizedHaar H' Set.univ := by
  have := e.isHaarMeasure_map (normalizedHaar H Set.univ)
  rw [← eq_normalizedHaar_of_measure_eq_one ((normalizedHaar H Set.univ).map e) (by rw [Measure.map_apply (map_continuous e).measurable .univ]; simp)]
  exact (integral_map_equiv e.toHomeomorph.toMeasurableEquiv f).symm
theorem map_eq_and_integral_comp_of_measure_preimage {H H' : Type} [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] [AddGroup H'] [TopologicalSpace H'] [IsTopologicalAddGroup H']
    [LocallyCompactSpace H'] [MeasurableSpace H'] [BorelSpace H'] [SecondCountableTopology H'] (e : H ≃ₜ+ H')
    {μ : Measure H} {μ' : Measure H'} [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] {B : Set H'} (hB : MeasurableSet B)
    (h : μ (e ⁻¹' B) = μ' B) (h0 : μ' B ≠ 0) (h1 : μ' B ≠ ⊤) (f : H' → ℂ) :
    μ.map e = μ' ∧ ∫ k, f (e k) ∂μ = ∫ k, f k ∂μ' := by
  have := e.isAddHaarMeasure_map μ
  have k := addHaar_unique (μ.map e) μ' (by rw [Measure.map_apply (map_continuous e).measurable hB, h]) h0 h1
  exact ⟨k, k ▸ (integral_map_equiv e.toHomeomorph.toMeasurableEquiv f).symm⟩
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L}
  {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem tv {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : IsUnit M) : (toGL M).val = M :=
  Classical.epsilon_spec (p := fun g : GL (Fin n) A => g.val = M) h
theorem blk_unit (hm : m < n) {j : ℕ} (h : GLv (Fin m) v) (x : Fin j → Fin m → Fv K v) :
    IsUnit (of fun a b : Fin n => if hb : b.val < m then
      (if ha : a.val < m then h.val ⟨a, ha⟩ ⟨b, hb⟩ else
        if hj : a.val - m < j then x ⟨a - m, hj⟩ ⟨b, hb⟩ else 0) else if a = b then (1 : Fv K v) else 0) := by
  rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin, injective_iff_map_eq_zero]
  intro y hy
  have h1 : h.val *ᵥ (fun b => y (b.castLE hm.le)) = 0 := funext fun a => by
    refine Eq.trans ?_ (congrFun hy (a.castLE hm.le))
    simp only [mulVecLin_apply, mulVec, dotProduct, of_apply]
    refine Finset.sum_of_injOn (Fin.castLE hm.le) (Fin.castLE_injective _).injOn (by simp) (fun b _ hb => ?_)
      fun b _ => by simp
    have : ¬ b.val < m := fun e => hb ⟨⟨b, e⟩, by simp, rfl⟩
    have e : a.castLE hm.le ≠ b := by rintro rfl; exact this a.2
    simp [this, e]
  have h2 : ∀ b : Fin n, b.val < m → y b = 0 := fun b hb =>
    congrFun ((mulVec_injective_iff_isUnit.2 h.isUnit) (h1.trans (mulVec_zero _).symm)) ⟨b, hb⟩
  funext a
  by_cases ha : a.val < m
  · exact h2 a ha
  refine Eq.trans ?_ (congrFun hy a)
  simp only [mulVecLin_apply, mulVec, dotProduct, of_apply]
  rw [Finset.sum_eq_single a (fun b _ e => by by_cases hb : b.val < m <;> simp [hb, h2, e.symm]) (by simp)]
  simp [ha]
theorem isUnit_partialWeylMatrix (hm : m < n) : IsUnit (of fun a b : Fin n => if a.val < m then (if a = b then (1 : Fv K v) else 0)
    else if a.val + b.val + 1 = n + m then 1 else 0) := by
  rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin, injective_iff_map_eq_zero]
  intro y hy
  funext a
  by_cases ha : a.val < m
  · simpa [mulVec, dotProduct, ha] using congrFun hy a
  refine Eq.trans ?_ (congrFun hy ⟨n + m - 1 - a, by omega⟩)
  simp only [mulVecLin_apply, mulVec, dotProduct, of_apply]
  have : ¬ n + m - 1 - a.val < m := by omega
  rw [Finset.sum_eq_single a (fun b _ e => by
    have : ¬ n + m - 1 - a.val + b + 1 = n + m := fun k => e (Fin.ext (by omega))
    simp [*]) (by simp), if_neg this, if_pos (by omega), one_mul]
structure IsNormPreservingLocalIso (c : Fv K v ≃+* Fv L w) : Prop where
  nrm : ∀ a, ‖c a‖ = ‖a‖
  q : qv v = qv w
variable {c : Fv K v ≃+* Fv L w}
abbrev gm (c : Fv K v ≃+* Fv L w) : GLv ι v →* GLv ι w := GeneralLinearGroup.map c.toRingHom
abbrev pull (c : Fv K v ≃+* Fv L w) (ρ : Rp (GLv ι w)) : Rp (GLv ι v) := ⟨ρ.Y, ρ.π.comp (gm c)⟩
def pψ (c : Fv K v ≃+* Fv L w) (ψ : AddChar (Fv L w) Circle) : AddChar (Fv K v) Circle :=
  ψ.compAddMonoidHom c.toAddMonoidHom
theorem gm_val (g : GLv ι v) (a b) : (gm c g).val a b = c (g.val a b) := rfl
theorem gm_gm (g : GLv ι w) : gm c (gm c.symm g) = g := Units.ext (Matrix.ext fun a b => by simp [gm_val])
theorem gm_surj : Function.Surjective (gm c : GLv ι v → _) := fun g => ⟨_, gm_gm g⟩
theorem gm_det (g : GLv ι v) : (gm c g).val.det = c g.val.det := (c.toRingHom.map_det g.val).symm
theorem gm_toGL {M : Matrix (Fin n) (Fin n) (Fv K v)} (h : IsUnit M) : gm c (toGL M) = toGL (M.map c) :=
  Units.ext ((congrArg (·.map c) (tv h)).trans (tv (h.map c.toRingHom.mapMatrix)).symm)
theorem IsNormPreservingLocalIso.symm (h : IsNormPreservingLocalIso c) : IsNormPreservingLocalIso c.symm := ⟨fun a => by rw [← h.nrm]; simp, h.q.symm⟩
theorem IsNormPreservingLocalIso.cont (h : IsNormPreservingLocalIso c) : Continuous c := (AddMonoidHomClass.isometry_of_norm c h.nrm).continuous
theorem IsNormPreservingLocalIso.gcont (h : IsNormPreservingLocalIso c) : Continuous (gm c : GLv ι v → _) :=
  cont_gl (fun i j => h.cont.comp (gl_entry_cont i j)) fun i j => h.cont.comp (gl_inv_entry_cont i j)
theorem IsNormPreservingLocalIso.norm_det_map₂ (h : IsNormPreservingLocalIso c) (g : GLv ι v) : ‖(gm c g).val.det‖ = ‖g.val.det‖ := by rw [gm_det, h.nrm]
theorem IsNormPreservingLocalIso.map_mem_integralGL_iff₃ (h : IsNormPreservingLocalIso c) {g : GLv ι v} : gm c g ∈ IntegralGLSubgroup w ι ↔ g ∈ IntegralGLSubgroup v ι := by
  simp only [mem_integralGL_iff_norm_det, h.norm_det_map₂, IsIntegralMatrix₃, gm_val, h.nrm]
theorem IsNormPreservingLocalIso.intN (h : IsNormPreservingLocalIso c) (f : GLv (Fin m) w → ℂ) : intN (fun g => f (gm c g)) = intN f := by
  refine tsum_congr fun μ => ?_
  rw [show δnh v μ = δnh w μ by simp only [δnh, h.q]]
  congr 1
  let e : IntegralGLSubgroup v (Fin m) ≃ₜ* IntegralGLSubgroup w (Fin m) :=
    { toFun := fun k => ⟨gm c k, h.map_mem_integralGL_iff₃.2 k.2⟩, invFun := fun k => ⟨gm c.symm k, h.symm.map_mem_integralGL_iff₃.2 k.2⟩
      left_inv := fun k => Subtype.ext (gm_gm (c := c.symm) k.1), right_inv := fun k => Subtype.ext (gm_gm k.1)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      continuous_toFun := (h.gcont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (h.symm.gcont.comp continuous_subtype_val).subtype_mk _ }
  have hu : (tμ m w μ)⁻¹ * gm c (tμ m v μ) ∈ IntegralGLSubgroup w (Fin m) := by
    have : gm c (tμ m v μ) = dg fun i => Units.map c.toRingHom.toMonoidHom (unif v ^ μ i) :=
      Units.ext (Matrix.ext fun a b => by simp [gm_val, tμ, diagonalGL_val, diagonal_apply, apply_ite c])
    rw [this, tμ]
    refine (congrArg (· ∈ _) ((dgH.map_mul _ _).trans (congrArg (· * _) (dgH.map_inv _)))).mp (diagonal_mem_integralGL_iff.2 fun i => ?_)
    show ‖((unif w ^ μ i)⁻¹ * _ : (Fv L w)ˣ).val‖ = 1
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif_zpow]
    erw [h.nrm, norm_unif_zpow, h.q]
    exact inv_mul_cancel₀ (zpow_pos (residueCard_pos₃ w) _).ne'
  rw [← integral_mul_left_eq_self (fun k : IntegralGLSubgroup w (Fin m) => f (tμ m w μ * k.1)) ⟨_, hu⟩,
    ← integral_haarN_comp_equiv e fun k => f (tμ m w μ * ((⟨_, hu⟩ : IntegralGLSubgroup w (Fin m)) * k).1)]
  exact congrArg _ (funext fun k => congrArg f (by simp [e, mul_assoc]))
theorem IsNormPreservingLocalIso.selfDualVolume_transport (h : IsNormPreservingLocalIso c) (ψ) : selfDualVolume₂ (pψ c ψ) = selfDualVolume₂ ψ := by
  unfold AutomorphicRepresentationsGL.selfDualVolume₂
  congr 2; ext r
  simp only [Set.mem_setOf_eq, c.surjective.exists, c.surjective.forall, h.nrm]; rfl
def IsNormPreservingLocalIso.eA (h : IsNormPreservingLocalIso c) : Fv K v ≃ₜ+ Fv L w := { c with continuous_toFun := h.cont, continuous_invFun := h.symm.cont }
def IsNormPreservingLocalIso.eP (h : IsNormPreservingLocalIso c) (ι : Type) : (ι → Fv K v) ≃ₜ+ (ι → Fv L w) :=
  { AddEquiv.piCongrRight fun _ => c.toAddEquiv with
    continuous_toFun := continuous_pi fun i => h.cont.comp (continuous_apply i)
    continuous_invFun := continuous_pi fun i => h.symm.cont.comp (continuous_apply i) }
theorem haarA_integralMatrices_spec (v : Pl K) (j m : ℕ) : MeasurableSet {x : Fin j → Fin m → Fv K v | ∀ a b, ‖x a b‖ ≤ 1} ∧
    (normalizedAddHaar _ {x : Fin j → Fin m → Fv K v | ∀ a b, ‖x a b‖ ≤ 1}).IsAddHaarMeasure ∧
    normalizedAddHaar _ {x : Fin j → Fin m → Fv K v | ∀ a b, ‖x a b‖ ≤ 1} {x | ∀ a b, ‖x a b‖ ≤ 1} = 1 := by
  have : BorelSpace (Fin j → Fin m → Fv K v) := ⟨rfl⟩
  have e : {x : Fin j → Fin m → Fv K v | ∀ a b, ‖x a b‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext x; simp [pi_norm_le_iff_of_nonneg]
  rw [e]
  exact ⟨measurableSet_closedBall, normalizedAddHaar_spec (isCompact_closedBall _ _) le_rfl ⟨0, mem_interior_iff_mem_nhds.2
    (Metric.closedBall_mem_nhds _ one_pos)⟩⟩
theorem IsNormPreservingLocalIso.rankinSelbergIntegral_lt_comp_localIso (h : IsNormPreservingLocalIso c) (hm : m < n) (ψ j) (W : GLv (Fin n) w → ℂ) (W' : GLv (Fin m) w → ℂ) :
    PsiJ (pψ c ψ) j (W ∘ gm c) (W' ∘ gm c) = PsiJ ψ j W W' := funext fun s => by
  unfold PsiJ
  rw [← h.intN, h.selfDualVolume_transport]
  congr 1; funext g
  rw [h.norm_det_map₂]
  congr 3
  have : BorelSpace (Fin j → Fin m → Fv K v) := ⟨rfl⟩
  have : BorelSpace (Fin j → Fin m → Fv L w) := ⟨rfl⟩
  obtain ⟨-, a2, a3⟩ := haarA_integralMatrices_spec v j m
  obtain ⟨b1, b2, b3⟩ := haarA_integralMatrices_spec w j m
  let e : (Fin j → Fin m → Fv K v) ≃ₜ+ (Fin j → Fin m → Fv L w) :=
    { AddEquiv.piCongrRight fun _ => (h.eP _).toAddEquiv with
      continuous_toFun := continuous_pi fun i => (h.eP _).continuous.comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i => (h.eP _).symm.continuous.comp (continuous_apply i) }
  have ev : ∀ x a b, e x a b = c (x a b) := fun _ _ _ => rfl
  refine Eq.trans (integral_congr_ae (.of_forall fun x => congrArg W ?_)) (map_eq_and_integral_comp_of_measure_preimage e b1 (by
    rw [b3, ← a3]; congr 1; ext x; simp only [Set.mem_preimage, Set.mem_setOf_eq, ev, h.nrm])
    (by rw [b3]; simp) (by rw [b3]; simp) fun x => W (blk n (gm c g) x)).2
  rw [blk, gm_toGL (blk_unit hm g x), blk]
  congr 1; ext a b
  simp only [map_apply, of_apply, ev, gm_val]
  split_ifs <;> simp
theorem IsNormPreservingLocalIso.rankinSelbergIntegral_eq_comp_localIso (h : IsNormPreservingLocalIso c) (W W' : GLv (Fin n) w → ℂ) (Φ) :
    PsiE (W ∘ gm c) (W' ∘ gm c) (Φ ∘ h.eP _) = PsiE W W' Φ := funext fun s => by
  unfold PsiE
  rw [← h.intN]
  congr 1; funext g
  rw [h.norm_det_map₂]
  refine congrArg (_ * Φ · * _) (funext fun a => ?_)
  show c _ = _
  simp [vecMul, dotProduct, SymplecticTransfer.eA, gm_val, apply_ite c]
theorem IsNormPreservingLocalIso.hat (h : IsNormPreservingLocalIso c) (ψ) (Φ : (Fin n → Fv L w) → ℂ) : hat (pψ c ψ) (Φ ∘ h.eP _) = hat ψ Φ ∘ h.eP _ :=
  funext fun y => by
  simp only [AutomorphicRepresentationsGL.hat, h.selfDualVolume_transport, Function.comp]
  congr 1
  refine Eq.trans (congrArg _ (funext fun x => ?_)) (map_eq_and_integral_comp_of_measure_preimage (μ := integralVectorHaar n v) (h.eP _) (vec_ball_open one_pos).measurableSet (by
    rw [vectorVolume_unitBall, ← vectorVolume_unitBall (n := n) (v := v), vec_ball_eq zero_le_one, vec_ball_eq zero_le_one]
    congr 1; ext x; exact forall_congr' fun i => by
      show ‖c _‖ ≤ 1 ↔ _
      rw [h.nrm]) (by rw [vectorVolume_unitBall]; simp) (by rw [vectorVolume_unitBall]; simp) _).2
  refine congrArg (fun a => _ * (ψ a : ℂ)) ?_
  show c _ = _
  simp only [dotProduct, map_sum, map_mul]; rfl
theorem IsNormPreservingLocalIso.schwartzBruhat_comp (h : IsNormPreservingLocalIso c) {Φ : (Fin n → Fv L w) → ℂ} (a : Φ ∈ SchwartzBruhatSpace n w) : Φ ∘ h.eP _ ∈ SchwartzBruhatSpace n v :=
  ⟨a.1.comp_continuous (h.eP _).continuous, a.2.comp_homeomorph (h.eP _).toHomeomorph⟩
theorem tilde_gm (W : GLv (Fin n) w → ℂ) : tilde (W ∘ gm c) = tilde W ∘ gm c := funext fun g => by
  simp only [tilde, Function.comp, map_mul, map_antidiagonalMatrix]
  rw [gm_toGL ((isUnit_transpose _).2 g⁻¹.isUnit)]; rfl
theorem rightTranslate_partialWeyl_comp_localIso (hm : m < n) (W : GLv (Fin n) w → ℂ) : rt (partialLongWeylElement₂ n m v) (W ∘ gm c) = rt (partialLongWeylElement₂ n m w) W ∘ gm c :=
  funext fun g => by
  simp only [rt, Function.comp, map_mul]
  rw [partialLongWeylElement₂, gm_toGL (isUnit_partialWeylMatrix hm), partialLongWeylElement₂]
  congr 3; ext a b
  simp only [map_apply, of_apply]
  split_ifs <;> simp
theorem uni_gm {u : GLv (Fin n) v} : UniT (gm c u) ↔ UniT u := forall₃_congr fun i j _ => by
  rw [gm_val, ← c.injective.eq_iff]; simp [one_apply, apply_ite c]
theorem sup_gm (u : GLv (Fin n) v) : supA (gm c u).val = c (supA u.val) := by
  simp [supA, gm_val, apply_ite c]
theorem whittakerModel_pullback (ρ : Rp (GLv (Fin n) w)) (ψ) : Wh (pull c ρ) (pψ c ψ) = (· ∘ gm c) '' Wh ρ ψ := by
  have k : ∀ Λ : ρ.Y →ₗ[ℂ] ℂ, WhF (pull c ρ) (pψ c ψ) Λ ↔ WhF ρ ψ Λ := fun Λ => by
    simp only [WhF, (gm_surj (c := c)).forall, uni_gm, sup_gm]; rfl
  ext W
  exact ⟨fun ⟨Λ, a, y, e⟩ => ⟨_, ⟨Λ, (k Λ).1 a, y, rfl⟩, e.symm⟩,
    fun ⟨_, ⟨Λ, a, y, rfl⟩, e⟩ => ⟨Λ, (k Λ).2 a, y, e.symm⟩⟩
theorem whittakerModel_pullback_inv (ρ : Rp (GLv (Fin n) w)) (ψ) : Wh (pull c ρ) (pψ c ψ)⁻¹ = (· ∘ gm c) '' Wh ρ ψ⁻¹ :=
  (show (pψ c ψ)⁻¹ = pψ c ψ⁻¹ from AddChar.ext _ _ fun a => by simp [pψ, AddChar.inv_apply']) ▸ whittakerModel_pullback ρ ψ⁻¹
theorem gm_sc (z) : gm c (GeneralLinearGroup.scalar ι z) =
    GeneralLinearGroup.scalar ι (Units.map c.toRingHom.toMonoidHom z) :=
  Units.ext (Matrix.ext fun a b => by simp [GeneralLinearGroup.scalar, diagonal_apply, apply_ite c])
theorem sgn_pull (ρ : Rp (GLv ι w)) : centralCharacterNegOne (pull c ρ) = centralCharacterNegOne ρ := by
  unfold centralCharacterNegOne
  congr 1; funext a
  show (ρ.π _ = _) = _
  rw [gm_sc, show Units.map c.toRingHom.toMonoidHom (-1) = -1 from Units.ext (by simp)]
theorem IsNormPreservingLocalIso.quot (h : IsNormPreservingLocalIso c) : Quot v = Quot w := by funext P Ψ e; simp only [Quot, h.q]
theorem IsNormPreservingLocalIso.lFactorGenerator_eq_of_localIso (h : IsNormPreservingLocalIso c) : GeneratesLFactorIdeal v = GeneratesLFactorIdeal w := by funext P Ψ; simp only [GeneratesLFactorIdeal, h.quot]
theorem IsNormPreservingLocalIso.SBe (h : IsNormPreservingLocalIso c) (Φ) : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v ↔ Φ ∈ (· ∘ h.eP _) '' {Φ | Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n w} :=
  ⟨fun a => ⟨_, h.symm.schwartzBruhat_comp a, funext fun x => congrArg Φ (funext fun i => c.symm_apply_apply _)⟩,
    fun ⟨_, a, e⟩ => e ▸ h.schwartzBruhat_comp a⟩
theorem IsNormPreservingLocalIso.le (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} {ρ' : Rp (GLv (Fin m) w)} {ψ P Pd ε} :
    HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → HasPairLAndEpsilonFactors (pull c ρ) (pull c ρ') (pψ c ψ) P Pd ε := by
  have lt : ∀ {n m} {ρ : Rp (GLv (Fin n) w)} {ρ' : Rp (GLv (Fin m) w)}, m < n → LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε →
      LEpsilonFactorsOfLt (pull c ρ) (pull c ρ') (pψ c ψ) P Pd ε := fun hm a => by
    simpa only [LEpsilonFactorsOfLt, whittakerModel_pullback, whittakerModel_pullback_inv, Set.exists_mem_image, Set.forall_mem_image, tilde_gm, rightTranslate_partialWeyl_comp_localIso hm, h.rankinSelbergIntegral_lt_comp_localIso hm,
      sgn_pull, h.quot, h.lFactorGenerator_eq_of_localIso] using a
  rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨rfl, b⟩)
  · exact .inl ⟨a, lt a b⟩
  · exact .inr (.inl ⟨a, lt a b⟩)
  · refine .inr (.inr ⟨rfl, ?_⟩)
    simpa only [LEpsilonFactorsOfEq, h.SBe, Set.mem_setOf_eq, whittakerModel_pullback, whittakerModel_pullback_inv, Set.exists_mem_image, Set.forall_mem_image, tilde_gm, h.rankinSelbergIntegral_eq_comp_localIso, h.hat,
      sgn_pull, h.quot, h.lFactorGenerator_eq_of_localIso] using b
end AutomorphicRepresentationsGL.Ld
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac LB
section
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem cusp_fin {ρ : Rp (GLv (Fin n) v)} (h : SCusp ρ) : (glD v _).Cusp ρ.π := fun μ _ c => by
  let s := Tuple.sort (-μ)
  have an : Antitone (μ ∘ s) := fun a b e => neg_le_neg_iff.1 (Tuple.monotone_sort (-μ) e)
  have : cv ρ.π (unipotentRadicalGL (μ ∘ s) _) = ⊤ := by
    obtain ⟨a, b, e⟩ : ∃ a b, μ (s b) < μ (s a) := by
      by_contra k; push Not at k
      exact c fun a b _ => by simpa using le_antisymm (k (s.symm a) (s.symm b)) (k (s.symm b) (s.symm a))
    obtain ⟨d, hd, m⟩ := (Finset.univ.filter fun d => μ (s b) < μ (s d)).exists_max_image id ⟨a, by simpa using e⟩
    have k : ∀ a, a ≤ d ↔ μ (s b) < μ (s a) := fun a =>
      ⟨fun l => (Finset.mem_filter.1 hd).2.trans_le (an l), fun l => m a (by simpa using l)⟩
    refine eq_top_iff.2 fun y _ => cv_mono (A := unipotentRadicalGL (fun a => if a ≤ d then 1 else 0) _) (fun g hg => mem_unipotentRadicalGL.2
      fun i j l => mem_unipotentRadicalGL.1 hg i j ?_) (h d ⟨b, lt_of_not_ge fun l => lt_irrefl _ ((k b).1 l)⟩ y)
    by_cases e : i ≤ d
    · rw [if_pos e, if_pos ((k j).2 (((k i).1 e).trans_le l))]
    · rw [if_neg e]; split_ifs <;> simp
  have := cv_radGL_comp_perm_eq_top s.symm this
  rw [Function.comp_assoc, Equiv.self_comp_symm] at this; exact this
theorem reindexGL_mem_radGL_iff {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) {μ : ι → ℤ} {g : GLv ι' v} :
    rx e g ∈ unipotentRadicalGL μ _ ↔ g ∈ unipotentRadicalGL (μ ∘ e) _ := by
  simp only [mem_unipotentRadicalGL, Rad, reindexGL_val₅]
  exact ⟨fun h a b l => by simpa [one_apply] using h (e a) (e b) l,
    fun h a b l => (h (e.symm a) (e.symm b) (by simpa using l)).trans (by simp [one_apply])⟩
theorem cv_reidx_radGL {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (ρ : Rp (GLv ι v)) (μ : ι → ℤ) :
    cv (reidx e ρ).π (unipotentRadicalGL (μ ∘ e) _) = cv ρ.π (unipotentRadicalGL μ _) :=
  le_antisymm (coinvariantsKer_le₂ fun _ ha ξ => action_sub_mem_coinvariantsKer (π := ρ.π) ((reindexGL_mem_radGL_iff e).2 ha) ξ) (coinvariantsKer_le₂ fun u hu ξ => by
    have := action_sub_mem_coinvariantsKer (π := (reidx e ρ).π) ((reindexGL_mem_radGL_iff (g := rx e.symm u) e).1 (by rw [rx_rx_symm]; exact hu)) ξ
    rw [reidx_pi, rx_rx_symm] at this; exact this)
theorem cusp_of [LinearOrder ι] {ρ : Rp (GLv ι v)} (h : SCusp ρ) : (glD v _).Cusp ρ.π := fun μ _ c => by
  let e := monoEquivOfFin ι rfl
  have k : SCusp (reidx e.toEquiv ρ) := fun c ⟨b, hb⟩ y => by
    have := (cv_reidx_radGL e.toEquiv ρ fun a => if a ≤ e c then 1 else 0).ge (h (e c) ⟨e b, e.strictMono hb⟩ y)
    rw [show ((fun a => if a ≤ e c then (1 : ℤ) else 0) ∘ e.toEquiv) = fun a => if a ≤ c then 1 else 0 from
      funext fun a => by simp] at this
    exact this
  exact (cv_reidx_radGL e.toEquiv ρ μ).symm.trans (cusp_fin k (μ ∘ e.toEquiv) trivial fun k => c fun a b _ => by
      simpa using k (e.symm a) (e.symm b) trivial)
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ}
theorem tensor_vector_fixed_by_integralGL_block (hπ : ∀ i, (π i).Good) {y : ⨂[ℂ] i, (π i).Y} (i)
    (hy : ∀ k ∈ IntegralGLSubgroup v (β.B i), map (fun j => (π j).π (Pi.mulSingle (M := fun j => GLv (β.B j) v) i k j)) y = y)
    (h0 : y ≠ 0) : (π i).Sph := by
  classical
  by_contra e
  let A : ∀ j, Module.End ℂ (π j).Y := Function.update 1 i (ej (hπ i).1 integralGLSubgroup_compact)
  have A0 : A i = 0 := LinearMap.ext fun x => by
    by_contra c; exact e ⟨_, c, by simp only [A, Function.update_self]; exact ej_mem_fx _ _ x⟩
  let r : Representation ℂ (GLv (β.B i) v) (⨂[ℂ] i, (π i).Y) := (PiTensorProduct.mapMonoidHom.comp
    ⟨⟨fun l j => (π j).π (l j), by ext; simp⟩, fun a b => by ext; simp⟩).comp (MonoidHom.mulSingle (fun j => GLv (β.B j) v) i)
  have eq : ∀ x : ∀ i, (π i).Y, EqOn (π i).π r ⊤ ((PiTensorProduct.tprod ℂ).toLinearMap x i) :=
    fun x g z _ => by
      show _ = PiTensorProduct.map _ (PiTensorProduct.tprod ℂ _)
      rw [map_tprod, MultilinearMap.toLinearMap_apply]
      congr 1; funext j
      by_cases e : j = i
      · subst e; simp
      · simp [e]
  have sm : Smooth r := smooth_iff.2 fun y => by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      filter_upwards [smooth_iff.1 (hπ i).1 (x i)] with g hg
      have := eq x g (x i) trivial
      rw [hg] at this; simp only [MultilinearMap.toLinearMap_apply, Function.update_eq_self] at this
      rw [map_smul, ← this]
    | add a b ha hb => filter_upwards [ha, hb] with g a b; rw [map_add, a, b]
  refine h0 (eq_zero_of_fixed_of_mem_coinvariantsKer sm integralGLSubgroup_compact hy ?_)
  clear hy h0
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    have := (eq x).cv _ ((ej_eq_zero_iff_mem_cv (hπ i).1 integralGLSubgroup_compact).1 (by simpa [A] using LinearMap.congr_fun A0 (x i)))
    rw [MultilinearMap.toLinearMap_apply, show Function.update x i (x i) = x from Function.update_eq_self i x] at this
    exact Submodule.smul_mem _ a this
  | add a b ha hb => exact add_mem ha hb
theorem smooth_induced_rep : Smooth (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z).rep := rep_smooth _ fun _ h => (mem_I.1 h).1
theorem sph_ind (hπ : ∀ i, (π i).Good) {ρ : Rp (GLv (Fin n) v)} (g : ρ.Good) (s : ρ.Sph)
    {T : (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) →ₗ[ℂ] ρ.Y}
    (a : (ParabolicInducedSpace β π z).map T = ⊤) (b : ∀ g, ∀ f ∈ ParabolicInducedSpace β π z, T (rt g f) = ρ.π g (T f)) :
    (∃ f ∈ ParabolicInducedSpace β π z, T f ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), f k = f 1) ∧ ∀ i, (π i).Sph := by
  classical
  obtain ⟨y, y0, hy⟩ := s
  obtain ⟨f, -, hf, e⟩ := EqOn.fx (π := (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z).rep) (A := ⊤) (T := T ∘ₗ (ParabolicInducedSpace β π z).subtype) smooth_induced_rep
    integralGLSubgroup_compact (fun g f _ => b g f.1 f.2) inv_top g.1 hy (by rw [Submodule.map_comp]; simp [a])
  have fK : ∀ k ∈ IntegralGLSubgroup v (Fin n), f.1 k = f.1 1 := fun k hk => by
    simpa using congrFun (congrArg Subtype.val (hf k hk)) 1
  have f0 : f.1 1 ≠ 0 := fun e0 => y0 (by
    rw [← e, show f = 0 from Subtype.ext (funext fun g => ?_), map_zero]
    obtain ⟨l, p, k, hk, h, rfl⟩ := LA.exists_parabolic_mul_integral β g
    rw [(mem_I.1 f.2).2 l p k h, fK k hk, e0]; simp)
  refine ⟨⟨f.1, f.2, by rwa [← e] at y0, fK⟩, fun i => tensor_vector_fixed_by_integralGL_block hπ i (fun k hk => ?_) f0⟩
  have hl : ∀ j, Pi.mulSingle (M := fun j => GLv (β.B j) v) i k j ∈ IntegralGLSubgroup v _ := fun j => by
    by_cases e : j = i
    · subst e; simpa using hk
    · simp [e]
  have := (mem_I.1 f.2).2 _ _ 1 (β.hasLeviComponent_levi (Pi.mulSingle i k))
  have hk' : β.levi (Pi.mulSingle i k) ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
  rw [mul_one, fK _ hk', act, Finset.prod_eq_one fun j _ => by simp [norm_det_integralGLSubgroup (hl j)], one_smul] at this
  exact this.symm
  · simp only [Blocks.levi_val, Blocks.leviMatrix]; split_ifs
    exacts [(mem_integralGLSubgroup.1 (hl _)).1 _ _, by simp]
  · rw [(β.hasLeviComponent_levi _).det, norm_prod]; exact Finset.prod_eq_one fun j _ => norm_det_integralGLSubgroup (hl j)
theorem line {H : Type} [Group H] [TopologicalSpace H] {ρ : Rp H} (g : ρ.Good) {y} (y0 : y ≠ 0) {c : H → ℂ}
    (h : ∀ g, ρ.π g y = c g • y) : (∀ x, ∃ a : ℂ, a • y = x) ∧ ∀ g x, ρ.π g x = c g • x := by
  have := (g.2.2 (ℂ ∙ y) fun g x hx => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, h]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))).resolve_left
      (by simpa using y0)
  have k : ∀ x, ∃ a : ℂ, a • y = x := fun x => Submodule.mem_span_singleton.1 (by simp [this])
  exact ⟨k, fun g x => by obtain ⟨a, rfl⟩ := k x; rw [map_smul, h, smul_comm]⟩
theorem sph_sc [LinearOrder ι] [Nonempty ι] {σ : Rp (GLv ι v)} (g : σ.Good) (c : SCusp σ) (s : σ.Sph) :
    Fintype.card ι = 1 ∧ ∃ z, IsIsomorphicRep ((triv _).tw z) σ := by
  obtain ⟨y, y0, hy⟩ := s
  have ss := sph_cusp g.1 (cusp_of c) hy y0
  have : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
  choose a ha using fun k => (glD v _).schur g.1 g.2 (σ.π k) fun g => by
    rw [← map_mul, ← map_mul]; congr 1
    exact Units.ext (Matrix.ext fun a b => by simp [mul_apply, Subsingleton.elim _ a, mul_comm])
  have inj := smul_left_injective ℂ y0
  let χ : GLv ι v →* ℂ := ⟨⟨a, inj (by simpa using (LinearMap.congr_fun (ha 1) y).symm)⟩, fun p q => inj (by
    have := LinearMap.congr_fun (ha (p * q)) y
    rw [map_mul, ha p, ha q] at this
    simpa [smul_smul, mul_comm] using this.symm)⟩
  obtain ⟨z, hz⟩ := unr_char χ.toHomUnits fun k hk => Units.ext (inj (by
    have := hy k (mem_integralGL_iff_norm_det.2 ⟨fun a b => by simpa [Subsingleton.elim a default, Subsingleton.elim b default] using hk.le, hk⟩)
    rw [ha] at this; simpa [χ] using this))
  have := (line g y0 (c := a) fun k => by simp [ha]).1
  refine ⟨by simp, z, LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ y) ⟨inj, this⟩, fun k (c : ℂ) => ?_⟩
  show ((‖k.val.det‖ : ℂ) ^ z * c) • y = σ.π k (c • y)
  rw [← hz, ha]; simp [smul_smul, χ, mul_comm]
section
variable {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {P : Submodule ℂ (H → X)} (hP : IsRightInvariantSpace P) {ρ : Rp H}
theorem sq_iff : IsSubquotientRep P ρ ↔ LocalHarmonicAnalysis.Jac.SubQ hP.rep ρ.π := by
  obtain ⟨r, hr⟩ := P.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hr : ∀ x : P, r x.1 = x := LinearMap.congr_fun hr
  constructor
  · rintro ⟨A, a, b, T, c, d⟩
    refine ⟨A.comap P.subtype, T ∘ₗ P.subtype, fun g x hx => b g _ hx, ?_, fun g x hx => d g _ hx⟩
    rw [Submodule.map_comp, Submodule.map_comap_subtype, inf_eq_right.2 a, c]
  · rintro ⟨B, T, a, b, c⟩
    refine ⟨B.map P.subtype, Submodule.map_subtype_le _ _, ?_, T ∘ₗ r, ?_, ?_⟩
    · rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, a g x hx, rfl⟩
    · rw [← b, ← Submodule.map_comp]; congr 1; ext x; simp [hr]
    · rintro g _ ⟨x, hx, rfl⟩
      exact (congrArg T (hr (hP.rep g x))).trans ((c g x hx).trans (congrArg _ (congrArg T (hr x).symm)))
theorem irr_fix [TopologicalSpace H] [IsTopologicalGroup H] {V : Type} [AddCommGroup V] [Module ℂ V]
    {I : Representation ℂ H V} (hs : Smooth I) {f : V} (f0 : f ≠ 0) :
    ∃ ρ : Rp H, ρ.Good ∧ (∃ y, y ≠ 0 ∧ ∀ k, I k f = f → ρ.π k y = y) ∧ LocalHarmonicAnalysis.Jac.SubQ I ρ.π := by
  let f' : gen I {f} := ⟨f, mem_gen' rfl⟩
  have : Nontrivial (gen I {f}) := ⟨f', 0, fun e => f0 (congrArg Subtype.val e)⟩
  obtain ⟨A, hA, i⟩ := exists_max (fg_gen (π := I) f)
  refine ⟨⟨_, quo _ A hA⟩, ⟨smooth_quo (smooth_sub hs _) hA, i⟩, ⟨A.mkQ f', fun e => ?_, fun k hk =>
    congrArg A.mkQ (Subtype.ext hk)⟩, (subquotient_subrepresentation (gen_inv (π := I) {f})).trans (subquotient_quotient hA)⟩
  have : (gen I {f}) ≤ A.map (gen I {f}).subtype := gen_le ((eqOn_val _).map hA le_top)
    (by rintro _ rfl; exact ⟨f', (Submodule.Quotient.mk_eq_zero A).1 e, rfl⟩)
  obtain ⟨a, ha⟩ := @exists_ne _ i.1 0
  obtain ⟨a, rfl⟩ := A.mkQ_surjective a
  obtain ⟨b, hb, e⟩ := this a.2
  exact ha ((Submodule.Quotient.mk_eq_zero A).2 (Subtype.ext e ▸ hb))
end
theorem sph_sq (β : Blocks n) (z) : ∃ ρ : Rp (GLv (Fin n) v), ρ.Good ∧ ρ.Sph ∧ IsSubquotientRep (ParabolicInducedSpace β (fun _ => triv _) z) ρ := by
  let f : ParabolicInducedSpace (v := v) β (fun _ => triv _) z := ⟨fun g => LA.mono v (LA.ee β g) (z + β.rho) •
      PiTensorProduct.tprod ℂ fun _ => (1 : ℂ),
    mem_I.2 ⟨LA.fSmooth_ee.comp fun e => LA.mono v e (z + β.rho) • PiTensorProduct.tprod ℂ fun _ => (1 : ℂ),
      fun l p g h => by rw [LA.monomial_blockExponent_parabolic_mul h, act]; simp [smul_smul, triv, mul_comm]⟩⟩
  have f0 : f ≠ 0 := fun e => tprod_ne (Y := fun _ : Fin β.r => ℂ) (y := fun _ => 1) (fun _ => one_ne_zero) (by
    simpa [f, LA.ee_eq_zero_of_mem_integralGL (one_mem _)] using congrFun (congrArg Subtype.val e) 1)
  obtain ⟨ρ, a, ⟨y, b, c⟩, d⟩ := irr_fix smooth_induced_rep f0
  refine ⟨ρ, a, ⟨y, b, fun k hk => c k (Subtype.ext (funext fun g => ?_))⟩, (sq_iff _).2 d⟩
  exact congrArg (fun e => LA.mono v e (z + β.rho) • PiTensorProduct.tprod ℂ fun _ : Fin β.r => (1 : ℂ))
    (LA.ee_mul_of_mem_integralGL g hk)
end
end AutomorphicRepresentationsGL.Red
end
end
