import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
section
open NumberField Matrix Filter IsDedekindDomain
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc WeilDeligneTheory
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem UC.or_val (d : UC K) {π : Cusp K (Fin n)} (h : 0 < n) (u : π.Unitary) : (d.or π).1 = ⟨n, π⟩ := by
  rw [UC.or, dif_pos ⟨h, u⟩]
theorem UC.ext' {a b : UC K} (h : a.1 = b.1) : a = b := Subtype.ext h
theorem Cusp.Unitary.dual {π : Cusp K (Fin n)} (u : π.Unitary) : π.dual.Unitary :=
  let ⟨s, h, hs⟩ := u; ⟨-s, by simp [h], π.cen_dual hs⟩
theorem UC.dual_val (π : UC K) : π.dual.1 = ⟨_, π.1.2.dual⟩ := π.or_val π.2.1 π.2.2.dual
theorem UC.dual_dual (π : UC K) : π.dual.dual = π := UC.ext' (by
  rw [UC.dual_val, UC.dual_val, Cusp.dual_dual])
theorem UC.dual_inj {π π' : UC K} (h : π.dual = π'.dual) : π = π' := by
  rw [← π.dual_dual, h, UC.dual_dual]
theorem Cusp.Unitary.abs {π : Cusp K (Fin n)} (u : π.Unitary) (t : ℝ) : (π.twAbs (t * Complex.I)).Unitary :=
  let ⟨s, h, hs⟩ := u; ⟨_, by simp [h], π.cen_twAbs _ hs⟩
theorem UC.abs_val (π : UC K) (t : ℝ) : (π.abs t).1 = ⟨_, π.1.2.twAbs (t * Complex.I)⟩ :=
  π.or_val π.2.1 (π.2.2.abs t)
theorem Cusp.tw_triv (π : Cusp K (Fin n)) {χ : Hecke K} (h : ∀ x, χ.χ x = 1) : π.tw χ = π := Subtype.ext (by
  rw [Cusp.tw_val]
  convert Submodule.map_id π.1
  ext f g; simp [mulFn, h])
theorem UC.abs_zero (π : UC K) : π.abs 0 = π := UC.ext' (by
  rw [UC.abs_val, Cusp.twAbs_eq, Cusp.tw_triv]
  intro x; refine Units.ext ?_
  show (abI x : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I) = 1
  simp)
theorem UC.abs_eq {π : UC K} {t : ℝ} (h : π = π.abs t) : t = 0 := by
  have e := congrArg Subtype.val h
  rw [UC.abs_val] at e
  obtain ⟨s, -, hs⟩ := π.2.2
  have hn := π.2.1
  generalize π.1 = p at *
  obtain ⟨n, π⟩ := p
  have e : π = π.twAbs (t * Complex.I) := eq_of_heq (Sigma.mk.inj e).2
  have h2 := π.cen_twAbs (t * Complex.I) hs
  rw [← e] at h2
  have := π.cen_unique hs h2
  have d := (dK_pos (K := K)).ne'
  have hn : n ≠ 0 := hn.ne'
  simpa [d, hn] using this
theorem Hecke.cen (χ : Hecke K) {s : ℂ} (h : ∀ t : ℝ, (χ.χ (aI t) : ℂ) = Complex.exp (s * t)) :
    Cen χ.cusp.1 s := fun φ hφ t g => by
  rw [Cusp.IsChar.isCentralCharacter_of_isChar (π := χ.cusp) rfl φ hφ, h]
theorem Cusp.Unitary.tw {π : Cusp K (Fin n)} (u : π.Unitary) {χ : Hecke K} (h : χ.cusp.Unitary) :
    (π.tw χ).Unitary := by
  obtain ⟨s, h1, h2⟩ := u
  obtain ⟨s', h3, h4⟩ := h
  obtain ⟨z, hz⟩ := χ.exp
  obtain rfl := χ.cusp.cen_unique h4 (χ.cen hz)
  exact ⟨_, by simp [h1, h3], π.cen_tw χ h2 hz⟩
theorem Hecke.one_tw (χ : Hecke K) : (Hecke.one K).cusp.tw χ = χ.cusp := Subtype.ext (by
  rw [Cusp.tw_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g; simp [mulFn, Hecke.one])
theorem Hecke.one_dual : (Hecke.one K).cusp.dual = (Hecke.one K).cusp := Subtype.ext (by
  rw [Cusp.dual_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2)
theorem UC.one_dual : (UC.one K).dual = UC.one K := UC.ext' (by rw [UC.dual_val]; exact congrArg _ Hecke.one_dual)
theorem Hecke.cusp_inj {χ χ' : Hecke K} (h : χ.cusp = χ'.cusp) : χ = χ' :=
  χ.cusp.cc_unique (Cusp.IsChar.isCentralCharacter_of_isChar rfl) (h ▸ Cusp.IsChar.isCentralCharacter_of_isChar rfl)
theorem UC.rank_one (χ : UC K) (h : χ.1.1 = 1) : ∃ c : Hecke K, χ.1 = ⟨1, c.cusp⟩ ∧ c.cusp.Unitary ∧
    ∀ ρ : UC K, (ρ.tw χ).1 = ⟨_, ρ.1.2.tw c⟩ := by
  obtain ⟨⟨n, π⟩, hn, u⟩ := χ
  obtain rfl : n = 1 := h
  have ex : ∃ c, π.IsChar c := (gl1.2 K π).exists
  have e : π = ex.choose.cusp := Subtype.ext ex.choose_spec
  refine ⟨ex.choose, congrArg _ e, e ▸ u, fun ρ => ?_⟩
  rw [UC.tw, dif_pos ex]
  exact ρ.or_val ρ.2.1 (ρ.2.2.tw (e ▸ u))
theorem real_char (c : ℝˣ →* ℂˣ) (hc : Continuous c) : ∃ (e : Bool) (t x : ℝ), ∀ y : ℝˣ,
    (c y : ℂ) = chR e.toNat (x + t * Complex.I) y := by
  let E : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  have Ec : Continuous E := Units.continuous_iff.2 ⟨Real.continuous_exp, 
    Real.continuous_exp.inv₀ Real.exp_ne_zero⟩
  obtain ⟨s, hs⟩ := exists_exp (f := fun t => c (E t)) (Units.continuous_val.comp (hc.comp Ec))
    (by rw [show E 0 = 1 from Units.ext Real.exp_zero]; simp) fun s t => by
      rw [show E (s + t) = E s * E t from Units.ext (Real.exp_add s t)]; simp
  have pos : ∀ y : ℝˣ, 0 < y.val → (c y : ℂ) = (|y.val| : ℝ) ^ ((s.re : ℂ) + s.im * Complex.I) := fun y hy => by
    rw [show y = E (Real.log y) from Units.ext (Real.exp_log hy).symm, hs, Complex.re_add_im,
      Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (abs_nonneg _), mul_comm]
    simp [E]
  have m : (c (-1) : ℂ) * c (-1) = 1 := by rw [← Units.val_mul, ← map_mul]; simp
  have : ∃ e : Bool, (c (-1) : ℂ) = (-1) ^ e.toNat := by
    rcases mul_self_eq_one_iff.1 m with h | h
    exacts [⟨false, by simpa using h⟩, ⟨true, by simpa using h⟩]
  obtain ⟨e, he⟩ := this
  refine ⟨e, s.im, s.re, fun y => ?_⟩
  rcases y.ne_zero.lt_or_gt with h | h
  · rw [show y = -1 * -y by simp, map_mul, Units.val_mul, he, pos _ (by simpa using h)]
    simp [chR, sign_neg h]
  · simp [pos y h, chR, sign_pos h]
theorem parR_dim {H : Type} [Group H] {j : GL (Fin n) ℝ →* H} {V φ} (h : HasRealParameter j V φ) :
    parameterDim (l := locR) φ = n := by
  obtain ⟨β, a, -, h1, -, rfl, -⟩ := h
  rw [parameterDim, Multiset.map_map]
  refine (Finset.sum_congr rfl fun i _ => (h1 i).symm).trans ?_
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk)).trans (Fintype.card_fin n)
variable (B : Bas)
include B
theorem one_parR (w : RP K) : (Hecke.one K).cusp.parR w = {(.inl (false, 0), 0)} := by
  obtain ⟨h1, h2, -, -, h3⟩ := (B.locInf K 1 (Hecke.one K).cusp).1 w
  have d := parR_dim ((h1 _).2 rfl)
  have h3 := h3 _ (Cusp.IsChar.isCentralCharacter_of_isChar rfl)
  rw [Hecke.one_dual] at h2
  generalize (Hecke.one K).cusp.parR w = φ at *
  induction φ using Multiset.induction_on with
  | empty => simp [parameterDim] at d
  | cons a φ =>
    have : ∀ a : RI, 1 ≤ a.dim := by rintro (a | a) <;> simp [RI.dim]
    obtain rfl : φ = 0 := by
      induction φ using Multiset.induction_on with
      | empty => rfl
      | cons b φ =>
        have h := this a.1; have h' := this b.1
        simp only [parameterDim, Multiset.map_cons, Multiset.sum_cons, locR] at d; omega
    obtain ⟨⟨e, t⟩ | a, x⟩ := a
    · simp only [dualP, locR, RI.dual, Multiset.cons_zero, Multiset.map_singleton, Multiset.singleton_inj,
        Prod.mk.injEq, Sum.map_inl, Sum.inl.injEq, true_and] at h2
      obtain rfl : t = 0 := by linarith [h2.1]
      obtain rfl : x = 0 := by linarith [h2.2]
      cases e
      · rfl
      · simp [Hecke.one, detSign, show (1 : ZMod 2).val = 1 from rfl] at h3; norm_num at h3
    · simp [parameterDim, locR, RI.dim] at d
theorem tw_parR (π : Cusp K (Fin n)) (χ : Hecke K) (w : RP K) :
    (π.tw χ).parR w = tenP (l := locR) (π.parR w) (χ.cusp.parR w) := by
  let c : ℝˣ →* ℂˣ := χ.χ.comp (adelicDetHom.comp ((jR w).comp (GeneralLinearGroup.scalar (Fin 1))))
  have cc : Continuous c := χ.cont.comp (continuous_adelicDet.comp (Continuous.comp (g := jR w) (by
    refine ((continuous_pi fun i => ?_).prodMk continuous_const).prodMk continuous_const
    by_cases h : i = w
    · subst h; simpa using continuous_id'
    · simpa [h] using continuous_const) scalar_cont))
  obtain ⟨e, t, x, h⟩ := real_char c cc
  rw [((B.locInf K n π).1 w).2.2.2.1 χ e t x h, ← χ.one_tw,
    ((B.locInf K 1 _).1 w).2.2.2.1 χ e t x h, one_parR B]
  simp [tenP, locR, RI.realWeilTensorDecomposition]
end gen
variable (W : WeilGroupTheorems) (B : Bas) (G : GlobalGLTheorems) (O : T.ParOps)
theorem GlobalGLTheorems.recs (G : GlobalGLTheorems) : IsRecs rec' := Classical.epsilon_spec G.loc.ht
theorem GlobalGLTheorems.par_eq (G : GlobalGLTheorems) (B : Bas) {n : ℕ} {x : Pt} {π : Cusp x.k (Fin n)} {ρ} (h : π.IsLoc x.v ρ) :
    π.par x = rec' x _ ρ :=
  ((G.recs.1 x).iso _ _ (Equiv.refl _) ρ _ h.1 (((B.locF _ n π x.v).2.2.1 ρ h).imp fun _ he g y => he g y)).symm
theorem Z_one (x : Pt) (t) {g} (hg : g ∈ x.W) : Z x {((locOf x).one, 0)} t g = 1 := by
  have u : Unr (l := locOf x) {((locOf x).one, 0)} := fun a ha => by
    rw [Multiset.mem_singleton.1 ha]; exact ⟨rfl, fun g hg => trivialIrreducibleWeilCharacter_apply ((weil.le x).1 hg)⟩
  rw [GaloisRepresentationBasics.Z_unr u t hg]
  simp [sat, locOf, trivialIrreducibleWeilCharacter_apply (weil.phi x).1]
include W in
theorem Z_parQ (x : Pt) {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) (t) (g : x.W) :
    Z x (parameterOfQuasicharacter x χ) t g = χ (weilReciprocityMap x g) := by
  rw [parameterOfQuasicharacter, invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ((W.rc.ch1 x _).2 ⟨χ, h, rfl⟩)), chQ, subgroupExtendByZero_of_mem₂ _ g.2]
include W B G
theorem one_par (x : Pt) : (Hecke.one x.k).cusp.par x = {((locOf x).one, 0)} := by
  have L : (Hecke.one x.k).cusp.IsLoc x.v (twC (triv _) ((1 : x.Kˣ →* ℂˣ).comp GeneralLinearGroup.det)) := by
    refine ⟨⟨fun y => by simp [twC, triv], (inferInstance : Nontrivial ℂ), fun V _ => ?_⟩,
      LinearMap.toSpanSingleton ℂ _ 1, fun e => ?_, fun y => ?_, fun g y => ?_⟩
    · exact (isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self ℂ)).eq_bot_or_eq_top V
    · have : (1 : ℂ) • (1 : ℂ) = 0 := congrFun (DFunLike.congr_fun e (1 : ℂ)) 1
      simp at this
    · exact Submodule.mem_span_singleton.2 ⟨y, rfl⟩
    · funext h; simp [twC, triv, SymplecticTransfer.rt]
  rw [G.par_eq B L, (G.recs.1 x).gl1 1 continuous_const]
  refine GaloisRepresentationBasics.Z_ext fun t g hg => ?_
  rw [Z_one x t hg, Z_parQ W x continuous_const t ⟨g, hg⟩]; rfl
include O in
theorem char_par (x : Pt) (χ : Hecke x.k) : χ.cusp.par x = parameterOfQuasicharacter x (χ.loc x.v) := by
  rw [← χ.one_tw, (O 1 x _).2.1, one_par W B G]
  exact GaloisRepresentationBasics.Z_ext fun t g hg => by rw [z_tenP weil, Z_one x t hg, one_mul]
end AutomorphicRepresentationsGL
end
end
section
open NumberField Matrix Filter IsDedekindDomain
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc WeilDeligneTheory
structure AutomorphicLFunctionHypotheses : Prop where
  W : WeilGroupTheorems
  B : Bas
  G : GlobalGLTheorems
  O : T.ParOps
theorem sym_sum {α : Type} {φ : Multiset (α × ℝ)} (h : φ.map (fun a => (a.1, -a.2)) = φ) :
    (φ.map (·.2)).sum = 0 := by
  have := congrArg (fun φ => (φ.map (·.2)).sum) h
  simp only [Multiset.map_map, Function.comp_def, Multiset.sum_map_neg] at this
  linarith
theorem norm_sat {l : SymmetricPowerDeduction.Loc} (H : l.Laws) (hq : 0 < l.q) {φ : l.Par} (u : Unr φ) :
    ‖(sat φ).prod‖ = l.q ^ (-(φ.map (·.2)).sum) := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih =>
    have := ih fun b hb => u b (Multiset.mem_cons_of_mem hb)
    simp only [sat, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul, neg_add] at this ⊢
    rw [this, (H.unr_dim _ (u a (Multiset.mem_cons_self ..))).2, one_mul, Real.rpow_add hq,
      Complex.norm_cpow_eq_rpow_re_of_pos hq]
    simp
theorem unlinked_small {l : SymmetricPowerDeduction.Loc} {φ : l.Par} (h : Loc.Small φ) : Unlinked φ := by
  rintro a ha b hb ⟨-, k, h1, -, h2, h3⟩
  have := abs_lt.1 (h a ha); have := abs_lt.1 (h b hb)
  have h3 : (l.len a.1 : ℝ) + 1 ≤ k + l.len b.1 := by exact_mod_cast h3
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  linarith
theorem isConj_rfl {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) :
    IsConj (RingEquiv.refl K) π π :=
  ⟨ContinuousMulEquiv.refl _, ⟨fun _ => rfl, RingEquiv.refl _, continuous_id, fun _ => rfl, fun _ => rfl⟩,
    (Submodule.map_id _).symm⟩
namespace AutomorphicLFunctionHypotheses
variable (A : AutomorphicLFunctionHypotheses) {K : TotallyRealSubfield}
include A
theorem par_dim (ρ : UC K.K) : ∀ v, parameterDim (ρ.par v) = ρ.1.1
  | .inl v => (A.O _ (pt K v) ρ.1.2).2.2.2.2.1
  | .inr w => parR_dim ((((A.B.locInf _ _ ρ.1.2).1 ⟨w, K.tr.isReal w⟩).1 _).2 rfl)
theorem unr_ae {n : ℕ} (ρ : Cusp K.K (Fin n)) : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, Unr (Cusp.par (pt K v) ρ) :=
  (A.G.flath _ _ ρ).unr.mono fun v h =>
    (A.O _ (pt K v) ρ).2.2.2.2.2.1.1 (h _ (A.B.locF _ _ ρ v).1)
theorem par_unr (ρ : UC K.K) : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, Unr (ρ.par (.inl v)) := A.unr_ae _
theorem par_one : ∀ v, (UC.one K.K).par v = {((WeilDeligneTheory.loc K v).one, 0)}
  | .inl v => one_par A.W A.B A.G (pt K v)
  | .inr _ => one_parR A.B _
omit A in
theorem par_congr {ρ : UC K.K} {n} {π : Cusp K.K (Fin n)} (h : ρ.1 = ⟨n, π⟩) :
    (∀ v, ρ.par (.inl v) = Cusp.par (pt K v) π) ∧ ∀ w, ρ.par (.inr w) = π.parR ⟨w, K.tr.isReal w⟩ := by
  obtain ⟨_, _⟩ := ρ
  obtain rfl := h
  exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem par_dual (ρ : UC K.K) : ∀ v, ρ.dual.par v = dualP (ρ.par v)
  | .inl v => ((par_congr ρ.dual_val).1 v).trans (A.O _ (pt K v) ρ.1.2).1
  | .inr w => ((par_congr ρ.dual_val).2 w).trans ((A.B.locInf _ _ ρ.1.2).1 _).2.1
theorem par_tw (ρ χ : UC K.K) (h : χ.1.1 = 1) (v) : (ρ.tw χ).par v = tenP (ρ.par v) (χ.par v) := by
  obtain ⟨c, h1, -, h2⟩ := χ.rank_one h
  rcases v with v | w
  · rw [(par_congr (h2 ρ)).1, (par_congr h1).1, char_par A.W A.B A.G A.O (pt K v) c]
    exact (A.O _ (pt K v) ρ.1.2).2.1 c
  · rw [(par_congr (h2 ρ)).2, (par_congr h1).2]
    exact tw_parR A.B _ _ _
theorem cc_unit (ρ : UC K.K) (v : TotallyRealFieldFinitePlace K) (u : Unr (ρ.par (.inl v))) : ‖(sat (ρ.par (.inl v))).prod‖ = 1 := by
  refine (norm_sat (A.W.laws (pt K v)) (GaloisRepresentationBasics.q_pos _) u).trans ?_
  erw [sym_sum (A.G.exp K ρ (.inl v)).2]; simp
theorem cc_loc (x : Pt) {n} (π : Cusp x.k (Fin n)) {ω} (h : π.IsCC ω) (u : Unr (π.par x)) (w : x.W) :
    (ω.loc x.v (weilReciprocityMap x w) : ℂ) = (sat (π.par x)).prod ^ (-deg x.k x.P w) := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, sat (π.par x) = l := ⟨_, (Multiset.coe_toList _).symm⟩
  have ne : ∀ i, l.get i ≠ 0 := fun i => GaloisRepresentationBasics.sat_ne u _ (by rw [hl]; simp)
  let σ : x.W →* Mat l.length ℂ :=
    { toFun := fun g => diagonal fun i => l.get i ^ (-deg x.k x.P g)
      map_one' := by simp [deg_one weil]
      map_mul' := fun a b => by
        rw [diagonal_mul_diagonal, Subgroup.coe_mul, weil.mul x _ a.2 _ b.2, neg_add]
        simp only [zpow_add₀ (ne _)] }
  have L := A.B.locF _ n π x.v
  rw [← (A.G.recs.1 x).cc _ _ _ _ σ L.1.1 (L.2.2.2.2.2.1 ω h) ⟨⊥, inferInstance, fun g hg _ => by
    simp [σ, (mem_localInertiaGroup_iff_deg_eq_zero weil g.2).1 hg]⟩ (funext fun g => ?_), hl]
  · simp [σ, Finset.prod_zpow]
  · rw [parameterCharacter_eq_invariant weil]
    by_cases hg : g ∈ x.W
    · rw [show rec' x _ _ = π.par x from rfl, GaloisRepresentationBasics.Z_unr u _ hg, hl, ch, subgroupExtendByZero_of_mem₂ _ hg]
      simp [σ, Fin.sum_univ_fun_getElem l fun a => (a ^ deg x.k x.P g)⁻¹]
    · rw [Z_not _ _ _ hg, ch, subgroupExtendByZero_of_not_mem _ hg]
theorem hecke_one (ω : Hecke K.K) (h : ∀ᶠ v in cofinite, ω.loc v = 1) : ω = Hecke.one _ := by
  refine Hecke.cusp_inj (A.G.smo _ _ _ _ (h.mono fun v e => ?_))
  refine (A.G.recs.1 (pt K v)).inj _ _ _ (A.B.locF _ _ _ v).1.1 (A.B.locF _ _ _ v).1.1 ?_
  refine (char_par A.W A.B A.G A.O (pt K v) ω).trans
    (Eq.trans ?_ (char_par A.W A.B A.G A.O (pt K v) (Hecke.one _)).symm)
  congr 1
  exact e.trans ((Hecke.one _).loc_eq v).symm
theorem cc_one (ρ : UC K.K) (h : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, (sat (ρ.par (.inl v))).prod = 1) :
    ρ.1.2.IsCC (Hecke.one _) := by
  obtain ⟨ω, hω⟩ := ρ.1.2.exists_cc
  rwa [← A.hecke_one ω ?_]
  filter_upwards [h, A.par_unr ρ] with v e u
  ext a
  obtain ⟨w, rfl⟩ := A.W.rc.surj (pt K v) a
  refine (A.cc_loc (pt K v) ρ.1.2 hω u w).trans ?_
  rw [show (sat (Cusp.par (pt K v) ρ.1.2)).prod = 1 from e]; simp
theorem cc (ρ : UC K.K) (h : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, (sat (ρ.par (.inl v))).prod = 1) (w) :
    detSign (ρ.par (.inr w)) = 0 := by
  have := ((A.B.locInf _ _ ρ.1.2).1 ⟨w, K.tr.isReal w⟩).2.2.2.2 _ (A.cc_one ρ h)
  change _ = (-1) ^ (detSign (ρ.par (.inr w))).val at this
  generalize detSign (ρ.par (.inr w)) = d at this
  fin_cases d
  · rfl
  · have : (1 : ℂ) = (-1) ^ 1 := this
    norm_num at this
theorem small (S : Multiset (UC K.K × ℝ)) (h : ∀ p ∈ S, p.2 = 0) (v) :
    Loc.Small (S.bind fun p => Loc.shift p.2 (p.1.par v)) := fun a ha => by
  obtain ⟨p, hp, ha⟩ := Multiset.mem_bind.1 ha
  rw [h p hp, shift_zero] at ha
  exact (A.G.exp K p.1 v).1 a ha
theorem unitary_of {n} (hn : 0 < n) (π : Cusp K.K (Fin n)) (v : TotallyRealFieldFinitePlace K)
    (h : (Cusp.par (pt K v) π).map (fun a => (a.1, -a.2)) = Cusp.par (pt K v) π) : π.Unitary := by
  obtain ⟨x, u⟩ := (A.B.cusps _ n π).2.2.2.2.2.2 hn
  have e := sym_sum (A.G.exp K ⟨⟨n, _⟩, hn, u⟩ (.inl v)).2
  have O := A.O _ (pt K v) π
  change ((Cusp.par (pt K v) (π.twAbs x)).map (·.2)).sum = 0 at e
  rw [O.2.2.1, Loc.shift, Multiset.map_map] at e
  simp only [Function.comp_def, Multiset.sum_map_add, sym_sum h, Multiset.map_const', Multiset.sum_replicate,
    zero_add, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Multiset.card_eq_zero] at e
  rcases e with e | rfl
  · have := O.2.2.2.2.1; rw [e] at this; simp at this; omega
  · rwa [Cusp.twAbs_eq, Cusp.tw_triv] at u
    intro x; refine Units.ext ?_
    show (abI x : ℂ) ^ ((0 : ℝ) : ℂ) = 1
    simp
theorem parameter_strong_base_change {F : TotallyRealSubfield} (h : F ≤ K) {n} {π : Cusp F.K (Fin n)} {π' : Cusp K.K (Fin n)} (s : IsStrongBaseChange h π π') (w : TotallyRealFieldFinitePlace K) :
    Cusp.par (pt K w) π' = resP (pt F (finitePlaceBelow h w)) (pt K w) (mv (pt F (finitePlaceBelow h w)) (pt K w))
      (Cusp.par (pt F (finitePlaceBelow h w)) π) := by
  have o := liesOver_point_below weil h w
  have k : ∀ v w P hP ho ho', Cusp.par ⟨K.K, K.fd, w, P, hP, ho'⟩ π' = resP ⟨F.K, F.fd, v, P, hP, ho⟩
      ⟨K.K, K.fd, w, P, hP, ho'⟩ 1 (Cusp.par ⟨F.K, F.fd, v, P, hP, ho⟩ π) := fun v w P hP ho ho' => by
    obtain rfl : (ptk F.K P hP).v = v := HeightOneSpectrum.ext ho
    obtain rfl : (ptk K.K P hP).v = w := HeightOneSpectrum.ext ho'
    exact s.1 P hP
  refine (k _ w _ (pt K w).max o.mid.ov (pt K w).ov).trans ?_
  have := (A.O n (pt F (finitePlaceBelow h w)) π).2.2.2.2.2.2 o.mid _ (RingEquiv.refl _) π o.eq
    (fun a => (o.mem ⟨a, a.2⟩).symm) (isConj_rfl π)
  refine GaloisRepresentationBasics.Z_ext fun t g hg => ?_
  refine (Z_res weil (x := o.mid) (y := pt K w) ⟨h, one_mem _, (one_smul _ _).symm⟩ _ t g).trans
    (Eq.trans ?_ (Z_res weil o _ t g).symm)
  replace hg : g ∈ (pt K w).W := hg
  rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one]
  refine (congrArg (Z o.mid · t g) this).trans ((Z_res weil (x := pt F (finitePlaceBelow h w)) (y := o.mid) ⟨le_rfl, o.mem, o.eq⟩ _ t g).trans ?_)
  exact restrictConjCharacter_of_mem (o.leW weil hg)
end AutomorphicLFunctionHypotheses
end AutomorphicRepresentationsGL
end
end
