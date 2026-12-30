import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.AdicHeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime]
section
variable {k : Type} [Field k] [NumberField k] {χ : Hecke k}
theorem wt_re {a} (h : χ.cusp.Wt a) (w : RP k) (y : ℝˣ) (hy : 0 < (y : ℝ)) :
    (χ.re w y : ℂ) = ((y : ℝ) : ℂ) ^ (-a w.1.embedding 0) := by
  obtain ⟨e, t, x, hx⟩ := char_real _ (χ.re_cont w)
  have := (h w.1.embedding).2
  rw [Cusp.inf, dif_pos (by simpa using w.2)] at this
  simp only [InfinitePlace.mk_embedding, Subtype.coe_eta, χ.parR_cusp LocalCoefficients.locInf w e t x hx] at this
  have : (x : ℂ) + t * Complex.I = (-a w.1.embedding 0 : ℤ) := by simpa [pz, restrictRealParameterToComplex, rhoB] using this
  rw [hx, this, chR, Complex.cpow_intCast, sign_pos hy, abs_of_pos hy]; simp
theorem emb_ne (w : CP k) : ComplexEmbedding.conjugate w.1.embedding ≠ w.1.embedding := fun e =>
  InfinitePlace.not_isReal_iff_isComplex.2 w.2 (InfinitePlace.isReal_iff.2 e)
theorem wt_co {a} (h : χ.cusp.Wt a) (w : CP k) (z : ℂˣ) : (χ.co w z : ℂ) =
    (z : ℂ) ^ (-a w.1.embedding 0) * (starRingEnd ℂ) z ^ (-a (ComplexEmbedding.conjugate w.1.embedding) 0) := by
  obtain ⟨m, u, e, hx⟩ := χ.exists_complexParam_cusp LocalCoefficients.locInf w
  have n := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have h1 := (h w.1.embedding).2
  have h2 := (h (ComplexEmbedding.conjugate w.1.embedding)).2
  rw [Cusp.inf, dif_neg (by simpa using n), if_pos (by simp)] at h1
  rw [Cusp.inf, dif_neg (by simpa using n), if_neg (by simpa using emb_ne w)] at h2
  simp only [InfinitePlace.mk_embedding, InfinitePlace.mk_conjugate_eq, Subtype.coe_eta, e] at h1 h2
  have h1 : u + m / 2 = -a w.1.embedding 0 := by simpa [pz, rhoB] using h1
  have h2 : u - m / 2 = -a (ComplexEmbedding.conjugate w.1.embedding) 0 := by simpa [antiholomorphicExponents, rhoB] using h2
  generalize a w.1.embedding 0 = A at *
  generalize a (ComplexEmbedding.conjugate w.1.embedding) 0 = B at *
  obtain rfl : m = B - A := by
    have : (m : ℂ) = (B - A : ℤ) := by push_cast; linear_combination h1 - h2
    exact_mod_cast this
  have h3 : 2 * u = (-A - B : ℤ) := by push_cast; linear_combination h1 + h2
  have z0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
  have c : (starRingEnd ℂ) z = (‖(z : ℂ)‖ : ℂ) ^ (2 : ℤ) / z := by
    rw [eq_div_iff z.ne_zero, Complex.conj_mul']; norm_cast
  rw [hx, chC, h3, Complex.cpow_intCast, c, div_zpow, div_zpow, ← _root_.zpow_mul, div_mul_eq_mul_div, mul_div_assoc,
    ← zpow_sub₀ z0, mul_div_left_comm, ← zpow_sub₀ z.ne_zero, mul_comm]
  congr 2 <;> ring
theorem iAt_R (v : RP k) (y : ℝˣ) (τ : k →+* ℂ) : (archimedeanComponentAt τ (((Pi.mulSingle v y, 1), 1) : IdeleGroup₄ k) : ℂ) =
    if τ = v.1.embedding then ((y : ℝ) : ℂ) else 1 := by
  unfold archimedeanComponentAt
  by_cases h : (InfinitePlace.mk τ).IsReal
  · rw [dif_pos h]
    change (((Pi.mulSingle v y : AutomorphicRepresentationsGL.RP k → ℝˣ) ⟨_, h⟩ : ℝ) : ℂ) = _
    by_cases e : τ = v.1.embedding
    · rw [if_pos e, show (⟨_, h⟩ : AutomorphicRepresentationsGL.RP k) = v from Subtype.ext (by simp [e])]; simp
    · rw [if_neg e, Pi.mulSingle_eq_of_ne]; simp
      rintro rfl
      exact e (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 h)).symm
  · rw [dif_neg h, if_neg (show ¬ τ = v.1.embedding by rintro rfl; exact h (by simpa using v.2))]
    simp
theorem iAt_C (v : CP k) (z : ℂˣ) (τ : k →+* ℂ) : (archimedeanComponentAt τ (((1, Pi.mulSingle v z), 1) : IdeleGroup₄ k) : ℂ) =
    if τ = v.1.embedding then (z : ℂ) else if τ = ComplexEmbedding.conjugate v.1.embedding then
      (starRingEnd ℂ) z else 1 := by
  have n := InfinitePlace.not_isReal_iff_isComplex.2 v.2
  unfold archimedeanComponentAt
  by_cases h : (InfinitePlace.mk τ).IsReal
  · rw [dif_pos h, if_neg (by rintro rfl; exact n (by simpa using h)), if_neg (by rintro rfl; exact n (by simpa using h))]
    simp
  · rw [dif_neg h]
    change (if (InfinitePlace.mk τ).embedding = τ then RingHom.id ℂ else starRingEnd ℂ)
      ((Pi.mulSingle v z : AutomorphicRepresentationsGL.CP k → ℂˣ) ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ : ℂ) = _
    by_cases e : τ = v.1.embedding
    · subst e; simp
    rw [if_neg e]
    by_cases e' : τ = ComplexEmbedding.conjugate v.1.embedding
    · subst e'; simp [(emb_ne v).symm]
    · rw [if_neg e', Pi.mulSingle_eq_of_ne]; simp
      rintro rfl
      rcases InfinitePlace.embedding_mk_eq τ with a | a
      · exact e a.symm
      · exact e' (by simp [a])
theorem alg_of_loc {a : (k →+* ℂ) → ℤ} (h1 : ∀ (w : RP k) (y : ℝˣ), 0 < (y : ℝ) → (χ.re w y : ℂ) = ((y : ℝ) : ℂ) ^ (-a w.1.embedding))
    (h2 : ∀ (w : CP k) (z : ℂˣ), (χ.co w z : ℂ) =
      (z : ℂ) ^ (-a w.1.embedding) * (starRingEnd ℂ) z ^ (-a (ComplexEmbedding.conjugate w.1.embedding))) : Alg χ a := by
  rintro ⟨⟨x, z⟩, y⟩ (rfl : y = 1) hx
  let μ : IdeleGroup₄ k →* ℂˣ := χ.χ * ∏ τ, archimedeanComponentAt τ ^ a τ
  have e0 : ∀ x, (μ x : ℂ) = χ.χ x * ∏ τ, (archimedeanComponentAt τ x : ℂ) ^ a τ := fun x => by simp [μ]
  let i : (RP k → ℝˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
  let j : (CP k → ℂˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
  have : μ ((x, z), 1) = 1 := by
    rw [show (((x, z), 1) : IdeleGroup₄ k) = i x * j z by simp [i, j], map_mul, ← Finset.univ_prod_mulSingle x,
      ← Finset.univ_prod_mulSingle z, map_prod, map_prod, map_prod, map_prod, Finset.prod_eq_one fun v _ => ?_,
      Finset.prod_eq_one fun v _ => ?_, mul_one]
    · refine Units.ext ((e0 ((1, Pi.mulSingle v (z v)), 1)).trans ?_)
      simp only [iAt_C]
      rw [Finset.prod_eq_mul _ _ (emb_ne v).symm (fun τ _ e => by simp [e.1, e.2]) (by simp) (by simp),
        show (χ.χ ((1, Pi.mulSingle v (z v)), 1) : ℂ) = _ from h2 v (z v)]
      simp [emb_ne v]; field_simp
    · refine Units.ext ((e0 ((Pi.mulSingle v (x v), 1), 1)).trans ?_)
      simp only [iAt_R]
      rw [Finset.prod_eq_single v.1.embedding (fun τ _ e => by simp [e]) (by simp),
        show (χ.χ ((Pi.mulSingle v (x v), 1), 1) : ℂ) = _ from h1 v (x v) (hx v)]
      simp [zpow_ne_zero]
  simpa [μ, mul_eq_one_iff_eq_inv] using this
theorem alg_of_wt {a} (h : χ.cusp.Wt a) : Alg χ fun τ => a τ 0 := alg_of_loc (wt_re h) (wt_co h)
theorem alg_abs (χ : Hecke k) {a} (h : Alg χ a) {r : ℝ} (hr : ∀ x, ‖(χ.χ x : ℂ)‖ = abI x ^ r) (τ) :
    ((a τ + a (ComplexEmbedding.conjugate τ) : ℤ) : ℝ) = -2 * r := by
  have inj : ∀ {s t : ℝ}, (2 : ℝ) ^ s = 2 ^ t → s = t := fun e => (Real.rpow_right_inj (by norm_num) (by norm_num)).1 e
  by_cases t : (InfinitePlace.mk τ).IsReal
  · let v : RP k := ⟨_, t⟩
    have e : v.1.embedding = τ := InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 t)
    have := hr ((Pi.mulSingle v (Units.mk0 2 two_ne_zero), 1), 1)
    rw [h _ rfl fun w => by by_cases c : w = v <;> simp [Pi.mulSingle_apply, c]] at this
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, iAt_R, abI, Pi.mulSingle_apply, apply_ite, e] at this
    rw [Finset.prod_eq_single τ (fun τ _ e => by simp [e]) (by simp)] at this
    have : (2 : ℝ) ^ (-a τ : ℝ) = 2 ^ r := by simpa [← Real.rpow_intCast, Real.rpow_neg] using this
    rw [show ComplexEmbedding.conjugate τ = τ from InfinitePlace.isReal_mk_iff.1 t, ← inj this]; push_cast; ring
  · let v : CP k := ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 t⟩
    have := hr ((1, Pi.mulSingle v (Units.mk0 2 two_ne_zero)), 1)
    rw [h _ rfl fun w => by simp] at this
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, iAt_C] at this
    rw [show abI (K := k) ((1, Pi.mulSingle v (Units.mk0 2 two_ne_zero)), 1) = 2 ^ 2 by
      simp only [abI, Pi.mulSingle_apply, apply_ite]; simp] at this
    rw [Finset.prod_eq_mul _ _ (emb_ne v).symm (fun τ _ e => by simp [e.1, e.2]) (by simp) (by simp)] at this
    have : (2 : ℝ) ^ (-a v.1.embedding - a (ComplexEmbedding.conjugate v.1.embedding) : ℝ) = 2 ^ (2 * r) := by
      rw [Real.rpow_mul (by norm_num), sub_eq_add_neg, Real.rpow_add (by norm_num)]
      simpa [← Real.rpow_intCast, Real.rpow_neg, emb_ne v, map_ofNat] using this
    have := inj this
    rcases InfinitePlace.embedding_mk_eq τ with a | a <;> simp only [v, a] at this <;> push_cast
    · linarith
    · rw [ComplexEmbedding.involutive_conjugate] at this; linarith
end
def wdOf (ι : Ql l ≃+* ℂ) (x : Pt) (μ : x.Kˣ →* ℂˣ) (h : Continuous μ) : WeilDeligneRep₂ x.k x.P (Ql l) 1 where
  ρ := (Matrix.scalar (Fin 1)).toMonoidHom.comp (ι.symm.toMonoidHom.comp ((Units.coeHom ℂ).comp (μ.comp (weilReciprocityMap x))))
  N := 0
  smooth := by
    obtain ⟨ρ, ⟨N, n1, n2⟩, e⟩ := (LocalCoefficients.wlf.rc.ch1 x _).2 ⟨μ, h, rfl⟩
    refine ⟨N, n1, fun g a b => ?_⟩
    have := congrFun e g
    rw [chQ, ch, subgroupExtendByZero_of_mem₂ _ g.2, subgroupExtendByZero_of_mem₂ _ g.2, n2 _ a b] at this
    have : (μ (weilReciprocityMap x g) : ℂ) = 1 := by simpa using this
    simp [this]
  nil := .zero
  rel _ := by simp
theorem wdOf_val (ι : Ql l ≃+* ℂ) (x : Pt) (μ h) (w) : (wdOf ι x μ h).ρ w 0 0 = ι.symm (μ (weilReciprocityMap x w)) := by simp [wdOf]
theorem wdOf_par (ι : Ql l ≃+* ℂ) (x : Pt) (μ h) : ((wdOf ι x μ h).map ι.toRingHom).par = parameterOfQuasicharacter x μ := by
  rw [WeilDeligneTheory.P.par_N0 _ (by simp [WeilDeligneRep₂.map, wdOf]), parameterOfQuasicharacter]
  congr 1
  funext g
  simp only [ch, chQ, subgroupExtendByZero₃]
  split_ifs
  · simp [WeilDeligneRep₂.map, wdOf]
  · rfl
theorem gen_r1 (ν : G → (Ol l)ˣ) (g) : (gen (r1 ν) g).val 0 0 = ((ν g : Ol l) : Ql l) := by simp [gen, TensorProductLifting.dg]
theorem wd_ne (ι : Ql l ≃+* ℂ) (x : Pt) (hl : (l : Zb) ∉ x.P) {μ : x.Kˣ →* ℂˣ} (h : Continuous μ) {r : G → Mat 1 (Ql l)}
    (e : ∀ w : x.W, ι (r w 0 0) = μ (weilReciprocityMap x w)) {ρ : Rep 1 (Ql l)} (hρ : IsRepQ x.D ρ) : wdPar x ι r = parameterOfQuasicharacter x μ := by
  obtain ⟨F, t, a, b, -⟩ := GaloisRepresentationBasics.wd_spec hl hρ
  rw [Wf.wd_par ι hl (V := wdOf ι x μ h) ⟨F, t, a, b, fun _ _ _ w _ => ?_⟩, wdOf_par]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, show (wdOf ι x μ h).N = 0 from rfl, smul_zero, IsNilpotent.exp_zero,
    mul_one, wdOf_val, ← e]; simp
theorem parT_hecke_cusp_eq_parQ (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] (χ : Hecke k) (P hP) :
    FC.normalizedTwistParameter ⟨k, inferInstance, Hecke.cusp χ⟩ P hP = parameterOfQuasicharacter (ptk k P hP) (χ.loc _) := by
  rw [← Hecke.par_cusp LocalCoefficients.locF_holds (LocalCoefficients.ht S) (ptk k P hP) χ, FC.normalizedTwistParameter, Cusp.par]
  congr 1
  simp only [AutomorphicComparison.Rp.tw, FC.loc]
  congr 1
  ext; simp; rfl
end LocalCoefficients.Gal
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix PadicHodge
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l}
theorem deg_W (hl : (l : Zb) ∈ x.P) (hj : Ind j x.P) {g : Γ l} (hg : g ∈ localGaloisComap j x.k x.P) {a b} (d : Deg g a b) :
    res j g ∈ x.W ∧ (x.q : Ql l) ^ deg x.k x.P (res j g) * l ^ b = l ^ a := by
  let y := ptP ⊥ inferInstance x.P x.max
  have le : y.IsLocalExtension x := ⟨bot_le, rfl⟩
  have q : y.q = l := card_bot (Fact.out : l.Prime) x.max hl
  have i : IsDeg y.k y.P (res j g) (a - b) := ⟨Gal_anti bot_le hg.2, a, b, rfl, fun z => (hj _).2 (by
    rw [show GaloisComparison.qq y.k y.P = l from q]
    have := d (j z) (mem_padicClosureIntegers_iff_norm_le_one₂.1 (Valuation.Integers.mem_of_integral
      (Valuation.integer.integers (Valued.v : Valuation (Ql l) NNReal))
      (x := j z) (map_isIntegral_int j z.isIntegral_coe).tower_top))
    rw [← res_spec, ← map_pow j, ← map_pow j, ← map_sub j] at this
    exact this)⟩
  obtain ⟨e1, f, -, e2, e3, -⟩ := weil.sub _ _ le
  have m : res j g ∈ x.W := e1.ge ⟨(weil.mem y _).2 ⟨_, i⟩, hg.2⟩
  refine ⟨m, ?_⟩
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  rw [e2, q, Nat.cast_pow, ← zpow_natCast, ← _root_.zpow_mul, ← e3 _ m, weil.uniq y _ _ i, zpow_sub₀ l0]
  simp [l0]
structure Blk (x : Pt) (j : Qb →+* Ql l) (A : x.Kˣ → Ql l) (h : ℤ) (L : Γ l → (Ql l)ˣ) (m : Γ l → Ql l) : Prop where
  rep : IsRepL (localGaloisComap j x.k x.P) (c1 L)
  wp : IsPotCrystallineWeilAction (localGaloisComap j x.k x.P) (fun g => L g) m
  ht : IsHodgeTateLocal (localGaloisComap j x.k x.P) (c1 L) ∧ HasHT (localGaloisComap j x.k x.P) (c1 L) 1 {h}
  val : ∀ γ (w : x.W), (w : G) = res j γ → (L γ : Ql l) = A (weilReciprocityMap x w) * m γ
  ine : ∀ γ ∈ localGaloisComap j x.k x.P, Deg γ 0 0 → m γ = 1
def HasBlk (x : Pt) (j : Qb →+* Ql l) (A : x.Kˣ → Ql l) (h : ℤ) : Prop := ∃ L m, Blk x j A h L m
variable {H : Subgroup (Γ l)} {L L' : Γ l → (Ql l)ˣ}
theorem rep_mul (a : IsRepL H (c1 L)) (b : IsRepL H (c1 L')) : IsRepL H (c1 fun g => L g * L' g) := by
  obtain ⟨o, a⟩ := isLocalRep_diagonal_iff.1 a
  obtain ⟨-, b⟩ := isLocalRep_diagonal_iff.1 b
  exact isLocalRep_diagonal_iff.2 ⟨o, fun l => ⟨fun x hx y hy => by
    rw [(a l).1 x hx y hy, (b l).1 x hx y hy, mul_mul_mul_comm], by simpa using (a l).2.fun_mul (b l).2⟩⟩
theorem rep_inv (a : IsRepL H (c1 L)) : IsRepL H (c1 fun g => (L g)⁻¹) := by
  obtain ⟨o, a⟩ := isLocalRep_diagonal_iff.1 a
  exact isLocalRep_diagonal_iff.2 ⟨o, fun l => ⟨fun x hx y hy => by rw [(a l).1 x hx y hy, mul_inv], by
    simpa using (a l).2.fun_inv₀ fun x _ => (L x).ne_zero⟩⟩
theorem HasBlk.mul {A A' h h'} (a : HasBlk x j A h) (b : HasBlk x j A' h') :
    HasBlk x j (fun u => A u * A' u) (h + h') := by
  obtain ⟨L, m, a⟩ := a
  obtain ⟨L', m', b⟩ := b
  obtain ⟨-, -, t⟩ := (local_admissibility_laws l).tens 1 1 _ (c1 L) (c1 L') (c1 fun g => L g * L' g) fun g _ => by
    ext x y
    obtain rfl : x = y := Subsingleton.elim (α := Fin 1) x y
    simp [dgL]
  exact ⟨_, _, rep_mul a.rep b.rep, a.wp.mul b.wp, ⟨(t a.ht.1 b.ht.1).1, by
    simpa using (t a.ht.1 b.ht.1).2 1 _ _ a.ht.2 b.ht.2⟩,
    fun γ w e => by rw [Units.val_mul, a.val γ w e, b.val γ w e, mul_mul_mul_comm],
    fun γ c d => by rw [a.ine γ c d, b.ine γ c d, mul_one]⟩
theorem HasBlk.inv {A h} (a : HasBlk x j A h) : HasBlk x j (fun u => (A u)⁻¹) (-h) := by
  obtain ⟨L, m, a⟩ := a
  obtain ⟨-, -, t⟩ := (local_admissibility_laws l).dual 1 _ (c1 L) (c1 fun g => (L g)⁻¹) fun g _ => by
    ext x y
    simp [dgL, Subsingleton.elim x y]
  exact ⟨_, _, rep_inv a.rep, by simpa using a.wp.inv fun g _ => (L g).ne_zero, ⟨(t a.ht.1).1, by
    simpa using (t a.ht.1).2 1 _ a.ht.2⟩,
    fun γ w e => by rw [Units.val_inv_eq_inv_val, a.val γ w e, mul_inv], fun γ c d => by rw [a.ine γ c d, inv_one]⟩
theorem c1_one : c1 (fun _ : Γ l => 1) = 1 := by
  funext g; ext a b; simp [dgL, Subsingleton.elim a b]
theorem HasBlk.one (hj : Ind j x.P) : HasBlk x j (fun _ => 1) 0 := by
  have o := ((trans l).op _ j x.k hj x.fd).1
  obtain ⟨c, h⟩ := (local_admissibility_laws l).triv 1 _ o
  exact ⟨fun _ => 1, fun _ => 1, c1_one (l := l) ▸ c.1, IsPotCrystallineWeilAction.one o, c1_one (l := l) ▸
    ⟨(local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ c), h 1⟩, by simp, by simp⟩
theorem HasBlk.zpow {A h} (hj : Ind j x.P) (a : HasBlk x j A h) (n : ℤ) : HasBlk x j (fun u => A u ^ n) (n * h) := by
  have k : ∀ n : ℕ, HasBlk x j (fun u => A u ^ n) (n * h) := fun n => by
    induction n with
    | zero => simpa using HasBlk.one hj
    | succ n ih => simpa [pow_succ, add_mul] using ih.mul a
  cases n with
  | ofNat n => simpa using k n
  | negSucc n => 
    have := (k (n + 1)).inv
    rw [← neg_mul] at this
    simp only [zpow_negSucc]
    exact this
theorem HasBlk.prod {I : Type} (hj : Ind j x.P) (s : Finset I) {A : I → x.Kˣ → Ql l} {h : I → ℤ}
    (a : ∀ i, HasBlk x j (A i) (h i)) : HasBlk x j (fun u => ∏ i ∈ s, A i u) (∑ i ∈ s, h i) := by
  induction s using Finset.induction_on with
  | empty => simpa using HasBlk.one hj
  | insert i s ha ih => simpa [Finset.prod_insert ha, Finset.sum_insert ha] using (a i).mul ih
theorem core (hl : (l : Zb) ∈ x.P) (hj : Ind j x.P) {A h} (B : HasBlk x j A h) (ι : Ql l ≃+* ℂ) {μ : x.Kˣ →* ℂˣ}
    (c : Continuous μ)
    {ν : G → (Ol l)ˣ} (n : TensorProductLifting.IsCh x.D ν) (e : ∀ w : x.W, ((ν w : Ol l) : Ql l) = ι.symm (μ (weilReciprocityMap x w)) * A (weilReciprocityMap x w)) :
    PadicHodge.IsWeilDeligneRepOf (localGaloisComap j x.k x.P) (localPullbackRep j (r1 ν)) (fun γ => subgroupExtendByZero₃ (fun w => (wdOf ι x μ c).ρ w) (res j γ)) 0 ∧
    DeR (localGaloisComap j x.k x.P) (localPullbackRep j (r1 ν)) ∧ HasHT (localGaloisComap j x.k x.P) (localPullbackRep j (r1 ν)) 1 {h} := by
  obtain ⟨L, m, B⟩ := B
  have r0 := ((trans l).rep 1 _ j x.k (r1 ν) hj x.fd).1 (isRep_rankOne_iff_isWeilCharacter.2 n)
  rw [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal] at r0 ⊢
  set ν' : Γ l → (Ql l)ˣ := fun γ => uq l (ν (res j γ))
  have rψ := rep_mul r0 (rep_inv B.rep)
  obtain ⟨N, n1, n2⟩ := (wdOf ι x μ c).smooth
  let U := localGaloisComap j x.k x.P ⊓ (Gal N).comap (res j)
  have o : IsOpen (U : Set (Γ l)) := r0.1.inter ((isOpen_Gal N).preimage ((trans l).inj j).2.1)
  have ev : ∀ γ (w : x.W), (w : G) = res j γ → (ν' γ : Ql l) * (L γ : Ql l)⁻¹ * m γ = ι.symm (μ (weilReciprocityMap x w)) :=
    fun γ w a => by
      have := (L γ).ne_zero
      rw [B.val γ w a] at this ⊢
      rw [show (ν' γ : Ql l) = _ from a ▸ e w]
      field_simp [left_ne_zero_of_mul this, right_ne_zero_of_mul this]
  have iu : ∀ g ∈ U, Deg g 0 0 → ν' g = L g := fun g hg d => Units.ext (by
    have i : res j g ∈ LocalInertiaGroup x.k x.P := ⟨((trans l).ine _ j g hj).2 d, hg.1.2⟩
    have := ev g ⟨_, (weil.le x).1 i⟩ rfl
    rw [← wdOf_val ι x μ c, n2 ⟨_, (weil.le x).1 i⟩ i hg.2, B.ine g hg.1 d, mul_one] at this
    exact (mul_inv_eq_one₀ (L g).ne_zero).1 this)
  have rs : ∀ {L}, IsRepL (localGaloisComap j x.k x.P) (c1 L) → IsRepL U (c1 L) := fun a =>
    ⟨o, fun s hs t ht => a.2.1 s hs.1 t ht.1, a.2.2.mono fun _ h => h.1⟩
  have w1 := (IsPotCrystallineWeilAction.unr (ν := fun g => (ν' g : Ql l) * (L g : Ql l)⁻¹) (inf_le_left : U ≤ _) (rs rψ) (by simp [dgL])
    fun g hg d => Units.ext (by simp [dgL, iu g hg d])).mul B.wp
  have wd := (w1.congr (ν' := fun g => ν' g) (fun g _ => by simp) fun _ _ _ _ _ => rfl).isWD_of_character r0 (by simp [dgL])
    (R := fun γ => subgroupExtendByZero₃ (fun w => (wdOf ι x μ c).ρ w) (res j γ)) fun g hg a b d => by
      rw [subgroupExtendByZero_of_mem₂ _ (deg_W hl hj hg d).1, wdOf_val]; exact (ev g _ rfl).symm
  obtain ⟨V, v1, v2⟩ := ((weilDeligneProperties_holds l).cris _ _ _ _ _ wd).1.2 rfl
  have dr := ((local_admissibility_laws l).desc _ _ _ _ v1 r0).1 ((local_admissibility_laws l).cris_dR _ _ _ v2)
  refine ⟨wd, dr, ?_⟩
  have q := fun L => (local_properties_restrict_iso (H := localGaloisComap j x.k x.P) (local_admissibility_laws l) (ρ := c1 L) (ρ' := c1 L) (X := 1) o inf_le_left
    (by simp)).2.2.2.1
  exact ((q ν' ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ dr)).2 1 _).2
    (((unr_tw (local_admissibility_laws l) (rs r0) (rs B.rep) iu).2.2 (q L B.ht.1).1).2 1 _ (((q L B.ht.1).2 1 _).1 B.ht.2))
def HasLocalBlocksAboveEll (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (a : (k →+* ℂ) → ℤ) : Prop :=
  ∀ P hP j, (l : Zb) ∈ P → Ind j P → HasBlk (ptk k P hP) j
    (fun u => ∏ τ : k →+* ℂ, (lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ (ptk k P hP).v u) : Ql l) ^ (-a τ))
    (a (ι.toRingHom.comp (j.comp (algebraMap k Qb))))
variable {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {χ : Hecke k} {a} {ν : G → (Ol l)ˣ}
theorem at_l (h : IsRChar ι χ a ν) (B : HasLocalBlocksAboveEll ι k a) (P hP) (hl : (l : Zb) ∈ P) :
    PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 ν) (fun j => {a (ι.toRingHom.comp (j.comp (algebraMap k Qb)))}) ∧
    WDl ι (ptk k P hP) (r1 ν) (parameterOfQuasicharacter (ptk k P hP) (χ.loc _)) ∧
    ((∀ u ∈ CompletionUnits (ptk k P hP).v, χ.loc _ u = 1) → PadicHodge.sst 1 l k P (r1 ν) ∧ PadicHodge.cris 1 l k P (r1 ν)) := by
  have n : TensorProductLifting.IsCh (ptk k P hP).D ν := ⟨fun s hs t ht => h.ch.1 s hs.2 t ht.2, h.ch.2.mono fun _ h => h.2⟩
  have lc : PadicHodge.Loc l k P (r1 ν) := ⟨inferInstance, hP, hl, isRep_rankOne_iff_isWeilCharacter.2 n⟩
  have c := fun j hj => core (x := ptk k P hP) hl hj (B P hP j hl hj) ι (χ.loc_cont _) n (h.loc P hP)
  refine ⟨⟨lc, fun j hj => (c j hj).2⟩, ⟨_, ⟨lc, fun j hj => (c j hj).1⟩, wdOf_par _ _ _ _⟩, fun u => ?_⟩
  have : ∀ j, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j (r1 ν)) := fun j hj =>
    ((weilDeligneProperties_holds l).cris _ _ _ _ _ (c j hj).1).2.2 rfl _ le_rfl (c j hj).1.1.1 fun g hg d => by
      have i : res j g ∈ LocalInertiaGroup k P := ⟨((trans l).ine _ j g hj).2 d, hg.2⟩
      have m := (weil.le (ptk k P hP)).1 i
      rw [subgroupExtendByZero_of_mem₂ _ m]
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, wdOf_val]
      erw [u _ (show od _ = 0 by
        rw [ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, ((weil.ker (ptk k P hP) _ m).1).2 i, neg_zero])]
      simp
  exact ⟨⟨lc, fun j hj => semistable_of_crystalline (this j hj)⟩, lc, this⟩
theorem alg_norm (k : Type) [Field k] [NumberField k] (e : ℤ) : Alg (Hecke.abs k e) fun _ => -e :=
  alg_of_loc (fun w y hy => by
    show ((abI (K := k) ((Pi.mulSingle w y, 1), 1) : ℝ) : ℂ) ^ (e : ℂ) = _
    simp only [abI, Pi.mulSingle_apply, apply_ite]
    simp [abs_of_pos hy]) fun w z => by
    show ((abI (K := k) ((1, Pi.mulSingle w z), 1) : ℝ) : ℂ) ^ (e : ℂ) = _
    simp only [abI, Pi.mulSingle_apply, apply_ite]
    simp [← mul_zpow, Complex.mul_conj']
theorem rc_uniq {ν ν'} (h : IsGaloisCharacterOfHecke ι χ ν) (h' : IsGaloisCharacterOfHecke ι χ ν') : ∀ g ∈ Gal k, ν g = ν' g := fun _ hg =>
  GaloisRepresentationBasics.dense_frob LocalCoefficients.wlf.cheb inferInstance h.1.2.2 h'.1.2.2 ((ae_off l Fact.out).mono fun P hP hl φ hφ =>
    have m : φ⁻¹ ∈ (ptk k P hP).W := inv_mem (Subgroup.subset_closure hφ)
    ι.injective ((h.2 P hP hl ⟨_, m⟩).trans (h'.2 P hP hl ⟨_, m⟩).symm)) hg
theorem rc_abs (e : ℤ) : IsGaloisCharacterOfHecke ι (Hecke.abs k e) fun g => eps l g ^ e :=
  ⟨⟨fun a _ b _ => by simp only [GaloisComparison.eps_mul, mul_zpow], by simp [GaloisComparison.eps_one],
    ((GaloisComparison.eps_cont l).zpow₀ e fun g => .inl (R.eps_ne g)).continuousOn⟩, fun P hP hl w => by
    refine Eq.trans ?_ (La.abs_loc LocalCoefficients.wlf.rc (ptk k P hP) w e).symm
    beta_reduce
    rw [La.eps_W (ptk k P hP) hl w.2, ← _root_.zpow_mul]; simp⟩
theorem hasLocalBlocksAboveEll_parallel (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (m : ℤ) : HasLocalBlocksAboveEll ι k fun _ => m := fun P hP j hl hj => by
  obtain ⟨ν, h⟩ := rChar _ _ (alg_norm k 1) ι
  have o := ((trans l).op (ptk k P hP).P j (ptk k P hP).k hj inferInstance).1
  have t := (local_admissibility_laws l).triv 1 _ o
  obtain ⟨c, -, -, b⟩ := (local_admissibility_laws l).twist 1 (localGaloisComap j (ptk k P hP).k (ptk k P hP).P) 1 (c1 epsL) 1 fun g _ => by
    ext i j
    simp [dgL, Subsingleton.elim i j]
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have B : HasBlk (ptk k P hP) j (fun u => ∏ τ : k →+* ℂ, (lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ (ptk k P hP).v u) : Ql l))
      (-1) := by
    refine ⟨epsL, fun γ => ((ptk k P hP).q : Ql l) ^ deg (ptk k P hP).k (ptk k P hP).P (res j γ), (c t.1).1, ?_,
      ⟨(local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ (c t.1)), fun i => ?_⟩, fun γ w e => ?_, fun γ m d => ?_⟩
    · simpa using (IsPotCrystallineWeilAction.eps (r := fun γ => (((ptk k P hP).q : Ql l) ^ deg (ptk k P hP).k (ptk k P hP).P (res j γ))⁻¹) o fun g hg a b d => by
        rw [← (deg_W (x := ptk k P hP) hl hj hg d).2]
        exact inv_mul_cancel_left₀ (left_ne_zero_of_mul ((deg_W (x := ptk k P hP) hl hj hg d).2 ▸ pow_ne_zero _ l0)) _).inv
        fun g _ => inv_ne_zero (epsL g).ne_zero
    · rw [b, ← t.2 1, Multiset.replicate_one, Multiset.count_singleton, Multiset.count_singleton]
      exact if_congr (by omega) rfl rfl
    · have := (rc_uniq h.rc (rc_abs 1) _ ((weil.le (ptk k P hP)).2 w.2).2).symm.trans (h.loc P hP w)
      rw [show ((Hecke.abs k (1 : ℤ)).loc (ptk k P hP).v _ : ℂ) = _ from La.abs_loc LocalCoefficients.wlf.rc (ptk k P hP) w 1, e, (trans l).eps] at this
      simpa [mul_comm] using this
    · simpa using (deg_W (x := ptk k P hP) hl hj m d).2
  simpa [Finset.prod_zpow] using B.zpow hj (-m)
end LocalCoefficients.Gal
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime]
theorem pure (x : Pt) {μ : x.Kˣ →* ℂˣ} (c : Continuous μ) {r : ℝ}
    (h : ∀ w : x.W, ‖(μ (weilReciprocityMap x w) : ℂ)‖ = (x.q : ℝ) ^ (deg x.k x.P w * r)) : ∀ a ∈ parameterOfQuasicharacter x μ, a.2 = r := by
  obtain ⟨ρ, ⟨N, n1, n2⟩, e⟩ := (LocalCoefficients.wlf.rc.ch1 x _).2 ⟨μ, c, rfl⟩
  have e1 : ∀ w : x.W, ρ w 0 0 = μ (weilReciprocityMap x w) := fun w => by
    have := congrFun e w
    rw [chQ, ch, subgroupExtendByZero_of_mem₂ _ w.2, subgroupExtendByZero_of_mem₂ _ w.2] at this
    simpa [trace_fin_one] using this.symm
  let ρ' : x.W →* Mat 1 ℂ := MonoidHom.mk ⟨fun w => weilNormHom weil x (-r) w • ρ w, by simp⟩ fun a b => by
    simp [smul_smul, mul_comm]
  have i : IsIrr x.k x.P (ch ρ') := ⟨1, ρ', ⟨N, n1, fun g a b => by
      show nrm x.k x.P (-r) g • ρ g = 1
      rw [n2 g a b, nrm_I weil x _ a, one_smul]⟩,
    ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩, ⟨1, fun g i j => by
      show ‖nrm x.k x.P (-r) g * ρ g i j‖ ≤ 1
      have := (weil.phi x).2.2.1
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, norm_mul, norm_nrm weil, e1, h, ← Real.rpow_add (by positivity)]
      simp⟩, rfl⟩
  have : parameterOfQuasicharacter x μ = {((⟨_, i⟩, 0), r)} := Z_inj weil x (funext fun t => funext fun g => by
    rw [parameterOfQuasicharacter, invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ⟨ρ, ⟨N, n1, n2⟩, e⟩), Z_single, TwistedIrreducibleInvariant, e]
    simp only [ch, subgroupExtendByZero₃, Pi.mul_apply]
    split_ifs with m
    · have := congrFun (nrm_add weil x (-r) r) g
      rw [show (-r + r : ℂ) = 0 by simp, nrm_zero] at this
      show _ = (nrm x.k x.P (-r) g • ρ ⟨g, m⟩).trace * _ * _
      rw [trace_smul, smul_eq_mul, mul_right_comm _ (trace _), show nrm _ _ _ g * nrm _ _ _ g = 1 from this.symm]
      simp
    · simp)
  rw [this]; simp
variable {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ψ : Hecke k} {ν : G → (Ol l)ˣ}
theorem wt_uniq {a a'} (h : ψ.cusp.Wt a) (h' : ψ.cusp.Wt a') (τ) : a τ 0 = a' τ 0 := by
  simpa using (h τ).2.symm.trans (h' τ).2
theorem unr_of {v} {J} (hJ : ∀ u ∈ CompletionUnits v, GeneralLinearGroup.scalar (Fin 1) u ∈ J) (h : Fixes (ψ.cusp.loc v) J) :
    ∀ u ∈ CompletionUnits v, ψ.loc v u = 1 := fun u hu => by
  obtain ⟨y, y0, h⟩ := h
  have := h _ (hJ u hu)
  rw [(LocalCoefficients.locF_holds _ 1 ψ.cusp v).2.2.2.2.2.1 ψ ψ.isChar.isCentralCharacter_of_isChar u] at this
  exact Units.ext ((smul_left_injective ℂ y0 (this.trans (one_smul _ _).symm)))
theorem isGal0 (S : SupercuspidalCorrespondenceExists) {a} (w : ψ.cusp.Wt a) (h : IsRChar ι ψ (fun τ => a τ 0) ν) (B : HasLocalBlocksAboveEll ι k fun τ => a τ 0) :
    IsGal0 ⟨k, inferInstance, ψ.cusp⟩ l ι (r1 ν) := by
  have rp : IsRep (Gal k) (r1 ν) := isRep_rankOne_iff_isWeilCharacter.2 h.ch
  refine ⟨rp, fun V _ => ?_, fun P hP hl => ?_, ?_, fun a' w' P hP hl => ?_, fun P hP hl f => ?_⟩
  · rcases (isSimpleModule_iff_finrank_eq_one (R := Ql l) (M := Fin 1 → Ql l)).2 (by simp) |>.eq_bot_or_eq_top V
      with rfl | rfl
    exacts [⟨⊤, by simp, isCompl_bot_top⟩, ⟨⊥, by simp, isCompl_top_bot⟩]
  · rw [parT_hecke_cusp_eq_parQ S]
    exact wd_ne ι _ hl (ψ.loc_cont _) (fun w => by rw [gen_r1]; exact h.rc.2 P hP hl w)
      (isRep_genericFibre (rp.mono inf_le_right))
  · obtain ⟨r, hr⟩ := ((LocalCoefficients.habs k).2 ψ).1
    obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
    refine ⟨a τ 0 + a (ComplexEmbedding.conjugate τ) 0, fun P hP _ b hb => ?_⟩
    · rw [alg_abs ψ (alg_of_wt w) hr τ]
      rw [parT_hecke_cusp_eq_parQ S] at hb
      rw [pure (ptk k P hP) (ψ.loc_cont _) (r := r) (fun w => by
        erw [Hecke.loc_apply, hr, La.abs_W LocalCoefficients.wlf.rc, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]) b hb]
      ring
  · convert (at_l h B P hP hl).1 using 2 with j
    simp [htOf, wt_uniq w' w]
  · rw [parT_hecke_cusp_eq_parQ S]
    obtain ⟨-, b, c⟩ := at_l h B P hP hl
    have := c (unr_of (J := Iw _ 1) (fun u hu => Subgroup.subset_closure ⟨Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩,
      fun a b e => (e.ne (Subsingleton.elim _ _)).elim⟩) f)
    · exact ⟨b, this.1, fun _ => this.2⟩
    · simpa [Subsingleton.elim i j] using nle.2 (mem_completionUnits_iff_valued.1 hu).le
    · simpa [Subsingleton.elim i j] using nle.2 (mem_completionUnits_iff_valued.1 (inv_mem hu)).le
theorem rc_of (S : SupercuspidalCorrespondenceExists) {ρ} (h : IsLatticeInAttachedGaloisRep ⟨k, inferInstance, ψ.cusp⟩ l ι ρ) : IsGaloisCharacterOfHecke ι ψ fun g => (gen ρ g).val 0 0 := by
  have q := isRep_genericFibre h.1
  refine ⟨⟨fun a ha b hb => by simp [q.1 a ha b hb, Matrix.mul_apply], by simp [q.1.one],
    (continuous_apply_apply 0 0).comp_continuousOn q.2⟩, fun P hP hl w => ?_⟩
  have e := h.2.2 P hP hl
  rw [parT_hecke_cusp_eq_parQ S, ← wdOf_par ι _ _ (ψ.loc_cont _)] at e
  have a := (GaloisRepresentationBasics.wd_spec (x := ptk k P hP) hl (isRep_genericFibre (h.1.mono inf_le_right))).awd
  have e := congrFun (((LocalCoefficients.wlf.par.chP _ _ _).symm.trans (congrArg (chP _) e)).trans (LocalCoefficients.wlf.par.chP _ _ _)) w
  rw [ch, ch, subgroupExtendByZero_of_mem₂ _ w.2, subgroupExtendByZero_of_mem₂ _ w.2] at e
  have n : (wd k P fun g => (gen ρ g).val).N = 0 := by
    obtain ⟨m, hm⟩ := (wd k P fun g => (gen ρ g).val).nil
    ext i j
    have := congrArg Matrix.det hm
    rw [Matrix.det_pow, det_fin_one, det_fin_one] at this
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact pow_eq_zero_iff'.1 this |>.1
  beta_reduce
  rw [GaloisRepresentationBasics.eq_N0 a n w]
  simp [WeilDeligneRep₂.map, wdOf, trace_fin_one] at e
  exact e
theorem weilDeligne_compatibility_at_ell (S : SupercuspidalCorrespondenceExists) {a} (w : ψ.cusp.Wt a) (B : HasLocalBlocksAboveEll ι k fun τ => a τ 0) {ρ}
    (h : IsLatticeInAttachedGaloisRep ⟨k, inferInstance, ψ.cusp⟩ l ι ρ) (P hP) (hl : (l : Zb) ∈ P) :
    WDl ι (ptk k P hP) ρ (FC.normalizedTwistParameter ⟨k, inferInstance, ψ.cusp⟩ P hP) := by
  obtain ⟨ν, n⟩ := rChar _ _ (alg_of_wt w) ι
  obtain ⟨V, v1, v2⟩ := (at_l n B P hP hl).2.1
  rw [parT_hecke_cusp_eq_parQ S]
  refine ⟨V, ⟨⟨inferInstance, hP, hl, h.1.mono inf_le_right⟩, fun j hj => ?_⟩, v2⟩
  refine (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) (X := 1) (v1.2 j hj).1.1 le_rfl fun g a => ?_).2.2.2.2 _ _ (v1.2 j hj)
  ext s t
  rw [Subsingleton.elim s 0, Subsingleton.elim t 0, one_mul, inv_one, mul_one]
  exact (rc_uniq (rc_of S h) n.rc _ a.2).trans (gen_r1 _ _).symm
section
variable {K : Type} [Field K] [NumberField K]
theorem ext_fin {η η' : Hecke K} (h : ∀ v, η.loc v = η'.loc v) : η = η' := by
  let θ : IdeleGroup₃ K →* ℂˣ := η.χ / η'.χ
  have c : Continuous θ := η.cont.div' η'.cont
  have f : ∀ y, θ (1, y) = 1 := fun y => by
    have := prod_formula c ∅ (a := (1, y)) (map_one θ) fun v _ => by
      rw [← R.eq_of_isLocalIdeleAtFinitePlace (a := localIdeleEmbedding₂ v _) ⟨rfl, ev_update_self _ 1 _, fun w hw => ev_update_ne hw 1 _⟩ (localIdele_spec v _)]
      simp [θ, ← Hecke.loc_apply, h]
    simpa using this
  have := hom_ext (f := fun g : GA K (Fin 1) => θ (adelicDet g)) (f' := fun _ => 1) (fun a b => by simp [adelicDet_mul])
    (by simp) (c.comp continuous_adelicDet) continuous_const (fun γ => by
      have : θ (adelicDet (rationalToAdelicGL₄ K _ γ)) = 1 := by rw [adelicDet_rational]; simp [θ, η.triv, η'.triv]
      rw [show adelicDet (rationalToAdelicGL₄ K _ γ) = adelicDet ((rationalToAdelicGL₄ K _ γ).1, 1) * (1, (adelicDet (rationalToAdelicGL₄ K _ γ)).2) from
        Prod.ext (mul_one _).symm (by simp [adelicDet]), map_mul, f, mul_one] at this
      exact this) fun y => by
      rw [← f (GeneralLinearGroup.det y)]; congr 1; exact Prod.ext (by simp [adelicDet]; exact ⟨rfl, rfl⟩) rfl
  refine Hecke.ext' fun x => congrArg Units.val (div_eq_one.1 ?_)
  simpa [adelicDet_adelicScalar_fin_one, θ] using congrFun this (scA x)
theorem character_eq_of_span_iso {K : Fld} [NumberField K] {c c' : GA K (Fin 1) →* ℂˣ} {π π' : Cusp K (Fin 1)} (h : CuspRepIso π π')
    (e : π.1 = Submodule.span ℂ {fun g => (c g : ℂ)}) (e' : π'.1 = Submodule.span ℂ {fun g => (c' g : ℂ)}) (g) :
    c g = c' g := by
  obtain ⟨E, hE⟩ := h
  let φ : π.1 := ⟨fun g => c g, e ▸ Submodule.subset_span rfl⟩
  have := hE g φ ((c g : ℂ) • φ) (funext fun x => by simp [φ, SymplecticTransfer.rt, mul_comm])
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (e'.le (E φ).2)
  have s0 : s ≠ 0 := by
    rintro rfl
    have : φ = 0 := E.map_eq_zero_iff.1 (Subtype.ext (hs.symm.trans (zero_smul _ _)))
    simpa [φ] using congrFun (congrArg Subtype.val this) 1
  rw [map_smul, Submodule.coe_smul, ← hs] at this
  have := congrFun this 1
  exact Units.ext (by simpa [SymplecticTransfer.rt, s0, mul_comm] using this)
def dA (f : IdeleGroup₃ K →* ℂˣ) : GA K (Fin 1) →* ℂˣ := MonoidHom.mk' (fun g => f (adelicDet g)) fun a b => by simp [adelicDet_mul]
theorem dual_tw (η χ' : Hecke K) : (η.cusp.dual.tw χ').1 = Submodule.span ℂ {fun g => (dA (χ'.χ / η.χ) g : ℂ)} := by
  rw [Cusp.tw_val, Cusp.dual_val]
  show Submodule.map _ (Submodule.map _ (Submodule.span _ _)) = _
  rw [Submodule.map_span, Submodule.map_span, Set.image_singleton, Set.image_singleton]
  congr 2; funext g
  simp [mulFn, adelicDet_adelicOuterInvolution, dA, div_eq_mul_inv]
theorem cusp_conj_eq_span (η : Hecke K) (σ : K ≃+* K) :
    (η.cusp.cj σ).1 = Submodule.span ℂ {fun g => (dA (η.χ.comp (ideleConjHom σ)) g : ℂ)} := by
  rw [(isConj_iff _).1 (η.cusp.isConj_cusp_conj _)]
  show Submodule.map _ (Submodule.span _ _) = _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g
  simp only [LinearMap.funLeft_apply, adelicDet_adelicTransport]; rfl
theorem cjI_jI_of_over {σ : K ≃+* K} {v v'} (h : Over σ v v') {F : FinitePlaceCompletion v →+* FinitePlaceCompletion v'} (hF : Ex σ.toRingHom F) (b) :
    cjI σ (localIdeleEmbedding₂ v b) = localIdeleEmbedding₂ v' (un F b) := by
  obtain rfl := h.eq
  obtain rfl : F = (completionTransportEquiv σ v').toRingHom := hF.uniq ⟨continuous_completionTransportEquiv _, completionTransportEquiv_toV _⟩
  refine Prod.ext (Prod.ext rfl (funext fun w => map_one _)) (Units.ext (ext_ev fun w => ?_))
  change completionTransportEquiv σ w (ev _ (upd _ 1 b.val)) = ev w (upd _ 1 _)
  by_cases e : w = v'
  · subst e; rw [ev_update_self, ev_update_self]; rfl
  · rw [ev_update_ne e, ev_update_ne fun a => e ((plE σ).injective a)]; simp
theorem archimedeanComponentAt_eq_embeddingComponent (τ) (x : IdeleGroup₃ K) : archimedeanComponentAt τ x = embeddingComponent x τ := by
  unfold archimedeanComponentAt
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [dif_pos (by simpa using w.2), embeddingComponent_real]; ext; simp [coe_uR]
  · rw [dif_neg (by simpa using InfinitePlace.not_isReal_iff_isComplex.2 w.2), embeddingComponent_complex]; ext; simp
  · rw [embeddingComponent_complex_conj, show conjugation₂ w.1.embedding = ComplexEmbedding.conjugate w.1.embedding from rfl,
      dif_neg (by simpa using InfinitePlace.not_isReal_iff_isComplex.2 w.2)]
    ext; simp [unitsConj_val, (emb_ne w).symm]
theorem alg_apply_iE_real {η : Hecke K} {a} (h : Alg η a) (φ) (t : ℝ) (t0 : (t : ℂ) ≠ 0) : (η.χ (iE φ (Units.mk0 (t : ℂ) t0)) : ℂ) =
    (t : ℂ) ^ (-(a φ + a (ComplexEmbedding.conjugate φ))) := by
  rw [h _ (by unfold iE embeddingCases; split_ifs <;> rfl) fun w => ?_]
  · simp only [archimedeanComponentAt_eq_embeddingComponent, embeddingComponent_iE, mul_zpow, Finset.prod_mul_distrib, neg_add, zpow_add₀ t0]
    simp [unitsConj_val, show conjugation₂ φ = ComplexEmbedding.conjugate φ from rfl]
  · have := congrArg Units.val ((embeddingComponent_real _ w).symm.trans (embeddingComponent_iE φ _ (Units.mk0 (t : ℂ) t0)))
    rw [coe_uR] at this
    have c : w.1.embedding = conjugation₂ φ ↔ w.1.embedding = φ := by
      constructor <;> intro e
      · rw [← embeddingConj_real w, e]; ext; simp [conjugation₂]
      · rw [← e, embeddingConj_real]
    simp only [c] at this
    split_ifs at this
    · have : ((iE φ (Units.mk0 (t : ℂ) t0)).1.1 w : ℝ) = t * t := Complex.ofReal_injective (this.trans (by simp [unitsConj_val]))
      exact this ▸ mul_self_pos.2 (by simpa using t0)
    · have : ((iE φ (Units.mk0 (t : ℂ) t0)).1.1 w : ℝ) = 1 := Complex.ofReal_injective (this.trans (by simp))
      exact this ▸ one_pos
end
end LocalCoefficients.Gal
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime] {F k : Fld} [NumberField F] [NumberField k] {ι : Ql l ≃+* ℂ} {ψ χ' : Hecke k}
  {χ : Hecke F} {ν : G → (Ol l)ˣ}
theorem norm_eq₂' (le : F ≤ k) (h : IsNormPullback χ χ') : letI := (incl le).toAlgebra; χ' = χ.nm k := by
  let _ := (incl le).toAlgebra
  refine ext_fin fun w => MonoidHom.ext fun b => ?_
  obtain ⟨P, hP, ho⟩ := exists_over k w
  obtain rfl : w = (ptk k P hP).v := HeightOneSpectrum.ext ho.symm
  have l' : (ptk F P hP).IsLocalExtension (ptk k P hP) := ⟨le, rfl⟩
  have o : (ptk k P hP).v ∈ placesOver₃ (K := F) k (ptk F P hP).v := (mem_placesOver_iff₃ (K := F) (L := k)).2 (WeilDeligneTheory.F.liesOver_inclusion_of_le l')
  obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv o
  rw [χ.hecke_norm_local o]
  refine h P hP _ b ?_
  rw [localNorm_eq₂ (x := ptk F P hP) (y := ptk k P hP) le hf, localNorm_eq hf]; rfl
theorem isRC_of_isNm (le : F ≤ k) (h : IsNormPullback χ χ') {μ} (r : IsGaloisCharacterOfHecke ι χ μ) : IsGaloisCharacterOfHecke ι χ' μ :=
  ⟨⟨fun a ha b hb => r.1.1 a (gal_anti le ha) b (gal_anti le hb), r.1.2.1, r.1.2.2.mono (gal_anti le)⟩,
    fun P hP hl w' => by
      have l' : (ptk F P hP).IsLocalExtension (ptk k P hP) := ⟨le, rfl⟩
      have mm := (weil.sub _ _ l').1.le w'.2
      exact (r.2 P hP hl ⟨w', mm.1⟩).trans
        (congrArg Units.val (h P hP _ _ (LocalCoefficients.wlf.rc.norm _ _ l' ⟨w', mm.1⟩ w' rfl))).symm⟩
def cI (k : Fld) [NumberField k] : IdeleGroup₃ k →* IdeleGroup₃ k := if _h : IsCMField k then ideleConjHom (cc0 k) else MonoidHom.id _
theorem chi_eq (h : CuspRepIso (FC.cc ⟨k, inferInstance, ψ.cusp⟩) (ψ.cusp.dual.tw χ')) (x) :
    χ'.χ x = ψ.χ x * ψ.χ (cI k x) := by
  have := character_eq_of_span_iso (c := dA (ψ.χ.comp (cI k))) h (by
    unfold FC.cc cI
    split_ifs
    · exact cusp_conj_eq_span _ _
    · rfl) (dual_tw ψ χ') (scA x)
  simp only [dA, MonoidHom.mk'_apply, adelicDet_adelicScalar_fin_one] at this
  exact (div_eq_iff_eq_mul'.1 this.symm)
theorem rc_conj (p : Plus F k) (n : TensorProductLifting.IsCh (Gal k) ν) (r : IsGaloisCharacterOfHecke ι ψ fun g => ((ν g : Ol l) : Ql l)) {c} (hc : IsCx c)
    (e : ∀ x, χ'.χ x = ψ.χ x * ψ.χ (cI k x)) :
    IsGaloisCharacterOfHecke ι χ' fun g => ((ν g : Ol l) : Ql l) * ((ν (c * g * c) : Ol l) : Ql l) := by
  have c2 := La.complexConjugation_sq hc
  refine ⟨⟨fun a ha b hb => ?_, by simpa [c2] using congrArg₂ (· * ·) r.1.2.1 r.1.2.1,
    r.1.2.2.mul (r.1.2.2.comp (f := fun g => c * g * c) (by fun_prop) fun g hg => La.P.conj_mul_conj_mem_gal p hc hg)⟩,
    fun P hP hl w => ?_⟩
  · have : c * (a * b) * c = c * a * c * (c * b * c) := by
      rw [show c * a * c * (c * b * c) = c * a * (c * c) * b * c by group, c2]; group
    simp only [this, n.1 a ha b hb, n.1 _ (La.P.conj_mul_conj_mem_gal p hc ha) _ (La.P.conj_mul_conj_mem_gal p hc hb)]
    push_cast; ring
  rw [map_mul, Hecke.loc_apply, e, Units.val_mul, ← Hecke.loc_apply, r.2 P hP hl w]
  congr 1
  unfold cI
  split_ifs with cm
  · have hP' := max_smul hP c
    obtain ⟨E, t⟩ := exists_localTransport (x := ptk k P hP) (x' := ptk k (c • P) hP') (s := c) (σ := cc0 k) (La.cc_eq (k := k) hc) rfl
    obtain ⟨w', w1, w2⟩ := t.rc ClassFieldsTheory.classFieldTheory_of_reciprocity w
    rw [inv_eq_of_mul_eq_one_right c2] at w1
    rw [← w1, r.2 _ hP' (fun m => hl (by
      have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 m
      rwa [show c⁻¹ • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb c⁻¹) l] at this)) w', w2, Hecke.loc_apply]
    exact congrArg (fun x => (ψ.χ x : ℂ)) (cjI_jI_of_over (fun a => by rw [← t.ov]; rfl) t.ex _).symm
  · have m := (complexConj_mem_gal_and_sq (p.2.1.resolve_right cm) hc).1
    have mw := ((weil.le (ptk k P hP)).2 w.2).2
    rw [n.1 _ (mul_mem m mw) _ m, n.1 _ m _ mw, mul_right_comm, ← n.1 _ m _ m, c2]
    have o : ((ν 1 : Ol l) : Ql l) = 1 := r.1.2.1
    push_cast
    rw [o, one_mul, r.2 P hP hl w, Hecke.loc_apply]; rfl
theorem tot (p : Plus F k) (φ : F →+* ℂ) : (InfinitePlace.mk φ).IsReal := by
  obtain ⟨φ', h⟩ := La.ext_emb φ
  exact InfinitePlace.isReal_mk_iff.2 (RingHom.ext fun a => by
    simpa [h] using ((p.2.2 a).1 a.2).2 φ')
theorem alg_chi (p : Plus F k) (h : IsNormPullback χ χ') {a} (al : Alg ψ a) (e : ∀ x, χ'.χ x = ψ.χ x * ψ.χ (cI k x)) :
    ∃ m : ℤ, Alg χ fun _ => m := by
  obtain ⟨r, hr⟩ := ((LocalCoefficients.habs k).2 ψ).1
  obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
  have c : ∀ φ, a φ + a (ComplexEmbedding.conjugate φ) = a τ + a (ComplexEmbedding.conjugate τ) := fun φ => by
    exact_mod_cast (alg_abs ψ al hr φ).trans (alg_abs ψ al hr τ).symm
  refine ⟨a τ + a (ComplexEmbedding.conjugate τ), alg_of_loc (fun v y hy => ?_) fun w => ?_⟩
  · let _ := (incl (La.P.le p)).toAlgebra
    obtain ⟨φ', h'⟩ := La.ext_emb v.1.embedding
    let φ := φ'.comp (algebraMap k Qb)
    have t0 : ((√y : ℝ) : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 hy).ne'
    have := e (iE φ (Units.mk0 _ t0))
    rw [norm_eq₂' (La.P.le p) h] at this
    change χ.χ (nmI F _) = _ at this
    have f : cI k (iE φ (Units.mk0 _ t0)) = iE φ (Units.mk0 _ t0) := by
      unfold cI
      split_ifs with cm
      · refine Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext fun w => (ideleConj_complexConj_complex _ w).trans ?_)) ?_
        · rw [← embeddingComponent_complex, embeddingComponent_iE]; ext; split_ifs <;> simp [unitsConj_val]
        · have : (iE φ (Units.mk0 _ t0)).2 = 1 := by unfold iE embeddingCases; split_ifs <;> rfl
          exact (congrArg (Units.map _) this).trans ((map_one _).trans this.symm)
      · rfl
    rw [relativeIdeleNorm_embeddingInclusion, show φ.comp (algebraMap F k) = v.1.embedding from RingHom.ext h', iE, embeddingCases_real, f] at this
    rw [show y = Units.map Complex.normSq.toMonoidHom (Units.mk0 _ t0) from Units.ext (by simp [hy.le]), re_eq, this,
      Units.val_mul, alg_apply_iE_real al, c, ← mul_zpow]
    simp
  · exact (InfinitePlace.not_isReal_iff_isComplex.2 w.2 (by simpa using tot p w.1.embedding)).elim
theorem todd {a} (al : Alg ψ a) (n : IsRChar ι ψ a ν) (p : IsPolarizedPair₂ ⟨k, inferInstance, ψ.cusp⟩ F χ) :
    ∃ μ, IsGaloisCharacterOfHecke ι χ μ ∧ IsTotallyOddPolarized k (gen (r1 ν)) fun g => eps l g ^ (1 - ((1 : ℕ) : ℤ)) * μ g := by
  obtain ⟨⟨p, -, χ', nm, i⟩, q⟩ := p
  have e := chi_eq i
  obtain ⟨m, am⟩ := alg_chi p nm al e
  obtain ⟨μ, h⟩ := rChar _ _ am ι
  refine ⟨_, h.rc, fun c hc => ⟨.inl rfl, fun cm => ?_, 1, by simp, by simp, fun g hg => ?_⟩⟩
  · obtain ⟨q1, b, q2⟩ := q cm
    obtain ⟨φ, hφ⟩ := hc
    have := h.re ⟨_, tot p (φ.comp (algebraMap F Qb))⟩ c ⟨φ, rfl, hφ⟩
    have m2 := alg_abs χ am (r := (2 * b : ℤ)) (fun x => by rw [q2, Real.rpow_intCast]) (φ.comp (algebraMap F Qb))
    have m3 : m + m = -2 * (2 * b) := by exact_mod_cast m2
    rw [q1, Even.neg_one_zpow ⟨-b, by omega⟩] at this
    have : ((μ c : Ol l) : Ql l) = -1 := ι.injective (by simpa using this)
    simp [this]
  · ext s t
    have := rc_uniq (rc_conj p n.ch n.rc hc e) (isRC_of_isNm (La.P.le p) nm h.rc) g hg
    simpa [Subsingleton.elim s 0, Subsingleton.elim t 0, Matrix.mul_apply, gen_r1] using this
def RankOneLocalBlocksAboveEll (C : FC 1 → Prop) : Prop := ∀ (π : FC 1) a (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), C π → π.π.Wt a →
  HasLocalBlocksAboveEll ι π.k fun τ => a τ 0
variable {C : FC 1 → Prop}
theorem gal1 (S : SupercuspidalCorrespondenceExists) (L : RankOneLocalBlocksAboveEll C) (π : FC 1) (l : ℕ) [Fact l.Prime] (ι) (c : C π) (r : π.π.IsRegularAlgebraic) :
    ∃ ρ, IsGal0 π l ι ρ := by
  obtain ⟨k, fd, π⟩ := π
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨ψ, rfl⟩ := exists_hecke π
  obtain ⟨a, w⟩ := r
  obtain ⟨ν, n⟩ := rChar _ _ (alg_of_wt w) ι
  exact ⟨_, isGal0 S w n (L _ a l ι c w)⟩
theorem bl (S : SupercuspidalCorrespondenceExists) (L : RankOneLocalBlocksAboveEll C) : PolarizedGaloisRepFamily 1 C := fun π F _ χ l _ ι c _ r p => by
  obtain ⟨k, fd, π⟩ := π
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨ψ, rfl⟩ := exists_hecke π
  obtain ⟨a, w⟩ := r
  obtain ⟨ν, n⟩ := rChar _ _ (alg_of_wt w) ι
  obtain ⟨μ, m1, m2⟩ := todd (alg_of_wt w) n p
  exact ⟨_, μ, m1, isGal0 S w n (L _ a l ι c w), m2⟩
theorem ba (S : SupercuspidalCorrespondenceExists) (L : RankOneLocalBlocksAboveEll C) : PolarizedGaloisRepRankFamily 1 C := fun π F _ χ l _ ι a ρ c _ w _ _ r P hP hl => by
  obtain ⟨k, fd, π⟩ := π
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨ψ, rfl⟩ := exists_hecke π
  exact weilDeligne_compatibility_at_ell S w (L _ a l ι c w) r P hP hl
theorem loc_par : RankOneLocalBlocksAboveEll HasParallelWeight := fun π a l _ ι ⟨b, c⟩ w => by
  obtain ⟨k, fd, π⟩ := π
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨ψ, rfl⟩ := exists_hecke π
  simpa only [wt_uniq w c] using hasLocalBlocksAboveEll_parallel ι k (b 0)
theorem par_of_tr (π : FC 1) (t : TRe π) (r : π.π.IsRegularAlgebraic) : HasParallelWeight π := by
  obtain ⟨k, fd, π⟩ := π
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨ψ, rfl⟩ := exists_hecke π
  obtain ⟨a, w⟩ := r
  obtain ⟨r, hr⟩ := ((LocalCoefficients.habs k).2 ψ).1
  obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
  have c : ∀ φ : k →+* ℂ, ComplexEmbedding.conjugate φ = φ := fun φ => @IsTotallyReal.complexEmbedding_isReal _ _ t φ
  refine ⟨a τ, ?_⟩
  convert w using 1
  funext φ i
  have := (alg_abs ψ (alg_of_wt w) hr φ).trans (alg_abs ψ (alg_of_wt w) hr τ).symm
  rw [c, c, Int.cast_inj] at this
  rw [Subsingleton.elim i 0]; omega
end LocalCoefficients.Gal
end
end
