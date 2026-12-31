import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CocompactTorusFiniteness
section
open scoped NumberField Topology Classical Matrix
open Matrix Polynomial MeasureTheory
open AutomorphicRepresentationsGL (GA FiniteAdeles₄ rationalToAdelicGL₄ scA aI)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Fn
variable {E : Type} [Field E] [NumberField E] {ι κ ι₁ ι₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
abbrev rf (E ι : Type) [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] : GL ι E →* GL ι (FiniteAdeles₄ E) :=
  GeneralLinearGroup.map (algebraMap E (FiniteAdeles₄ E))
def CentraliserCocompact (g : GL ι E) : Prop := ∃ C : Set (GL ι (FiniteAdeles₄ E)), IsCompact C ∧
  ∀ k, Commute k (rf E ι g) → ∃ l c, Commute l g ∧ c ∈ C ∧ k = rf E ι l * c
theorem CentraliserCocompact.map (φ : GL ι E ≃* GL κ E) (ψ : GL ι (FiniteAdeles₄ E) ≃* GL κ (FiniteAdeles₄ E)) (hψ : Continuous ψ)
    (h : ∀ x, ψ (rf E ι x) = rf E κ (φ x)) {g : GL ι E} (H : CentraliserCocompact g) : CentraliserCocompact (φ g) := by
  obtain ⟨C, hC, hcc⟩ := H
  refine ⟨ψ '' C, hC.image hψ, fun k hk => ?_⟩
  have h1 : Commute (ψ.symm k) (rf E ι g) := by
    have := hk.map ψ.symm
    rwa [← h, MulEquiv.symm_apply_apply] at this
  obtain ⟨l, c, hl, hc, e⟩ := hcc _ h1
  refine ⟨φ l, ψ c, hl.map φ, ⟨c, hc, rfl⟩, ?_⟩
  rw [← h, ← map_mul, ← e, MulEquiv.apply_symm_apply]
instance nontrivial_finiteAdele : Nontrivial (FiniteAdeles₄ E) := by
  obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl E) := inferInstance
  exact (AutomorphicRepresentationsGL.ev v).domain_nontrivial
theorem rationalToFiniteAdelic_injective : Function.Injective (rf E ι) := fun a b e => Units.ext (by
  ext i j
  exact (algebraMap E (FiniteAdeles₄ E)).injective (congrArg (fun u : GL ι (FiniteAdeles₄ E) => u.val i j) e))
theorem cc_irr {n : ℕ} (s : SimpleTraceFormula.Soft E n) (hn : 0 < n) {g : GL (Fin n) E} (hg : Irreducible g.val.charpoly) : CentraliserCocompact g := by
  have := s.lgA
  obtain ⟨D, ⟨Q, hQ, hDQ⟩, fd⟩ := SimpleTraceFormula.EllipticCentraliserCocompact.fd4 s hn (c := 1) one_pos hg
  have : BorelSpace (GA E (Fin n)) := ⟨rfl⟩
  have cov := (fd Measure.count).ae_covers
  have P : Continuous fun z : ElementCentralizer (rationalToAdelicGL₄ E (Fin n) g) => z.1.2 := continuous_snd.comp continuous_subtype_val
  refine ⟨(fun z : ElementCentralizer (rationalToAdelicGL₄ E (Fin n) g) => z.1.2) '' Q, hQ.image P, fun k hk => ?_⟩
  have hx : ((1, k) : GA E (Fin n)) ∈ ElementCentralizer (rationalToAdelicGL₄ E (Fin n) g) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Prod.ext (by simp) hk
  have all : ∀ x : ElementCentralizer (rationalToAdelicGL₄ E (Fin n) g), ∃ γ : (Gam E n 1).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) g)), γ • x ∈ D := by
    have := ae_iff.1 cov
    have e := Measure.count_eq_zero_iff.1 this
    intro x
    by_contra c
    exact (Set.eq_empty_iff_forall_notMem.1 e x) c
  obtain ⟨γ, hγ⟩ := all ⟨_, hx⟩
  obtain ⟨⟨l, m⟩, hlm, -⟩ := (s.mem hn 1 one_pos γ.1.1).1 γ.2
  have hlm' : γ.1.1 = rationalToAdelicGL₄ E _ l * scA (aI 1 : AutomorphicRepresentationsGL.IdeleGroup₃ E) ^ m := hlm
  have e2 : γ.1.1.2 = rf E (Fin n) l := by
    have h1 : (scA (aI 1 : AutomorphicRepresentationsGL.IdeleGroup₃ E) : GA E (Fin n)).2 = 1 := by
      simp [scA, aI]
    have h2 : ((scA (aI 1 : AutomorphicRepresentationsGL.IdeleGroup₃ E) : GA E (Fin n)) ^ m).2 = 1 := by
      have := map_zpow (MonoidHom.snd ((AutomorphicRepresentationsGL.RP E → GL (Fin n) ℝ) × (AutomorphicRepresentationsGL.CP E → GL (Fin n) ℂ)) (GL (Fin n) (FiniteAdeles₄ E)))
        (scA (aI 1 : AutomorphicRepresentationsGL.IdeleGroup₃ E)) m
      simp only [MonoidHom.coe_snd, h1, _root_.one_zpow] at this
      exact this
    rw [hlm', Prod.snd_mul, h2, mul_one]; rfl
  have hc : Commute (rf E (Fin n) l) (rf E (Fin n) g) := by
    have := congrArg Prod.snd (Subgroup.mem_centralizer_singleton_iff.1 γ.1.2)
    rw [Prod.snd_mul, Prod.snd_mul, e2] at this
    exact this
  have inj : Function.Injective (rf E (Fin n)) := rationalToFiniteAdelic_injective
  let z : ElementCentralizer (rationalToAdelicGL₄ E (Fin n) g) := γ • ⟨_, hx⟩
  have ec : z.1.2 = rf E (Fin n) l * k := by
    have : z.1 = γ.1.1 * (1, k) := rfl
    rw [this, Prod.snd_mul, e2]
  refine ⟨l⁻¹, z.1.2, ?_, ⟨z, hDQ hγ, rfl⟩, ?_⟩
  · exact (show Commute l g from inj (by simpa [Commute, SemiconjBy] using hc)).inv_left
  · rw [ec, map_inv, inv_mul_cancel_left]
end UnitaryBaseChange.Fn
end
end
section
open scoped NumberField Topology Classical Matrix
open Matrix Polynomial MeasureTheory
open AutomorphicRepresentationsGL (GA FiniteAdeles₄ rationalToAdelicGL₄ scA aI)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Fn
variable {E : Type} [Field E] [NumberField E] {ι κ ι₁ ι₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
section blk
variable {R S : Type} [CommRing R] [CommRing S]
def blk (x : GL ι₁ R) (y : GL ι₂ R) : GL (ι₁ ⊕ ι₂) R :=
  ⟨fromBlocks x.val 0 0 y.val, fromBlocks (x⁻¹).val 0 0 (y⁻¹).val,
    by rw [fromBlocks_multiply]; simp [fromBlocks_one], by rw [fromBlocks_multiply]; simp [fromBlocks_one]⟩
theorem blk_mul (x x' : GL ι₁ R) (y y' : GL ι₂ R) : blk x y * blk x' y' = blk (x * x') (y * y') :=
  Units.ext (by show fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _; rw [fromBlocks_multiply]; simp)
theorem map_blk (f : R →+* S) (x : GL ι₁ R) (y : GL ι₂ R) :
    GeneralLinearGroup.map f (blk x y) = blk (GeneralLinearGroup.map f x) (GeneralLinearGroup.map f y) :=
  Units.ext (by
    show (fromBlocks x.val 0 0 y.val).map f = fromBlocks _ _ _ _
    rw [fromBlocks_map]; simp)
theorem charpoly_blk [Nontrivial R] (x : GL ι₁ R) (y : GL ι₂ R) :
    (blk x y).val.charpoly = x.val.charpoly * y.val.charpoly := by
  show (fromBlocks x.val 0 0 y.val).charpoly = _
  exact charpoly_fromBlocks_zero₁₂ _ _ _
end blk
section ae
variable {A : Type} [CommRing A] [Algebra E A]
theorem ae_semi {G₁ : Matrix ι₁ ι₁ A} {G₂ : Matrix ι₂ ι₂ A} {W : Matrix ι₁ ι₂ A} (h : G₁ * W = W * G₂) (f : E[X]) :
    aeval G₁ f * W = W * aeval G₂ f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n a =>
    have hp : G₁ ^ n * W = W * G₂ ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc]
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.smul_mul, hp, Matrix.mul_smul]
theorem zero_cop {p₁ p₂ : E[X]} (hc : IsCoprime p₁ p₂) {G₁ : Matrix ι₁ ι₁ A} {G₂ : Matrix ι₂ ι₂ A} {W : Matrix ι₁ ι₂ A}
    (h : G₁ * W = W * G₂) (h₁ : aeval G₁ p₁ = 0) (h₂ : aeval G₂ p₂ = 0) : W = 0 := by
  obtain ⟨u, v, e⟩ := hc
  calc W = aeval G₁ (u * p₁ + v * p₂) * W := by rw [e]; simp
    _ = aeval G₁ (v * p₂) * W := by simp [h₁]
    _ = W * aeval G₂ (v * p₂) := ae_semi h _
    _ = 0 := by simp [h₂]
theorem aeval_map_charpoly_eq_zero (g : Matrix ι ι E) : aeval (g.map (algebraMap E A)) g.charpoly = 0 := by
  have := aeval_algHom_apply ((Algebra.ofId E A).mapMatrix (m := ι)) g g.charpoly
  rw [aeval_self_charpoly, map_zero] at this
  exact this
end ae
theorem split_key {g₁ : GL ι₁ E} {g₂ : GL ι₂ E} (cop : IsCoprime g₁.val.charpoly g₂.val.charpoly)
    {k : GL (ι₁ ⊕ ι₂) (FiniteAdeles₄ E)} (hk : Commute k (blk (rf E ι₁ g₁) (rf E ι₂ g₂))) :
    ∃ a d, k.val = fromBlocks a 0 0 d ∧ a * (rf E ι₁ g₁).val = (rf E ι₁ g₁).val * a ∧
      d * (rf E ι₂ g₂).val = (rf E ι₂ g₂).val * d := by
  have h := congrArg Units.val hk.eq
  rw [Units.val_mul, Units.val_mul] at h
  obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, k.val = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks k.val).symm⟩
  rw [e] at h
  change fromBlocks a b c d * fromBlocks _ 0 0 _ = fromBlocks _ 0 0 _ * fromBlocks a b c d at h
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have z1 := aeval_map_charpoly_eq_zero (A := FiniteAdeles₄ E) g₁.val
  have z2 := aeval_map_charpoly_eq_zero (A := FiniteAdeles₄ E) g₂.val
  have hb : b = 0 := zero_cop cop h2.symm z1 z2
  have hc : c = 0 := zero_cop cop.symm h3.symm z2 z1
  exact ⟨a, d, by rw [e, hb, hc], h1, h4⟩
theorem split {g₁ : GL ι₁ E} {g₂ : GL ι₂ E} (cop : IsCoprime g₁.val.charpoly g₂.val.charpoly)
    {k : GL (ι₁ ⊕ ι₂) (FiniteAdeles₄ E)} (hk : Commute k (blk (rf E ι₁ g₁) (rf E ι₂ g₂))) :
    ∃ x y, k = blk x y ∧ Commute x (rf E ι₁ g₁) ∧ Commute y (rf E ι₂ g₂) := by
  obtain ⟨a, d, e, h1, h2⟩ := split_key cop hk
  obtain ⟨a', d', e', -, -⟩ := split_key cop hk.inv_left
  have m1 := k.mul_inv
  have m2 := k.inv_mul
  rw [e, e', fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at m1
  rw [e, e', fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at m2
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at m1 m2
  refine ⟨⟨a, a', m1.1, m2.1⟩, ⟨d, d', m1.2.2.2, m2.2.2.2⟩, Units.ext e, Units.ext h1, Units.ext h2⟩
theorem blk_cont : Continuous fun p : GL ι₁ (FiniteAdeles₄ E) × GL ι₂ (FiniteAdeles₄ E) => blk p.1 p.2 :=
  Units.continuous_iff.2 ⟨Continuous.matrix_fromBlocks (Units.continuous_val.comp continuous_fst) continuous_const
      continuous_const (Units.continuous_val.comp continuous_snd),
    Continuous.matrix_fromBlocks (Units.continuous_coe_inv.comp continuous_fst) continuous_const
      continuous_const (Units.continuous_coe_inv.comp continuous_snd)⟩
theorem cc_sum {g₁ : GL ι₁ E} {g₂ : GL ι₂ E} (H₁ : CentraliserCocompact g₁) (H₂ : CentraliserCocompact g₂)
    (cop : IsCoprime g₁.val.charpoly g₂.val.charpoly) : CentraliserCocompact (blk g₁ g₂) := by
  obtain ⟨C₁, hC₁, c₁⟩ := H₁
  obtain ⟨C₂, hC₂, c₂⟩ := H₂
  refine ⟨_, (hC₁.prod hC₂).image blk_cont, fun k hk => ?_⟩
  rw [rf, map_blk] at hk
  obtain ⟨x, y, rfl, hx, hy⟩ := split cop hk
  obtain ⟨l₁, d₁, hl₁, hd₁, rfl⟩ := c₁ x hx
  obtain ⟨l₂, d₂, hl₂, hd₂, rfl⟩ := c₂ y hy
  refine ⟨blk l₁ l₂, blk d₁ d₂, ?_, ⟨(d₁, d₂), ⟨hd₁, hd₂⟩, rfl⟩, ?_⟩
  · show _ = _
    rw [blk_mul, blk_mul, hl₁.eq, hl₂.eq]
  · rw [rf, map_blk, blk_mul]
def reG (e : ι ≃ κ) (R : Type) [CommRing R] : GL ι R ≃* GL κ R := Units.mapEquiv (reindexAlgEquiv R R e).toMulEquiv
theorem continuous_reindexGL (e : ι ≃ κ) : Continuous (reG e (FiniteAdeles₄ E)) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Continuous.matrix_submatrix Units.continuous_val _ _
  · exact Continuous.matrix_submatrix Units.continuous_coe_inv _ _
theorem cc_re (e : ι ≃ κ) {g : GL ι E} (H : CentraliserCocompact g) : CentraliserCocompact (reG e E g) :=
  H.map (reG e E) (reG e (FiniteAdeles₄ E)) (continuous_reindexGL e) fun x => Units.ext (by ext i j; rfl)
theorem cc_conj (h : GL ι E) {g : GL ι E} (H : CentraliserCocompact g) : CentraliserCocompact (h * g * h⁻¹) :=
  H.map (MulAut.conj h) (MulAut.conj (rf E ι h)) (by
    show Continuous fun x => rf E ι h * x * (rf E ι h)⁻¹
    fun_prop) fun x => by simp
theorem ex_gl {q : E[X]} (hm : q.Monic) (h0 : q.eval 0 ≠ 0) {d : ℕ} (hd : q.natDegree = d) :
    ∃ c : GL (Fin d) E, c.val.charpoly = q := by
  have hq := hm.ne_zero
  let pb := AdjoinRoot.powerBasis hq
  have hdim : pb.dim = d := by rw [← hd]; exact AdjoinRoot.powerBasis_dim hq
  let M := reindex (finCongr hdim) (finCongr hdim) (Algebra.leftMulMatrix pb.basis pb.gen)
  have hM : M.charpoly = q := by
    rw [charpoly_reindex, charpoly_leftMulMatrix]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hm hq
  have hdet : M.det ≠ 0 := by
    rw [det_eq_sign_charpoly_coeff, hM, coeff_zero_eq_eval_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
  exact ⟨GeneralLinearGroup.mkOfDetNeZero M hdet, hM⟩
theorem cc_all (s : ∀ n, SimpleTraceFormula.Soft E n) : ∀ (d : ℕ) (p : E[X]), p.Monic → p.Separable → p.eval 0 ≠ 0 → p.natDegree = d →
    0 < d → ∀ g : GL (Fin d) E, g.val.charpoly = p → CentraliserCocompact g := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hm hs h0 hd hpos g hg
  by_cases hi : Irreducible p
  · exact cc_irr (s d) hpos (hg ▸ hi)
  rw [hm.irreducible_iff_natDegree] at hi
  push Not at hi
  obtain ⟨f₁, f₂, m₁, m₂, e, n₁, n₂⟩ := hi (by rintro rfl; simp at hd; omega)
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, f₁.natDegree = d₁ := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂, f₂.natDegree = d₂ := ⟨_, rfl⟩
  have hdd : d = d₁ + d₂ := by rw [← hd, ← e, m₁.natDegree_mul m₂, hd₁, hd₂]
  subst hdd
  have p₁ : 0 < d₁ := by omega
  have p₂ : 0 < d₂ := by omega
  have z : f₁.eval 0 * f₂.eval 0 ≠ 0 := by rw [← eval_mul, e]; exact h0
  have s₁ : f₁.Separable := (e ▸ hs : (f₁ * f₂).Separable).of_mul_left
  have s₂ : f₂.Separable := (e ▸ hs : (f₁ * f₂).Separable).of_mul_right
  have cop : IsCoprime f₁ f₂ := (e ▸ hs : (f₁ * f₂).Separable).isCoprime
  obtain ⟨c₁, hc₁⟩ := ex_gl m₁ (left_ne_zero_of_mul z) hd₁
  obtain ⟨c₂, hc₂⟩ := ex_gl m₂ (right_ne_zero_of_mul z) hd₂
  have H₁ := ih d₁ (by omega) f₁ m₁ s₁ (left_ne_zero_of_mul z) hd₁ p₁ c₁ hc₁
  have H₂ := ih d₂ (by omega) f₂ m₂ s₂ (right_ne_zero_of_mul z) hd₂ p₂ c₂ hc₂
  have H := cc_re finSumFinEquiv (cc_sum H₁ H₂ (by rw [hc₁, hc₂]; exact cop))
  have hcp : (reG finSumFinEquiv E (blk c₁ c₂)).val.charpoly = p := by
    show (reindex _ _ _).charpoly = p
    rw [charpoly_reindex, charpoly_blk, hc₁, hc₂, e]
  obtain ⟨h, rfl⟩ := isConj_iff.1 (SimpleTraceFormula.EllipticCentraliserCocompact.isConj' hpos (g := reG finSumFinEquiv E (blk c₁ c₂)) (g' := g)
    (hcp ▸ hs) (hg.trans hcp.symm))
  exact cc_conj h H
end UnitaryBaseChange.Fn
end
end
section
open scoped NumberField Topology Classical Matrix
open Matrix Polynomial NumberField
open AutomorphicRepresentationsGL (FiniteAdeles₄ IntegralFiniteAdeles₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Fn
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem dvd_of_roots {p d : E[X]} (hm : p.Monic) (hs : p.Separable) (h : ∀ z ∈ p.rootSet p.SplittingField, aeval z d = 0) :
    p ∣ d := by
  by_cases hd : d = 0
  · simp [hd]
  set K := p.SplittingField
  have sp : (p.map (algebraMap E K)).Splits := SplittingField.splits p
  have hd' : d.map (algebraMap E K) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap E K).injective).2 hd
  rw [← Polynomial.map_dvd_map' (algebraMap E K), sp.eq_prod_roots_of_monic (hm.map _),
    Multiset.prod_X_sub_C_dvd_iff_le_roots hd', Multiset.le_iff_subset (nodup_roots (hs.map))]
  intro z hz
  have hp0 : p.map (algebraMap E K) ≠ 0 := (hm.map _).ne_zero
  have : z ∈ p.rootSet K := by
    rw [rootSet, Finset.mem_coe, Multiset.mem_toFinset, aroots]; exact hz
  have e := h z this
  rw [mem_roots hd', IsRoot, eval_map_algebraMap]
  exact e
def GLIntegralAdeles (E : Type) [Field E] [NumberField E] (n : ℕ) : Subgroup (GL (Fin n) (FiniteAdeles₄ E)) where
  carrier := {x | (∀ i j, x.val i j ∈ IntegralFiniteAdeles₃ E) ∧ ∀ i j, (x⁻¹).val i j ∈ IntegralFiniteAdeles₃ E}
  one_mem' := by
    have : ∀ i j, (1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ E)) i j ∈ IntegralFiniteAdeles₃ E := fun i j => by
      rcases eq_or_ne i j with rfl | h
      · rw [one_apply_eq]; exact one_mem _
      · rw [one_apply_ne h]; exact zero_mem _
    exact ⟨this, by simpa using this⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (ha.1 i k) (hb.1 k j)
    · rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (hb.2 i k) (ha.2 k j)
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩
theorem isOpen_glIntegralAdeles : IsOpen (GLIntegralAdeles E n : Set (GL (Fin n) (FiniteAdeles₄ E))) := by
  have h : ∀ i j, IsOpen {M : Matrix (Fin n) (Fin n) (FiniteAdeles₄ E) | M i j ∈ IntegralFiniteAdeles₃ E} := fun i j =>
    AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage ((continuous_apply j).comp (continuous_apply i))
  have hM : IsOpen {M : Matrix (Fin n) (Fin n) (FiniteAdeles₄ E) | ∀ i j, M i j ∈ IntegralFiniteAdeles₃ E} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => h i j
  exact (hM.preimage Units.continuous_val).inter (hM.preimage Units.continuous_coe_inv)
theorem int_of_mem {l : GL (Fin n) E} (h : rf E (Fin n) l ∈ GLIntegralAdeles E n) : IsIntegral ℤ l.val := by
  have h1 : ∀ i j, l.val i j ∈ (algebraMap (𝓞 E) E).range := fun i j => by
    obtain ⟨a, ha⟩ := LocalHarmonicAnalysis.Red.int_of (x := l.val i j) fun v => h.1 i j v
    exact ⟨a, ha⟩
  choose c hc using h1
  have e : l.val = (Matrix.of c).map (algebraMap (𝓞 E) E) := by ext i j; exact (hc i j).symm
  rw [e]
  have : IsIntegral ℤ (Matrix.of c) := IsIntegral.of_finite ℤ _
  exact this.map (RingHom.mapMatrix (algebraMap (𝓞 E) E)).toIntAlgHom
theorem fg_of_inj {A B : Type} [Group A] [CommGroup B] [Group.FG B] (f : A →* B) (hf : Function.Injective f) : Group.FG A := by
  have := (Group.fg_iff_subgroup_fg _).2 (fg_sub f.range)
  exact Group.fg_of_surjective (f := (MonoidHom.ofInjective hf).symm.toMonoidHom) (MonoidHom.ofInjective hf).symm.surjective
theorem charpoly_eq_minpoly_of_natDegree {M : Matrix (Fin n) (Fin n) E} (hd : (minpoly E M).natDegree = n) : M.charpoly = minpoly E M :=
  eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral M)) (charpoly_monic M)
    (minpoly_dvd_charpoly M) (by rw [charpoly_natDegree_eq_dim, hd]; simp)
theorem fg_O (hn : 0 < n) (g : GL (Fin n) E) (hs : (minpoly E g.val).Separable) (hd : (minpoly E g.val).natDegree = n) :
    Group.FG ↥((GLIntegralAdeles E n).comap (rf E (Fin n)) ⊓ Subgroup.centralizer {g}) := by
  set p := minpoly E g.val with hp
  have hm : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral g.val)
  have hcp : g.val.charpoly = p := charpoly_eq_minpoly_of_natDegree hd
  let I : Ideal E[X] := Ideal.span {p}
  have hI : ∀ {S : Type} [Ring S] [Algebra E S] (z : S), aeval z p = 0 → ∀ a ∈ I, aeval z a = 0 := fun z hz a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hz]
  let ρ : (E[X] ⧸ I) →ₐ[E] Matrix (Fin n) (Fin n) E := Ideal.Quotient.liftₐ I (aeval g.val) (hI _ (minpoly.aeval E g.val))
  let K := p.SplittingField
  have : NumberField K := NumberField.of_module_finite E K
  have hz : ∀ z : p.rootSet K, aeval z.1 p = 0 := fun z => (mem_rootSet.1 z.2).2
  let ev : ∀ z : p.rootSet K, (E[X] ⧸ I) →ₐ[E] K := fun z => Ideal.Quotient.liftₐ I (aeval z.1) (hI _ (hz z))
  have hρ : Function.Injective ρ := fun a b e => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective b
    have e' : aeval g.val f = aeval g.val f' := e
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (minpoly.dvd E g.val ?_))
    rw [map_sub, e', sub_self]
  have hev : ∀ a b, (∀ z, ev z a = ev z b) → a = b := fun a b e => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (dvd_of_roots hm (hp ▸ hs) fun z hz' => ?_))
    have e' : aeval z f = aeval z f' := e ⟨z, hz'⟩
    rw [map_sub, e', sub_self]
  let ρu : (E[X] ⧸ I)ˣ →* GL (Fin n) E := Units.map (ρ : (E[X] ⧸ I) →* Matrix (Fin n) (Fin n) E)
  let Φ : (E[X] ⧸ I)ˣ →* (p.rootSet K → Kˣ) := MonoidHom.pi fun z => Units.map (ev z : (E[X] ⧸ I) →* K)
  have hΦ : Function.Injective Φ := fun a b e => Units.ext (hev _ _ fun z =>
    congrArg Units.val (congrFun e z))
  set O := (GLIntegralAdeles E n).comap (rf E (Fin n)) ⊓ Subgroup.centralizer {g} with hO
  let O₂ : Subgroup (E[X] ⧸ I)ˣ := O.comap ρu
  have hint : ∀ r ∈ O₂, IsIntegral ℤ (r : E[X] ⧸ I) := fun r hr =>
    (isIntegral_algHom_iff ρ.toRingHom.toIntAlgHom hρ).1 (int_of_mem hr.1)
  have hsur1 : ∀ l ∈ Subgroup.centralizer {g}, ∃ a, ρ a = l.val := fun l hl => by
    have h1 := (SimpleTraceFormula.EllipticCentraliserCocompact.mem_adj hn (hcp ▸ hs) l).1 (Subgroup.mem_centralizer_singleton_iff.1 hl)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨f, hf⟩ := h1
    exact ⟨Ideal.Quotient.mk I f, hf⟩
  have hsur : ∀ l ∈ O, ∃ r ∈ O₂, ρu r = l := fun l hl => by
    obtain ⟨a, ha⟩ := hsur1 l hl.2
    obtain ⟨b, hb⟩ := hsur1 l⁻¹ (inv_mem hl.2)
    have e1 : a * b = 1 := hρ (by rw [map_mul, ha, hb, map_one]; simp)
    have e2 : b * a = 1 := hρ (by rw [map_mul, ha, hb, map_one]; simp)
    have e3 : ρu ⟨a, b, e1, e2⟩ = l := Units.ext ha
    exact ⟨⟨a, b, e1, e2⟩, by show ρu _ ∈ O; rw [e3]; exact hl, e3⟩
  let P : ∀ z : p.rootSet K, Subgroup Kˣ := fun _ => (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).range
  have hP : ∀ z, (P z).FG := fun z => by
    have : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
    exact (Group.fg_iff_subgroup_fg _).1 inferInstance
  have hW := Subgroup.FG.pi hP
  have : Group.FG ↥(Subgroup.pi Set.univ P) := (Group.fg_iff_subgroup_fg _).2 hW
  have hmem : ∀ r ∈ O₂, Φ r ∈ Subgroup.pi Set.univ P := fun r hr z _ => by
    have i1 : IsIntegral ℤ (ev z r) := (hint r hr).map (ev z).toRingHom.toIntAlgHom
    have i2 : IsIntegral ℤ (ev z (r⁻¹).val) := (hint _ (inv_mem hr)).map (ev z).toRingHom.toIntAlgHom
    have e : IsIntegralClosure.mk' (𝓞 K) _ i1 * IsIntegralClosure.mk' (𝓞 K) _ i2 = 1 := by
      refine RingOfIntegers.coe_injective ?_
      show algebraMap (𝓞 K) K (_ * _) = algebraMap (𝓞 K) K 1
      rw [map_mul, IsIntegralClosure.algebraMap_mk', IsIntegralClosure.algebraMap_mk', ← map_mul, Units.mul_inv, map_one, map_one]
    refine ⟨Units.mkOfMulEqOne _ _ e, Units.ext ?_⟩
    exact IsIntegralClosure.algebraMap_mk' (𝓞 K) _ i1
  let f₂ : O₂ →* ↥(Subgroup.pi Set.univ P) := MonoidHom.mk' (fun r => ⟨Φ r, hmem r r.2⟩) fun a b => Subtype.ext (map_mul Φ _ _)
  have h₂ : Group.FG O₂ := fg_of_inj f₂ fun a b e => Subtype.ext (hΦ (congrArg Subtype.val e))
  let f₃ : O₂ →* O := MonoidHom.mk' (fun r => ⟨ρu r, r.2⟩) fun a b => Subtype.ext (map_mul ρu _ _)
  exact Group.fg_of_surjective (f := f₃) fun l => by
    obtain ⟨r, hr, e⟩ := hsur l l.2
    exact ⟨⟨r, hr⟩, Subtype.ext e⟩
end UnitaryBaseChange.Fn
end
end
