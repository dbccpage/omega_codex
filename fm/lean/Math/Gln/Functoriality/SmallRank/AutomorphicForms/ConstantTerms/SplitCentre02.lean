import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.LocalHeckeRelation
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {β : Blocks n}
variable (F S0) in
def eR (t : ℝ) : (RR F S0)ˣ := ⟨(fun _ => Real.exp t, 1), (fun _ => Real.exp (-t), 1),
  Prod.ext (funext fun _ => by simp [← Real.exp_add]) (mul_one _),
  Prod.ext (funext fun _ => by simp [← Real.exp_add]) (mul_one _)⟩
theorem semilocalExp_add (s t : ℝ) : eR F S0 (s + t) = eR F S0 s * eR F S0 t :=
  Units.ext (Prod.ext (funext fun _ => Real.exp_add s t) (mul_one _).symm)
theorem semilocalExp_zero : eR F S0 0 = 1 := Units.ext (Prod.ext (funext fun _ => Real.exp_zero) rfl)
theorem continuous_semilocalExp : Continuous (eR F S0) := Units.continuous_iff.2
  ⟨by show Continuous fun t : ℝ => ((fun _ => Real.exp t, 1) : RR F S0); fun_prop,
   by show Continuous fun t : ℝ => ((fun _ => Real.exp (-t), 1) : RR F S0); fun_prop⟩
def sL (β : Blocks n) (t : Fin β.r → ℝ) : ∀ i, GL (β.B i) (RR F S0) :=
  fun i => GeneralLinearGroup.scalar _ (eR F S0 (t i))
theorem sL_add (s t : Fin β.r → ℝ) : (sL β (s + t) : ∀ i, GL (β.B i) (RR F S0)) = sL β s * sL β t :=
  funext fun i => by simp [sL, semilocalExp_add]
theorem sL_zero : (sL β 0 : ∀ i, GL (β.B i) (RR F S0)) = 1 := funext fun i => by simp [sL, semilocalExp_zero]
variable (F S0) in
def SplitCentreEmbedding (β : Blocks n) : Multiplicative (Fin β.r → ℝ) →* AdelicGL F S0 (Fin n) where
  toFun t := (β.levi (sL β t.toAdd), 1)
  map_one' := by simp [sL_zero]
  map_mul' s t := by simp [sL_add]
theorem continuous_splitCentre₂ : Continuous fun z => SplitCentreEmbedding F S0 β (.ofAdd z) := by
  have : (fun z => SplitCentreEmbedding F S0 β (.ofAdd z)) = fun z => (dg fun a => eR F S0 (z (β.blk a)), 1) :=
    funext fun z => Prod.ext (levi_scalar _) rfl
  rw [this]
  exact (continuous_diagonalGL₂.comp (continuous_pi fun a => continuous_semilocalExp.comp (continuous_apply _))).prodMk
    continuous_const
theorem splitCentre_mul_comm_finite (t) (h : FiniteAdelicGL₅ F S0 n) : SplitCentreEmbedding F S0 β t * (1, h) = (1, h) * SplitCentreEmbedding F S0 β t :=
  Prod.ext (by simp) (by simp [SplitCentreEmbedding])
theorem hasAdelicLeviComponent_conj_splitCentre (t) (y : L1 F S0 β) (p) (h : InQA β y p) :
    InQA β y (SplitCentreEmbedding F S0 β t * p * (SplitCentreEmbedding F S0 β t)⁻¹) := by
  refine ⟨?_, by simpa [SplitCentreEmbedding] using h.2⟩
  have := ((Blocks.hasLeviComponent_levi (sL β t.toAdd)).mul h.1).mul (Blocks.hasLeviComponent_levi (sL β t.toAdd)).inv
  convert this using 1
  · funext i
    simp only [Pi.mul_apply, Pi.inv_apply, sL]
    rw [GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]
  · rfl
section lift
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
def tl (l : GL ι (Af F S0)) : ℝ :=
  Real.log (finiteAdelicAbs F S0 l.val.det) / (Fintype.card (InfinitePlace F) * Fintype.card ι)
theorem dn_pos : (0 : ℝ) < Fintype.card (InfinitePlace F) * Fintype.card ι := by
  have := Fintype.card_pos (α := InfinitePlace F)
  have := Fintype.card_pos (α := ι)
  positivity
theorem abDet_sc (t : ℝ) (l : GL ι (Af F S0)) : abDet (GeneralLinearGroup.scalar ι (eR F S0 t), l) =
    Real.exp (Fintype.card (InfinitePlace F) * Fintype.card ι * t + Real.log (finiteAdelicAbs F S0 l.val.det)) := by
  rw [Real.exp_add, Real.exp_log (finiteAdelicAbs_pos (gl_det_isUnit l)), abDet]
  congr 1
  simp [semilocalAbs, eR, ← Real.exp_nat_mul, mul_assoc]
theorem exists_lift (l : GL ι (Af F S0)) : ∃ g, IsNormOneLift l g :=
  ⟨⟨(GeneralLinearGroup.scalar ι (eR F S0 (-tl l)), l), mem_normOneAdelicGL_iff.2 (by
    rw [abDet_sc, tl, mul_neg, mul_div_cancel₀ _ dn_pos.ne', neg_add_cancel, Real.exp_zero])⟩,
    rfl, Real.exp (-tl l), Real.exp_pos _, rfl⟩
theorem lift_eq {l : GL ι (Af F S0)} {g} (h : IsNormOneLift l g) :
    g.1.1 = GeneralLinearGroup.scalar ι (eR F S0 (-tl l)) := by
  obtain ⟨h1, t, ht, h2⟩ := h
  have e : g.1.1 = GeneralLinearGroup.scalar ι (eR F S0 (Real.log t)) := Units.ext (by
    rw [h2]; simp [eR, Real.exp_log ht])
  have h3 := mem_normOneAdelicGL_iff.1 g.2
  rw [show g.1 = (_, l) from Prod.ext e h1, abDet_sc, Real.exp_eq_one_iff] at h3
  rw [e, tl, ← neg_div, ← eq_neg_of_add_eq_zero_left h3, mul_div_cancel_left₀ _ dn_pos.ne']
end lift
instance blkNe (i : Fin β.r) : Nonempty (β.B i) := let ⟨a, h⟩ := β.surj i; ⟨⟨a, h⟩⟩
theorem exists_normOneLevi_lift (l : ∀ i, GL (β.B i) (Af F S0)) : ∃ y : L1 F S0 β, ∀ i, IsNormOneLift (l i) (y i) :=
  ⟨fun i => (exists_lift (l i)).choose, fun i => (exists_lift (l i)).choose_spec⟩
theorem keyQ {l : ∀ i, GL (β.B i) (Af F S0)} {p} (h : β.HasLeviComponent l p) {y : L1 F S0 β}
    (hy : ∀ i, IsNormOneLift (l i) (y i)) :
    ∃ p', InQA β y p' ∧ (1, p) = p' * SplitCentreEmbedding F S0 β (.ofAdd fun i => tl (l i)) := by
  refine ⟨(β.levi (sL β (-fun i => tl (l i))), p), ⟨?_, ?_⟩, Prod.ext ?_ (by simp [SplitCentreEmbedding])⟩
  · convert Blocks.hasLeviComponent_levi (sL β (-fun i => tl (l i))) using 1
    exact funext fun i => lift_eq (hy i)
  · convert h using 1
    exact funext fun i => (hy i).1
  · show 1 = β.levi _ * β.levi (sL β fun i => tl (l i))
    rw [← map_mul, ← sL_add, neg_add_cancel, sL_zero, map_one]
theorem lift_central {l : ∀ i, GL (β.B i) (Af F S0)} (hl : ∀ i g, g * l i = l i * g) {y : L1 F S0 β}
    (hy : ∀ i, IsNormOneLift (l i) (y i)) : y ∈ Subgroup.center (L1 F S0 β) :=
  Subgroup.mem_center_iff.2 fun g => funext fun i => Subtype.ext (Prod.ext (by
    show (g i).1.1 * (y i).1.1 = (y i).1.1 * (g i).1.1
    rw [lift_eq (hy i), GeneralLinearGroup.scalar_commute]) (by
    show (g i).1.2 * (y i).1.2 = (y i).1.2 * (g i).1.2
    rw [(hy i).1, hl]))
theorem mul_placeEmbedding_comm_of_central {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {v : Pf F S0}
    {z : GL ι (Fv F v.1)} (hz : ∀ g, g * z = z * g) (h) : h * localToFiniteAdelicGL₂ v z = localToFiniteAdelicGL₂ v z * h :=
  finiteAdelicGL_ext fun v' => by
    by_cases hv : v' = v
    · subst hv; simp [(finitePlaceEmbeddingGL_spec _ z).1, hz]
    · simp [(finitePlaceEmbeddingGL_spec v z).2 v' hv]
theorem z_act (B : URep (L1 F S0 β))
    (schur : ∀ y ∈ Subgroup.center (L1 F S0 β), ∃ c : ℂ, ∀ x, B.ρ y x = c • x) (v : Pf F S0) (i) (k : ℕ) :
    ∃ (c : ℂ) (y : L1 F S0 β) (p : AdelicGL F S0 (Fin n)), c ≠ 0 ∧ (∀ x, B.ρ y x = c • x) ∧ InQA β y p ∧
      (1, localToFiniteAdelicGL₂ v (zBlk β v.1 i ^ k)) = p * SplitCentreEmbedding F S0 β (.ofAdd (Pi.single i
        (-(k * (Real.log (qv v.1) / Fintype.card (InfinitePlace F)))))) := by
  obtain ⟨y, hy⟩ := exists_normOneLevi_lift fun j => localToFiniteAdelicGL₂ v ((zB β v.1 i ^ k) j)
  have h1 : β.HasLeviComponent (zB β v.1 i ^ k) (zBlk β v.1 i ^ k) := by
    rw [← levi_blockScalar, ← map_pow]; exact Blocks.hasLeviComponent_levi _
  obtain ⟨p, hp, e⟩ := keyQ (inQ_localEmbedding h1) hy
  obtain ⟨c, hc⟩ := schur y (lift_central (fun j => mul_placeEmbedding_comm_of_central fun g => by
    rw [Pi.pow_apply, zB, ← map_pow, GeneralLinearGroup.scalar_commute]) hy)
  refine ⟨c, y, p, fun h0 => ?_, hc, hp, e.trans ?_⟩
  · have := B.nontriv
    obtain ⟨x, hx⟩ := exists_ne (0 : B.E)
    exact hx ((B.ρ y).injective (by rw [hc, h0, zero_smul, map_zero]))
  · congr 3
    funext j
    rw [tl, finiteAdelicAbs_embAt (finitePlaceEmbeddingGL_spec v _), Pi.pow_apply, zB]
    by_cases h : j = i
    · subst h
      have := (dn_pos (F := F) (ι := β.B j)).ne'
      have h2 := left_ne_zero_of_mul this
      have h3 := right_ne_zero_of_mul this
      simp [norm_unif]
      field_simp
    · simp [h]
theorem iwasawa_decomposition_two_places₂ (β : Blocks n) {v v' : Pf F S0} (hv : v ≠ v') (g : AdelicGL F S0 (Fin n)) :
    ∃ y p t g₀, (GeneralLinearGroup.map (finiteAdeleEval v) g₀.2 = 1 ∧ GeneralLinearGroup.map (finiteAdeleEval v') g₀.2 = 1) ∧
      ∃ k ∈ IntegralGLSubgroup v.1 (Fin n), ∃ k' ∈ IntegralGLSubgroup v'.1 (Fin n), InQA β y p ∧
        g = p * SplitCentreEmbedding F S0 β t * g₀ * (1, localToFiniteAdelicGL₂ v k * localToFiniteAdelicGL₂ v' k') := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_GL (GeneralLinearGroup.map (finiteAdeleEval v) g.2)
  obtain ⟨u', μ', k', hk', hu', e'⟩ := iwasawa_GL (GeneralLinearGroup.map (finiteAdeleEval v') g.2)
  obtain ⟨l, hl⟩ := borel_exists_leviComponent_unitriangular_mul_diag (β := β) hu fun i => unif v.1 ^ μ i
  obtain ⟨l', hl'⟩ := borel_exists_leviComponent_unitriangular_mul_diag (β := β) hu' fun i => unif v'.1 ^ μ' i
  have h := (inQ_localEmbedding hl).mul (inQ_localEmbedding hl')
  obtain ⟨y, hy⟩ := exists_normOneLevi_lift ((fun i => localToFiniteAdelicGL₂ v (l i)) * fun i => localToFiniteAdelicGL₂ v' (l' i))
  obtain ⟨p, hp, e2⟩ := keyQ h hy
  generalize Multiplicative.ofAdd _ = t at e2
  refine ⟨y, p, t, (p * SplitCentreEmbedding F S0 β t)⁻¹ * g * (1, localToFiniteAdelicGL₂ v k * localToFiniteAdelicGL₂ v' k')⁻¹, ?_, k, hk, k', hk', hp,
    by simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left, _root_.mul_inv_rev]⟩
  rw [← e2]
  simp [e, e', (finitePlaceEmbeddingGL_spec _ _).1, (finitePlaceEmbeddingGL_spec v _).2 v' hv.symm, (finitePlaceEmbeddingGL_spec v' _).2 v hv, tμ, mul_assoc]
end SymplecticTransfer.HeckeIntegralRelation
