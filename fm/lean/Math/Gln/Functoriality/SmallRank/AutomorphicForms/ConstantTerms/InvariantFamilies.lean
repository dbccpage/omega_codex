import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.A
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField WhittakerFunctionals EisensteinContinuation.K NumberField
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU continuous_dU)
open LocalHarmonicAnalysis.CuspFormDecay (Ker diff cv wc wc_lt_wc_iff conj_unif' comb)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ} {l : Lev n}
open ConstantTermBlocks
abbrev rat {ι : Type} [Fintype ι] [DecidableEq ι] : GL ι K →* GL ι (AdeleRingProduct K) := GeneralLinearGroup.map (φK K)
structure IsFam (S : Finset (Pl K)) (P : Submodule ℂ (GLFiniteAdeles K n → ℂ)) (β : Blocks n)
    (Φ : (GLFiniteAdeles K n → ℂ) → GL (Fin n) (AdeleRingProduct K) → ℂ) : Prop where
  add : ∀ ξ ∈ P, ∀ ξ' ∈ P, Φ (ξ + ξ') = Φ ξ + Φ ξ'
  smul : ∀ (c : ℂ), ∀ ξ ∈ P, Φ (c • ξ) = c • Φ ξ
  sm : ∀ ξ ∈ P, Sm (Φ ξ)
  V : ∀ ξ ∈ P, ∀ u, β.HasLeviComponent (fun _ => 1) u → ∀ g, Φ ξ (u * g) = Φ ξ g
  Q : ∀ ξ ∈ P, ∀ γ t g, β.HasLeviComponent t γ → Φ ξ (rat γ * g) = Φ ξ g
  eqv : ∀ ξ ∈ P, ∀ h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n, Φ (rt h ξ) = rt (jG (1, h)) (Φ ξ)
variable {P : Submodule ℂ (GLFiniteAdeles K n → ℂ)} {β β' : Blocks n} {Φ : (GLFiniteAdeles K n → ℂ) → GL (Fin n) (AdeleRingProduct K) → ℂ}
section avg
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Γ U : Subgroup H}
  [LocallyCompactSpace U] [Countable Γ] {ν : Measure U} {E : Set U}
def hG : GLAdeles K n ≃ₜ GL (Fin n) (AdeleRingProduct K) := Homeomorph.mk ⟨jG, tG, tG_jG_eq_self, jG_tG_eq_self⟩ isClosedEmbedding_jG.continuous
  (isClosedEmbedding_jG.isInducing.continuous_iff.2 (continuous_id.congr fun g => (jG_tG_eq_self g).symm))
theorem locallyCompactSpace_adelicGL : LocallyCompactSpace (GL (Fin n) (AdeleRingProduct K)) := hG.symm.isClosedEmbedding.locallyCompactSpace
theorem firstCountableTopology_adelicGL₂ : FirstCountableTopology (GL (Fin n) (AdeleRingProduct K)) := hG.symm.isEmbedding.firstCountableTopology
theorem IsFam.avg (hΦ : IsFam S P β Φ) (q : IsQ Γ U ν E) (j : H →* GL (Fin n) (AdeleRingProduct K))
    (hj : Continuous j) (hΓ : ∀ ξ ∈ P, ∀ γ ∈ Γ, γ ∈ U → ∀ g, Φ ξ (j γ * g) = Φ ξ g)
    (hV : ∀ v, β'.HasLeviComponent (fun _ => 1) v → ∃ u0 ∈ U, ∀ ξ ∈ P, ∀ u ∈ U, ∀ g, Φ ξ (j u * (v * g)) = Φ ξ (j (u * u0) * g))
    (hQ : ∀ γ t, β'.HasLeviComponent t γ → ∃ x ∈ Γ, (∀ u ∈ U, x⁻¹ * u * x ∈ U) ∧ (∀ u ∈ U, x * u * x⁻¹ ∈ U) ∧
      ∀ ξ ∈ P, ∀ u ∈ U, ∀ g, Φ ξ (j u * (rat γ * g)) = Φ ξ (j (x⁻¹ * u * x) * g)) :
    IsFam S P β' fun ξ g => ∫ u in E, Φ ξ (j u.1 * g) ∂ν := by
  have := locallyCompactSpace_adelicGL (K := K) (n := n)
  have := firstCountableTopology_adelicGL₂ (K := K) (n := n)
  have hi : ∀ ξ ∈ P, ∀ g, Integrable (fun u : U => Φ ξ (j u.1 * g)) (ν.restrict E) := fun ξ hξ g =>
    q.integrable ((hΦ.sm ξ hξ).cont.comp ((hj.comp continuous_subtype_val).mul continuous_const))
  have hinv : ∀ ξ ∈ P, ∀ g, ∀ γ ∈ Γ, γ ∈ U → ∀ u, Φ ξ (j (γ * u) * g) = Φ ξ (j u * g) :=
    fun ξ hξ g γ h1 h2 u => by rw [map_mul, mul_assoc, hΓ ξ hξ γ h1 h2]
  refine ⟨fun ξ hξ ξ' hξ' => funext fun g => ?_, fun c ξ hξ => funext fun g => ?_, fun ξ hξ => (hΦ.sm ξ hξ).avg q hj,
    fun ξ hξ v hv g => ?_, fun ξ hξ γ l g h => ?_, fun ξ hξ h hh => funext fun g => ?_⟩
  · simp only [hΦ.add ξ hξ ξ' hξ', Pi.add_apply]
    exact integral_add (hi ξ hξ g) (hi ξ' hξ' g)
  · simp only [hΦ.smul c ξ hξ, Pi.smul_apply, integral_smul]
  · obtain ⟨u0, h0, e⟩ := hV v hv
    rw [← q.right (f := fun u => Φ ξ (j u * g)) (hinv ξ hξ g) h0]
    exact integral_congr_ae (.of_forall fun u => e ξ hξ u u.2 g)
  · obtain ⟨x, hx, h1, h2, e⟩ := hQ γ l h
    rw [← q.conj (f := fun u => Φ ξ (j u * g)) (hinv ξ hξ g) hx h1 h2]
    exact integral_congr_ae (.of_forall fun u => e ξ hξ u u.2 g)
  · simp only [hΦ.eqv ξ hξ h hh, rt, mul_assoc]
end avg
section ring
variable {A : Type} [CommRing A]
theorem same {t} {p p' : GL (Fin n) A} (h : β.HasLeviComponent t p) (h' : β.HasLeviComponent t p') {X : Type} {f : GL (Fin n) A → X}
    (hf : ∀ u, β.HasLeviComponent (fun _ => 1) u → ∀ g, f (u * g) = f g) (g) : f (p * g) = f (p' * g) := by
  have := h.mul h'.inv
  rw [mul_inv_cancel] at this
  rw [← hf _ this (p' * g)]; simp [mul_assoc]
theorem leviElement_in_parabolic (t) : l.β.HasLeviComponent (fun i => l.r A i (t i)) (lev l A t) := Blocks.hasLeviComponent_levi _
theorem blockEmbedding_in_parabolic (i x) : l.β.HasLeviComponent (Pi.mulSingle i (l.r A i x)) (eB l A i x) :=
  funext (Pi.apply_mulSingle (fun i => l.r A i) (fun _ => map_one _) i x) ▸ leviElement_in_parabolic (Pi.mulSingle i x)
def r' (l : Lev n) (i) (x : GL (l.β.B i) A) : GL (Fin (l.m i)) A :=
  Units.map (Matrix.reindexAlgEquiv A A (l.e i).toEquiv).toMulEquiv.toMonoidHom x
theorem r'_val (i) (x : GL (l.β.B i) A) (a b) : (r' l i x).val a b = x.val ((l.e i).symm a) ((l.e i).symm b) := rfl
theorem r'_inv (i) (x : GL (l.β.B i) A) : (r' l i x)⁻¹ = r' l i x⁻¹ := rfl
theorem r_r' (i) (x : GL (l.β.B i) A) : l.r A i (r' l i x) = x :=
  Units.ext (Matrix.ext fun a b => by rw [r_val, r'_val]; simp)
theorem V_step {X : Type} {f : GL (Fin n) A → X} (hf : ∀ u, l.β.HasLeviComponent (fun _ => 1) u → ∀ g, f (u * g) = f g) {i u0 v}
    (e : l.β.HasLeviComponent (Pi.mulSingle i u0) v) (x g) : f (eB l A i x * (v * g)) = f (eB l A i (x * r' l i u0) * g) := by
  rw [← mul_assoc]
  refine same ((blockEmbedding_in_parabolic i _).mul e) ?_ hf g
  rw [← Pi.mulSingle_mul]
  have := blockEmbedding_in_parabolic (l := l) i (x * r' l i u0)
  rwa [map_mul, r_r'] at this
theorem Q_step {X : Type} {f : GL (Fin n) A → X} (hf : ∀ u, l.β.HasLeviComponent (fun _ => 1) u → ∀ g, f (u * g) = f g) {i t p}
    (h1 : l.β.HasLeviComponent t p) (hp : ∀ g, f (p * g) = f g) {y} (e : t i = l.r A i y) (x g) :
    f (eB l A i x * (p * g)) = f (eB l A i (y⁻¹ * x * y) * g) := by
  have h2 := (h1.inv.mul (blockEmbedding_in_parabolic i x)).mul h1
  rw [conj_single, e, ← map_inv, ← map_mul, ← map_mul] at h2
  rw [← same h2 (blockEmbedding_in_parabolic i _) hf, ← hp (_ * g)]
  simp only [mul_assoc, mul_inv_cancel_left]
theorem r_map {A' : Type} [CommRing A'] (f : A →+* A') (i) (x : GL (l.β.B i) A) :
    GeneralLinearGroup.map f x = l.r A' i (GeneralLinearGroup.map f (r' l i x)) :=
  (congrArg (GeneralLinearGroup.map f) (r_r' i x)).symm
theorem wt_e (i) (c a : Fin (l.m i)) : ConstantTermBlocks.SymplecticTransfer.weightAux ((l.e i).symm c) ((l.e i).symm a) = wc c a := by
  simp [ConstantTermBlocks.SymplecticTransfer.weightAux, wc]
end ring
theorem apply_lA_mul_of_rational {f : GL (Fin n) (AdeleRingProduct K) → ℂ} (hQ : ∀ γ t g, l.β.HasLeviComponent t γ → f (rat γ * g) = f g) (γ : L1 K l)
    (h : ∀ i, γ i ∈ AutomorphicRepresentationsGL.Γ1 K _) (g) : f (lA l γ * g) = f g := by
  choose γ0 e using fun i => AutomorphicRepresentationsGL.mem_Γ1.1 (h i)
  rw [← hQ _ _ g (leviElement_in_parabolic γ0), lev_map]
  exact congrArg (fun t => f (lev l _ t * g)) (funext fun i => congrArg jG (e i).symm)
theorem invariant_blockEmbedding_rational {f : GL (Fin n) (AdeleRingProduct K) → ℂ} (hQ : ∀ γ t g, l.β.HasLeviComponent t γ → f (rat γ * g) = f g) {i} {γ}
    (h : γ ∈ AutomorphicRepresentationsGL.Γ1 K _) (g) : f (eB l _ i (jH K _ γ) * g) = f g := by
  rw [← lA_mulSingle, apply_lA_mul_of_rational hQ _ (single_all (p := fun i x => x ∈ AutomorphicRepresentationsGL.Γ1 K _) h fun _ => one_mem _)]
def leviBlockEmbedding₂ (l : Lev n) (i) : AutomorphicRepresentationsGL.G1 K (Fin (l.m i)) →* GL (Fin n) (AdeleRingProduct K) := (eB l (AdeleRingProduct K) i).comp (jH K _)
theorem jB_eq_eB_jH (i) (u : AutomorphicRepresentationsGL.G1 K (Fin (l.m i))) : leviBlockEmbedding₂ l i u = eB l (AdeleRingProduct K) i (jH K _ u) := rfl
theorem hb' {i} {c : Fin (l.m i)} (hb : ∃ b, c < b) : ∃ b, (l.e i).symm c < b :=
  let ⟨b, h⟩ := hb; ⟨_, (l.e i).symm.strictMono h⟩
theorem exN {m : ℕ} {c : Fin m} (u : GL (Fin m) (AdeleRingProduct K)) (h : Rad (wc c) u.val) :
    ∃ u1 ∈ ComapUnipotentRadical (jH K m) c, jH K m u1 = u := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin m)
  obtain ⟨x, e⟩ := ((hdK χ m).rng u).2 ((adK χ).Ld_eq_zero_of_det_eq_one h.det)
  exact ⟨x, Subgroup.mem_comap.2 (e ▸ mem_unipotentRadicalGL.2 h), e⟩
theorem conj_rat {m : ℕ} {c : Fin m} {x : GL (Fin m) K} (hx : ∀ a b, wc c a < wc c b → x.val a b = 0)
    (hx' : ∀ a b, wc c a < wc c b → (x⁻¹).val a b = 0) {y u : AutomorphicRepresentationsGL.G1 K (Fin m)} (e : jH K m y = rat x)
    (hu : u ∈ ComapUnipotentRadical (jH K m) c) : y⁻¹ * u * y ∈ ComapUnipotentRadical (jH K m) c := by
  rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, e, ← map_inv, mem_unipotentRadicalGL]
  refine ConstantTermBlocks.SymplecticTransfer.Rad.conj_par (mem_unipotentRadicalGL.1 hu) (fun a b h => ?_) (fun a b h => ?_) ?_
  · exact (congrArg (φK K) (hx a b h)).trans (map_zero _)
  · exact (congrArg (φK K) (hx' a b h)).trans (map_zero _)
  · exact (rat x).inv_mul
theorem continuous_normOneBlockEmbedding (i) : Continuous (leviBlockEmbedding₂ l i : AutomorphicRepresentationsGL.G1 K _ → _) :=
  (emb_eB_adelic i).cont.comp (isClosedEmbedding_jG.continuous.comp continuous_subtype_val)
theorem IsFam.hV (hΦ : IsFam S P l.β Φ) {i} {c : Fin (l.m i)} (hb : ∃ b, c < b) (v : GL (Fin n) (AdeleRingProduct K))
    (hv : (l.β.cut _ (hb' hb)).HasLeviComponent (fun _ => 1) v) : ∃ u0 ∈ ComapUnipotentRadical (jH K _) c, ∀ ξ ∈ P, ∀ u ∈ ComapUnipotentRadical (jH K _) c, ∀ g,
      Φ ξ (leviBlockEmbedding₂ l i u * (v * g)) = Φ ξ (leviBlockEmbedding₂ l i (u * u0) * g) := by
  obtain ⟨u0, h0, e⟩ := ConstantTermBlocks.SymplecticTransfer.cut_rad (mem_unipotentRadicalGL.1 (Blocks.hasLeviComponent_one_iff.1 hv))
  have h1 : Rad (wc c) (r' l i u0).val := fun a b h => by
    rw [r'_val, h0 _ _ (((wt_e i c a).trans_le h).trans_eq (wt_e i c b).symm)]; simp [Matrix.one_apply]
  obtain ⟨u1, u2, e1⟩ := exN _ h1
  refine ⟨u1, u2, fun ξ hξ u _ g => ?_⟩
  rw [jB_eq_eB_jH, jB_eq_eB_jH, (jH K _).map_mul, e1]
  exact V_step (hΦ.V ξ hξ) e _ g
theorem IsFam.hQ (hΦ : IsFam S P l.β Φ) {i} {c : Fin (l.m i)} (hb : ∃ b, c < b) (γ : GL (Fin n) K) (t')
    (h' : (l.β.cut _ (hb' hb)).HasLeviComponent t' γ) : ∃ x ∈ AutomorphicRepresentationsGL.Γ1 K _, (∀ u ∈ ComapUnipotentRadical (jH K _) c, x⁻¹ * u * x ∈ ComapUnipotentRadical (jH K _) c) ∧
      (∀ u ∈ ComapUnipotentRadical (jH K _) c, x * u * x⁻¹ ∈ ComapUnipotentRadical (jH K _) c) ∧ ∀ ξ ∈ P, ∀ u ∈ ComapUnipotentRadical (jH K _) c, ∀ g,
      Φ ξ (leviBlockEmbedding₂ l i u * (rat γ * g)) = Φ ξ (leviBlockEmbedding₂ l i (x⁻¹ * u * x) * g) := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have X := hdK χ (l.m i)
  obtain ⟨t, ht⟩ := (ConstantTermBlocks.SymplecticTransfer.cut_finer (hb := hb' hb)).inQ h'
  have p1 : ∀ a b, wc c a < wc c b → (r' l i (t i)).val a b = 0 := fun a b h =>
    ConstantTermBlocks.SymplecticTransfer.cut_par h' ht _ _ (((wt_e i c a).trans_lt h).trans_eq (wt_e i c b).symm)
  have p2 : ∀ a b, wc c a < wc c b → ((r' l i (t i))⁻¹).val a b = 0 := fun a b h =>
    ConstantTermBlocks.SymplecticTransfer.cut_par h'.inv ht.inv _ _ (((wt_e i c a).trans_lt h).trans_eq (wt_e i c b).symm)
  obtain ⟨x, e⟩ : ∃ x, jH K _ x = rat (r' l i (t i)) := (X.rng _).2 ((adK χ).Ld_rat_eq_zero _)
  refine ⟨x, (X.gam _).2 ⟨_, e.symm⟩, fun u hu => conj_rat p1 p2 e hu, fun u hu => ?_, fun ξ hξ u hu g => ?_⟩
  · have := conj_rat (x := (r' l i (t i))⁻¹) p2 p1 (y := x⁻¹) (by rw [map_inv, e, map_inv]) hu
    rwa [inv_inv] at this
  · rw [jB_eq_eB_jH, jB_eq_eB_jH, (jH K _).map_mul, (jH K _).map_mul, (jH K _).map_inv, e]
    exact Q_step (hΦ.V ξ hξ) (ht.map (φK K)) (fun g => hΦ.Q ξ hξ γ t g ht) (r_map _ i _) _ g
theorem IsFam.constantTerm_block_invariantFamily (hΦ : IsFam S P l.β Φ) {i} {c : Fin (l.m i)} (hb : ∃ b, c < b) {ν E}
    (q : IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K _) c) ν E) :
    IsFam S P (l.β.cut _ (hb' hb)) fun ξ g => ∫ u in E, Φ ξ (leviBlockEmbedding₂ l i u.1 * g) ∂ν := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have : LocallyCompactSpace (ComapUnipotentRadical (jH K _) c) := locallyCompactSpace_closed_subgroup (hdK χ (l.m i)).isClosed_comap_radical
  exact hΦ.avg q (leviBlockEmbedding₂ l i) (continuous_normOneBlockEmbedding i) (fun ξ hξ γ h1 _ g => by rw [jB_eq_eB_jH]; exact invariant_blockEmbedding_rational (hΦ.Q ξ hξ) h1 g)
    (hΦ.hV hb) (hΦ.hQ hb)
end UnitaryConverseTheorem.A
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.A
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField WhittakerFunctionals EisensteinContinuation.K NumberField
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU continuous_dU)
open LocalHarmonicAnalysis.CuspFormDecay (Ker diff cv wc wc_lt_wc_iff conj_unif' comb)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ} {l : Lev n}
open ConstantTermBlocks LocalHarmonicAnalysis.NumberFieldFlath
variable {P : Submodule ℂ (GLFiniteAdeles K n → ℂ)} {β : Blocks n} {Φ : (GLFiniteAdeles K n → ℂ) → GL (Fin n) (AdeleRingProduct K) → ℂ}
def MaxFam (S : Finset (Pl K)) (P : Submodule ℂ (GLFiniteAdeles K n → ℂ)) (β : Blocks n) : Prop :=
  ∀ β' : Blocks n, β.r < β'.r → ∀ Φ', IsFam S P β' Φ' → ∀ ξ ∈ P, Φ' ξ = 0
theorem IsFam.cusp (hΦ : IsFam S P l.β Φ) (hm : MaxFam S P l.β) {ξ} (hξ : ξ ∈ P) (i) (c : Fin (l.m i))
    (hb : ∃ b, c < b) (ν E) (q : IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K _) c) ν E) (x) :
    ∫ u in E, Φ ξ (eB l _ i (jH K _ u.1) * x) ∂ν = 0 :=
  congrFun (hm _ (Nat.lt_succ_self _) _ (hΦ.constantTerm_block_invariantFamily hb q) ξ hξ) x
theorem IsFam.bdd (hn : 1 ≤ n) (hΦ : IsFam S P l.β Φ) (hm : MaxFam S P l.β) {ξ} (hξ : ξ ∈ P)
    {Ω : Set (GL (Fin n) (AdeleRingProduct K))} (hΩ : IsCompact Ω) : ∃ C : ℝ, ∀ y : L1 K l, ∀ a ∈ Ω, ‖Φ ξ (lA l y * a)‖ ≤ C :=
  decay hn (hΦ.sm ξ hξ) (apply_lA_mul_of_rational (hΦ.Q ξ hξ)) (hΦ.cusp hm hξ) hΩ
theorem lA_update_mul (y : L1 K l) (i) (u g : AutomorphicRepresentationsGL.G1 K (Fin (l.m i))) :
    lA l (Function.update y i (u * g)) = eB l _ i (jH K _ u) * lA l (Function.update y i g) := by
  rw [← lA_mulSingle, ← (lA l).map_mul]
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp only [Function.update_self, Pi.mul_apply, Pi.mulSingle_eq_same]
  · simp only [Function.update_of_ne e, Pi.mul_apply, Pi.mulSingle_eq_of_ne e, one_mul]
theorem IsFam.cb (hn : 1 ≤ n) (hΦ : IsFam S P l.β Φ) (hm : MaxFam S P l.β) {ξ} (hξ : ξ ∈ P) (a) :
    IsBoundedLeviCuspForm₂ l fun y => Φ ξ (lA l y * a) := by
  refine ⟨(hΦ.sm ξ hξ).cont.comp (continuous_lA.mul continuous_const), ?_, fun i y => ⟨fun γ hγ => ?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hΦ.bdd hn hm hξ (isCompact_singleton (x := a))
    exact ⟨C, fun y => hC y a rfl⟩
  · simp only [lA_update_mul, Function.update_eq_self, mul_assoc]
    exact invariant_blockEmbedding_rational (hΦ.Q ξ hξ) hγ _
  · rintro U ⟨c, hb, e⟩
    obtain rfl := e.trans (rad_eq c)
    intro ν E q g
    simp only [lA_update_mul, mul_assoc]
    exact hΦ.cusp hm hξ i c hb ν E q _
theorem IsFam.exists_realisation_of_maximal_family {P : LocalFunctionSpaces S n} (hn : 1 ≤ n) (hΦ : IsFam S (Pif P) l.β Φ) (hm : MaxFam S (Pif P) l.β)
    (hR : IsRightInvariantSpace (Pif P)) (h4 : LeviDiscreteSpectrumComponents) (h0 : ∃ ξ ∈ Pif P, Φ ξ ≠ 0) :
    ∃ ρ, ∃ (R : LeviCuspRealisation (K := K) l ρ) (H : _), IsEquivariantAutomorphicFamily P R.B H := by
  obtain ⟨ξ0, hξ0, h0⟩ := h0
  obtain ⟨a0, ha0⟩ := Function.ne_iff.1 h0
  obtain ⟨ρ, R, hR0⟩ := h4 K n l _ (hΦ.cb hn hm hξ0 a0) (Function.ne_iff.2 ⟨1, by
    simpa only [map_one, one_mul, Pi.zero_apply] using ha0⟩)
  let H0 : Pif P →ₗ[ℂ] (GLAdeles K n → R.B.E) :=
    { toFun := fun ξ a => R.pr fun y => Φ ξ (lA l y * jG a)
      map_add' := fun ξ ξ' => funext fun a => by
        rw [Pi.add_apply, ← map_add, Submodule.coe_add, hΦ.add _ ξ.2 _ ξ'.2]
        rfl
      map_smul' := fun c ξ => funext fun a => by
        rw [Pi.smul_apply, RingHom.id_apply, ← map_smul, Submodule.coe_smul, hΦ.smul _ _ ξ.2]
        rfl }
  obtain ⟨H, hH⟩ := H0.exists_extend
  have e : ∀ ξ ∈ Pif P, H ξ = fun a => R.pr fun y => Φ ξ (lA l y * jG a) := fun ξ hξ =>
    LinearMap.congr_fun hH ⟨ξ, hξ⟩
  refine ⟨ρ, R, H, fun ξ hξ => ⟨?_, fun y p a h => ?_, fun h hh => ?_⟩, ξ0, hξ0, ?_⟩
  · rw [e ξ hξ]
    refine SeqContinuous.continuous fun x a hx => ?_
    have hx' := (isClosedEmbedding_jG.continuous.tendsto _).comp hx
    obtain ⟨C, hC⟩ := hΦ.bdd hn hm hξ hx'.isCompact_insert_range
    refine R.dct _ _ C (fun k => hΦ.cb hn hm hξ (jG (x k))) (hΦ.cb hn hm hξ _)
      (fun k y => hC y _ (Or.inr ⟨k, rfl⟩)) fun y => ?_
    exact ((hΦ.sm ξ hξ).cont.tendsto _).comp (hx'.const_mul _)
  · simp only [e ξ hξ]
    rw [← R.eqv _ y (hΦ.cb hn hm hξ _)]
    congr 1
    funext y'
    rw [map_mul jG, ← mul_assoc]
    refine same ((leviElement_in_parabolic _).mul h) ?_ (hΦ.V ξ hξ) _
    convert leviElement_in_parabolic (l := l) fun i => jH K _ ((y' * y) i) using 2 with i
    · exact (map_mul _ _ _).symm.trans (congrArg _ (map_mul (jH K _) _ _).symm)
    · rfl
  · rw [e ξ hξ, e _ (hR h ξ hξ), hΦ.eqv ξ hξ h hh]
    funext a
    simp only [rt, mul_assoc, map_mul jG]
  · rw [e ξ0 hξ0]
    exact Function.ne_iff.2 ⟨tG a0, by simpa only [jG_tG_eq_self, Pi.zero_apply] using hR0⟩
theorem toGLAdeles_mul (a b : GL (Fin n) (AdeleRingProduct K)) : tG (a * b) = tG a * tG b :=
  isClosedEmbedding_jG.injective (by rw [map_mul, jG_tG_eq_self, jG_tG_eq_self, jG_tG_eq_self])
theorem continuous_toGLAdeles : Continuous (tG : GL (Fin n) (AdeleRingProduct K) → _) :=
  isClosedEmbedding_jG.isInducing.continuous_iff.2 (continuous_id.congr fun g => (jG_tG_eq_self g).symm)
theorem mod_of {f : GLAdeles K n → ℂ} (hf : HasLocallyUniformModerateGrowth f) : Mod fun g => f (tG g) := fun Ω₁ Ω₂ h1 h2 => by
  obtain ⟨C, p, hC⟩ := hf _ ((h1.mul h2).image (f := pF) (glMap_cont continuous_snd))
  obtain ⟨m, hm⟩ := ((h1.union h1.inv).union (h2.union h2.inv)).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
  have am := fun x hx => (hm x hx).trans (le_abs_self m)
  set N : ℝ := (Fintype.card (Fin n) : ℝ)
  set b := N * (N * |m| * |m|)
  have b0 : 0 ≤ b := by positivity
  refine ⟨|C| * (1 + 2 * b) ^ |p|, |p|, by positivity, abs_nonneg _, fun x hx k hk t h ht => ?_⟩
  have a1 := mat3 x t k (am _ (.inl (.inl hx))) ht.2.2.1 (am _ (.inr (.inl hk)))
  have a2 := mat3 k⁻¹ t⁻¹ x⁻¹ (am _ (.inr (.inr (inv_mem_inv.2 hk)))) ht.2.2.2 (am _ (.inl (.inr (inv_mem_inv.2 hx))))
  have e : hI (tG (x * t * k)) = 1 + ‖matL (x * t * k)‖ + ‖matL (k⁻¹ * t⁻¹ * x⁻¹)‖ := by
    rw [show k⁻¹ * t⁻¹ * x⁻¹ = (x * t * k)⁻¹ by group]; rfl
  have E1 := Real.one_le_exp ht.2.1
  have c1 : 1 ≤ hI (tG (x * t * k)) := by rw [e, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have c2 : hI (tG (x * t * k)) ≤ (1 + 2 * b) * Real.exp h := by
    rw [show N * (N * (|m| * Real.exp h) * |m|) = b * Real.exp h by ring] at a1 a2
    rw [e]; linarith
  refine (hC _ ⟨x * k, mul_mem_mul hx hk, show _ = pF (x * t * k) by
    rw [map_mul, map_mul, map_mul, ht.1, mul_one]⟩).trans ?_
  rw [mul_assoc |C|, mul_comm |p|, Real.exp_mul, ← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul (le_abs_self _) ((Real.rpow_le_rpow_of_exponent_le c1 (le_abs_self _)).trans
    (Real.rpow_le_rpow (by positivity) c2 (abs_nonneg _))) (by positivity) (abs_nonneg _)
theorem CS_closed : IsClosed (SupportedAtSubgroup S n : Set (GLAdeles K n)) := by
  rw [show (SupportedAtSubgroup S n : Set (GLAdeles K n)) = ⋂ v ∉ S, cA v ⁻¹' {1} from Set.ext fun g => by simp [mem_supportedAtSubgroup]]
  exact isClosed_biInter fun v _ => isClosed_singleton.preimage ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp continuous_snd)
instance : LocallyCompactSpace (SupportedAtSubgroup S n) := locallyCompactSpace_closed_subgroup CS_closed
abbrev semilocalSubgroupInclusion (S : Finset (Pl K)) (n : ℕ) : SupportedAtSubgroup S n →* GL (Fin n) (AdeleRingProduct K) := jG.comp (SupportedAtSubgroup S n).subtype
theorem isClosedEmbedding_jC : IsClosedEmbedding (semilocalSubgroupInclusion S n) := isClosedEmbedding_jG.comp CS_closed.isClosedEmbedding_subtypeVal
theorem semilocalInclusion_comm (z : SupportedAtSubgroup S n) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n) : semilocalSubgroupInclusion S n z * jG (1, h) = jG (1, h) * semilocalSubgroupInclusion S n z :=
  (map_mul jG _ _).symm.trans ((congrArg jG ((flS S).comm z ⟨h, hh⟩)).trans (map_mul jG _ _))
theorem pI_fin (b : GLFiniteAdeles K n) : pI (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG ((1, b) : GLAdeles K n)) = 1 := by
  have : pI (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG ((1, b) : GLAdeles K n)) = pI (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG (1 : GLAdeles K n)) :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  rw [this, map_one, map_one]
theorem split_nhds {p : GL (Fin n) (AdeleRingProduct K) → Prop} {q : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n → Prop} (hp : ∀ᶠ w in 𝓝 1, p w) (hq : ∀ᶠ w in 𝓝 1, q w) :
    ∀ᶠ w in 𝓝 (1 : GL (Fin n) (AdeleRingProduct K)), ∃ (a : SupportedAtSubgroup S n) (b : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n), p (semilocalSubgroupInclusion S n a) ∧ q b ∧
      w = semilocalSubgroupInclusion S n a * jG (1, b.1) := by
  obtain ⟨V, hV, v⟩ := exists_nhds_one_split hp
  have c : Continuous fun b : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n => (jG (jS S b))⁻¹ := (isClosedEmbedding_jG.continuous.comp (flS S).c2).inv
  have h1 : ∀ᶠ b in 𝓝 (1 : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n), (jG (jS S b))⁻¹ ∈ V :=
    (c.tendsto' 1 1 (by rw [map_one, map_one, inv_one])).eventually hV
  obtain ⟨J, Jo, -, hJ⟩ := (flS S).lg _ (hq.and h1)
  have t : Tendsto (tG : GL (Fin n) (AdeleRingProduct K) → _) (𝓝 1) (𝓝 1) :=
    continuous_toGLAdeles.tendsto' 1 1 (isClosedEmbedding_jG.injective (by rw [jG_tG_eq_self, map_one]))
  filter_upwards [hV, t ((flS S).nb J Jo)] with w h1 h2
  obtain ⟨a, b, hb, e⟩ := h2
  have e1 : w = semilocalSubgroupInclusion S n a * jG (jS S b) := (jG_tG_eq_self w).symm.trans ((congrArg jG e).trans (map_mul jG _ _))
  refine ⟨a, b, ?_, (hJ hb).1, e1⟩
  rw [eq_mul_inv_of_mul_eq e1.symm]
  exact v _ h1 _ (hJ hb).2
theorem eventually_cj_mul_right_eq {μ : Measure (SupportedAtSubgroup S n)} [μ.IsHaarMeasure] {α : SupportedAtSubgroup S n → ℂ}
    (aw : ∀ᶠ w in 𝓝 (1 : GL (Fin n) (AdeleRingProduct K)), pI w = 1 → ∀ y z, semilocalSubgroupInclusion S n y = w → α (y⁻¹ * z) = α z)
    {f : GL (Fin n) (AdeleRingProduct K) → ℂ} (hf : ∀ᶠ h in 𝓝 (1 : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n), ∀ g, f (g * jG (1, h.1)) = f g) :
    ∀ᶠ w in 𝓝 (1 : GL (Fin n) (AdeleRingProduct K)), pI w = 1 → ∀ x, cj (semilocalSubgroupInclusion S n) μ α f (x * w) = cj (semilocalSubgroupInclusion S n) μ α f x := by
  filter_upwards [split_nhds aw hf] with w ⟨a, b, h1, h2, e1⟩ h3 x
  have := h1 (by
    have := congrArg pI e1
    rw [map_mul, h3, pI_fin, mul_one] at this
    exact this.symm) a
  calc _ = cj (semilocalSubgroupInclusion S n) μ α f (x * semilocalSubgroupInclusion S n a) := by
        refine integral_congr_ae (.of_forall fun z => congrArg (α z * ·) ?_)
        rw [← h2 (x * semilocalSubgroupInclusion S n a * semilocalSubgroupInclusion S n z), e1, mul_assoc _ (semilocalSubgroupInclusion S n z), semilocalInclusion_comm z b.2, ← mul_assoc, ← mul_assoc]
    _ = _ := by rw [cj_mul_eq_cv, ← one_mul a, CuspFormDecay.convolution_mul_right]; simp only [this _ rfl, cj, one_mul]
theorem _root_.UnitaryConverseTheorem.existsCuspidalRealisation : ExistsCuspidalRealisation₂ := by
  intro h4 K _ _ S n P hn hP Ψ hΨ
  obtain ⟨ξ0, hξ0, h0⟩ := hΨ.2
  let μ : Measure (SupportedAtSubgroup S n) := Measure.haar
  have := locallyCompactSpace_adelicGL (K := K) (n := n)
  have := firstCountableTopology_adelicGL₂ (K := K) (n := n)
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have c : ∀ ξ ∈ Pif P, Continuous fun g => Ψ ξ (tG g) := fun ξ hξ => (hΨ.1 ξ hξ).1.comp continuous_toGLAdeles
  obtain ⟨α, ka, aw, h1⟩ := exists_subgroupConvolution_ne_zero (μ := μ) (isClosedEmbedding_jC (S := S)) (adK χ) (c ξ0 hξ0) fun e =>
    h0 (funext fun a => congrFun e (jG a))
  have jc := (isClosedEmbedding_jC (S := S) (n := n)).continuous
  have hi : ∀ ξ ∈ Pif P, ∀ g, Integrable (fun x => α x * Ψ ξ (tG (g * semilocalSubgroupInclusion S n x))) μ := fun ξ hξ g =>
    (ka.1.mul ((c ξ hξ).comp (continuous_const.mul jc))).integrable_of_hasCompactSupport ka.2.1.mul_right
  have eq : ∀ ξ ∈ Pif P, ∀ h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n, ∀ g, Ψ (rt h ξ) (tG g) = Ψ ξ (tG (g * jG (1, h))) := fun ξ hξ h hh g => by
    rw [(hΨ.1 ξ hξ).2.2.2 h hh, toGLAdeles_mul, tG_jG_eq_self]; rfl
  have base : IsFam S (Pif P) (ConstantTermBlocks.SymplecticTransfer.Blocks.triv hn) fun ξ => cj (semilocalSubgroupInclusion S n) μ α fun g => Ψ ξ (tG g) := by
    refine ⟨fun ξ hξ ξ' hξ' => funext fun g => ?_, fun c ξ hξ => funext fun g => ?_, fun ξ hξ =>
      ⟨continuous_subgroupConvolution jc ka.1 ka.2.1 (c ξ hξ), eventually_cj_mul_right_eq aw ?_, norm_iteratedDifference_subgroupConvolution_le jc (fun y hy => ⟨⟨tG y, mem_supportedAtSubgroup.2 fun v _ => ?_⟩, jG_tG_eq_self y⟩)
        ka (c ξ hξ) (mod_of (hΨ.1 ξ hξ).2.1)⟩, fun ξ hξ u hu g => ?_, fun ξ hξ γ _ g _ => ?_,
      fun ξ hξ h hh => funext fun g => ?_⟩
    · simp only [cj, map_add, Pi.add_apply, mul_add]
      exact integral_add (hi ξ hξ g) (hi ξ' hξ' g)
    · simp only [cj, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
    · filter_upwards [((fsmooth_Pif hP hξ).preimage continuous_subtype_val).mem_nhds (rightTranslate_one₃ ξ)] with h hh g
      rw [← eq ξ hξ _ h.2, show rt h.1 ξ = ξ from hh]
    · exact (congrArg (AutomorphicRepresentationsGL.Loc.cp v) hy).trans (map_one _)
    · have : u = 1 := Units.ext (Matrix.ext fun a b => mem_unipotentRadicalGL.1 (Blocks.hasLeviComponent_one_iff.1 hu) a b le_rfl)
      rw [this, one_mul]
    · simp only [cj, mul_assoc, ← adelicEmbedding_rational_eq_map, toGLAdeles_mul (jG _), tG_jG_eq_self, (hΨ.1 ξ hξ).2.2.1]
    · simp only [cj, rt, eq ξ hξ h hh, mul_assoc, semilocalInclusion_comm _ hh]
  let T : Set ℕ := {r | ∃ β : Blocks n, β.r = r ∧ ∃ Φ, IsFam S (Pif P) β Φ ∧ ∃ ξ ∈ Pif P, Φ ξ ≠ 0}
  have hb : BddAbove T := ⟨n, by rintro _ ⟨β, rfl, -⟩; exact β.r_le⟩
  obtain ⟨β, hβ, Φ, hΦ, hne⟩ : sSup T ∈ T := Nat.sSup_mem ⟨_, _, rfl, _, base, ξ0, hξ0, h1⟩ hb
  let l : Lev n := ⟨β, fun i => Fintype.card (β.B i), fun i => (monoEquivOfFin _ rfl).symm⟩
  refine ⟨l, IsFam.exists_realisation_of_maximal_family (l := l) hn hΦ (fun β' hlt Φ' hΦ' ξ hξ => ?_) (rInv_Pif_of_locFam hP) h4 hne⟩
  by_contra h
  exact (hβ ▸ hlt).not_ge (le_csSup hb ⟨β', rfl, Φ', hΦ', ξ, hξ, h⟩)
end UnitaryConverseTheorem.A
end
end
