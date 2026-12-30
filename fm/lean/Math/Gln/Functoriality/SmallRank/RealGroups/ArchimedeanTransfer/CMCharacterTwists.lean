import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.GammaQuotient
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem exists_isobaric_gammaFactor₂ (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (A B : Isob k) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) : ∃ g, IsIsobaricArchimedeanGamma A B g := by
  have : ∀ π π' : CF k, ∃ a b : ℂ → ℂ, π ∈ A → π' ∈ B → RankinSelbergTheory.Gam π.f π'.f a b := fun π π' => by
    by_cases h : π ∈ A ∧ π' ∈ B
    · obtain ⟨a, b, hab⟩ := FE k _ _ π.f π'.f π.2 π'.2 (uA π h.1) (uB π' h.2)
      exact ⟨a, b, fun _ _ => hab _ _ (uA π h.1) (uB π' h.2) (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose a b hab using this
  exact ⟨_, a, b, fun π h π' h' => hab π π' h h', rfl⟩
theorem one_unitary : (Hecke.one k).cusp.Unitary :=
  Hecke.unitary_of _ (by simp [Hecke.one])
theorem ex_mu [IsCMField k] (a : CP k → ℤ) : ∃ μ : Hecke k, μ.cusp.Unitary ∧ UH μ ∧
    ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y := by
  obtain ⟨ψ, -, -, h2, -⟩ := exists_cm (K := k) a
  have hco : ∀ w y, ψ.co w y = (y / uC y) ^ a w := by
    intro w y
    simp only [Hecke.co, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    rw [h2, Finset.prod_eq_single w (fun w' _ hw => by simp [Pi.mulSingle_eq_of_ne hw]) (by simp)]
    simp
  have e1 : ψ.χ (aI 1) = 1 := by
    rw [show aI (K := k) 1 = ((aI (K := k) 1).1, 1) from rfl, h2]
    refine Finset.prod_eq_one fun w _ => ?_
    have : (aI (K := k) 1).1.2 w / uC ((aI (K := k) 1).1.2 w) = 1 := by
      rw [div_eq_one]; ext; simp [aI, unitsConj_val, ← Complex.exp_conj]
    rw [this, one_zpow]
  have u : ψ.cusp.Unitary := Hecke.unitary_of _ (by rw [e1]; simp)
  refine ⟨ψ, u, (Hecke.unitary_iff ψ).1 u, fun w y => ?_⟩
  rw [hco, chC, mul_zero, Complex.cpow_zero, mul_one, zpow_mul]
  push_cast
  congr 1
  have hy : (y : ℂ) ≠ 0 := y.ne_zero
  have hc : (starRingEnd ℂ) (y : ℂ) ≠ 0 := by simpa using hy
  have hn : ((‖(y : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy
  rw [zpow_two, div_mul_div_comm, unitsConj_val, div_eq_div_iff hc (mul_ne_zero hn hn)]
  have : ((‖(y : ℂ)‖ : ℝ) : ℂ) * ((‖(y : ℂ)‖ : ℝ) : ℂ) = (y : ℂ) * (starRingEnd ℂ) y := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [this]; ring
theorem complexParam_twist₂ (I : T.LocInf) {n : ℕ} (π : Cusp k (Fin n)) (μ : Hecke k) (a : CP k → ℤ)
    (h : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) (w : CP k) :
    (π.tw μ).parC w = (π.parC w).map fun x => (x.1 + 2 * a w, x.2) := by
  rw [((I k n π).2 w).2.2.1 μ (2 * a w) 0 fun y => by rw [hecke_det_complexInclusion, h]]
  simp
theorem complexParam_trivial (I : T.LocInf) (w : CP k) : (Hecke.one k).cusp.parC w = {(0, 0)} :=
  Hecke.complexParam_cusp_eq I _ w 0 0 fun z => by simp [Hecke.co, Hecke.one, chC]
theorem Xpc_one (I : T.LocInf) {n : ℕ} (π : Cusp k (Fin n)) : Xpc π (Hecke.one k).cusp = ∑ w, π.parC w := by
  unfold Xpc
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [complexParam_trivial I w]
  simp only [Multiset.map_singleton, add_zero, Prod.mk.eta]
  rw [Multiset.bind_singleton, Multiset.map_id']
theorem gammaQuotient_add (X Y : Multiset (ℤ × ℂ)) (s : ℂ) : gR (X + Y) s = gR X s * gR Y s := by
  simp [gR, Multiset.map_add, Multiset.prod_add]
theorem gammaQuotient_bind {α : Type} (A : Multiset α) (Z : α → Multiset (ℤ × ℂ)) (s : ℂ) :
    gR (A.bind Z) s = (A.map fun π => gR (Z π) s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [gR]
  | cons a A ih => rw [Multiset.cons_bind, gammaQuotient_add, ih, Multiset.map_cons, Multiset.prod_cons]
theorem bind_sum {α ι : Type} [Fintype ι] (A : Multiset α) (F : α → ι → Multiset (ℤ × ℂ)) :
    A.bind (fun π => ∑ w, F π w) = ∑ w, A.bind fun π => F π w := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp only [Multiset.cons_bind, ih, Finset.sum_add_distrib]
def complexPlaceParameters (A : Isob k) (w : CP k) : Multiset (ℤ × ℂ) := A.bind fun π => π.f.parC w
theorem bind_Xpc (I : T.LocInf) (A : Isob k) (μ : Hecke k) (a : CP k → ℤ)
    (h : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) :
    A.bind (fun π => Xpc (π.f.tw μ) (Hecke.one k).cusp) = sh a (complexPlaceParameters A) := by
  simp only [Xpc_one I, complexParam_twist₂ I _ μ a h, bind_sum, sh, complexPlaceParameters, Multiset.map_bind]
theorem abs_re_isobaricComplexParam_lt_half (I : T.LocInf) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) (w : CP k) :
    ∀ x ∈ complexPlaceParameters A w, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨π, hπ, hx⟩ := Multiset.mem_bind.1 hx
  exact (MS k _ π.f π.2 (uA π hπ)).2 w _ ((((I k _ π.f).2 w).1 _).2 rfl) x hx
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem gam_sh (I : T.LocInf) (G : RankinSelbergTheory.GodementJacquetGammaFactor) [IsTotallyComplex k] (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (μ : Hecke k)
    (uμ : μ.cusp.Unitary) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) {g : ℂ → ℂ}
    (hg : IsIsobaricArchimedeanGamma (twI μ A) (oneI k) g) : ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq g fun s => C * gR (sh a (complexPlaceParameters A)) s := by
  obtain ⟨fa, fb, hab, rfl⟩ := hg
  set o : CF k := cf (Hecke.one k).cusp one_pos
  have h1 : ∀ π : CF k, ∃ C : ℂ, π ∈ A → C ≠ 0 ∧ MeromorphicEq (fun s => fa (cf (π.f.tw μ) π.2) o s / fb (cf (π.f.tw μ) π.2) o s)
      (fun s => C * gR (Xpc (π.f.tw μ) (Hecke.one k).cusp) s) := fun π => by
    by_cases hπ : π ∈ A
    · obtain ⟨C, hC, e⟩ := gammaFactor_eq_const_mul_gammaQuotient I G (π.f.tw μ) (Hecke.one k).cusp π.2 ((uA π hπ).tw uμ) one_unitary
        (hab _ (Multiset.mem_map_of_mem _ hπ) o (Multiset.mem_singleton_self _))
      exact ⟨C, fun _ => ⟨hC, e⟩⟩
    · exact ⟨1, fun h => absurd h hπ⟩
  choose C hC using h1
  refine ⟨(A.map C).prod, Multiset.prod_ne_zero fun h => ?_, ?_⟩
  · obtain ⟨π, hπ, e⟩ := Multiset.mem_map.1 h
    exact (hC π hπ).1 e
  · have e1 := MeromorphicEq.mprod A (fun π hπ => (hC π hπ).2)
    refine (MeromorphicEq.of_eq fun s => ?_).trans (e1.trans (MeromorphicEq.of_eq fun s => ?_))
    · simp [twI, oneI, o, Multiset.map_map]
    · rw [Multiset.prod_map_mul, ← bind_Xpc I A μ a hμ, gammaQuotient_bind]
theorem abs_re_shift_lt_half₂ {X : CP k → Multiset (ℤ × ℂ)} (h : ∀ w, ∀ x ∈ X w, |x.2.re| < 1 / 2) (a : CP k → ℤ) :
    ∀ x ∈ sh a X, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw
  exact h w y hy
theorem isobaricInfChar_eq_ite [IsTotallyComplex k] (A : Isob k) (φ : k →+* ℂ) : isobaricInfinitesimalCharacter A φ =
    if φ = (InfinitePlace.mk φ).embedding then pz (complexPlaceParameters A ⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩)
    else antiholomorphicExponents (complexPlaceParameters A ⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩) := by
  have hr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  unfold isobaricInfinitesimalCharacter complexPlaceParameters Cusp.inf
  simp only [dif_neg hr]
  split_ifs <;> simp [pz, antiholomorphicExponents, Multiset.map_bind]
end BaseChangeAndInduction.Ar
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct Ar
theorem infOfGam (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) : InfOfGam := by
  intro k _ _ A B uA uB H φ
  have I := LocalHarmonicAnalysis.locAll.2.1
  have key : ∀ a : CP k → ℤ, (sh a (complexPlaceParameters A)).map yv = (sh a (complexPlaceParameters B)).map yv := by
    intro a
    obtain ⟨μ, uμ, hUH, hμ⟩ := ex_mu a
    have tw : ∀ X : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit (twI μ X) := fun X uX π hπ => by
      obtain ⟨π0, h0, rfl⟩ := Multiset.mem_map.1 hπ
      exact (uX π0 h0).tw uμ
    have uo : AutomorphicTensorProduct.Unit (oneI k) := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact one_unitary
    obtain ⟨g, hg⟩ := exists_isobaric_gammaFactor₂ FE _ _ (tw A uA) uo
    obtain ⟨g', hg'⟩ := exists_isobaric_gammaFactor₂ FE _ _ (tw B uB) uo
    obtain ⟨c, hc, e⟩ := H μ g g' hUH hg hg'
    obtain ⟨C, hC, eC⟩ := gam_sh I G A uA μ uμ a hμ hg
    obtain ⟨C', hC', eC'⟩ := gam_sh I G B uB μ uμ a hμ hg'
    have h1 := MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => C⁻¹)) (eC.symm.trans (e.trans (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => c)) eC')))
    have h2 : MeromorphicEq (gR (sh a (complexPlaceParameters A))) fun s => (C⁻¹ * (c * C')) * gR (sh a (complexPlaceParameters B)) s :=
      (MeromorphicEq.of_eq fun s => by field_simp).trans (h1.trans (MeromorphicEq.of_eq fun s => by ring))
    exact core (abs_re_shift_lt_half₂ (abs_re_isobaricComplexParam_lt_half I MS uA) a) (abs_re_shift_lt_half₂ (abs_re_isobaricComplexParam_lt_half I MS uB) a)
      (mul_ne_zero (inv_ne_zero hC) (mul_ne_zero hc hC')) h2
  have hsep := sep (complexPlaceParameters A) (complexPlaceParameters B) (abs_re_isobaricComplexParam_lt_half I MS uA) (abs_re_isobaricComplexParam_lt_half I MS uB) key
  rw [isobaricInfChar_eq_ite A φ, isobaricInfChar_eq_ite B φ]
  split_ifs
  exacts [(hsep _).1, (hsep _).2]
end BaseChangeAndInduction
end
end
