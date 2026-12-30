import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.InverseCharacter
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CentralPeriodization
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
open WhittakerUnfolding (psA ell rm IsMulVecEquivariant IsVecMulEquivariant ne_and_notMem_of_notMem_places vT unV mem_Kg_iff_integral_and_inv_integral ad_K)
variable {R : Finset (P ka K)} {A : Sat ka K Om} {η : Om}

theorem eigenCondition_of_formData {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) : IsCuspidalEigenformOrZero F.sq R A φ := ec_of_eq_zero_or_eig h.1 h.2.1
theorem ex_off (hF : F.IsAdmissibleAdditiveCharacterFrame) (hx : x ∉ F.S) : ∃ V, V ∉ ({F.v, x} : Finset (P ka K)) := by
  obtain ⟨z, hz⟩ := hF.2.2.1
  refine ⟨z, fun h => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  exacts [hF.2.2.2.2.1 hz, hx hz]
theorem dat_zero : Dat F R A η (0 : Fam ka K (k + 1) → Om) := ⟨fun _ _ => rfl, Or.inl rfl, by simp, by simp⟩
theorem dat_lin (E : EnF F) (h1 : R.Nonempty) (h2 : ∃ V, V ∉ R) {φ φ' : Fam ka K (k + 1) → Om} (a : Dat F R A η φ) (b : Dat F R A η φ') (c : Om) :
    Dat F R A η (c • φ + φ') :=
  ⟨fun g hg => by simp [a.1 g hg, b.1 g hg], eq_zero_or_eigenform_of_eigen_cuspidal E h1 h2 (E.ec_smul_add (eigenCondition_of_formData a) (eigenCondition_of_formData b) c), fun g h hh => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [add_mul, mul_assoc, a.2.2.1 g h hh, b.2.2.1 g h hh], fun y g hy => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a.2.2.2 y g hy, b.2.2.2 y g hy]; ring⟩
def FormsWithGivenData (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (hx : x ∉ F.T) (k : ℕ) (A : Sat ka K Om) (η : Om) : Submodule Om (Fam ka K (k + 1) → Om) where
  carrier := {φ | Dat F {F.v, x} A η φ}
  zero_mem' := dat_zero
  add_mem' := fun a b => by simpa using dat_lin E (by simp) (ex_off hF (ne_and_notMem_of_notMem_places hx).2) a b 1
  smul_mem' := fun c a ha => by simpa using dat_lin E (by simp) (ex_off hF (ne_and_notMem_of_notMem_places hx).2) ha dat_zero c

theorem dat_mono {R'} (hR : R ⊆ R') {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) : Dat F R' A η φ :=
  ⟨h.1, h.2.1.imp id fun ⟨N, a, b, c⟩ => ⟨N, a, b, fun V hV => c V fun ⟨z, hz, e⟩ => hV ⟨z, hR hz, e⟩⟩, h.2.2⟩
theorem dat_off {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) {u} (h1 : ∀ V, u V ∈ Kx _ V) (h2 : ∀ V ∈ R, u V = 1) (g) : φ (g * u) = φ g := by
  by_cases hg : IsAdelicFamily g
  · rcases (eigenCondition_of_formData h).2 with rfl | ⟨-, N, a, b⟩
    · rfl
    · refine a.2.2.1 g u hg fun V => ?_
      by_cases e : V ∈ R
      · rw [h2 V e]; exact cong_one _ _
      · rw [(b V e).1]; exact WhittakerUnfolding.cong_zero (h1 V)
  · rw [h.1 g hg, h.1 _ (by rwa [ad_iff (ad_K h1)])]
theorem single_K {V : P ka K} {u : GL (Fin k) K} (hu : u ∈ Kx k V) (W) : (Pi.mulSingle V u : Fam ka K k) W ∈ Kx k W := by
  by_cases e : W = V
  · subst e; simpa using hu
  · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
theorem dat_K {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) {V} (hV : V ∉ R) {u} (hu : u ∈ Kx _ V) (g) : φ (g * Pi.mulSingle V u) = φ g :=
  dat_off h (single_K hu) (fun W hW => Pi.mulSingle_eq_of_ne (fun e : W = V => hV (e ▸ hW)) _) g
theorem dat_simpleSupercuspidalType (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) :
    ScT False F.v (F.pi F.v) ((psA F F.v).mulShift (F.pi F.v : K)⁻¹)⁻¹ φ := by
  have := simpleSupercuspidalType_of_iwahori_equivariant (E.un _) (WhittakerUnfolding.fr_inv (WhittakerUnfolding.frame_v hF E.p.g1)) (f := φ) fun g u _ hu => by
    rw [← h.2.2.1 g u hu, AddChar.inv_apply, mul_comm (φ _), ← mul_assoc]
    exact ((congrArg (· * _) (WhittakerUnfolding.ps_neg F F.v _)).trans (one_mul _)).symm
  convert this using 1
  ext y; simp
theorem upd (h : Fam ka K k) (V : P ka K) : h = Function.update h V 1 * Pi.mulSingle V (h V) := funext fun W => by
  by_cases e : W = V
  · subst e; simp
  · simp [e]

theorem au_lvl_of_eqM_of_dat (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (hx : x ∉ F.T) {φ : ResidueVectorForm Om x k} (h1 : IsMulVecEquivariant φ) (h2 : ∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ) (ξ) :
    IsLeftRightInvariantOfLevel ⊤ (lvl F x) fun g => φ g ξ := by
  refine ⟨lvl_nn, fun g hg γ _ u hu => ?_⟩
  obtain ⟨N, hN⟩ := exists_isC0_of_ec (eigenCondition_of_formData (h2 ξ))
  have hv := (ne_and_notMem_of_notMem_places hx).1
  obtain ⟨a, b⟩ := iwahori_and_char_ell_eq_one_of_congruence (E.un _) (WhittakerUnfolding.frame_v hF E.p.g1) le_rfl (show Cong F.v 2 (u F.v) by simpa [lvl, hv] using hu F.v)
  have c := fun g => (h2 ξ).2.2.1 g _ a
  rw [show F.ps F.v (_ + _) = 1 from b] at c
  simp only [mul_one] at c
  beta_reduce
  rw [upd u x, ← mul_assoc, h1 _ _ (hu x).1, rm_eq_one_of_cong hF (by simpa [lvl, hv.symm] using hu x), one_mulVec, upd (Function.update u x 1) F.v,
    ← mul_assoc, Function.update_of_ne hv.symm, c]
  refine (dat_off (h2 ξ) (fun V => ?_) (fun V hV => ?_) _).trans (hN.2.1 g hg γ)
  · simp only [Function.update_apply]; split_ifs; exacts [one_mem _, one_mem _, (hu V).1]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hV
    simp only [Function.update_apply]; split_ifs with e1 e2; exacts [rfl, rfl, absurd hV (not_or.2 ⟨e1, e2⟩)]

theorem sph_decomp (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (kt : EigenformDecompositionPremises) {φ : Fam ka K (k + 1) → Om} (h : Dat F {F.v, x} A η φ)
    (hs : ∀ g, ∀ u ∈ Kx _ x, φ (g * Pi.mulSingle x u) = φ g) :
    ∃ (ι : Type) (s : Finset ι) (u : ι → Fam ka K (k + 1) → Om), φ = ∑ j ∈ s, u j ∧ ∀ j, (∃ A', Dat F {F.v} A' η (u j)) ∧ IsCuspidalEigenformOrZero F.sq {F.v, x} A (u j) := by
  rcases h.2.1 with rfl | he
  · exact ⟨Empty, ∅, Empty.elim, rfl, fun j => j.elim⟩
  obtain ⟨N, ⟨a1, a2, a3, a4⟩, -, b⟩ := id he
  have cf : IsFiniteOrderCuspForm (N.erase x) φ := ⟨fun V => by rw [Finsupp.erase_apply]; split_ifs; exacts [le_rfl, a1 V], a2, fun g u hg hu => by
    rw [upd u x, ← mul_assoc, hs _ _ (hu x).1]
    refine a3 g _ hg fun V => ?_
    by_cases e : V = x
    · subst e; simpa using cong_one _ _
    · simpa [e] using hu V, a4⟩
  obtain ⟨n, f, A', c1, c2⟩ := kt.dg ka K Om _ _ _ _ (k + 1) E.fr F.sq _ φ E.sq cf
  have b' : ∀ V, V ∉ ({F.v, x} : Finset (P ka K)) → N V = 0 ∧ EigAt F.sq φ V (A V) := fun V hV => b V fun e => hV (mem_valuationSubring_set_iff.1 e)
  have sub : ∀ V, V ∉ ({F.v, x} : Finset (P ka K)) → V ∉ ({F.v} : Finset (P ka K)) := fun V hV e => hV (by simp at e; simp [e])
  obtain ⟨ι, s, u, u1, u2⟩ := decomp E kt.c0 {F.v} (N := N.erase x) (fun V hV => by
    rw [Finsupp.erase_apply]; split_ifs with e
    · rfl
    · exact (b' V (by simpa [e] using hV)).1) h.1 1 f A' (by simpa using c1) c2
  refine ⟨ι, s, u, u1, fun j => ?_⟩
  obtain ⟨⟨A₁, e1⟩, e2, e3⟩ := u2 j
  refine ⟨⟨A₁, e1.1, eq_zero_or_eigenform_of_eigen_cuspidal E (by simp) (by simpa using ex_off hF hF.2.2.2.2.1) e1, fun g y hy => ?_, fun y g hy => ?_⟩,
    e1.1, e1.2.imp id fun ⟨_, N₁, p, q⟩ => ⟨⟨by omega, φ, he⟩, N₁, p, fun V hV => ⟨(q V (sub V hV)).1, e3 V (sub V hV) _ (b' V hV).2⟩⟩⟩
  · refine (e2 _ _ 1 (fun V hV z => ?_) (fun g => (h.2.2.1 g y hy).trans (one_mul _).symm) g).trans (one_mul _)
    rw [Pi.mulSingle_eq_of_ne (by simpa using hV)]; simp
  · refine (mul_one _).symm.trans (e2 _ 1 _ (fun V hV z => ?_) (fun g => (mul_one _).trans (h.2.2.2 y g hy)) g)
    rw [hy.1 V (by simpa using hV)]; exact WhittakerUnfolding.pw_const_mul_eq_mul_pw_const _ _

theorem degreeClassIntegral_congr {N d} {f f' : Fam ka K k → Om} (e : ∀ g, IsAdelicFamily g → f g = f' g) : DegreeClassIntegral N d f = DegreeClassIntegral N d f' :=
  finsum_congr fun _ => finsum_congr fun hc => by rw [e _ hc.1]

theorem degreeClassIntegral_eq_mul_sum (E : EnF F) (kt : EigenformDecompositionPremises) [Fintype (Lo.κ x.1)] : ∃ c : Om, c ≠ 0 ∧ ∀ (D φ : ResidueVectorForm Om x k) d, (∀ ξ, IsCuspFormWithoutCentralCharacter (lvl F x) fun g => D g ξ) →
    (∀ ξ, IsLeftRightInvariantOfLevel ⊤ (lvl F x) fun g => φ g ξ) → DegreeClassIntegral (lvl F x) d (fun h => ∑ᶠ ξ, D h ξ * φ h ξ) = c * ∑ ξ, NormalisedIntegralInDegree d ((fun g => D g ξ) * fun g => φ g ξ) := by
  obtain ⟨c, c0, hc⟩ := exists_Itg_eq_const_mul_II (k := k + 1) E kt (lvl_nn (F := F) (x := x))
  refine ⟨c, c0, fun D φ d h1 h2 => ?_⟩
  obtain ⟨a, b⟩ := normalisedIntegralInDegree_sum E kt Finset.univ (fun ξ => (fun g => D g ξ) * fun g => φ g ξ) d fun ξ _ => by
    rw [mul_comm]; exact hasFiniteMassInDegree_mul E kt (h2 ξ) (h1 ξ) d
  rw [← b, ← hc d _ ⟨lvl_nn, fun g hg γ hγ u hu => ?_⟩ a]
  · congr 1; funext h; simp [finsum_eq_sum_of_fintype]
  · simp only [Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun ξ _ => congrArg₂ (· * ·) ((au_top_of_isC0_of_adelic_cst E.cst (h1 ξ)).2 g hg γ hγ u hu) ((h2 ξ).2 g hg γ hγ u hu)

theorem Tj_II_comm (E : EnF F) (kt : EigenformDecompositionPremises) {r : ℕ} (f : GL (Fin r) K → Fam ka K k → Om) (d : ℤ) (hf : ∀ c, HasFiniteMassInDegree d (f c)) (j : ℕ) (g) :
    Lo.LocalHeckeOperator₄ x.1 (F.pi x) j (fun c => NormalisedIntegralInDegree d (f c)) g = NormalisedIntegralInDegree d fun h => Lo.LocalHeckeOperator₄ x.1 (F.pi x) j (fun c => f c h) g := by
  have hq := finite_cosets_hasLengthAndIntegralScaledInverse (k := r) E.p.zm (E.loc x).2.choose_spec.1 j
  have e : ∀ W : GL (Fin r) K → Om, Lo.LocalHeckeOperator₄ x.1 (F.pi x) j W g = ∑ c ∈ hq.toFinset, W (g * c.out) := fun W =>
    finsum_mem_eq_finite_toFinset_sum (fun c : GL (Fin r) K ⧸ Kx r x => W (g * c.out)) hq
  simp only [e]
  rw [← (normalisedIntegralInDegree_sum E kt _ (fun c : GL (Fin r) K ⧸ Kx r x => f (g * c.out)) d fun _ _ => hf _).2]
  congr 1; funext h; simp
theorem Tj_const_mul {O : ValuationSubring K} {π : Kˣ} (j : ℕ) (a : Om) (W : GL (Fin k) K → Om) (g) : Lo.LocalHeckeOperator₄ O π j (fun c => a * W c) g = a * Lo.LocalHeckeOperator₄ O π j W g := by
  simp only [Lo.LocalHeckeOperator₄, mul_finsum, finsum_eq_if, mul_ite, mul_zero]
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
