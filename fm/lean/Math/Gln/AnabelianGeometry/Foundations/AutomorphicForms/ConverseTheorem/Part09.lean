import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.EigenformDecomposition
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {sq : Om}
open scoped Pointwise
def HasFiniteMassInDegree (d : ℤ) (f : Fam ka K k → Om) : Prop := Gd (cG ka ⊤) (AdelicCongruenceSubgroup k 0) (cut d f)
def NormalisedIntegralInDegree (d : ℤ) (f : Fam ka K k → Om) : Om := nm (cG ka ⊤) (AdelicCongruenceSubgroup k 0) (cut d f)

theorem cut_congr {f f' : Fam ka K k → Om} (e : ∀ g, IsAdelicFamily g → f g = f' g) (d : ℤ) : cut d f = cut d f' := funext fun g => by
  unfold cut; split_ifs with h; exacts [e g h.1, rfl]
theorem normalisedIntegralInDegree_congr {f f' : Fam ka K k → Om} (e : ∀ g, IsAdelicFamily g → f g = f' g) (d : ℤ) : NormalisedIntegralInDegree d f = NormalisedIntegralInDegree d f' := by rw [NormalisedIntegralInDegree, cut_congr e, NormalisedIntegralInDegree]
theorem cG_mem {γ : Fam ka K k} (h : γ ∈ cG ka (⊤ : Subgroup (GL (Fin k) K))) : ∃ a, γ = cst a := by
  induction h using Subgroup.closure_induction with
  | mem x hx => obtain ⟨a, -, rfl⟩ := hx; exact ⟨a, rfl⟩
  | one => exact ⟨1, rfl⟩
  | mul x y _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, rfl⟩
  | inv x _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨a⁻¹, rfl⟩
theorem automorphic_mul_level_add (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {N N'} {f f' : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N f) (h' : IsLeftRightInvariantOfLevel ⊤ N' f') : IsLeftRightInvariantOfLevel ⊤ (N + N') (f * f') :=
  ⟨add_nonneg h.1 h'.1, fun g hg γ hγ u hu => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 g hg γ hγ u fun V => cong_mono (E.un V) (le_add_of_nonneg_right h'.1 V) (hu V),
      h'.2 g hg γ hγ u fun V => cong_mono (E.un V) (le_add_of_nonneg_left h.1 V) (hu V)]⟩

variable (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (kt : EigenformDecompositionPremises)
include E
theorem JN_le_JN_zero {N : B.HDiv ka K} (hN : 0 ≤ N) : AdelicCongruenceSubgroup k N ≤ AdelicCongruenceSubgroup k 0 := fun h hh =>
  (((E.p.g0 ka K Om gen K0 om ψ k E.fr).2.2 0 le_rfl).1 h).2 fun V =>
    cong_mono (E.un V) (hN V) ((((E.p.g0 ka K Om gen K0 om ψ k E.fr).2.2 N hN).1 h).1 hh V)

theorem gf_of_isC0 {N} {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) (d : ℤ) : HasFiniteMassInDegree d φ := by
  obtain ⟨a1, a2, a3, a4⟩ := (E.p.g0 ka K Om gen K0 om ψ k E.fr).2.2 N h.1
  have iv := (a4 d φ (au_top_of_isC0_of_adelic_cst E.cst h)).1
  have ne : ∀ g, cut d φ g ≠ 0 → IsAdelicFamily g ∧ IsDeg g d ∧ φ g ≠ 0 := fun g hg => by
    unfold cut at hg; split_ifs at hg with e
    exacts [⟨e.1, e.2, hg⟩, absurd rfl hg]
  have hc : ∀ γ : GL (Fin k) K, (cst γ : Fam ka K k) ∈ cG ka ⊤ := fun γ => Subgroup.subset_closure ⟨γ, trivial, rfl⟩
  refine ⟨AdelicCongruenceSubgroup k N, ⟨JN_le_JN_zero E h.1, a2⟩, iv, ?_, fun g hg => (a3 g (ne g hg).1).1⟩
  let p : Cls N k → DoubleCosetMass.DoubleCosetQuotient₃ (cG ka ⊤) (AdelicCongruenceSubgroup k N) := Quot.map id (by rintro g _ ⟨γ, u, hu, rfl⟩; exact ⟨_, hc γ, u, (a1 u).2 hu, rfl⟩)
  let l : Cls N k → Om := Quot.lift (cut d φ) (by rintro g _ ⟨γ, u, hu, rfl⟩; exact (iv g _ (hc γ) u ((a1 u).2 hu)).symm)
  refine ((E.p.fs ka K Om gen K0 om ψ k E.fr N d).image p).subset fun c hc => ⟨Quot.mk _ (Quot.out c), ?_, Quot.out_eq c⟩
  have := ne _ ((congrArg l (Quot.out_eq (Quot.mk _ (Quot.out c) : Cls N k))).trans_ne hc)
  exact ⟨this.1, this.2.1, φ, h, this.2.2⟩

theorem isDeg_iff_degree_eq {g : Fam ka K k} (hg : IsAdelicFamily g) {d : ℤ} : IsDeg g d ↔ dg g = d := by
  have h := ((E.p.g0 ka K Om gen K0 om ψ k E.fr).1 g g hg hg).2.1
  have h1 : IsDeg g (dg g) := epsilon_spec h.exists
  exact ⟨fun e => h.unique h1 e, fun e => e ▸ h1⟩

theorem exists_level_automorphic_translate {N} {f : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N f) {y} (hy : IsAdelicFamily y) : ∃ N', IsLeftRightInvariantOfLevel ⊤ N' fun g => f (g * y) := by
  obtain ⟨N', n1, -, n3⟩ := (((E.p.g0 ka K Om gen K0 om ψ k E.fr).2.2 N h.1).2.2.1 y hy).2
  refine ⟨N', h.1.trans n1, fun g hg γ hγ u hu => ?_⟩
  beta_reduce
  rw [← h.2 _ (ad_mul hg hy) γ hγ _ (n3 u hu)]; congr 1; group

include kt
theorem hasFiniteMassInDegree_mul {N N'} {f φ : Fam ka K k → Om} (h' : IsLeftRightInvariantOfLevel ⊤ N' f) (h : IsCuspFormWithoutCentralCharacter N φ) (d : ℤ) : HasFiniteMassInDegree d (f * φ) := by
  have := E.fr.2.2.1
  obtain ⟨-, a2, -, a4⟩ := (E.p.g0 ka K Om gen K0 om ψ k E.fr).2.2 N' h'.1
  have := finiteMass_mul_of_invariant kt.m0 kt.lv (gf_of_isC0 E h d) a2 (a4 d f h').1
  unfold HasFiniteMassInDegree
  convert this using 1
  funext g; simp only [cut, Pi.mul_apply]; split_ifs <;> simp [mul_comm]

theorem exists_Itg_eq_const_mul_II {N : B.HDiv ka K} (hN : 0 ≤ N) : ∃ c : Om, c ≠ 0 ∧ ∀ d (f : Fam ka K k → Om), IsLeftRightInvariantOfLevel ⊤ N f → HasFiniteMassInDegree d f → DegreeClassIntegral N d f = c * NormalisedIntegralInDegree d f := by
  have := E.fr.2.2.1
  obtain ⟨-, a2, a3, a4⟩ := (E.p.g0 ka K Om gen K0 om ψ k E.fr).2.2 N hN
  refine ⟨_, Nat.cast_ne_zero.2 a2, fun d f h hf => ?_⟩
  have := fs_up hf kt.lv a2 (a4 d f h).1 fun g hg => (a3 g (by_contra fun e => hg (by simp [cut, e]))).1
  rw [(a4 d f h).2, NormalisedIntegralInDegree, normalisedMass_eq_div_relIndex kt.lv (JN_le_JN_zero E hN) a2 this, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a2)]

theorem normalisedIntegralInDegree_sum {ι : Type} (s : Finset ι) (f : ι → Fam ka K k → Om) (d : ℤ) (h : ∀ i ∈ s, HasFiniteMassInDegree d (f i)) :
    HasFiniteMassInDegree d (∑ i ∈ s, f i) ∧ NormalisedIntegralInDegree d (∑ i ∈ s, f i) = ∑ i ∈ s, NormalisedIntegralInDegree d (f i) := by
  have := E.fr.2.2.1
  have e : cut d (∑ i ∈ s, f i) = ∑ i ∈ s, cut d (f i) := funext fun g => by
    simp only [cut, Finset.sum_apply]; split_ifs <;> simp
  unfold HasFiniteMassInDegree NormalisedIntegralInDegree; rw [e]; exact normalisedMass_sum kt.m0 kt.lv s _ h

theorem normalisedIntegralInDegree_smul {f : Fam ka K k → Om} {d : ℤ} (h : HasFiniteMassInDegree d f) (c : Om) : HasFiniteMassInDegree d (c • f) ∧ NormalisedIntegralInDegree d (c • f) = c * NormalisedIntegralInDegree d f := by
  have := E.fr.2.2.1
  have e : cut d (c • f) = c • cut d f := funext fun g => by
    simp only [cut, Pi.smul_apply]; split_ifs <;> simp
  unfold HasFiniteMassInDegree NormalisedIntegralInDegree; rw [e]; exact nm_smul kt.m0 kt.lv h c

theorem II_add_smul {f f' : Fam ka K k → Om} {d : ℤ} (h : HasFiniteMassInDegree d f) (h' : HasFiniteMassInDegree d f') (c : Om) : NormalisedIntegralInDegree d (f + c • f') = NormalisedIntegralInDegree d f + c * NormalisedIntegralInDegree d f' := by
  have := E.fr.2.2.1
  have e : cut d (f + c • f') = cut d f + cut d (c • f') := funext fun g => by
    simp only [cut, Pi.add_apply]; split_ifs <;> simp
  rw [← (normalisedIntegralInDegree_smul E kt h' c).2]
  unfold NormalisedIntegralInDegree; rw [e]; exact (nm_add kt.m0 kt.lv h (normalisedIntegralInDegree_smul E kt h' c).1).2

theorem normalisedIntegralInDegree_eq_zero {f : Fam ka K k → Om} {d : ℤ} (h : ∀ g, IsAdelicFamily g → IsDeg g d → f g = 0) : NormalisedIntegralInDegree d f = 0 := by
  have := E.fr.2.2.1
  have e : cut d f = 0 := funext fun g => by
    simp only [cut]; split_ifs with e; exacts [h g e.1 e.2, rfl]
  rw [NormalisedIntegralInDegree, e]; exact nm_zero.2

theorem normalisedIntegralInDegree_mul_maximalCompact {f : Fam ka K k → Om} {d : ℤ} (h : HasFiniteMassInDegree d f) {y : Fam ka K k} (hy : ∀ V, y V ∈ Kx k V) : NormalisedIntegralInDegree d (fun g => f (g * y)) = NormalisedIntegralInDegree d f := by
  have := E.fr.2.2.1
  have := normalisedMass_translate kt.m0 kt.lv h y (Or.inl (Subgroup.subset_closure (WhittakerUnfolding.KN_zero_iff_forall_mem_Kx.2 hy)))
  simp only [WhittakerUnfolding.cut_mul (WhittakerUnfolding.ad_K hy) (WhittakerUnfolding.deg_K hy), sub_zero] at this
  exact this

theorem II_sub_deg_mul_central {f : Fam ka K k → Om} {d e : ℤ} (h : HasFiniteMassInDegree d f) {y : Fam ka K k} (hy : IsAdelicFamily y) (he : IsDeg y e) (hz : y ∈ Subgroup.center _) :
    NormalisedIntegralInDegree (d - e) (fun g => f (g * y)) = NormalisedIntegralInDegree d f := by
  have := E.fr.2.2.1
  have := normalisedMass_translate kt.m0 kt.lv h y (Or.inr hz)
  simp only [WhittakerUnfolding.cut_mul hy he] at this
  exact this

theorem II_mul_right_eq_zero {f : Fam ka K k → Om} (h : ∀ d, HasFiniteMassInDegree d f) (h0 : ∀ d, NormalisedIntegralInDegree d f = 0) {y : Fam ka K k} (hy : IsAdelicFamily y) (d : ℤ) :
    NormalisedIntegralInDegree d (fun g => f (g * y)) = 0 := by
  have := E.fr.2.2.1
  have key : ∀ y : Fam ka K k, IsAdelicFamily y → (MulAut.conj y • AdelicCongruenceSubgroup k 0).relIndex (AdelicCongruenceSubgroup k 0) ≠ 0 := fun y hy e => by
    obtain ⟨N', n1, -, n3⟩ := (((E.p.g0 ka K Om gen K0 om ψ k E.fr).2.2 0 le_rfl).2.2.1 y hy).2
    obtain ⟨a1, a2, -⟩ := (E.p.g0 ka K Om gen K0 om ψ k E.fr).2.2 N' n1
    refine a2 (Subgroup.relIndex_eq_zero_of_le_left (fun u hu => ?_) e)
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    exact Subgroup.subset_closure (n3 u ((a1 u).1 hu))
  have := (nm_translate_eq_zero kt.m0 kt.lv (h (d + dg y)) y (key y hy) (key _ (ad_inv hy))).2 (h0 _)
  simp only [WhittakerUnfolding.cut_mul hy ((isDeg_iff_degree_eq E hy).2 rfl), add_sub_cancel_right] at this
  exact this
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
