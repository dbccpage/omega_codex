import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
set_option autoImplicit false
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem orbit_fin (v : RamanujanSelberg.Pl F) (ϖ : (v.adicCompletion F)ˣ) (h : RamanujanSelberg.Unif v ϖ) (i : ℕ) (hi : i ≤ n) :
    (MulAction.orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n)).Finite :=
  ((RamanujanSelberg.hkL F n v).2.2.2 ϖ h i hi).1

def satSub (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) (ha : a.card = n) : Submodule ℂ (RamanujanSelberg.G F n → ℂ) where
  carrier := {φ | RamanujanSelberg.Sat v φ a}
  zero_mem' := ⟨ha, fun _ _ _ => rfl, fun ϖ _ i _ g => by simp [RamanujanSelberg.hecke]⟩
  smul_mem' c φ h := ⟨ha, fun k hk g => congrArg (c * ·) (h.2.1 k hk g), fun ϖ hϖ i hi g => by
    have e := h.2.2 ϖ hϖ i hi g
    simp only [RamanujanSelberg.hecke, Pi.smul_apply, smul_eq_mul, finsum_mem_eq_finite_toFinset_sum _ (orbit_fin v ϖ hϖ i hi)] at e ⊢
    rw [← Finset.mul_sum, e]; ring⟩
  add_mem' {φ ψ} h h' := ⟨ha, fun k hk g => by simp [h.2.1 k hk g, h'.2.1 k hk g], fun ϖ hϖ i hi g => by
    have e := h.2.2 ϖ hϖ i hi g
    have e' := h'.2.2 ϖ hϖ i hi g
    simp only [RamanujanSelberg.hecke, finsum_mem_eq_finite_toFinset_sum _ (orbit_fin v ϖ hϖ i hi)] at e e' ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, e, e']; ring⟩

theorem sat_translate {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) (x : RamanujanSelberg.G F n) :
    RamanujanSelberg.Sat v (fun g => φ (x * g)) a :=
  ⟨h.1, fun k hk g => by simp only [← mul_assoc]; exact h.2.1 k hk _, fun ϖ hϖ i hi g => by
    have e := h.2.2 ϖ hϖ i hi (x * g)
    simp only [RamanujanSelberg.hecke, mul_assoc] at e ⊢
    exact e⟩

def cuspSub : Submodule ℂ (RamanujanSelberg.G F n → ℂ) where
  carrier := {φ | Continuous φ ∧ (∀ (γ : GL (Fin n) F) g,
      φ (Matrix.GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) γ * g) = φ g) ∧ (∃ C, ∀ g, ‖φ g‖ ≤ C) ∧
    ∀ i, 0 < i → i < n → ∀ (μ : Measure (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F)) [μ.IsAddHaarMeasure] (D : Set (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F)),
      IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) D μ →
      ∀ g, ∫ x in D, φ (RamanujanSelberg.uni x * g) ∂μ = 0}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, ⟨0, fun _ => by simp⟩, fun i _ _ μ _ D _ g => by simp⟩
  smul_mem' c φ h := ⟨h.1.const_smul c, fun γ g => congrArg (c * ·) (h.2.1 γ g),
    let ⟨C, hC⟩ := h.2.2.1; ⟨‖c‖ * C, fun g => by simpa using mul_le_mul_of_nonneg_left (hC g) (norm_nonneg c)⟩,
    fun i i0 iN μ hμ D hD g => by
      simp only [Pi.smul_apply, integral_smul, h.2.2.2 i i0 iN μ D hD g, smul_zero]⟩
  add_mem' {φ ψ} h h' := ⟨h.1.add h'.1, fun γ g => by simp [h.2.1 γ g, h'.2.1 γ g],
    let ⟨C, hC⟩ := h.2.2.1; let ⟨C', hC'⟩ := h'.2.2.1;
    ⟨C + C', fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩,
    fun i i0 iN μ hμ D hD g => by
      have fin : μ D < ⊤ := ((RamanujanSelberg.sanDom F n i).2 μ μ D D hD hD).2.1
      have int : ∀ f : RamanujanSelberg.G F n → ℂ, Continuous f → (∃ C, ∀ g, ‖f g‖ ≤ C) →
          Integrable (fun x => f (RamanujanSelberg.uni x * g)) (μ.restrict D) := fun f hf ⟨C, hC⟩ => by
        have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.2 fin.ne
        exact ⟨(hf.comp ((RamanujanSelberg.UnipotentRadicalParametrization.uni_cont).mul continuous_const)).measurable.aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (Eventually.of_forall fun x => hC _)⟩
      simp only [Pi.add_apply]
      rw [integral_add (int φ h.1 h.2.2.1) (int ψ h'.1 h'.2.2.1), h.2.2.2 i i0 iN μ D hD g,
        h'.2.2.2 i i0 iN μ D hD g, add_zero]⟩

theorem scalarMatrix_commute₂ (z : (RamanujanSelberg.Ad F)ˣ) (g : RamanujanSelberg.G F n) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem scalarDiagonal_mul₃ (z w : (RamanujanSelberg.Ad F)ˣ) :
    (RamanujanSelberg.blockScalarDiagonal n (z * w) : RamanujanSelberg.G F n) = RamanujanSelberg.blockScalarDiagonal n z * RamanujanSelberg.blockScalarDiagonal n w := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]

theorem scalarDiagonal_one₃ : (RamanujanSelberg.blockScalarDiagonal n (1 : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.G F n) = 1 := by
  have e := scalarDiagonal_mul₃ (F := F) (n := n) 1 1
  rwa [one_mul, left_eq_mul] at e

def cenSub (c : (RamanujanSelberg.Ad F)ˣ → ℂ) : Submodule ℂ (RamanujanSelberg.G F n → ℂ) where
  carrier := {φ | ∀ z g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = c z * φ g}
  zero_mem' := fun z g => by simp
  add_mem' h h' := fun z g => by simp [h z g, h' z g]; ring
  smul_mem' a φ h := fun z g => by simp [h z g]; ring

theorem cen_char {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : ∃ c : (RamanujanSelberg.Ad F)ˣ →* ℂ, φ ∈ cenSub c := by
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 h.ne
  choose c hc using h.cen
  refine ⟨⟨⟨c, ?_⟩, fun z w => ?_⟩, hc⟩
  · have e := hc 1 g0
    rw [scalarDiagonal_one₃, one_mul] at e
    exact mul_right_cancel₀ hg0 (by rw [← e, one_mul])
  · have e := hc (z * w) g0
    rw [scalarDiagonal_mul₃, mul_assoc, hc z, hc w, ← mul_assoc] at e
    exact mul_right_cancel₀ hg0 e.symm

theorem cen_split {ι : Type} (c : ι → (RamanujanSelberg.Ad F)ˣ → ℂ) (φ : ι → RamanujanSelberg.G F n → ℂ) (hφ : ∀ i, φ i ∈ cenSub (c i))
    (P : Submodule ℂ (RamanujanSelberg.G F n → ℂ)) (hP : ∀ ψ ∈ P, ∀ z, (fun g => ψ (RamanujanSelberg.blockScalarDiagonal n z * g)) ∈ P) :
    ∀ (s : Finset ι) (a : ι → ℂ), (∑ i ∈ s, a i • φ i) ≠ 0 → (∑ i ∈ s, a i • φ i) ∈ P →
      ∃ (t : Finset ι) (b : ι → ℂ) (c₀ : (RamanujanSelberg.Ad F)ˣ → ℂ), t ⊆ s ∧ (∑ i ∈ t, b i • φ i) ≠ 0 ∧
        (∑ i ∈ t, b i • φ i) ∈ P ∧ ∀ i ∈ t, b i ≠ 0 → c i = c₀ := by
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro a hne hmem
    by_cases hall : ∀ i ∈ s, ∀ j ∈ s, c i = c j
    · obtain ⟨i, hi⟩ : s.Nonempty := Finset.nonempty_of_sum_ne_zero hne
      exact ⟨s, a, c i, subset_rfl, hne, hmem, fun j hj _ => hall j hj i hi⟩
    · push_neg at hall
      obtain ⟨i, hi, j, hj, hij⟩ := hall
      obtain ⟨z, hz⟩ := Function.ne_iff.1 hij
      have key : ∀ k ∈ s, (∑ l ∈ s.erase k, (a l * (c l z - c k z)) • φ l) =
          (fun g => (∑ l ∈ s, a l • φ l) (RamanujanSelberg.blockScalarDiagonal n z * g)) - c k z • ∑ l ∈ s, a l • φ l := fun k hk => by
        rw [Finset.sum_erase _ (by simp)]
        funext g
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [hφ l z g]; ring
      have both : ∃ k ∈ s, (∑ l ∈ s.erase k, (a l * (c l z - c k z)) • φ l) ≠ 0 := by
        by_contra hc
        push_neg at hc
        have e := (key i hi).symm.trans (hc i hi)
        have e' := (key j hj).symm.trans (hc j hj)
        have e2 : (c i z - c j z) • (∑ l ∈ s, a l • φ l) = 0 := by
          rw [sub_smul, ← sub_eq_zero.1 e, ← sub_eq_zero.1 e', sub_self]
        exact hne ((smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hz))
      obtain ⟨k, hk, hk'⟩ := both
      obtain ⟨t, b, c₀, ht, r⟩ := ih (s.erase k) (Finset.erase_ssubset hk) _ hk'
        (key k hk ▸ P.sub_mem (hP _ hmem z) (P.smul_mem _ hmem))
      exact ⟨t, b, c₀, ht.trans (Finset.erase_subset _ _), r⟩

theorem exists_spherical_cuspForm_of_mem_span {φ ψ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (hψ : ψ ∈ SatakeSpan φ) (h0 : ψ ≠ 0)
    (hv : RamanujanSelberg.Sat v ψ a) : ∃ ψ' : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm ψ' ∧ RamanujanSelberg.Sat v ψ' a ∧
      ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u ψ' b := by
  obtain ⟨m, a0, f, hf⟩ := Submodule.mem_span_set'.1 hψ
  choose c hc using fun i => cen_char (f i).2.2.1
  let P : Submodule ℂ (RamanujanSelberg.G F n → ℂ) := satSub v a hv.1
  obtain ⟨t, b, c₀, -, hne, hmem, hcc⟩ := cen_split (fun i => ⇑(c i)) (fun i => (f i).1) hc P
    (fun χ hχ z => sat_translate hχ _) Finset.univ a0 (hf ▸ h0) (hf ▸ hv)
  have hC : (∑ i ∈ t, b i • (f i).1) ∈ cuspSub := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ ⟨(f i).2.2.1.cont, (f i).2.2.1.inv, (f i).2.2.1.bdd, (f i).2.2.1.cusp⟩
  have hZ : (∑ i ∈ t, b i • (f i).1) ∈ cenSub c₀ := Submodule.sum_mem _ fun i hi => by
    by_cases h : b i = 0
    · rw [h, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _ (hcc i hi h ▸ hc i)
  refine ⟨_, ⟨hC.1, hC.2.1, fun z => ⟨c₀ z, hZ z⟩, hC.2.2.1, hC.2.2.2, hne⟩, hmem, ?_⟩
  filter_upwards [eventually_all.2 fun i => (f i).2.2.2] with u hu d hd
  exact Submodule.sum_mem (satSub u d hd.1) fun i _ => Submodule.smul_mem _ _ (hu i d hd)

end ArtinGaloisProofs.b1_b91
