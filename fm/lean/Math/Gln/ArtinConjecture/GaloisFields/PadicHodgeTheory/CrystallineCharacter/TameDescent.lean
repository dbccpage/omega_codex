import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TypesByRanks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
set_option autoImplicit false
set_option linter.unusedVariables false

open PadicHodge
open scoped Matrix

noncomputable section
namespace ArtinGaloisProofs.TameCrystallineCharacter
variable {p : ℕ} [Fact p.Prime]

theorem norm_one_of_near {x : Qp p} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne)]
  rw [norm_one]; exact max_eq_right h.le

theorem pow_near {x : Qp p} (h : ‖x - 1‖ < 1) (i : ℕ) : ‖x ^ i - 1‖ < 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : x ^ (i + 1) - 1 = x ^ i * (x - 1) + (x ^ i - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
    rw [norm_mul, norm_pow, norm_one_of_near h, one_pow, one_mul]; exact h

theorem sum_near {x : Qp p} (h : ‖x - 1‖ < 1) (m : ℕ) : ‖∑ i ∈ Finset.range m, (x ^ i - 1)‖ < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih (pow_near h m))

theorem natCast_norm {m : ℕ} (hm : Nat.Coprime m p) : ‖(m : Qp p)‖ = 1 := by
  have e : (m : Qp p) = ((m : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [e, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  exact hm.symm

theorem root_one {x : Qp p} {m : ℕ} (hm : Nat.Coprime m p) (h1 : x ^ m = 1) (h2 : ‖x - 1‖ < 1) : x = 1 := by
  have key : (x - 1) * (∑ i ∈ Finset.range m, x ^ i) = 0 := by
    rw [mul_comm, geom_sum_mul, h1, sub_self]
  have hs : (∑ i ∈ Finset.range m, x ^ i) = (m : Qp p) + ∑ i ∈ Finset.range m, (x ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have hn : ‖∑ i ∈ Finset.range m, x ^ i‖ = 1 := by
    rw [hs, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [natCast_norm hm]; exact (sum_near h2 m).ne'),
      natCast_norm hm]
    exact max_eq_left (sum_near h2 m).le
  have h0 : (∑ i ∈ Finset.range m, x ^ i) ≠ 0 := fun e => by rw [e, norm_zero] at hn; exact zero_ne_one hn
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right h0)

theorem pow_relIndex {G M : Type} [Group G] [CommGroup M] (K K' : Subgroup G) (hle : K' ≤ K) (θ : G → M)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a * θ b) (h1 : ∀ g ∈ K', θ g = 1) :
    ∀ g ∈ K, θ g ^ K'.relIndex K = 1 := by
  have one : θ 1 = 1 := by
    have := hmul 1 K.one_mem 1 K.one_mem
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  let T : K →* M := { toFun := fun g => θ g, map_one' := one, map_mul' := fun a b => hmul a a.2 b b.2 }
  have hle' : K'.subgroupOf K ≤ T.ker := fun g hg => h1 g hg
  intro g hg
  have hd : T.ker.index ∣ K'.relIndex K := Subgroup.index_dvd_of_le hle'
  have hm : (⟨g, hg⟩ : K) ^ T.ker.index ∈ T.ker := Subgroup.pow_index_mem _ _
  have e : θ g ^ T.ker.index = 1 := by
    have := (MonoidHom.mem_ker).1 hm
    rw [map_pow] at this
    exact this
  obtain ⟨c, hc⟩ := hd
  rw [hc, pow_mul, e, one_pow]

theorem ch1_00 (χ : Γ p → (Qp p)ˣ) (g : Γ p) : (SemistableCompatibility.ch1 χ g).val 0 0 = χ g := by
  simp [SemistableCompatibility.ch1, dgL]

theorem ch1_mul_00 {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (h : IsRepL H (SemistableCompatibility.ch1 χ)) :
    ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b := fun a ha b hb => by
  have e := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (h.2.1 a ha b hb)
  simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ch1_00] at e
  exact Units.ext (by rw [Units.val_mul]; exact e)

theorem ch1_eq_one {χ : Γ p → (Qp p)ˣ} {g : Γ p} (h : χ g = 1) : SemistableCompatibility.ch1 χ g = 1 := by
  apply Units.ext
  ext i j; fin_cases i; fin_cases j
  simp [SemistableCompatibility.ch1, dgL, h]

theorem crys_of_tame (H H' I : Subgroup (Γ p)) (ψ χ : Γ p → (Qp p)ˣ) (hle : H' ≤ H)
    (hI : ∀ g, g ∈ I ↔ Deg g 0 0) (hidx : Nat.Coprime ((I ⊓ H').relIndex (I ⊓ H)) p)
    (hr : IsRepL H (SemistableCompatibility.ch1 ψ)) (hc : Crys H' (SemistableCompatibility.ch1 ψ)) (hχ : Crys H (SemistableCompatibility.ch1 χ))
    (hT : ∀ γ, ∃ a : ℤ, HasHT H (SemistableCompatibility.ch1 ψ) γ {a} ∧ HasHT H (SemistableCompatibility.ch1 χ) γ {a})
    (hn : ∀ g ∈ H, Deg g 0 0 → ‖((ψ g : (Qp p)ˣ) : Qp p) - 1‖ < 1)
    (hnχ : ∀ g ∈ H, Deg g 0 0 → ‖((χ g : (Qp p)ˣ) : Qp p) - 1‖ < 1) : Crys H (SemistableCompatibility.ch1 ψ) := by
  have hL := PadicHodge.local_admissibility_laws p
  have o' : IsOpen (H' : Set (Γ p)) := hc.1.1
  have hχ' : Crys H' (SemistableCompatibility.ch1 χ) :=
    (hL.res 1 H H' _ _ 1 1 o' (by simpa using fun g hg => hle hg) (by simp)).1 hχ
  have hχi : Crys H' (SemistableCompatibility.ch1 χ⁻¹) := EichlerShimuraIwahori.CrystallineCharacterProducts.crys_inv hχ'
  have htψ : IsHodgeTateLocal H (SemistableCompatibility.ch1 ψ) := ⟨hr, fun γ => by
    obtain ⟨a, h1, -⟩ := hT γ
    exact ⟨{a}, by simp, h1⟩⟩
  have htχ : IsHodgeTateLocal H (SemistableCompatibility.ch1 χ) := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ hχ)
  have Rψ := (SemistableCompatibility.RestrictedTypeWeight.localConditions_restrict_subgroup hL o' hle).2.2.2 htψ
  have Rχ := (SemistableCompatibility.RestrictedTypeWeight.localConditions_restrict_subgroup hL o' hle).2.2.2 htχ
  have hτ : ∀ g ∈ H', (SemistableCompatibility.ch1 χ⁻¹ g).val = (SemistableCompatibility.ch1 χ g)⁻¹.valᵀ := fun g _ => by
    show Matrix.diagonal _ = (Matrix.diagonal _)ᵀ
    rw [Matrix.diagonal_transpose]; rfl
  have D := hL.dual 1 H' (SemistableCompatibility.ch1 χ) (SemistableCompatibility.ch1 χ⁻¹) hτ
  have φT : ∀ γ, HasHT H' (SemistableCompatibility.ch1 fun g => ψ g * χ⁻¹ g) γ {0} := fun γ => by
    obtain ⟨a, h1, h2⟩ := hT γ
    have a1 := (Rψ.2 γ {a}).1 h1
    have a2 := (D.2.2 Rχ.1).2 γ {a} ((Rχ.2 γ {a}).1 h2)
    simp only [Multiset.map_singleton] at a2
    have := (SemistableCompatibility.ConjugationStepCharacters.chr_mul hL hc hχi (γ := γ) (a := a) (b := -a)).2 a1 a2
    rwa [add_neg_cancel] at this
  have φc := (SemistableCompatibility.ConjugationStepCharacters.chr_mul hL hc hχi (γ := 1) (a := 0) (b := 0)).1
  have u1 : ∀ g ∈ H', Deg g 0 0 → ψ g * (χ g)⁻¹ = 1 := fun g hg hd => by
    have := PhiModuleTheory.P.WeightZeroCharacterUnramified.unr_one φc φT hg hd
    rw [ch1_00] at this
    exact Units.ext (by simpa using this)
  let θ : Γ p → (Qp p)ˣ := fun g => ψ g * (χ g)⁻¹
  have mψ := ch1_mul_00 hr
  have mχ := ch1_mul_00 hχ.1
  have hmul : ∀ a ∈ I ⊓ H, ∀ b ∈ I ⊓ H, θ (a * b) = θ a * θ b := fun a ha b hb => by
    simp only [θ, mψ a ha.2 b hb.2, mχ a ha.2 b hb.2, mul_inv]
    ac_rfl
  have hpow := pow_relIndex (I ⊓ H) (I ⊓ H') (inf_le_inf_left _ hle) θ hmul
    (fun g hg => u1 g hg.2 ((hI g).1 hg.1))
  have t1 : ∀ g ∈ H, Deg g 0 0 → θ g = 1 := fun g hg hd => by
    have hgI : g ∈ I ⊓ H := ⟨(hI g).2 hd, hg⟩
    have e1 := hpow g hgI
    have near : ‖((θ g : (Qp p)ˣ) : Qp p) - 1‖ < 1 := by
      have n1 := hn g hg hd
      have n2 := hnχ g hg hd
      have c1 : ‖((χ g : (Qp p)ˣ) : Qp p)‖ = 1 := norm_one_of_near n2
      have e : ((θ g : (Qp p)ˣ) : Qp p) - 1 =
          (((ψ g : (Qp p)ˣ) : Qp p) - 1 - (((χ g : (Qp p)ˣ) : Qp p) - 1)) * (((χ g)⁻¹ : (Qp p)ˣ) : Qp p) := by
        simp only [θ, Units.val_mul]
        rw [sub_sub_sub_cancel_right, sub_mul, Units.mul_inv]
      have ci : ‖(((χ g)⁻¹ : (Qp p)ˣ) : Qp p)‖ = 1 := by
        rw [Units.val_inv_eq_inv_val, norm_inv, c1, inv_one]
      rw [e, norm_mul, ci, mul_one]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt n1 ?_)
      rwa [norm_neg]
    have := root_one hidx (by rw [← Units.val_pow_eq_pow_val, e1, Units.val_one]) near
    exact Units.ext (by rw [this, Units.val_one])
  have hθr : IsRepL H (SemistableCompatibility.ch1 (ψ * χ⁻¹)) :=
    EichlerShimuraIwahori.CharacterRankOneMatrices.rep_mul H ψ χ⁻¹ hr (EichlerShimuraIwahori.CharacterRankOneMatrices.rep_inv H χ hχ.1)
  have hθc : Crys H (SemistableCompatibility.ch1 (ψ * χ⁻¹)) :=
    (hL.unr 1 H _ hθr fun g hg hd => ch1_eq_one (t1 g hg hd)).1
  have fin := (SemistableCompatibility.ConjugationStepCharacters.chr_mul hL hθc hχ (γ := 1) (a := 0) (b := 0)).1
  have e : (fun g => (ψ * χ⁻¹) g * χ g) = ψ := by
    funext g; simp
  rwa [e] at fin

end ArtinGaloisProofs.TameCrystallineCharacter
