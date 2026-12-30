import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.Part04
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.DegreeOfRationalElements
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem sum_fiber_eq_zero_of_character_sum_eq_zero (χ : AddChar K Om) (h1 : χ ≠ 1) {ι : Type} (s : Finset ι) (a : ι → K) (w : ι → Om)
    (h : ∀ z, ∑ c ∈ s, χ (a c * z) * w c = 0) (a₀ : K) : ∑ c ∈ s, (if a c = a₀ then w c else 0) = 0 := by
  have li := (linearIndependent_monoidHom (Multiplicative K) Om).comp (fun x : K => (χ.mulShift x).toMonoidHom)
    (AddChar.toMonoidHomEquiv.injective.comp (AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one h1)))
  have := linearIndependent_iff.1 li (∑ c ∈ s, Finsupp.single (a c) (w c)) (by
    funext z
    rw [map_sum, Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h z.toAdd)
    rw [Finsupp.linearCombination_single, mul_comm]
    rfl)
  have e := DFunLike.congr_fun this a₀
  rw [Finsupp.finsetSum_apply] at e
  simpa only [Finsupp.single_apply, Finsupp.zero_apply] using e

variable {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {φ W : Fam ka K (k + 1) → Om}

theorem restrictedWhittakerSum_entry_eq_zero (hw : IsWhittakerFunction₂ om ψ φ W) (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K (k + 1))) {V : P ka K} {y : K} (hy : ψ (om (Pi.single V y)) ≠ 1)
    (j : Fin k) (b : Fin (k + 1)) (hb : b ≤ j.castSucc) (a₀ : K) (p q : GL (Fin (k + 1)) K → Prop) (hp : ∀ x, p x → x ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K)
    (hq : ∀ x, q x ↔ p x ∧ x⁻¹.val j.castSucc b = a₀) (h : ∀ g, IsAdelicFamily g → RestrictedWhittakerSum p W g = 0) (g) (hg : IsAdelicFamily g) : RestrictedWhittakerSum q W g = 0 := by
  let χ : AddChar K Om := ψ.compAddMonoidHom (om.toAddMonoidHom.comp (AddMonoidHom.single (fun _ : P ka K => K) V))
  have hf : (Function.support fun c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K => if p (Quotient.out c) then W (cst (Quotient.out c)⁻¹ * g) else 0).Finite :=
    (hw.2.2 g hg).1.subset fun c hc => by
      have := ite_ne_right_iff.1 hc
      exact ⟨(isMirabolicMatrix_iff_mem_partialUnipotentSubgroup _).2 (partialUnipotentSubgroup_mono j.2 (hp _ this.1)), this.2⟩
  have hbj : b < j.succ := hb.trans_lt Fin.castSucc_lt_succ
  have := sum_fiber_eq_zero_of_character_sum_eq_zero χ (AddChar.ne_one_iff.2 ⟨y, hy⟩) hf.toFinset (fun c => (Quotient.out c)⁻¹.val j.castSucc b)
    (fun c => if p (Quotient.out c) then W (cst (Quotient.out c)⁻¹ * g) else 0) (fun z => by
      choose u hu using fun V' : P ka K => exists_gl_val_eq_one_add_single b j.succ hbj.ne ((Pi.single V z : P ka K → K) V')
      have au : IsAdelicFamily (u : Fam ka K (k + 1)) := (Set.finite_singleton V).subset fun V' h => by
        by_contra e
        have : u V' = 1 := Units.ext (by rw [hu, Pi.single_eq_of_ne e]; simp)
        exact h (this ▸ one_mem _)
      refine Eq.trans ?_ (h _ (adelic_mul au hg))
      refine (finsum_eq_sum_of_support_subset _ (fun c hc => hf.mem_toFinset.2 (right_ne_zero_of_mul hc))).symm.trans (finsum_congr fun c => ?_)
      beta_reduce
      split_ifs with hc'
      swap
      · simp
      have hx := inv_mem (hp _ hc')
      generalize (Quotient.out c)⁻¹ = x at hx
      have up : Up (cst x * u * (cst x)⁻¹ : Fam ka K (k + 1)) := ⟨adelic_mul (adelic_mul (hc x) au) (ConstantExtensionBaseChange.isAdelicFamily_inv₂ (hc x)), fun V' r s hh =>
        conj_mem_partialUnipotentSubgroup_zero hx (u := u V') (fun r s _ h => by
          rw [hu, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply_of_ne, add_zero]
          rintro ⟨rfl, rfl⟩; exact absurd hbj h.not_gt) (fun r s h hs => by
          rw [hu, Matrix.add_apply, Matrix.one_apply_ne h, Matrix.single_apply_of_ne, add_zero]
          rintro ⟨rfl, rfl⟩; simp at hs) r s (Nat.zero_le _) hh⟩
      rw [show cst x * (u * g) = cst x * u * (cst x)⁻¹ * (cst x * g) by group, hw.1 _ _ up (adelic_mul (hc x) hg)]
      congr 1
      show ψ (om (Pi.single V _)) = ψ (om _)
      congr 2
      funext V'
      refine Eq.trans ?_ (superdiagonal_sum_conj_elementary j hx b hb _ (hu V')).symm
      by_cases e : V' = V
      · subst e; simp only [Pi.single_eq_same]
      · simp only [Pi.single_eq_of_ne e, mul_zero]) a₀
  rw [← this]
  refine Eq.trans (finsum_congr fun c => ?_) (finsum_eq_sum_of_support_subset _ (fun c hc => hf.mem_toFinset.2 (ite_ne_right_iff.1 hc).2))
  rw [← ite_and]
  exact if_congr ((hq _).trans and_comm) rfl rfl

theorem restrictedWhittakerSum_descend_eq_zero (hw : IsWhittakerFunction₂ om ψ φ W) (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K (k + 1))) {V : P ka K} {y : K} (hy : ψ (om (Pi.single V y)) ≠ 1)
    (j : Fin k) (h : ∀ g, IsAdelicFamily g → RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K) W g = 0) (g) (hg : IsAdelicFamily g) : RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) j K) W g = 0 := by
  have : ∀ T : Finset (Fin (k + 1)), (∀ b ∈ T, b ≤ j.castSucc) → ∀ g, IsAdelicFamily g → RestrictedWhittakerSum (fun x => x ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K ∧
      ∀ b ∈ T, x⁻¹.val j.castSucc b = if j.castSucc = b then 1 else 0) W g = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using h
    | insert b T _ ih =>
      intro hT
      refine restrictedWhittakerSum_entry_eq_zero hw hc hy j b (hT b (Finset.mem_insert_self _ _)) (if j.castSucc = b then 1 else 0) _ _ (fun _ h => h.1) (fun x => ?_)
        (ih fun b hb => hT b (Finset.mem_insert_of_mem hb))
      rw [Finset.forall_mem_insert]; tauto
  rw [← this (Finset.Iic j.castSucc) (fun b hb => Finset.mem_Iic.1 hb) g hg]
  congr 1
  funext x
  refine propext ⟨fun hx => ⟨partialUnipotentSubgroup_mono (Nat.le_succ _) hx, fun b hb => inv_mem hx _ b le_rfl (Finset.mem_Iic.1 hb)⟩, fun hx => inv_mem_iff.1 fun a b ha hb => ?_⟩
  rcases ha.eq_or_lt with e | e
  · obtain rfl : a = j.castSucc := Fin.ext e.symm
    exact hx.2 b (Finset.mem_Iic.2 hb)
  · exact inv_mem hx.1 a b e hb

theorem whittaker_uniqueness_of_parts : F2 → B0 → WhittakerFunctionUniqueness₂ := by
  intro f2 _ ka K Om _ _ _ _ gen K0 om ψ k fr φ W φ' W' hw
  have := fr.1
  have hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K (k + 1)) := ConstantExtensionBaseChange.isAdelicFamily_const fr.2.1
  refine ⟨fun h0 => ?_, fun c hw' => ⟨fun n g hn hg => ?_, fun g hg => ?_, fun g hg => ?_⟩, fun h hh => ⟨fun n g hn hg => ?_, fun g hg => ?_, fun g hg => ?_⟩⟩
  · obtain ⟨V, y, hy⟩ := exists_local_character_ne_one adelicFourier_mean_holds f2 fr
    have : ∀ g, IsAdelicFamily g → RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) 0 K) W g = 0 := by
      refine Nat.decreasingInduction (motive := fun j _ => ∀ g, IsAdelicFamily g → RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) j K) W g = 0)
        (fun j hj ih => restrictedWhittakerSum_descend_eq_zero hw hc hy ⟨j, hj⟩ ih) (fun g hg => ?_) (Nat.zero_le k)
      rw [← h0 g hg, (hw.2.2 g hg).2]
      refine finsum_congr fun c => ?_
      rw [finsum_eq_if]
      exact if_congr (isMirabolicMatrix_iff_mem_partialUnipotentSubgroup _).symm rfl rfl
    funext g
    by_cases hg : IsAdelicFamily g
    swap
    · exact hw.2.1 g hg
    have e := this g hg
    unfold RestrictedWhittakerSum at e
    rw [← unipotent_eq_partialUnipotentSubgroup_zero] at e
    obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ (k + 1) K) 1
    rw [finsum_eq_single _ (QuotientGroup.mk 1), hν, one_mul, if_pos ν.2,
      hw.1 _ g ⟨hc _, fun _ a b => (unipotent_eq_partialUnipotentSubgroup_zero.le (inv_mem ν.2)) a b (Nat.zero_le _)⟩ hg] at e
    · exact (mul_eq_zero.1 e).resolve_left (ψ.val_isUnit _).ne_zero
    intro c hc
    refine if_neg fun h => hc ?_
    rw [← QuotientGroup.out_eq' c, QuotientGroup.eq]
    simpa using h
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw.1 n g hn hg, hw'.1 n g hn hg]; ring
  · simp [hw.2.1 g hg, hw'.2.1 g hg]
  · obtain ⟨a, b⟩ := hw.2.2 g hg
    obtain ⟨a', b'⟩ := hw'.2.2 g hg
    refine ⟨(a.union a').subset fun x hx => ?_, ?_⟩
    · by_cases e : W (cst (Quotient.out x)⁻¹ * g) = 0
      · exact Or.inr ⟨hx.1, by simpa [e] using hx.2⟩
      · exact Or.inl ⟨hx.1, e⟩
    · simp only [finsum_eq_if] at b b' ⊢
      rw [Pi.add_apply, Pi.smul_apply, b, b', smul_finsum, ← finsum_add_distrib]
      · refine finsum_congr fun x => ?_
        split_ifs <;> simp
      · exact a.subset fun x hx => ite_ne_right_iff.1 (right_ne_zero_of_smul hx)
      · exact a'.subset fun x hx => ite_ne_right_iff.1 hx
  · simp only [mul_assoc]; exact hw.1 n _ hn (adelic_mul hg hh)
  · exact hw.2.1 _ fun e => hg (by simpa using adelic_mul e (ConstantExtensionBaseChange.isAdelicFamily_inv₂ hh))
  · simp only [mul_assoc]; exact hw.2.2 _ (adelic_mul hg hh)
end PadicSections.G.FunctionFieldLanglands.B2
