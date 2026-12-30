import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedDescent
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped Classical Matrix TensorProduct
open Ideal

namespace PadicHodge.V
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n}

theorem cont_Z (h : IsRepL H ρ) (hu : ∀ g ∈ H, Deg g 0 0 → ρ g = 1) (k : ℕ) :
    ∃ f, ∀ g ∈ H, g ∈ FiniteFieldFixingSubgroup p f → ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ‖(p : ℂ_[p])‖ ^ k := by
  have o : IsOpen {M : Matrix (Fin n) (Fin n) (Qp p) | ∀ i j, ‖(M - 1) i j‖ < ‖(p : ℂ_[p])‖ ^ k} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by simp only [Matrix.sub_apply]; fun_prop) continuous_const
  obtain ⟨f, hf⟩ := exists_Zf_inter_subset_of_isOpen h.1 (h.2.2.isOpen_inter_preimage h.1 o) fun g hg d =>
    ⟨hg, fun i j => by simpa [hu g hg d] using pow_pos norm_p_padicComplex_pos k⟩
  exact ⟨f, fun g a b i j => ((hf g a b).2 i j).le⟩

theorem semilinear_action_integersTensorAinf {E : PadicCoeffField p} {r : Γ p → GL (Fin n) (OE E)} (h : IsRepL H (toL r)) {N : Subgroup (Γ p)} (le : N ≤ H) :
    Act (fun g : N => (coeffTensorMap (OE E) (σA g.1)).toRingHom) fun g => (r g).val.map (algebraMap _ (IntegersTensorAinf E)) where
  mul a b x := (O.coeffTensorMap_comm (f := σA a.1) (g := σA b.1) (f' := σA (a.1 * b.1)) (g' := AlgHom.id _ _)
    (fun y => (σA_mul _ _ y).symm) x).symm ▸ by simp [coeffTensorMap]
  hom a b := by
    rw [← Matrix.map_mul]
    congr 1
    refine Matrix.map_injective (f := (OE E).val) Subtype.val_injective ?_
    exact (congrArg Units.val (h.2.1 a (le a.2) b (le b.2))).trans Matrix.map_mul.symm
  fix a b := Matrix.ext fun i j => (coeffTensorMap (OE E) (σA a.1)).commutes _

theorem adm_int (h : IsRepL H ρ) (hi : IsIntegralRepOn H ρ) (hu : ∀ g ∈ H, Deg g 0 0 → ρ g = 1) :
    Adm σA H ρ ∧ ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E := by
  obtain ⟨f, hf⟩ := cont_Z h hu 1
  obtain ⟨E₀, fd, h0⟩ := exists_finite_field_surjects_frobenius_fixed (p := p) f
  obtain ⟨E, r, le, fe, hr⟩ := (trans p).fld n H ρ h hi E₀ fd
  have hv : ∀ g ∈ H, ∀ i j, (ρ g).val i j = (r g).val i j := fun g hg i j => by rw [← hr g hg]; rfl
  refine ⟨?_, E, fe, fun g hg i j => hv g hg i j ▸ ((r g).val i j).2.1⟩
  have h' : IsRepL H (toL r) := ⟨h.1, fun a ha b hb => by
    rw [hr _ ha, hr _ hb, hr _ (mul_mem ha hb), h.2.1 a ha b hb], h.2.2.congr fun g hg => by simp only [hr g hg]⟩
  have dv : ∀ k, ∀ g ∈ H, (∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ‖(p : ℂ_[p])‖ ^ k) →
      DvdEntries₂ (algebraMap (OE E) (IntegersTensorAinf E) p ^ k) ((r g).val.map (algebraMap _ (IntegersTensorAinf E)) - 1) := fun k g hg a i j => by
    have := map_dvd (algebraMap _ (IntegersTensorAinf E)) ((p_pow_dvd_integers_iff_norm_le E k (((r g).val - 1) i j)).2 (by
      convert a i j using 2
      simp only [Matrix.sub_apply, hv g hg, Matrix.one_apply]
      split_ifs <;> rfl))
    rw [map_pow, Matrix.sub_apply, map_sub] at this
    rw [Matrix.sub_apply, ← Matrix.map_one _ (map_zero (algebraMap (OE E) (IntegersTensorAinf E))) (map_one _)]
    exact this
  have := O.isAdicComplete_TO_span_of_dvd_p (E := E) (a := p) dvd_rfl (by simpa [npQ] using norm_p_lt (p := p))
  have := fun m => Fintype.ofFinite ((H ⊓ FiniteFieldFixingSubgroup p f :) ⧸ (FiniteFieldFixingSubgroup p m).subgroupOf (H ⊓ FiniteFieldFixingSubgroup p f))
  obtain ⟨W, hW⟩ := approx (semilinear_action_integersTensorAinf h' (inf_le_left : H ⊓ FiniteFieldFixingSubgroup p f ≤ H)) (algebraMap (OE E) (IntegersTensorAinf E) p)
    (fun g => (coeffTensorMap (OE E) (σA g.1)).commutes _) (fun m => (FiniteFieldFixingSubgroup p m).subgroupOf _)
    (fun _ _ e _ hg => Zf_antitone e hg)
    (fun m => by
      obtain ⟨x, x1, x2⟩ := ex_tr (H ⊓ FiniteFieldFixingSubgroup p f) m
      refine ⟨O.iT E x, fun z hz => congrArg (O.iT E) (x1 z hz), ?_⟩
      rw [← map_one (O.iT E), ← x2, map_sum]; rfl)
    (fun k => (cont_Z h hu k).imp fun _ a z hz => dv k _ z.2.1 (a _ z.2.1 hz))
    fun g => pow_one (algebraMap (OE E) (IntegersTensorAinf E) p) ▸ dv 1 _ g.2.1 (hf _ g.2.1 g.2.2)
  have := Fintype.ofFinite (SpecialFibreComponents E)
  obtain ⟨W', hW'⟩ := desc (semilinear_action_integersTensorAinf h' le_rfl) (fun g => (Matrix.GeneralLinearGroup.map (algebraMap _ _) (r g)).isUnit)
    (O.eps (E := E)) completeOrthogonalIdempotents_specialFibre (fun g j => σ_eps g.1 j) W fun g ψ e => hW ⟨g.1, g.2, fun β hβ => by
      obtain ⟨a, rfl⟩ := h0 E le ψ β hβ
      exact DFunLike.congr_fun e a⟩
  let F : IntegersTensorAinf E →ₐ[ℤ_[p]] Qp p ⊗[ℤ_[p]] Ainf p := Algebra.TensorProduct.map (OE E).val (AlgHom.id _ _)
  have hF : ∀ g x, F (coeffTensorMap (OE E) (σA g) x) = algClosureTensorMap (σA g) (F x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a b => rfl
  refine ⟨Matrix.GeneralLinearGroup.map F.toRingHom W', fun g hg => ?_⟩
  have := congrArg (·.map F) (hW' ⟨g, hg⟩)
  simp only [ac, Matrix.map_mul] at this
  refine Eq.trans (congrArg₂ (· * ·) (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => (hF g _).symm)) this
  rw [Matrix.map_apply, hv g hg]; rfl

theorem adm_A (h : IsRepL H ρ) (hu : ∀ g ∈ H, Deg g 0 0 → ρ g = 1) : Adm σA H ρ ∧
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ u ∈ U, ∀ g ∈ H, (ρ g).val.map u = (ρ g).val := by
  obtain ⟨X, hX⟩ := exists_lat h
  obtain ⟨⟨W, hW⟩, E, fe, hE⟩ := adm_int (W.rep_res (s := 1) (X := X) h.1 (by simp) (by simp) h) hX
    fun g hg d => by simp [hu g hg d]
  have e : ∀ g, (ρ g).val = X⁻¹.val * (X * ρ g * X⁻¹).val * X⁻¹⁻¹.val := fun g => by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
  refine ⟨⟨Matrix.GeneralLinearGroup.map (algebraMap _ _) X⁻¹ * W, fun g hg => ?_⟩, ?_⟩
  · have := hW g hg
    have h1 : (X⁻¹.val.map (algebraMap _ (Qp p ⊗[ℤ_[p]] Ainf p))).map (algClosureTensorMap (σA g)) = X⁻¹.val.map (algebraMap _ _) :=
      Matrix.ext fun i j => (algClosureTensorMap (σA g)).commutes _
    change act σA ρ g (X⁻¹.val.map (algebraMap _ _) * W.val) = X⁻¹.val.map (algebraMap _ _) * W.val
    conv_rhs => rw [← this]
    rw [act, act, Matrix.map_mul, h1, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Units.val_mul, ← Units.val_mul]
    congr 3; group
  · obtain ⟨U, u1, u2⟩ := open_fin (P := fun (z : Fin n × Fin n) u =>
      u (X.val z.1 z.2) = X.val z.1 z.2 ∧ u (X⁻¹.val z.1 z.2) = X⁻¹.val z.1 z.2) fun z => by
        obtain ⟨A, a1, a2⟩ := G.open_stab (X.val z.1 z.2)
        obtain ⟨B, b1, b2⟩ := G.open_stab (X⁻¹.val z.1 z.2)
        exact ⟨A ⊓ B, a1.inter b1, fun g hg => ⟨a2 g hg.1, b2 g hg.2⟩⟩
    obtain ⟨B, b1, b2⟩ := G.open_fix E
    refine ⟨U ⊓ B, u1.inter b1, fun u hu g hg => ?_⟩
    rw [e g, Matrix.map_mul, Matrix.map_mul, inv_inv]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (Matrix.ext fun i j => (u2 u hu.1 (i, j)).2)
      (Matrix.ext fun i j => b2 u hu.2 _ (hE g hg i j))) (Matrix.ext fun i j => (u2 u hu.1 (i, j)).1)

def thQ (δ : Γ p) : Qp p ⊗[ℤ_[p]] Ainf p →ₐ[ℤ_[p]] ℂ_[p] := Algebra.TensorProduct.productMap
  ⟨(G.cA.comp (δ : Qp p →ₐ[ℚ_[p]] Qp p)).toRingHom, fun a => (G.cA.comp (δ : Qp p →ₐ[ℚ_[p]] Qp p)).commutes a⟩
  ⟨(𝓞_ℂ_[p]).subtype.comp (θ p), θ_alg⟩
theorem thetaTensor_tmul (δ : Γ p) (a b) : thQ δ (a ⊗ₜ b) = G.cA (δ a) * θ p b := rfl
theorem exists_isOpen_thetaTensor_galois (δ : Γ p) (x) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, thQ δ (algClosureTensorMap (σA g) x) = σC g (thQ δ x) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊤, isOpen_univ, by simp⟩
  | add x y a b =>
    obtain ⟨A, a1, a2⟩ := a
    obtain ⟨B, b1, b2⟩ := b
    exact ⟨A ⊓ B, a1.inter b1, fun g hg => by simp only [map_add, a2 g hg.1, b2 g hg.2]⟩
  | tmul a b =>
    refine (G.open_stab (δ a)).imp fun U h => ⟨h.1, fun g hg => ?_⟩
    rw [show algClosureTensorMap (σA g) (a ⊗ₜ b) = a ⊗ₜ σA g b from rfl, thetaTensor_tmul, thetaTensor_tmul, map_mul, θ_σA,
      show σC g (G.cA (δ a)) = G.cA (g (δ a)) from σC_coe g _, h.2 g hg]
    rfl

theorem _root_.PadicHodge.crystalline_weight_zero_of_unramified (p : ℕ) [Fact p.Prime] : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), IsRepL H ρ →
    (∀ g ∈ H, Deg g 0 0 → ρ g = 1) → Crys H ρ ∧ ∀ γ, HasHT H ρ γ (Multiset.replicate n 0) := by
  intro n H ρ h hu
  obtain ⟨hA, U, u1, u2⟩ := adm_A h hu
  refine ⟨⟨h, W.IsAdmissibleOver.map (σ := fun g => algClosureTensorMap (σA g)) (σ' := fun g => algClosureTensorMap (σB g))
    (coeffTensorMap (Qp p) (W.cB.comp W.aC)) (fun g x => ?_) hA⟩, fun γ => ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a b =>
      exact congrArg (a ⊗ₜ ·) ((W.extendBcris_acrisToBcris (good_σ g) _).trans (congrArg _ (W.eA_aC_eq_aC_map _ b))).symm
  · obtain ⟨V, hV⟩ := hA
    obtain ⟨A, a1, a2⟩ := open_fin fun z : Fin n × Fin n => exists_isOpen_thetaTensor_galois γ⁻¹ (V.val z.1 z.2)
    have := G.hasHT_of_invariant_columns γ h.1 h.2.1 u1 u2 (H' := H ⊓ A) (h.1.inter a1) inf_le_left (V.val.map (thQ γ⁻¹))
      (Matrix.GeneralLinearGroup.map (thQ γ⁻¹).toRingHom V).isUnit (fun _ => 0) fun g hg l => funext fun i => by
        have := congrArg (fun M => thQ γ⁻¹ (M i l)) (hV g hg.1)
        simp only [act, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply] at this
        simp only [G.twistedSemilinearAction, zpow_zero, one_smul, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.map_apply, ← this]
        exact Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·)
          (by rw [Algebra.TensorProduct.algebraMap_apply, thetaTensor_tmul]; simp) (a2 g hg.2 (k, l)).symm
    simpa using this
end
end PadicHodge.V
end
section

open scoped Classical Matrix TensorProduct

namespace PadicHodge.V
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nontrivial_bmaxInvT : Nontrivial (W.BmaxInvertT p ℤ_[p]) :=
  have := (G.bdRPlus_inclusion_injective (p := p) G.coef_padicInt₂).nontrivial
  have := (io (p := p) G.coef_padicInt₂).domain_nontrivial
  (W.bT_injective G.coef_padicInt₂).nontrivial
theorem D_inj : Function.Injective (algebraMap (BdRPlus p) (BdR p)) :=
  have := G.D_loc (p := p)
  IsLocalization.injective (M := Submonoid.powers (G.xiBdRPlus p)) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors G.xB_ne_zero)
theorem nontrivial_Bcris : Nontrivial (Bcris p) :=
  have := nontrivial_bmaxInvT (p := p)
  (W.βT (p := p) ℤ_[p]).toRingHom.domain_nontrivial
theorem nontrivial_Bst : Nontrivial (Bst p) :=
  have := nontrivial_Bcris (p := p)
  inferInstance
theorem nontrivial_BdR : Nontrivial (BdR p) := D_inj.nontrivial

theorem algebraMap_padicInt_bcris_injective : Function.Injective (algebraMap ℤ_[p] (Bcris p)) :=
  have := nontrivial_bmaxInvT (p := p)
  (injective_iff_map_eq_zero _).2 fun a h => by_contra fun h0 =>
    ((isUnit_bmaxPlus_padicInt_of_ne_zero (A := ℤ_[p]) h0).map (W.bT p ℤ_[p])).ne_zero
      (((W.βT ℤ_[p]).commutes a).symm.trans (by rw [h, map_zero]))
theorem algebraMap_padicInt_bst_injective : Function.Injective (algebraMap ℤ_[p] (Bst p)) := Polynomial.C_injective.comp algebraMap_padicInt_bcris_injective
theorem algebraMap_padicInt_bdR_injective : Function.Injective (algebraMap ℤ_[p] (BdR p)) := fun a b h => by
  have h1 : G.qD p a = G.qD p b := by rw [G.qD_eq_aD_algebraMap, G.qD_eq_aD_algebraMap]; exact D_inj h
  exact Subtype.ext ((G.qD p).injective h1)
theorem nontrivial_padicAlgClosure_tensor {B : Type} [CommRing B] [Algebra ℤ_[p] B] (h : Function.Injective (algebraMap ℤ_[p] B)) :
    Nontrivial (Qp p ⊗[ℤ_[p]] B) :=
  (Algebra.TensorProduct.includeLeft_injective (S := ℤ_[p]) h).nontrivial
theorem nontrivial_tens : Nontrivial (Qp p ⊗[ℤ_[p]] Bcris p) ∧ Nontrivial (Qp p ⊗[ℤ_[p]] Bst p) ∧
    Nontrivial (Qp p ⊗[ℤ_[p]] BdR p) := ⟨nontrivial_padicAlgClosure_tensor algebraMap_padicInt_bcris_injective, nontrivial_padicAlgClosure_tensor algebraMap_padicInt_bst_injective, nontrivial_padicAlgClosure_tensor algebraMap_padicInt_bdR_injective⟩

theorem triv_crys (h : T.HodgeTateDeRhamProperties p) : Crys ⊤ (1 : LRep p 1) ∧ ∀ γ, HasHT ⊤ (1 : LRep p 1) γ {0} :=
  h.triv 1 ⊤ isOpen_univ
theorem triv_crys' : Crys ⊤ (1 : LRep p 1) ∧ ∀ γ, HasHT ⊤ (1 : LRep p 1) γ {0} :=
  crystalline_weight_zero_of_unramified p 1 ⊤ 1 (W.rep_one isOpen_univ) fun _ _ _ => rfl
theorem eps_crys (h : T.HodgeTateDeRhamProperties p) : Crys ⊤ (dgL fun _ : Fin 1 => epsL (p := p)) ∧
    ∀ γ, HasHT ⊤ (dgL fun _ : Fin 1 => epsL (p := p)) γ {-1} := by
  obtain ⟨a, -, -, b⟩ := h.twist 1 ⊤ 1 (dgL fun _ : Fin 1 => epsL (p := p)) 1 fun g _ => by
    ext i j
    simp [dgL, Subsingleton.elim i j]
  refine ⟨a (triv_crys h).1, fun γ i => ?_⟩
  rw [b, ← (triv_crys h).2 γ, Multiset.count_singleton, Multiset.count_singleton]
  exact if_congr (by omega) rfl rfl
end
end PadicHodge.V
end
section

namespace PadicHodge
theorem local_admissibility_laws (p : ℕ) [Fact p.Prime] : T.HodgeTateDeRhamProperties p := W.local_admissibility_laws_of_unramified (crystalline_weight_zero_of_unramified p)
end PadicHodge
end
