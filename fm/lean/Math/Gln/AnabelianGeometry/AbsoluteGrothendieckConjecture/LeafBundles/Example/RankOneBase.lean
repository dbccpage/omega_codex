import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.GaloisData

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def padicUnitsCharacter (P : discreteValuedGaloisData p Cp G) : G →* ℚ_[p]ˣ :=
  (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom).comp P.chi

theorem padicUnitsCharacter_coe (P : discreteValuedGaloisData p Cp G) (σ : G) :
    ((padicUnitsCharacter P σ : ℚ_[p]ˣ) : ℚ_[p]) = ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) := rfl

def rankOneCharacterAction (P : discreteValuedGaloisData p Cp G) : G →* (padicRationalSpace p 1 ≃ₗ[ℚ_[p]] padicRationalSpace p 1) :=
  (DistribMulAction.toModuleAut ℚ_[p] (padicRationalSpace p 1)).comp (padicUnitsCharacter P)

theorem rankOneCharacterAction_apply (P : discreteValuedGaloisData p Cp G) (σ : G) (a : padicRationalSpace p 1) (i : Fin 1) :
    rankOneCharacterAction P σ a i = ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) * a i := rfl

theorem ιq_cont (P : discreteValuedGaloisData p Cp G) : Continuous P.ιq :=
  (AddMonoidHomClass.isometry_of_norm P.ιq P.ιq_norm).continuous

def rankOneCoordinateHom (P : discreteValuedGaloisData p Cp G) : padicRationalSpace p 1 →+ Cp :=
  P.ιq.toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℚ_[p]) 0)

theorem rankOneCoordinateHom_apply (P : discreteValuedGaloisData p Cp G) (a : padicRationalSpace p 1) : rankOneCoordinateHom P a = P.ιq (a 0) := rfl

theorem isAlg_top (x : Cp) : IsAlgebraic (⊤ : Subfield Cp) x :=
  isAlgebraic_algebraMap (R := (⊤ : Subfield Cp)) (A := Cp) ⟨x, Subfield.mem_top x⟩

theorem closure_K' (K : Subfield Cp) :
    Subfield.closure ((K : Set Cp) ∪ ((∅ : Finset Cp) : Set Cp)) = K := by
  simp [Subfield.closure_eq]

theorem padicRationalSpace_one_eq_zero (a : padicRationalSpace p 1) (h : a 0 = 0) : a = 0 := by
  funext i
  rw [Subsingleton.elim i 0, h]
  rfl

theorem norm_eval_eq_iSup_of_isEmpty {ι : Type} [IsEmpty ι] [Fintype ι] (y : ι → Cp) (P : MvPolynomial ι Cp) :
    ‖MvPolynomial.eval y P‖ = ⨆ I : ι →₀ ℕ, ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i) := by
  have h1 : MvPolynomial.eval y P = P.coeff 0 := by
    conv_lhs => rw [P.eq_C_of_isEmpty]
    simp
  rw [h1, ciSup_unique]
  have h2 : (default : ι →₀ ℕ) = 0 := Subsingleton.elim _ _
  simp [h2]

def rankOneBase (P : discreteValuedGaloisData p Cp G) : W4Base p Cp G where
  norm_p := P.norm_p
  isom := P.isom
  G_compact := P.G_compact
  orbit_cont := P.orbit_cont
  ι := P.ιq.comp (PadicInt.Coe.ringHom (p := p))
  ι_cont := (ιq_cont P).comp continuous_subtype_val
  C := ⊤
  C_closed := by rw [Subfield.coe_top]; exact isClosed_univ
  C_stable := fun _ _ _ => Subfield.mem_top _
  F' := ⊤
  F'_closed := by rw [Subfield.coe_top]; exact isClosed_univ
  C_le_F' := le_rfl
  F'_stable := fun _ _ _ => Subfield.mem_top _
  dense_alg := fun x ε hε => ⟨x, isAlg_top x, by simpa using hε⟩
  galois := by
    intro L _ _ e
    refine ⟨1, fun x _ => one_smul G x, fun y => ?_⟩
    have hy : algebraMap (⊤ : Subfield Cp) L ⟨(y : Cp), Subfield.mem_top _⟩ = y := by
      ext; rfl
    have h2 := e.commutes ⟨(y : Cp), Subfield.mem_top _⟩
    rw [hy] at h2
    rw [one_smul, h2]
  chi := P.chi
  chi_cont := P.chi_cont
  chi_cyc := P.chi_cyc
  chi_eq_one_of_fixes := fun σ h => P.chi_triv σ fun x => h x (Subfield.mem_top x)
  h := 1
  act := rankOneCharacterAction P
  act_lat := by
    intro σ a ha i
    rw [rankOneCharacterAction_apply, norm_mul]
    exact mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (ha i)
  act_cont := by
    intro a
    have : (fun σ : G => rankOneCharacterAction P σ a) =
        fun σ i => ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) * a i := by
      funext σ i; rfl
    rw [this]
    exact continuous_pi fun i =>
      ((continuous_subtype_val.comp P.chi_cont).mul continuous_const)
  act_eq_self_of_fixes := by
    intro σ h a
    have hc : P.chi σ = 1 := P.chi_triv σ fun x => h x (Subfield.mem_top x)
    funext i
    rw [rankOneCharacterAction_apply, hc]
    simp
  d := 0
  e := 0
  c := fun _ => rankOneCoordinateHom P
  c_cont := fun _ => (ιq_cont P).comp (continuous_apply 0)
  c_mem := fun _ _ => Subfield.mem_top _
  c_inj := by
    intro a h
    apply padicRationalSpace_one_eq_zero
    have := h 0
    rw [rankOneCoordinateHom_apply] at this
    exact (map_eq_zero P.ιq).mp this
  c_equiv := by
    intro σ j a
    simp only [rankOneCoordinateHom_apply, rankOneCharacterAction_apply, map_mul, RingHom.comp_apply, P.ιq_fix]
    rfl
  up := Fin.elim0
  up_cont := fun l => Fin.elim0 l
  up_mem := fun l => Fin.elim0 l
  up_equiv := fun _ l => Fin.elim0 l
  ta := fun _ => 1
  K' := P.K'
  K'_closed := P.K'_closed
  K'_le_C := le_top
  K'_fix := P.K'_fix
  K'_discrete := P.K'_discrete
  vr := 1
  vr' := Fin.elim0
  varrho_mem := one_mem _
  vr'_mem := fun l => Fin.elim0 l
  baseElementNeZero := one_ne_zero
  vr'_ne := fun l => Fin.elim0 l
  K'_res := P.K'_res
  KPrimeExtensionsTotallyRamified := P.KPrimeExtensionsTotallyRamified
  C_alg := fun _ _ => Subfield.mem_top _
  C_dense := fun x _ ε hε => P.K'_dense x ε hε
  C_algClosed := by
    intro Q hQ
    have : IsAlgClosed (⊤ : Subfield Cp) :=
      IsAlgClosed.of_ringEquiv (k := Cp) (⊤ : Subfield Cp) Subfield.topEquiv.symm
    exact IsAlgClosed.exists_root Q (Polynomial.natDegree_pos_iff_degree_pos.mp hQ).ne'
  h_eq := rfl
  ht_indep := by
    intro lc lu _ _ h
    have h1 := h (fun _ => 1)
    simp [rankOneCoordinateHom_apply] at h1
    refine ⟨funext fun j => ?_, funext fun l => Fin.elim0 l⟩
    induction j using Fin.cases with
    | zero => simpa using h1
    | succ k => exact Fin.elim0 k
  galK := P.galK
  m2 := 0
  y := fun _ => 1
  y_ne := fun _ => one_ne_zero
  y_z := fun i => Fin.elim0 i
  pointCoordAlgebraic := fun _ => isAlgebraic_one
  y_gauss := fun i => Fin.elim0 i
  y_indep := fun n _ _ => by
    funext i
    exact Fin.elim0 i
  y_monomial := fun Q _ => by
    have : IsEmpty (Fin (0 + 0)) := ⟨fun i => Fin.elim0 i⟩
    exact norm_eval_eq_iSup_of_isEmpty _ Q
  y_monomialC := fun Q _ => by
    have : IsEmpty (Fin (0 + 0)) := ⟨fun i => Fin.elim0 i⟩
    exact norm_eval_eq_iSup_of_isEmpty _ Q
  Ph0 := P.K'
  Ph0_closed := P.K'_closed
  Ph0_gen := Subfield.closure_le.mpr
    (Set.union_subset subset_rfl (Set.range_subset_iff.mpr fun _ => one_mem _))
  Ph0_dense := fun x hx ε hε => ⟨x, Subfield.subset_closure (Or.inl hx), by simpa using hε⟩
  H' := Subfield.closure ((P.K' : Set Cp) ∪ ((∅ : Finset Cp) : Set Cp))
  Hgen := ∅
  HgenIsAlgebraic := by simp
  H'_eq := rfl
  H'_reg := fun x hx _ => by rwa [closure_K'] at hx
  H'_fix := fun σ x hx => P.K'_fix σ x (by rwa [closure_K'] at hx)
  H'_le_F' := le_top
  F'_dense := by
    intro x _ ε hε
    obtain ⟨y, hy, hxy⟩ := P.K'_dense x ε hε
    exact ⟨y, Subfield.subset_closure (Or.inr hy), hxy⟩
  F'_fin := by
    refine ⟨{1}, ?_, fun x _ => ⟨fun _ => x, fun b _ ε hε =>
      ⟨x, Subfield.subset_closure (Or.inl (Subfield.mem_top x)), by simpa using hε⟩, by simp⟩⟩
    simp only [Finset.coe_singleton, Set.singleton_subset_iff, SetLike.mem_coe]
    exact one_mem _
  pointCoordMem := fun _ => one_mem _
  auxiliary_zero_case := rfl
  tau_linearIndependent := by
    intro a _ h
    simp at h
    funext j
    induction j using Fin.cases with
    | zero => simpa using h
    | succ k => exact Fin.elim0 k

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
