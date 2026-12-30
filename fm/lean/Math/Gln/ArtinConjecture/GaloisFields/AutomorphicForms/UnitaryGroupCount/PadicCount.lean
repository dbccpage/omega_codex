import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.HeckeScalar
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.SemilinearRank
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped Matrix Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

theorem p_cPl {K : CharactersWithLocalConditions.Fld} [NumberField K] [IsCMField K] {s : Pl K} {p : ℕ} (h : (p : RingOfIntegers K) ∈ s.asIdeal) :
    (p : RingOfIntegers K) ∈ (conjPlace K s).asIdeal := by
  unfold AutomorphyLiftingStatement.conjPlace; simpa using h

theorem mem_integers_of_le₂ {p : ℕ} [Fact p.Prime] {E E' : Cf p} (h : E ≤ E') {x : Ql p} (hx : x ∈ OE E) : x ∈ OE E' :=
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨h (LocalLiftingRing.mem_coefficientRing_iff.1 hx).1, (LocalLiftingRing.mem_coefficientRing_iff.1 hx).2⟩

theorem absCP_holds : AbstractCountForForms := by
  intro k _ _ B _ _ _ _ _ N C S A F l p b κ f _ ι w₀ w₁ π₀ σ₀ d Λ hA hC hD hH hS hx h₁ m m' θ hm hmm hθ hθ'
  obtain ⟨hU, hO, h1, hDat, hHyp, hN, hκ, ha, hp, h0, h0', hq, h1', h01, h01', htor, hcst, hsph, hΛ1, hΛ2, hΛ3,
    ⟨φ₀, hφ₀0, hφ₀π, hφ₀K⟩, hΛ5⟩ := hx
  have FF := DefiniteUnitaryGroup.tFacts N k B C S F
  have hs₁ : conjPlace k w₁ ≠ w₁ := (hp w₁ h1').1
  have h₀ : w₀ ∉ S := (hp w₀ h0).2
  obtain ⟨E₀, dξ, ξ, e, Y, hE₀, hpass, hξp, hξK, hξ0⟩ :=
    hC k B N C S A F l hU hO h1 hDat hHyp p ι b κ f w₀ h₀ hN hκ ha hp h0 h0' hq
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hD k B N C S A F l hU hO h1 hDat hHyp w₁ h₁ hs₁
  let ξκ : FiniteAdelicUnitaryGroup₄ B C →* Matrix l.κ l.κ (Ql p) := (Matrix.reindexAlgEquiv (Ql p) (Ql p) e).toMonoidHom.comp ξ
  have hξκ : ∀ g r s, ξκ g r s = ξ g (e.symm r) (e.symm s) := fun g r s => rfl
  have hpass' : ∀ γ, complexCoefficientAction ι Y ξκ (DefiniteUnitaryGroup.jG B C γ) = l.ρ γ := by
    intro γ
    have h2 : (ξκ (DefiniteUnitaryGroup.jG B C γ)).map ι = Matrix.reindex e e ((ξ (DefiniteUnitaryGroup.jG B C γ)).map ι) := by ext r s; rfl
    simp only [complexCoefficientAction, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [h2, hpass γ, mul_assoc, Units.mul_inv, mul_one]
  let Hs : Set (Matrix (Fin d) (Fin d) (Ql p)) := (fun g => PadicContragredient ι Λ g) '' (F.K : Set (FiniteAdelicUnitaryGroup₄ B C))
  have hHs1 : (1 : Matrix (Fin d) (Fin d) (Ql p)) ∈ Hs := ⟨1, F.K.one_mem, map_one _⟩
  have hHs2 : ∀ x ∈ Hs, ∀ y ∈ Hs, x * y ∈ Hs := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩; exact ⟨g * g', F.K.mul_mem hg hg', map_mul _ _ _⟩
  have hHsf : Hs.Finite := by
    have : Hs ⊆ (fun M : WeilDeligneTheory.Mat d ℂ => Mᵀ.map ι.symm) '' (Λ '' (F.K : Set (FiniteAdelicUnitaryGroup₄ B C))) := by
      rintro _ ⟨g, hg, rfl⟩; exact ⟨Λ g⁻¹, ⟨g⁻¹, F.K.inv_mem hg, rfl⟩, rfl⟩
    exact (hΛ3.image _).subset this
  obtain ⟨hL1, hL2⟩ := AutomorphicTensorProduct.CoreHypothesesAssembly.unitaryDatum_lattice_holds p d Hs hHs1 hHs2
  obtain ⟨E₁, hE₁, hE₁m⟩ := hL1 hHsf
  obtain ⟨X, hX⟩ := hL2 E₁ hE₁ hE₁m (by
    refine ⟨∑ x ∈ hHsf.toFinset, ∑ i, ∑ j, ‖x i j‖, fun x hx i j => ?_⟩
    have hx' : x ∈ hHsf.toFinset := hHsf.mem_toFinset.2 hx
    calc ‖x i j‖ ≤ ∑ j', ‖x i j'‖ := Finset.single_le_sum (f := fun j' => ‖x i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', ‖x i' j'‖ := Finset.single_le_sum (f := fun i' => ∑ j', ‖x i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ i', ∑ j', ‖x i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hx')
  set j := jw F w₁ h₁ with hj
  set i := splitPlaceProjection C (F.ψ w₁ h₁) with hi
  set U' := F.K ⊓ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁ with hU'
  have hN0 : 0 < N := by omega
  obtain ⟨⟨X₀, hX₀⟩, hfinst⟩ := DefiniteUnitaryGroup.tFin N k B C S F hN0 hDat (DefiniteUnitaryGroup.reducedNormStatement_holds N k B hN0 hDat.central hDat.dim) FF
  have hiK : ∀ g ∈ F.K, i g ∈ SymplecticTransfer.IntegralGLSubgroup w₁ (Fin N) := by
    intro g hg
    obtain ⟨h, hh, e⟩ := lvl_dec F d4 d6 hg
    have : j (i g) ∈ F.K := by
      have : j (i g) = g * h⁻¹ := eq_mul_inv_of_mul_eq e.symm
      rw [this]; exact F.K.mul_mem hg (F.K.inv_mem hh.1)
    exact (d3 _).1 this
  have hji : ∀ u u', u' ∈ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁ → i (j u * u') = u := fun u u' hu' => by
    rw [map_mul, d1, d7 u' hu', mul_one]
  have hRn : ∀ n, ∃ R : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ δ ∈ DefiniteUnitaryGroup.RationalPoints B C, ∃ r ∈ R, ∃ u ∈ PrincipalCongruenceSubgroup₆ w₁ N n, ∃ u' ∈ U',
      x = δ * r * (j u * u') := by
    intro n
    obtain ⟨Q, hQK, hQ⟩ := fin_cosets (isCompact_integralSubgroup w₁ N) (isOpen_congruenceSubgroup₇ w₁ N n)
    refine ⟨(X₀ ×ˢ Q).image fun aq => aq.1 * j aq.2, fun x => ?_⟩
    obtain ⟨γ, hγ, a, ha', kk, hkk, rfl⟩ := hX₀ x
    obtain ⟨h, hh, e⟩ := lvl_dec F d4 d6 hkk
    obtain ⟨q, hq', hqu⟩ := hQ (i kk) (hiK kk hkk)
    refine ⟨γ, hγ, a * j q, Finset.mem_image.2 ⟨(a, q), Finset.mem_product.2 ⟨ha', hq'⟩, rfl⟩, q⁻¹ * i kk, hqu, h, hh, ?_⟩
    rw [map_mul, map_inv]
    calc γ * a * kk = γ * a * (j (i kk) * h) := by rw [← e]
      _ = γ * (a * j q) * (j q⁻¹ * j (i kk) * h) := by rw [map_inv]; group
      _ = _ := by rw [map_inv]
  have hst : ∀ x, ∀ δ ∈ DefiniteUnitaryGroup.RationalPoints B C, ∀ u ∈ PrincipalCongruenceSubgroup₆ w₁ N 1, ∀ u' ∈ U', x⁻¹ * δ * x = j u * u' → δ = 1 := by
    intro x δ hδ u hu u' hu' e
    set kk := j u * u'
    have hkk : kk ∈ F.K := F.K.mul_mem ((d3 u).2 (Km_le_Kw w₁ N 1 hu)) hu'.1
    have hpow : ∀ n : ℕ, kk ^ n ∈ {g | g ∈ F.K ∧ x * g * x⁻¹ ∈ DefiniteUnitaryGroup.RationalPoints B C} := by
      intro n
      refine ⟨F.K.pow_mem hkk n, ?_⟩
      have : x * kk ^ n * x⁻¹ = δ ^ n := by
        rw [← e, show x⁻¹ * δ * x = x⁻¹ * δ * x⁻¹⁻¹ by rw [inv_inv], conj_pow, inv_inv]; group
      rw [this]; exact (DefiniteUnitaryGroup.RationalPoints B C).pow_mem hδ n
    obtain ⟨a, a', haa, hEq⟩ := (hfinst x).exists_lt_map_eq_of_forall_mem hpow
    have hfo : IsOfFinOrder kk := isOfFinOrder_iff_pow_eq_one.2 ⟨a' - a, by omega, by
      have := hEq; rw [← Nat.sub_add_cancel haa.le, pow_add] at this
      exact (mul_eq_right.1 this.symm)⟩
    have hu1 : u = 1 := by
      refine htor u hu ?_
      rw [← hji u u' hu'.2]
      obtain ⟨n, hn, hkn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hkn, map_one]⟩
    have hpr : prG C w₁ kk = 1 := by
      have : kk = u' := by simp [kk, hu1]
      rw [this]; exact hu'.2.1
    apply d8 δ hδ
    have : δ = x * kk * x⁻¹ := by rw [← e]; group
    rw [this, map_mul, map_mul, hpr, mul_one, ← map_mul, mul_inv_cancel, map_one]
  set τc := complexCoefficientAction ι Y ξκ with hτc
  set τp := padicTensorAction ι X Λ ξκ with hτp
  have hfwd : ∀ (n : ℕ) (θ' : GLv (Fin N) w₁ → ℂ) (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)),
      φ ∈ LevelEquivariantHom F l Λ h₁ n θ' (AlgebraicAutomorphicForms C l) →
      Tr ι τc (KroneckerChangeOfBasis ι X Y) φ ∈ PadicFormsOfLevel j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N n) (fun u => ι.symm (θ' u)) :=
    fun n θ' φ hφ => tr_fwd F l ι h₁ Λ Y ξκ X hpass' d1 d3 d7 n θ' φ hφ
  have hbwd : ∀ (n n' : ℕ), n ≤ n' → ∀ (θ' : GLv (Fin N) w₁ → ℂ), (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N n', θ' g = 1) →
      ∀ f, f ∈ PadicFormsOfLevel j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N n) (fun u => ι.symm (θ' u)) →
      Inv ι τc (InverseKroneckerMatrix ι X Y) f ∈ LevelEquivariantHom F l Λ h₁ n θ' (AlgebraicAutomorphicForms C l) :=
    fun n n' hnn θ' hθ'' f hf => inv_transport_mem_homU F l ι h₁ Λ Y ξκ X hpass' d1 d3 d4 d6 d7 FF hΛ2 n n' hnn θ' hθ'' f hf
  have hTinj : Function.Injective (TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) : ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) → _) :=
    fun Φ Φ' h => Tr_inj ι τc (KroneckerChangeOfBasis ι X Y) (InverseKroneckerMatrix ι X Y) (Wi_mul_Wm_eq_one ι X Y) h
  have hPFfin : ∀ (n : ℕ) (χ : GLv (Fin N) w₁ → Ql p), FiniteDimensional (Ql p) (PFs j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N n) χ) :=
    fun n χ => by obtain ⟨R, hR⟩ := hRn n; exact finiteDimensional_padicFormsSubmodule j _ _ τp _ χ R hR
  have hTrHom : ∀ (n : ℕ) (θ' : GLv (Fin N) w₁ → ℂ) (s : Set ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ))),
      s ⊆ LevelEquivariantHom F l Λ h₁ n θ' (AlgebraicAutomorphicForms C l) →
      Submodule.span (Ql p) (TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) '' s) ≤ PFs j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N n) (fun u => ι.symm (θ' u)) :=
    fun n θ' s hs => Submodule.span_le.2 fun _ ⟨φ, hφ, e⟩ => e ▸ hfwd n θ' φ (hs hφ)
  refine ⟨?_, fun I hI => ?_⟩
  · apply semi_fin ι.symm (TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y)) hTinj
    haveI := hPFfin m (fun u => ι.symm (θ u))
    exact Submodule.finiteDimensional_of_le (hTrHom m θ _ le_rfl)
  obtain ⟨Q₁, hQ₁K, hQ₁⟩ := fin_cosets (isCompact_congruenceSubgroup w₁ N m) (isOpen_congruenceSubgroup₇ w₁ N m')
  have hθ1 : θ 1 = 1 := hθ' 1 (PrincipalCongruenceSubgroup₆ w₁ N m').one_mem
  have hθq : ∀ u ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ∃ q ∈ Q₁, θ u = θ q := by
    intro u hu
    obtain ⟨q, hq, hqu⟩ := hQ₁ u hu
    refine ⟨q, hq, ?_⟩
    have e : u = q * (q⁻¹ * u) := by group
    rw [e, hθ q (hQ₁K q hq) _ (congruenceSubgroup_antitone₅ w₁ N hmm hqu), hθ' _ hqu, mul_one]
  have hθpow : ∀ u ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ∀ n : ℕ, θ (u ^ n) = θ u ^ n := by
    intro u hu n
    induction n with
    | zero => simp [hθ1]
    | succ n ih => rw [pow_succ, hθ _ ((PrincipalCongruenceSubgroup₆ w₁ N m).pow_mem hu n) _ hu, ih, pow_succ]
  have hθroot : ∀ u ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ‖ι.symm (θ u)‖ = 1 := by
    intro u hu
    have h2 : u ^ (p ^ (m' - 1)) ∈ PrincipalCongruenceSubgroup₆ w₁ N m' := by
      have := pow_prime_pow_mem_congruenceSubgroup₂ h1' (congruenceSubgroup_antitone₅ w₁ N hm hu) (m' - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m')] at this
    have h3 : ι.symm (θ u) ^ (p ^ (m' - 1)) = 1 := by
      rw [← map_pow, ← hθpow u hu, hθ' _ h2, map_one]
    have h4 : ‖ι.symm (θ u)‖ ^ (p ^ (m' - 1)) = 1 := by rw [← norm_pow, h3, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h4
  let S₂ : Set (Ql p) := ((fun q => ι.symm (θ q)) '' (Q₁ : Set (GLv (Fin N) w₁))) ∪
    ((fun bb : Pl k × ℕ => nv (N := N) p ι κ f w₀ bb (ev0 w₀ σ₀ bb)) '' (I : Set (Pl k × ℕ)))
  have hS₂f : S₂.Finite := ((Q₁.finite_toSet.image _).union (I.finite_toSet.image _))
  haveI : Finite S₂ := hS₂f.to_subtype
  let E₂ : Cf p := IntermediateField.adjoin ℚ_[p] S₂
  haveI hE₂ : FiniteDimensional ℚ_[p] E₂ :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI := hE₀
  haveI := hE₁
  let E : Cf p := E₀ ⊔ E₁ ⊔ E₂
  haveI hE : FiniteDimensional ℚ_[p] E := by
    haveI : FiniteDimensional ℚ_[p] (E₀ ⊔ E₁ : Cf p) := IntermediateField.finiteDimensional_sup E₀ E₁
    exact IntermediateField.finiteDimensional_sup _ _
  have hE0 : E₀ ≤ E := le_sup_left.trans le_sup_left
  have hE1 : E₁ ≤ E := le_sup_right.trans le_sup_left
  have hE2 : E₂ ≤ E := le_sup_right
  have hS₂E : ∀ x ∈ S₂, x ∈ E := fun x hx => hE2 (IntermediateField.subset_adjoin _ _ hx)
  have hτK : ∀ u ∈ F.K, ∀ r c, τp u r c ∈ OE E := by
    intro u hu r c
    change ((X.val * PadicContragredient ι Λ u * X⁻¹.val) ⊗ₖ ξκ u) r c ∈ OE E
    rw [Matrix.kroneckerMap_apply]
    exact (OE E).mul_mem (mem_integers_of_le₂ hE1 (hX _ ⟨u, hu, rfl⟩ r.1 c.1)) (mem_integers_of_le₂ hE0 (hξK u hu _ _))
  have hθO : ∀ u ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ι.symm (θ u) ∈ OE E := by
    intro u hu
    obtain ⟨q, hq, e⟩ := hθq u hu
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, (hθroot u hu).le⟩
    rw [e]; exact hS₂E _ (Or.inl ⟨q, hq, rfl⟩)
  let Ib := {bb : Pl k × ℕ // bb ∈ I}
  have hOk : ∀ bb : Ib, IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ bb.1 := fun bb => hI bb.1 bb.2
  let Jb : Ib → Finset (FiniteAdelicUnitaryGroup₄ B C) := fun bb => AdelicCosetRepresentatives F w₀ bb.1
  let sb : Ib → Ql p := fun bb =>
    if bb.1.1 = w₀ then (p : Ql p) ^ (f * ((κ - 1) * bb.1.2 * (N - bb.1.2) / 2)) else 1
  have hsb0 : ∀ bb, sb bb ≠ 0 := by
    intro bb; simp only [sb]; split_ifs
    · exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    · exact one_ne_zero
  have hnv : ∀ (bb : Ib) (c : ℂ), nv (N := N) p ι κ f w₀ bb.1 c = sb bb * ι.symm c := by
    intro bb c; simp only [nv, sb]; split_ifs <;> simp
  have hJ : ∀ bb, ∀ g ∈ Jb bb, g ∈ ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁ := by
    rintro ⟨⟨w, n⟩, hbI⟩ g hg
    obtain ⟨hwS, hws, hw1, hw2, -, -⟩ := hI _ hbI
    have hd2 := (hD k B N C S A F l hU hO h1 hDat hHyp w hwS hws).2.1
    simp only [Jb, AdelicCosetRepresentatives] at hg; rw [dif_pos hwS] at hg
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hg
    refine ⟨MonoidHom.mem_ker.2 (DefiniteUnitaryGroup.mem_Gv'.1 (hd2 c) w₁ (Ne.symm hw1) fun e => hw2 (by rw [e, AutomorphyLiftingStatement.cPl_cPl])),
      MonoidHom.mem_ker.2 (DefiniteUnitaryGroup.mem_Gv'.1 (hd2 c) _ (Ne.symm hw2) fun e => hw1 ?_)⟩
    have := congrArg (conjPlace k) e; rw [AutomorphyLiftingStatement.cPl_cPl, AutomorphyLiftingStatement.cPl_cPl] at this; exact this.symm
  have hLam1 : ∀ bb, ∀ g ∈ Jb bb, Λ g = 1 := by
    rintro ⟨⟨w, n⟩, hbI⟩ g hg
    have hwS := (hI _ hbI).1
    exact type_eq_one_on_adelicCosetRepresentatives F hDat Λ hΛ1 w₀ (w, n) hwS (hD k B N C S A F l hU hO h1 hDat hHyp w hwS (hI _ hbI).2.1).2.1 g hg
  have hτJ : ∀ bb, ∀ g ∈ Jb bb, τp g = (1 : Matrix (Fin d) (Fin d) (Ql p)) ⊗ₖ ξκ g := by
    intro bb g hg
    have h1' : PadicContragredient ι Λ g = 1 := by
      change (Λ g⁻¹)ᵀ.map ι.symm = 1
      rw [one_of_one Λ (hLam1 bb g hg), Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _)]
    change (X.val * PadicContragredient ι Λ g * X⁻¹.val) ⊗ₖ ξκ g = _
    rw [h1', mul_one, Units.mul_inv]
  have hcf : ∀ bb, ∀ g ∈ Jb bb, ∀ r c, (sb bb • τp g) r c ∈ OE E := by
    rintro ⟨⟨w, n⟩, hbI⟩ g hg r c
    rw [hτJ _ g hg, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    obtain ⟨hwS, hws, hw1, hw2, hwN, hwp⟩ := hI _ hbI
    have hdec := hD k B N C S A F l hU hO h1 hDat hHyp w hwS hws
    have hg' := hg
    simp only [Jb, AdelicCosetRepresentatives] at hg'; rw [dif_pos hwS] at hg'
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hg'
    have hδ : (1 : Matrix (Fin d) (Fin d) (Ql p)) r.1 c.1 ∈ OE E := by
      by_cases h : r.1 = c.1
      · rw [h, Matrix.one_apply_eq]; exact (OE E).one_mem
      · rw [Matrix.one_apply_ne h]; exact (OE E).zero_mem
    by_cases h0w : w = w₀
    · subst h0w
      simp only [sb, if_pos rfl]
      have hr := isReps_rp w (tg (N := N) w w n)
      have htg : tg (N := N) w w n = (UnitaryTraceFormula.tk w N n)⁻¹ := by unfold tg; rw [if_pos rfl]
      rw [htg] at hr hc'
      obtain ⟨x, hx, y, hy, hxy⟩ := hr.1 c' hc'
      have := hξ0 n hwN x hx y hy (e.symm r.2) (e.symm c.2)
      rw [← hxy] at this
      rw [show (p : Ql p) ^ (f * ((κ - 1) * n * (N - n) / 2)) * ((1 : Matrix (Fin d) (Fin d) (Ql p)) r.1 c.1 *
        ξκ (jw F w hwS c') r.2 c.2) = (1 : Matrix (Fin d) (Fin d) (Ql p)) r.1 c.1 *
        ((p : Ql p) ^ (f * ((κ - 1) * n * (N - n) / 2)) * ξ (jw F w hwS c') (e.symm r.2) (e.symm c.2)) by
        rw [hξκ]; ring]
      exact (OE E).mul_mem hδ (mem_integers_of_le₂ hE0 this)
    · have hpw : (p : RingOfIntegers k) ∉ w.asIdeal := hwp.resolve_right h0w
      have hξ1 : ξ (jw F w hwS c') = 1 := hξp _ fun w' hw' => DefiniteUnitaryGroup.mem_Gv'.1 (hdec.2.1 c') w'
        (fun e' => hpw (e' ▸ hw')) (fun e' => hpw (by have := p_cPl (e' ▸ hw'); rwa [AutomorphyLiftingStatement.cPl_cPl] at this))
      simp only [sb, if_neg h0w, one_mul, hξκ, hξ1]
      refine (OE E).mul_mem hδ ?_
      by_cases h : e.symm r.2 = e.symm c.2
      · rw [h, Matrix.one_apply_eq]; exact (OE E).one_mem
      · rw [Matrix.one_apply_ne h]; exact (OE E).zero_mem
  have hOgs : ∀ bb (f' : FiniteAdelicUnitaryGroup₄ B C → Fin d × l.κ → Ql p), Og τp (Jb bb) (sb bb) f' = sb bb • Og τp (Jb bb) 1 f' := by
    intro bb f'; funext x r
    simp only [Og, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, one_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hTop : ∀ bb (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)),
      Tr ι τc (KroneckerChangeOfBasis ι X Y) (Top F w₀ bb.1 φ) = Og τp (Jb bb) 1 (Tr ι τc (KroneckerChangeOfBasis ι X Y) φ) := by
    intro bb φ
    have hwS := (hOk bb).1
    have d1' := (hD k B N C S A F l hU hO h1 hDat hHyp bb.1.1 hwS (hOk bb).2.1).1
    rw [top_sum F l w₀ bb.1 hwS d1' φ]
    funext x
    rw [Tr_op ι τc (KroneckerChangeOfBasis ι X Y) (InverseKroneckerMatrix ι X Y) (Wi_mul_Wm_eq_one ι X Y) Λ τp (padicTensorAction_map ι X Y Λ ξκ) (Jb bb) (hLam1 bb) φ x]
    simp [Og]
  have heig_tr : ∀ bb (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (c : ℂ), Top F w₀ bb.1 φ = (fun v => c • φ v) →
      Og τp (Jb bb) (sb bb) (Tr ι τc (KroneckerChangeOfBasis ι X Y) φ) = nv (N := N) p ι κ f w₀ bb.1 c • Tr ι τc (KroneckerChangeOfBasis ι X Y) φ := by
    intro bb φ c h
    rw [hOgs, ← hTop, h, show (fun v => c • φ v) = ⇑(c • φ) from rfl, Tr_smul, hnv, smul_smul]
  have hnvi : ∀ bb (c' : Ql p), nv (N := N) p ι κ f w₀ bb.1 (ι (c' / sb bb)) = c' := by
    intro bb c'; rw [hnv, RingEquiv.symm_apply_apply, mul_div_cancel₀ _ (hsb0 bb)]
  have heig_rev : ∀ bb (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (c' : Ql p),
      Og τp (Jb bb) (sb bb) (Tr ι τc (KroneckerChangeOfBasis ι X Y) φ) = c' • Tr ι τc (KroneckerChangeOfBasis ι X Y) φ →
      Top F w₀ bb.1 φ = fun v => ι (c' / sb bb) • φ v := by
    intro bb φ c' h
    rw [hOgs] at h
    have h2 : Og τp (Jb bb) 1 (Tr ι τc (KroneckerChangeOfBasis ι X Y) φ) = (c' / sb bb) • Tr ι τc (KroneckerChangeOfBasis ι X Y) φ := by
      rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (hsb0 bb), one_smul]
    have h3 : HeckeOperatorLinear₂ F l w₀ bb.1 φ = ι (c' / sb bb) • φ := by
      apply hTinj
      show Tr ι τc (KroneckerChangeOfBasis ι X Y) (Top F w₀ bb.1 φ) = Tr ι τc (KroneckerChangeOfBasis ι X Y) ⇑(ι (c' / sb bb) • φ)
      rw [hTop, h2, Tr_smul, RingEquiv.symm_apply_apply]
    rw [← heckeOperatorLinear_coe, h3]; rfl
  have hφ₀H : φ₀ ∈ LevelEquivariantHom F l Λ h₁ 1 (fun _ => 1) (AlgebraicAutomorphicForms C l) :=
    ⟨fun v => hcst.1.1 (hφ₀π v), fun u hu _ v => by rw [hφ₀K u hu v, one_smul]⟩
  have hf₀ : Tr ι τc (KroneckerChangeOfBasis ι X Y) φ₀ ∈ PadicFormsOfLevel j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N 1) 1 := by
    have := hfwd 1 (fun _ => 1) φ₀ hφ₀H
    have e : (fun u : GLv (Fin N) w₁ => ι.symm ((fun _ => (1 : ℂ)) u)) = (1 : GLv (Fin N) w₁ → Ql p) := by
      funext u; simp
    rwa [e] at this
  have hf₀0 : Tr ι τc (KroneckerChangeOfBasis ι X Y) φ₀ ≠ 0 := by
    intro h; apply hφ₀0; apply hTinj
    show Tr ι τc (KroneckerChangeOfBasis ι X Y) φ₀ = TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) 0
    rw [map_zero]; exact h
  let c₀ : Ib → Ql p := fun bb => nv (N := N) p ι κ f w₀ bb.1 (ev0 w₀ σ₀ bb.1)
  have hc₀ : ∀ bb, Og τp (Jb bb) (sb bb) (Tr ι τc (KroneckerChangeOfBasis ι X Y) φ₀) = c₀ bb • Tr ι τc (KroneckerChangeOfBasis ι X Y) φ₀ := by
    intro bb
    refine heig_tr bb φ₀ _ ?_
    have := hom_eig F l hH hU hO h1 hDat hHyp h₁ Λ hΛ1 p w₀ 1 (fun _ => 1) rfl π₀ hcst.1 φ₀
      ⟨hφ₀π, fun u hu _ v => by rw [hφ₀K u hu v, one_smul]⟩ bb.1 (hOk bb) (σ₀ bb.1.1)
      (hcst.2.2.1 bb.1.1 (hOk bb).1 (hOk bb).2.1)
    rw [this]; rfl
  have hc₀O : ∀ bb, c₀ bb ∈ OE E := by
    intro bb
    obtain ⟨R, hR⟩ := hRn 1
    have hn := eig_int j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N 1) R hR
      (fun u hu u' hu' r c => (LocalLiftingRing.mem_coefficientRing_iff.1 (hτK _ (F.K.inv_mem (F.K.mul_mem ((d3 u).2 (Km_le_Kw w₁ N 1 hu)) hu'.1)) r c)).2)
      (Jb bb) (sb bb) (fun g hg r c => (LocalLiftingRing.mem_coefficientRing_iff.1 (hcf bb g hg r c)).2) _ hf₀ hf₀0 (c₀ bb) (hc₀ bb)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hS₂E _ (Or.inr ⟨bb.1, bb.2, rfl⟩), hn⟩
  haveI : RingHomSurjective ι.symm.toRingHom := ⟨ι.symm.surjective⟩
  have e1 : (fun u : GLv (Fin N) w₁ => ι.symm ((fun _ => (1 : ℂ)) u)) = (1 : GLv (Fin N) w₁ → Ql p) := by
    funext u; simp
  let EV : Set (FiniteAdelicUnitaryGroup₄ B C → Fin d × l.κ → Ql p) := {f' | f' ∈ PadicFormsOfLevel j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1 ∧
    ∀ bb, ∃ c : Ql p, Og τp (Jb bb) (sb bb) f' = c • f'}
  have hEV : ∀ f' ∈ PadicFormsOfLevel j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1, f' ∈ Submodule.span (Ql p) EV := by
    intro f' hf'
    set φ := Inv ι τc (InverseKroneckerMatrix ι X Y) f'
    have hφ : φ ∈ LevelEquivariantHom F l Λ h₁ m' (fun _ => 1) (AlgebraicAutomorphicForms C l) :=
      hbwd m' m' le_rfl (fun _ => 1) (fun _ _ => rfl) f' (by rw [e1]; exact hf')
    have hsp := hS k B N C S A F l hU hO h1 hDat hHyp d Λ hΛ2 w₁ h₁ m' (fun _ => 1)
      (fun g _ h _ => (one_mul 1).symm) ⟨m', fun _ _ => rfl⟩ hφ
    have hf'e : f' = TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) φ := (Tr_Inv ι τc (KroneckerChangeOfBasis ι X Y) (InverseKroneckerMatrix ι X Y) (Wm_mul_Wi_eq_one ι X Y) f').symm
    have h2 : TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) φ ∈ Submodule.span (Ql p) (TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) ''
        (⋃ π ∈ {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) | ConstA l π}, LevelEquivariantHom F l Λ h₁ m' (fun _ => 1) π)) := by
      rw [Submodule.span_image]; exact Submodule.mem_map_of_mem hsp
    rw [hf'e]
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨π, hπ, hψπ⟩ := Set.mem_iUnion₂.1 hψ
    refine ⟨(by
      have := hfwd m' (fun _ => 1) ψ ⟨fun v => hπ.1 (hψπ.1 v), hψπ.2⟩
      rwa [e1] at this), fun bb => ?_⟩
    obtain ⟨σ, hσ⟩ := (hH k B N C S A F l hU hO h1 hDat hHyp π hπ bb.1.1 (hOk bb).1 (hOk bb).2.1).1
    exact ⟨_, heig_tr bb ψ _ (hom_eig F l hH hU hO h1 hDat hHyp h₁ Λ hΛ1 p w₀ m' (fun _ => 1) rfl π hπ ψ hψπ
      bb.1 (hOk bb) σ hσ)⟩
  have hspan : ∀ f' ∈ PadicFormsOfLevel j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1,
      (∀ bb, Og τp (Jb bb) (sb bb) f' ∈ PadicFormsOfLevel j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1) ∧
      (∀ bb bb', Og τp (Jb bb) (sb bb) (Og τp (Jb bb') (sb bb') f') =
        Og τp (Jb bb') (sb bb') (Og τp (Jb bb) (sb bb) f')) ∧
      f' ∈ Submodule.span (Ql p) EV := by
    intro f' hf'
    have hmem : ∀ g ∈ Submodule.span (Ql p) EV, ∀ bb,
        OgL τp (Jb bb) (sb bb) g ∈ PFs j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1 := by
      intro g hg bb
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨c, hc⟩ := hg.2 bb
        rw [OgL_apply, hc]; exact (PFs j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1).smul_mem c hg.1
      | zero => rw [map_zero]; exact (PFs j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1).zero_mem
      | add g g' _ _ h₁' h₂' =>
        rw [map_add]; exact (PFs j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1).add_mem h₁' h₂'
      | smul c g _ h₁' =>
        rw [map_smul]; exact (PFs j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m') 1).smul_mem c h₁'
    have hcomm : ∀ g ∈ Submodule.span (Ql p) EV, ∀ bb bb',
        OgL τp (Jb bb) (sb bb) (OgL τp (Jb bb') (sb bb') g) = OgL τp (Jb bb') (sb bb') (OgL τp (Jb bb) (sb bb) g) := by
      intro g hg bb bb'
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨c, hc⟩ := hg.2 bb
        obtain ⟨c', hc'⟩ := hg.2 bb'
        rw [OgL_apply τp (Jb bb') (sb bb') g, hc', OgL_apply τp (Jb bb) (sb bb) g, hc, map_smul, map_smul, OgL_apply,
          OgL_apply, hc, hc', smul_smul, smul_smul, mul_comm]
      | zero => simp only [map_zero]
      | add g g' _ _ h₁' h₂' => simp only [map_add, h₁', h₂']
      | smul c g _ h₁' => simp only [map_smul, h₁']
    exact ⟨fun bb => hmem f' (hEV f' hf') bb, fun bb bb' => hcomm f' (hEV f' hf') bb bb', hEV f' hf'⟩
  have D : IsProductDecomposition₃ j i (ArtinGalois.DC.TrivialAtConjugatePair₂ C w₁) := ⟨d1, d4, d5, d7⟩
  have key := absG hA E hE D (DefiniteUnitaryGroup.RationalPoints B C) U' inf_le_right τp (PrincipalCongruenceSubgroup₆ w₁ N m') (PrincipalCongruenceSubgroup₆ w₁ N m) (PrincipalCongruenceSubgroup₆ w₁ N 1)
    (fun u => ι.symm (θ u)) Jb sb (Tr ι τc (KroneckerChangeOfBasis ι X Y) φ₀) c₀ (congruenceSubgroup_antitone₅ w₁ N hmm) (congruenceSubgroup_antitone₅ w₁ N hm)
    (fun g hg k hk => conj_mem_congruenceSubgroup₂ w₁ N m' g (Km_le_Kw w₁ N 1 hg) k hk) (congruenceSubgroup_relIndex_eq_prime_pow₂ h1' m' (by omega))
    (fun u hu => hτK _ ((d3 u).2 (Km_le_Kw w₁ N 1 hu))) (fun u hu => hτK u hu.1)
    (fun a ha b' hb' => by rw [hθ a ha b' hb', map_mul]) (fun a ha => by rw [hθ' a ha, map_one]) hθO (hRn 1) hst
    hJ hcf hspan hf₀ hf₀0 hc₀ hc₀O
  refine key.trans ?_
  set Eg := Eig F l p κ f ι w₀ w₁ h₁ σ₀ Λ m θ I
  have hsub : {f' | f' ∈ PadicFormsOfLevel j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m) (fun u => ι.symm (θ u)) ∧ ∀ bb, ∃ c : Ql p,
      ‖c - c₀ bb‖ < 1 ∧ Og τp (Jb bb) (sb bb) f' = c • f'} ⊆ TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) '' Eg := by
    rintro f' ⟨hf'1, hf'2⟩
    set φ := Inv ι τc (InverseKroneckerMatrix ι X Y) f'
    have hT : TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) φ = f' := Tr_Inv ι τc (KroneckerChangeOfBasis ι X Y) (InverseKroneckerMatrix ι X Y) (Wm_mul_Wi_eq_one ι X Y) f'
    refine ⟨φ, ⟨hbwd m m' hmm θ hθ' f' hf'1, fun bb hbb => ?_⟩, hT⟩
    obtain ⟨c, hc1, hc2⟩ := hf'2 ⟨bb, hbb⟩
    rw [← hT] at hc2
    refine ⟨ι (c / sb ⟨bb, hbb⟩), heig_rev ⟨bb, hbb⟩ φ c hc2, ?_⟩
    rw [hnvi ⟨bb, hbb⟩ c]; exact hc1
  haveI := hPFfin m (fun u => ι.symm (θ u))
  have hle : Submodule.span (Ql p) (TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) '' Eg) ≤
      PFs j (DefiniteUnitaryGroup.RationalPoints B C) U' τp (PrincipalCongruenceSubgroup₆ w₁ N m) (fun u => ι.symm (θ u)) := hTrHom m θ Eg fun φ hφ => hφ.1
  haveI : FiniteDimensional (Ql p) (Submodule.span (Ql p) (TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) '' Eg)) :=
    Submodule.finiteDimensional_of_le hle
  calc Module.finrank (Ql p) (Submodule.span (Ql p) _)
      ≤ Module.finrank (Ql p) (Submodule.span (Ql p) (TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y) '' Eg)) :=
        Submodule.finrank_mono (Submodule.span_mono hsub)
    _ = Module.finrank ℂ (Submodule.span ℂ Eg) := semi_finrank ι.symm (TransportSemilinearMap ι τc (KroneckerChangeOfBasis ι X Y)) hTinj Eg

end ArtinGaloisProofs.UnitaryCountDimensionReduction
