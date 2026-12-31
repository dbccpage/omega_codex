import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.QuadraticCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton IsLocalRing

theorem right_pow {n : ℕ} {A : Type} [CommRing A] (x : GeneralLinearSemidirectSign n A) (k : ℕ) : (x ^ k).right = x.right ^ k := by
  rw [← SemidirectProduct.rightHom_eq_right, map_pow]

theorem pow_mod_of {M : Type} [Monoid M] {c : M} {o : ℕ} (h : c ^ o = 1) (a : ℕ) : c ^ (a % o) = c ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a o, pow_add, pow_mul, h, one_pow, one_mul]

theorem chi_pow {δ : Qb} {d : ℚ} (hd : δ ^ 2 = -(d : Qb)) (hd0 : 0 < d) (g : G) (a : ℕ) :
    chi δ (g ^ a) = chi δ g ^ a := by
  induction a with
  | zero => simp [chi]
  | succ a ih => rw [pow_succ, chi_mul hd hd0, ih, pow_succ]

theorem fd_adj (δ : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)

theorem fix_adj {δ : Qb} {u : G} (hu : u ∈ Gal (IntermediateField.adjoin ℚ {δ})) : u δ = δ :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu δ (IntermediateField.mem_adjoin_simple_self ℚ δ)

theorem loc_gal {F : Fld} {P : Ideal Zb} {g : G} (hg : g ∈ loc F P) : g ∈ Gal F := (Subgroup.mem_inf.1 hg).2

theorem locUnr : ArtinGalois.DeformationLinkStatements.LocUnr := by
  intro p _ δ s F A _ J h7 hOk hA hJf hJJ ρ P hρ hP hU
  have := hA.noeth
  have := hA.loc
  have hjac : Ring.jacobson A = maximalIdeal A := ringJacobson_eq_maximalIdeal A
  have : IsAdicComplete (maximalIdeal A) A := hjac ▸ hA.isAdicComplete₂
  have : Finite (A ⧸ maximalIdeal A) := hjac ▸ hA.fin
  have hJ : J ≠ ⊤ := fun h => by
    rw [h, Ideal.top_mul] at hJJ
    exact (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (hJJ ▸ bot_le))
  have := quot_local hJ
  have hjacJ : Ring.jacobson (A ⧸ J) = maximalIdeal (A ⧸ J) := ringJacobson_eq_maximalIdeal _
  have hF : FiniteDimensional ℚ F := hOk.tr.1
  have := CharactersWithLocalConditions.nf F
  have := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F P
  obtain ⟨d, hd0, hd⟩ := hOk.im
  obtain ⟨e, he⟩ := exists_deg hF hP hφ (oo p A (maximalIdeal A)) (zero_lt_oo p A _) (fun i j h => levelExponent_dvd_of_le p A _ h)
  obtain ⟨M, hM⟩ := lift_gl hJ (ρ φ)
  let x : GeneralLinearSemidirectSign p A := ⟨M, chi δ φ⟩
  have hpo : ∀ i j, i ≤ j → ReductionModIdealPow (maximalIdeal A) i (x ^ oo p A (maximalIdeal A) j) = 1 :=
    fun i j h => Md_pow_oo_eq_one p A _ h x
  obtain ⟨σt, hσt, hhom⟩ := lev_hom (I := maximalIdeal A) (AutomorphyLiftingStatement.loc F P) (fun j g => x ^ e j g)
    (fun j g hg => by
      rw [← reductionModIdealPow_pow_mod (hpo j j le_rfl) (e (j + 1) g), he.comp j (j + 1) (by omega) g hg])
    (fun j a ha b hb => by
      rw [he.hom j a ha b hb, reductionModIdealPow_pow_mod (hpo j j le_rfl), pow_add])
  have hφl := LocalLiftingRing.B.frob_loc hF hP hφ
  have dec : ∀ (N : Fld), FiniteDimensional ℚ N → ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∃ (a : ℕ) (σ u : G),
      σ ∈ Ine P ⊓ Gal F ∧ u ∈ AutomorphyLiftingStatement.loc F P ∧ u ∈ Gal N ∧ u δ = δ ∧ g = σ * φ ^ a * u := fun N hN g hg => by
    have := AutomorphyLiftingStatement.fd_sup hN (fd_adj δ)
    obtain ⟨a, σ, u, hσ, hu, huN, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hF hP hφ _ this g hg
    exact ⟨a, σ, u, hσ, hu, CharactersWithLocalConditions.Gal_anti le_sup_left huN, fix_adj (CharactersWithLocalConditions.Gal_anti le_sup_right huN), rfl⟩
  have c2 : chi δ φ ^ 2 = 1 := Int.units_sq _
  have hr : ∀ g ∈ AutomorphyLiftingStatement.loc F P, (σt g).right = chi δ g := fun g hg => by
    have h0 := ((reductionModIdealPow_eq_iff 0 _ _).1 (hσt g hg 0)).2
    rw [h0, right_pow]
    obtain ⟨N, hN, hN0⟩ := he.sm 0
    obtain ⟨a, σ, u, hσ, hu, huN, huδ, rfl⟩ := dec N hN g hg
    rw [deg_dec hF hP hφ he 0 hσ hu (hN0 u hu huN), chi_mul hd hd0, chi_mul hd hd0, chi_pow hd hd0,
      chi_one_of (hU σ hσ).2, chi_one_of huδ, one_mul, mul_one]
    exact pow_mod_of (by
      obtain ⟨c, hc⟩ := two_dvd_levelExponent p A (maximalIdeal A) 0
      rw [hc, pow_mul, c2, one_pow]) a
  let σ : AutomorphyLiftingStatement.Rep p A := fun g => (σt g).left
  have σt_eq : ∀ g ∈ AutomorphyLiftingStatement.loc F P, σt g = ⟨σ g, chi δ g⟩ := fun g hg =>
    SemidirectProduct.ext rfl (hr g hg)
  have hpow0 : ∀ j, ReductionModIdealPow (maximalIdeal A) j (x ^ 0) = 1 := fun j => by rw [pow_zero, map_one]
  refine ⟨σ, ⟨ghom_of_gp_mk_mul fun a ha b hb => ?_, fun N => ?_⟩, fun g hg => ?_, fun g hg => ?_⟩
  · rw [← σt_eq _ (mul_mem ha hb), ← σt_eq a ha, ← σt_eq b hb]; exact hhom a ha b hb
  · obtain ⟨N', hN', h0⟩ := he.sm N
    refine ⟨_, LocalLiftingRing.Gal_nhds N' hN', fun g hgN hg i j => ?_⟩
    have := hσt g hg N
    rw [h0 g hg hgN, hpow0, ← map_one (ReductionModIdealPow (maximalIdeal A) N)] at this
    have h1 := ((reductionModIdealPow_eq_iff N _ _).1 this).1 i j
    rw [hjac, Matrix.sub_apply]; exact h1
  ·
    let ρt : G → GeneralLinearSemidirectSign p (A ⧸ J) := fun g => ⟨ρ g, chi δ g⟩
    have hρt : IsHom (AutomorphyLiftingStatement.loc F P) ρt := gp_mk_mul_of_ghom (fun a ha b hb => hρ.hom a (loc_gal ha) b (loc_gal hb))
      (fun a _ b _ => chi_mul hd hd0 a b)
    have hx : semidirectGLMap (Ideal.Quotient.mk J) x = ρt φ := SemidirectProduct.ext hM rfl
    have key : ∀ (j : ℕ) (y : GeneralLinearSemidirectSign p A), ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (semidirectGLMap (Ideal.Quotient.mk J) y) =
        semidirectGLMap (piJ hJ j) (ReductionModIdealPow (maximalIdeal A) j y) := fun j y => by
      show semidirectGLMap _ (semidirectGLMap _ y) = semidirectGLMap _ (semidirectGLMap _ y)
      rw [semidirectGLMap_comp, semidirectGLMap_comp, quotientPowMap_comp_mk]
    apply Units.ext
    refine sep_quot (J := J) fun j => ?_
    obtain ⟨U, hU1, hU2⟩ := hρ.cont j
    obtain ⟨N1, hN1, hN1U⟩ := LocalLiftingRing.nhds_Gal hU1
    obtain ⟨N2, hN2, h2⟩ := he.sm j
    obtain ⟨a, σ', u, hσ', hu, huN, huδ, rfl⟩ := dec (N1 ⊔ N2) (AutomorphyLiftingStatement.fd_sup hN1 hN2) g hg
    have hσl := LocalLiftingRing.B.mem_loc_of_mem_inertia hσ'
    have e1 : ρt σ' = 1 := SemidirectProduct.ext (hU σ' hσ').1 (chi_one_of (hU σ' hσ').2)
    have e2 : ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt u) = 1 := by
      rw [← map_one (ReductionModIdealPow (maximalIdeal (A ⧸ J)) j)]
      refine (reductionModIdealPow_eq_iff j _ _).2 ⟨fun i k => ?_, chi_one_of huδ⟩
      have := hU2 u (hN1U (CharactersWithLocalConditions.Gal_anti le_sup_left huN)) (loc_gal hu) i k
      rw [hjacJ, Matrix.sub_apply] at this; exact this
    have e3 : ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt (σ' * φ ^ a * u)) =
        ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt φ) ^ a := by
      rw [hρt _ (mul_mem hσl (pow_mem hφl a)) _ hu, hρt _ hσl _ (pow_mem hφl a), hom_pow hρt hφl, e1,
        one_mul, map_mul, e2, mul_one, map_pow]
    have e4 : ReductionModIdealPow (maximalIdeal A) j (σt (σ' * φ ^ a * u)) = ReductionModIdealPow (maximalIdeal A) j (x ^ a) := by
      rw [hσt _ hg j, deg_dec hF hP hφ he j hσ' hu (h2 u hu (CharactersWithLocalConditions.Gal_anti le_sup_right huN)),
        reductionModIdealPow_pow_mod (hpo j j le_rfl)]
    have e5 : ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (semidirectGLMap (Ideal.Quotient.mk J) (σt (σ' * φ ^ a * u))) =
        ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt (σ' * φ ^ a * u)) := by
      rw [key, e4, ← key, map_pow, hx, map_pow, e3]
    exact ((reductionModIdealPow_eq_iff j _ _).1 e5).1
  ·
    have hl := LocalLiftingRing.B.mem_loc_of_mem_inertia hg
    have : σt g = 1 := eq_of_forall_reductionModIdealPow_eq (I := maximalIdeal A) fun j => by
      rw [hσt g hl j, he.ine j g hg, hpow0, map_one]
    show (σt g).left = 1
    rw [this]; rfl

end ArtinGaloisProofs.LocalAuxiliaryPrimes
