import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ConjugateSelfDualDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.WeightDivisibility
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.AlgebraicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.HeckeCharacterUnits
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SmoothRestriction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.FiniteOrderTwistCharacter
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount ArtinAllFieldsProofs.DeterminantTwistingCharacter
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (inr UnitIdeles₂ io)
open C.Zeta (emb emb_onto grp)
open WeilDeligneTheory.F in
theorem norm_unit {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [NumberField K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    {σ : K →+* AutomorphyLiftingStatement.Ql l} {τ : FinitePlaceCompletion v →+* AutomorphyLiftingStatement.Ql l} (h : WeilDeligneTheory.R.ExtendsEmbeddingToCompletion σ τ) {x : (FinitePlaceCompletion v)ˣ} (hx : Valued.v (x : FinitePlaceCompletion v) = 1) : ‖τ x‖ = 1 := by
  have nt : ∀ {y : FinitePlaceCompletion v}, Valued.v y ≤ 1 → ‖τ y‖ ≤ 1 := fun {y} hy =>
    WeilDeligneTheory.F.int_dense (p := {y | ‖τ y‖ ≤ 1}) (isClosed_le (continuous_norm.comp h.1) continuous_const)
      (fun a => by
        show ‖τ (algebraMap K (FinitePlaceCompletion v) (a : K))‖ ≤ 1
        rw [← RingHom.comp_apply, h.2]; exact WeilDeligneTheory.R.norm_int σ a) hy
  have e1 := nt hx.le
  have e2 := nt (y := ((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v)) (by rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one])
  have e3 : ‖τ x‖ * ‖τ ((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (τ x), norm_nonneg (τ ((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v))]

variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}
  {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} {r : DworkFamily.St.Rep p C.N} (D : AlgebraicHeckeCharacterData.Data C k r w)

theorem lAt_unit (σ : k →+* PadicHodge.Qp p) (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ) (hu : ‖(u : AdelicSymplecticBasics.Fv k v)‖ = 1) :
    ‖(WeilDeligneTheory.R.lAt σ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u) : PadicHodge.Qp p)‖ = 1 := by
  obtain ⟨v', τ, h⟩ := WeilDeligneTheory.R.exists_ellAdicCharacterLocal σ
  rw [h.lAt]
  refine norm_unit h ?_
  exact QuaternionJacquetLanglands.HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 (CharacterOnLocalUnits.localIdele_mem_integral_of_norm_eq_one v u hu) v'

structure FiniteOrderCharacterData where
  φ : AutomorphicRepresentationsGL.Hecke k
  one : ∀ x, φ.χ (x, 1) = 1
  loc : ∀ (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ), ‖(u : AdelicSymplecticBasics.Fv k v)‖ = 1 → φ.loc v u = (D.η.loc v u)⁻¹
  θ : GQ → (AutomorphyLiftingStatement.Ol p)ˣ
  ch : LocalCoefficients.IsRChar D.j (D.η.mul φ) D.a θ

theorem exists_th (hk : IsGround C k) (hw : 2 * (p ^ 2 - 1) ∣ w) : Nonempty (FiniteOrderCharacterData D) := by
  obtain ⟨φ, h1, -, h3⟩ := CharacterOnLocalUnits.exists_phi D hk hw
  have al : LocalCoefficients.Alg (D.η.mul φ) D.a := fun x hx hp => by
    refine Eq.trans ?_ (D.alg x hx hp)
    change D.η.χ x * φ.χ x = D.η.χ x
    rw [show x = (x.1, 1) from Prod.ext rfl hx, h1, mul_one]
  obtain ⟨θ, hθ⟩ := LocalCoefficients.rChar (D.η.mul φ) D.a al D.j
  exact ⟨⟨φ, h1, h3, θ, hθ⟩⟩

variable {D} (T : FiniteOrderCharacterData D)

noncomputable def ψ (g : GQ) : PadicHodge.Qp p := ((T.θ g).1 : PadicHodge.Qp p) / DeterminantWeightDivisibility.del r g

theorem loc_mul (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ) : (D.η.mul T.φ).loc v u = D.η.loc v u * T.φ.loc v u := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]
  rfl

theorem psi_loc (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (x : (AutomorphicRepresentationsGL.ptk k P hP).W) (hx : (x : CharactersWithLocalConditions.G) ∈ DworkFamily.St.Gal k) :
    ψ T (x : CharactersWithLocalConditions.G) = D.j.symm ((T.φ.loc (AutomorphicRepresentationsGL.ptk k P hP).v (WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) x) : ℂˣ) : ℂ) := by
  refine (div_eq_iff (DeterminantWeightDivisibility.del_ne _)).2 ((T.ch.loc P hP x).trans ?_)
  erw [loc_mul, Units.val_mul, map_mul, CharacterOnLocalUnits.val_loc D P hP x hx]
  exact (mul_assoc _ _ _).trans ((mul_left_comm _ _ _).trans rfl)

theorem w_gal {P : Ideal CharactersWithLocalConditions.Zb} [P.IsMaximal] {x : CharactersWithLocalConditions.G} (h : x ∈ WeilDeligneTheory.WW k P) : x ∈ DworkFamily.St.Gal k := (WeilDeligneTheory.weilGroup_le_loc h).2

theorem cont_theta : ContinuousOn (fun g => ((T.θ g).1 : PadicHodge.Qp p)) (DworkFamily.St.Gal k) :=
  T.ch.ch.2

theorem cont_psi (hL : Linked C k w ι f r) : ContinuousOn (ψ T) (DworkFamily.St.Gal k) :=
  (cont_theta T).div (DeterminantWeightDivisibility.del_cont hL) fun g _ => DeterminantWeightDivisibility.del_ne g

theorem theta_mul {a b : GQ} (ha : a ∈ DworkFamily.St.Gal k) (hb : b ∈ DworkFamily.St.Gal k) : T.θ (a * b) = T.θ a * T.θ b :=
  T.ch.ch.1 a ha b hb

theorem psi_mul (hL : Linked C k w ι f r) {a b : GQ} (ha : a ∈ DworkFamily.St.Gal k) (hb : b ∈ DworkFamily.St.Gal k) :
    ψ T (a * b) = ψ T a * ψ T b := by
  simp only [ψ, theta_mul T ha hb, DeterminantWeightDivisibility.del_mul hL ha hb, Units.val_mul]
  exact mul_div_mul_comm _ _ _ _

theorem psi_fin (hL : Linked C k w ι f r) : ∃ M : ℕ, 0 < M ∧ ∀ g ∈ DworkFamily.St.Gal k, ψ T g ^ M = 1 := by
  obtain ⟨M, M0, hM⟩ := isOfFinOrder_iff_pow_eq_one.1 (QuaternionJacquetLanglands.UnitaryRestriction.fin_ord T.φ T.one)
  refine ⟨M, M0, fun g hg => (algebraMap (PadicAlgCl p) ℂ_[p]).injective (Eq.trans ?_ (map_one _).symm)⟩
  refine Z.PadicHeckeCharacter.eq_of_frob (ψ := fun _ => 1) ((algebraMap_isometry (PadicAlgCl p) ℂ_[p]).continuous.comp_continuousOn
    ((cont_psi T hL).pow M)) continuousOn_const (Filter.Eventually.of_forall fun v φ hφ => ?_) g hg
  have hv : v.ideal.IsMaximal := v.isMaximal
  have m : φ ∈ WeilDeligneTheory.WW k v.ideal := inv_inv φ ▸ inv_mem (Subgroup.subset_closure (Z.PadicHeckeCharacter.isFrob_iff.1 hφ))
  refine (congrArg _ (show ψ T φ ^ M = 1 from ?_)).trans (map_one _)
  rw [show φ = ((⟨φ, m⟩ : (AutomorphicRepresentationsGL.ptk k v.ideal hv).W) : CharactersWithLocalConditions.G) from rfl, psi_loc T _ hv _ (w_gal m), ← map_pow,
    ← Units.val_pow_eq_pow_val]
  have q : ∀ (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ), T.φ.loc v u ^ M = 1 := fun v u => by
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply]; exact DFunLike.congr_fun hM _
  erw [q _ _]
  rw [Units.val_one, map_one]

theorem norm_eq_one_of_ord_eq_zero (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ) (h : WeilDeligneTheory.E.F.od u = 0) : ‖(u : AdelicSymplecticBasics.Fv k v)‖ = 1 :=
  (SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ u)).trans (by rw [h, neg_zero, zpow_zero])

theorem rec_unit {P : Ideal CharactersWithLocalConditions.Zb} (hP : P.IsMaximal) {g : CharactersWithLocalConditions.G} (hg : g ∈ WeilDeligneTheory.LocalInertiaGroup k P) :
    ∃ x : (AutomorphicRepresentationsGL.ptk k P hP).W, (x : CharactersWithLocalConditions.G) = g ∧ WeilDeligneTheory.E.F.od (WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) x) = 0 := by
  refine ⟨⟨g, WeilDeligneTheory.localInertiaGroup_le_weilGroup hg⟩, rfl, ?_⟩
  refine (WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (AutomorphicRepresentationsGL.ptk k P hP) ⟨g, WeilDeligneTheory.localInertiaGroup_le_weilGroup hg⟩).trans ?_
  change -WeilDeligneTheory.deg k P g = 0
  rw [show WeilDeligneTheory.deg k P g = 0 from WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup hg, neg_zero]

theorem psi_off (hL : Linked C k w ι f r) {P : Ideal CharactersWithLocalConditions.Zb} (hP : P.IsMaximal) (hp : (p : CharactersWithLocalConditions.Zb) ∉ P) {g : CharactersWithLocalConditions.G}
    (hg : g ∈ WeilDeligneTheory.LocalInertiaGroup k P) : ψ T g = 1 := by
  obtain ⟨x, rfl, z⟩ := rec_unit hP hg
  have hu := norm_eq_one_of_ord_eq_zero (k := k) (AutomorphicRepresentationsGL.ptk k P hP).v _ z
  have hv : (AutomorphicRepresentationsGL.ptk k P hP).v.asIdeal = P.under (𝓞 k) := rfl
  have off : (p : 𝓞 k) ∉ (AutomorphicRepresentationsGL.ptk k P hP).v.asIdeal := by
    intro h
    refine hp ?_
    have q := Ideal.mem_comap.1 (hv ▸ h)
    rwa [map_natCast] at q
  erw [psi_loc T P hP x hg.2, T.loc _ _ hu, CharacterOnLocalUnits.eta_unr D hL off _ hu, inv_one, Units.val_one, map_one]

theorem norm_psi_sub_one_lt_one (hk : IsGround C k) (hw : 2 * (p ^ 2 - 1) ∣ w) (hL : Linked C k w ι f r) {P : Ideal CharactersWithLocalConditions.Zb}
    (hP : P.IsMaximal) {g : CharactersWithLocalConditions.G} (hg : g ∈ WeilDeligneTheory.LocalInertiaGroup k P) : ‖ψ T g - 1‖ < 1 := by
  obtain ⟨x, rfl, z⟩ := rec_unit hP hg
  have hu := norm_eq_one_of_ord_eq_zero (k := k) (AutomorphicRepresentationsGL.ptk k P hP).v _ z
  set v := (AutomorphicRepresentationsGL.ptk k P hP).v
  set u := WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) x
  have a1 : ∀ τ : k →+* ℂ, ‖(WeilDeligneTheory.R.lAt (D.j.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u) : PadicHodge.Qp p) ^ (-D.a τ) - 1‖ < 1 := fun τ => by
    obtain ⟨g, rfl⟩ := emb_onto k τ
    rw [D.wt]
    obtain ⟨c, rfl⟩ := hw
    have n1 := lAt_unit (D.j.symm.toRingHom.comp (emb k g)) v u hu
    have q := Res.lAt_cong hk (D.j.symm.toRingHom.comp (emb k g)) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u) n1
    set y := (WeilDeligneTheory.R.lAt (D.j.symm.toRingHom.comp (emb k g)) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u) : PadicHodge.Qp p)
    have hy : ‖y ^ (p ^ 2 - 1)‖ = 1 := by rw [norm_pow, n1, one_pow]
    rw [show -(((2 * (p ^ 2 - 1) * c : ℕ) : ℤ) * D.m g) = ((p ^ 2 - 1 : ℕ) : ℤ) * (-(2 * c * D.m g)) by push_cast; ring,
      zpow_mul, zpow_natCast]
    have P : ∀ n : ℕ, ‖(y ^ (p ^ 2 - 1)) ^ n - 1‖ < 1 := fun n => by
      simpa using Res.norm_sub_pow_lt q (by simp) n
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (-(2 * c * D.m g))
    · rw [hn, zpow_natCast]; exact P n
    · rw [hn, zpow_neg, zpow_natCast, CharacterOnLocalUnits.inv_sub_one_of_norm _ (by rw [norm_pow, hy, one_pow])]
      exact P n
  have hA := CharacterOnLocalUnits.prod_sub_one_lt Finset.univ _ a1
  have hd : ‖DeterminantWeightDivisibility.del r (x : CharactersWithLocalConditions.G) - 1‖ < 1 := hL.det _ hg.2
  have nd : ‖DeterminantWeightDivisibility.del r (x : CharactersWithLocalConditions.G)‖ = 1 := DeterminantWeightDivisibility.del_norm hL hg.2
  have e : ((T.θ (x : CharactersWithLocalConditions.G)).1 : PadicHodge.Qp p) = ∏ τ, (WeilDeligneTheory.R.lAt (D.j.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u) : PadicHodge.Qp p) ^ (-D.a τ) := by
    refine (T.ch.loc P hP x).trans ?_
    erw [loc_mul, T.loc _ _ hu]
    rw [mul_inv_cancel, Units.val_one, map_one]
    exact one_mul _
  rw [ψ, div_sub_one (DeterminantWeightDivisibility.del_ne _), norm_div, nd, div_one, e, ← sub_sub_sub_cancel_right _ _ (1 : PadicHodge.Qp p)]
  exact (PadicAlgCl.isNonarchimedean p |> fun na => by
    refine lt_of_le_of_lt ?_ (max_lt hA hd)
    rw [← norm_neg (DeterminantWeightDivisibility.del r (x : CharactersWithLocalConditions.G) - 1), sub_eq_add_neg]
    exact na _ _)

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.FiniteOrderTwistCharacter
