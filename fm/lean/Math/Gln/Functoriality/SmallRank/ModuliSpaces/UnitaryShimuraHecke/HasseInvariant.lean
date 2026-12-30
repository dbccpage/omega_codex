import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleCharts
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverLocalRing
section
open TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
namespace Om
variable {κ 𝒯 : Type} [Field κ] [IsAlgClosed κ] [CommRing 𝒯] [Algebra κ 𝒯] [Module.Finite κ 𝒯]
theorem surj_alg (h : 𝒯 →ₐ[κ] κ) : Function.Surjective h := fun c => ⟨algebraMap κ 𝒯 c, by simp⟩
theorem ker_max (h : 𝒯 →ₐ[κ] κ) : (RingHom.ker h).IsMaximal := RingHom.ker_isMaximal_of_surjective h (surj_alg h)
theorem ker_inj {h h' : 𝒯 →ₐ[κ] κ} (e : RingHom.ker h = RingHom.ker h') : h = h' := by
  ext t
  have : t - algebraMap κ 𝒯 (h t) ∈ RingHom.ker h := by simp [RingHom.mem_ker]
  rw [e, RingHom.mem_ker] at this
  simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  exact this.symm
theorem max_ker (m : Ideal 𝒯) [hm : m.IsMaximal] : ∃ h : 𝒯 →ₐ[κ] κ, RingHom.ker h = m := by
  letI := Ideal.Quotient.field m
  haveI : Module.Finite κ (𝒯 ⧸ m) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ κ m).toLinearMap
    Ideal.Quotient.mk_surjective
  have hb : Function.Bijective (algebraMap κ (𝒯 ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : κ ≃ₐ[κ] (𝒯 ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId κ _) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ κ m), ?_⟩
  ext t
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
theorem finite_pts : Finite (𝒯 →ₐ[κ] κ) := by
  haveI : IsArtinianRing 𝒯 := isArtinian_of_tower κ inferInstance
  exact Finite.of_injective (fun h => (⟨RingHom.ker h, (ker_max h).isPrime⟩ : PrimeSpectrum 𝒯))
    fun h h' e => ker_inj (congrArg PrimeSpectrum.asIdeal e)
theorem count (J : Ideal 𝒯) (z₀ : 𝒯 →ₐ[κ] κ) (hz : J ≤ RingHom.ker z₀)
    (hJ : ∀ h : 𝒯 →ₐ[κ] κ, J ≤ RingHom.ker h → h = z₀)
    (ht : ∀ h : 𝒯 →ₐ[κ] κ, ∃ A : 𝒯 ≃ₐ[κ] 𝒯, z₀.comp A.toAlgHom = h) :
    Nat.card (𝒯 →ₐ[κ] κ) * Module.finrank κ (𝒯 ⧸ J) = Module.finrank κ 𝒯 ↔ J * J = J := by
  classical
  haveI : IsArtinianRing 𝒯 := isArtinian_of_tower κ inferInstance
  haveI : IsNoetherianRing 𝒯 := IsNoetherianRing.of_finite κ 𝒯
  haveI := finite_pts (κ := κ) (𝒯 := 𝒯)
  letI : Fintype (𝒯 →ₐ[κ] κ) := Fintype.ofFinite _
  set m₀ := RingHom.ker z₀ with hm₀
  obtain ⟨n₁, hn₁⟩ := IsArtinian.monotone_stabilizes (R := 𝒯) (M := 𝒯)
    ⟨fun n => OrderDual.toDual (m₀ ^ n), fun a b hab => Ideal.pow_le_pow_right hab⟩
  have hrad : m₀ ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hJP, hP⟩ => ?_
    haveI := IsArtinianRing.isMaximal_of_isPrime P
    obtain ⟨h, rfl⟩ := max_ker (κ := κ) P
    rw [hJ h hJP]
  obtain ⟨n₂, hn₂⟩ := J.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  have hnil : ⨅ h : 𝒯 →ₐ[κ] κ, RingHom.ker h ≤ (⊥ : Ideal 𝒯).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨_, hP⟩ => ?_
    haveI := IsArtinianRing.isMaximal_of_isPrime P
    obtain ⟨h, rfl⟩ := max_ker (κ := κ) P
    exact iInf_le _ h
  obtain ⟨n₃, hn₃⟩ := (⊥ : Ideal 𝒯).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  set n := n₁ + n₂ + n₃ + 1 with hn
  have hstab : ∀ m, n ≤ m → m₀ ^ m = m₀ ^ n := fun m hm => by
    have a := hn₁ m (by omega)
    have b := hn₁ n (by omega)
    exact (OrderDual.toDual.injective a).symm.trans (OrderDual.toDual.injective b)
  have hQJ : m₀ ^ n ≤ J := (Ideal.pow_le_pow_right (by omega)).trans
    ((Ideal.pow_right_mono hrad n₂).trans hn₂)
  let Q : (𝒯 →ₐ[κ] κ) → Ideal 𝒯 := fun h => RingHom.ker h ^ n
  have hcop : Pairwise (fun a b => IsCoprime (Q a) (Q b)) := fun a b hab => by
    have : IsCoprime (RingHom.ker a) (RingHom.ker b) := by
      rw [Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne (ker_max a) (ker_max b) fun e => hab (ker_inj e)
    exact this.pow
  have hinf : ⨅ h, Q h = ⊥ := by
    have h1 := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := Q)
      (fun a _ b _ hab => hcop hab)
    have h2 : ∏ h, Q h = (∏ h : 𝒯 →ₐ[κ] κ, RingHom.ker h) ^ n := by rw [Finset.prod_pow]
    have h3 : (∏ h : 𝒯 →ₐ[κ] κ, RingHom.ker h) ≤ (⊥ : Ideal 𝒯).radical :=
      (Ideal.prod_le_inf.trans (by simp [Finset.inf_eq_iInf])).trans hnil
    have h4 : ∏ h, Q h ≤ ⊥ := by
      rw [h2]
      exact (Ideal.pow_le_pow_right (by omega)).trans ((Ideal.pow_right_mono h3 n₃).trans hn₃)
    simp only [Finset.mem_univ, iInf_pos] at h1
    rw [← h1]; exact le_bot_iff.1 h4
  let Ψ : 𝒯 →ₗ[κ] ∀ h, 𝒯 ⧸ Q h := LinearMap.pi fun h => (Ideal.Quotient.mkₐ κ (Q h)).toLinearMap
  have hΨ : Function.Bijective Ψ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have : x ∈ ⨅ h, Q h := (Ideal.mem_iInf).2 fun h =>
        Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hx h)
      rw [hinf] at this
      exact this
    · intro y
      obtain ⟨z, hz'⟩ := Ideal.quotientInfToPiQuotient_surj (I := Q) hcop y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨x, funext fun h => (Ideal.quotientInfToPiQuotient_mk' Q x h).trans (congrFun hz' h)⟩
  have hd : ∀ h, Module.finrank κ (𝒯 ⧸ Q h) = Module.finrank κ (𝒯 ⧸ m₀ ^ n) := fun h => by
    obtain ⟨A, hA⟩ := ht h
    have e1 : RingHom.ker h = (m₀).comap A.toRingEquiv.toRingHom := by
      ext t
      simp only [RingHom.mem_ker, Ideal.mem_comap, hm₀, ← hA]
      rfl
    have e2 : m₀ ^ n = (Q h).map A := by
      simp only [Q]
      rw [Ideal.map_pow, e1]
      congr 1
      exact (Ideal.map_comap_of_surjective _ A.surjective _).symm
    exact (Ideal.quotientEquivAlg (Q h) (m₀ ^ n) A e2).toLinearEquiv.finrank_eq
  have htot : Module.finrank κ 𝒯 = Nat.card (𝒯 →ₐ[κ] κ) * Module.finrank κ (𝒯 ⧸ m₀ ^ n) := by
    rw [(LinearEquiv.ofBijective Ψ hΨ).finrank_eq, Module.finrank_pi_fintype, Finset.sum_congr rfl fun h _ => hd h]
    simp [Nat.card_eq_fintype_card]
  have hcard : 0 < Nat.card (𝒯 →ₐ[κ] κ) := Nat.card_pos_iff.2 ⟨⟨z₀⟩, inferInstance⟩
  have hmm : m₀ ^ n * m₀ ^ n = m₀ ^ n := by rw [← pow_add]; exact hstab _ (by omega)
  rw [htot]
  constructor
  · intro e
    have e1 := Nat.eq_of_mul_eq_mul_left hcard e
    let fa : (𝒯 ⧸ m₀ ^ n) →ₐ[κ] (𝒯 ⧸ J) := Ideal.Quotient.factorₐ κ hQJ
    have hs : Function.Surjective fa := Ideal.Quotient.factor_surjective hQJ
    have hi : Function.Injective fa.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e1.symm).2 hs
    have hJQ : J ≤ m₀ ^ n := fun t ht' => by
      have : fa (Ideal.Quotient.mk _ t) = fa 0 := by
        rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 ht'
      exact Ideal.Quotient.eq_zero_iff_mem.1 (hi this)
    rw [le_antisymm hJQ hQJ, hmm]
  · intro e
    have hpow : ∀ r : ℕ, J ^ (r + 1) = J := fun r => by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, ih, e]
    have hJQ : J ≤ m₀ ^ n := by
      have := Ideal.pow_right_mono hz n
      rwa [show n = (n - 1) + 1 by omega, hpow] at this
    rw [le_antisymm hJQ hQJ]
end Om
end UnitaryShimuraModels
end
end
section
open TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
namespace Om
theorem ker_proj {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] [Module.Finite T V] [Module.Projective T V]
    (A : Module.End T V) (c c' : T) (hu : IsUnit (c - c'))
    (h : (A - algebraMap T _ c) * (A - algebraMap T _ c') = 0) :
    Module.Finite T (LinearMap.ker (A - algebraMap T (Module.End T V) c)) ∧
      Module.Projective T (LinearMap.ker (A - algebraMap T (Module.End T V) c)) := by
  set K := LinearMap.ker (A - algebraMap T (Module.End T V) c) with hK
  obtain ⟨w, hw⟩ := hu
  set ui : T := ↑w⁻¹
  have hc : ui * (c - c') = 1 := by rw [← hw]; exact Units.inv_mul w
  set P : Module.End T V := ui • (A - algebraMap T _ c') with hP
  have hPK : ∀ v, P v ∈ K := fun v => by
    rw [hK, LinearMap.mem_ker, hP, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, h, LinearMap.zero_apply,
      smul_zero]
  have hfix : ∀ x ∈ K, P x = x := fun x hx => by
    have hx' : A x = c • x := by
      have := LinearMap.mem_ker.1 hx
      rwa [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
    rw [hP, LinearMap.smul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, hx', ← sub_smul, smul_smul, hc,
      one_smul]
  let r : V →ₗ[T] K := LinearMap.codRestrict K P hPK
  have hrs : r ∘ₗ K.subtype = LinearMap.id := by
    ext ⟨x, hx⟩
    exact hfix x hx
  have hsurj : Function.Surjective r := fun y => ⟨y, Subtype.ext (hfix y y.2)⟩
  exact ⟨Module.Finite.of_surjective r hsurj, Module.Projective.of_split K.subtype r hrs⟩
theorem exists_basis_away {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Projective A M] (N : ℕ) (𝔭 : PrimeSpectrum A) (hN : Module.rankAtStalk M 𝔭 = N) :
    ∃ r, r ∉ 𝔭.asIdeal ∧ ∀ (B : Type) [CommRing B] [Algebra A B] [IsLocalization.Away r B],
      Nonempty (Module.Basis (Fin N) B (B ⊗[A] M)) := by
  haveI := Module.finitePresentation_of_projective A M
  let S := 𝔭.asIdeal.primeCompl
  let Rₛ := Localization.AtPrime 𝔭.asIdeal
  let Mₛ := LocalizedModule S M
  haveI : Module.Free Rₛ Mₛ := Module.free_of_flat_of_isLocalRing
  let b : Module.Basis (Fin N) Rₛ Mₛ := Module.finBasisOfFinrankEq _ _ hN
  obtain ⟨r, hr, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers S
    (LocalizedModule.mkLinearMap S M) Rₛ b
  refine ⟨r, hr, fun B _ _ _ => ?_⟩
  let Loc := Localization (Submonoid.powers r)
  let eq : Loc ≃ₐ[A] B := IsLocalization.algEquiv (Submonoid.powers r) Loc B
  letI : Algebra Loc B := eq.toAlgHom.toRingHom.toAlgebra
  haveI : IsScalarTower A Loc B := IsScalarTower.of_algebraMap_eq fun x => (eq.commutes x).symm
  have h1 := LocalizedModule.isBaseChange (Submonoid.powers r) M
  have h2 : IsBaseChange B (TensorProduct.mk Loc B (LocalizedModule.Away r M) 1) := TensorProduct.isBaseChange _ _ _
  have h3 := h1.comp h2
  exact ⟨(Algebra.TensorProduct.basis B b').map h3.equiv.symm⟩
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
theorem exists_hodgeBundleChart (sx : ShEx) (ob : ModuliObjectBaseChange) [IsDedekindDomain R] (hi : Function.Injective s₀) (hok : i.Ok s₀) (S : Sh i s₀)
    (x : S.X) : ∃ (U : S.X.Opens) (hU : IsAffineOpen U), x ∈ U ∧ Nonempty (Ch S hU) := by
  obtain ⟨U₀, hU₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.X.Opens) from trivial)
  let e₀ : Sp Γ(S.X, U₀) ⟶ Sp R := hU₀.fromSpec ≫ S.f
  let str₀ : R →+* Γ(S.X, U₀) := (Spec.preimage e₀).hom
  have hs₀ : hU₀.fromSpec ≫ S.f = spm str₀ := (Spec.map_preimage e₀).symm
  obtain ⟨u, hu⟩ := S.pt_surj str₀ (hU₀.fromSpec ≫ S.c) (by rw [Category.assoc]; exact hs₀)
  obtain ⟨d, Dv, hD, -, hR⟩ := (((sx k D i R s₀ hi hok).2 S).2 Γ(S.X, U₀) str₀ u hU₀.fromSpec U₀ hU₀
    (top_le_fromSpec hU₀ le_rfl) hu.symm).1
  have hq := Obj.quad D Dv (str₀.comp s₀)
  have hu' : IsUnit ((str₀.comp s₀) (D.τ D.a) - (str₀.comp s₀) (D.τ D.a')) := by
    rw [← map_sub]; exact hok.2.2.map str₀
  obtain ⟨f1, f2⟩ := ker_proj (Dv D.a) _ _ hu' hq
  let 𝔭 := hU₀.primeIdealOf ⟨x, hx⟩
  have hr : Module.rankAtStalk (LinearMap.ker (Dv D.a - algebraMap _ (Module.End _ d.V) ((str₀.comp s₀) (D.τ D.a)))) 𝔭
      = D.N := by rw [Algebra.algebraMap_eq_smul_one]; exact hR 𝔭
  obtain ⟨r, hr𝔭, hB⟩ := exists_basis_away D.N 𝔭 hr
  have hU := hU₀.basicOpen r
  have hxU : x ∈ S.X.basicOpen r := by
    have h1 : 𝔭 ∈ hU₀.fromSpec ⁻¹ᵁ S.X.basicOpen r := by
      rw [hU₀.fromSpec_preimage_basicOpen]; exact hr𝔭
    have h2 : hU₀.fromSpec 𝔭 = x := hU₀.fromSpec_primeIdealOf ⟨x, hx⟩
    rw [← h2]; exact h1
  haveI := hU₀.isLocalization_basicOpen r
  obtain ⟨bas⟩ := hB Γ(S.X, S.X.basicOpen r)
  let al := algebraMap Γ(S.X, U₀) Γ(S.X, S.X.basicOpen r)
  obtain ⟨u₁, g, h₁⟩ := (ob k D Γ(S.X, U₀) Γ(S.X, S.X.basicOpen r) al).1 i u
  obtain ⟨⟨d₁⟩, -⟩ := lieEx_holds Γ(S.X, S.X.basicOpen r) D.g u₁.X
  obtain ⟨e, -, he⟩ := tan_e h₁.1 d d₁
  obtain ⟨f₁, hf⟩ := Fr.of_basis e (Dv D.a) _ _ hu' hq bas
  have hal : spm al ≫ hU₀.fromSpec = hU.fromSpec := res_spec hU₀ hU (S.X.basicOpen_le r)
  refine ⟨_, hU, hxU, ⟨Ch.mk (al.comp str₀) ?_ ⟨u₁, d₁, f₁⟩ ?_ (Obj.Φ e (Dv D.a))
    (Obj.isDifferential_baseChange h₁.1 d d₁ e he (h₁.2.1 _) _ (hD _)) hf⟩⟩
  · rw [SpecialisationMapLemmas.specMap_comp₂₄, ← hs₀, ← hal, Category.assoc]
  · show _ = S.pt (al.comp str₀) u₁
    rw [S.pt_bc str₀ al u u₁ g h₁, hu, ← hal, Category.assoc]
theorem mat_eq {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] {n : ℕ} {b : Fin n → V}
    (h : LinearIndependent T b) {m m' : Matrix (Fin n) (Fin n) T}
    (e : ∀ j, ∑ l, m j l • b l = ∑ l, m' j l • b l) : m = m' := by
  ext j r
  have key : ∑ l, (m j l - m' j l) • b l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, e j, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 h _ key r)
variable {S : Sh i s₀} {U₁ U₂ U₃ : S.X.Opens} {h₁ : IsAffineOpen U₁} {h₂ : IsAffineOpen U₂} {h₃ : IsAffineOpen U₃}
theorem transition_cocycle (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (h12 : IsAffineOpen (U₁ ⊓ U₂)) (h23 : IsAffineOpen (U₂ ⊓ U₃))
    (h13 : IsAffineOpen (U₁ ⊓ U₃)) (hW : IsAffineOpen ((U₁ ⊓ U₂) ⊓ U₃)) (K₁ : Ch S h₁) (K₂ : Ch S h₂) (K₃ : Ch S h₃)
    {c12 : Γ(S.X, U₁ ⊓ U₂)} {c23 : Γ(S.X, U₂ ⊓ U₃)} {c13 : Γ(S.X, U₁ ⊓ U₃)} (g12 : Chg K₁ K₂ c12)
    (g23 : Chg K₂ K₃ c23) (g13 : Chg K₁ K₃ c13) :
    S.X.presheaf.map (homOfLE (inf_le_left : (U₁ ⊓ U₂) ⊓ U₃ ≤ _)).op c12 *
      S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ ⊓ U₃)).op c23 =
    S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ ⊓ U₃)).op c13 := by
  have l1 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ := inf_le_left.trans inf_le_left
  have l2 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ := inf_le_left.trans inf_le_right
  have l3 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₃ := inf_le_right
  have s1 : spm (res l1) ≫ h₁.fromSpec = hW.fromSpec := res_spec h₁ hW _
  have s2 : spm (res l2) ≫ h₂.fromSpec = hW.fromSpec := res_spec h₂ hW _
  have s3 : spm (res l3) ≫ h₃.fromSpec = hW.fromSpec := res_spec h₃ hW _
  obtain ⟨v, e, g, b, f1, -⟩ := fr_ex ob K₁.C (res l1)
  obtain ⟨g', b', f2⟩ := two_charts ob K₁ K₂ (s1.trans s2.symm) f1
  obtain ⟨g'', b'', f3⟩ := two_charts ob K₁ K₃ (s1.trans s3.symm) f1
  have t12 : ⊤ ≤ (spm (res l1) ≫ h₁.fromSpec) ⁻¹ᵁ (U₁ ⊓ U₂) := by
    rw [s1]; exact top_le_fromSpec hW inf_le_left
  have t13 : ⊤ ≤ (spm (res l1) ≫ h₁.fromSpec) ⁻¹ᵁ (U₁ ⊓ U₃) := by
    rw [s1]; exact top_le_fromSpec hW (le_inf l1 l3)
  have t23 : ⊤ ≤ (spm (res l2) ≫ h₂.fromSpec) ⁻¹ᵁ (U₂ ⊓ U₃) := by
    rw [s2]; exact top_le_fromSpec hW (le_inf l2 l3)
  obtain ⟨m12, a12, d12⟩ := g12 _ _ _ v e g g' b b' t12 f1 f2 (s1.trans s2.symm)
  obtain ⟨m13, a13, d13⟩ := g13 _ _ _ v e g g'' b b'' t13 f1 f3 (s1.trans s3.symm)
  obtain ⟨m23, a23, d23⟩ := g23 _ _ _ v e g' g'' b' b'' t23 f2 f3 (s2.trans s3.symm)
  obtain ⟨De, c, -, -, q3⟩ := mat_of hs K₁ K₃ (s1.trans s3.symm) f1 f3
  have hm : m12 * m23 = m13 := mat_eq q3.1 fun j => by
    rw [← a13 j, a12 j]
    simp only [Matrix.mul_apply, Finset.sum_smul, a23, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  have e12 : evalAt _ _ t12 c12 = S.X.presheaf.map (homOfLE (inf_le_left : (U₁ ⊓ U₂) ⊓ U₃ ≤ _)).op c12 :=
    congrArg (fun ρ : _ →+* _ => ρ c12) (ev_of h12 (res inf_le_left) t12 ((res_spec h12 hW _).trans s1.symm))
  have e13 : evalAt _ _ t13 c13 = S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ ⊓ U₃)).op c13 :=
    congrArg (fun ρ : _ →+* _ => ρ c13) (ev_of h13 (res _) t13 ((res_spec h13 hW _).trans s1.symm))
  have e23 : evalAt _ _ t23 c23 = S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ ⊓ U₃)).op c23 :=
    congrArg (fun ρ : _ →+* _ => ρ c23) (ev_of h23 (res _) t23 ((res_spec h23 hW _).trans s2.symm))
  rw [← e12, ← e13, ← e23, ← d12, ← d23, ← d13, ← hm, Matrix.det_mul]
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS Om
theorem sep_of {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) [IsSeparated f] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩
theorem sh_sep {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : IsSeparated S.f := by
  have : IsSeparated S.π := by
    obtain ⟨m, N, h, j, hf, hj, hq, e⟩ := S.qp
    rw [← e]; infer_instance
  haveI := S.cl
  show IsSeparated (S.c ≫ S.π)
  infer_instance
theorem hodgeBundleExists_of_shimuraModelExists (sx : ShEx) (ob : ModuliObjectBaseChange) : HodgeBundleExists₂ := by
  intro k _ _ D i R _ _ s₀ S hi hok
  have := ShimuraModelExistence.of_qproj S.π S.qp
  haveI := S.cl
  haveI : QuasiCompact S.f := by show QuasiCompact (S.c ≫ S.π); infer_instance
  haveI : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  haveI := sh_sep S
  haveI : S.X.IsSeparated := sep_of S.f
  choose U hU hxU hCh using exists_hodgeBundleChart sx ob hi hok S
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set S.X)) (fun x => (U x).2)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  let K : ∀ a : t, Ch S (hU a.1) := fun a => (hCh a.1).some
  choose c hc using fun a a' : t => chg_ex ob hok.2.2 hok.1 ((hU a.1).inf (hU a'.1)) (K a) (K a')
  let ω : Coc S.X :=
    { I := t
      U := fun a => U a.1
      aff := fun a => hU a.1
      cov := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
        obtain ⟨hyt, hx⟩ := Set.mem_iUnion.1 hy
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hyt⟩, hx⟩
      c := c
      coc := fun a b e => transition_cocycle ob hok.2.2 ((hU a.1).inf (hU b.1)) ((hU b.1).inf (hU e.1)) ((hU a.1).inf (hU e.1))
        (((hU a.1).inf (hU b.1)).inf (hU e.1)) (K a) (K b) (K e) (hc a b) (hc b e) (hc a e) }
  refine ⟨ω, ⟨⟨fun a => (K a).str, fun a => (K a).C.u, fun a => (K a).hu, fun a => (K a).C.d, fun a => (K a).Da,
    fun a => (K a).hD, fun a => (K a).C.f, fun a => (K a).fr.1, fun a => (K a).fr.2, ?_⟩⟩⟩
  intro a a' T _ φ φ' v e g g' b b' h hb hb' hx t1 t2
  exact hc a a' T φ φ' v e g g' b b' h ⟨moduli_localBaseChange_of_baseChange hb, t1⟩ ⟨moduli_localBaseChange_of_baseChange hb', t2⟩ hx
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}
theorem elt (l : Loc D w) (hv : Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ)) :
    ∃ z₃ z₁ z₂ : D.Z, l.b₀ = z₃ * (l.p : D.Z) + l.b₀ ^ 2 * z₁ + (l.p : D.Z) ^ 2 * z₂ := by
  have hb : D.τ l.b₀ ∈ w.asIdeal := by
    have := (l.τ_pow 1 l.b₀).2 ⟨1, 0, by simp⟩
    rwa [pow_one] at this
  have hp : ((l.p : ℕ) : 𝓞 k) ∉ w.asIdeal ^ 2 := by
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem]
    have h0 : Valued.v (integersToCompletion w ((l.p : ℕ) : 𝓞 k)) = WithZero.exp (-1 : ℤ) := by rw [map_natCast]; exact hv
    replace h0 := ((HeightOneSpectrum.valuation_of_algebraMap (K := k) w _).symm.trans
      (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).symm).trans h0
    rw [h0, WithZero.exp_le_exp]; norm_num
  have := w.isPrime
  have e : w.asIdeal ^ 2 ⊔ Ideal.span {((l.p : ℕ) : 𝓞 k)} = w.asIdeal ^ 1 := by
    refine Ideal.eq_prime_pow_of_succ_lt_of_le w.ne_bot (lt_of_le_of_ne le_sup_left fun h => hp ?_) ?_
    · rw [h]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · rw [pow_one]
      exact sup_le (Ideal.pow_le_self (by norm_num)) ((Ideal.span_singleton_le_iff_mem _).2 l.p_mem)
  have hb' : D.τ l.b₀ ∈ w.asIdeal ^ 2 ⊔ Ideal.span {((l.p : ℕ) : 𝓞 k)} := by rw [e, pow_one]; exact hb
  obtain ⟨t, ht, a, ha, hta⟩ := Submodule.mem_sup.1 hb'
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨z, hz⟩ := l.τ_surj 2 y
  have h2 : D.τ (l.b₀ - z * (l.p : D.Z)) ∈ w.asIdeal ^ 2 := by
    have : D.τ (l.b₀ - z * (l.p : D.Z)) = t - (D.τ z - y) * ((l.p : ℕ) : 𝓞 k) := by
      rw [map_sub, map_mul, map_natCast, ← hta]; ring
    rw [this]
    exact Ideal.sub_mem _ ht (Ideal.mul_mem_right _ _ hz)
  obtain ⟨z₁, z₂, hh⟩ := (l.τ_pow 2 _).1 h2
  exact ⟨z, z₁, z₂, by linear_combination hh⟩
theorem s_mem {κ : Type} [Field κ] (l : Loc D w) (s : 𝓞 k →+* κ) (hs : l.LiesOverPlace₃ s) {x : 𝓞 k} (hx : x ∈ w.asIdeal) :
    s x = 0 := by
  have := hs x hx
  simpa using this
theorem lie_b0 {κ V : Type} [Field κ] [AddCommGroup V] [Module κ V] (l : Loc D w) (s : 𝓞 k →+* κ) (hs : l.LiesOverPlace₃ s)
    (Dv : D.O →+* Module.End κ V) (v : V) (hv : Dv l.b₀ v = 0) : Dv D.a v = s (D.τ D.a) • v := by
  have hp0 : ((l.p : ℕ) : κ) = 0 := by
    have := s_mem l s hs l.p_mem
    rwa [map_natCast] at this
  have hq := Obj.quad D Dv s
  set A := Dv D.a with hA
  set c := s (D.τ D.a) with hc
  set c' := s (D.τ D.a') with hc'
  have hcc : c' - c ≠ 0 := fun h => by
    have : s D.dis = 0 := by
      rw [Dat.dis, map_sub]; exact (neg_eq_zero.1 (by rw [neg_sub]; exact h))
    exact l.dis_notMem (SpecialisationMapLemmas.mem_of_s_mem l s hs (by simpa using this))
  have cm : Commute (A - algebraMap κ (Module.End κ V) c) (A - algebraMap κ _ c') :=
    ((Commute.refl A).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
      (Algebra.commute_algebraMap_left _ _)
  set u := A v - c • v with hu
  have hcom : ∀ (z : D.Z) (b : D.O), Dv z * Dv b = Dv b * Dv z := fun z b => by
    rw [← map_mul, ← map_mul, Subring.mem_center_iff.1 z.2 b]
  have hAu : A u = c' • u := by
    have := LinearMap.congr_fun (cm.eq.symm.trans hq) v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, LinearMap.zero_apply] at this
    exact sub_eq_zero.1 this
  have hBu : Dv l.b₀ u = 0 := by
    have e1 := LinearMap.congr_fun (hcom l.b₀ (D.a : D.O)) v
    simp only [Module.End.mul_apply] at e1
    rw [hu, map_sub, map_smul, hv, smul_zero, sub_zero]
    rw [e1, hv, map_zero]
  have hπw : D.τ l.π ∈ w.asIdeal ^ 1 := by
    rw [pow_one]
    simpa [Loc.π] using l.r_mem
  obtain ⟨z₁, z₂, hz⟩ := (l.τ_pow 1 l.π).1 hπw
  have hz' : (D.a : D.O) - (l.r : D.O) = (l.b₀ : D.O) * z₁ + (l.p : D.O) * z₂ := by
    have := congrArg (Subtype.val) hz
    simpa [Loc.π] using this
  have hrc : (l.r : κ) = c := by
    have := s_mem l s hs l.r_mem
    rw [map_sub, map_intCast, sub_eq_zero] at this
    exact this.symm
  have e1 : Dv ((D.a : D.O) - (l.r : D.O)) u = (c' - c) • u := by
    have e0 : Dv ((D.a : D.O) - (l.r : D.O)) = A - (l.r : Module.End κ V) := by rw [map_sub, map_intCast]
    rw [e0, LinearMap.sub_apply, hAu, Module.End.intCast_apply, ← hrc, sub_smul, Int.cast_smul_eq_zsmul]
  have e2 : Dv ((D.a : D.O) - (l.r : D.O)) u = 0 := by
    rw [hz', map_add, map_mul, map_mul, hcom l.b₀ _, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hBu, map_zero, zero_add, map_natCast,
      Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul κ, hp0, zero_smul]
  have hu0 : u = 0 := by
    rw [e2] at e1
    exact (smul_eq_zero.1 e1.symm).resolve_left hcc
  exact sub_eq_zero.1 hu0
section
variable {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g}
theorem surj_of_rep {𝒯 𝒯F : Type} [CommRing 𝒯] [Algebra κ 𝒯] [CommRing 𝒯F] [Algebra κ 𝒯F] [Module.Finite κ 𝒯F]
    (π : 𝒯 →ₐ[κ] 𝒯F) (hu : ∀ (W : Type) [CommRing W] [Algebra κ W] (a b : 𝒯F →ₐ[κ] W), a.comp π = b.comp π → a = b) :
    Function.Surjective π := by
  have : Epi (CommRingCat.ofHom π.toRingHom) := by
    constructor
    intro W a b h
    have h' : a.hom.comp π.toRingHom = b.hom.comp π.toRingHom := congrArg CommRingCat.Hom.hom h
    letI : Algebra κ W := (a.hom.comp (algebraMap κ 𝒯F)).toAlgebra
    let a' : 𝒯F →ₐ[κ] W := { a.hom with commutes' := fun c => rfl }
    have hcb : ∀ c, b.hom (algebraMap κ 𝒯F c) = a.hom (algebraMap κ 𝒯F c) := fun c => by
      have := congrArg (fun f : 𝒯 →+* W => f (algebraMap κ 𝒯 c)) h'
      simp only [RingHom.comp_apply] at this
      have e : π.toRingHom (algebraMap κ 𝒯 c) = algebraMap κ 𝒯F c := π.commutes c
      rw [e] at this
      exact this.symm
    let b' : 𝒯F →ₐ[κ] W := { b.hom with commutes' := hcb }
    have := hu W a' b' (by ext t; exact congrArg (fun f : 𝒯 →+* W => f t) h')
    ext t
    exact DFunLike.congr_fun this t
  have hf : RingHom.Finite (CommRingCat.ofHom π.toRingHom).hom := by
    letI := π.toRingHom.toAlgebra
    haveI : IsScalarTower κ 𝒯 𝒯F := IsScalarTower.of_algebraMap_eq fun c => (π.commutes c).symm
    exact (Module.Finite.of_restrictScalars_finite κ 𝒯 𝒯F : Module.Finite 𝒯 𝒯F)
  exact RingHom.surjective_of_epi_of_finite _ hf
end
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
  {κ : Type} [Field κ] {X X' : AbS κ D.g} {ι : D.O →+* End X}
section tor
variable {T T' : Type} [CommRing T] [Algebra κ T] [CommRing T'] [Algebra κ T']
theorem tor_zero : Loc.Tor l ι 1 (0 : X.P T) := ⟨map_zero _, smul_zero _⟩
theorem tor_add {x y : X.P T} (hx : Loc.Tor l ι 1 x) (hy : Loc.Tor l ι 1 y) : Loc.Tor l ι 1 (x + y) :=
  ⟨by rw [orderActionOnPoints, map_add]; exact (congrArg₂ _ hx.1 hy.1).trans (add_zero _),
    by rw [smul_add, hx.2, hy.2, add_zero]⟩
theorem tor_neg {x : X.P T} (hx : Loc.Tor l ι 1 x) : Loc.Tor l ι 1 (-x) :=
  ⟨by rw [orderActionOnPoints, map_neg]; exact neg_eq_zero.2 hx.1, by rw [smul_neg, hx.2, neg_zero]⟩
theorem tor_map (h : T →ₐ[κ] T') {x : X.P T} (hx : Loc.Tor l ι 1 x) : Loc.Tor l ι 1 (P.map X h x) :=
  ⟨by rw [orderActionOnPoints, SpecialisationMapLemmas.app_pmap]; exact (congrArg _ hx.1).trans (map_zero _),
    by rw [← map_nsmul, hx.2, map_zero]⟩
end tor
variable {l}
theorem trans_ex {𝒯 : Type} [CommRing 𝒯] [Algebra κ 𝒯] (x₀ : X.P 𝒯)
    (rep : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      (Loc.Tor l ι 1 x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x) ∧
        ∀ h h' : 𝒯 →ₐ[κ] T, P.map X h x₀ = P.map X h' x₀ → h = h')
    (z₀ : 𝒯 →ₐ[κ] κ) (hz : P.map X z₀ x₀ = 0) (h : 𝒯 →ₐ[κ] κ) : ∃ A : 𝒯 ≃ₐ[κ] 𝒯, z₀.comp A.toAlgHom = h := by
  have hx₀ : Loc.Tor l ι 1 x₀ := ((rep 𝒯 x₀).1).2 ⟨AlgHom.id _ _, FiniteSubgroupOrder.pmap_id X x₀⟩
  let g : X.P κ := P.map X h x₀
  have hg : Loc.Tor l ι 1 g := tor_map l h hx₀
  let gT : X.P 𝒯 := P.map X (Algebra.ofId κ 𝒯) g
  have hgT : Loc.Tor l ι 1 gT := tor_map l _ hg
  obtain ⟨a, ha⟩ := ((rep 𝒯 (x₀ + gT)).1).1 (tor_add l hx₀ hgT)
  obtain ⟨a', ha'⟩ := ((rep 𝒯 (x₀ + -gT)).1).1 (tor_add l hx₀ (tor_neg l hgT))
  have fix : ∀ b : 𝒯 →ₐ[κ] 𝒯, P.map X b gT = gT := fun b => by
    simp only [gT]
    have e0 : b.comp (Algebra.ofId κ 𝒯) = Algebra.ofId κ 𝒯 := AlgHom.ext fun c => b.commutes c
    rw [FiniteSubgroupOrder.pmap_comp, e0]
  have e1 : a.comp a' = AlgHom.id κ 𝒯 := ((rep 𝒯 x₀).2 _ _ (by
    rw [← FiniteSubgroupOrder.pmap_comp, ha', map_add, map_neg, fix, ha, FiniteSubgroupOrder.pmap_id]; abel))
  have e2 : a'.comp a = AlgHom.id κ 𝒯 := ((rep 𝒯 x₀).2 _ _ (by
    rw [← FiniteSubgroupOrder.pmap_comp, ha, map_add, fix, ha', FiniteSubgroupOrder.pmap_id]; abel))
  refine ⟨AlgEquiv.ofAlgHom a a' e1 e2, ?_⟩
  refine (rep κ g).2 _ _ ?_
  have : P.map X (z₀.comp (AlgEquiv.ofAlgHom a a' e1 e2).toAlgHom) x₀ = P.map X z₀ (P.map X a x₀) :=
    (FiniteSubgroupOrder.pmap_comp X a z₀ x₀).symm
  rw [this, ha, map_add, hz, zero_add]
  simp only [gT]
  rw [FiniteSubgroupOrder.pmap_comp]
  have e3 : z₀.comp (Algebra.ofId κ 𝒯) = AlgHom.id κ κ := AlgHom.ext fun c => by simp
  rw [e3, FiniteSubgroupOrder.pmap_id]
variable {Q : ℕ} {gA : X'.A ⟶ X.A}
theorem ker_alg {𝒯 𝒯F : Type} [CommRing 𝒯] [Algebra κ 𝒯] [CommRing 𝒯F] [Algebra κ 𝒯F] [Module.Finite κ 𝒯F]
    (F : Hom X X') (x₀ : X.P 𝒯) (xF : X.P 𝒯F)
    (rep : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      (Loc.Tor l ι 1 x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x) ∧
        ∀ h h' : 𝒯 →ₐ[κ] T, P.map X h x₀ = P.map X h' x₀ → h = h')
    (repF : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      (KernelPrimaryTorsion l ι F 1 T x ↔ ∃ h : 𝒯F →ₐ[κ] T, P.map X h xF = x) ∧
        ∀ h h' : 𝒯F →ₐ[κ] T, P.map X h xF = P.map X h' xF → h = h') :
    ∃ J : Ideal 𝒯, Module.finrank κ (𝒯 ⧸ J) = Module.finrank κ 𝒯F ∧
      ∀ (T : Type) [CommRing T] [Algebra κ T] (h : 𝒯 →ₐ[κ] T), Hom.app F _ (P.map X h x₀) = 0 ↔ J ≤ RingHom.ker h := by
  have hxF : KernelPrimaryTorsion l ι F 1 𝒯F xF := ((repF 𝒯F xF).1).2 ⟨AlgHom.id _ _, FiniteSubgroupOrder.pmap_id X xF⟩
  obtain ⟨π, hπ⟩ := ((rep 𝒯F xF).1).1 hxF.2
  have hs : Function.Surjective π := surj_of_rep π fun W _ _ a b hab =>
    (repF W (P.map X a xF)).2 a b (by rw [← hπ, FiniteSubgroupOrder.pmap_comp, FiniteSubgroupOrder.pmap_comp, hab])
  have hx₀ : Loc.Tor l ι 1 x₀ := ((rep 𝒯 x₀).1).2 ⟨AlgHom.id _ _, FiniteSubgroupOrder.pmap_id X x₀⟩
  let E := Ideal.quotientKerAlgEquivOfSurjective hs
  refine ⟨RingHom.ker π, E.toLinearEquiv.finrank_eq, fun T _ _ h => ⟨fun h0 => ?_, fun hle => ?_⟩⟩
  · obtain ⟨hF, e⟩ := ((repF T _).1).1 ⟨h0, tor_map l h hx₀⟩
    have : h = hF.comp π := (rep T (P.map X h x₀)).2 _ _ (by rw [← e, ← hπ, FiniteSubgroupOrder.pmap_comp])
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    rw [this]
    show hF (π t) = 0
    rw [ht, map_zero]
  · let hq : (𝒯 ⧸ RingHom.ker π) →ₐ[κ] T := Ideal.Quotient.liftₐ _ h fun t ht => hle ht
    let hF : 𝒯F →ₐ[κ] T := hq.comp E.symm.toAlgHom
    have e : hF.comp π = h := AlgHom.ext fun t => by
      have : E.symm (π t) = Ideal.Quotient.mk _ t := E.symm_apply_eq.2 rfl
      show hq (E.symm (π t)) = h t
      rw [this]; rfl
    have : P.map X h x₀ = P.map X hF xF := by rw [← e, ← hπ, FiniteSubgroupOrder.pmap_comp]
    rw [this]
    exact (((repF T _).1).2 ⟨hF, rfl⟩).1
theorem frob_inj [IsAlgClosed κ] {σ : κ →+* κ} (hσ : ∀ y, σ y = y ^ Q) (hQ : Q ≠ 0) {F : Hom X X'} (hF : IsFrob gA Q F)
    {x : X.P κ} (hx : Hom.app F _ x = 0) : x = 0 := by
  have hsj : Function.Surjective σ := fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (Nat.pos_of_ne_zero hQ)
    exact ⟨z, by rw [hσ, hz]⟩
  let e := RingEquiv.ofBijective σ ⟨σ.injective, hsj⟩
  have e1 := hF κ σ x hσ
  have e2 := hF κ σ (0 : X.P κ) hσ
  rw [hx] at e1
  rw [map_zero] at e2
  have h3 : spm σ ≫ x.1 = spm σ ≫ (0 : X.P κ).1 := e1.symm.trans e2
  have h4 : spm e.symm.toRingHom ≫ spm σ = 𝟙 _ := by
    rw [← SpecialisationMapLemmas.specMap_comp₂₄]
    have : e.symm.toRingHom.comp σ = RingHom.id κ := RingHom.ext fun y => e.symm_apply_apply y
    rw [this]; simp [spm]
  refine Subtype.ext ?_
  have := congrArg (spm e.symm.toRingHom ≫ ·) h3
  simpa only [← Category.assoc, h4, Category.id_comp] using this
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
  {κ : Type} [Field κ] {X X' : AbS κ D.g} {ι : D.O →+* End X} {ι' : D.O →+* End X'}
theorem app_tangent_eq_lTensor_of_isDifferential {g g' : ℕ} {Y : AbS κ g} {Y' : AbS κ g'} {d : Y.Lie} {d' : Y'.Lie} {φ : Hom Y Y'}
    {E : d.V →ₗ[κ] d'.V} (hE : Lie.IsDifferentialOf d d' φ E) (T : Type) [CommRing T] [Algebra κ T] (I : Ideal T) (h : I * I = ⊥)
    (v : I ⊗[κ] d.V) : Hom.app φ _ (d.τ T I h v) = d'.τ T I h (E.lTensor I v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact hE T I h a b
  | add a b ha hb => simp only [map_add, ha, hb]
theorem ideal_mul_self_of_injective_on_eigenspace {𝒯 : Type} [CommRing 𝒯] [Algebra κ 𝒯] (s : 𝓞 k →+* κ) (hs : l.LiesOverPlace₃ s) (x₀ : X.P 𝒯)
    (rep : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      (Loc.Tor l ι 1 x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x) ∧
        ∀ h h' : 𝒯 →ₐ[κ] T, P.map X h x₀ = P.map X h' x₀ → h = h')
    {F : Hom X X'} {V : Hom X' X} (hV : Hom.comp V F = l.p • Hom.id X) (hFl : IsOrderLinearHom ι ι' F)
    {J : Ideal 𝒯}
    (hJ : ∀ (T : Type) [CommRing T] [Algebra κ T] (h : 𝒯 →ₐ[κ] T), Hom.app F _ (P.map X h x₀) = 0 ↔ J ≤ RingHom.ker h)
    {d : X.Lie} {d' : X'.Lie} {Dm : d'.V →ₗ[κ] d.V} (hDm : Lie.IsDifferentialOf d' d V Dm) {Dv' : D.O →+* Module.End κ d'.V}
    (hDv' : ∀ b, Lie.IsDifferentialOf d' d' (End.h (ι' b)) (Dv' b))
    (hin : ∀ v, Dv' D.a v = s (D.τ D.a) • v → Dm v = 0 → v = 0) : J * J = J := by
  let T := 𝒯 ⧸ (J * J)
  let mk : 𝒯 →ₐ[κ] T := Ideal.Quotient.mkₐ κ (J * J)
  let I : Ideal T := J.map (Ideal.Quotient.mk (J * J))
  have hI : I * I = ⊥ := by
    simp only [I]
    rw [← Ideal.map_mul, Ideal.map_quotient_self]
  let xb : X.P T := P.map X mk x₀
  have txb : Loc.Tor l ι 1 xb := ((rep T xb).1).2 ⟨mk, rfl⟩
  let y : X'.P T := Hom.app F _ xb
  have h2 : P.map X' (Ideal.Quotient.mkₐ κ I) y = 0 := by
    simp only [y, xb]
    rw [← SpecialisationMapLemmas.app_pmap, FiniteSubgroupOrder.pmap_comp]
    refine (hJ _ _).2 fun t ht => ?_
    show Ideal.Quotient.mk I (Ideal.Quotient.mk (J * J) t) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ht)
  obtain ⟨u, hu⟩ := (d'.range T I hI y).2 h2
  have a1 : Hom.app V _ y = 0 := by
    have e1 : Hom.app V _ y = Hom.app (Hom.comp V F) _ xb := (Hom.comp_app V F _ xb).symm
    rw [e1, hV, Cl.app_nsmul_id]
    simpa using txb.2
  have a2 : Hom.app (End.h (ι' (l.b₀ : D.O))) _ y = 0 := by
    have e1 : Hom.app (End.h (ι' (l.b₀ : D.O))) _ y = Hom.app F _ (orderActionOnPoints ι (l.b₀ : D.O) xb) :=
      (IsogenyPointLifting.isOrderLinearHom_app hFl _ xb).symm
    have e2 : orderActionOnPoints ι (l.b₀ : D.O) xb = 0 := by simpa using txb.1
    rw [e1, e2, map_zero]
  have b1 : Dm.lTensor I u = 0 := d.inj T I hI (by rw [← app_tangent_eq_lTensor_of_isDifferential hDm, hu, a1, map_zero])
  have b2 : (Dv' (l.b₀ : D.O)).lTensor I u = 0 := d'.inj T I hI (by rw [← app_tangent_eq_lTensor_of_isDifferential (hDv' _), hu, a2, map_zero])
  let E : d'.V →ₗ[κ] d'.V × d.V := (Dv' (l.b₀ : D.O)).prod Dm
  have hE : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have c1 : Dv' (l.b₀ : D.O) v = 0 := congrArg Prod.fst hv
    have c2 : Dm v = 0 := congrArg Prod.snd hv
    exact hin v (lie_b0 l s hs Dv' v c1) c2
  have hE0 : E = LinearMap.inl κ _ _ ∘ₗ Dv' (l.b₀ : D.O) + LinearMap.inr κ _ _ ∘ₗ Dm := by
    ext v <;> simp [E]
  have hEu : E.lTensor I u = 0 := by
    rw [hE0, LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp_apply,
      LinearMap.lTensor_comp_apply, b1, b2, map_zero, map_zero, add_zero]
  have hu0 : u = 0 := Module.Flat.lTensor_preserves_injective_linearMap E hE (by rw [hEu, map_zero])
  have hy : y = 0 := by rw [← hu, hu0, map_zero]
  have hle := (hJ T mk).1 hy
  refine le_antisymm Ideal.mul_le_left fun t ht => ?_
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hle ht)
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
  {κ : Type} [Field κ] {X X' : AbS κ D.g} {ι : D.O →+* End X} {ι' : D.O →+* End X'}
theorem critA {𝒯 : Type} [CommRing 𝒯] [Algebra κ 𝒯] (x₀ : X.P 𝒯)
    (rep : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      (Loc.Tor l ι 1 x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x) ∧
        ∀ h h' : 𝒯 →ₐ[κ] T, P.map X h x₀ = P.map X h' x₀ → h = h')
    {F : Hom X X'} {V : Hom X' X} (hV : Hom.comp V F = l.p • Hom.id X) (hFl : IsOrderLinearHom ι ι' F) (hFi : IsIsog F)
    {J : Ideal 𝒯}
    (hJ : ∀ (T : Type) [CommRing T] [Algebra κ T] (h : 𝒯 →ₐ[κ] T), Hom.app F _ (P.map X h x₀) = 0 ↔ J ≤ RingHom.ker h)
    (hJJ : J * J = J) {d : X.Lie} {d' : X'.Lie} {Dm : d'.V →ₗ[κ] d.V} (hDm : Lie.IsDifferentialOf d' d V Dm)
    {Dv' : D.O →+* Module.End κ d'.V} (hDv' : ∀ b, Lie.IsDifferentialOf d' d' (End.h (ι' b)) (Dv' b))
    (z₃ z₁ z₂ : D.Z) (he : l.b₀ = z₃ * (l.p : D.Z) + l.b₀ ^ 2 * z₁ + (l.p : D.Z) ^ 2 * z₂)
    (v : d'.V) (hb0 : Dv' (l.b₀ : D.O) v = 0) (hm : Dm v = 0) : v = 0 := by
  let t : X'.P (Lie.Ex κ κ) := Lie.tS d' κ (1 ⊗ₜ v)
  have tdef : t = d'.τ (Lie.Ex κ κ) (Lie.Ex.J κ κ) Lie.Ex.J_sq (Lie.Ex.jE κ κ 1 ⊗ₜ v) := Lie.tS_tmul_eq_tau_tmul _ _ _ _
  have t1 : Hom.app (End.h (ι' (l.b₀ : D.O))) _ t = 0 := by
    rw [tdef, hDv' _ _ _ _ _ v, hb0, TensorProduct.tmul_zero, map_zero]
  have t2 : Hom.app V _ t = 0 := by
    rw [tdef, hDm _ _ _ _ v, hm, TensorProduct.tmul_zero, map_zero]
  obtain ⟨B, _, _, hB, x, hi, hx⟩ := IsogenyPointLifting.lift F hFi t
  have px : l.p • x = 0 := by
    have e1 : Hom.app V _ (Hom.app F _ x) = l.p • x := by
      rw [← Hom.comp_app, hV, Cl.app_nsmul_id]
    rw [← e1, hx, SpecialisationMapLemmas.app_pmap, t2, map_zero]
  let β : D.O := ((z₁ * l.b₀ : D.Z) : D.O)
  have hβ : β = (z₁ : D.O) * (l.b₀ : D.O) := rfl
  let y : X.P B := x - orderActionOnPoints ι β x
  have hFy : Hom.app F _ y = P.map X' hB t := by
    have e1 : orderActionOnPoints ι' (l.b₀ : D.O) (P.map X' hB t) = 0 := by
      rw [orderActionOnPoints, SpecialisationMapLemmas.app_pmap, t1, map_zero]
    have e2 : Hom.app F _ (orderActionOnPoints ι β x) = 0 := by
      rw [IsogenyPointLifting.isOrderLinearHom_app hFl, hx, hβ, FiniteSubgroupOrder.orderActionOnPoints_mul_apply, e1, FiniteSubgroupOrder.orderActionOnPoints_apply_zero]
    simp only [y]
    rw [map_sub, e2, sub_zero, hx]
  have ty : Loc.Tor l ι 1 y := by
    constructor
    · have key : (l.b₀ : D.O) - (l.b₀ : D.O) * β = (((z₃ + (l.p : D.Z) * z₂) : D.Z) : D.O) * (l.p : D.O) := by
        have : l.b₀ - l.b₀ * (z₁ * l.b₀) = (z₃ + (l.p : D.Z) * z₂) * (l.p : D.Z) := by linear_combination he
        rw [hβ]
        simpa using congrArg Subtype.val this
      rw [pow_one]
      simp only [y]
      have e3 : orderActionOnPoints ι (l.b₀ : D.O) (x - orderActionOnPoints ι β x) = orderActionOnPoints ι ((l.b₀ : D.O) - (l.b₀ : D.O) * β) x := by
        rw [FiniteSubgroupOrder.orderActionOnPoints_sub, FiniteSubgroupOrder.orderActionOnPoints_mul_apply, orderActionOnPoints, map_sub]
      rw [e3, key, FiniteSubgroupOrder.orderActionOnPoints_mul_apply, FiniteSubgroupOrder.orderActionOnPoints_natCast_apply, px, FiniteSubgroupOrder.orderActionOnPoints_apply_zero]
    · simp only [y]
      rw [pow_one, smul_sub, px, ← map_nsmul, px, map_zero, sub_zero]
  obtain ⟨h, hh⟩ := ((rep B y).1).1 ty
  let ε : B := hB (Lie.Ex.inr κ 1)
  have hεε : ε * ε = 0 := by
    simp only [ε]
    rw [← map_mul, Lie.Ex.inr_mul, map_zero]
  let IB : Ideal B := Ideal.span {ε}
  let mkB : B →ₐ[κ] B ⧸ IB := Ideal.Quotient.mkₐ κ IB
  have hmk : mkB.comp hB = (Algebra.ofId κ _).comp (Lie.Ex.fst κ κ κ) := Lie.Ex.hom_ext fun n => by
    have e1 : Lie.Ex.inr κ n = n • Lie.Ex.inr κ (1 : κ) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have e2 : mkB ε = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ε)
    have e3 : (Lie.Ex.fst κ κ κ) (Lie.Ex.inr κ n) = 0 := rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, e3, map_zero, e1, map_smul, map_smul]
    show n • mkB ε = 0
    rw [e2, smul_zero]
  have e0 : P.map X' mkB (P.map X' hB t) = 0 := by
    rw [FiniteSubgroupOrder.pmap_comp, hmk, ← FiniteSubgroupOrder.pmap_comp, (Lie.exists_tS_eq_iff_map_fst_eq_zero d' κ t).1 ⟨_, rfl⟩, map_zero]
  have e1 : Hom.app F _ (P.map X (mkB.comp h) x₀) = 0 := by
    rw [← FiniteSubgroupOrder.pmap_comp, hh, SpecialisationMapLemmas.app_pmap, hFy, e0]
  have hle := (hJ _ (mkB.comp h)).1 e1
  have hmem : ∀ a ∈ J, h a ∈ IB := fun a ha => Ideal.Quotient.eq_zero_iff_mem.1 (hle ha)
  have hJh : J ≤ RingHom.ker h := by
    rw [← hJJ]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hmem a ha)
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.1 (hmem b hb)
    rw [RingHom.mem_ker, map_mul, ← hr, ← hr']
    linear_combination (r * r') * hεε
  have e4 : P.map X' hB t = 0 := by rw [← hFy, ← hh]; exact (hJ B h).2 hJh
  have t0 : t = 0 := hi (by rw [e4, map_zero])
  have e5 : Lie.tS d' κ (1 ⊗ₜ v) = Lie.tS d' κ 0 := by rw [map_zero]; exact t0
  exact (TensorProduct.lid κ _).symm.injective (by simpa using Lie.tangentPoint_injective d' κ e5)
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
  {κ : Type} [Field κ] {X X' : AbS κ D.g} {ι : D.O →+* End X} {ι' : D.O →+* End X'} {gA : X'.A ⟶ X.A}
theorem N_pos (D : Dat k) : 0 < D.N := by
  rcases Nat.eq_zero_or_pos D.N with h | h
  · have := D.rkZ
    rw [h] at this
    have := D.g_pos
    omega
  · exact h
theorem crit (oc : OrdCalc) (fo : FrobOrd) [IsAlgClosed κ] (hq : qw w = l.p)
    (hv : Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ)) (s : 𝓞 k →+* κ) (hs : l.LiesOverPlace₃ s) (σ : κ →+* κ)
    (hσ : ∀ y, σ y = y ^ l.p) (hK : KottwitzCondition₂ D s X ι) (hb : IsBC σ X X' gA) {F : Hom X X'} (hF : IsFrob gA l.p F)
    (hFi : IsIsog F) {V : Hom X' X} (hV : Hom.comp V F = l.p • Hom.id X) (hFl : IsOrderLinearHom ι ι' F)
    {d : X.Lie} {d' : X'.Lie} {Dm : d'.V →ₗ[κ] d.V} (hDm : Lie.IsDifferentialOf d' d V Dm) {Dv' : D.O →+* Module.End κ d'.V}
    (hDv' : ∀ b, Lie.IsDifferentialOf d' d' (End.h (ι' b)) (Dv' b))
    (hC : ∀ v, Dv' D.a v = s (D.τ D.a) • v → Dv' (l.b₀ : D.O) v = 0) :
    (∀ v, Dv' D.a v = s (D.τ D.a) • v → Dm v = 0 → v = 0) ↔
      Nat.card {x : X.P κ // Loc.Tor l ι 1 x} = l.p ^ (D.N * (D.N - 1)) := by
  obtain ⟨𝒯, _, _, x₀, hfin, -, hrank, rep⟩ := (oc k D w l).2.1 1 κ X ι
  obtain ⟨𝒯F, _, _, xF, hfinF, -, hrankF, repF⟩ := fo k D w l κ s σ 1 X X' gA ι F hs hK
    (fun y => by rw [hσ, hq, pow_one]) hb (by rw [hq, pow_one]; exact hF) 1 le_rfl
  haveI := hfin
  haveI := hfinF
  obtain ⟨J, hfJ, hJ⟩ := ker_alg F x₀ xF rep repF
  obtain ⟨z₀, hz⟩ := ((rep κ 0).1).1 (tor_zero l)
  have hz' : J ≤ RingHom.ker z₀ := (hJ κ z₀).1 (by rw [hz, map_zero])
  have hp0 : l.p ≠ 0 := l.prime.ne_zero
  have hJ1 : ∀ h : 𝒯 →ₐ[κ] κ, J ≤ RingHom.ker h → h = z₀ := fun h hle =>
    (rep κ 0).2 h z₀ (by rw [hz]; exact frob_inj hσ hp0 hF ((hJ κ h).2 hle))
  have hcnt := count J z₀ hz' hJ1 (trans_ex x₀ rep z₀ hz)
  have hcard : Nat.card (𝒯 →ₐ[κ] κ) = Nat.card {x : X.P κ // Loc.Tor l ι 1 x} := by
    refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨P.map X f x₀, ((rep κ _).1).2 ⟨f, rfl⟩⟩)
      ⟨fun f f' e => (rep κ 0).2 f f' (congrArg Subtype.val e), fun x => ?_⟩)
    obtain ⟨f, hf⟩ := ((rep κ x.1).1).1 x.2
    exact ⟨f, Subtype.ext hf⟩
  rw [hfJ, hrankF, hrank, hq, hcard] at hcnt
  obtain ⟨n, hn⟩ : ∃ n, D.N = n + 1 := ⟨D.N - 1, by have := N_pos D; omega⟩
  have hpw : l.p ^ (D.N * (D.N - 1)) * l.p ^ (1 * D.N) = l.p ^ (1 * D.N ^ 2) := by
    rw [← pow_add]; congr 1; rw [hn]; simp; ring
  have hpp : 0 < l.p ^ (1 * D.N) := Nat.pow_pos l.prime.pos
  constructor
  · intro hin
    have hJJ := ideal_mul_self_of_injective_on_eigenspace s hs x₀ rep hV hFl hJ hDm hDv' hin
    have := hcnt.2 hJJ
    rw [← hpw] at this
    exact Nat.eq_of_mul_eq_mul_right hpp this
  · intro hc v hv' hm
    have hJJ := hcnt.1 (by rw [hc, hpw])
    obtain ⟨z₃, z₁, z₂, he⟩ := elt l hv
    exact critA x₀ rep hV hFl hFi hJ hJJ hDm hDv' z₃ z₁ z₂ he v (hC v hv') hm
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {T T₁ : Type} [CommRing T] [CommRing T₁]
theorem hom_ext_aff {Y Z : SmallScheme₄} {a b : Y ⟶ Z} (h : ∀ (W : Type) [CommRing W] (x : Sp W ⟶ Y), x ≫ a = x ≫ b) : a = b :=
  Y.affineOpenCover.openCover.hom_ext _ _ fun j => h _ (Y.affineOpenCover.f j)
theorem frob_pt {g : ℕ} {X X' : AbS T g} {gA : X'.A ⟶ X.A} {Q : ℕ} {F : Hom X X'} (hF : IsFrob gA Q F) {W : Type}
    [CommRing W] (ρ : T →+* W) (σW : W →+* W) (hσ : ∀ y, σW y = y ^ Q) (x : Sp W ⟶ X.A) (hx : x ≫ X.f = spm ρ) :
    x ≫ Hom.m F ≫ gA = spm σW ≫ x := by
  letI := ρ.toAlgebra
  have := hF W σW ⟨x, hx⟩ hσ
  rw [Hom.app_val] at this
  rw [← Category.assoc]; exact this
def IsHasseMatrix₂ (p : ℕ) {X : AbS T D.g} (e : X.Lie) (b : Fin D.N → e.V) (H : Matrix (Fin D.N) (Fin D.N) T) : Prop :=
  ∃ (σ : T →+* T) (X' : AbS T D.g) (gA : X'.A ⟶ X.A) (F : Hom X X') (V : Hom X' X) (e' : X'.Lie)
    (b' : Fin D.N → e'.V) (Dm : e'.V →ₗ[T] e.V), (∀ y, σ y = y ^ p) ∧ IsBC σ X X' gA ∧ IsFrob gA p F ∧ IsIsog F ∧
    Hom.comp V F = p • Hom.id X ∧ (∀ (β : Hom X X) (β' : Hom X' X'), Hom.m β' ≫ gA = gA ≫ Hom.m β →
      Hom.comp F β = Hom.comp β' F) ∧ Lie.IsDifferentialOf e' e V Dm ∧ IsTangentBaseChange σ e e' gA b b' ∧
    ∀ j, Dm (b' j) = ∑ l, H j l • b l
theorem nsmul_id_comp_baseChange {g : ℕ} {X : AbS T g} {X₁ : AbS T₁ g} {ψ : T →+* T₁} {a : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ a) (n : ℕ) :
    Hom.m (n • Hom.id X₁) ≫ a = a ≫ Hom.m (n • Hom.id X) := by
  obtain ⟨bX, hbX⟩ := bcHom_holds T T₁ ψ g g X X₁ a X X₁ a hb hb
  have e1 : bX (Hom.id X) = Hom.id X₁ := ((hbX _).2 (Hom.id X₁) (by
    show 𝟙 _ ≫ a = a ≫ 𝟙 _
    simp)).symm
  have := (hbX (n • Hom.id X)).1
  rwa [map_nsmul, e1] at this
theorem isHasseMatrix_baseChange_eq {p : ℕ} (hp : p.Prime) (hp1 : (p : T₁) = 0) {ψ : T →+* T₁} {X : AbS T D.g} {X₁ : AbS T₁ D.g}
    {g : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ g) {e : X.Lie} {e₁ : X₁.Lie} {b : Fin D.N → e.V} {b₁ : Fin D.N → e₁.V}
    (ht : IsTangentBaseChange ψ e e₁ g b b₁) (hli : LinearIndependent T₁ b₁) {H : Matrix (Fin D.N) (Fin D.N) T}
    {H₁ : Matrix (Fin D.N) (Fin D.N) T₁} (h : IsHasseMatrix₂ p e b H) (h₁ : IsHasseMatrix₂ p e₁ b₁ H₁) : H₁ = ψ.mapMatrix H := by
  obtain ⟨σ, X', gA, F, V, e', b', Dm, hσ, hB, hF, hFi, hV, -, hD, hT, hH⟩ := h
  obtain ⟨σ₁, X₁', gA₁, F₁, V₁, e₁', b₁', Dm₁, hσ₁, hB₁, hF₁, hFi₁, hV₁, -, hD₁, hT₁, hH₁⟩ := h₁
  have hcomm : ψ.comp σ = σ₁.comp ψ := RingHom.ext fun y => by simp [hσ, hσ₁, map_pow]
  have hc₂ : IsBC (ψ.comp σ) X X₁' (gA₁ ≫ g) := hcomm ▸ AbelianSchemeRigidity.IsBC.comp' hb hB₁
  have w : (gA₁ ≫ g) ≫ X.f = (X₁'.f ≫ spm ψ) ≫ spm σ := by
    have h0 := hc₂.pb.w
    rw [Cl.specMap_comp_eq₁₃] at h0
    rw [Category.assoc X₁'.f]; exact h0
  let g' := hB.pb.lift (gA₁ ≫ g) (X₁'.f ≫ spm ψ) w
  have hg1 : g' ≫ gA = gA₁ ≫ g := hB.pb.lift_fst _ _ _
  have hg2 : g' ≫ X'.f = X₁'.f ≫ spm ψ := hB.pb.lift_snd _ _ _
  have hg : IsBC ψ X' X₁' g' := AbelianSchemeRigidity.IsBC.cancel g' hB hc₂ hg1 hg2
  have hFs : Hom.m F₁ ≫ g' = g ≫ Hom.m F := by
    apply hB.pb.hom_ext
    · rw [Category.assoc, hg1, Category.assoc]
      apply hom_ext_aff
      intro W _ x
      obtain ⟨ρ, hρ⟩ : ∃ ρ : T₁ →+* W, x ≫ X₁.f = spm ρ := ⟨(Spec.preimage (x ≫ X₁.f)).hom, (Spec.map_preimage _).symm⟩
      have hpW : (p : W) = 0 := by rw [← map_natCast ρ, hp1, map_zero]
      let σW : W →+* W := powCharRingHom W p 1 hp hpW
      have hσW : ∀ y, σW y = y ^ p := fun y => by simp [σW, powCharRingHom_apply]
      have e1 := frob_pt hF₁ ρ σW hσW x hρ
      have e2 := frob_pt hF (ρ.comp ψ) σW hσW (x ≫ g) (by
        rw [Category.assoc, hb.pb.w, ← Category.assoc, hρ, Cl.specMap_comp_eq₁₃])
      calc x ≫ Hom.m F₁ ≫ gA₁ ≫ g = (x ≫ Hom.m F₁ ≫ gA₁) ≫ g := by simp only [Category.assoc]
        _ = spm σW ≫ x ≫ g := by rw [e1, Category.assoc]
        _ = x ≫ g ≫ Hom.m F ≫ gA := by rw [← e2]; simp only [Category.assoc]
    · rw [Category.assoc, hg2, ← Category.assoc, Hom.over, Category.assoc, Hom.over]
      exact hb.pb.w.symm
  obtain ⟨bH, hbH⟩ := bcHom_holds T T₁ ψ D.g D.g X' X₁' g' X X₁ g hg hb
  have hker : ∀ (A : Type) [CommRing A] [Algebra T₁ A] (x : X₁.P A), Hom.app F₁ _ x = 0 →
      Hom.app (p • Hom.id X₁) _ x = 0 := fun A _ _ x hx => by
    rw [← hV₁, Hom.comp_app, hx, map_zero]
  obtain ⟨χ, -, hχ⟩ := factor_holds T₁ D.g D.g D.g X₁ X₁' X₁ F₁ (p • Hom.id X₁) hFi₁ hker
  have e3 : Hom.comp (bH V) F₁ = p • Hom.id X₁ := by
    obtain ⟨bX, hbX⟩ := bcHom_holds T T₁ ψ D.g D.g X X₁ g X X₁ g hb hb
    have u1 : Hom.m (Hom.comp (bH V) F₁) ≫ g = g ≫ Hom.m (p • Hom.id X) := by
      rw [← hV, Hom.comp_m, Hom.comp_m, Category.assoc, (hbH V).1, ← Category.assoc, hFs, Category.assoc]
    rw [(hbX _).2 _ u1, ← (hbX _).2 _ (nsmul_id_comp_baseChange hb p)]
  have hVs : Hom.m V₁ ≫ g = g' ≫ Hom.m V := by
    rw [hχ V₁ hV₁, ← hχ (bH V) e3]; exact (hbH V).1
  have tt : IsTangentBaseChange ψ e' e₁' g' b' b₁' := tan_cancel hB hg hT (by rw [hg1, hcomm]; exact tan_comp ht hT₁)
  have tD : IsTangentBaseChange ψ e e₁ g (fun j => Dm (b' j)) (fun j => Dm₁ (b₁' j)) :=
    tangentBaseChange_iff_forall.2 fun j => tan_D hVs hD hD₁ (tangentBaseChange_iff_forall.1 tt j)
  have := tan_lin hb tD ht H hH
  exact mat_eq hli fun j => (hH₁ j).symm.trans (this j)
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {T T₁ : Type} [CommRing T] [CommRing T₁]
theorem isDifferential_comp₄ {g₁ g₂ g₃ : ℕ} {X : AbS T g₁} {Y : AbS T g₂} {Z : AbS T g₃} {d : X.Lie} {d' : Y.Lie} {d'' : Z.Lie}
    {f : Hom X Y} {f' : Hom Y Z} {F : d.V →ₗ[T] d'.V} {G : d'.V →ₗ[T] d''.V} (h1 : Lie.IsDifferentialOf d d' f F)
    (h2 : Lie.IsDifferentialOf d' d'' f' G) : Lie.IsDifferentialOf d d'' (Hom.comp f' f) (G ∘ₗ F) :=
  fun A _ _ I h a v => by rw [Hom.comp_app, h1, h2]; rfl
theorem nsmul_comm {g : ℕ} {X : AbS T g} (n : ℕ) (β : Hom X X) :
    Hom.comp β (n • Hom.id X) = Hom.comp (n • Hom.id X) β := by
  have : ∀ γ : End X, γ * (n • (1 : End X)) = (n • (1 : End X)) * γ := fun γ => by
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  exact this β
theorem v_lin {g : ℕ} {X X' : AbS T g} {F : Hom X X'} {V : Hom X' X} {n : ℕ} (hFi : IsIsog F)
    (hV : Hom.comp V F = n • Hom.id X) {β : Hom X X} {β' : Hom X' X'} (hc : Hom.comp F β = Hom.comp β' F) :
    Hom.comp V β' = Hom.comp β V := by
  have a1 : Hom.comp (Hom.comp V β') F = Hom.comp (n • Hom.id X) β := by
    have e1 : Hom.comp (Hom.comp V β') F = Hom.comp V (Hom.comp β' F) := Hom.ext' (Category.assoc _ _ _).symm
    have e2 : Hom.comp V (Hom.comp F β) = Hom.comp (Hom.comp V F) β := Hom.ext' (Category.assoc _ _ _)
    rw [e1, ← hc, e2, hV]
  have a2 : Hom.comp (Hom.comp β V) F = Hom.comp (n • Hom.id X) β := by
    have e1 : Hom.comp (Hom.comp β V) F = Hom.comp β (Hom.comp V F) := Hom.ext' (Category.assoc _ _ _).symm
    rw [e1, hV, nsmul_comm]
  obtain ⟨χ, -, hχ⟩ := factor_holds T g g g X X' X F (Hom.comp (Hom.comp V β') F) hFi (fun A _ _ x hx => by
    rw [Hom.comp_app, Hom.comp_app, hx, map_zero, map_zero])
  rw [hχ _ rfl, ← hχ _ (a2.trans a1.symm)]
theorem exists_isHasseMatrix₂ (fr : Frob) {p : ℕ} (hp : p.Prime) [IsNoetherianRing T] (hpT : (p : T) = 0) {X : AbS T D.g}
    {ι : D.O →+* End X} {e : X.Lie} {Da : Module.End T e.V} (hDa : Lie.IsDifferentialOf e e (End.h (ι D.a)) Da)
    (s : 𝓞 k →+* T) (hs : IsUnit (s D.dis)) (hsp : s (D.τ D.a) ^ p = s (D.τ D.a)) {b : Fin D.N → e.V}
    (hb : Fr b Da (s (D.τ D.a))) : ∃ H, IsHasseMatrix₂ p e b H := by
  let σ : T →+* T := powCharRingHom T p 1 hp hpT
  have hσ1 : ∀ y, σ y = y ^ p ^ 1 := fun y => rfl
  have hσ : ∀ y, σ y = y ^ p := fun y => by rw [hσ1, pow_one]
  obtain ⟨X', gA, hB⟩ := bcEx_holds T T σ D.g X
  obtain ⟨F, hF, hFi, ⟨V, hV⟩, -, hcom⟩ := fr T p 1 D.g σ X X' gA hp hpT hσ1 hB
  rw [pow_one] at hF hV
  obtain ⟨E, hE⟩ := Obj.exists_endRingHom_baseChange bcHom_holds hB
  let ι' : D.O →+* End X' := E.comp ι
  have hι : ∀ β, Hom.m (End.h (ι' β)) ≫ gA = gA ≫ Hom.m (End.h (ι β)) := fun β => hE (ι β)
  obtain ⟨⟨e'⟩, -⟩ := lieEx_holds T D.g X'
  obtain ⟨b', hb'⟩ := tan_ex hB e e' b
  obtain ⟨Dm, hDm, -⟩ := lieD_holds T D.g D.g X' X e' e V
  obtain ⟨Da', hDa', -⟩ := lieD_holds T D.g D.g X' X' e' e' (End.h (ι' D.a))
  have f' := isEigenspaceFrame_baseChange hB hι hDa hDa' s hs hb hb'
  rw [hσ, hsp] at f'
  have hL : Hom.comp V (End.h (ι' D.a)) = Hom.comp (End.h (ι D.a)) V := v_lin hFi hV (hcom _ _ (hι _))
  have hcD : Dm ∘ₗ Da' = Da ∘ₗ Dm := (lieD_holds T D.g D.g X' X e' e (Hom.comp V (End.h (ι' D.a)))).unique
    (isDifferential_comp₄ hDa' hDm) (by rw [hL]; exact isDifferential_comp₄ hDm hDa)
  have hmem : ∀ j, ∃ r : Fin D.N → T, ∑ l, r l • b l = Dm (b' j) := fun j => by
    have h1 : b' j ∈ LinearMap.ker (Da' - s (D.τ D.a) • (1 : Module.End T e'.V)) := by
      rw [← f'.2]; exact Submodule.subset_span ⟨j, rfl⟩
    have h2 : Da' (b' j) = s (D.τ D.a) • b' j := by
      have := LinearMap.mem_ker.1 h1
      simpa [sub_eq_zero] using this
    have h3 : Dm (b' j) ∈ LinearMap.ker (Da - s (D.τ D.a) • (1 : Module.End T e.V)) := by
      have := LinearMap.congr_fun hcD (b' j)
      simp only [LinearMap.comp_apply, h2, map_smul] at this
      rw [LinearMap.mem_ker]
      simp [← this]
    rw [← hb.2] at h3
    exact (Submodule.mem_span_range_iff_exists_fun T).1 h3
  choose H hH using hmem
  exact ⟨Matrix.of H, σ, X', gA, F, V, e', b', Dm, hσ, hB, hF, hFi, hV, hcom, hDm, hb', fun j => (hH j).symm⟩
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
  {T T₁ B : Type} [CommRing T] [CommRing T₁] [CommRing B]
theorem det_iff {κ V V' : Type} [Field κ] [AddCommGroup V] [Module κ V] [AddCommGroup V'] [Module κ V'] {n : ℕ}
    {b : Fin n → V} (hb : LinearIndependent κ b) {A : Module.End κ V'} {c : κ} {b' : Fin n → V'} (hb' : Fr b' A c)
    (Dm : V' →ₗ[κ] V) {H : Matrix (Fin n) (Fin n) κ} (hH : ∀ j, Dm (b' j) = ∑ l, H j l • b l) :
    H.det ≠ 0 ↔ ∀ v, A v = c • v → Dm v = 0 → v = 0 := by
  have key : ∀ r : Fin n → κ, Dm (∑ j, r j • b' j) = ∑ l, (Matrix.vecMul r H) l • b l := fun r => by
    simp only [map_sum, map_smul, hH, Finset.smul_sum, Matrix.vecMul, dotProduct, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
  rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff, not_exists]
  constructor
  · intro h v hv hm
    have hv' : v ∈ Submodule.span κ (Set.range b') := by
      rw [hb'.2, LinearMap.mem_ker]
      simp [hv]
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 hv'
    rw [key] at hm
    have h0 : Matrix.vecMul r H = 0 := funext fun l => Fintype.linearIndependent_iff.1 hb _ hm l
    have hr : r = 0 := by
      by_contra hne
      exact h r ⟨hne, h0⟩
    simp [hr]
  · rintro h r ⟨hr, h0⟩
    have hv : (∑ j, r j • b' j) ∈ LinearMap.ker (A - c • (1 : Module.End κ V')) := by
      rw [← hb'.2]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hv' : A (∑ j, r j • b' j) = c • ∑ j, r j • b' j := by
      have := LinearMap.mem_ker.1 hv
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
      exact this
    have := h _ hv' (by rw [key, h0]; simp)
    exact hr (funext fun j => Fintype.linearIndependent_iff.1 hb'.1 _ this j)
theorem det_ne_zero_iff_card_tor_eq (oc : OrdCalc) (fo : FrobOrd) {κ : Type} [Field κ] [IsAlgClosed κ] (hq : qw w = l.p)
    (hv : Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ)) (s : 𝓞 k →+* κ) (hs : l.LiesOverPlace₃ s) {X : AbS κ D.g}
    {ι : D.O →+* End X} (hK : KottwitzCondition₂ D s X ι) (hsp : ∀ x, s x ^ l.p = s x) {e : X.Lie} {Da : Module.End κ e.V}
    (hDa : Lie.IsDifferentialOf e e (End.h (ι D.a)) Da) {b : Fin D.N → e.V} (hb : Fr b Da (s (D.τ D.a)))
    {H : Matrix (Fin D.N) (Fin D.N) κ} (h : IsHasseMatrix₂ l.p e b H) :
    H.det ≠ 0 ↔ Nat.card {x : X.P κ // Loc.Tor l ι 1 x} = l.p ^ (D.N * (D.N - 1)) := by
  obtain ⟨σ, X', gA, F, V, e', b', Dm, hσ, hB, hF, hFi, hV, hcm, hD, hT, hH⟩ := h
  obtain ⟨E, hE⟩ := Obj.exists_endRingHom_baseChange bcHom_holds hB
  let ι' : D.O →+* End X' := E.comp ι
  have hι : ∀ β, Hom.m (End.h (ι' β)) ≫ gA = gA ≫ Hom.m (End.h (ι β)) := fun β => hE (ι β)
  have hFl : IsOrderLinearHom ι ι' F := fun β => hcm _ _ (hι β)
  have es : σ.comp s = s := RingHom.ext fun x => by simp [hσ, hsp]
  have hsU : IsUnit (s D.dis) := isUnit_iff_ne_zero.2 fun h0 =>
    l.dis_notMem (SpecialisationMapLemmas.mem_of_s_mem l s hs (by simpa using h0))
  have hK' : KottwitzCondition₂ D s X' ι' := by
    have := Obj.kottwitzCondition_baseChange₂ D σ hB hι s hsU hK
    rwa [es] at this
  obtain ⟨Dv', hDv'⟩ := Obj.diffHom lieD_holds e' ι'
  have f' := isEigenspaceFrame_baseChange hB hι hDa (hDv' _) s hsU hb hT
  rw [show σ (s (D.τ D.a)) = s (D.τ D.a) by rw [hσ, hsp]] at f'
  have hC : ∀ v, Dv' D.a v = s (D.τ D.a) • v → Dv' (l.b₀ : D.O) v = 0 := fun v hv' => by
    have h1 := (Obj.kottwitz_condition_any_base lieD_holds D s hK' e' Dv' hDv').1 l.b₀ v hv'
    have h2 : D.τ l.b₀ ∈ w.asIdeal := by
      have := (l.τ_pow 1 l.b₀).2 ⟨1, 0, by simp⟩
      rwa [pow_one] at this
    rw [h1, s_mem l s hs h2, zero_smul]
  rw [det_iff hb.1 f' Dm hH]
  exact crit oc fo hq hv s hs σ hσ hK hB hF hFi hV hFl hD hDv' hC
theorem tan_refl {g : ℕ} {X : AbS T g} (d : X.Lie) {I : Type} (f : I → d.V) : IsTangentBaseChange (RingHom.id T) d d (𝟙 _) f f := by
  have hb : IsBC (algebraMap T T) X X (𝟙 _) := Md.isBaseChange_id_iff.2 ⟨IsIso.id _, Category.id_comp _, (Hom.id X).2⟩
  obtain ⟨e, h1, he⟩ := tan_e hb d d
  have e1 : ∀ v, e (1 ⊗ₜ v) = v := fun v => by
    have h2 := he (Lie.Ex T T) (Lie.Ex.J T T) Lie.Ex.J_sq (Lie.Ex.jE T T 1) v
    rw [Category.comp_id] at h2
    have h3 : Lie.tS d T (1 ⊗ₜ e (1 ⊗ₜ v)) = Lie.tS d T (1 ⊗ₜ v) := by
      rw [Lie.tS_tmul_eq_tau_tmul, Lie.tS_tmul_eq_tau_tmul]; exact Subtype.ext h2
    exact (TensorProduct.lid T _).symm.injective (by simpa using Lie.tangentPoint_injective d T h3)
  exact tangentBaseChange_iff_forall.2 fun j => by have := h1 (f j); rwa [e1] at this
theorem det_hasseMatrix_change_frame {p : ℕ} (hp : p.Prime) (hp1 : (p : T) = 0) {X : AbS T D.g} {e : X.Lie} {b b' : Fin D.N → e.V}
    {m m' : Matrix (Fin D.N) (Fin D.N) T} (hm : ∀ j, b j = ∑ l, m j l • b' l) (hm' : ∀ j, b' j = ∑ l, m' j l • b l)
    (hmm : m * m' = 1) (hli : LinearIndependent T b) {H H' : Matrix (Fin D.N) (Fin D.N) T} (h : IsHasseMatrix₂ p e b H)
    (h' : IsHasseMatrix₂ p e b' H') : H.det = m.det ^ (p - 1) * H'.det := by
  obtain ⟨σ, X', gA, F, V, e', c', Dm, hσ, hB, hF, hFi, hV, hcm, hD, hT, hH⟩ := h'
  obtain ⟨c₀, hc₀⟩ := tan_ex hB e e' b
  have tl := tan_lin hB hc₀ hT m hm
  let σm := σ.mapMatrix m
  have h₂ : IsHasseMatrix₂ p e b (σm * H' * m') := ⟨σ, X', gA, F, V, e', c₀, Dm, hσ, hB, hF, hFi, hV, hcm, hD, hc₀, fun j => by
    rw [tl j, map_sum]
    simp only [map_smul, hH]
    have e1 : ∀ l, ∑ r, H' l r • b' r = ∑ q, (H' * m') l q • b q := fun l => by
      simp only [hm' _, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
    simp only [e1, Finset.smul_sum, Matrix.mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.mul_apply (M := σm), Finset.sum_smul, mul_smul]
    rfl⟩
  have e0 : H = (RingHom.id T).mapMatrix (σm * H' * m') := isHasseMatrix_baseChange_eq hp hp1
    (Md.isBaseChange_id_iff.2 ⟨IsIso.id _, Category.id_comp _, (Hom.id X).2⟩) (tan_refl e b) hli h₂ h
  have e1 : H = σm * H' * m' := by rw [e0]; ext; simp
  have e2 : σm.det = m.det ^ p := by
    simp only [σm]
    rw [← RingHom.map_det, hσ]
  have e3 : m.det * m'.det = 1 := by rw [← Matrix.det_mul, hmm, Matrix.det_one]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [e1, Matrix.det_mul, Matrix.det_mul, e2, Nat.add_sub_cancel, pow_succ]
  linear_combination (m.det ^ q * H'.det) * e3
variable {i : Lev D}
theorem hasseMatrix_eq_mapMatrix₂ {p : ℕ} (hp : p.Prime) (hp1 : (p : T₁) = 0) {C : LieVectorFamily₂ i B} {φ : B →+* T} {v : NaiveModuliObject₂ i T} {e : v.X.Lie}
    {g : v.X.A ⟶ C.u.X.A} {b : Fin D.N → e.V} (h : IsFr C φ v e g b) {H : Matrix (Fin D.N) (Fin D.N) T}
    (hH : IsHasseMatrix₂ p e b H) {ψ : T →+* T₁} {v₂ : NaiveModuliObject₂ i T₁} {e₂ : v₂.X.Lie} {g₂ : v₂.X.A ⟶ C.u.X.A}
    {b₂ : Fin D.N → e₂.V} (h₂ : IsFr C (ψ.comp φ) v₂ e₂ g₂ b₂) (hli : LinearIndependent T₁ b₂)
    {H₂ : Matrix (Fin D.N) (Fin D.N) T₁} (hH₂ : IsHasseMatrix₂ p e₂ b₂ H₂) : H₂ = ψ.mapMatrix H := by
  obtain ⟨G, hG, nG⟩ := moduli_localBaseChange_cancel h.1 h₂.1 rfl
  exact isHasseMatrix_baseChange_eq hp hp1 nG.b.bc (tan_cancel h.1.b.bc nG.b.bc h.2 (by rw [hG]; exact h₂.2)) hli hH hH₂
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w} {i : Lev D}
  {T T₁ : Type} [CommRing T] [CommRing T₁] {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}
def chartOfHodgeBundleData (om : HodgeBundleData S ω) (a : ω.I) : Ch S (ω.aff a) :=
  Ch.mk (om.str a) (by
    have := S.pt_over (om.str a) (om.u a)
    rw [← om.hu a, Category.assoc] at this
    exact this) ⟨om.u a, om.d a, om.f a⟩ (om.hu a) (om.Da a) (om.hD a) ⟨om.ind a, om.spn a⟩
theorem baseChange_of_localBaseChange [IsLocalRing T₁] {φ : T →+* T₁} {u : NaiveModuliObject₂ i T} {v : NaiveModuliObject₂ i T₁} {g : v.X.A ⟶ u.X.A}
    (h : Md.NaiveObjectLocalBaseChange φ u v g) : u.IsNaiveObjectBaseChange₂ φ v g :=
  ⟨h.b.bc, h.ι, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_isLocalRing _ _ _).1
    ((Cl.locIso_iff _ (Cl.invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).2 h.b.li), h.b.P, h.Q⟩
theorem pow_q (l : Loc D w) (hq : qw w = l.p) (x : 𝓞 k) : x ^ l.p - x ∈ w.asIdeal := by
  have hm : w.asIdeal.IsMaximal := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  have hc : Nat.card (𝓞 k ⧸ w.asIdeal) = l.p := hq
  haveI : Finite (𝓞 k ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hc]; exact l.prime.ne_zero)
  letI : Fintype (𝓞 k ⧸ w.asIdeal) := Fintype.ofFinite _
  have e := FiniteField.pow_card (Ideal.Quotient.mk w.asIdeal x)
  rw [← Nat.card_eq_fintype_card, hc, ← map_pow] at e
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_sub, e, sub_self])
theorem pt_basic {Z : SmallScheme₄} {W : Z.Opens} (hW : IsAffineOpen W) {κ : Type} [Field κ] (z : Sp κ ⟶ Z) (h : ⊤ ≤ z ⁻¹ᵁ W)
    (f : Γ(Z, W)) : ⊤ ≤ z ⁻¹ᵁ Z.basicOpen f ↔ ev z W h f ≠ 0 := by
  have e := ev_spec z hW h
  set ρ := ev z W h
  have key : closedPoint κ ∈ z ⁻¹ᵁ Z.basicOpen f ↔ ρ f ≠ 0 := by
    have h1 : closedPoint κ ∈ z ⁻¹ᵁ Z.basicOpen f ↔
        (spm ρ) (closedPoint κ) ∈ hW.fromSpec ⁻¹ᵁ Z.basicOpen f := by
      rw [← e]; rfl
    rw [h1, hW.fromSpec_preimage_basicOpen]
    show f ∉ ((spm ρ) (closedPoint κ)).asIdeal ↔ _
    have : f ∈ ((spm ρ) (closedPoint κ)).asIdeal ↔ ρ f = 0 := by
      show ρ f ∈ (closedPoint κ).asIdeal ↔ _
      simp [closedPoint]
    rw [this]
  rw [← key]
  exact ⟨fun ht => ht trivial, fun hy y _ => by
    have : y = closedPoint κ := Subsingleton.elim _ _
    rw [this]; exact hy⟩
theorem card_iso {κ : Type} [Field κ] {X Y : AbS κ D.g} {ι : D.O →+* End X} {ι' : D.O →+* End Y} (θ : Hom X Y)
    (hi : IsIso (Hom.m θ)) (hl : IsOrderLinearHom ι ι' θ) :
    Nat.card {x : X.P κ // Loc.Tor l ι 1 x} = Nat.card {x : Y.P κ // Loc.Tor l ι' 1 x} := by
  have inj : Function.Injective (Hom.app θ (spm (algebraMap κ κ))) := fun x y e =>
    Subtype.ext ((cancel_mono (Hom.m θ)).1 (congrArg Subtype.val e))
  have sj : Function.Surjective (Hom.app θ (spm (algebraMap κ κ))) := fun y =>
    ⟨⟨y.1 ≫ inv (Hom.m θ), by
      rw [Category.assoc, ← Hom.over θ, IsIso.inv_hom_id_assoc]; exact y.2⟩, Subtype.ext (by simp)⟩
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ ⟨inj, sj⟩) fun x => ?_)
  show (_ ∧ _) ↔ (_ ∧ _)
  simp only [Equiv.ofBijective_apply, ← IsogenyPointLifting.isOrderLinearHom_app hl, ← map_nsmul]
  exact and_congr (map_eq_zero_iff _ inj).symm (map_eq_zero_iff _ inj).symm
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w} {i : Lev D}
  {T : Type} [CommRing T] {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}
  {κ : Type} [Field κ] {ρ : R →+* κ} {Z : SmallScheme₄} {h : Z ⟶ Sp κ} {b : Z ⟶ S.X}
theorem str_eq (om : HodgeBundleData S ω) (a : ω.I) (hw : b ≫ S.f = h ≫ spm ρ) {t : κ →+* T} {y : Sp T ⟶ Z} (ht : y ≫ h = spm t)
    {φ : Γ(S.X, ω.U a) →+* T} (hφ : spm φ ≫ (ω.aff a).fromSpec = y ≫ b) : φ.comp (om.str a) = t.comp ρ := by
  apply SpecialisationMapLemmas.eq_of_specMap_eq₃
  have e0 : (ω.aff a).fromSpec ≫ S.f = spm (om.str a) := (chartOfHodgeBundleData om a).hs
  rw [SpecialisationMapLemmas.specMap_comp₂₄, SpecialisationMapLemmas.specMap_comp₂₄, ← ht, ← e0, ← Category.assoc, hφ, Category.assoc, hw, Category.assoc]
theorem hp_of (hOv : l.LiesOverPlace₃ (ρ.comp s₀)) (t : κ →+* T) : ((l.p : ℕ) : T) = 0 := by
  have := s_mem l (ρ.comp s₀) hOv l.p_mem
  rw [map_natCast] at this
  rw [← map_natCast t, this, map_zero]
theorem exists_isHasseMatrix_of_chartFrame (fr : Frob) (hOv : l.LiesOverPlace₃ (ρ.comp s₀)) (hq : qw w = l.p) (hok : i.Ok s₀) (om : HodgeBundleData S ω) (a : ω.I)
    [IsNoetherianRing T] (t : κ →+* T) {φ : Γ(S.X, ω.U a) →+* T} (hs : φ.comp (om.str a) = t.comp ρ)
    {v : NaiveModuliObject₂ i T} {e : v.X.Lie} {g : v.X.A ⟶ (chartOfHodgeBundleData om a).C.u.X.A} {bb : Fin D.N → e.V}
    (hI : IsFr (chartOfHodgeBundleData om a).C φ v e g bb) : ∃ H, IsHasseMatrix₂ l.p e bb H := by
  obtain ⟨De, hDe, -⟩ := lieD_holds T D.g D.g v.X v.X e e (End.h (v.ι D.a))
  have f1 := fr_of hok.2.2 (chartOfHodgeBundleData om a) hI hDe
  refine exists_isHasseMatrix₂ fr l.prime (hp_of hOv t) hDe ((φ.comp (om.str a)).comp s₀) (hok.2.2.map (φ.comp (om.str a))) ?_ f1
  have e1 := s_mem l (ρ.comp s₀) hOv (pow_q l hq (D.τ D.a))
  rw [map_sub, map_pow, sub_eq_zero] at e1
  rw [RingHom.comp_apply, hs, RingHom.comp_apply]
  rw [← map_pow]
  exact congrArg t e1
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w} {i : Lev D}
  {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}
  {κ : Type} [Field κ] {ρ : R →+* κ} {Z : SmallScheme₄} {h : Z ⟶ Sp κ} {b : Z ⟶ S.X}
namespace Om
structure HasseMatrixData (om : HodgeBundleData S ω) (a : ω.I) (hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)) (φ : Γ(S.X, ω.U a) →+* Γ(Z, b ⁻¹ᵁ ω.U a)) : Type 1 where
  v : NaiveModuliObject₂ i Γ(Z, b ⁻¹ᵁ ω.U a)
  e : v.X.Lie
  g : v.X.A ⟶ (chartOfHodgeBundleData om a).C.u.X.A
  f : Fin D.N → e.V
  H : Matrix (Fin D.N) (Fin D.N) Γ(Z, b ⁻¹ᵁ ω.U a)
  fr : IsFr (chartOfHodgeBundleData om a).C φ v e g f
  hm : IsHasseMatrix₂ l.p e f H
theorem over_chart {a : ω.I} (hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)) {T : Type} [CommRing T] (ψ : Γ(Z, b ⁻¹ᵁ ω.U a) →+* T) :
    spm (ψ.comp (ev (hZ.fromSpec ≫ b) (ω.U a) (fun y _ => (top_le_fromSpec hZ le_rfl) trivial))) ≫ (ω.aff a).fromSpec =
      (spm ψ ≫ hZ.fromSpec) ≫ b := by
  rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, ev_spec _ (ω.aff a), Category.assoc]
theorem hasseMatrixData_compare_charts (sx : ShEx) (ob : ModuliObjectBaseChange) (fr : Frob) (hOv : l.LiesOverPlace₃ (ρ.comp s₀)) (hq : qw w = l.p) (hok : i.Ok s₀)
    (hw : b ≫ S.f = h ≫ spm ρ) (om : HodgeBundleData S ω) (a a' : ω.I) {hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)}
    {hZ' : IsAffineOpen (b ⁻¹ᵁ ω.U a')} {φ₀ φ₀'} (d : HasseMatrixData (l := l) om a hZ φ₀) (d' : HasseMatrixData (l := l) om a' hZ' φ₀')
    (hφ₀ : φ₀ = ev (hZ.fromSpec ≫ b) (ω.U a) (fun y _ => (top_le_fromSpec hZ le_rfl) trivial))
    (hφ₀' : φ₀' = ev (hZ'.fromSpec ≫ b) (ω.U a') (fun y _ => (top_le_fromSpec hZ' le_rfl) trivial))
    {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] (ψ : Γ(Z, b ⁻¹ᵁ ω.U a) →+* T)
    (ψ' : Γ(Z, b ⁻¹ᵁ ω.U a') →+* T) (hy : spm ψ ≫ hZ.fromSpec = spm ψ' ≫ hZ'.fromSpec)
    (h₀ : ⊤ ≤ (spm (ψ.comp φ₀) ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a')) :
    ψ d.H.det = evalAt _ _ h₀ (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) ^ (l.p - 1) * ψ' d'.H.det := by
  subst hφ₀ hφ₀'
  have x1 := over_chart hZ ψ
  have x2 := over_chart hZ' ψ'
  rw [← hy] at x2
  obtain ⟨t, ht⟩ : ∃ t : κ →+* T, (spm ψ ≫ hZ.fromSpec) ≫ h = spm t :=
    ⟨(Spec.preimage ((spm ψ ≫ hZ.fromSpec) ≫ h)).hom, (Spec.map_preimage _).symm⟩
  have hx := x1.trans x2.symm
  obtain ⟨v₂, e₂, g₂, b₂, hI, hBC⟩ := fr_ex ob (chartOfHodgeBundleData om a).C (ψ.comp (ev (hZ.fromSpec ≫ b) (ω.U a) _))
  obtain ⟨g₂', b₂', hI'⟩ := two_charts ob (chartOfHodgeBundleData om a) (chartOfHodgeBundleData om a') hx hI
  obtain ⟨m, hm, hdet⟩ := om.chg a a' T _ _ v₂ e₂ g₂ g₂' b₂ b₂' h₀ hBC (baseChange_of_localBaseChange hI'.1) hx hI.2 hI'.2
  obtain ⟨De, c, -, f1, f2⟩ := mat_of hok.2.2 (chartOfHodgeBundleData om a) (chartOfHodgeBundleData om a') hx hI hI'
  obtain ⟨m₁, m₁', a1, a2, a3⟩ := fr_mat f1 f2
  obtain rfl : m = m₁ := mat_eq f2.1 fun j => (hm j).symm.trans (a1 j)
  obtain ⟨H₂, hH₂⟩ := exists_isHasseMatrix_of_chartFrame fr hOv hq hok om a t (str_eq om a hw ht x1) hI
  obtain ⟨H₂', hH₂'⟩ := exists_isHasseMatrix_of_chartFrame fr hOv hq hok om a' t (str_eq om a' hw ht x2) hI'
  have e1 := det_hasseMatrix_change_frame l.prime (hp_of hOv t) a1 a2 a3 f1.1 hH₂ hH₂'
  have e2 := hasseMatrix_eq_mapMatrix₂ l.prime (hp_of hOv t) d.fr d.hm hI f1.1 hH₂
  have e3 := hasseMatrix_eq_mapMatrix₂ l.prime (hp_of hOv t) d'.fr d'.hm hI' f2.1 hH₂'
  rw [RingHom.map_det, RingHom.map_det, ← e2, ← e3, e1, hdet]
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w} {i : Lev D}
  {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}
  {κ : Type} [Field κ] {ρ : R →+* κ} {Z : SmallScheme₄} {h : Z ⟶ Sp κ} {b : Z ⟶ S.X}
namespace Om
theorem hasseMatrixData_at_point (sx : ShEx) (ob : ModuliObjectBaseChange) (fr : Frob) (oc : OrdCalc) (fo : FrobOrd) [IsDedekindDomain R] [IsAlgClosed κ]
    (hOv : l.LiesOverPlace₃ (ρ.comp s₀)) (hq : qw w = l.p) (hv : Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ))
    (hi : Function.Injective s₀) (hok : i.Ok s₀) (hw : b ≫ S.f = h ≫ spm ρ) (om : HodgeBundleData S ω) (a : ω.I)
    {hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)} {φ₀} (d : HasseMatrixData (l := l) om a hZ φ₀)
    (hφ₀ : φ₀ = ev (hZ.fromSpec ≫ b) (ω.U a) (fun y _ => (top_le_fromSpec hZ le_rfl) trivial))
    (z : Sp κ ⟶ Z) (hz : z ≫ h = 𝟙 _) (v : NaiveModuliObject₂ i κ) (hzc : z ≫ b ≫ S.c = S.pt ρ v) (hza : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a)) :
    ev z _ hza d.H.det ≠ 0 ↔ Nat.card {x : v.X.P κ // Loc.Tor l v.ι 1 x} = qw w ^ (D.N * (D.N - 1)) := by
  set ψ := ev z _ hza with hψ
  have e0 : spm ψ ≫ hZ.fromSpec = z := ev_spec z hZ hza
  have x1 := over_chart hZ ψ
  rw [e0, ← hφ₀] at x1
  have ht : z ≫ h = spm (RingHom.id κ) := by rw [hz]; simp [spm]
  have hstr := str_eq om a hw ht x1
  rw [RingHom.id_comp] at hstr
  obtain ⟨v₁, e, g, f, hI, -⟩ := fr_ex ob (chartOfHodgeBundleData om a).C (ψ.comp φ₀)
  obtain ⟨H₁, hH₁⟩ := exists_isHasseMatrix_of_chartFrame fr hOv hq hok om a (RingHom.id κ) (by rw [RingHom.id_comp]; exact hstr) hI
  obtain ⟨De, hDe, -⟩ := lieD_holds κ D.g D.g v₁.X v₁.X e e (End.h (v₁.ι D.a))
  have f1 := fr_of hok.2.2 (chartOfHodgeBundleData om a) hI hDe
  have e2 := hasseMatrix_eq_mapMatrix₂ l.prime (hp_of hOv (RingHom.id κ)) d.fr d.hm hI f1.1 hH₁
  have p1 := moduliPoint_comp_of_localBaseChange ob S.toMod (om.str a) hI.1
  have hc : S.pt ρ v₁ = (z ≫ b) ≫ S.c := by
    have e3 : S.pt (om.str a) (om.u a) = (ω.aff a).fromSpec ≫ S.c := (om.hu a).symm
    have e4 : S.pt ((ψ.comp φ₀).comp (om.str a)) v₁ = _ := p1
    rw [hstr] at e4
    rw [e4]
    show spm _ ≫ S.pt (om.str a) (om.u a) = _
    rw [e3, ← Category.assoc, x1]
  have hK := (((sx k D i R s₀ hi hok).2 S).2 κ ρ v₁ (z ≫ b) (ω.U a) (ω.aff a) hza hc.symm).1
  have hsp : ∀ x, (ρ.comp s₀) x ^ l.p = (ρ.comp s₀) x := fun x => by
    have e1 := s_mem l (ρ.comp s₀) hOv (pow_q l hq x)
    rw [map_sub, map_pow, sub_eq_zero] at e1
    exact e1
  have f1' : Fr f De ((ρ.comp s₀) (D.τ D.a)) := by
    have e5 : ((ψ.comp φ₀).comp (om.str a)) (s₀ (D.τ D.a)) = ρ (s₀ (D.τ D.a)) := by
      rw [hstr]
    have : Fr f De (((ψ.comp φ₀).comp (om.str a)) (s₀ (D.τ D.a))) := f1
    rw [e5] at this
    exact this
  have cr := det_ne_zero_iff_card_tor_eq oc fo hq hv (ρ.comp s₀) hOv hK hsp hDe f1' hH₁
  obtain ⟨θ, h0, h1, -⟩ := (S.pt_iff ρ v₁ v).1 (hc.trans ((Category.assoc _ _ _).trans hzc))
  rw [← card_iso θ h0 h1, hq, ← cr, e2, ← RingHom.map_det]
end Om
theorem hasse_of_frob_of_ordCalc (sx : ShEx) (ob : ModuliObjectBaseChange) (fr : Frob) (oc : OrdCalc) (fo : FrobOrd) : Hasse := by
  intro k _ _ D w l i R _ _ s₀ S ω om κ _ _ ρ Z h b hi hok hOv hq hv hpb
  have hw := hpb.w
  haveI : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hpb.flip inferInstance
  haveI := S.cl
  haveI := ShimuraModelExistence.locallyOfFiniteType_of_qProj S.π S.qp
  haveI : LocallyOfFiniteType S.f := by show LocallyOfFiniteType (S.c ≫ S.π); infer_instance
  haveI : LocallyOfFiniteType h := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hpb inferInstance
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian h
  haveI := sh_sep S
  haveI : S.X.IsSeparated := sep_of S.f
  have hZ : ∀ a, IsAffineOpen (b ⁻¹ᵁ ω.U a) := fun a => (ω.aff a).preimage b
  have noeth : ∀ W : Z.Opens, IsAffineOpen W → IsNoetherianRing Γ(Z, W) := fun W hW =>
    IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have hd : ∀ a, Nonempty (HasseMatrixData (l := l) om a (hZ a)
      (ev ((hZ a).fromSpec ≫ b) (ω.U a) (fun y _ => (top_le_fromSpec (hZ a) le_rfl) trivial))) := fun a => by
    haveI := noeth _ (hZ a)
    obtain ⟨v, e, g, f, hI, -⟩ := fr_ex ob (chartOfHodgeBundleData om a).C
      (ev ((hZ a).fromSpec ≫ b) (ω.U a) (fun y _ => (top_le_fromSpec (hZ a) le_rfl) trivial))
    obtain ⟨t, ht⟩ : ∃ t : κ →+* Γ(Z, b ⁻¹ᵁ ω.U a), (hZ a).fromSpec ≫ h = spm t :=
      ⟨(Spec.preimage ((hZ a).fromSpec ≫ h)).hom, (Spec.map_preimage _).symm⟩
    obtain ⟨H, hH⟩ := exists_isHasseMatrix_of_chartFrame fr hOv hq hok om a t (str_eq om a hw ht (ev_spec _ (ω.aff a) _)) hI
    exact ⟨⟨v, e, g, f, H, hI, hH⟩⟩
  let d : ∀ a, HasseMatrixData (l := l) om a (hZ a) _ := fun a => (hd a).some
  refine ⟨fun a => (d a).H.det, ?_, ?_⟩
  · intro a a'
    have hUU := (ω.aff a).inf (ω.aff a')
    have hW := hUU.preimage b
    haveI := noeth _ hW
    have q1 : b ⁻¹ᵁ (ω.U a ⊓ ω.U a') ≤ b ⁻¹ᵁ ω.U a := b.preimage_mono inf_le_left
    have q2 : b ⁻¹ᵁ (ω.U a ⊓ ω.U a') ≤ b ⁻¹ᵁ ω.U a' := b.preimage_mono inf_le_right
    refine PrimeSpectrum.toPiLocalization_injective _ (funext fun 𝔭 => ?_)
    haveI : IsNoetherianRing (Localization.AtPrime 𝔭.asIdeal) :=
      IsLocalization.isNoetherianRing 𝔭.asIdeal.primeCompl _ inferInstance
    let lam : Γ(Z, b ⁻¹ᵁ (ω.U a ⊓ ω.U a')) →+* Localization.AtPrime 𝔭.asIdeal := algebraMap _ _
    let ψ := lam.comp (res q1)
    let ψ' := lam.comp (res q2)
    have s1 : spm ψ ≫ (hZ a).fromSpec = spm lam ≫ hW.fromSpec := by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, res_spec (hZ a) hW q1]
    have s2 : spm ψ' ≫ (hZ a').fromSpec = spm lam ≫ hW.fromSpec := by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, res_spec (hZ a') hW q2]
    have x1 := over_chart (hZ a) ψ
    rw [s1, Category.assoc] at x1
    have h₀ : ⊤ ≤ (spm (ψ.comp (ev ((hZ a).fromSpec ≫ b) (ω.U a)
        (fun y _ => (top_le_fromSpec (hZ a) le_rfl) trivial))) ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a') := by
      rw [x1]
      exact fun y _ => top_le_fromSpec hW le_rfl (show (spm lam) y ∈ (⊤ : (Sp _).Opens) from trivial)
    have key := hasseMatrixData_compare_charts sx ob fr hOv hq hok hw om a a' (d a) (d a') rfl rfl ψ ψ' (s1.trans s2.symm) h₀
    have ee : ev _ _ h₀ = lam.comp (b.app (ω.U a ⊓ ω.U a')).hom := ev_of hUU _ h₀ (by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, x1]
      congr 1
      have := hUU.SpecMap_appLE_fromSpec b hW le_rfl
      rw [← Scheme.Hom.app_eq_appLE] at this
      exact this)
    have key' : lam (Z.presheaf.map (homOfLE q1).op (d a).H.det) =
        lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))) ^ (l.p - 1) *
          lam (Z.presheaf.map (homOfLE q2).op (d a').H.det) := by
      rw [← ev_apply, ee] at key
      exact key
    have fin : lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) ^ (l.p - 1) *
        Z.presheaf.map (homOfLE q2).op (d a').H.det) =
        lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))) ^ (l.p - 1) *
          lam (Z.presheaf.map (homOfLE q2).op (d a').H.det) := by rw [map_mul, map_pow]
    exact key'.trans fin.symm
  · intro z v hz hzc
    have hy : ∀ W : Z.Opens, IsLocalRing.closedPoint κ ∈ z ⁻¹ᵁ W → ⊤ ≤ z ⁻¹ᵁ W := fun W hy y _ => by
      have : y = closedPoint κ := Subsingleton.elim _ _
      rw [this]; exact hy
    constructor
    · intro ht
      obtain ⟨a, ha⟩ := (TopologicalSpace.Opens.mem_iSup).1 (ht (show closedPoint κ ∈ _ from trivial))
      have hb₁ := hy (Z.basicOpen (d a).H.det) ha
      have hza : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a) := hb₁.trans (z.preimage_mono (Z.basicOpen_le _))
      exact (hasseMatrixData_at_point sx ob fr oc fo hOv hq hv hi hok hw om a (d a) rfl z hz v hzc hza).1
        ((pt_basic (hZ a) z hza _).1 hb₁)
    · intro hc
      have hm : (z ≫ b) (closedPoint κ) ∈ (⊤ : S.X.Opens) := trivial
      rw [← ω.cov] at hm
      obtain ⟨a, ha⟩ := (TopologicalSpace.Opens.mem_iSup).1 hm
      have hza : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a) := hy (b ⁻¹ᵁ ω.U a) ha
      have h1 := (hasseMatrixData_at_point sx ob fr oc fo hOv hq hv hi hok hw om a (d a) rfl z hz v hzc hza).2 hc
      exact ((pt_basic (hZ a) z hza _).2 h1).trans (z.preimage_mono (le_iSup (fun a => Z.basicOpen (d a).H.det) a))
end UnitaryShimuraModels
end
end
