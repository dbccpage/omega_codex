import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ArchimedeanTotallyComplex
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Compositum
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.GammaQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.SupercuspidalTypeTransport
section
open NumberField Filter Topology WithZero IsDedekindDomain
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Cv.E
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement
variable {K : Fld} [NumberField K]
lemma unit_ae (x : IdeleGroup₄ K) : ∀ᶠ v in cofinite, Valued.v (evI v x : FinitePlaceCompletion v) = 1 := by
  have a := x.2.val.2
  have b := (x.2⁻¹).val.2
  filter_upwards [a, b] with v h1 h2
  have h1' : Valued.v (evI v x : FinitePlaceCompletion v) ≤ 1 := h1
  have h2' : Valued.v (evI v x⁻¹ : FinitePlaceCompletion v) ≤ 1 := h2
  have e : Valued.v (evI v x : FinitePlaceCompletion v) * Valued.v (evI v x⁻¹ : FinitePlaceCompletion v) = 1 := by
    rw [← map_mul, map_inv, Units.mul_inv, map_one]
  refine le_antisymm h1' ?_
  by_contra c
  have : Valued.v (evI v x : FinitePlaceCompletion v) * Valued.v (evI v x⁻¹ : FinitePlaceCompletion v) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2') (not_le.1 c)
  exact this.ne e
section
variable (ψ : ∀ v : HeightOneSpectrum (𝓞 K), (FinitePlaceCompletion v)ˣ →* ℂˣ)
  (hun : ∀ᶠ v in cofinite, ∀ y : (FinitePlaceCompletion v)ˣ, Valued.v (y : FinitePlaceCompletion v) = 1 → ψ v y = 1)
include hun in
lemma ms (x : IdeleGroup₄ K) : (Function.mulSupport fun v => ψ v (evI v x)).Finite := by
  refine Set.Finite.subset (eventually_cofinite.1 (hun.and (unit_ae x))) fun v hv h => hv ?_
  exact h.1 _ h.2
def eps : IdeleGroup₄ K →* ℂˣ := MonoidHom.mk' (fun x => ∏ᶠ v, ψ v (evI v x)) fun x y => by
  simp only [map_mul]; exact finprod_mul_distrib (ms ψ hun x) (ms ψ hun y)
lemma eps_apply (x : IdeleGroup₄ K) : eps ψ hun x = ∏ᶠ v, ψ v (evI v x) := rfl
theorem hecke_ex (hc : ∀ v, Continuous (ψ v)) (U : Finset (HeightOneSpectrum (𝓞 K))) (k : ℤ)
    (hv : ∀ r : Kˣ, (∀ u ∈ U, evI u (principalIdele₄ K r) ∈ PrincipalUnits₅ u k) → eps ψ hun (principalIdele₄ K r) = 1) :
    ∃ μ : Hecke K, ∀ v ∉ U, ∀ b, μ.χ (localIdeleEmbedding₂ v b) = ψ v b := by
  let X : Subgroup (IdeleGroup₄ K) := ⨅ u, ⨅ _ : u ∈ U, (PrincipalUnits₅ u k).comap (evI u)
  have mX : ∀ a, a ∈ X ↔ ∀ u ∈ U, evI u a ∈ PrincipalUnits₅ u k := fun a => by
    simp only [X, Subgroup.mem_iInf]; rfl
  obtain ⟨μ, hμ⟩ := B.extend_div (A := ℂˣ) (fun m hm a => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (Nat.pos_of_ne_zero hm)
      exact ⟨Units.mk0 z (by rintro rfl; simp [hm, eq_comm] at hz), Units.ext hz⟩)
    (X.subtype.coprod (principalIdele₄ K)) (((eps ψ hun).comp X.subtype).comp (MonoidHom.fst _ Kˣ)) (by
    rintro ⟨b, u⟩ hz
    have e : (b : IdeleGroup₄ K) = principalIdele₄ K u⁻¹ := by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_left hz
    change eps ψ hun b = 1
    rw [e]
    exact hv _ ((mX _).1 (e ▸ b.2)))
  have hX : ∀ a ∈ X, μ a = eps ψ hun a := fun a ha => by simpa using hμ (⟨a, ha⟩, 1)
  have hp : ∀ u, μ (principalIdele₄ K u) = 1 := fun u => by simpa using hμ (1, u)
  let S : Finset (HeightOneSpectrum (𝓞 K)) := (eventually_cofinite.1 hun).toFinset
  have hS : ∀ v ∉ S, ∀ y : (FinitePlaceCompletion v)ˣ, Valued.v (y : FinitePlaceCompletion v) = 1 → ψ v y = 1 := fun v hv => by simpa [S] using hv
  have n1 : ∀ v, {b | ψ v b = 1} ∈ 𝓝 (1 : (FinitePlaceCompletion v)ˣ) := fun v => by
    obtain ⟨n, hn⟩ := exists_principalUnits_le_ker (x := ptV K v) (ψ v) (hc v)
    exact mem_of_superset ((isOpen_principalUnits₃ v n).mem_nhds (one_mem _)) hn
  have hc' : Continuous μ := by
    refine cont_of_ker μ (s := {a | (a ∈ X ∧ a ∈ IdelesUnitOutside₂ (S : Set _)) ∧ ∀ v ∈ S, ψ v (evI v a) = 1}) ?_ ?_
    · have a1 : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1, ∀ u ∈ U, evI u a ∈ PrincipalUnits₅ u k := (eventually_all_finset U).2 fun u _ =>
        ((isOpen_principalUnits₃ u k).preimage (continuous_ideleComponent₄ u)).mem_nhds (by simp [one_mem])
      have a2 : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1, ∀ v ∈ S, ψ v (evI v a) = 1 := (eventually_all_finset S).2 fun v _ =>
        (continuous_ideleComponent₄ v).continuousAt.eventually (by rw [map_one]; exact n1 v)
      filter_upwards [a1, a2, (isOpen_idelesUnitOutside (S : Set _)).mem_nhds (one_mem _)] with a h1 h2 h3
      exact ⟨⟨(mX a).2 h1, h3⟩, h2⟩
    · rintro a ⟨⟨h1, h3⟩, h2⟩
      rw [hX a h1, eps_apply]
      exact finprod_eq_one_of_forall_eq_one fun v => by
        by_cases m : v ∈ S
        · exact h2 v m
        · exact hS v m _ (mem_idelesUnitOutside₂.1 h3 v (by simpa using m))
  refine ⟨⟨μ, hc', hp⟩, fun v hv b => ?_⟩
  have at' := isConcentratedAt_localIdeleInclusion v b
  show μ (localIdeleEmbedding₂ v b) = ψ v b
  rw [hX _ ((mX _).2 fun u hu => by
    rw [at'.ne (fun e => hv (e ▸ hu))]; exact one_mem _), eps_apply,
    finprod_eq_single _ v fun w hw => by rw [at'.ne hw, map_one], at'.self]
end
end SolubleTowers.Cv.E
end
end
section
open NumberField Filter Topology WithZero IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Cv.E
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions BaseChangeAndInduction
variable {K : Fld} [NumberField K]
lemma nr_eq_one (v : AdelicSymplecticBasics.Pl K) {x : K} (h : v.valuation K x = 1) : nr v x = 1 := by
  have h' : Valued.v (AdelicSymplecticBasics.toV v x) = 1 := (val_alg v x).trans h
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h'.le) (Valued.toNormedField.one_le_norm_iff.2 h'.ge)
lemma norm_le_of_val (u : AdelicSymplecticBasics.Pl K) {x : FinitePlaceCompletion u} {k : ℕ} (h : Valued.v x ≤ exp (-(k : ℤ))) :
    ‖x‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ k := by
  by_cases x0 : x = 0
  · rw [x0, norm_zero]; exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ u).le) k
  have v0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 x0
  have e := exp_log v0
  rw [SymplecticTransfer.norm_of_val u e.symm, inv_pow, ← zpow_natCast, ← zpow_neg]
  refine zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ u).le ?_
  rw [← e] at h
  exact exp_le_exp.1 h
lemma exN (U : Finset (AdelicSymplecticBasics.Pl K)) : ∃ N : ℕ, 4 < N ∧ ∀ u ∈ U, u.valuation K (N : K) = 1 := by
  let M₀ : ℕ := ∏ u ∈ U, Ideal.absNorm u.asIdeal
  have M0 : 0 < M₀ := Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  refine ⟨1 + M₀ * 5, by omega, fun u hu => ?_⟩
  push_cast
  refine Valuation.map_one_add_of_lt _ ?_
  rw [show (M₀ : K) * 5 = algebraMap (𝓞 K) K (((M₀ * 5 : ℕ) : 𝓞 K)) by rw [map_natCast]; push_cast; ring, HeightOneSpectrum.valuation_lt_one_iff_mem]
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : AdelicSymplecticBasics.Pl K => Ideal.absNorm v.asIdeal) hu
  simp only [M₀, hc]; push_cast
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _))
def ps (D : D1 K) (v : AdelicSymplecticBasics.Pl K) : (FinitePlaceCompletion v)ˣ →* ℂˣ := D.χ v / lch D.ω v
lemma ps_apply (D : D1 K) (v) (b : (FinitePlaceCompletion v)ˣ) : ps D v b = D.χ v b / lch D.ω v b := rfl
lemma ps_cont (D : D1 K) (v) : Continuous (ps D v) :=
  (D.loc v).1.div' (D.ω.loc_cont v)
lemma ps_pow (D : D1 K) (v) (b : (FinitePlaceCompletion v)ˣ) : ps D v b ^ D.p = 1 := by
  have := DFunLike.congr_fun (D.loc v).2.2 b
  rw [ps_apply, div_pow, div_eq_one]
  exact this
lemma eventually_local_character_unramified (D : D1 K) : ∀ᶠ v in cofinite, ∀ y : (FinitePlaceCompletion v)ˣ, Valued.v (y : FinitePlaceCompletion v) = 1 → ps D v y = 1 := by
  filter_upwards [D.unr, LocalCoefficients.BaseChangeRankOne.unr_ae D.ω] with v h1 h2 y hy
  have h3 := Valued.toNormedField.norm_le_one_iff.2 hy.le
  have h4 := Valued.toNormedField.one_le_norm_iff.2 hy.ge
  have n1 : ‖(y : FinitePlaceCompletion v)‖ = 1 := le_antisymm h3 h4
  rw [ps_apply, h1 y n1, show lch D.ω v y = 1 from h2 y n1, div_one]
lemma ps_U (D : D1 K) {u} (h : u ∈ D.U) : ps D u = 1 := by
  refine MonoidHom.ext fun b => ?_
  rw [ps_apply, (D.atU u h).1, div_self']; rfl
lemma local_component_principal_idele (v : AdelicSymplecticBasics.Pl K) (a : Kˣ) : evI v (principalIdele₄ K a) = un v a := Units.ext rfl
lemma val_eq (D : D1 K) (a : Kˣ) : D.val a = ((eps (ps D) (eventually_local_character_unramified D) (principalIdele₄ K a) : ℂˣ) : ℂ) := by
  rw [eps_apply, show ((∏ᶠ v, ps D v (evI v (principalIdele₄ K a)) : ℂˣ) : ℂ) = Units.coeHom ℂ (∏ᶠ v, ps D v (evI v (principalIdele₄ K a))) from rfl,
    MonoidHom.map_finprod _ (ms (ps D) (eventually_local_character_unramified D) _)]
  exact finprod_congr fun v => by rw [local_component_principal_idele]; rfl
lemma eps_pow (D : D1 K) (x : IdeleGroup₄ K) : eps (ps D) (eventually_local_character_unramified D) x ^ D.p = 1 := by
  rw [eps_apply, finprod_pow (ms (ps D) (eventually_local_character_unramified D) x)]
  exact finprod_eq_one_of_forall_eq_one fun v => ps_pow D v _
theorem lhs_eq (D : D1 K) {Φ : CP K → ℂ → ℂ} (h2 : ∀ w x, Φ w x ≠ 0 → ‖x‖ ≤ 2) {N : ℕ} (hN : 4 < N)
    (hU : ∀ u ∈ D.U, nr u (N : K) = 1) (r : Kˣ) (h1 : ∀ u ∈ D.U, nr u (r : K) = 1) (hl : ∀ u ∈ D.U, lch D.lam u (un u r) = 1)
    (hr : ∀ w, ‖complexPlaceEmbedding w (r : K) - 1‖ < 1) :
    (∑' a : {a : Kˣ // (∀ u ∈ D.U, nr u (a : K) = 1) ∧ ∀ v ∉ D.U, nr v ((a : K) - (r : K)) ≤ nr v (N : K)},
      (∏ w, Φ w (complexPlaceEmbedding w (a.1 : K))) * D.val a.1 * ∏ u ∈ D.U, ((lch D.lam u (un u a.1))⁻¹ : ℂˣ)) = (∏ w, Φ w (complexPlaceEmbedding w (r : K))) * D.val r := by
  have mem : (∀ u ∈ D.U, nr u (r : K) = 1) ∧ ∀ v ∉ D.U, nr v ((r : K) - (r : K)) ≤ nr v (N : K) :=
    ⟨h1, fun v _ => by simp [nr]⟩
  rw [tsum_eq_single ⟨r, mem⟩ fun a ha => ?_]
  · have e : ∏ u ∈ D.U, ((lch D.lam u (un u r))⁻¹ : ℂˣ) = 1 := Finset.prod_eq_one fun u hu => by rw [hl u hu, inv_one]
    show (∏ w, Φ w (complexPlaceEmbedding w (r : K))) * D.val r * ((∏ u ∈ D.U, ((lch D.lam u (un u r))⁻¹ : ℂˣ) : ℂˣ) : ℂ) = _
    rw [e, Units.val_one, mul_one]
  suffices e : ∏ w, Φ w (complexPlaceEmbedding w (a.1 : K)) = 0 by simp [e]
  by_contra c
  refine ha (Subtype.ext (Units.ext (eq_of_close D.tc hN (fun v => ?_) fun w => ?_)))
  · by_cases m : v ∈ D.U
    · rw [hU v m, nr_le_one]
      have a1 := (nr_le_one v _).1 (a.2.1 v m).le
      have a2 := (nr_le_one v _).1 (h1 v m).le
      exact (Valuation.map_sub _ _ _).trans (max_le a1 a2)
    · exact a.2.2 v m
  · have b1 := h2 w _ (Finset.prod_ne_zero_iff.1 c w (Finset.mem_univ _))
    have b2 := hr w
    have b3 : ‖complexPlaceEmbedding w (r : K)‖ ≤ 2 := by
      have := norm_sub_norm_le (complexPlaceEmbedding w (r : K)) 1
      rw [norm_one] at this
      linarith
    exact (norm_sub_le _ _).trans (by linarith)
end SolubleTowers.Cv.E
end
end
section
open NumberField Filter Topology WithZero IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Cv.E
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions BaseChangeAndInduction
variable {K : Fld} [NumberField K]
def gS (ε' : ℤˣ) (c : K → ℂ) (x : CP K → ℂ) : ℂ :=
  ∑' b : K, c b * Complex.exp (2 * Real.pi * Complex.I * (ε' : ℤ) * ∑ w, (2 * (x w * complexPlaceEmbedding w b).re : ℝ))
lemma continuous_gS_of_summable (ε' : ℤˣ) {c : K → ℂ} (h : Summable fun b => ‖c b‖) : Continuous (gS ε' c) := by
  refine continuous_tsum (u := fun b => ‖c b‖) (fun b => ?_) h fun b x => ?_
  · refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
    refine Complex.continuous_ofReal.comp (continuous_finset_sum _ fun w _ => ?_)
    exact continuous_const.mul (Complex.continuous_re.comp ((continuous_apply w).mul continuous_const))
  · rw [norm_mul]
    have : ‖Complex.exp (2 * Real.pi * Complex.I * (ε' : ℤ) * ∑ w, (2 * (x w * complexPlaceEmbedding w b).re : ℝ))‖ = 1 := by
      generalize (∑ w, (2 * (x w * complexPlaceEmbedding w b).re : ℝ)) = t
      rw [Complex.norm_exp]
      simp
    rw [this, mul_one]
lemma complexPlaceEmbedding_mul (w : CP K) (a b : K) : complexPlaceEmbedding w (a * b) = complexPlaceEmbedding w a * complexPlaceEmbedding w b := map_mul _ _ _
theorem near_one (D : D1 K) (h : D.SummationFormula) : ∃ (k : ℕ) (V : Set (CP K → ℂ)), 0 < k ∧ V ∈ 𝓝 1 ∧
    ∀ r : Kˣ, (∀ u ∈ D.U, evI u (principalIdele₄ K r) ∈ PrincipalUnits₅ u (-(k : ℤ))) → (fun w => complexPlaceEmbedding w (r : K)) ∈ V →
      eps (ps D) (eventually_local_character_unramified D) (principalIdele₄ K r) = 1 := by
  haveI : NeZero D.p := ⟨D.pp.ne_zero⟩
  choose Φ c1 c2 c3 c4 c5 c6 using fun w => bump_ex D.p (D.ω.co w)
  have hT : D.Test Φ := fun w => ⟨c1 w, c2 w, c3 w, fun ζ x hζ => c4 w ζ x hζ⟩
  obtain ⟨M, k, C, ε, ε', M0, H⟩ := h Φ hT
  obtain ⟨N, N4, hNv⟩ := exN D.U
  have hN : ∀ u ∈ D.U, nr u (N : K) = 1 := fun u hu => nr_eq_one u (hNv u hu)
  have N0 : 0 < N := by omega
  obtain ⟨B, hB, hE⟩ := H N N0 hN
  choose n hn using fun u => exists_principalUnits_le_ker (x := ptV K u) (lch D.lam u) (D.lam.loc_cont u)
  obtain ⟨Sn, hSn⟩ : ∃ Sn : ℕ, Sn = ∑ u ∈ D.U, (n u).natAbs := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = k + 1 + Sn := ⟨_, rfl⟩
  have kn : ∀ u ∈ D.U, -(k₁ : ℤ) ≤ n u := fun u hu => by
    have := Finset.single_le_sum (f := fun u => (n u).natAbs) (fun _ _ => Nat.zero_le _) hu
    rw [← hSn] at this
    omega
  let c : K → ℂ := fun b => B b * ∏ w, ComplexFourierTransform (Φ w) (((ε : ℤ) : ℂ) * complexPlaceEmbedding w b)
  have sc : Summable fun b => ‖c b‖ := summable_norm_mul_prod_FC Finset.univ (fun w => Finset.mem_univ w) D.tc (fun w => ⟨c1 w, c2 w⟩) B
    (C / (N : ℝ) ^ Module.finrank ℚ K) (N * M) (Nat.mul_pos N0 M0) (fun b => (hB b).1) (fun b => (hB b).2) ε
  let P : (CP K → ℂ) → ℂ := fun x => ∏ w, Φ w (x w)
  have main : ∀ r : Kˣ, (∀ u ∈ D.U, evI u (principalIdele₄ K r) ∈ PrincipalUnits₅ u (-(k₁ : ℤ))) → (∀ w, ‖complexPlaceEmbedding w (r : K) - 1‖ < 1) →
      gS ε' c (fun w => complexPlaceEmbedding w (r : K)) = P (fun w => complexPlaceEmbedding w (r : K)) * D.val r := fun r h1 h2 => by
    have a1 : ∀ u ∈ D.U, nr u (r : K) = 1 := fun u hu => nr_eq_one u ((val_alg u _).symm.trans (h1 u hu).1)
    have a2 : ∀ u ∈ D.U, lch D.lam u (un u r) = 1 := fun u hu => hn u _
      ⟨(h1 u hu).1, (h1 u hu).2.trans (exp_le_exp.2 (kn u hu))⟩
    have a3 : ∀ u ∈ D.U, nr u ((r : K) - 1) ≤ (SymplecticTransfer.qv u)⁻¹ ^ k := fun u hu => by
      show ‖AdelicSymplecticBasics.toV u ((r : K) - 1)‖ ≤ _
      refine norm_le_of_val u ?_
      refine le_trans ?_ (exp_le_exp.2 (show -(k₁ : ℤ) ≤ -(k : ℤ) by omega))
      have e : AdelicSymplecticBasics.toV u ((r : K) - 1) = ((evI u (principalIdele₄ K r) : (FinitePlaceCompletion u)ˣ) : FinitePlaceCompletion u) - 1 := by
        rw [map_sub, map_one]; rfl
      rw [e]
      exact (h1 u hu).2
    have := hE r a3
    rw [lhs_eq D (fun w x hx => c6 w x hx) N4 hN r a1 a2 h2] at this
    rw [show P (fun w => complexPlaceEmbedding w (r : K)) * D.val r = _ from this]
    refine tsum_congr fun b => ?_
    simp only [complexPlaceEmbedding_mul, c]
  have k0 : 0 < k₁ := by omega
  have V1 : D.val 1 = 1 := by
    rw [val_eq, map_one, map_one, Units.val_one]
  have e1 : (fun w => complexPlaceEmbedding w ((1 : Kˣ) : K)) = (1 : CP K → ℂ) := funext fun w => by
    show coE w _ = 1
    simp
  have P1 : P 1 = 1 := by
    simp only [P, Pi.one_apply]
    exact Finset.prod_eq_one fun w _ => c5 w
  have g1 : gS ε' c 1 = 1 := by
    have := main 1 (fun u _ => by rw [map_one, map_one]; exact one_mem _) fun w => by
      rw [congrFun e1 w]; simp
    rw [e1, P1, V1, one_mul] at this
    exact this
  let A : Set ℂ := (Set.range fun ζ : rootsOfUnity D.p ℂ => ((ζ : ℂˣ) : ℂ)) \ {1}
  have Ac : IsClosed A := ((Set.finite_range _).subset Set.diff_subset).isClosed
  have Pc : Continuous P := continuous_finset_prod _ fun w _ => (c1 w).continuous.comp (continuous_apply w)
  have Gc := continuous_gS_of_summable ε' sc
  have tc : ContinuousAt (fun x => gS ε' c x / P x) (1 : CP K → ℂ) :=
    Gc.continuousAt.div Pc.continuousAt (by rw [P1]; exact one_ne_zero)
  refine ⟨k₁, {x | (∀ w, ‖x w - 1‖ < 1) ∧ P x ≠ 0 ∧ gS ε' c x / P x ∉ A}, k0, ?_, fun r h1 h2 => ?_⟩
  · have v1 : ∀ᶠ x : CP K → ℂ in 𝓝 1, ∀ w, ‖x w - 1‖ < 1 := eventually_all.2 fun w =>
      (isOpen_lt (((continuous_apply w).sub continuous_const).norm) continuous_const).mem_nhds (by simp)
    have v2 : ∀ᶠ x : CP K → ℂ in 𝓝 1, P x ≠ 0 := Pc.continuousAt.eventually_ne (by rw [P1]; exact one_ne_zero)
    have v3 : ∀ᶠ x : CP K → ℂ in 𝓝 1, gS ε' c x / P x ∉ A := tc.eventually (Ac.isOpen_compl.mem_nhds (by
      simp only [g1, P1, div_one]
      simp [A]))
    filter_upwards [v1, v2, v3] with x a b c'
    exact ⟨a, b, c'⟩
  · obtain ⟨b1, b2, b3⟩ := h2
    have m := main r h1 b1
    have e2 : gS ε' c (fun w => complexPlaceEmbedding w (r : K)) / P (fun w => complexPlaceEmbedding w (r : K)) = ((eps (ps D) (eventually_local_character_unramified D) (principalIdele₄ K r) : ℂˣ) : ℂ) := by
      rw [m, mul_div_cancel_left₀ _ b2, val_eq]
    by_contra e
    rw [e2] at b3
    exact b3 ⟨⟨⟨_, (_root_.mem_rootsOfUnity _ _).2 (eps_pow D (principalIdele₄ K r))⟩, rfl⟩, fun e' => e (Units.ext e')⟩
theorem val_all (D : D1 K) (h : D.SummationFormula) : ∃ k : ℕ, ∀ r : Kˣ, (∀ u ∈ D.U, evI u (principalIdele₄ K r) ∈ PrincipalUnits₅ u (-(k : ℤ))) →
    eps (ps D) (eventually_local_character_unramified D) (principalIdele₄ K r) = 1 := by
  obtain ⟨k, V, k0, hV, H⟩ := near_one D h
  refine ⟨k, fun r hr => ?_⟩
  have ne : ∀ w : CP K, complexPlaceEmbedding w (r : K) ≠ 0 := fun w => (map_ne_zero (coE w)).2 r.ne_zero
  choose z hz using fun w : CP K => IsAlgClosed.exists_pow_nat_eq (complexPlaceEmbedding w (r : K)) D.pp.pos
  have z0 : ∀ w, z w ≠ 0 := fun w e => ne w (by rw [← hz w, e, zero_pow D.pp.ne_zero])
  let f : (CP K → ℂ) → (CP K → ℂ) := fun x w => complexPlaceEmbedding w (r : K) / x w ^ D.p
  have cf : ContinuousAt f z := continuousAt_pi.2 fun w =>
    continuousAt_const.div ((continuous_apply w).continuousAt.pow _) (pow_ne_zero _ (z0 w))
  have fz : f z = 1 := funext fun w => by
    simp only [f, hz]; exact div_self (ne w)
  have hm : f ⁻¹' V ∈ 𝓝 z := cf (by rw [fz]; exact hV)
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hm
  obtain ⟨s, s1, s2⟩ := near D.U k0 z δ0
  obtain ⟨u₀, hu₀⟩ := D.ne
  have s0 : s ≠ 0 := by
    rintro rfl
    have := (s1 u₀ hu₀).1
    simp at this
  let su : Kˣ := Units.mk0 s s0
  have Ps : ∀ u ∈ D.U, evI u (principalIdele₄ K su) ∈ PrincipalUnits₅ u (-(k : ℤ)) := fun u hu => by
    refine ⟨(val_alg u s).trans (s1 u hu).1, ?_⟩
    have e : ((evI u (principalIdele₄ K su) : (FinitePlaceCompletion u)ˣ) : FinitePlaceCompletion u) - 1 = algebraMap K (FinitePlaceCompletion u) (s - 1) := by
      rw [map_sub, map_one]; rfl
    rw [e, val_alg]
    exact (s1 u hu).2
  let t : Kˣ := r * (su⁻¹) ^ D.p
  have Pt : ∀ u ∈ D.U, evI u (principalIdele₄ K t) ∈ PrincipalUnits₅ u (-(k : ℤ)) := fun u hu => by
    simp only [t, map_mul, map_pow, map_inv]
    exact mul_mem (hr u hu) (pow_mem (inv_mem (by simpa using Ps u hu)) _)
  have hV' : f (fun w => complexPlaceEmbedding w s) ∈ V := hδ ((dist_pi_lt_iff δ0).2 fun w => by
    rw [dist_eq_norm]; exact s2 w)
  have e3 : f (fun w => complexPlaceEmbedding w s) = fun w => complexPlaceEmbedding w (t : K) := funext fun w => by
    simp only [f, t, complexPlaceEmbedding, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, su, Units.val_mk0, map_mul, map_pow, map_inv₀]
    rw [div_eq_mul_inv, inv_pow]
  rw [e3] at hV'
  have e4 : r = t * su ^ D.p := by
    simp only [t]
    rw [inv_pow, inv_mul_cancel_right]
  rw [e4, map_mul, map_mul, H t Pt hV', one_mul, map_pow, map_pow, eps_pow]
theorem hecke_character_of_local_characters : G1B := fun K _ D h => by
  obtain ⟨k, hk⟩ := val_all D h
  obtain ⟨μ, hμ⟩ := hecke_ex (ps D) (eventually_local_character_unramified D) (ps_cont D) D.U (-(k : ℤ)) hk
  refine ⟨D.ω.mul μ, fun v hv => MonoidHom.ext fun b => ?_⟩
  rw [localCharacter_mul]
  show lch D.ω v b * lch μ v b = _
  rw [show lch μ v b = μ.χ (localIdeleEmbedding₂ v b) from μ.loc_apply v b, hμ v hv b, ps_apply, mul_div_cancel]
end SolubleTowers.Cv.E
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.E
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange (isTotallyComplex_extension₂)
attribute [local instance] LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
theorem split_sub {F K N : Fld} [NumberField F] [NumberField K] [NumberField N] (h : F ≤ K) (hN : K ≤ N) {p : AutomorphicTensorProduct.Pl UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0}
    (hs : SplitIn (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N) p) {v : AutomorphicTensorProduct.Pl F} (hv : und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F) v = p) : SplitIn h v := by
  refine (Q.splitIn_iff h v).2 fun P hP e => ?_
  have e' : P.under (𝓞 UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0) = p.asIdeal := by rw [← hv]; exact BaseChangeAndInduction.CompositumBaseChange.under_eq_placeUnder_asIdeal _ e
  have := (Q.splitIn_iff (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N) p).1 hs P hP e'
  exact (inf_le_inf_left _ (Gal_anti (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F))).trans (this.trans (Gal_anti hN))
variable {K : Fld} [NumberField K]
theorem pick {N : Fld} [NumberField N] (B : Set (AutomorphicTensorProduct.Pl K)) (hB : B.Finite) :
    ∃ p : AutomorphicTensorProduct.Pl UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0, SplitIn (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N) p ∧ ∀ w : AutomorphicTensorProduct.Pl K, und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) w = p → w ∉ B := by
  obtain ⟨p, hp, hq⟩ := ((splInf_le (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N)).sdiff (hB.image (und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K)))).nonempty
  exact ⟨p, hp, fun w hw hb => hq ⟨w, hb, hw⟩⟩
theorem par_of (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (χ : Hecke K) (v : AutomorphicTensorProduct.Pl K) : χ.cusp.par (ptV K v) = parameterOfQuasicharacter _ (lch χ v) :=
  TotallyRealFunctoriality.ArtinLocalParameters₃.char_par' Z (ptV K v) χ
theorem unramified_character_of_unramified_parameter (x : Pt) {c : x.Kˣ →* ℂˣ} (hc : Continuous c) (h : Unr (l := locOf x) (parameterOfQuasicharacter x c)) : LocalCoefficients.IsUnramifiedQuasiCharacter x c := by
  obtain ⟨b, t, hb⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.exists_parQ_eq_singleton (x := x) LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out hc
  have := h ((b, 0), t) (by rw [hb]; exact Multiset.mem_singleton_self _)
  exact (LocalCoefficients.PrincipalSeriesSegments.unr_iff hc hb).1 this.2
theorem not_unramified_parameter_of_ramified (x : Pt) {c : x.Kˣ →* ℂˣ} (hc : Continuous c) (h : ¬ LocalCoefficients.IsUnramifiedQuasiCharacter x c) : ∀ a ∈ parameterOfQuasicharacter x c, ¬ IsUnramifiedIrreducible a.1.1 := by
  obtain ⟨b, t, hb⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.exists_parQ_eq_singleton (x := x) LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out hc
  intro a ha
  rw [hb] at ha
  have ha' : a = ((b, 0), t) := Multiset.mem_singleton.1 ha
  rw [ha']
  exact fun u => h ((LocalCoefficients.PrincipalSeriesSegments.unr_iff hc hb).1 u)
theorem character_parameter_injective (x : Pt) {c c' : x.Kˣ →* ℂˣ} (hc : Continuous c) (hc' : Continuous c') (h : parameterOfQuasicharacter x c = parameterOfQuasicharacter x c') : c = c' := by
  obtain ⟨b, t, hb⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.exists_parQ_eq_singleton (x := x) LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out hc
  refine MonoidHom.ext fun u => Units.ext ?_
  obtain ⟨w, rfl⟩ := LocalCoefficients.PrincipalSeriesSegments.weilGroupTheorems_of_fact.rc.surj x u
  rw [← LocalCoefficients.PrincipalSeriesSegments.par_val hc hb w, ← LocalCoefficients.PrincipalSeriesSegments.par_val hc' (h ▸ hb) w]
theorem hq_eq (hW : WsA) (χ : Hecke K) (v : AutomorphicTensorProduct.Pl K) : LocalLanglandsCorrespondence.hq χ (ptV K v).P = chP _ (χ.cusp.par (ptV K v)) := by
  have e := ((hW K (CMBaseChange.heckeCharIsobaric χ) 0).2.2.2.2.1 χ).2
  rw [← e]
  unfold wS
  rw [dif_pos (ptV K v).max]
  have := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV K v) (CMBaseChange.heckeCharIsobaric χ)
  refine this.trans ?_
  simp [LocalLanglandsCorrespondence.wI, LocalLanglandsCorrespondence.parI, CMBaseChange.heckeCharIsobaric]
  rfl
theorem sys_eq (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hW : WsA) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hs : IsCharacterSystem K m Θ) {φ : LocalParameterFamily K} (hφ : IsPar m Θ φ) (ω' : Hecke K) {v : AutomorphicTensorProduct.Pl K}
    (hv : φ v = parameterOfQuasicharacter _ (lch ω' v)) (P : Ideal Zb) (hP : P.IsMaximal) (e : (PolarisedDeformation.pt K P hP).v = v) : wS (CMBaseChange.heckeCharIsobaric ω') P = Θ P := by
  have sA := (hW K (CMBaseChange.heckeCharIsobaric ω') 0).1
  have e0 : wS (CMBaseChange.heckeCharIsobaric ω') (ptV K v).P = Θ (ptV K v).P := by
    rw [((hW K (CMBaseChange.heckeCharIsobaric ω') 0).2.2.2.2.1 ω').2, hq_eq hW ω' v, par_of Z ω' v, ← hv]
    exact (hφ.1 v).2.2.2
  have := (ptV K v).max
  have := hP
  obtain ⟨s, hs', rfl⟩ := trans_primes K (ptV K v).P P ((ptV K v).ov.trans ((congrArg _ e.symm).trans (PolarisedDeformation.pt K P hP).ov.symm))
  refine funext fun g => ?_
  have a := sA.2.2 s hs' (ptV K v).P (s⁻¹ * g * s)
  have b := hs.2.2 s hs' (ptV K v).P (s⁻¹ * g * s)
  have c : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
  rw [c] at a b
  rw [a, b, e0]
theorem ram_ex (u : AutomorphicTensorProduct.Pl K) : ∃ ξ : Chr (ptV K u), Continuous ξ ∧ IsOfFinOrder ξ ∧ ∃ y : (ptV K u).Kˣ, ‖(y : (ptV K u).K)‖ = 1 ∧ ξ y ≠ 1 := by
  have n1 : ‖(SymplecticTransfer.unif u).val‖ < 1 := by
    rw [SymplecticTransfer.norm_unif]
    exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ u)
  have v1 := Valued.toNormedField.norm_lt_one_iff.1 n1
  have v2 : Valued.v (1 + (SymplecticTransfer.unif u).val) = 1 := Valuation.map_one_add_of_lt _ v1
  have y0 : (1 + (SymplecticTransfer.unif u).val) ≠ 0 := fun e => by
    rw [e, map_zero] at v2
    exact zero_ne_one v2
  let y₀ : (AdelicSymplecticBasics.Fv K u)ˣ := Units.mk0 (1 + (SymplecticTransfer.unif u).val) y0
  let y : (ptV K u).Kˣ := y₀
  have hy : y ≠ 1 := fun e => by
    have e1 : y₀ = 1 := e
    have e3 : 1 + (SymplecticTransfer.unif u).val = 1 := congrArg Units.val e1
    exact (SymplecticTransfer.unif u).ne_zero (by simpa using e3)
  obtain ⟨ξ, c, ⟨n, n0, hn⟩, h1⟩ := AutomorphicTensorProduct.InducedTypeExistence.ex_sep (x := ptV K u) hy
  refine ⟨ξ, c, isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext fun a => by simpa using hn a⟩, y, ?_, h1⟩
  show ‖(1 + (SymplecticTransfer.unif u).val : AdelicSymplecticBasics.Fv K u)‖ = 1
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 v2.le) (Valued.toNormedField.one_le_norm_iff.2 v2.ge)
theorem ind_of [IsTotallyComplex K] (χ : Hecke K) {e t l r} (hi : AtInf χ e t l r) :
    RankinSelbergTheory.Ind χ.cusp 0 0 (fun w _ => l w) (fun w _ => (r w : ℂ) * I) := by
  obtain ⟨E, iE, pE⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 χ.cusp
  have h : ∀ w i, E w i = (l w, (r w : ℂ) * I) := fun w i => by
    have a := pE w
    rw [Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 χ w (l w) (r w * I) (hi.2 w)] at a
    have : E w i ∈ ({(l w, (r w : ℂ) * I)} : Multiset (ℤ × ℂ)) := by
      rw [a]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact Multiset.mem_singleton.1 this
  simpa only [h] using iE
theorem par_char (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (χ : Hecke K) (hu : UH χ) (v : AutomorphicTensorProduct.Pl K) : ∃ b : (locOf (ptV K v)).Irr, χ.cusp.par (ptV K v) = ({(b, 0)} : (locOf (ptV K v)).Par) := by
  obtain ⟨b, u, hb⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.exists_parQ_eq_singleton (x := ptV K v) LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out (χ.loc_cont v)
  have hn := LocalCoefficients.PrincipalSeriesSegments.par_norm (χ.loc_cont v) hb (SymplecticTransfer.unif v)
  have h1 : ‖((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)‖ = 1 := BaseChangeAndInduction.norm_localCharacter_eq_one hu v _
  have q1 : 1 < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have n1 : ‖(SymplecticTransfer.unif v).val‖ = (SymplecticTransfer.qv v)⁻¹ := SymplecticTransfer.norm_unif v
  have h2 : ((SymplecticTransfer.qv v)⁻¹ : ℝ) ^ u = 1 := by
    rw [← n1]
    exact hn.symm.trans h1
  have q0 : (0 : ℝ) < (SymplecticTransfer.qv v)⁻¹ := inv_pos.2 (by linarith)
  have h3 := congrArg Real.log h2
  rw [Real.log_rpow q0, Real.log_one, Real.log_inv] at h3
  have l1 : Real.log (SymplecticTransfer.qv v) ≠ 0 := (Real.log_pos q1).ne'
  have u0 : u = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd (neg_eq_zero.1 h) l1
  refine ⟨(b, 0), ?_⟩
  rw [show χ.cusp.par (ptV K v) = parameterOfQuasicharacter _ (χ.loc v) from TotallyRealFunctoriality.ArtinLocalParameters₃.char_par' Z (ptV K v) χ, hb, u0]
  rfl
theorem tempered_unitary_hecke_character (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) [IsTotallyComplex K] {χ : Hecke K} (hu : UH χ) {e t l r} (hi : AtInf χ e t l r) : TpE (cf χ.cusp one_pos) := by
  have uc : χ.cusp.Unitary := (Hecke.unitary_iff _).2 hu
  have tm : ∀ v, ∀ a ∈ (cf χ.cusp one_pos).f.par (ptV K v), a.2 = 0 := fun v a ha => by
    obtain ⟨b, hb⟩ := par_char Z χ hu v
    have h1 : a ∈ χ.cusp.par (ptV K v) := ha
    rw [hb] at h1
    rw [show a = (b, 0) from Multiset.mem_singleton.1 h1]
  refine ⟨(AutomorphicTensorProduct.sph_ev I {cf χ.cusp one_pos}).mono fun v s => ?_, ⟨fun w => ?_, fun w φ hφ a ha => ?_⟩, tm⟩
  · have s' := AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 s
    exact ((LocalLanglandsCorrespondence.uniP_of_in I Z K (cf χ.cusp one_pos) v uc).2.2.2 s').2 (tm v)
  · exact (IsEmpty.false w).elim
  · have e1 := (LocalHarmonicAnalysis.parC_jC_iff_eq χ.cusp w φ).1 hφ
    rw [e1, Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 χ w (l w) ((r w : ℂ) * Complex.I) (hi.2 w), Multiset.mem_singleton] at ha
    rw [ha]
    simp
end SolubleTowers.Cv.E
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv
theorem g1B : G1B := E.hecke_character_of_local_characters
end SolubleTowers.Cv
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.Cv SolubleTowers.Cv.E SymmetricPowerDeduction.Loc
open UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange (isTotallyComplex_extension₂)
attribute [local instance] LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
theorem converseRankOne_of_hypotheses (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hA : G1A) (hP : CvP) (hG : GlobalFunctionalEquationOfPair) (hW : WsA) (hX : FiniteOrderCharactersWithComponents) (hTw : TwF) : ConverseTheoremRankOne := by
  intro K K₁ _ _ p s σ η C hp F _ h S S₁ Θ hTC hAdm hU hS₁ hW' hFl hrk hR T
  have tcF : IsTotallyComplex F := (hTw.2.2.2.2.2.1 F).2.2 hTC
  have tcK : IsTotallyComplex K := isTotallyComplex_extension₂ h tcF
  have := tcK
  obtain ⟨φ, hφ, hsp, hch⟩ := hP K K₁ p s σ η C hp F h S S₁ Θ hAdm hU hS₁ hW' hFl
  have hsy : IsCharacterSystem K S.rk Θ := by
    have e : rank S₁ = S.rk := by
      have := ((BaseChangeAndInduction.Main.wOps K K₁ C.le {S} {S} S₁ S₁).2 hW').2.1
      simpa [rank] using this
    exact e ▸ hFl.1
  obtain ⟨⟨m, π⟩, hm⟩ := S
  obtain rfl : m = 1 := hrk
  obtain ⟨ω, rfl⟩ := exists_hecke π
  have uω : UH ω := (Hecke.unitary_iff ω).1 hU
  choose χ c1 c2 c3 c4 using hch rfl ω rfl
  have hB : ({v | ¬ Unr (l := locOf _) (φ v)} ∪ (T : Set (AutomorphicTensorProduct.Pl K))).Finite := (Filter.eventually_cofinite.1 hφ.2).union T.finite_toSet
  obtain ⟨p₀, sp, hpB⟩ := pick (N := K₁) _ hB
  set U : Finset (AutomorphicTensorProduct.Pl K) := ov (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) p₀ with hUd
  have mU : ∀ {w : AutomorphicTensorProduct.Pl K}, w ∈ U ↔ und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) w = p₀ := BaseChangeAndInduction.mem_placesOver₆
  have unU : ∀ u ∈ U, Unr (l := locOf _) (φ u) := fun u hu => by
    by_contra hc
    exact hpB u (mU.1 hu) (Or.inl hc)
  have dUT : Disjoint U T := Finset.disjoint_left.2 fun u hu ht => hpB u (mU.1 hu) (Or.inr ht)
  obtain ⟨u₀, hu₀⟩ := AutomorphicTensorProduct.exists_placeUnder_eq (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) p₀
  obtain ⟨v₀, hv₀⟩ := AutomorphicTensorProduct.exists_placeUnder_eq (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F) p₀
  have neU : U.Nonempty := ⟨u₀, mU.2 hu₀⟩
  have spv : SplitIn h v₀ := split_sub h C.le sp hv₀
  have overU : ∀ w, und h w = v₀ → w ∈ U := fun w hw => mU.2 (by
    rw [← hv₀, ← hw]; exact AutomorphicTensorProduct.placeUnder_trans (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F) h w)
  have splU : ∀ u ∈ U, SplitIn C.le u := fun u hu => split_sub C.le le_rfl sp (mU.1 hu)
  have eqU : ∀ u ∈ U, χ u = lch ω u := fun u hu =>
    character_parameter_injective _ (c1 u) (ω.loc_cont u) ((c3 u).symm.trans ((hsp u (splU u hu)).trans (par_of Z ω u)))
  have cU : ∀ u, Unr (l := locOf _) (φ u) → LocalCoefficients.IsUnramifiedQuasiCharacter _ (χ u) := fun u hu => unramified_character_of_unramified_parameter _ (c1 u) (c3 u ▸ hu)
  have ωU : ∀ u ∈ U, ω.Unr u := fun u hu y hy => by
    have := cU u (unU u hu) y hy
    rwa [eqU u hu] at this
  choose ξ x1 x2 x3 using fun u : AutomorphicTensorProduct.Pl K => ram_ex u
  obtain ⟨lam, f0, fu, el⟩ := hX K U ξ fun w _ => ⟨x1 w, x2 w⟩
  have lamR : ∀ u ∈ U, ¬ lam.Unr u := fun u hu hc => by
    obtain ⟨y, y1, y2⟩ := x3 u
    exact y2 (by rw [← el u hu]; exact hc y y1)
  obtain ⟨c, c0, HG⟩ := hG F K h tcF 1
  have nice : ∃ c : ℂ, c ≠ 0 ∧ ∀ (μ : Hecke K) e t l r e' t' l' r', G0 p μ → (∀ u ∈ U, μ.Unr u) → AtInf ω e t l r → AtInf μ e' t' l' r' →
      IsEntireWithFunctionalEquation₂ (fun v => parameterOfQuasicharacter _ (χ v * lch lam v * lch μ v)) c fun s => ∏ w, gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * Complex.I) s := by
    refine ⟨c, c0, fun μ e t l r e' t' l' r' g0 mμ aω aμ => ?_⟩
    let ν : Hecke K := lam.mul μ
    have uν : UH ν := fun a => by
      show ‖((lam.χ a * μ.χ a : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_mul, norm_mul, fu a, g0.1 a, one_mul]
    have coν : ∀ w z, ν.co w z = μ.co w z := fun w z => by
      have e : ∀ a : ℂˣ, (lam.χ ((1, Pi.mulSingle w z), 1) : ℂˣ) * a = a := fun a => by rw [f0.2, one_mul]
      exact e _
    have g0ν : G0 p ν := ⟨uν, fun w ζ hζ => by rw [coν, g0.2 w ζ hζ]⟩
    have aν : AtInf ν e' t' l' r' := ⟨fun w => (IsEmpty.false w).elim, fun w x => by rw [coν]; exact aμ.2 w x⟩
    have uσ : (cf ν.cusp one_pos).f.Unitary := (Hecke.unitary_iff ν).2 uν
    have e1 : tp (cf ν.cusp one_pos) φ = fun v => parameterOfQuasicharacter _ (χ v * lch lam v * lch μ v) := funext fun v => by
      show tenP (l := locOf _) (ν.cusp.par (ptV K v)) (φ v) = _
      rw [par_of Z ν v, c3 v]
      refine (LocalCoefficients.PrincipalSeriesSegments.par_mul (x := ptV K v) (ν.loc_cont v) (c1 v)).trans (congrArg _ ?_)
      show lch (lam.mul μ) v * χ v = _
      rw [localCharacter_mul]
      refine MonoidHom.ext fun y => ?_
      show lch lam v y * lch μ v y * χ v y = χ v y * lch lam v y * lch μ v y
      rw [mul_comm (_ * _) (χ v y), mul_assoc]
    have ram : ∃ v, SplitIn h v ∧ ∀ w, und h w = v → ∀ a ∈ tp (cf ν.cusp one_pos) φ w, ¬ IsUnramifiedIrreducible a.1.1 := ⟨v₀, spv, fun w hw a ha => by
      have hwU := overU w hw
      rw [e1] at ha
      have cc : Continuous (χ w * lch lam w * lch μ w) := by
        show Continuous fun y => χ w y * lch lam w y * lch μ w y
        exact ((c1 w).mul (lam.loc_cont w)).mul (μ.loc_cont w)
      refine not_unramified_parameter_of_ramified _ cc (fun hq => lamR w hwU fun y hy => ?_) a ha
      have a1 : χ w y * lch lam w y * lch μ w y = 1 := hq y hy
      have a2 := cU w (unU w hwU) y hy
      have a3 : lch μ w y = 1 := mμ w hwU y hy
      show lch lam w y = 1
      rw [a2, a3, mul_one, one_mul] at a1
      exact a1⟩
    have nc := HG _ (cf ν.cusp one_pos) Θ φ 0 0 _ _ 0 0 _ _ (by rfl) hU uσ hsy hφ (tempered_unitary_hecke_character I Z uν aν) (hR ν g0ν)
      (ind_of ω aω) (ind_of ν aν) ram
    have e2 : gI (fun w _ => l w) (fun w _ => (r w : ℂ) * Complex.I) (fun w _ => l' w) (fun w _ => (r' w : ℂ) * Complex.I) =
        fun s => ∏ w, gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * Complex.I) s := funext fun s => by
      simp only [gI]
      refine Finset.prod_congr rfl fun w _ => ?_
      show ∏ _i : Fin 1, ∏ _j : Fin 1, gC (l w + l' w) ((r w : ℂ) * Complex.I + (r' w : ℂ) * Complex.I) s = _
      rw [Fin.prod_univ_one, Fin.prod_univ_one]
      push_cast
      rw [add_mul]
    rw [← e1, ← e2]
    exact nc
  let D : D1 K := ⟨p, U, ω, χ, lam, hp, tcK, uω, neU, fun v => ⟨c1 v, c2 v, c4 v⟩, hφ.2.mono fun v hv => cU v hv,
    fun u hu => ⟨eqU u hu, ωU u hu, lamR u hu⟩, ⟨f0, fu⟩, nice⟩
  obtain ⟨ω', hω'⟩ := g1B K D (hA K D)
  exact ⟨U, CMBaseChange.heckeCharIsobaric ω', dUT, fun P hP hv => sys_eq Z hW hsy hφ ω' ((c3 _).trans (congrArg _ (hω' _ hv).symm)) P hP rfl⟩
end SolubleTowers.N
end
end
