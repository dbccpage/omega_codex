import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open PolarisedDeformation DworkFamily DworkFamily.R

def DworkCurveGroupExists : Prop := PlaceImageStatement → ∀ (N n u : ℕ) (L : Fld) (c : Qb) (S : Sg (kp L)), IsDworkParameterAnyRank N n u → K0 N n u ≤ L →
  c ∈ kp L → c ≠ 0 → Nonempty (ConjugationTransport N n u L c S)
def DworkMonodromyPolarised : Prop := C.BrauerNesbittIrreducibleCase → ∀ (N n u q : ℕ) [Fact q.Prime] (j : Qb →+* Ql q) (J : Jac q j) (F : Fam N n u q j J),
  IsDworkParameterAnyRank N n u → q ≡ 1 [MOD N] → IrG F → MatrixPolarisation F
def DworkSpecialisationCompat : Prop := ∀ (N n u q : ℕ) [Fact q.Prime] (j : Qb →+* Ql q) (J : Jac q j) (F : Fam N n u q j J) (L : Fld)
  (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y : GL (Fin n) (kl q)), IsDworkParameterAnyRank N n u → K0 N n u ≤ L → c ∈ kp L →
  c ≠ 0 → Spc S (fun h => Y⁻¹ * F.rhob (Θ.g h) * Y) N c F.R
def DworkPolarisedFibreAllRanks : Prop := PolarisedRepConstruction → DworkSpecialisationCompat → ∀ (N n u q : ℕ) [Fact q.Prime] (j : Qb →+* Ql q) (J : Jac q j) (F : Fam N n u q j J)
  (L : Fld) (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y : GL (Fin n) (kl q)) (om : G →* (kl q)ˣ),
  IsDworkParameterAnyRank N n u → CM (kp L) L → K0 N n u ≤ L → (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 → IsCyclotomicCharacterPower q N om → MatrixPolarisation F →
  (∀ M : Mat n (kl q), (∀ g, Geo g → M * (F.rhob g).val = (F.rhob g).val * M) → ∃ a : kl q, M = a • 1) →
  ∃ A : PolarisedRepWithAdjoint S L n (kl q), IsTransportedFamily A N c F.R om ∧ ∀ h, A.ρ h = Y⁻¹ * F.rhob (Θ.g h) * Y
end DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation
open DworkFamily DworkFamily.R DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open PolarisedDeformation
namespace G
variable {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}

lemma red_conj_eq_conj_red {R R' : Rep n (Ol q)} {W : GL (Fin n) (Ol q)} {s : G} (h : R' s = W * R s * W⁻¹) :
    red R' s = rd W * red R s * (rd W)⁻¹ := by
  show Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol q)) (R' s) = _
  rw [h, map_mul, map_mul, map_inv]
  rfl

end G

theorem dworkSpecialisationCompat_holds : DworkSpecialisationCompat := by
  intro N n u q _ j J F L c S Θ Y hP hK hc hc0 a pl k ha hfd hLk hak
  have hck : c ∈ k := hLk ((inf_le_left : kp L ≤ L) hc)
  have hKk : K0 N n u ≤ k := hK.trans hLk
  have hrep := F.rep k c a hfd hKk hck hak hc0 ha
  have hGal : ∀ s, s ∈ Gal k → s ∈ Gal L := fun s hs =>
    IntermediateField.fixingSubgroup_antitone hLk hs
  refine ⟨fun x hx y hy => ?_, PolarisedDeformation.th2.sm_red_of_isRep hrep, ?_⟩
  · show Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol q)) (F.R c a (x * y)) = _
    rw [hrep.1 x hx y hy, map_mul]
    rfl
  have hN : N ≠ 0 := by have := hP.three; omega
  have hγ0 : Θ.γ ≠ 0 := by
    intro h
    have := Θ.hγ
    rw [h, zero_pow hN] at this
    exact hc0 this.symm
  obtain ⟨p', hp'⟩ := Θ.plc a pl
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨p, hp⟩ : ∃ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h) := by
      have key : ∀ (b : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ b), b = 0 →
          (∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h)) →
          ∃ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h) := by
        rintro b p rfl h
        exact ⟨p, h⟩
      exact key _ p' (zero_div _) hp'
    obtain ⟨X, hX⟩ := F.spec0 p
    obtain ⟨W, hW⟩ := F.v0c k c Θ.γ hfd hKk hck Θ.hγ hc0
    refine ⟨Y⁻¹ * X * (rd W)⁻¹, fun g hg hgk => ?_⟩
    show Y⁻¹ * F.rhob (Θ.g g) * Y = _
    rw [hX (Θ.g g) (S.σ g) _ (Θ.in0 g (hGal _ hgk)) (hp g hg) (Θ.ht g),
      G.red_conj_eq_conj_red (R := fun σ => F.V0 σ (Θ.γ / σ Θ.γ)) (hW _ hgk)]
    have hr : red (fun σ => F.V0 σ (Θ.γ / σ Θ.γ)) (S.σ g) = rd (F.V0 (S.σ g) (Θ.γ / S.σ g Θ.γ)) := rfl
    rw [hr]
    group
  · have ht0 : a / Θ.γ ≠ 0 := div_ne_zero ha0 hγ0
    have ht1 : (a / Θ.γ) ^ N ≠ 1 := by
      rw [div_pow, Θ.hγ]
      intro h
      exact ha ((div_eq_one_iff_eq hc0).1 h)
    obtain ⟨X, hX⟩ := F.spec _ p' ht0 ht1
    have e : ((a / Θ.γ) ^ N)⁻¹ = c / a ^ N := by rw [div_pow, Θ.hγ, inv_div]
    rw [e] at hX
    obtain ⟨W, hW⟩ := F.scale₃ k (c / a ^ N) 1 a hfd hKk (div_mem hck (pow_mem hak N)) k.one_mem hak ha0
    rw [div_mul_cancel₀ _ (pow_ne_zero N ha0), one_mul] at hW
    refine ⟨Y⁻¹ * X * (rd W)⁻¹, fun g hg hgk => ?_⟩
    show Y⁻¹ * F.rhob (Θ.g g) * Y = _
    rw [hX (Θ.g g) (S.σ g) (Θ.in0 g (hGal _ hgk)) (hp' g hg), G.red_conj_eq_conj_red (hW _ hgk)]
    group
end DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
lemma kc_eq_algebraMap (x : Qb) : kc x = algebraMap Qb Kb x := by
  unfold kc
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma kc_map_pow (x : Qb) (m : ℕ) : kc (x ^ m) = kc x ^ m := by simp [kc_eq_algebraMap]
lemma eq_of_kc_eq {x y : Qb} (h : kc x = kc y) : x = y := by
  rw [kc_eq_algebraMap, kc_eq_algebraMap] at h
  exact (algebraMap Qb Kb).injective h

lemma closureAut_mul_apply (g h : GK) (x : Kb) : (g * h) x = g (h x) := rfl
lemma closureAut_apply_inv_apply (g : GK) (x : Kb) : g (g⁻¹ x) = x := g.apply_symm_apply x
lemma closureAut_inv_apply_apply (g : GK) (x : Kb) : g⁻¹ (g x) = x := g.symm_apply_apply x

lemma algebraMap_polynomial_mem_subring (S : Subring Kb) (hc : ∀ c, kc c ∈ S) (ht : tt ∈ S) (q : Qb[X]) :
    algebraMap Qb[X] Kb q ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact S.mul_mem (hc a) (S.pow_mem ht m)

section zmod
variable {N n u : ℕ}

lemma pow_val_mul_of_pow_eq_one {z : Qb} (hz : z ^ N = 1) (a b : ZMod N) (hN : 0 < N) :
    z ^ (a * b).val = (z ^ a.val) ^ b.val := by
  haveI : NeZero N := ⟨hN.ne'⟩
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ hz, pow_mul]

lemma natCast_zmod_pow_rank_eq_one (P : IsDworkParameterAnyRank N n u) : (u : ZMod N) ^ n = 1 := by
  have := pow_orderOf_eq_one (u : ZMod N)
  rwa [P.ord] at this

lemma memPowersMod_one₂ (P : IsDworkParameterAnyRank N n u) : MemPowersMod N n u 1 := ⟨0, P.np.pos, by simp⟩

lemma memPowersMod_mul (P : IsDworkParameterAnyRank N n u) {a b : ZMod N} (ha : MemPowersMod N n u a) (hb : MemPowersMod N n u b) :
    MemPowersMod N n u (a * b) := by
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  refine ⟨(i + j) % n, Nat.mod_lt _ P.np.pos, ?_⟩
  rw [← pow_add, ← P.ord, pow_mod_orderOf]

lemma memPowersMod_exists_inv (P : IsDworkParameterAnyRank N n u) {a : ZMod N} (ha : MemPowersMod N n u a) :
    ∃ b, MemPowersMod N n u b ∧ a * b = 1 := by
  obtain ⟨i, hi, rfl⟩ := ha
  refine ⟨(u : ZMod N) ^ (n - i), ⟨(n - i) % n, Nat.mod_lt _ P.np.pos, ?_⟩, ?_⟩
  · rw [← P.ord, pow_mod_orderOf]
  · rw [← pow_add, Nat.add_sub_cancel' hi.le, natCast_zmod_pow_rank_eq_one P]

lemma Om_one_one (P : IsDworkParameterAnyRank N n u) : ActsOnRootsOfUnityByPow N 1 1 := fun z _ => by
  haveI : Fact (1 < N) := ⟨by have := P.three; omega⟩
  rw [ZMod.val_one, pow_one]; rfl

lemma Om_mul_mul (P : IsDworkParameterAnyRank N n u) {σ τ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (k : ActsOnRootsOfUnityByPow N τ b) :
    ActsOnRootsOfUnityByPow N (σ * τ) (a * b) := fun z hz => by
  have : 0 < N := by have := P.three; omega
  show σ (τ z) = _
  rw [k z hz, map_pow, h z hz, pow_val_mul_of_pow_eq_one hz a b this]

lemma Om_inv_of_mul_eq_one (P : IsDworkParameterAnyRank N n u) {σ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (hb : a * b = 1) :
    ActsOnRootsOfUnityByPow N σ⁻¹ b := fun z hz => by
  have h0 : 0 < N := by have := P.three; omega
  have h1 : z ^ (1 : ZMod N).val = z := (Om_one_one P z hz).symm
  apply σ.injective
  have e : σ (σ⁻¹ z) = z := σ.apply_symm_apply z
  rw [e, map_pow, h z hz, ← pow_val_mul_of_pow_eq_one hz a b h0, hb, h1]

variable (N n u) in
def DworkMonodromyDomain (P : IsDworkParameterAnyRank N n u) : Subgroup GK where
  carrier := {g | ScalesParameterByRootOfUnity N n u g}
  one_mem' := ⟨1, 1, 1, fun _ => rfl, memPowersMod_one₂ P, Om_one_one P, one_pow _, by rw [constant_one₂, one_mul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ ⟨σ', a', z', hσ', ha', hO', hz', ht'⟩
    refine ⟨σ * σ', a * a', σ z' * z, fun x => ?_, memPowersMod_mul P ha ha', Om_mul_mul P hO hO', ?_, ?_⟩
    · rw [closureAut_mul_apply, hσ', hσ]; rfl
    · rw [mul_pow, ← map_pow, hz', hz, map_one, one_mul]
    · rw [closureAut_mul_apply, ht', map_mul, ht, hσ, constant_mul₂, mul_assoc]
  inv_mem' := by
    rintro g ⟨σ, a, z, hσ, ha, hO, hz, ht⟩
    obtain ⟨b, hb, hab⟩ := memPowersMod_exists_inv P ha
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : 0 < N := by have := P.three; omega
      simp [this.ne'] at hz
    have ho : Over g⁻¹ σ⁻¹ := fun x => by
      have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      conv_lhs => rw [← e, ← hσ]
      exact closureAut_inv_apply_apply g _
    refine ⟨σ⁻¹, b, σ⁻¹ z⁻¹, ho, hb, Om_inv_of_mul_eq_one P hO hab, ?_, ?_⟩
    · rw [← map_pow, inv_pow, hz, inv_one, map_one]
    · have e : σ (σ⁻¹ z⁻¹) = z⁻¹ := σ.apply_symm_apply _
      apply g.injective
      rw [closureAut_apply_inv_apply, map_mul, hσ, e, ht, ← mul_assoc, ← constant_mul₂, inv_mul_cancel₀ hz0, constant_one₂, one_mul]

lemma mem_dworkMonodromyDomain_of_geometric (P : IsDworkParameterAnyRank N n u) {g : GK} (h : Geo g) : g ∈ DworkMonodromyDomain N n u P :=
  ⟨1, 1, 1, h.1, memPowersMod_one₂ P, Om_one_one P, one_pow _, by rw [constant_one₂, one_mul]; exact h.2⟩

variable (N n u) in
def DworkGeometricSubgroup (P : IsDworkParameterAnyRank N n u) : Subgroup (DworkMonodromyDomain N n u P) where
  carrier := {g | Geo g.1}
  one_mem' := ⟨fun _ => rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x => ?_, ?_⟩
    · show g.1 (h.1 _) = _
      rw [h3, h1]; rfl
    · show g.1 (h.1 _) = _
      rw [h4, h2]
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨fun x => ?_, ?_⟩
    · show g.1⁻¹ _ = _
      have : g.1 (kc x) = kc x := h1 x
      conv_lhs => rw [← this]
      exact closureAut_inv_apply_apply _ _
    · show g.1⁻¹ _ = _
      conv_lhs => rw [← h2]
      exact closureAut_inv_apply_apply _ _

instance ge_normalX (P : IsDworkParameterAnyRank N n u) : (DworkGeometricSubgroup N n u P).Normal := ⟨by
  rintro h ⟨h1, h2⟩ g
  obtain ⟨σ, a, z, hσ, -, -, -, ht⟩ := g.2
  obtain ⟨σ', a', z', hσ', -, -, -, ht'⟩ := (g⁻¹).2
  have hv : ∀ x, g.1 (g⁻¹.1 x) = x := fun x => closureAut_apply_inv_apply g.1 x
  have ho : ∀ x, (h.1 (kc x)) = kc x := h1
  refine ⟨fun x => ?_, ?_⟩
  · show g.1 (h.1 (g⁻¹.1 _)) = _
    rw [hσ', ho, ← hσ', hv]; rfl
  · show g.1 (h.1 (g⁻¹.1 _)) = _
    rw [ht', map_mul, ho, h2, ← ht', hv]⟩

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

def dworkMonodromyInBasis (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
    DworkMonodromyDomain N n u P →* GL (Fin n) (kl p) :=
  MonoidHom.mk' (fun g => X⁻¹ * F.rhob g.1 * X) fun a b => by
    rw [show ((a * b : DworkMonodromyDomain N n u P) : GK) = a.1 * b.1 from rfl, F.mul _ _ a.2 b.2]
    group

lemma dworkMonodromyInBasis_apply (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) (g : DworkMonodromyDomain N n u P) :
    dworkMonodromyInBasis P F X g = X⁻¹ * F.rhob g.1 * X := rfl

variable (N n u) in
def DworkDecompositionSubgroup (P : IsDworkParameterAnyRank N n u) {a : Qb} (p0 : MoretBaillyTheory.PlaceOverPoint₂ a) : Subgroup (DworkMonodromyDomain N n u P) where
  carrier := {g | ∀ z, g.1 z ∈ p0.O ↔ z ∈ p0.O}
  one_mem' _ := Iff.rfl
  mul_mem' {g h} hg hh z := by
    show g.1 (h.1 z) ∈ _ ↔ _
    rw [hg, hh]
  inv_mem' {g} hg z := by
    have := hg (g⁻¹.1 z)
    rw [show g.1 (g⁻¹.1 z) = z from closureAut_apply_inv_apply g.1 z] at this
    exact this.symm

end zmod
end DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkPolarisedFibre
open DworkFamily DworkFamily.R DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation.G DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open PolarisedDeformation
open _root_.DworkFamily.R.C in
theorem dworkPolarisedFibreAllRanks_holds : DworkPolarisedFibreAllRanks := by
  intro prx dworkSpecialisationCompat_holds N n u q _ j J F L c S Θ Y om par cm k0 out hc c0 iom pm com
  have hn : 0 < n := par.np.pos
  obtain ⟨cc, hcc⟩ : ∃ c : G, GreenbergWilesCohomology.Conj c := by
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
    exact ⟨c, _, hc⟩
  have ccF : cc ∈ Gal (kp L) := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx.2 cc (Subgroup.subset_closure hcc)
  obtain ⟨pl⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (0 : Qb)
  obtain ⟨h₀, -, hh₀⟩ := S.lift 0 pl cc ccF (map_zero cc)
  have o₀ : S.σ h₀ ∉ Gal L := hh₀ ▸ cm.cx cc hcc
  obtain ⟨a, ha, hOm⟩ := out _ (S.mem h₀) o₀
  have hNt : Θ.g h₀ tt ^ N = tt ^ N := by
    have e1 : (Θ.γ / S.σ h₀ Θ.γ) ^ N = 1 := by
      have hfix : S.σ h₀ c = c := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (S.mem h₀) c hc
      rw [div_pow, ← map_pow, Θ.hγ, hfix, div_self c0]
    rw [Θ.ht, mul_pow, kc_eq_algebraMap, ← map_pow, e1, map_one, one_mul]
  obtain ⟨lam, Jm, lmul, lconj, lloc, lpol⟩ := pm (Θ.g h₀) (S.σ h₀) a (Θ.ovr h₀) ha hOm hNt
  set H : Subgroup (FunctionFieldGaloisGroup (kp L)) := (Gal L).comap S.σ with hH
  have inH : ∀ {h}, h ∈ H ↔ S.σ h ∈ Gal L := Iff.rfl
  have hR : ∀ a ∈ H, ∀ b ∈ H, F.rhob (Θ.g (a * b)) = F.rhob (Θ.g a) * F.rhob (Θ.g b) := fun a ha b hb => by
    rw [map_mul, F.mul _ _ (Θ.in0 a ha) (Θ.in0 b hb)]
  have hl : ∀ a ∈ H, ∀ b ∈ H, lam (Θ.g (a * b)) = lam (Θ.g a) * lam (Θ.g b) := fun a ha b hb => by
    rw [map_mul, lmul _ _ (Θ.in0 a ha) (Θ.in0 b hb)]
  have hlc : ∀ t ∈ H, ∀ g ∈ H, lam (Θ.g (t * g * t⁻¹)) = lam (Θ.g g) := fun t ht g hg => by
    rw [map_conj_of_map_mul_on_subgroup H (fun h => lam (Θ.g h)) hl ht hg, mul_comm (lam (Θ.g t)), mul_inv_cancel_right]
  have hout : ∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L → s * g * s⁻¹ = h₀ * ((h₀⁻¹ * s) * g * (h₀⁻¹ * s)⁻¹) * h₀⁻¹ := by
    intro s g _ _
    group
  have hx : ∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L → S.σ ((h₀⁻¹ * s) * g * (h₀⁻¹ * s)⁻¹) ∈ Gal L :=
    fun s g _ hg => conj_in cm _ _ hg
  obtain ⟨A, hρ, hlam, -⟩ := prx L S n (kl q) (fun h => Y⁻¹ * F.rhob (Θ.g h) * Y) (fun h => lam (Θ.g h))
    (fun s => Y⁻¹ * Jm * tI (F.rhob (Θ.g (h₀⁻¹ * s))) * tI Y) cm
    (fun a b ha hb => by
      show Y⁻¹ * F.rhob (Θ.g (a * b)) * Y = _
      rw [hR a ha b hb]; group)
    (fun a b ha hb => by
      show lam (Θ.g (a * b)) = _
      rw [hl a ha b hb])
    (fun s g hg => by
      show lam (Θ.g (s * g * s⁻¹)) = lam (Θ.g g)
      by_cases hs : S.σ s ∈ Gal L
      · exact hlc s hs g hg
      · rw [hout s g hs hg, map_mul, map_mul, map_inv, lconj _ (Θ.in0 _ (hx s g hs hg))]
        exact hlc _ (cross cm o₀ hs) g hg)
    (fun s g hs hg => by
      have ht : h₀⁻¹ * s ∈ H := cross cm o₀ hs
      have e1 := lpol _ (Θ.in0 _ (hx s g hs hg))
      rw [← map_inv, ← map_mul, ← map_mul, ← hout s g hs hg, map_conj_of_map_mul_on_subgroup H (fun h => F.rhob (Θ.g h)) hR ht hg,
        hlc _ ht g hg] at e1
      exact pol_core Y Jm _ _ _ _ e1)
    (fun M hM => by
      obtain ⟨b, hb⟩ := com (Y.val * M * Y⁻¹.val) fun g hg => by
        obtain ⟨h, h1, rfl⟩ := Θ.geo' g hg
        exact comm_conj Y _ M (hM h (by rw [h1]; exact (Gal L).one_mem))
      refine ⟨b, ?_⟩
      have h1 : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul]; simp
      calc M = Y⁻¹.val * (Y.val * M * Y⁻¹.val) * Y.val := by
            simp only [mul_assoc, h1, mul_one]
            simp only [← mul_assoc, h1, one_mul]
        _ = b • 1 := by rw [hb]; simp)
  have hone : F.rhob (Θ.g 1) = 1 := pm_one H (fun h => F.rhob (Θ.g h)) hR
  refine ⟨A, ⟨?_, ?_, ?_⟩, fun h => by rw [hρ]⟩
  ·
    obtain ⟨S0, hS0⟩ := F.cont
    obtain ⟨T0, hT0⟩ := fix_gens cm.fd
    obtain ⟨T', hT'⟩ := Θ.opn (S0 ∪ S0.image (Θ.g h₀).symm)
    refine ⟨T' ∪ T0.image kc, fun h hf => ?_⟩
    have hL : S.σ h ∈ Gal L := hT0 _ fun x hx => by
      have e := hf (kc x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      rw [S.act] at e
      exact eq_of_kc_eq e
    have hfix := hT' h fun z hz => hf z (Finset.mem_union_left _ hz)
    have r1 : F.rhob (Θ.g h) = 1 := by
      rw [← hone]
      exact hS0 _ _ (Θ.in0 h hL) (Θ.in0 1 (by rw [map_one]; exact (Gal L).one_mem)) fun y hy => by
        rw [hfix y (Finset.mem_union_left _ hy), map_one]; rfl
    have hL2 := conj_in cm h₀ h hL
    have r2 : F.rhob (Θ.g (h₀ * h * h₀⁻¹)) = 1 := by
      rw [← hone]
      refine hS0 _ _ (Θ.in0 _ hL2) (Θ.in0 1 (by rw [map_one]; exact (Gal L).one_mem)) fun y hy => ?_
      have e := hfix _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
      rw [map_mul, map_mul, map_inv, map_one]
      show Θ.g h₀ (Θ.g h ((Θ.g h₀).symm y)) = y
      rw [e]
      exact (Θ.g h₀).apply_symm_apply y
    refine ⟨hL, by rw [hρ]; show Y⁻¹ * F.rhob (Θ.g h) * Y = 1; rw [r1]; simp, ?_⟩
    rw [hlam]
    have e := lpol _ (Θ.in0 h hL)
    rw [← map_inv, ← map_mul, ← map_mul, r2, r1] at e
    apply Units.ext
    refine one_smul_eq hn _ ?_
    have h2 : Jm.val * Jm⁻¹.val = 1 := by rw [← Units.val_mul]; simp
    simpa [h2] using e
  · rw [hρ]
    exact dworkSpecialisationCompat_holds N n u q j J F L c S Θ Y par k0 hc c0
  · intro x pl' hx g hg hgL
    rw [hlam]
    obtain ⟨p', hp'⟩ := Θ.plc x pl'
    obtain ⟨b, hb⟩ := iom.1 (S.σ g)
    have ne : (x / Θ.γ) ^ N ≠ 1 := by
      rw [div_pow, Θ.hγ]
      intro e
      exact hx ((div_eq_one_iff_eq c0).1 e)
    have l1 := lloc _ p' (Θ.g g) (S.σ g) b (Or.inr ne) (Θ.in0 g hgL) (hp' g hg) hb
    have o1 := iom.2 (S.σ g) b hb
    apply Units.ext
    show (lam (Θ.g g) : kl q) = om (S.σ g)
    linear_combination (om (S.σ g) : kl q) * l1 - (lam (Θ.g g) : kl q) * o1
end DworkFamily.ResidualMatchingAllRanks.DworkPolarisedFibre
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkCurveGroupTransport
open DworkFamily DworkFamily.R DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open PolarisedDeformation
namespace F


lemma ex_ΘX {γ : Qb} (h0 : γ ≠ 0) : ∃ Θ : GK, ∀ q : Qb[X],
    Θ (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb (q.comp (C γ * X)) := by
  have comp2 : ∀ (q : Qb[X]) (a b : Qb), a * b = 1 → (q.comp (C a * X)).comp (C b * X) = q := by
    intro q a b hab
    rw [comp_assoc]
    have : (C a * X : Qb[X]).comp (C b * X) = X := by
      simp only [mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, hab, C_1, one_mul]
    rw [this, comp_X]
  let θ : Qb[X] ≃+* Qb[X] :=
    { toFun := fun q => q.comp (C γ * X)
      invFun := fun q => q.comp (C γ⁻¹ * X)
      left_inv := fun q => comp2 q γ γ⁻¹ (mul_inv_cancel₀ h0)
      right_inv := fun q => comp2 q γ⁻¹ γ (inv_mul_cancel₀ h0)
      map_mul' := fun a b => mul_comp a b _
      map_add' := fun a b => add_comp }
  obtain ⟨g, hg⟩ := (MoretBaillyTheory.placeExtension_holds Qb).2.2.2 θ
  exact ⟨g, hg⟩

lemma geometric_fixes_polynomial {k : GK} (hk : Geo k) (q : Qb[X]) : k (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb q := by
  have : ((k : Kb →+* Kb).comp (algebraMap Qb[X] Kb)) = algebraMap Qb[X] Kb := by
    apply Polynomial.ringHom_ext
    · intro x
      exact hk.1 x
    · exact hk.2
  exact congrArg (fun f : Qb[X] →+* Kb => f q) this

def conjTransportHom (Θ : GK) (E : Fld) : FunctionFieldGaloisGroup E →* GK where
  toFun h := Θ * h.1 * Θ⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]

lemma conjTransportHom_apply (Θ : GK) (E : Fld) (h : FunctionFieldGaloisGroup E) (y : Kb) : conjTransportHom Θ E h y = Θ (h.1 (Θ.symm y)) := rfl

lemma apply_tt_eq_self {E : Fld} (h : FunctionFieldGaloisGroup E) : h.1 tt = tt := by
  have := h.2 (X : E[X])
  simpa [tt] using this

end F

open F in
theorem dworkCurveGroupExists_holds : DworkCurveGroupExists := by
  intro img N n u L c S par hK hc hc0
  have hN : 0 < N := by have := par.three; omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  have h0 : γ ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hγ, zero_pow hN.ne'])
  obtain ⟨Θ, hΘ⟩ := ex_ΘX h0
  have hΘc : ∀ x, Θ (kc x) = kc x := fun x => by
    simp only [kc]
    rw [hΘ, C_comp]
  have hΘt : Θ tt = kc γ * tt := by
    simp only [tt, kc]
    rw [hΘ, X_comp, map_mul]
  have hΘc' : ∀ x, Θ.symm (kc x) = kc x := fun x => by
    rw [RingEquiv.symm_apply_eq, hΘc]
  have hΘt' : Θ.symm tt = kc γ⁻¹ * tt := by
    rw [RingEquiv.symm_apply_eq, map_mul, hΘc, hΘt, ← mul_assoc, ← constEmbedding_mul,
      inv_mul_cancel₀ h0, constEmbedding_one, one_mul]
  have ovr : ∀ h : FunctionFieldGaloisGroup (kp L), Over (conjTransportHom Θ (kp L) h) (S.σ h) := fun h x => by
    rw [conjTransportHom_apply, hΘc', S.act, hΘc]
  have ht : ∀ h : FunctionFieldGaloisGroup (kp L), conjTransportHom Θ (kp L) h tt = kc (γ / S.σ h γ) * tt := fun h => by
    rw [conjTransportHom_apply, hΘt', map_mul, S.act, apply_tt_eq_self, map_mul, hΘc, hΘt, ← mul_assoc, ← constEmbedding_mul, map_inv₀,
      div_eq_mul_inv, mul_comm γ]
  have hfix : ∀ h : FunctionFieldGaloisGroup (kp L), S.σ h c = c := fun h => (S.mem h) ⟨c, hc⟩
  have hz : ∀ h : FunctionFieldGaloisGroup (kp L), (γ / S.σ h γ) ^ N = 1 := fun h => by
    rw [div_pow, ← map_pow, hγ, hfix, div_self hc0]
  refine ⟨⟨γ, conjTransportHom Θ (kp L), hγ, ovr, ht, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h hσ
    obtain ⟨a, ha, hO⟩ := DworkGeometryAllRanks.k0a N n u par (S.σ h) (Gal_anti hK hσ)
    exact ⟨S.σ h, a, γ / S.σ h γ, ovr h, ha, hO, hz h, ht h⟩
  · intro h hσ
    refine ⟨?_, ?_⟩
    · have := ovr h
      rwa [hσ] at this
    · rw [ht, hσ]
      simp [div_self h0, constEmbedding_one]
  · intro k hk
    have hg : MoretBaillyTheory.Geo (Θ⁻¹ * k * Θ : GK) := fun q => by
      show Θ.symm (k (Θ (algebraMap Qb[X] Kb q))) = _
      rw [hΘ, geometric_fixes_polynomial hk, ← hΘ, RingEquiv.symm_apply_apply]
    refine ⟨⟨Θ⁻¹ * k * Θ, fun q => hg _⟩, (S.geo _).1 hg, ?_⟩
    show Θ * (Θ⁻¹ * k * Θ) * Θ⁻¹ = k
    group
  · intro T
    refine ⟨T.image Θ.symm, fun h hT y hy => ?_⟩
    rw [conjTransportHom_apply, hT _ (Finset.mem_image_of_mem _ hy), RingEquiv.apply_symm_apply]
  · intro a pl
    obtain ⟨p', hp'⟩ := img Θ (RingEquiv.refl _) a (a / γ) pl (fun q => by
      refine ⟨q.comp (C γ⁻¹ * X), ?_, ?_⟩
      · rw [hΘ, comp_assoc]
        have : (C γ⁻¹ * X : Qb[X]).comp (C γ * X) = X := by
          simp only [mul_comp, C_comp, X_comp]
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]
        rw [this, comp_X]
      · show eval a (q.comp (C γ⁻¹ * X)) = _
        rw [eval_comp, eval_mul, eval_C, eval_X, div_eq_mul_inv, mul_comm])
    refine ⟨p', fun h hs => ⟨fun z => ?_, fun x _ => ovr h x⟩⟩
    rw [conjTransportHom_apply, hp', hs]
    have := hp' (Θ.symm z)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
end DworkFamily.ResidualMatchingAllRanks.DworkCurveGroupTransport
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation
open DworkFamily DworkFamily.R DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open PolarisedDeformation
namespace P
open DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

def invTransposeHom {n : ℕ} {K : Type} [Field K] : GL (Fin n) K →* GL (Fin n) K :=
  MonoidHom.mk' (fun A => ⟨A⁻¹.valᵀ, A.valᵀ, by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp⟩) (fun A B => by
    apply Units.ext
    show (A * B)⁻¹.valᵀ = A⁻¹.valᵀ * B⁻¹.valᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

def unitSmulGL {n : ℕ} {K : Type} [Field K] (c : Kˣ) (A : GL (Fin n) K) : GL (Fin n) K where
  val := (c : K) • A.val
  inv := ((c⁻¹ : Kˣ) : K) • A⁻¹.val
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul]; simp
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul]; simp

lemma unitSmulGL_mul {n : ℕ} {K : Type} [Field K] (c d : Kˣ) (A B : GL (Fin n) K) :
    unitSmulGL (c * d) (A * B) = unitSmulGL c A * unitSmulGL d B := by
  apply Units.ext
  show ((c * d : Kˣ) : K) • (A * B).val = ((c : K) • A.val) * ((d : K) • B.val)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul, Units.val_mul]

lemma eq_bot_or_eq_top_of_transpose_stable {n : ℕ} {K : Type} [Field K] (S : Set (Matrix (Fin n) (Fin n) K))
    (hI : ∀ W : Submodule K (Fin n → K), (∀ A ∈ S, ∀ v ∈ W, A *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (V : Submodule K (Fin n → K)) (hV : ∀ A ∈ S, ∀ v ∈ V, Aᵀ *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  let W : Submodule K (Fin n → K) :=
    { carrier := {x | ∀ v ∈ V, x ⬝ᵥ v = 0}
      add_mem' := fun {a b} ha hb v hv => by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => zero_dotProduct v
      smul_mem' := fun c x hx v hv => by rw [smul_dotProduct, hx v hv, smul_zero] }
  have hW : ∀ A ∈ S, ∀ x ∈ W, A *ᵥ x ∈ W := fun A hA x hx v hv => by
    have e : (A *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (Aᵀ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [e]
    exact hx _ (hV A hA v hv)
  rcases hI W hW with h | h
  · right
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hne)
    let x : Fin n → K := fun i => f (Pi.single i 1)
    have hfx : ∀ v, f v = x ⬝ᵥ v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp only [dotProduct, smul_eq_mul, x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have hx : x ∈ W := fun v hv => by
      rw [← hfx]
      exact hf hv
    rw [h] at hx
    apply hf0
    ext v
    simp [hfx, (Submodule.mem_bot K).1 hx]
  · left
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    apply dotProduct_eq_zero_iff.1 ?_ 
    intro x
    have : x ∈ W := by rw [h]; trivial
    exact (dotProduct_comm _ _).trans (this v hv)

section
variable {N n u : ℕ}

lemma inG0_conj (hP : IsDworkParameterAnyRank N n u) {h : GK} {σ : G} (ho : Over h σ) (hN : h tt ^ N = tt ^ N) {g : GK}
    (hg : ScalesParameterByRootOfUnity N n u g) : ScalesParameterByRootOfUnity N n u (h * g * h⁻¹) := by
  have hN0 : 0 < N := by have := hP.three; omega
  obtain ⟨σ', a, z, hσ', ha, hO, hz, ht⟩ := hg
  have h3 : (h tt / tt) ^ N = 1 := by rw [div_pow, hN, div_self (pow_ne_zero _ tt_ne)]
  obtain ⟨w, hw, hc⟩ := root_const hN0 h3
  have hw' : h tt = kc w * tt := by rw [← hc, div_mul_cancel₀ _ tt_ne]
  have hoi : Over h⁻¹ σ⁻¹ := fun x => by
    have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    conv_lhs => rw [← e, ← ho]
    exact closureAut_inv_apply_apply h _
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [hN0.ne'] at hw
  obtain ⟨v, hvd⟩ : ∃ v, v = σ⁻¹ w⁻¹ := ⟨_, rfl⟩
  have hσv : σ v = w⁻¹ := hvd ▸ σ.apply_symm_apply _
  have hv : h⁻¹ tt = kc v * tt := by
    apply h.injective
    rw [closureAut_apply_inv_apply, map_mul, ho, hw', hσv, ← mul_assoc, ← constant_mul₂, inv_mul_cancel₀ hw0, constant_one₂, one_mul]
  have hvN : v ^ N = 1 := by rw [hvd, ← map_pow, inv_pow, hw, inv_one, map_one]
  refine ⟨σ * σ' * σ⁻¹, a, σ (σ' v * z * v⁻¹), fun x => ?_, ha, fun x hx => ?_, ?_, ?_⟩
  · show h (g (h⁻¹ (kc x))) = _
    rw [hoi, hσ', ho]
    rfl
  · have hy : (σ⁻¹ x) ^ N = 1 := by rw [← map_pow, hx, map_one]
    show σ (σ' (σ⁻¹ x)) = _
    rw [hO _ hy, map_pow]
    have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    rw [e]
  · rw [← map_pow, mul_pow, mul_pow, inv_pow, hvN, ← map_pow, hvN, hz]
    simp
  · show h (g (h⁻¹ tt)) = _
    rw [hv, map_mul, hσ', ht, map_mul, map_mul, ho, ho, hw', map_mul, map_mul, map_inv₀ σ v, hσv, inv_inv,
      constant_mul₂, constant_mul₂]
    ring

lemma rank_le_level (hP : IsDworkParameterAnyRank N n u) : n ≤ N := by
  have hN0 : 0 < N := by have := hP.three; omega
  have : NeZero N := ⟨hN0.ne'⟩
  have h1 : (u : ZMod N) ^ n = 1 := natCast_zmod_pow_rank_eq_one hP
  let v : (ZMod N)ˣ := Units.ofPowEqOne _ n h1 hP.np.ne_zero
  have h2 : orderOf v = n := by
    rw [← orderOf_units, Units.val_ofPowEqOne, hP.ord]
  rw [← h2]
  calc orderOf v ≤ Fintype.card (ZMod N)ˣ := orderOf_le_card_univ
    _ = N.totient := ZMod.card_units_eq_totient N
    _ ≤ N := Nat.totient_le N

end

theorem polM_of_irrG (brauerNesbittIrreducibleCase_holds : C.BrauerNesbittIrreducibleCase) {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}
    (F : Fam N n u q j J) (hP : IsDworkParameterAnyRank N n u) (hq : q ≡ 1 [MOD N]) (hI : IrG F) : MatrixPolarisation F := by
  intro h σ a ho ha hO hN
  obtain ⟨lam, l1, l2, l3, l4⟩ := F.polG h σ a ho ha hO hN
  have hc : ∀ g, g ∈ DworkMonodromyDomain N n u hP → h * g * h⁻¹ ∈ DworkMonodromyDomain N n u hP := fun g hg => inG0_conj hP ho hN hg
  let R : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob g.1)
    (fun a b => F.mul _ _ a.2 b.2)
  let ρ₂ : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob (h * g.1 * h⁻¹))
    (fun a b => by
      have := F.mul _ _ (hc _ a.2) (hc _ b.2)
      rw [← this]
      congr 1
      show h * (a.1 * b.1) * h⁻¹ = _
      group)
  let ρ₁ : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => unitSmulGL (lam g.1) (invTransposeHom (R g)))
    (fun a b => by
      show unitSmulGL (lam (a.1 * b.1)) (invTransposeHom (R (a * b))) = _
      rw [l1 _ _ a.2 b.2, map_mul, map_mul, unitSmulGL_mul])
  have hAC : IsAlgClosed (kl q) := ValuationSubring.isAlgClosed_residueField _
  have hch : ringChar (kl q) = q := by
    have : CharP (kl q) q := AutomorphicRepresentationsGL.LB.char_kl
    exact ringChar.eq _ _
  have hqN : N < q := by
    have h2 := (Fact.out : q.Prime).two_le
    have hd : N ∣ q - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hq.symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h1v : ∀ x : ↥(DworkMonodromyDomain N n u hP), (ρ₁ x).val = ((lam x.1 : (kl q)ˣ) : kl q) • ((F.rhob x.1)⁻¹.val)ᵀ :=
    fun x => rfl
  obtain ⟨X, hX⟩ := brauerNesbittIrreducibleCase_holds (kl q) n _ ρ₁ ρ₂ (by rw [hch]; exact Or.inr (lt_of_le_of_lt (rank_le_level hP) hqN))
    (fun x => by
      rw [h1v, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
      exact (l4 x.1 x.2).symm)
    (fun V hV => by
      refine eq_bot_or_eq_top_of_transpose_stable {A | ∃ g, Geo g ∧ A = (F.rhob g).val} ?_ V ?_
      · intro W hW
        exact hI W (fun g hg v hv => hW _ ⟨g, hg, rfl⟩ v hv)
      · rintro _ ⟨g, hg, rfl⟩ v hv
        let x : ↥(DworkMonodromyDomain N n u hP) := ⟨g, mem_dworkMonodromyDomain_of_geometric hP hg⟩
        have hR : (F.rhob (x⁻¹).1)⁻¹ = F.rhob g := by
          have := map_inv R x
          show (R x⁻¹)⁻¹ = R x
          rw [this, inv_inv]
        have e := hV x⁻¹ v hv
        rw [h1v, hR, Matrix.smul_mulVec] at e
        have := V.smul_mem (((lam (x⁻¹).1)⁻¹ : (kl q)ˣ) : kl q) e
        rwa [smul_smul, Units.inv_mul, one_smul] at this)
  refine ⟨lam, X, l1, l2, l3, fun g hg => ?_⟩
  have := congrArg Units.val (hX ⟨g, hg⟩)
  rw [Units.val_mul, Units.val_mul, h1v] at this
  show (ρ₂ ⟨g, hg⟩).val = _ 
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

lemma irr_conj_generalLinear {n : ℕ} {K : Type} [Field K] (H : Subgroup G) (r : Rep n K) (Z : GL (Fin n) K) (hi : Irr H r) :
    Irr H (fun g => Z * r g * Z⁻¹) := by
  intro V hV
  have e1 : ∀ v, Z.val *ᵥ (Z⁻¹.val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp
  have e2 : ∀ v, Z⁻¹.val *ᵥ (Z.val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp
  have hinv : ∀ h ∈ H, ∀ v ∈ V.comap (Matrix.mulVecLin Z.val),
      (r h).val *ᵥ v ∈ V.comap (Matrix.mulVecLin Z.val) := fun h hh v hv => by
    have h2 : Z.val *ᵥ v ∈ V := hv
    have := hV h hh _ h2
    show Z.val *ᵥ ((r h).val *ᵥ v) ∈ V
    rw [Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Units.val_mul Z⁻¹ Z] at this
    simp only [inv_mul_cancel, Units.val_one, mul_one] at this
    rwa [Matrix.mulVec_mulVec]
  rcases hi _ hinv with h | h
  · left
    rw [eq_bot_iff]
    intro v hv
    have : Z⁻¹.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Z.val) := by
      show Z.val *ᵥ (Z⁻¹.val *ᵥ v) ∈ V
      rwa [e1]
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot, ← e1 v, this, Matrix.mulVec_zero]
  · right
    rw [eq_top_iff]
    intro v _
    have : Z⁻¹.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Z.val) := by rw [h]; trivial
    have h2 : Z.val *ᵥ (Z⁻¹.val *ᵥ v) ∈ V := this
    rwa [e1] at h2

lemma conj_smul_eq_conj_smul_conj {n : ℕ} {K : Type} [Field K] (Y Z B : GL (Fin n) K) (m : K) :
    Y.val * (m • B.val) * Y⁻¹.val =
      (Y * Z⁻¹).val * (m • (Z * B * Z⁻¹).val) * (Y * Z⁻¹)⁻¹.val := by
  have e : Y * Z⁻¹ * (Z * B * Z⁻¹) * (Y * Z⁻¹)⁻¹ = Y * B * Y⁻¹ := by group
  have e' := congrArg Units.val e
  simp only [Units.val_mul] at e'
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  simp only [Units.val_mul]
  rw [e']

lemma conj_scalar_eq_scalar {n : ℕ} {K : Type} [Field K] (Z B : GL (Fin n) K) (a : K) (h : B.val = a • 1) :
    (Z * B * Z⁻¹).val = a • 1 := by
  rw [Units.val_mul, Units.val_mul, h, Matrix.mul_smul, Matrix.smul_mul, mul_one, ← Units.val_mul]
  simp

lemma mul_dg_const_comm {n : ℕ} {K : Type} [Field K] (Z : GL (Fin n) K) (η : G → Kˣ) (g : G) :
    Z * TensorProductLifting.dg (fun _ => η) g = TensorProductLifting.dg (fun _ => η) g * Z := by
  apply Units.ext
  have : (TensorProductLifting.dg (fun _ : Fin n => η) g).val = (η g : K) • 1 := by
    ext i j
    simp [TensorProductLifting.dg, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Units.val_mul, Units.val_mul, this, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

lemma twist_conj_eq_conj_twist {n : ℕ} {K : Type} [Field K] (Z : GL (Fin n) K) (r : Rep n K) (η : G → Kˣ) (g : G) :
    TensorProductLifting.tw (fun g => Z * r g * Z⁻¹) η g = Z * TensorProductLifting.tw r η g * Z⁻¹ := by
  show TensorProductLifting.dg (fun _ => η) g * (Z * r g * Z⁻¹) = Z * (TensorProductLifting.dg (fun _ => η) g * r g) * Z⁻¹
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_dg_const_comm]

end P

theorem polarisedRepConstruction_holds : PolarisedRepConstruction := by
  intro L S n K _ ρ lam J cm hm hl hc hp hs
  let Γ₀ : Subgroup (FunctionFieldGaloisGroup (kp L)) := (Gal L).comap S.σ
  let f : FunctionFieldGaloisGroup (kp L) → Mat n K → Mat n K := fun h =>
    if h ∈ Γ₀ then C.inn (ρ h).val else C.out (J h).val
  have hf : ∀ a b, f (a * b) = f a ∘ f b := C.ad n K _ Γ₀ ρ lam J
    (fun a ha b hb => by
      have := cm.two _ (S.mem a) _ (S.mem b) ha hb
      rw [← map_mul] at this
      exact this)
    (fun a ha b hb => hm a b ha hb) (fun a ha b hb => hl a b ha hb)
    (fun s g hg => hc s g hg) (fun M hM => hs M (fun g hg => hM g hg)) (fun s hs g hg => hp s g hs hg)
  have h1 : (1 : FunctionFieldGaloisGroup (kp L)) ∈ Γ₀ := Γ₀.one_mem
  have hr1 : ρ 1 = 1 := by
    have := hm 1 1 h1 h1
    rw [mul_one] at this
    exact left_eq_mul.mp this
  have hf1 : f 1 = id := by
    funext M
    simp only [f, if_pos h1, hr1]
    simp [C.inn]
  have hinv : ∀ h x, f h⁻¹ (f h x) = x := fun h x => by
    have := congrFun (hf h⁻¹ h) x
    rw [inv_mul_cancel, hf1] at this
    exact this.symm
  have hinv' : ∀ h x, f h (f h⁻¹ x) = x := fun h x => by
    have := congrFun (hf h h⁻¹) x
    rw [mul_inv_cancel, hf1] at this
    exact this.symm
  let Ad : FunctionFieldGaloisGroup (kp L) →* Equiv.Perm (Mat n K) :=
    { toFun := fun h => ⟨f h, f h⁻¹, hinv h, hinv' h⟩
      map_one' := Equiv.ext (fun x => congrFun hf1 x)
      map_mul' := fun a b => Equiv.ext (fun x => congrFun (hf a b) x) }
  refine ⟨⟨ρ, lam, J, Ad, hm, hl, hc, hp, fun h hh => ?_, fun h hh => ?_⟩, rfl, rfl, rfl⟩
  · show f h = _
    exact if_pos hh
  · show f h = _
    exact if_neg hh

theorem dworkMonodromyPolarised_holds : DworkMonodromyPolarised := fun brauerNesbittIrreducibleCase_holds _ _ _ _ _ _ _ F hP hq hI => P.polM_of_irrG brauerNesbittIrreducibleCase_holds F hP hq hI

theorem reductionToRationalPolarisation_holds : ReductionToRationalPolarisation := by
  intro rat om res2 N n u p l _ _ jp jl Jp Jl Fp Fl L D c ρb hPar hpl hpN hlN hp1 hl1 hpn hp2 hG hFd hK0 hA
    hcm hc0 hDv hDl hRho hIrr hE hLoc hPl
  obtain ⟨Z, hOk, hJ⟩ := rat om N n p L ρb hPar.np hPar.n2 hpn hFd.1 hRho
  obtain ⟨Lp, τ, η, η', O⟩ := res2 N n u p l jp jl Jp Jl Fp Fl L D c (fun g => Z * ρb g * Z⁻¹) hJ hPar hpl hpN hlN
    hp1 hl1 hpn hp2 hG hFd hK0 hA hcm hc0 hDv hDl hOk (fun Q hQ => P.irr_conj_generalLinear _ _ Z (hIrr Q hQ))
    (fun Q hQ => by
      obtain ⟨e, he, h⟩ := hE Q hQ
      refine ⟨e, he, fun g hg => ?_⟩
      show (Z * ρb g * Z⁻¹) ^ e = 1
      rw [conj_pow, h g hg]
      simp)
    (fun Q hQ => by
      obtain ⟨Y, μ, h1, h2⟩ := hLoc Q hQ
      refine ⟨Y * Z⁻¹, μ, h1, fun g hg => ?_⟩
      rw [h2 g hg]
      exact P.conj_smul_eq_conj_smul_conj Y Z (ρb g) _)
    (fun Q hQ hl => by
      obtain ⟨h1, h2, h3⟩ := hPl Q hQ hl
      refine ⟨h1, h2, fun g hg => ?_⟩
      obtain ⟨⟨a, ha⟩, hb⟩ := h3 g hg
      exact ⟨⟨a, P.conj_scalar_eq_scalar Z _ a ha⟩, hb⟩)
  refine ⟨Lp, τ, η, η', { O with isoP := ?_ }⟩
  obtain ⟨X, hX⟩ := O.isoP
  refine ⟨X * Z, fun h hh => ?_⟩
  rw [hX h hh, P.twist_conj_eq_conj_twist]
  group
end DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation
end
end
