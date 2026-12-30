import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.CrystallineLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} {E₀ : Fld}

theorem val_tw (r : Rep N (Ol p)) (θ : G → (Ol p)ˣ) (g : G) : (TensorProductLifting.tw r θ g).val = (θ g : Ol p) • (r g).val := by
  ext i j
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul, Units.val_mul]

theorem tr_tw (r : Rep N (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val.trace = (θ g : Ol p) * (r g).val.trace := by
  rw [val_tw, Matrix.trace_smul, smul_eq_mul]

theorem tw_eq {H : Subgroup G} {ν : G → (Ol p)ˣ} {r r' : Rep N (Ol p)} (h : IsTw H ν r r') {g : G} (hg : g ∈ H) :
    r' g = TensorProductLifting.tw r ν g := Units.ext (by rw [h g hg, val_tw])

theorem rep_tw {H : Subgroup G} {ν : G → (Ol p)ˣ} {r : Rep N (Ol p)} (hr : IsRep H r) (hν : IsRep H (r1 ν)) :
    IsRep H (TensorProductLifting.tw r ν) := AutomorphicRepresentationsGL.rep_tw hr (TensorProductLifting.isRep_diagonalCharacters_iff.1 hν 0)

theorem rep_of {H : Subgroup G} {ν : G → (Ol p)ˣ} {r r' : Rep N (Ol p)} (hr : IsRep H r) (hν : IsRep H (r1 ν))
    (h : IsTw H ν r r') : IsRep H r' := by
  have t := rep_tw hr hν
  refine ⟨fun a ha b hb => ?_, t.2.congr fun g hg => ?_⟩
  · rw [tw_eq h ha, tw_eq h hb, tw_eq h (H.mul_mem ha hb)]
    exact t.1 a ha b hb
  · simp only [AutomorphyLiftingStatement.gen]
    rw [tw_eq h hg]

theorem irr_of {H : Subgroup G} {ν : G → (Ol p)ˣ} {r r' : Rep N (Ol p)} (hI : Irr H (red r)) (h : IsTw H ν r r') :
    Irr H (red r') := fun V hV => hI V fun g hg v hv => by
  have e : (red r' g).val = IsLocalRing.residue (Ol p) (ν g : Ol p) • (red r g).val := by
    ext i j
    simp [red, h g hg]
  have t := hV g hg v hv
  rw [e, Matrix.smul_mulVec] at t
  have u : IsLocalRing.residue (Ol p) (ν g : Ol p) ≠ 0 := ((ν g).isUnit.map (IsLocalRing.residue (Ol p))).ne_zero
  have t' := V.smul_mem (IsLocalRing.residue (Ol p) (ν g : Ol p))⁻¹ t
  rwa [smul_smul, inv_mul_cancel₀ u, one_smul] at t'

def InverseFrobeniusElements (E₀ : Fld) (R₀ : Set (Pl k)) : Set G :=
  {g | ∃ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u) (φ : G), (u ∉ R₀ ∧ UnitarySimilitudeShimura.SplitE E₀ u) ∧ IsFrob k v.P φ ∧ g = φ⁻¹}

theorem inverseFrobeniusElements_subset_gal {R₀ : Set (Pl k)} : InverseFrobeniusElements E₀ R₀ ⊆ Gal k := by
  rintro _ ⟨u, v, φ, -, h, rfl⟩
  exact inv_mem h.1

def TrAt (E₀ : Fld) (R₀ : Set (Pl k)) (N : ℕ) (lam : Pl k → Multiset ℂ) (t : G → Ol p) : Prop :=
  ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u) (φ : G), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → IsFrob k v.P φ →
    ι (t φ⁻¹ : Ol p) = ev u N 1 (lam u)

variable {ι}
theorem tr_at (hN : 0 < N) {S₁ : Finset (Pl k)} {R₀ : Set (Pl k)} (hR : (S₁ : Set (Pl k)) ⊆ R₀)
    {lam : Pl k → Multiset ℂ} {c : Ix N S₁ → Ol p} {ρ : Rep N (Ol p)} (hc : IsEv ι lam c)
    (hF : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P ρ (NormalizedHeckePolynomial N u (lam u))) :
    TrAt ι E₀ R₀ N lam fun g => (ρ g).val.trace := fun u v φ hu hs hφ => by
  let x : Ix N S₁ := (⟨u, fun h => hu (hR h), AttachedGaloisRepresentation.split_ne hs⟩, ⟨1, by omega⟩)
  have t := CrystallineDefiniteCongruences.tr_ev ι hN (hc x).1 ((hF u v hu hs).2 φ hφ)
  rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr] at t
  exact t

theorem ev_bind {σ τ : Type} (c : τ → Ol p) (f : σ → Ol p) (F : σ → τ) (Q : MvPolynomial σ (Ol p)) :
    MvPolynomial.eval c (MvPolynomial.bind₁ (fun g => MvPolynomial.C (f g) * MvPolynomial.X (F g)) Q) =
      MvPolynomial.eval (fun g => f g * c (F g)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp [a, b]
  | mul_X p i a => simp [a]

theorem cong (hN : 0 < N) {S₁ : Finset (Pl k)} {R₀ : Set (Pl k)} (hR : (S₁ : Set (Pl k)) ⊆ R₀) (f : G → Ol p)
    {lam₁ : Pl k → Multiset ℂ} {a : Ix N S₁ → Ol p} {t₁ : G → Ol p} (hE : IsEv ι lam₁ a) (h₁ : TrAt ι E₀ R₀ N lam₁ t₁)
    {J : Type} {lam' : J → Pl k → Multiset ℂ} {b : J → Ix N S₁ → Ol p} {t' : J → G → Ol p}
    (hj : ∀ j, IsEv ι (lam' j) (b j) ∧ TrAt ι E₀ R₀ N (lam' j) (t' j)) {m : ℕ}
    (hq : ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q)
    (Q : MvPolynomial (InverseFrobeniusElements (k := k) E₀ R₀) (Ol p))
    (hQ : ∀ j, MvPolynomial.eval (fun g : InverseFrobeniusElements (k := k) E₀ R₀ => f g * t' j g) Q = 0) :
    (p : Ol p) ^ m ∣ MvPolynomial.eval (fun g : InverseFrobeniusElements (k := k) E₀ R₀ => f g * t₁ g) Q := by
  have key : ∀ g : InverseFrobeniusElements (k := k) E₀ R₀, ∃ x : Ix N S₁, ∀ (lam : Pl k → Multiset ℂ) (c : Ix N S₁ → Ol p) (t : G → Ol p),
      IsEv ι lam c → TrAt ι E₀ R₀ N lam t → t g = c x := by
    rintro ⟨_, u, v, φ, ⟨h1, h2⟩, h3, rfl⟩
    let x : Ix N S₁ := (⟨u, fun h => h1 (hR h), AttachedGaloisRepresentation.split_ne h2⟩, ⟨1, by omega⟩)
    refine ⟨x, fun lam c t hc ht => Subtype.ext (ι.injective ?_)⟩
    rw [(hc x).2]
    exact ht u v φ h1 h2 h3
  choose F hF using key
  have e : ∀ (lam : Pl k → Multiset ℂ) (c : Ix N S₁ → Ol p) (t : G → Ol p), IsEv ι lam c → TrAt ι E₀ R₀ N lam t →
      MvPolynomial.eval (fun g : InverseFrobeniusElements (k := k) E₀ R₀ => f g * t g) Q =
        MvPolynomial.eval c (MvPolynomial.bind₁ (fun g : InverseFrobeniusElements (k := k) E₀ R₀ => MvPolynomial.C (f g) * MvPolynomial.X (F g)) Q) :=
    fun lam c t u v => by
    rw [ev_bind]
    exact congrArg (fun x => MvPolynomial.eval x Q) (funext fun g => by rw [hF g lam c t u v])
  rw [e lam₁ a t₁ hE h₁]
  exact hq _ fun j => by rw [← e (lam' j) (b j) (t' j) (hj j).1 (hj j).2]; exact hQ j

theorem lim1 (hC1 : CrystallineLimitOfResiduallyIrreducible) (hB : UnitarySimilitudeShimura.Base k E₀) {b : ℕ} (hN : 0 < N) (S₁ : Finset (Pl k)) {R₀ : Set (Pl k)} (fR : R₀.Finite)
    (hR : (S₁ : Set (Pl k)) ⊆ R₀) {lam₁ : Pl k → Multiset ℂ} {a : Ix N S₁ → Ol p} (hE : IsEv ι lam₁ a) {r r' : Rep N (Ol p)}
    {ν : G → (Ol p)ˣ} (hr : IsRep (Gal k) r) (hν : IsRep (Gal k) (r1 ν)) (ht : IsTw (Gal k) ν r r') (hI : Irr (Gal k) (red r))
    (hf : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N u (lam₁ u)))
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hm : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (lam' : J → Pl k → Multiset ℂ) (c : J → Ix N S₁ → Ol p) (ρ : J → Rep N (Ol p)),
      (∀ j, IsEv ι (lam' j) (c j) ∧ IsRep (Gal k) (ρ j) ∧
        (Irr (Gal k) (red (TensorProductLifting.tw (ρ j) ν)) → TameTaylorWilesSystems.Box N b k v.P (TensorProductLifting.tw (ρ j) ν)) ∧
        ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (ρ j) (NormalizedHeckePolynomial N u (lam' j u))) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (c j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q) :
    TameTaylorWilesSystems.Box N b k v.P r' := by
  refine hC1 p N b k v.P r' v.max ((UnitarySimilitudeShimura.Cg.nat_over v _).1 hw) hN (rep_of hr hν ht) (irr_of hI ht) fun m => ?_
  obtain ⟨J, fJ, lam', c, ρ, h1, h2⟩ := hm m
  refine ⟨J, fJ, fun j => TensorProductLifting.tw (ρ j) ν, InverseFrobeniusElements E₀ R₀, inverseFrobeniusElements_subset_gal, HeckePolynomialLimits.dens hB fR, fun j => ⟨rep_tw (h1 j).2.1 hν, (h1 j).2.2.1⟩,
    fun Q hQ => ?_⟩
  have t := cong (ι := ι) hN hR (fun g => (ν g : Ol p)) hE (tr_at hN hR hE hf)
    (t' := fun j g => (ρ j g).val.trace) (fun j => ⟨(h1 j).1, tr_at hN hR (h1 j).1 (h1 j).2.2.2⟩) h2 Q
    (fun j => by simpa only [tr_tw] using hQ j)
  have e : (fun g : InverseFrobeniusElements (k := k) E₀ R₀ => (r' g).val.trace) = fun g : InverseFrobeniusElements (k := k) E₀ R₀ => (ν g : Ol p) * (r g).val.trace :=
    funext fun g => by rw [tw_eq ht (inverseFrobeniusElements_subset_gal g.2), tr_tw]
  rw [e]
  exact t

theorem lim2 (hC2 : CrystallineLimitWithCharacter) (hB : UnitarySimilitudeShimura.Base k E₀) {b : ℕ} (h2 : 2 ≤ N) (S₂ : Finset (Pl k)) {R₀ : Set (Pl k)} (fR : R₀.Finite)
    (hR : (S₂ : Set (Pl k)) ⊆ R₀) {lam₂ : Pl k → Multiset ℂ} {a : Ix (N + 1) S₂ → Ol p} (hE : IsEv ι lam₂ a) {r : Rep N (Ol p)}
    {c : Rep 1 (Ol p)} (hr : IsRep (Gal k) r) (hc : IsRep (Gal k) c) (hI : Irr (Gal k) (red r))
    (hT : TrAt ι E₀ R₀ (N + 1) lam₂ fun g => (r g).val.trace + (c g).val.trace)
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hm : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (lam' : J → Pl k → Multiset ℂ) (d : J → Ix (N + 1) S₂ → Ol p)
      (ρ : J → Rep (N + 1) (Ol p)), (∀ j, IsEv ι (lam' j) (d j) ∧ IsRep (Gal k) (ρ j) ∧ TameTaylorWilesSystems.Box (N + 1) b k v.P (ρ j) ∧
        ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (ρ j) (NormalizedHeckePolynomial (N + 1) u (lam' j u))) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (d j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q) :
    TameTaylorWilesSystems.Box N b k v.P r := by
  refine hC2 p N b k v.P r c v.max ((UnitarySimilitudeShimura.Cg.nat_over v _).1 hw) h2 hr hc hI fun m => ?_
  obtain ⟨J, fJ, lam', d, ρ, h1, h3⟩ := hm m
  refine ⟨J, fJ, ρ, InverseFrobeniusElements E₀ R₀, inverseFrobeniusElements_subset_gal, HeckePolynomialLimits.dens hB fR, fun j => ⟨(h1 j).2.1, (h1 j).2.2.1⟩, fun Q hQ => ?_⟩
  have t := cong (ι := ι) (Nat.succ_pos N) hR (fun _ => 1) hE hT
    (t' := fun j g => (ρ j g).val.trace) (fun j => ⟨(h1 j).1, tr_at (Nat.succ_pos N) hR (h1 j).1 (h1 j).2.2.2⟩) h3 Q
    (fun j => by simpa only [one_mul] using hQ j)
  simpa only [one_mul] using t

theorem esymm_one (t : Multiset ℂ) : t.esymm 1 = t.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]

theorem heckeEigenvalue_twisted_sum {n : ℕ} (u : Pl k) (s : Multiset ℂ) (m x : ℂ) :
    ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ) * m⁻¹) * ev u (n + 1) 1 s + (SymplecticTransfer.qv u : ℂ) ^ (((n + 1 : ℕ) : ℂ) / 2) * (x * (m ^ (n + 1))⁻¹) =
      ev u (n + 1 + 1) 1 (s.map (· * (m ^ 1)⁻¹) + {x * (m ^ (n + 1))⁻¹}) := by
  have hq : (SymplecticTransfer.qv u : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ u).ne'
  have e : (SymplecticTransfer.qv u : ℂ) ^ (((n + 1 : ℕ) : ℂ) / 2) = (SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ ((n : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hq]
    congr 1
    push_cast
    ring
  simp only [ev, esymm_one, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_map_mul_right, Multiset.map_id',
    show 1 * (n + 1 - 1) = n by omega, show 1 * (n + 1 + 1 - 1) = n + 1 by omega, pow_one]
  rw [e]
  ring
end Crystallinity.CrystallineTwistLimits
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineTwistLimits
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {E₀ : Fld}

theorem tr_r1 (ν : G → (Ol p)ˣ) (g : G) : (r1 ν g).val.trace = (ν g : Ol p) := by
  simp [TensorProductLifting.dg, Matrix.trace]

theorem nu_val {S : Set (Pl k)} {ν : G → (Ol p)ˣ} {z : Pl k → ℂ} (hν : AtS ι E₀ S (fun x => {z x}) (r1 ν)) {x : Pl k}
    (v : UnitarySimilitudeShimura.Over k x) (hx : x ∉ S) (hs : UnitarySimilitudeShimura.SplitE E₀ x) {φ : G} (hφ : IsFrob k v.P φ) :
    ι ((ν φ⁻¹ : Ol p) : Ql p) = z x := by
  have f := hν.2.2 x v hx hs
  rw [hp1] at f
  have t := tr1 f hφ
  rwa [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, tr_r1] at t

theorem box_j (I : SpectralInputs) (hU : Up) (hF : FsK) (hG : CrystallineOfSupercuspidalPlace) (hC2 : CrystallineLimitWithCharacter) (hB : UnitarySimilitudeShimura.Base k E₀) (hB2 : IsLargeCMField k (n + 1 + 1))
    (hsp : ∀ w ∈ ovP k p, cP w ≠ w) (ev' : Even (n + 1)) (n1 : 0 < n) {L l3 : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L) (D3 : DefiniteUnitaryForms₂ l3)
    (l30 : l3.a = 0) {l' : AlgebraicWeight₂ (A0 k n)} {μ χ : Hecke k} {R : Finset (Pl k)} {u : Pl k}
    (he : ∀ Pi : Cusp k (Fin (n + 1)), Coh l'.a Pi → SphIn Pi → (Pi.loc u).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
      ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (Pi.loc w).Sph → (χ.cusp.loc w).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (Pi.loc w)) (AutomorphicTensorProduct.sat (χ.cusp.loc w)))
    (i₀ : AutomorphicRepresentationsGL.CP k) (hLi : ∀ i, i ≠ i₀ → wt L i = 0) {S₁ : Finset (Pl k)} (hi : ∀ x, IsPlaceOfEmbedding ι i₀ x → x ∈ S₁)
    {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) (w₀S : w₀ ∈ S₁) (hR : UnrOff μ R) (uS : u ∉ S₁) (hu : cP u ≠ u)
    {S : Set (Pl k)} (fS : S.Finite) {ν : G → (Ol p)ˣ}
    (hν : AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν))
    {c : Rep 1 (Ol p)} (hc : IsRep (Gal k) c)
    (fc : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((tw μ χ (n + 1)).loc w) →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C ((tw μ χ (n + 1)).loc w (SymplecticTransfer.unif w) : ℂ)))
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (wS : w ∉ S₁) (cwS : cP w ∉ S₁) (wR : w ∉ R)
    (cwR : cP w ∉ R) (wu : w ≠ u) (wcu : w ≠ cP u) (χw : (χ.cusp.loc w).Sph) (χcw : (χ.cusp.loc (cP w)).Sph)
    {Pi : Cusp k (Fin (n + 1))} (hPi : Coh l'.a Pi) (sPi : SphIn Pi) (ns : ∀ x ∉ S₁, cP x ≠ x → (Pi.loc x).Sph)
    (cd : ∀ x ∉ S₁, cP x ≠ x → (AutomorphicTensorProduct.sat (Pi.loc x)).card = n + 1) {rj : Rep (n + 1) (Ol p)}
    (hrj : AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (Pi.loc x)) rj)
    (clS : ∀ x ∈ S₁, cP x ∈ S₁) (hI : Irr (Gal k) (red (TensorProductLifting.tw rj ν))) : TameTaylorWilesSystems.Box (n + 1) (n + 1) k v.P (TensorProductLifting.tw rj ν) := by
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hB2.1.1
  have c0 := hsp w₀ h0
  have hcw : cP w ≠ w := split_ne hspw
  obtain ⟨Y, y1, y2, y3⟩ := he Pi hPi sPi (ns u uS hu)
  set B : Set (Pl k) := ↑S₁ ∪ ↑R ∪ {u} ∪ {x | ¬ (χ.cusp.loc x).Sph} with hBd
  have fB : B.Finite := ((S₁.finite_toSet.union R.finite_toSet).union (Set.finite_singleton u)).union
    (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ.cusp))
  have fA := fB.union (fB.image (conjPlace k))
  let S₂ : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ S₂ ↔ x ∈ B ∪ conjPlace k '' B := fun x => by simp only [S₂, Set.Finite.mem_toFinset]
  have mem : ∀ {x}, x ∉ S₂ → x ∉ S₁ ∧ x ∉ R ∧ cP x ∉ R ∧ x ≠ u ∧ x ≠ cP u ∧ (χ.cusp.loc x).Sph := fun {x} h => by
    have a : x ∉ B := fun q => h ((mS x).2 (.inl q))
    have b : cP x ∉ B := fun q => h ((mS x).2 (.inr ⟨_, q, cc x⟩))
    simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at a b
    refine ⟨a.1.1.1, a.1.1.2, b.1.1.2, a.1.2, fun e => b.1.2 (by rw [e, cc]), a.2⟩
  have sym : ∀ x ∈ S₂, cP x ∈ S₂ := fun x q₀ => by
    rcases (mS x).1 q₀ with q | ⟨y, q, rfl⟩
    · exact (mS _).2 (.inr ⟨x, q, rfl⟩)
    · refine (mS _).2 (.inl ?_)
      rw [show cP (conjPlace k y) = y from cc y]
      exact q
  have sub1 : ∀ x ∈ S₁, x ∈ S₂ := fun x q => (mS x).2 (.inl (.inl (.inl (.inl q))))
  have wA : w ∉ S₂ := fun q => by
    rcases (mS w).1 q with q | ⟨y, q, e⟩
    · simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_coe] at q
      rcases q with ((q | q) | q) | q
      · exact wS q
      · exact wR q
      · exact wu q
      · exact q χw
    · obtain rfl : y = cP w := by rw [← e]; exact (cc y).symm
      simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_coe] at q
      rcases q with ((q | q) | q) | q
      · exact cwS q
      · exact cwR q
      · exact wcu (by rw [← q, cc])
      · exact q χcw
  have off := box_rep (l' := l') (A := S₂) DL y3 fun x hx hs => by
    have h := mem (show x ∉ S₂ by simpa using hx)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ns x h.1 hs, h.2.2.2.2.2⟩
  have cond : ∀ i, (wt L i = 0 ∧ wt l3 i = 0) ∨ ∀ x, IsPlaceOfEmbedding ι i x → x ∈ S₂ := fun i => by
    by_cases h : i = i₀
    · subst h
      exact .inr fun x hx => sub1 x (hi x hx)
    · refine .inl ⟨hLi i h, ?_⟩
      show l3.a _ = 0
      rw [l30]
      rfl
  obtain ⟨a, ha, hm⟩ := hF k p ι (n + 1) L l3 DL D3 Y S₂ _ w₀ unr hsp h0 (sub1 _ w₀S) sym cond y1 y2 off
  let R₀ : Set (Pl k) := ↑S₂ ∪ S ∪ ovP k p
  have fR : R₀.Finite := (S₂.finite_toSet.union fS).union finite_placesOver₄
  have out : ∀ {x}, x ∉ R₀ → x ∉ S₂ ∧ x ∉ S ∧ x ∉ ovP k p := fun {x} h => by
    simp only [R₀, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  refine lim2 hC2 hB (show 2 ≤ n + 1 by omega) S₂ fR (fun x hx => .inl (.inl hx)) ha (rep_tw hrj.1 hν.1) hc hI ?_ v hw fun m => ?_
  · intro x v' φ hx hs hφ
    obtain ⟨o1, o2, o3⟩ := out hx
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem o1
    have xs := split_ne hs
    have sp := ns x m1 xs
    have t1 := CrystallineDefiniteCongruences.tr_ev ι (Nat.succ_pos n) (cd x m1 xs) ((hrj.2.2 x v' (fun q => q.elim o3 (· sp)) hs).2 φ hφ)
    rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr] at t1
    have t2 := nu_val hν v' o2 hs hφ
    have t3 := tr1 (fc x v' o3 (tw_unr (hR x m2) ((sph_iff _ _).1 m6))) hφ
    rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, tw_unif] at t3
    beta_reduce
    rw [cmb_eq_map_add_singleton μ χ x _ (satake_character_eq_singleton m6), ← heckeEigenvalue_twisted_sum, ← t1, ← t2, ← t3, tr_tw]
    show ι (((ν φ⁻¹ : Ol p) : Ql p) * (((rj φ⁻¹).val.trace : Ol p) : Ql p) + (((c φ⁻¹).val.trace : Ol p) : Ql p)) = _
    rw [map_add, map_mul]
  · obtain ⟨J, fJ, Y3, lam3, b3, h1, h2⟩ := hm m
    have : ∀ j, ∃ ρ : Rep (n + 1 + 1) (Ol p), IsRep (Gal k) ρ ∧ TameTaylorWilesSystems.Box (n + 1 + 1) (n + 1) k v.P ρ ∧
        ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P ρ (NormalizedHeckePolynomial (n + 1 + 1) x (lam3 j x)) := fun j => by
      obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, e⟩ := h1 j
      obtain ⟨Pj, hc', hs, hl⟩ := (hU k (n + 1) hB2 l3 D3 (Y3 j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
      rw [l30] at hc'
      have sc : AutomorphicRepresentationsGL.SC (Pj.loc w₀) := AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV k w₀) s₀ (uniq I D3 i1 c0 a₀ (hl w₀ c0))
      obtain ⟨ρ, h3, h4⟩ := hG k p ι E₀ (n + 1) Pj w₀ hB unr ev' (Nat.succ_pos n) hc' hs c0 sc
      have sat : ∀ x, x ∉ (S₂ : Set (Pl k)) → cP x ≠ x → (Pj.loc x).Sph ∧ AutomorphicTensorProduct.sat (Pj.loc x) = lam3 j x := fun x hx hc'' => by
        obtain ⟨ρ', a', b', e'⟩ := o x hx hc''
        obtain ⟨s', e''⟩ := sat_eq I a'.1 (uniq I D3 i1 hc'' a' (hl x hc'')) b'
        exact ⟨s', e''.trans e'⟩
      refine ⟨ρ, h3.1, CrystallineDefiniteCongruences.box_of (h4 w v hw hspw (sat w (fun q => wA (Finset.mem_coe.1 q)) hcw).1), fun x v' hx hsx => ?_⟩
      obtain ⟨o1, o2, o3⟩ := out hx
      obtain ⟨t1, t2⟩ := sat x (fun q => o1 (Finset.mem_coe.1 q)) (split_ne hsx)
      rw [← t2]
      exact h3.2.2 x v' (fun q => q.elim o3 fun y => y t1) hsx
    choose ρ q1 q2 q3 using this
    exact ⟨J, fJ, lam3, b3, ρ, fun j => ⟨(h1 j).2.2.2.2, q1 j, q2 j, q3 j⟩, h2⟩
end Crystallinity.CrystallineTwistLimits
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld}

theorem cusp_inj {a b : Hecke k} (h : a.cusp = b.cusp) : a = b := by
  have e : AutomorphicRepresentationsGL.chV a = AutomorphicRepresentationsGL.chV b := congrArg Subtype.val h
  have m : (fun g => (a.χ (AutomorphicRepresentationsGL.adelicDet g) : ℂ)) ∈ AutomorphicRepresentationsGL.chV b := e ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 m
  have v : ∀ x, c * (b.χ x : ℂ) = a.χ x := fun x => by
    have := congrFun hc (AutomorphicRepresentationsGL.scA x)
    simpa only [Pi.smul_apply, smul_eq_mul, AutomorphicRepresentationsGL.adelicDet_adelicScalar_fin_one] using this
  have c1 : c = 1 := by simpa using v 1
  exact AutomorphicRepresentationsGL.Hecke.ext' fun x => by rw [← v x, c1, one_mul]

theorem mul_pow_ne_of_prime_order {χ κ : Hecke k} {q : ℕ} (hq : q.Prime) (hκ : ∀ x, κ.χ x ^ q = 1) (h1 : ∃ x, κ.χ x ≠ 1) {i j : ℕ} (hij : i < j)
    (hj : j < q) : χ.mul (κ.pow i) ≠ χ.mul (κ.pow j) := fun e => by
  obtain ⟨x, hx⟩ := h1
  have t : χ.χ x * κ.χ x ^ (i : ℤ) = χ.χ x * κ.χ x ^ (j : ℤ) := congrArg (fun c : Hecke k => c.χ x) e
  simp only [zpow_natCast] at t
  have t' : κ.χ x ^ i = κ.χ x ^ j := mul_left_cancel t
  have d : κ.χ x ^ (j - i) = 1 := by
    have : κ.χ x ^ j = κ.χ x ^ i * κ.χ x ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [← t'] at this
    exact mul_left_cancel (a := κ.χ x ^ i) (by rw [mul_one]; exact this.symm)
  have g := (pow_gcd_eq_one).2 ⟨d, hκ x⟩
  have c : Nat.gcd (j - i) q = 1 := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2
    fun h => by have := Nat.le_of_dvd (by omega) h; omega))
  rw [c, pow_one] at g
  exact hx g

theorem root_res {a b : Ol p} {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) (hb : IsUnit b)
    (hr : IsLocalRing.residue (Ol p) a = IsLocalRing.residue (Ol p) b) (h : a ^ q = b ^ q) : a = b := by
  by_contra ne
  have e := Commute.geom_sum₂_mul (Commute.all a b) q
  rw [h, sub_self] at e
  have s : ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) = 0 :=
    (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 ne)
  have s' := congrArg (IsLocalRing.residue (Ol p)) s
  simp only [map_sum, map_mul, map_pow, hr, map_zero] at s'
  set ρ := IsLocalRing.residue (Ol p) b
  have hρ : ρ ≠ 0 := (hb.map (IsLocalRing.residue (Ol p))).ne_zero
  have s2 : ∑ i ∈ Finset.range q, ρ ^ i * ρ ^ (q - 1 - i) = (q : kl p) * ρ ^ (q - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => ρ ^ (q - 1)) fun i hi => by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega]
    simp
  rw [s2] at s'
  have q0 : (q : kl p) = 0 := (mul_eq_zero.1 s').resolve_right (pow_ne_zero _ hρ)
  have := AutomorphicRepresentationsGL.LB.char_kl (l := p)
  have dv : p ∣ q := (CharP.cast_eq_zero_iff (kl p) p q).1 q0
  exact hqp ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 dv).symm

theorem tr_unit {A : Type} [CommRing A] (c : GL (Fin 1) A) : IsUnit c.val.trace := by
  have := (Matrix.GeneralLinearGroup.det c).isUnit
  simpa [Matrix.trace_fin_one, Matrix.det_fin_one] using this

theorem res_tr1 (c : Rep 1 (Ol p)) (g : G) :
    (red c g).val.trace = IsLocalRing.residue (Ol p) (c g).val.trace := by
  simp [red, Matrix.trace_fin_one]

theorem loc_q {κ : Hecke k} {q : ℕ} (hκ : ∀ x, κ.χ x ^ q = 1) (x : Pl k) (u : (Fv k x)ˣ) : κ.loc x u ^ q = 1 := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_eq, MonoidHom.comp_apply, hκ]

theorem res_sep (I : SpectralInputs) (hb : UnitarySimilitudeShimura.Base k E₀) {χ κ μ : Hecke k} {q : ℕ} (hq : q.Prime) (hqp : p < q) (hκ : ∀ x, κ.χ x ^ q = 1)
    (h1 : ∃ x, κ.χ x ≠ 1) {R : Finset (Pl k)} (hR : UnrOff μ R) {a : (k →+* ℂ) → Fin 1 → ℤ}
    (hcj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) {i j m : ℕ} (hij : i < j) (hj : j < q)
    (ci : Coh a (χ.mul (κ.pow i)).cusp) (cj : Coh a (χ.mul (κ.pow j)).cusp) {c c' : Rep 1 (Ol p)} (hc : IsRep (Gal k) c) (hc' : IsRep (Gal k) c')
    (f : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((tw μ (χ.mul (κ.pow i)) m).loc w) →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C ((tw μ (χ.mul (κ.pow i)) m).loc w (SymplecticTransfer.unif w) : ℂ)))
    (f' : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((tw μ (χ.mul (κ.pow j)) m).loc w) →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c' (X - C ((tw μ (χ.mul (κ.pow j)) m).loc w (SymplecticTransfer.unif w) : ℂ))) :
    ∃ g ∈ Gal k, red c g ≠ red c' g := by
  by_contra H
  push Not at H
  have fn := fun (ψ : Hecke k) => (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ψ.cusp))
  set χi := χ.mul (κ.pow i) with hχi
  set χj := χ.mul (κ.pow j) with hχj
  let F : Set (Pl k) := ovP k p ∪ ↑R ∪ {x | ¬ (χi.cusp.loc x).Sph} ∪ {x | ¬ (χj.cusp.loc x).Sph}
  have fF : F.Finite := ((finite_placesOver₄.union R.finite_toSet).union (fn _)).union (fn _)
  have out : ∀ {x}, x ∉ F → x ∉ ovP k p ∧ x ∉ R ∧ (χi.cusp.loc x).Sph ∧ (χj.cusp.loc x).Sph := fun {x} h => by
    simp only [F, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have ne : χi.cusp ≠ χj.cusp := fun e => mul_pow_ne_of_prime_order hq hκ h1 hij hj (cusp_inj e)
  refine ne_split (ι := ι) (m := m) (μ := μ) I hb hcj ci cj ne hc hc' fF (fun w v hw => ?_) (fun w v hw => ?_) (fun w hw => (out hw).2.2) ?_
  · obtain ⟨o1, o2, o3, o4⟩ := out hw
    exact f w v o1 (tw_unr (hR w o2) ((sph_iff _ _).1 o3))
  · obtain ⟨o1, o2, o3, o4⟩ := out hw
    exact f' w v o1 (tw_unr (hR w o2) ((sph_iff _ _).1 o4))
  refine fF.eventually_cofinite_notMem.mono fun x hx hs => ?_
  obtain ⟨o1, o2, o3, o4⟩ := out hx
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k x
  let v : UnitarySimilitudeShimura.Over k x := ⟨P, hP, e.symm⟩
  haveI := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  have t1 := tr1 (f x v o1 (tw_unr (hR x o2) ((sph_iff _ _).1 o3))) hφ
  have t2 := tr1 (f' x v o1 (tw_unr (hR x o2) ((sph_iff _ _).1 o4))) hφ
  rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, tw_unif] at t1 t2
  have hres := congrArg (fun M : GL (Fin 1) (kl p) => M.val.trace) (H φ⁻¹ (inv_mem hφ.1))
  simp only [res_tr1] at hres
  have Kq := loc_q hκ x (SymplecticTransfer.unif x)
  have qv : ∀ y : (Fv k x)ˣ, True := fun _ => trivial
  have Ei : ((χi.loc x (SymplecticTransfer.unif x) : ℂˣ) : ℂ) = (χ.loc x (SymplecticTransfer.unif x) : ℂˣ) * ((κ.loc x (SymplecticTransfer.unif x) : ℂˣ) : ℂ) ^ i := by
    rw [hχi, LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc]; simp
  have Ej : ((χj.loc x (SymplecticTransfer.unif x) : ℂˣ) : ℂ) = (χ.loc x (SymplecticTransfer.unif x) : ℂˣ) * ((κ.loc x (SymplecticTransfer.unif x) : ℂˣ) : ℂ) ^ j := by
    rw [hχj, LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc]; simp
  have Kq' : ((κ.loc x (SymplecticTransfer.unif x) : ℂˣ) : ℂ) ^ q = 1 := by rw [← Units.val_pow_eq_pow_val, Kq, Units.val_one]
  have pw : ∀ t : ℕ, (((κ.loc x (SymplecticTransfer.unif x) : ℂˣ) : ℂ) ^ t) ^ q = 1 := fun t => by rw [← pow_mul, mul_comm, pow_mul, Kq', one_pow]
  have eq : ((c φ⁻¹).val.trace : Ol p) = (c' φ⁻¹).val.trace := by
    refine root_res hq hqp.ne' (tr_unit _) hres (Subtype.ext (ι.injective ?_))
    push_cast
    rw [map_pow, map_pow, t1, t2, Ei, Ej, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, pw, pw]
  have hq0 : (SymplecticTransfer.qv x : ℂ) ^ ((m : ℂ) / 2) ≠ 0 := by
    have : (SymplecticTransfer.qv x : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x).ne'
    simp [Complex.cpow_eq_zero_iff, this]
  rw [eq] at t1
  exact mul_left_cancel₀ hq0 (t1.symm.trans t2)
end Crystallinity.TowerInductionStep
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {N : ℕ}

theorem exists_isPlaceOfEmbedding (ι : Ql p ≃+* ℂ) (i : AutomorphicRepresentationsGL.CP k) : ∃ w, IsPlaceOfEmbedding ι i w :=
  ⟨DefiniteUnitaryGroup.placeOfEmbedding₄ (ι.symm.toRingHom.comp (AutomorphicRepresentationsGL.coE i)), fun _ => DefiniteUnitaryGroup.mem_embeddingIdeal_iff⟩

theorem isChar_pow₃ {H : Subgroup G} {ν : G → (Ol p)ˣ} (h : TensorProductLifting.IsCh H ν) (m : ℕ) : TensorProductLifting.IsCh H (ν ^ m) := by
  induction m with
  | zero =>
    refine ⟨fun _ _ _ _ => by simp, ?_⟩
    simpa using continuousOn_const
  | succ m ih =>
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · show ν (a * b) ^ (m + 1) = ν a ^ (m + 1) * ν b ^ (m + 1)
      rw [h.1 a ha b hb, mul_pow]
    · have := ih.2.mul h.2
      refine this.congr fun g _ => ?_
      simp [pow_succ]

theorem rep_pow {H : Subgroup G} {ν : G → (Ol p)ˣ} (h : IsRep H (r1 ν)) (m : ℕ) : IsRep H (r1 (ν ^ m)) :=
  TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => isChar_pow₃ (TensorProductLifting.isRep_diagonalCharacters_iff.1 h 0) m

theorem tw_isTw (r : Rep N (Ol p)) (H : Subgroup G) (θ : G → (Ol p)ˣ) : IsTw H θ r (TensorProductLifting.tw r θ) := fun g _ => val_tw r θ g

theorem semi_tw {H : Subgroup G} {r r' : Rep N (Ol p)} {θ : G → (Ol p)ˣ} (e : IsTw H θ r r') (h : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r)) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r') := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (fun g hg => ⟨((θ g : Ol p) : Ql p), fun z => (θ g).ne_zero (Subtype.ext z), by
  rw [← AutomorphicRepresentationsGL.gen_tw]
  simp only [AutomorphyLiftingStatement.gen]
  rw [tw_eq e hg]⟩) h

theorem tw_one (r : Rep N (Ol p)) (ν : G → (Ol p)ˣ) : TensorProductLifting.tw r (ν ^ 0) = r := funext fun g => Units.ext (by
  rw [val_tw]; simp)

theorem tw_tw (r : Rep N (Ol p)) (ν : G → (Ol p)ˣ) (m : ℕ) (H : Subgroup G) :
    IsTw H (ν ^ m) (TensorProductLifting.tw r ν) (TensorProductLifting.tw r (ν ^ (m + 1))) := fun g _ => by
  rw [val_tw, val_tw, smul_smul, pow_succ]
  rfl

theorem trace_directSum_add (r : Rep N (Ol p)) (c : Rep 1 (Ol p)) (g : G) : (directSumWithCharacter r c g).val.trace = (r g).val.trace + (c g).val.trace := by
  show (HeckePolynomialLimits.blk _ _).trace = _
  simp [Matrix.trace, Fin.sum_univ_castSucc]

theorem blk_smul {A : Type} [CommRing A] (a : A) (M : Matrix (Fin N) (Fin N) A) (U : Matrix (Fin 1) (Fin 1) A) :
    HeckePolynomialLimits.blk (a • M) (a • U) = a • HeckePolynomialLimits.blk M U := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem isTw_dsum_tw_pow (r : Rep N (Ol p)) (c : Rep 1 (Ol p)) (ν : G → (Ol p)ˣ) (m : ℕ) (H : Subgroup G) :
    IsTw H (ν ^ m) (directSumWithCharacter (TensorProductLifting.tw r ν) c) (directSumWithCharacter (TensorProductLifting.tw r (ν ^ (m + 1))) (TensorProductLifting.tw c (ν ^ m))) := fun g hg => by
  show HeckePolynomialLimits.blk _ _ = _ • HeckePolynomialLimits.blk _ _
  rw [← blk_smul, ← tw_tw r ν m H g hg, val_tw c]

theorem limG (hCG : CrystallineLimitMultFree) (hB : UnitarySimilitudeShimura.Base k E₀) {b : ℕ} (hN : 0 < N) (S₁ : Finset (Pl k)) {R₀ : Set (Pl k)} (fR : R₀.Finite)
    (hR : (S₁ : Set (Pl k)) ⊆ R₀) {lam₁ : Pl k → Multiset ℂ} {a : Ix N S₁ → Ol p} (hE : IsEv ι lam₁ a) {r' : Rep N (Ol p)}
    {t₁ : G → Ol p} {θ : G → (Ol p)ˣ} (hθ : IsRep (Gal k) (r1 θ)) (h₁ : TrAt ι E₀ R₀ N lam₁ t₁)
    (hr : IsRep (Gal k) r') (sr : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r')) (mr : IsResiduallyMultiplicityFree (Gal k) r')
    (ht : ∀ g ∈ Gal k, (r' g).val.trace = (θ g : Ol p) * t₁ g) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hm : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (lam' : J → Pl k → Multiset ℂ) (c : J → Ix N S₁ → Ol p) (ρ : J → Rep N (Ol p)),
      (∀ j, IsEv ι (lam' j) (c j) ∧ IsRep (Gal k) (ρ j) ∧
        (IsResiduallyMultiplicityFree (Gal k) (TensorProductLifting.tw (ρ j) θ) → TameTaylorWilesSystems.Box N b k v.P (TensorProductLifting.tw (ρ j) θ)) ∧
        ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (ρ j) (NormalizedHeckePolynomial N u (lam' j u))) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (c j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q) :
    TameTaylorWilesSystems.Box N b k v.P r' := by
  refine hCG p N b k v.P r' v.max ((UnitarySimilitudeShimura.Cg.nat_over v _).1 hw) hN hr sr mr fun m => ?_
  obtain ⟨J, fJ, lam', c, ρ, h1, h2⟩ := hm m
  refine ⟨J, fJ, fun j => TensorProductLifting.tw (ρ j) θ, InverseFrobeniusElements E₀ R₀, inverseFrobeniusElements_subset_gal, HeckePolynomialLimits.dens hB fR, fun j => ⟨rep_tw (h1 j).2.1 hθ, (h1 j).2.2.1⟩,
    fun Q hQ => ?_⟩
  have t := cong (ι := ι) hN hR (fun g => (θ g : Ol p)) hE h₁
    (t' := fun j g => (ρ j g).val.trace) (fun j => ⟨(h1 j).1, tr_at hN hR (h1 j).1 (h1 j).2.2.2⟩) h2 Q
    (fun j => by simpa only [tr_tw] using hQ j)
  have e : (fun g : InverseFrobeniusElements (k := k) E₀ R₀ => (r' g).val.trace) = fun g : InverseFrobeniusElements (k := k) E₀ R₀ => (θ g : Ol p) * t₁ g :=
    funext fun g => ht g (inverseFrobeniusElements_subset_gal g.2)
  rw [e]
  exact t
end Crystallinity.TowerInductionStep
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem box_one (I : SpectralInputs) (hU : Up) (hFE : FsE) (hGC : GaloisRepresentationsOfCuspForms) (hCG : CrystallineLimitMultFree) (hRm : Rmf) (hBl : IsLargeBaseField k E₀ (n + 1 + 1) p)
    {L : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L) {l' : AlgebraicWeight₂ (A0 k n)} {μ χ : Hecke k} {R : Finset (Pl k)} {u : Pl k}
    (he : ∀ Pi : Cusp k (Fin (n + 1)), Coh l'.a Pi → SphIn Pi → (Pi.loc u).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
      ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (Pi.loc w).Sph → (χ.cusp.loc w).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (Pi.loc w)) (AutomorphicTensorProduct.sat (χ.cusp.loc w)))
    {S₁ : Finset (Pl k)} {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) (hR : UnrOff μ R) (uS : u ∉ S₁) (hu : cP u ≠ u)
    (ovS : ∀ x ∈ ovP k p, x ∈ S₁) {S : Set (Pl k)} (fS : S.Finite) {ν : G → (Ol p)ˣ}
    (hν : AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν))
    {c : Rep 1 (Ol p)} (hc : IsRep (Gal k) c)
    (fc : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((tw μ χ (n + 1)).loc w) →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C ((tw μ χ (n + 1)).loc w (SymplecticTransfer.unif w) : ℂ)))
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (wR : w ∉ R)
    (cwR : cP w ∉ R) (wu : w ≠ u) (wcu : w ≠ cP u) (χw : (χ.cusp.loc w).Sph) (χcw : (χ.cusp.loc (cP w)).Sph)
    (w₀w : w₀ ≠ w) (w₀c : w₀ ≠ cP w)
    {Pi : Cusp k (Fin (n + 1))} (hPi : Coh l'.a Pi) (sPi : SphIn Pi) (ns : ∀ x ∉ S₁, cP x ≠ x → (Pi.loc x).Sph)
    (cd : ∀ x ∉ S₁, cP x ≠ x → (AutomorphicTensorProduct.sat (Pi.loc x)).card = n + 1) {rj : Rep (n + 1) (Ol p)}
    (hrj : AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (Pi.loc x)) rj)
    (clS : ∀ x ∈ S₁, cP x ∈ S₁) (Pw : (Pi.loc w).Sph) (Pcw : (Pi.loc (cP w)).Sph) {m M : ℕ}
    (ih : ∀ (P3 : Cusp k (Fin (n + 1 + 1))) (S' : Set (Pl k)) (r r' : Rep (n + 1 + 1) (Ol p)), Coh L.a P3 → SphIn P3 → S'.Finite →
      AtS ι E₀ S' (fun w => AutomorphicTensorProduct.sat (P3.loc w)) r → IsResiduallyMultiplicityFree (Gal k) r →
      AtS ι E₀ S' (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) →
      IsTw (Gal k) (ν ^ m) r r' → (P3.loc w).Sph → TameTaylorWilesSystems.Box (n + 1 + 1) M k v.P r')
    (mD : IsResiduallyMultiplicityFree (Gal k) (directSumWithCharacter (TensorProductLifting.tw rj ν) c)) : TameTaylorWilesSystems.Box (n + 1) M k v.P (TensorProductLifting.tw rj (ν ^ (m + 1))) := by
  have hBl' := hBl
  obtain ⟨hB, hB3, hsp⟩ := hBl
  have hB2 : IsLargeCMField k (n + 1 + 1) := baseFieldCondition_pred hB3
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hB2.1.1
  have c0 := hsp w₀ h0
  have hcw : cP w ≠ w := split_ne hspw
  have hcw' : cP (cP w) ≠ cP w := by rw [cc]; exact hcw.symm
  obtain ⟨Y, y1, y2, y3⟩ := he Pi hPi sPi (ns u uS hu)
  set B : Set (Pl k) := ↑S₁ ∪ ↑R ∪ {u} ∪ {x | ¬ (χ.cusp.loc x).Sph} with hBd
  have fB : B.Finite := ((S₁.finite_toSet.union R.finite_toSet).union (Set.finite_singleton u)).union
    (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ.cusp))
  have fA := fB.union (fB.image (conjPlace k))
  let S₂ : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ S₂ ↔ x ∈ B ∪ conjPlace k '' B := fun x => by simp only [S₂, Set.Finite.mem_toFinset]
  have mem : ∀ {x}, x ∉ S₂ → x ∉ S₁ ∧ x ∉ R ∧ cP x ∉ R ∧ x ≠ u ∧ x ≠ cP u ∧ (χ.cusp.loc x).Sph := fun {x} h => by
    have a : x ∉ B := fun q => h ((mS x).2 (.inl q))
    have b : cP x ∉ B := fun q => h ((mS x).2 (.inr ⟨_, q, cc x⟩))
    simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at a b
    refine ⟨a.1.1.1, a.1.1.2, b.1.1.2, a.1.2, fun e => b.1.2 (by rw [e, cc]), a.2⟩
  have sym : ∀ x ∈ S₂, cP x ∈ S₂ := fun x q₀ => by
    rcases (mS x).1 q₀ with q | ⟨y, q, rfl⟩
    · exact (mS _).2 (.inr ⟨x, q, rfl⟩)
    · refine (mS _).2 (.inl ?_)
      rw [show cP (conjPlace k y) = y from cc y]
      exact q
  have sub1 : ∀ x ∈ S₁, x ∈ S₂ := fun x q => (mS x).2 (.inl (.inl (.inl (.inl q))))
  have off := box_rep (l' := l') (A := S₂) DL y3 fun x hx hs => by
    have h := mem (show x ∉ S₂ by simpa using hx)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ns x h.1 hs, h.2.2.2.2.2⟩
  let T : Finset (Pl k) := {w, cP w}
  have mT : ∀ x, x ∈ T ↔ x = w ∨ x = cP w := fun x => by simp [T]
  have hT : ∀ x ∈ T, ∃ ρ, IsSplitLocalComponent DL.q DL.M Y x ρ ∧ ρ.Sph := fun x hx => by
    rcases (mT x).1 hx with rfl | rfl
    · obtain ⟨ρ, a, b, -⟩ := y3 x hcw wR cwR wu wcu Pw χw
      exact ⟨ρ, a, b⟩
    · obtain ⟨ρ, a, b, -⟩ := y3 (cP w) hcw' cwR (by rw [cc]; exact wR) (fun e => wcu (by rw [← e, cc]))
        (fun e => wu (by rw [← cc w, e, cc])) Pcw χcw
      exact ⟨ρ, a, b⟩
  obtain ⟨a, ha, hm⟩ := hFE k p ι (n + 1) L L DL DL Y S₂ T _ w₀ unr (fun x hx => ⟨hsp x hx, sub1 x (ovS x hx)⟩) h0
    (fun e => ((mT _).1 e).elim w₀w w₀c) sym
    (fun x hx => by
      rcases (mT x).1 hx with rfl | rfl
      · exact ⟨hw, (mT _).2 (.inr rfl)⟩
      · exact ⟨conjPlace_mem_placesOver₆ hw, (mT _).2 (.inl (cc w))⟩)
    (fun _ _ _ _ => rfl) y1 y2 off hT
  let R₀ : Set (Pl k) := ↑S₂ ∪ S ∪ ovP k p
  have fR : R₀.Finite := (S₂.finite_toSet.union fS).union finite_placesOver₄
  have out : ∀ {x}, x ∉ R₀ → x ∉ S₂ ∧ x ∉ S ∧ x ∉ ovP k p := fun {x} h => by
    simp only [R₀, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have rν := hν.1
  have rm := rep_pow rν m
  have rm1 := rep_pow rν (m + 1)
  have rt : IsRep (Gal k) (TensorProductLifting.tw rj ν) := rep_tw hrj.1 rν
  have rt1 : IsRep (Gal k) (TensorProductLifting.tw rj (ν ^ (m + 1))) := rep_tw hrj.1 rm1
  have rc : IsRep (Gal k) (TensorProductLifting.tw c (ν ^ m)) := rep_tw hc rm
  have rD : IsRep (Gal k) (directSumWithCharacter (TensorProductLifting.tw rj ν) c) := isRep_directSumWithCharacter rt hc
  have rR := isRep_directSumWithCharacter rt1 rc
  have hT' := isTw_dsum_tw_pow rj c ν m (Gal k)
  have mR := ((hRm p (n + 1 + 1) (Gal k) _ rD.1).2.1 (ν ^ m) _ hT').1 mD
  have sR : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen (directSumWithCharacter (TensorProductLifting.tw rj (ν ^ (m + 1))) (TensorProductLifting.tw c (ν ^ m)))) :=
    semisimple_of_eq_blockWithScalar (R := gen (TensorProductLifting.tw rj (ν ^ (m + 1)))) (U := fun g => (gen (TensorProductLifting.tw c (ν ^ m)) g).val) (fun g _ => generic_directSumWithCharacter_val _ _ g)
      (semi_tw (tw_isTw rj _ _) hrj.2.1)
  refine Crystallinity.InterpolationAveraging.box_sub (c := TensorProductLifting.tw c (ν ^ m)) (rt1.mono inf_le_right) ?_
  refine limG (ι := ι) (E₀ := E₀) hCG hB (Nat.succ_pos _) S₂ fR (fun x hx => .inl (.inl hx)) ha rm
    (t₁ := fun g => (TensorProductLifting.tw rj ν g).val.trace + (c g).val.trace) ?_ rR sR mR
    (fun g hg => by
      rw [hT' g hg, Matrix.trace_smul, smul_eq_mul, trace_directSum_add]) v hw fun m' => ?_
  · intro x v' φ hx hs hφ
    obtain ⟨o1, o2, o3⟩ := out hx
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem o1
    have xs := split_ne hs
    have sp := ns x m1 xs
    have t1 := CrystallineDefiniteCongruences.tr_ev ι (Nat.succ_pos n) (cd x m1 xs) ((hrj.2.2 x v' (fun q => q.elim o3 (· sp)) hs).2 φ hφ)
    rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr] at t1
    have t2 := nu_val hν v' o2 hs hφ
    have t3 := tr1 (fc x v' o3 (tw_unr (hR x m2) ((sph_iff _ _).1 m6))) hφ
    rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, tw_unif] at t3
    beta_reduce
    rw [cmb_eq_map_add_singleton μ χ x _ (satake_character_eq_singleton m6), ← heckeEigenvalue_twisted_sum, ← t1, ← t2, ← t3, tr_tw]
    show ι (((ν φ⁻¹ : Ol p) : Ql p) * (((rj φ⁻¹).val.trace : Ol p) : Ql p) + (((c φ⁻¹).val.trace : Ol p) : Ql p)) = _
    rw [map_add, map_mul]
  · obtain ⟨J, fJ, Y3, lam3, b3, h1, h2⟩ := hm m'
    have : ∀ j, ∃ ρ : Rep (n + 1 + 1) (Ol p), IsRep (Gal k) ρ ∧
        (IsResiduallyMultiplicityFree (Gal k) (TensorProductLifting.tw ρ (ν ^ m)) → TameTaylorWilesSystems.Box (n + 1 + 1) M k v.P (TensorProductLifting.tw ρ (ν ^ m))) ∧
        ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P ρ (NormalizedHeckePolynomial (n + 1 + 1) x (lam3 j x)) := fun j => by
      obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, tT, e⟩ := h1 j
      obtain ⟨Pj, hc', hs, hl⟩ := (hU k (n + 1) hB2 L DL (Y3 j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
      have bc' : DL.IsUnitaryBaseChange₃ (Y3 j) Pj := ⟨hc', hs, hl⟩
      have sat : ∀ x ∉ S₂, cP x ≠ x → (Pj.loc x).Sph ∧ lam3 j x = AutomorphicTensorProduct.sat (Pj.loc x) := fun x a b =>
        spherical_and_eq_satake_of_split I DL i1 bc' o (by simpa using a) b
      have rc' : Pj.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
      obtain ⟨ρ, h3, -⟩ := hGC k p ι E₀ (n + 1 + 1) Pj (Nat.succ_pos _) hBl' rc' hs
      have Pjw : (Pj.loc w).Sph := by
        obtain ⟨ρ', a', b'⟩ := tT w ((mT _).2 (.inl rfl))
        exact (sat_eq I a'.1 (uniq I DL i1 hcw a' (hl w hcw)) b').1
      have fN : {x : Pl k | ¬ (Pj.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pj)
      refine ⟨ρ, h3.1, fun hM => ?_, fun x v' hx hsx => ?_⟩
      · have mρ := ((hRm p (n + 1 + 1) (Gal k) ρ h3.1.1).2.1 (ν ^ m) _ (tw_isTw ρ _ _)).2 hM
        refine ih Pj (S ∪ (ovP k p ∪ {x | ¬ (Pj.loc x).Sph})) ρ _ hc' hs (fS.union (finite_placesOver₄.union fN))
          (attached_of_split_congr h3 fun x hx _ => ⟨fun q => hx (.inr q), rfl⟩) mρ (attached_of_split_congr hν fun x hx _ => ⟨fun q => hx (.inl q), rfl⟩)
          (tw_isTw ρ _ _) Pjw
      · obtain ⟨o1, o2, o3⟩ := out hx
        obtain ⟨t1, t2⟩ := sat x o1 (split_ne hsx)
        rw [t2]
        exact h3.2.2 x v' (fun q => q.elim o3 fun y => y t1) hsx
    choose ρ q1 q2 q3 using this
    exact ⟨J, fJ, lam3, b3, ρ, fun j => ⟨(h1 j).2.2.2.2.2, q1 j, q2 j, q3 j⟩, h2⟩
end Crystallinity.TowerInductionStep
end
end
