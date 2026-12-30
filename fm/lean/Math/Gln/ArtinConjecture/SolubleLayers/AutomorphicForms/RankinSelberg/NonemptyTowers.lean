import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.DeepTypeCuspForms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.NonemptyTowersLemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.CongruenceCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.WeightGaps
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.FunctionalEquationWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.UnramifiedExtension
open NumberField Filter Topology AutomorphicComparison ArtinGalois.FieldTowers ArtinGalois.Data ArtinGaloisProofs.CuspidalIsomorphismTransfer
open scoped Classical
namespace ArtinSoluble.X.A12.NonemptyTowers
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {w : AdelicSymplecticBasics.Pl k} {n : ℕ}

theorem exists_irr (ρ : Rp (GLv (Fin n) w)) (h : ρ.Good) : ∃ σ, ArtinGalois.GL.localGeneralLinearRep σ = ρ := by
  have := h.2.1
  have : ρ.π.IsIrreducible :=
    { exists_pair_ne := ⟨⊥, ⊤, fun e => bot_ne_top (congrArg Subrepresentation.toSubmodule e)⟩
      eq_bot_or_eq_top := fun a => (h.2.2 a.1 a.2).imp (fun e => Subrepresentation.toSubmodule_injective e)
        fun e => Subrepresentation.toSubmodule_injective e }
  exact ⟨⟨ρ.Y, ρ.π, h.1, this⟩, rfl⟩

theorem supercuspidal_rpOf {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hn : 0 < n) (g : (ArtinGalois.GL.localGeneralLinearRep σ).Good) (h : σ.SC) : AutomorphicRepresentationsGL.SC (ArtinGalois.GL.localGeneralLinearRep σ) := by
  refine ⟨hn, g, ?_⟩
  rintro c ⟨b, hb⟩ v
  refine Submodule.span_mono ?_ ((h (c.val + 1) (Nat.succ_pos _) (by omega)).ge (Submodule.mem_top (x := v)))
  rintro _ ⟨u, a, rfl⟩
  refine ⟨RamanujanSelberg.uni u, SymplecticTransfer.mem_unipotentRadicalGL.2 fun i j hij => ?_, a, rfl⟩
  refine add_eq_left.2 (dif_neg ?_)
  rintro ⟨h1, h2⟩
  rw [if_pos (by omega), if_neg (by omega)] at hij
  omega

variable [IsCMField k]

theorem isConjugatePlace_iff {v} : UnitaryTraceFormula.IsConjugatePlace w v ↔ v = UnitaryLift.cP w := by
  rw [show UnitaryLift.cP w = AutomorphyLiftingStatement.conjPlace k w from rfl, UnitarySimilitudeShimura.HeckePolynomialTransfer.cPl_eq]
  exact ⟨ArtinGaloisProofs.g1true.conjPl_eq, (· ▸ ArtinGaloisProofs.g1true.isConjugatePlace_cv w)⟩

theorem unr (h : BaseField k) : UnitaryLift.Unr k := fun u _ => by
  obtain ⟨x, y, e, n⟩ := h u
  refine ⟨x, (congrArg _ ?_).trans (u.valuation_eq_one_iff_notMem (K := k) |>.2 n)⟩
  exact (congrArg (· - (x : k)) e).symm

theorem exists_form (h : BaseField k) (hn : 1 ≤ n) (hw : UnitaryLift.cP w ≠ w) {κ : ℕ} (hκ : 0 < κ) (e₀ : ℕ) : ∃ e ≥ e₀, ∃ f : RamanujanSelberg.Form k,
    ArtinGalois.FieldTowers.Polarised (2 * n + 1) f ∧ HasWeight (fun _ => stepWeights n κ) f ∧ Elliptic e w f ∧ Elliptic e (UnitaryLift.cP w) f ∧
      ∀ v ≠ w, v ≠ UnitaryLift.cP w → ∃ a, RamanujanSelberg.Sat v f.φ a := by
  obtain ⟨S, fin, one, seed⟩ := exists_cusp NeIn.hy (unr h) hn hw (a := fun _ j => ((κ : ℤ) - 1) * ((n : ℤ) - j.val))
    ⟨fun _ i j le => mul_le_mul_of_nonneg_left (by omega) (by omega), fun _ i => by
      rw [← mul_neg, Fin.val_rev]; exact congrArg _ (by omega)⟩
  obtain ⟨⟨ϖ, hϖ⟩, ⟨ψ, hψ⟩, β, hβ⟩ := ArtinGaloisProofs.B3low.exists_choices w (2 * n + 1)
  obtain ⟨ϖ, rfl⟩ : ∃ u : (AdelicSymplecticBasics.Fv k w)ˣ, u = ϖ := ⟨ϖ, rfl⟩
  have out (g) (hg : g ∈ S) : ∀ᶠ m in atTop, g ∉ PrincipalCongruenceSet₄ w (ϖ.1 ^ m) := by
    obtain ⟨i, j, ne⟩ : ∃ i j, (g.1 - 1) i j ≠ 0 := by
      by_contra! e; exact one ((Units.ext (sub_eq_zero.1 (Matrix.ext e)) : g = 1) ▸ hg)
    have lt : ‖ϖ.1‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2 (by simpa using unif_pow_lt (ϖ := ϖ) hϖ le_rfl)
    refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).eventually (gt_mem_nhds (norm_pos_iff.2 ne))).mono
      fun m l ⟨X, e⟩ => l.not_ge ?_
    rw [e, add_sub_cancel_left]
    exact (norm_mul_le_of_le (norm_pow _ _).le (norm_int (X i j))).trans_eq (mul_one _)
  obtain ⟨m, m0, le, out⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop e₀).and (fin.eventually_all.2 out))).exists
  have mem := ArtinGaloisProofs.ConjugatePlaceMultiplicity.mem_principalCongruenceSubgroup_iff (N := 2 * n + 1) hϖ m0
  have vec {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)} (e : Eig (ArtinGalois.GL.localGeneralLinearRep σ) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w _ m) (ArtinGaloisProofs.ConjugatePlaceMultiplicity.theta ϖ m ψ β)) :
      ∃ a ≠ 0, ArtinGalois.EllipticPrimeRank.IsoVec (m + 1) ϖ ψ β σ a := e.imp fun a e => ⟨e.1, fun X g hg =>
    (e.2 g ((mem g).2 ⟨X, hg⟩)).trans (congrArg (· • a) (ArtinGaloisProofs.ConjugatePlaceMultiplicity.theta_eq ψ β hg))⟩
  obtain ⟨π, ⟨un, conjSelfDual₂, wt⟩, eig, sph⟩ := seed (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w _ m) (ArtinGaloisProofs.ConjugatePlaceMultiplicity.theta ϖ m ψ β)
    ((congrArg IsOpen (Set.ext mem)).mpr (isOpen_Sm w (pow_ne_zero m ϖ.ne_zero))) (fun g h => mem_integralGL_of_mem_Sm hϖ m0 ((mem g).1 h))
    (fun g s h => out g s ((mem g).1 h)) (eventually_of_mem ((isOpen_Sm w (pow_ne_zero (m + 1) ϖ.ne_zero)).mem_nhds (one_mem_congruenceNhd _ _))
      fun g h => ArtinGaloisProofs.ConjugatePlaceMultiplicity.theta_one hϖ ψ β ((ArtinGaloisProofs.ConjugatePlaceMultiplicity.mem_principalCongruenceSubgroup_iff hϖ m.succ_pos g).2 h))
    (fun _ a _ => ArtinGaloisProofs.ConjugatePlaceMultiplicity.theta_mul hϖ m0 ψ β a) fun ρ g e => by
      obtain ⟨σ, rfl⟩ := exists_irr ρ g
      obtain ⟨a, ha⟩ := vec e
      obtain ⟨_, _, -, -, E, -⟩ := NeIn.e1 (2 * n + 1) (by omega) (LocalCorrespondence.lf w)
      exact supercuspidal_rpOf (by omega) g (E (m + 1) σ ⟨by omega, ϖ, ψ, β, a, hϖ, hψ, hβ, ha⟩).1
  obtain ⟨eG, φ, heG, cusp, hs, rel, sat, inf, op⟩ := formOf NeIn.autD.2.2.2.2 (by omega) π un
  obtain ⟨σ, hσ⟩ := NeIn.autD.2.1 k _ φ w cusp hs
  simp only [inf_step (κ := κ) rfl wt fun _ _ => rfl] at inf
  let f : RamanujanSelberg.Form k := ⟨2 * n + 1, by omega, φ, cusp⟩
  have pol : ArtinGalois.Aut.Polarised f := ⟨hs, fun τ => ⟨_, inf τ, nodup_map_intCast_stepWeights _ _ hκ, fun _ => exists_int_add_half_of_mem_stepWeights⟩,
    eventually_satake_conj_place_inv (by omega) un conjSelfDual₂ sat {w, UnitaryLift.cP w} fun v hv => sph v (fun e => hv (by simp [e])) fun e => hv (by simp [e])⟩
  obtain ⟨a, a0, ha⟩ := vec (eig.iso (repIso_symm_of_repIso (UnitarySimilitudeShimura.HeckePolynomialTransfer.loc_iso (isLoc_of_loc heG rel hσ))))
  have ell := ell_of NeIn.span f hs (op w) hσ (by omega) hϖ hψ hβ a0 ha
  exact ⟨m + 1, by omega, f, ⟨rfl, ⟨n, rfl⟩, pol⟩, inf, ell, NeIn.ellConj k f _ w _ pol (op _) (isConjugatePlace_iff.2 rfl) ell,
    fun v a b => ⟨_, sat v (sph v a b)⟩⟩

end NonemptyTowers
open ArtinGaloisProofs.B3low in
theorem Ne_holds : ArtinGalois.AsaiFamilyMasses.PrimeRankTowersExist := by
  rintro k _ _ h _ g pr ⟨n, rfl⟩
  have hn : 1 ≤ n := by have := pr.two_le; omega
  obtain ⟨w, hw : UnitaryLift.cP w ≠ w, -⟩ := UnitaryTraceFormula.CMHeckeCharacter.ex_split' (E := k) ∅
  let Tw : Tower2 k := ⟨⟨2 * n + 1, ⟨n, rfl⟩, fun _ => stepWeights n (g + 2), fun _ => card_stepWeights _ _, fun _ => ArtinGaloisProofs.B3low.nodup_stepWeights _ _ (by omega),
    fun _ => (map_neg_stepWeights₂ _ _).symm, {w, UnitaryLift.cP w}, ∅, 2 * n + 1, by simp, by simp,
    by simp [ArtinGalois.FieldTowers.IsSplitPlace, NonemptyTowers.isConjugatePlace_iff, UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self, hw, hw.symm], by simp⟩, pr, fun _ => le_abs_sub_of_mem_stepWeights _ _ _ (by omega), le_rfl⟩
  refine ⟨Tw, rfl, le_csSup ⟨g + 2, fun m hm => ?_⟩ fun _ => le_abs_sub_of_mem_stepWeights _ _ _ (by omega), fun e₀ => ?_⟩
  · have := hm (Classical.arbitrary _) _ (mem_stepWeights_iff.2 ⟨1, by omega, by omega, one_mul _⟩) _ (mem_stepWeights_iff.2 ⟨0, by omega, by omega, zero_mul _⟩) (by omega)
    rw [sub_zero, Nat.abs_cast] at this; omega
  obtain ⟨e, le, f, pol, wt, a, b, sat⟩ := NonemptyTowers.exists_form h hn hw (κ := g + 2) (by omega) e₀
  choose t sat using fun v : {v // v ∉ Tw.S} => sat v (fun e => v.2 (by rw [e]; simp [Tower.S, Tw])) fun e => v.2 (by rw [e]; simp [Tower.S, Tw])
  exact ⟨⟨e, _, t, ⟨f, pol, wt, sat, by simp [Tw, a, b], by simp [Tw]⟩, rfl⟩, le⟩

theorem nonempty_towers_of_large_level : ArtinGalois.BaseChangeLemmaOfInputs.FNe := fun _ _ _ _ _ => Ne_holds

end ArtinSoluble.X.A12
