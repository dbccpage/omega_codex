import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.IsomorphismInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalEigenvectorLemmas
import Gln.Functoriality.Statements.AutomorphicForms.Level.CongruenceSubgroup
open NumberField
namespace ArtinSoluble.X.A12
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open LocalCorrespondence (lf WD)
namespace CondEps
variable {F : Type} [Field F] [NumberField F] {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {v : RamanujanSelberg.Pl F} {n : ℕ}

theorem artinConductor_eq_of_iso {x : LocalCorrespondence.LF} {V U : WD x n} (h : V.Iso U) : weilDeligneArtinConductor ε V = weilDeligneArtinConductor ε U := by simp only [weilDeligneArtinConductor, ArtinGaloisProofs.LocalFactorComparisonTwist.iso_eps h]

theorem aExp_eq (aw : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) (llc : LocalCorrespondence.LLC) (cf : LocalComponentsExistUnique₂) (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {V : WD (lf v) f.n} (h : HasFiniteLocalParameter r v f.φ V) :
    aExp f v = weilDeligneArtinConductor ε V := by
  refine IsLeast.csInf_eq ⟨?_, fun c hc => (hc a ε r L V h).le⟩
  obtain ⟨σ, hσ, i⟩ := h
  rintro a' ε' r' L' V' ⟨σ', hσ', i'⟩
  rw [← (aw a' ε' r' L' _ _ V').2, (aw a ε r L _ _ V').2, ← artinConductor_eq_of_iso i, ← artinConductor_eq_of_iso i', artinConductor_eq_of_iso (llc.2.2.2.2.2.1 _ _ _ _ _ _ L' L _ _ σ')]
  exact artinConductor_eq_of_iso ((L.2.2.inj _ _ _ _).1 (((cf a ε r L F f hσ.1).1 v).2 _ _ hσ' hσ))

theorem norm_unif {ϖ : (v.adicCompletion F)ˣ} (h : RamanujanSelberg.Unif v ϖ) : ‖ϖ.val‖ = ((lf v).q : ℝ)⁻¹ := by
  rw [FinitePlace.norm_def, h, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change (((Ideal.absNorm v.asIdeal : NNReal) ^ (-1 : ℤ) : NNReal) : ℝ) = _
  simp [LocalCorrespondence.LF.q]

theorem mem_kOne {ϖ : (v.adicCompletion F)ˣ} (h : RamanujanSelberg.Unif v ϖ) {e : ℕ} {g : GL (Fin n) (v.adicCompletion F)} :
    g ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup (lf v) n e ↔ g ∈ RamanujanSelberg.KO v n ∧
      ∀ i j : Fin n, i.val + 1 = n → Valued.v (g.val i j - if j = i then 1 else 0) ≤ Valued.v (ϖ.val ^ e) := by
  refine and_congr_right fun _ => forall₃_congr fun i j _ => ?_
  refine Iff.trans ?_ (Valued.toNormedField.norm_le_iff (L := v.adicCompletion F))
  change _ ↔ ‖g.val i j - if j = i then 1 else 0‖ ≤ ‖ϖ.val ^ e‖
  simp [norm_unif h, Matrix.one_apply, eq_comm]

theorem condLe_iff {σ : LocalCorrespondence.Irr (lf v) f.n} (h : Loc v f.φ σ) (e : ℕ) : CondLe f v e ↔ WeilDeligneDictionary.fixed σ e ≠ ⊥ := by
  have mem (y) : y ∈ WeilDeligneDictionary.fixed σ e ↔ ∀ k ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup (lf v) f.n e, σ.π k y = y := by simp [WeilDeligneDictionary.fixed, sub_eq_zero]
  simp only [Submodule.ne_bot_iff, mem]
  constructor
  · rintro ⟨ϖ, ψ, u, sp, ne, fix⟩
    let K : Subgroup (GL (Fin f.n) (v.adicCompletion F)) :=
      { carrier := {g | ∀ h, ψ (h * RamanujanSelberg.finitePlaceEmbedding v g) = ψ h}
        one_mem' := by simp
        mul_mem' := fun a b h => by rw [map_mul, ← mul_assoc, b, a]
        inv_mem' := fun a h => by rw [← a, map_inv, inv_mul_cancel_right] }
    have le : WeilDeligneDictionary.MirabolicCongruenceSubgroup (lf v) f.n e ⊆ K := fun g hg => fix g hg.1 ((mem_kOne u).1 hg).2
    have op := K.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset ((WeilDeligneDictionary.ConductorIsoInvariance.oneOpen (x := lf v) e).mem_nhds ⟨one_mem _, by simp⟩) le)
    obtain ⟨y, y0, hy⟩ := ArtinGaloisProofs.LocalEigenvectorSpan.main f v σ K 1 ψ h sp ne op fun g hg h => by simpa using hg h
    exact ⟨y, fun k hk => by simpa using hy k (le hk), y0⟩
  · rintro ⟨y, fix, y0⟩
    obtain ⟨s, T, T0, eq, cu⟩ := h
    obtain ⟨ϖ, u⟩ := (RamanujanSelberg.hkL F f.n v).2.2.1
    have ne : T y ≠ 0 := fun z => by
      let S : Subrepresentation σ.π := ⟨LinearMap.ker T, fun g y hy => funext fun x => (eq g y x).trans (congrFun hy _)⟩
      obtain b | t := σ.irr.eq_bot_or_eq_top S
      · exact y0 (b.le z)
      · exact T0 (LinearMap.ker_eq_top.1 (congrArg (·.toSubmodule) t))
    exact ⟨ϖ, T y, u, Submodule.subset_span ⟨s, cu y ne⟩, ne, fun g k c x => by rw [← eq, fix g ((mem_kOne u).2 ⟨k, c⟩)]⟩

theorem fixed_mono {x : LocalCorrespondence.LF} (σ : LocalCorrespondence.Irr x n) : Monotone (WeilDeligneDictionary.fixed σ) := fun l m h =>
  biInf_mono fun k hk => ⟨hk.1, fun a b e => (hk.2 a b e).trans <| zpow_le_zpow_right₀
    (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 x.v.ne_bot))) (by omega)⟩
end CondEps

open CondEps in
theorem CCondEps_holds : ArtinGalois.BaseChangeLemmaOfInputs.CCondEps := by
  refine fun _ co aw llc cf => ⟨fun a ε r L F _ _ f φ v D Φ c of hΦ hc => ?_, fun F _ _ f v e s => ?_⟩
  · have s : Sph f.φ := let ⟨_, _, _, h, _⟩ := of; h.2.2.mono fun _ => .imp fun _ => And.left
    obtain ⟨h, par⟩ := (cf a ε r L F f s).2.2 φ of
    obtain ⟨n, _, _, _⟩ := f
    obtain rfl : n = φ.n := h
    rw [aExp_eq aw llc cf L ((par v (φ.fin v)).2 ⟨1, by simp⟩)]
    obtain ⟨k, b, ⟨⟨E, hE⟩, hk⟩, -, eq⟩ := (co.2.2 a ε r L).1 _ D _ (φ.fin v) Φ c hΦ ⟨(hc c).2 le_rfl, fun m => (hc m).1⟩
    obtain rfl := Nat.cast_injective ((hk E hE).symm.trans ((aw a ε r L _ _ _).1.2 E hE))
    exact ⟨b, eq⟩
  · obtain ⟨a, ε, r, L⟩ := llc.2.2.1
    obtain ⟨σ, hσ, gen⟩ := ((cf a ε r L F f s).1 v).1
    obtain ⟨one, bot⟩ := (co.2.2 a ε r L).2 _ _ σ _ f.pos gen (aw a ε r L _ _ _).1
    rw [condLe_iff hσ, aExp_eq aw llc cf L (V := r _ _ σ) ⟨σ, hσ, 1, by simp⟩]
    refine ⟨fun h => not_lt.1 (h ∘ bot e), fun h z => ?_⟩
    rw [eq_bot_mono (fixed_mono σ h) z] at one
    simp at one
end ArtinSoluble.X.A12
