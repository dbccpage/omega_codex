import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.CurveGroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.FunctionFieldGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ProjectiveFree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.LocallyConstantFunctions

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
noncomputable section
set_option linter.style.haveILetI false

theorem faithful_tower_quotient_exists_places {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {n : ℕ} {x : Fin n → G} {KK : Type} [Field KK]
    [Algebra k KK] {af : G →* RingAut KK} {M : Type} [Field M] [Algebra k M] {j : M →ₐ[k] KK} {O : Fin n → Place k KK}
    (hL : Lin k af) (hfa : ∀ d : G, af d = 1 ↔ d ∈ (⊥ : Subgroup G)) (hFx : Fix af j) (hPlc : HasCuspStabilisers af ⊥ x O)
    (hinj : ∀ (i i' : Fin n) (d : G), MapsPlaceTo af d (O i) (O i') → i = i') :
    ∃ (b : Fin n → Place k M) (S : Finset (Place k M)) (ρ : GaM M →* G), Function.Injective b ∧
      (∀ V : Place k M, V ∈ S ↔ ∃ c : Fin n, b c = V) ∧ Continuous ρ ∧ Function.Surjective ρ ∧
      (∀ (V : Place k M) (O' : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S → CurveSurfaceGroup.Ine V O' δ → ρ δ = 1) ∧
      ∀ c : Fin n, ∃ O' : ValuationSubring (AlgebraicClosure M),
        O'.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧
        ∀ f : G, (∃ γ : GaM M, CurveSurfaceGroup.Ine (b c) O' γ ∧ ρ γ = f) ↔ f ∈ Cyc (x c) := by
  classical
  letI : Algebra M KK := (j : M →+* KK).toAlgebra
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have hO : ∀ z : KK, IsOpen {f : G | af f z = z} := hL.2
  have hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK) := fun z h => (hFx z).1 h
  have hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m :=
    fun f m => (hFx (j m)).2 ⟨m, rfl⟩ f
  obtain ⟨ι, ρ, hρc, hρs, hb, hc, hd, he⟩ := absoluteGalois_surjective_onto_compact_group hO hF hM (MonoidHom.id G) continuous_id
    (fun f => ⟨f, rfl⟩) (fun f h1 => Subgroup.mem_bot.1 ((hfa f).1 h1))
  have hR : isEquivariantClosureEmbedding af ι ρ := ⟨hb, hc, hd, he⟩
  have hOrb := compact_group_place_orbits k M G KK af j hL hFx
  choose b hbc using fun c => hOrb.2.1 (O c)
  have hS : ∀ V : Place k M, V ∈ Finset.univ.image b ↔ ∃ c : Fin n, b c = V := fun V => by simp
  have h10 : ∀ (V : Place k M) (O' : ValuationSubring (AlgebraicClosure M)) (δ : GaM M),
      V ∉ Finset.univ.image b → CurveSurfaceGroup.Ine V O' δ → ρ δ = 1 := by
    intro V O' δ hV hI
    obtain ⟨hIc, hIs⟩ := hI
    have hcomp : (O'.comap (ι : KK →+* AlgebraicClosure M)).comap (j : M →+* KK) = V.1 :=
      ValuationSubring.ext _ _ fun m => by
        show ι (j m) ∈ O' ↔ m ∈ V.1
        rw [show ι (j m) = algebraMap M (AlgebraicClosure M) m from ι.commutes m, ← hIc]
        rfl
    let Ok : Place k KK := ⟨O'.comap (ι : KK →+* AlgebraicClosure M), fun c => by
      have h1 := V.2.1 c
      rw [← hcomp, ValuationSubring.mem_comap] at h1
      rw [← j.commutes c]
      exact h1, fun ht => V.2.2 (by
        rw [← hcomp, ht]
        exact ValuationSubring.ext _ _ fun x => ⟨fun _ => ValuationSubring.mem_top _,
          fun _ => ValuationSubring.mem_top _⟩)⟩
    have hmv : MapsPlaceTo af (ρ δ) Ok Ok := stab_mv hR hIs
    rcases hPlc.2 Ok with ⟨c, f, hf⟩ | hfree
    · refine absurd ((hS V).2 ⟨c, Subtype.ext ?_⟩) hV
      rw [← hbc c, (hOrb.2.2 (O c) Ok).2 ⟨f, hf⟩]
      exact hcomp
    · exact Subgroup.mem_bot.1 (hfree _ hmv)
  have hbinj : Function.Injective b := by
    intro c c' hcc
    have h1 : (O c).1.comap (j : M →+* KK) = (O c').1.comap (j : M →+* KK) := by rw [hbc, hbc, hcc]
    obtain ⟨f, hf⟩ := (hOrb.2.2 (O c) (O c')).1 h1
    exact hinj c c' f hf
  refine ⟨b, Finset.univ.image b, ρ, hbinj, hS, hρc, hρs, h10, fun c => ?_⟩
  obtain ⟨O', h1, h2⟩ := exists_valuationSubring_decomposition_image_iff hR (O c).1 (Cyc (x c)) fun f => (hPlc.1 c f).trans (by rw [sup_bot_eq])
  have hcm : O'.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 := ValuationSubring.ext _ _ fun m => by
    show algebraMap M (AlgebraicClosure M) m ∈ O' ↔ m ∈ (b c).1
    rw [← hbc c, ← ι.commutes m, ← h1]
    exact Iff.rfl
  refine ⟨O', hcm, fun f => ⟨fun ⟨γ, hI, hγ⟩ => (h2 f).1 ⟨γ, hI.2, hγ⟩, fun hf => ?_⟩⟩
  obtain ⟨γ, h3, h4⟩ := (h2 f).2 hf
  exact ⟨γ, ⟨hcm, h3⟩, h4⟩

variable (p : ℕ) [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D]

theorem finite_isPGroup_quotient_of_proP (hP : ProP p D) (N : Subgroup D) [N.Normal] (hN : IsOpen (N : Set D)) :
    Finite (D ⧸ N) ∧ IsPGroup p (D ⧸ N) ∧ IsLocallyConstant (QuotientGroup.mk' N) := by
  obtain ⟨a, ha⟩ := hP N hN inferInstance
  have : DiscreteTopology (D ⧸ N) := QuotientGroup.discreteTopology hN
  exact ⟨Subgroup.quotient_finite_of_isOpen N hN, IsPGroup.of_card ha,
    (IsLocallyConstant.of_discrete id).comp_continuous QuotientGroup.continuous_mk⟩

theorem fd_d_triv (hP : ProP p D) {e : Fin 0 → D} (hG : PuncturedLineInertia.Gens p e) (d : D) : d = 1 :=
  Tr.tr_one d fun N hN hn => by
    obtain ⟨h1, h2, h3⟩ := finite_isPGroup_quotient_of_proP p hP N hN
    have h := PuncturedLineInertia.ProPGroups.locallyConstant_hom_ext_generators₃ p e hG _ h2 (QuotientGroup.mk' N) 1 h3 (IsLocallyConstant.const _) fun i => i.elim0
    exact (QuotientGroup.eq_one_iff d).1 (DFunLike.congr_fun h d)

theorem fd_d_cyc (hF : PuncturedLineInertia.FreenessStatement p) (hP : ProP p D) (hJ : PuncturedLineInertia.Proj p D) {w : D} (hw : w ≠ 1)
    (hG : PuncturedLineInertia.Gens p fun _ : Fin 1 => w) : Cyc w = ⊤ := by
  have hχ : ∃ χ : D →* Multiplicative (ZMod p), IsLocallyConstant χ ∧ χ w ≠ 1 := by
    by_contra h
    push Not at h
    exact hw (fd_d_triv p hP (e := Fin.elim0) (fun χ h1 _ => hG χ h1 fun _ => h χ h1) w)
  obtain ⟨χ, h1, h2⟩ := hχ
  have hfr := hF D 1 (fun _ => w) hJ hG fun i =>
    ⟨(AddMonoidHom.mulLeft (Multiplicative.toAdd (χ w))⁻¹).toMultiplicative.comp χ, h1.comp _, fun j => by
      rw [if_pos (Subsingleton.elim j i)]
      exact congrArg Multiplicative.ofAdd (inv_mul_cancel₀ (a := Multiplicative.toAdd (χ w)) h2)⟩
  refine eq_top_iff.2 fun d _ => by_contra fun hd => ?_
  obtain ⟨W, hW, hle, hdW⟩ := MarkedGraphOfGroups.Pt.pt_sep (Cyc w) (Subgroup.isClosed_topologicalClosure _) d hd
  have : Finite (D ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hN : IsOpen (W.normalCore : Set D) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (W.normalCore_isClosed (W.isClosed_of_isOpen hW))
  obtain ⟨h3, h4, h5⟩ := finite_isPGroup_quotient_of_proP p hP W.normalCore hN
  have hwW : w ∈ W := hle (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers w))
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := hfr (W.map (QuotientGroup.mk' W.normalCore)) (h4.to_subgroup _)
    fun _ => ⟨_, Subgroup.mem_map_of_mem _ hwW⟩
  have h6 := (hfr _ h4 fun _ => QuotientGroup.mk' W.normalCore w).unique
    (y₁ := (W.map (QuotientGroup.mk' W.normalCore)).subtype.comp t)
    (y₂ := (QuotientGroup.mk' W.normalCore).comp (⊤ : Subgroup D).subtype)
    ⟨t1.comp Subtype.val, fun i => congrArg Subtype.val (t2 i)⟩ ⟨h5.comp_continuous continuous_subtype_val, fun _ => rfl⟩
  obtain ⟨u, hu, e⟩ := (t ⟨d, Subgroup.mem_top d⟩).2
  have h7 : (u : D ⧸ W.normalCore) = d := e.trans (by exact DFunLike.congr_fun h6 ⟨d, Subgroup.mem_top d⟩)
  exact hdW (by simpa using W.mul_mem hu (W.normalCore_le (QuotientGroup.eq.1 h7)))

theorem fd_d_free (hF : PuncturedLineInertia.FreenessStatement p) (hJ : PuncturedLineInertia.Proj p D) (hfin : Finite (LocallyConstantCharacterModP p D)) :
    ∃ (ρ : ℕ) (e : Fin ρ → D), Nat.card (LocallyConstantCharacterModP p D) = p ^ ρ ∧ PuncturedLineInertia.Gens p e ∧
      FreeSys p ⊤ ρ fun i => ⟨e i, Subgroup.mem_top _⟩ := by
  have : Finite (ProLQuotients.locallyConstantZModChars p D) := hfin
  have hG : IsPGroup p (ProLQuotients.locallyConstantZModChars p D) := fun χ => ⟨1, Subtype.ext (MonoidHom.ext fun d => by
    rw [ProLQuotients.gr_coe_pow, pow_one]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd _) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])⟩
  obtain ⟨ρ, hρ⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨e, χ, h1, h2⟩ := ProLQuotients.gr_basis ρ hρ
  have hg : PuncturedLineInertia.Gens p e := fun ψ hψ h => congrArg Subtype.val (h2 ⟨ψ, hψ⟩ h)
  exact ⟨ρ, e, hρ, hg, hF D ρ e hJ hg fun i => ⟨χ i, (χ i).2, h1 i⟩⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
