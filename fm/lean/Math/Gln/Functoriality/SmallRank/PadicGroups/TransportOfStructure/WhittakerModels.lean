import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card good_cl IsQuotientOfProduct₂)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pψ gm_gm gm_surj)
variable {x y : Pt} {n m : ℕ} {c : y.K ≃+* x.K}
theorem pψ_symm (ψ : AddChar x.K Circle) : pψ c.symm (pψ c ψ) = ψ := by
  ext a; simp [pψ]
theorem goodPsi_pull (h : IsNormPreservingLocalIso c) {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) : GoodPsi y (pψ c ψ) := by
  refine ⟨G.1.comp h.cont, fun e => G.2 ?_⟩
  refine DFunLike.ext _ _ fun a => ?_
  have := congrArg (fun f : AddChar y.K Circle => f (c.symm a)) e
  simpa [pψ] using this
theorem generic_pull {ρ : Rp (GLv (Fin n) x.v)} {ψ : AddChar x.K Circle} (G : Generic ρ ψ) :
    Generic (AutomorphicRepresentationsGL.Ld.pull c ρ) (pψ c ψ) := by
  obtain ⟨W, hW, ne⟩ := G
  refine ⟨W ∘ gm c, by rw [AutomorphicRepresentationsGL.Ld.whittakerModel_pullback]; exact ⟨W, hW, rfl⟩, fun e => ne (funext fun g => ?_)⟩
  rw [← gm_gm (c := c) g]; exact congrFun e _
theorem le_pull_iff (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} {ψ P Pd ε} :
    AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (AutomorphicRepresentationsGL.Ld.pull c ρ) (AutomorphicRepresentationsGL.Ld.pull c ρ') (pψ c ψ) P Pd ε ↔ AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε := by
  refine ⟨fun l => ?_, h.le⟩
  have := h.symm.le l
  rwa [pull_pull_symm, pull_pull_symm, pψ_symm] at this
theorem evq_eq_of_transport (h : IsNormPreservingLocalIso c) : evq y.v = evq x.v := by
  funext P s; simp only [evq, h.q]
theorem rankinSelbergGammaFactor_pull (h : IsNormPreservingLocalIso c) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) (ψ : AddChar x.K Circle) :
    rankinSelbergGammaFactor (AutomorphicRepresentationsGL.Ld.pull c ρ) (AutomorphicRepresentationsGL.Ld.pull c ρ') (pψ c ψ) = rankinSelbergGammaFactor ρ ρ' ψ := by
  have e : (fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) => AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (AutomorphicRepresentationsGL.Ld.pull c ρ) (AutomorphicRepresentationsGL.Ld.pull c ρ') (pψ c ψ) t.1 t.2.1 t.2.2) =
      fun t => AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ ρ' ψ t.1 t.2.1 t.2.2 := funext fun t => propext (le_pull_iff h)
  funext s
  unfold rankinSelbergGammaFactor
  rw [e, evq_eq_of_transport h]
theorem gam_pull (h : IsNormPreservingLocalIso c) {ψ : AddChar x.K Circle} {a b : Cl x} (G : GoodPsi x ψ) (ha : 0 < dm a) (hb : 0 < dm b)
    (ka : IsGenericClass ψ a) (kb : IsGenericClass ψ b) : gam (pull c.toRingHom a) (pull c.toRingHom b) (pψ c ψ) = gam a b ψ := by
  obtain ⟨ga, da⟩ := out_good ha
  obtain ⟨gb, db⟩ := out_good hb
  have Ga : Generic a.out.2 ψ := (generic_class_iff_generic ga).1 (by rw [cl_out]; exact ka)
  have Gb : Generic b.out.2 ψ := (generic_class_iff_generic gb).1 (by rw [cl_out]; exact kb)
  rw [pull_def, pull_def, pullbackRep_eq_pull, pullbackRep_eq_pull, (gamLE y _ _ _ _ _ (by omega) (by omega) (goodPsi_pull h G) (h.good ga) (h.good gb)
    (generic_pull Ga) (generic_pull Gb)).2.1, rankinSelbergGammaFactor_pull h]
  rfl
theorem multisetGammaFactor_pull (h : IsNormPreservingLocalIso c) {ψ : AddChar x.K Circle} {S T : Multiset (Cl x)} (G : GoodPsi x ψ)
    (hS : ∀ a ∈ S, 0 < dm a ∧ IsGenericClass ψ a) (hT : ∀ a ∈ T, 0 < dm a ∧ IsGenericClass ψ a) :
    multisetGammaFactor (S.map (pull c.toRingHom)) (T.map (pull c.toRingHom)) (pψ c ψ) = multisetGammaFactor S T ψ := by
  funext s
  simp only [multisetGammaFactor, Multiset.map_map, Function.comp_def]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => congrArg Multiset.prod (Multiset.map_congr rfl fun b hb => ?_))
  rw [gam_pull h G (hS a ha).1 (hT b hb).1 (hS a ha).2 (hT b hb).2]
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem norm_lt_one_iff' {v : AutomorphicTensorProduct.Pl k} (x : v.adicCompletion k) : ‖x‖ < 1 ↔ Valued.v x < 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have e := E.F.valued_eq_exp_neg_ord₂ (Units.mk0 x h0)
    have n := SymplecticTransfer.norm_of_val v e
    simp only [Units.val_mk0] at e n
    rw [n, e, zpow_lt_one_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v), ← WithZero.exp_zero, WithZero.exp_lt_exp]
theorem mem_of_ex {f : k →+* k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : v.adicCompletion k →+* w.adicCompletion k'} (hf : WeilDeligneTheory.F.Ex f e)
    {a : 𝓞 k} (ha : a ∈ v.asIdeal) : RingOfIntegers.mapRingHom f a ∈ w.asIdeal := by
  have h1 : ‖algebraMap k (v.adicCompletion k) (a : k)‖ < 1 := by
    rw [norm_lt_one_iff', E.F.val_alg]; exact (v.valuation_lt_one_iff_mem (K := k) a).2 ha
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1
  have t2 := (hf.1.tendsto 0).comp t
  rw [map_zero] at t2
  have hB : e (algebraMap k _ (a : k)) = algebraMap k' (w.adicCompletion k') (f a) := hf.2 a
  have h2 : ‖algebraMap k' (w.adicCompletion k') (f a)‖ < 1 := by
    by_contra hc'
    have hc := not_lt.1 hc'
    have t3 := t2.norm
    have hn : ∀ n : ℕ, 1 ≤ ‖(e ∘ fun n : ℕ => (algebraMap k (v.adicCompletion k) (a : k)) ^ n) n‖ := fun n => by
      simp only [Function.comp, map_pow, hB, norm_pow]; exact one_le_pow₀ hc
    have := ge_of_tendsto' t3 hn
    simp only [norm_zero] at this
    linarith
  rw [norm_lt_one_iff', E.F.val_alg] at h2
  exact (w.valuation_lt_one_iff_mem (K := k') (RingOfIntegers.mapRingHom f a)).1 h2
theorem liesOver_of_completion_extends {f : k →+* k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : v.adicCompletion k →+* w.adicCompletion k'} (hf : WeilDeligneTheory.F.Ex f e) :
    WeilDeligneTheory.F.PlaceLiesOverAlong₂ f v w :=
  (v.isMaximal.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) fun _ ha => mem_of_ex hf ha).symm
theorem below_of_ex {f : k →+* k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : v.adicCompletion k →+* w.adicCompletion k'} (hf : WeilDeligneTheory.F.Ex f e) :
    below f w = v := below_eq.2 (liesOver_of_completion_extends hf).symm
theorem placeUnder_eq_of_splE {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) : und h w = v :=
  below_of_ex hs
theorem valuation_isSplitCompletionIso {f : k →+* k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso f v w e) (x : (ptV k v).K) :
    Valued.v (e x) = Valued.v x := by
  obtain ⟨r, r0, hr⟩ := WeilDeligneTheory.F.Ex.val hs (liesOver_of_completion_extends hs)
  obtain ⟨π, hπ⟩ := E.F.ex_pi (K := k') w
  obtain ⟨y, hy⟩ := e.surjective π.val
  have y0 : y ≠ 0 := fun h0 => π.ne_zero (by rw [← hy, h0]; exact map_zero e)
  have e1 : Valued.v (e y) = Valued.v y ^ r := hr y
  have e2 : Valued.v (e y) = WithZero.exp (-1) := by rw [hy]; exact (E.F.valued_eq_exp_neg_ord₂ π).trans (by rw [hπ])
  have e3 : Valued.v y = WithZero.exp (-E.F.od (Units.mk0 y y0)) := E.F.valued_eq_exp_neg_ord₂ (Units.mk0 y y0)
  rw [e2, e3, ← WithZero.exp_nsmul, WithZero.exp_inj] at e1
  have r1 : r = 1 := by
    have : (r : ℤ) * E.F.od (Units.mk0 y y0) = 1 := by simp at e1; linarith
    have := Int.eq_one_or_neg_one_of_mul_eq_one this
    omega
  have hx : Valued.v (e x) = Valued.v x ^ r := hr x
  rw [r1, pow_one] at hx; exact hx
theorem of_splE {f : k →+* k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso f v w e) (hq : SymplecticTransfer.qv v = SymplecticTransfer.qv w) :
    AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := by
  refine ⟨fun x => ?_, hq⟩
  by_cases h0 : x = 0
  · simp [h0]
  have ex0 : e x ≠ 0 := by simpa using h0
  have e1 := E.F.valued_eq_exp_neg_ord₂ (Units.mk0 x h0)
  have e2 := E.F.valued_eq_exp_neg_ord₂ (Units.mk0 (e x) ex0)
  simp only [Units.val_mk0] at e1 e2
  have e3 : E.F.od (Units.mk0 (e x) ex0) = E.F.od (Units.mk0 x h0) := by
    have := valuation_isSplitCompletionIso hs x
    rw [e1, e2, WithZero.exp_inj, neg_inj] at this; exact this
  have n1 : ‖x‖ = SymplecticTransfer.qv v ^ (-E.F.od (Units.mk0 x h0)) := SymplecticTransfer.norm_of_val v e1
  have n2 : ‖e x‖ = SymplecticTransfer.qv w ^ (-E.F.od (Units.mk0 (e x) ex0)) := SymplecticTransfer.norm_of_val w e2
  rw [n1, n2, e3, hq]
theorem splE_incl {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) (hf : fd h w = 1) :
    AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e :=
  of_splE hs (by rw [qv_eq_qv_placeUnder_pow_residueDegree h w, hf, pow_one, placeUnder_eq_of_splE hs])
theorem splE_aut {σ : k ≃+* k} {u v : AutomorphicTensorProduct.Pl k} {e} (hs : IsSplitCompletionIso σ.toRingHom u v e) : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := by
  refine of_splE hs ?_
  have ov := liesOver_of_completion_extends hs
  have : AutomorphicRepresentationsGL.Over σ u v := fun a => by rw [← ov]; exact Iff.rfl
  exact (this.residue_card_eq_of_over).symm
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem addChar_isSplitCompletionIso_incl {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) (b : (ptV k v).K) : ψv w (e b) = ψv v b := by
  have hv := placeUnder_eq_of_splE hs
  subst hv
  have t := WeilDeligneTheory.F.psi_tr (pointUnder_le h w) (e b)
  rw [WeilDeligneTheory.F.tr_eq (x := ptU h w) (y := ptV k' w) h hs] at t
  let _ := e.toRingHom.toAlgebra
  have hb : Function.Bijective (algebraMap (ptV k (und h w)).K (ptV k' w).K) := e.bijective
  have f1 : Module.finrank (ptV k (und h w)).K (ptV k' w).K = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId _ _) hb).toLinearEquiv.finrank_eq, Module.finrank_self]
  have tb : Algebra.trace (ptV k (und h w)).K (ptV k' w).K (e b) = b := by
    rw [show e b = algebraMap _ _ b from rfl, Algebra.trace_algebraMap, f1, one_smul]
  exact t.trans (congrArg _ tb)
theorem over_below (σ : k ≃+* k) (w : AutomorphicTensorProduct.Pl k) : AutomorphicRepresentationsGL.Over σ (below σ.toRingHom w) w := fun a => by
  rw [below_spec]; exact Iff.rfl
theorem below_aut_inj (σ : k ≃+* k) : Function.Injective (below σ.toRingHom : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := fun a b e => by
  have ha := (over_below σ a).eq
  have hb := (over_below σ b).eq
  rw [e] at ha
  exact (AutomorphicRepresentationsGL.plE σ).injective (ha.symm.trans hb)
theorem addChar_isSplitCompletionIso_aut {σ : k ≃+* k} {u v : AutomorphicTensorProduct.Pl k} {e : (ptV k u).K ≃+* (ptV k v).K} (hs : IsSplitCompletionIso σ.toRingHom u v e)
    (b : (ptV k u).K) : ψv v (e b) = ψv u b := by
  have hu : below σ.toRingHom v = u := below_of_ex hs
  have ps : WeilDeligneTheory.F.Std (K := k) (v := v) (ψv v) := WeilDeligneTheory.F.psi_std (ptV k v)
  have std : WeilDeligneTheory.F.Std (K := k) (v := u) ((ψv v).compAddMonoidHom e.toAddMonoidHom) := by
    refine ⟨fun y hy => ?_, fun a ha => ?_⟩
    · show ψv v (e y) = 1
      exact ps.1 _ ((le_of_eq (valuation_isSplitCompletionIso hs y)).trans hy)
    · show ψv v (e (algebraMap k (u.adicCompletion k) a)) = _
      have h2 : e (algebraMap k (u.adicCompletion k) a) = algebraMap k (v.adicCompletion k) (σ a) := hs.2 a
      rw [h2]
      refine (ps.2 (σ a) fun w hw => ?_).trans ?_
      · rw [(over_below σ w).val a]
        exact ha _ fun e' => hw (below_aut_inj σ (e'.trans hu.symm))
      · simp only [WeilDeligneTheory.F.eT, AddChar.coe_mk]
        rw [show σ a = σ.toRatAlgEquiv a from rfl, Algebra.trace_eq_of_algEquiv]
  have pu : WeilDeligneTheory.F.Std (K := k) (v := u) (ψv u) := WeilDeligneTheory.F.psi_std (ptV k u)
  have := pu.uniq std
  exact (DFunLike.congr_fun this b).symm
end BaseChangeAndInduction
end
end
