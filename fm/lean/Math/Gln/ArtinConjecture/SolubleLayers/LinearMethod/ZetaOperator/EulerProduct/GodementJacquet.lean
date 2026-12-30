import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Form
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.GodementJacquet
namespace ArtinSoluble.L.Op.ZetaEulerProduct
open Z Filter Topology
variable {f : Form} {P : AutomorphicRepresentationsGL.Cusp f.K (Fin f.f.n)}

theorem euler_eq (h : f.IsCusp P) (w : RamanujanSelberg.Pl f.K) (s : ℂ) :
    (f.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = SymmetricPowerDeduction.Loc.ParameterLFactorInv (P.par (WeilDeligneTheory.ptV f.K w)) (s + f.x) := by
  obtain ⟨a, ε, r, L⟩ := Form.FC.llc.2.2.1
  obtain ⟨σ, iso, par⟩ := h.par L w
  obtain ⟨Φ, d⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  obtain ⟨M, e, c⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf w) (WeilDeligneTheory.ptV f.K w) (.refl _) ⟨fun _ => rfl, rfl⟩
  rw [((par _).2 (Form.FC.iso_refl _)).euler_spec d, WeilDeligneDictionary.Fin1.pLE _ M _ _ _ _ d, (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ M).2.2]
  replace iso : AutomorphicRepresentationsGL.IsIsomorphicRep (P.loc w) (RegularReciprocity.WeilDeligneComparison₂.underlyingRep₂ σ) := iso.elim fun e h => ⟨e.symm, fun g y => by rw [e.symm_apply_eq, h, e.apply_symm_apply]⟩
  obtain ⟨x, c'⟩ := M
  change x = _ at e; subst e
  obtain rfl : c' = .refl _ := c
  exact congrArg (SymmetricPowerDeduction.Loc.ParameterLFactorInv · _) (LocalCoefficients.Det.rec_iso (x := WeilDeligneTheory.ptV f.K w) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (LocalCoefficients.locF_holds _ _ P w).1.1 iso).symm

theorem entire {Φ : Set GQ} (type : ∀ g, g ∈ Φ ↔ Qb.conj * g ∉ Φ) (h : f.Critical Φ) {S : Set QPlace} (fin : (f.pl '' S).Finite) :
    ∃ F, f.IsBracket S ∅ F := by
  classical
  by_cases one : f.N = 1
  · obtain ⟨η, k, H⟩ := f.exists_isHecke one
    rw [H.isBracket_eq]
    refine ⟨_, C.Zeta.TateFactors.Gen.isEntireLGammaQuotient_bracket ⟨H.norm, C.Zeta.TateFactors.ne_abs H.alg fun τ e => ?_⟩ fin (by simp)⟩
    obtain ⟨g, rfl⟩ := C.Zeta.emb_onto f.K τ
    have (g : GQ) := h g (k (C.Zeta.emb f.K g)) ((H.weights _).ge (Finset.mem_singleton_self _))
    rw [C.Zeta.TateFactors.conj_emb, Pi.neg_apply, Pi.neg_apply, neg_inj] at e
    simpa only [← this, e, iff_not_self] using type g
  obtain ⟨P, hP⟩ := f.exists_isCusp
  let x := WeilDeligneTheory.ptV f.K
  have gp (v) := (WeilDeligneTheory.psi'.std (x v)).2
  have a (v) := RankinSelbergTheory.Main.sha f.K _ P v (WeilDeligneTheory.psi (x v)) f.f.pos (gp v).1 (gp v).2
  have b (v) := RankinSelbergTheory.Main.sha f.K 1 (AutomorphicRepresentationsGL.Hecke.one f.K).cusp v (WeilDeligneTheory.psi (x v)) one_pos (gp v).1 (gp v).2
  choose E D ε J using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (x v) _ 1 _ _ _ f.f.pos one_pos (a v).1 (b v).1 (gp v) (a v).2 (b v).2
  let eu (w) (s : ℂ) := (f.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s))
  have e (v) (s : ℂ) : (E v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-(s + f.x))) = eu v s :=
    (((LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 (x v)).pair _ 1 _ _ _ _ _ _ f.f.pos one_pos (a v).1 (b v).1 (gp v) (a v).2 (b v).2 (J v) _).1.trans <|
      (congrArg (SymmetricPowerDeduction.Loc.ParameterLFactorInv · _) ((congrArg _ (ArtinSatoTate.GodementJacquetFromRankinSelberg.one_par (x v))).trans ((LocalCoefficients.wlf.laws (x v)).tensorParameter_one _))).trans (euler_eq hP v s).symm
  obtain ⟨L, d, -, c, H⟩ := (RankinSelbergTheory.Main.ent f.K _ 1 P _ E D ε f.f.pos one_pos hP.1 (AutomorphicRepresentationsGL.Hecke.unitary_of _ (by simp [AutomorphicRepresentationsGL.Hecke.one])) J).1 fun _ h => one h.1
  obtain ⟨T, hT⟩ := fin.exists_finset_coe
  have ne (w) : ∀ᶠ s in atTop.comap Complex.re, eu w s ≠ 0 := by
    obtain ⟨V, p⟩ := f.exists_isPar w
    obtain ⟨Φ, d⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
    refine (((f.euler w).continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.2 ?_)).eventually_ne (by simp [p.eval_euler d])
    simp only [Complex.norm_natCast_cpow_of_pos (Form.FC.one_lt_q _).le]
    exact (tendsto_rpow_atBot_of_base_gt_one _ (Nat.one_lt_cast.2 (Form.FC.one_lt_q _))).comp (tendsto_neg_atTop_atBot.comp tendsto_comap)
  obtain ⟨c', -, ne⟩ := (atTop_basis_Ioi.comap _).eventually_iff.1 ((T.eventually_all.2 fun w _ => ne w).and (tendsto_comap.eventually_gt_atTop (c - f.x)))
  refine ⟨fun s => L (s + f.x) * ∏ w ∈ T, eu w s, .fun_mul (by fun_prop) (.fun_finset_prod fun w _ =>
    (f.euler w).differentiable.comp (differentiable_neg.const_cpow (.inl (Form.FC.q_ne _)))), c', fun s l => ?_⟩
  obtain ⟨z, p, q⟩ := H (s + f.x) (sub_lt_iff_lt_add.1 (ne l).2)
  simp only [e] at p
  refine ⟨_, (hasProd_subtype_iff_mulIndicator (s := (f.pl '' S)ᶜ) (f := fun v => (eu v s)⁻¹)).2
    ((p.mul (hasProd_subtype_iff_mulIndicator.1 (T.hasProd (eu · s)))).congr_fun fun v => ?_), by simp [q]⟩
  by_cases m : v ∈ T <;> simp [← hT, m, (ne l).1]

end ArtinSoluble.L.Op.ZetaEulerProduct
