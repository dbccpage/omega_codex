import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.ConjugateElement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceUniqueness.Chebotarev
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands CommonElement ClosureIdentification Induction₄ ConjugateElement ProductFormulaTraceTheory.LocalFrobenius
theorem functionFieldBaseChange_of_fundamentalIdentity : ProductFormulaTraceTheory.E1 → ProductFormulaTraceTheory.FieldOfCoverExists → InducedMatrixStatement → LC → K0 → Z1 → Z2 → BaseChangeAndInduction₃ := by
  intro e1 di _ lc k0 z1 z2 ka K _ _ _ _ l _ sq r hK hl hsq ka' K' _ _ _ _ _ _ _ sq' b f S hK' hsq' hS hb S'
  obtain ⟨p, hp⟩ := CharP.exists ka
  have pp := Fact.mk (CharP.char_is_prime ka p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have : CharP (Cl K') p := charP_of_injective_algebraMap (algebraMap K' _).injective p
  have : CharP ka' p := (algebraMap ka' K').charP (algebraMap ka' K').injective p
  have hl' : (l : ka') ≠ 0 := fun e => hl ((CharP.cast_eq_zero_iff ka p l).2 ((CharP.cast_eq_zero_iff ka' p l).1 e))
  have hB : ProductFormulaTraceTheory.IsFunctionFieldCharPrimeToEll l p ka K := ⟨pp.1, fun e => hl (by rw [e]; exact CharP.cast_eq_zero _ _), ‹_›, hp, hK⟩
  have E : LocalFrobeniusFacts p K := fun H h => (e1 l p ka K hB H h).2
  obtain ⟨a, -, ha⟩ := card ka p
  obtain ⟨a', a1, ha'⟩ := card ka' p
  obtain ⟨H, T, hH, c, tj, fx⟩ := setup (K := K) (K' := K')
  have := fi hH
  have bl : ∀ s, below s = (below (T.cm s)).comap (algebraMap K K') := fun s => by
    ext x; simp only [below, ValuationSubring.mem_comap, T.mem, tj]
  have bw : ∀ (W : P ka' K') s, below (T.cm s) = W.1 → below s = (b W).1 := fun W s e => by rw [bl, e, (hb W).1]
  have hf : ∀ W, a' * W.deg = a * (b W).deg * f W := fun W => Nat.pow_right_injective pp.1.two_le (by
    simpa only [pow_mul, ← ha, ← ha'] using (hb W).2)
  have mS : ∀ W : P ka' K', W.1 ∈ S' ↔ (b W).1 ∈ S := fun W => by rw [← (hb W).1]; rfl
  have hS' : S'.Finite := (T.fin E hH hS).subset fun W hW => by
    obtain ⟨o, rfl⟩ := T.up W
    exact ⟨_, by rw [bl]; exact hW, rfl⟩
  refine ⟨fun A cu => ?_, fun A' cu un => ?_⟩
  · obtain ⟨σ, ok, rt⟩ := (lc ka K l sq r hK hl hsq).1 S A hS cu
    obtain ⟨z, hz, e⟩ := z1 ka K l sq r hK hl hsq 1 (fun _ => r) (fun _ => σ) fun _ => ok
    obtain ⟨m, m1, hm⟩ := pw H hH z
    obtain ⟨g, hg⟩ := T.ex hm
    refine z2 ka' K' l sq' r hK' hl' hsq' S' _ _ g hS' ((T.pos g).2 (hg ▸ pos_pow hz m1)) ?_ fun W hW =>
      T.bc hK hK' ha a1 ha' σ (b W) W (bw W) (hf W) (rt _ (mt (mS W).2 hW))
    change HasFiniteOrderEigenvalues (σ.ρ (T.i g).1)
    rw [hg, map_pow, e 0, one_pow]; exact hasFiniteOrderEigenvalues_one
  obtain ⟨σ, ok, rt⟩ := (lc ka' K' l sq' r hK' hl' hsq').1 S' A' hS' cu
  obtain ⟨z, hz, e⟩ := z1 ka' K' l sq' r hK' hl' hsq' 1 (fun _ => r) (fun _ => σ) fun _ => ok
  have pl : ∀ s, s ≠ ⊤ → ∃ W : P ka' K', below (T.cm s) = W.1 := fun s hs => ⟨⟨_, algebraMap_const_mem_valuationSubring₂ _, ValuationActionOrbits.below_ne_top (T.nt hs)⟩, rfl⟩
  have iz : ∀ g ∈ ProductFormulaTraceTheory.InertiaOff₂ S, g ∈ H := by
    rintro g ⟨s, hs, hg⟩
    obtain ⟨W, hW⟩ := pl s hs.1
    obtain ⟨gen, K1, om, wd⟩ := FunctionFieldLFunctionRoots.weilDifferentialExists_holds FunctionFieldLFunctionRoots.base_holds ka K hK
    obtain ⟨t, ht⟩ := wd.2.2.1 (b W)
    have u := uf T fx W hW (un W (fun h => hs.2 (bw W s hW ▸ (mS W).1 h)) t ht)
    rw [tj] at u
    exact unr hB hH hs.1 ((_root_.map_ne_zero _).2 fun e => B.Voc_unif_ne_zero _ ht (by rw [(_root_.map_eq_zero _).1 e, map_zero])) (uf (tid K) fixed_top_iff_exists_algebraMap (b W) (bw W s hW) ht) u hg
  have u : ∀ g : H, g.1 ∈ ProductFormulaTraceTheory.InertiaOff₂ S → σ.ρ (T.i.symm g) = 1 := by
    rintro g ⟨s, hs, hg⟩
    obtain ⟨W, hW⟩ := pl s hs.1
    exact (rt W fun h => hs.2 (bw W s hW ▸ (mS W).1 h)).1 _ hW _ ((T.inert _ _).2 (by simpa using hg))
  obtain ⟨w, hw, fo⟩ := exists_conj_hasFiniteOrderEigenvalues T e1 di k0 z1 hB hH hS σ c u hz (e 0)
  let ρ := σ.ρ.comp T.i.symm.toMonoidHom
  obtain ⟨n, U, u1, u2, u3⟩ := gal H hH ρ (σ.cont.comp c) (σ.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩)
  have nt : ∀ (V : P ka K) s, below s = V.1 → s ≠ ⊤ := fun V s hs t => V.2.2 (by rw [← hs, t]; rfl)
  have : ∀ V : P ka K, V.1 ∉ S → ∃ A, U.HasFrobeniusRootsAt V A := fun V hV => (existsUnique_trivialZeroRoots_of_unramified hK U V fun s hs g hg => u1 g fun x =>
    have m := inv_mul_mul_mem_inertia₂ (Z := S) ⟨s, ⟨nt V s hs, hs ▸ hV⟩, hg⟩ x
    ⟨iz _ m, u _ m⟩).exists
  choose! A hA using this
  refine ⟨A, z2 ka K l sq n hK hl hsq S A U w hS hw (u2 w fo) hA, fun V hV => ?_⟩
  obtain ⟨s, hs⟩ := ProductFormulaTraceTheory.RankOneTwistsMain.up1 V.1
  obtain ⟨d1, g, (rfl : g = _), d2⟩ := (tid K).degree_eq_and_exists_frobenius hK ha V s hs
  have cf : ProductFormulaTraceTheory.IsNormalizedPolynomialClassFunction H S (ProductFormulaTraceTheory.k1 (ez ρ)) := fun g hg => ⟨by rw [coeff_zero_eq_eval_zero]; exact Matrix.eval_charpolyRev, fun h hh => ⟨by
    rw [ProductFormulaTraceTheory.k1, ProductFormulaTraceTheory.k1, rev, rev, ez_apply_of_mem ρ hg, ez_apply_of_mem ρ (H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh)), ← charpoly_generalLinearGroup_conj (ρ ⟨g, hg⟩) (ρ ⟨h, hh⟩), ← map_inv, ← map_mul, ← map_mul]
    rfl, fun i => by
    rw [ProductFormulaTraceTheory.k1, ProductFormulaTraceTheory.k1, ez_apply_of_mem ρ hg, ez_apply_of_mem ρ (H.mul_mem hg hh), ← mul_one (ρ ⟨g, hg⟩), ← show ρ ⟨h, hh⟩ = 1 from u _ i, ← map_mul]
    rfl⟩⟩
  obtain ⟨F, hF, q⟩ := ProductFormulaTraceTheory.InducedLocalFactor.bij E (H := ⊤) isOpen_univ hH le_top (fun g h => iz g h.2) ⟨nt V s hs, hs ▸ hV⟩ cf ⟨_, trivial⟩ rfl
  rw [← u3, rev, (hA V hV).2 s hs _ d2, ← finprod_mem_coe_finset] at q
  have d0 := Nat.pos_of_ne_zero (frobeniusDegree_ne_zero E (H := ⊤) isOpen_univ (nt V s hs))
  choose o ho using fun W : P ka' K' => T.up W.1
  have bo : Set.BijOn o {W | b W = V} F := by
    refine ⟨fun W h => (hF _).2 ?_, fun W _ W' _ e => Subtype.ext (by rw [← ho, e, ho]), fun x hx => ?_⟩
    · obtain ⟨g, e⟩ := InfinitelyManyPlacesLemmas.conj s (o W).out (by rw [hs, bw W _ (ho W), h])
      exact ⟨g, trivial, e⟩
    · obtain ⟨g, -, e⟩ := (hF _).1 hx
      obtain ⟨W, hW⟩ := pl x.out (e ▸ act_ne g (nt V s hs))
      exact ⟨W, Subtype.ext (by rw [← bw W _ hW, ← e, below_act, hs]), (o W).out_eq.symm.trans ((mk_eq x).2 ((T.cj _ _).1 ((ho W).trans hW.symm)))⟩
  refine expand_injective d0 (q.trans ?_)
  refine Eq.trans ?_ ((expand (LadicAlgebraicClosure₂ l) (ProductFormulaTraceTheory.dg p ⊤ s)).toRingHom.toMonoidHom.map_finprod_mem (fun W => eu (A' W) (f W)) (bo.finite_iff_finite.2 F.finite_toSet)).symm
  refine (finprod_mem_eq_of_bijOn o bo fun W (h : b W = V) => ?_).symm
  obtain ⟨c1, g, c2, c3⟩ := T.degree_eq_and_exists_frobenius hK' ha' W _ (ho W)
  change expand _ _ _ = _
  have : ρ (T.i g)⁻¹ = σ.ρ g⁻¹ := by simp [ρ]
  rw [c1, ← c2, ProductFormulaTraceTheory.k1, ← Subgroup.coe_inv, ez_apply_of_mem ρ (T.i g)⁻¹.2, rev, this, (rt W fun t => hV (h ▸ (mS W).1 t)).2 _ (ho W) g c3, expand_eulerFactor, expand_eulerFactor, hf, d1, h, mul_one]
end PadicSections.G.PurityGeneralLinear
