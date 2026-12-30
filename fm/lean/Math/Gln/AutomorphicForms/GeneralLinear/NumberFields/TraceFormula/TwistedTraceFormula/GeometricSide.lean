import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TwistedClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HilbertNinetySemilocal

open NumberField RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.JacquetLanglandsSteinberg GeneralLinearForms.Main.Top TwistedConjugation₄
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc MatrixHilbertNinety)
open Module (finrank)
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (X : CyclicTwistData k K) [AdeleTopologyProperties k] [AdeleTopologyProperties K]

theorem s_geo (O : St_orb) (Cp : St_comp) (H : AdelicHilbertNinety X) (Ha : St_hasse X) : St_geo X := fun m hm C a hC => by
  have N := s_nu k (iwahori_eisenstein_cosets k) m hm ∅
  have N' := s_nu K (iwahori_eisenstein_cosets K) m hm ∅
  have := N.locallyCompactBorelGroups.1
  have := N'.locallyCompactBorelGroups.1
  have := cnt k (m := m)
  have := cnt K (m := m)
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  have r0 : 0 < finrank k K := (X.cyc 0).1.1
  obtain ⟨c₀, c0, hO⟩ := O (G k m) (G K m) Measure.haar Measure.haar (mp X.ι) C a inferInstance (everyPlace_unim_holds k m).1 inferInstance
    X.emb.1.generalLinearGroup_map hC
  obtain ⟨j, D, hj, eD, iD⟩ := exists_band_lintegral_eq k hm 1 one_pos
  obtain ⟨j', D', hj', eD', iD'⟩ := exists_band_lintegral_eq K hm (finrank k K) (Nat.cast_pos.2 r0)
  refine ⟨c₀ / finrank k K, div_ne_zero c0 (Nat.cast_ne_zero.2 r0.ne'), fun f f' mf mf' El hM => ?_⟩
  let I := {γ : GL (Fin m) k // Comp γ.val ∧ Irr K γ ∧ ∃ p, glInfiniteComponent (mp X.s p) = glInfiniteComponent p ∧ M1 (mp X.ι) (mp X.s) (finrank k K) C a f f' (rat γ) p}
  choose δ cδ nδ using fun γ : I => γ.2.2.2.elim fun p h => Ha m γ.1 p γ.2.1 γ.2.2.1 h.2.1 h.2.2.1 h.1
  have cs : Continuous (mp (m := m) X.s) := X.cs.1.generalLinearGroup_map
  have m1 : ∀ y : GL (Fin m) k, Measurable fun x => f (x⁻¹ * rat y * x) := fun y => mf.comp (Continuous.measurable (by fun_prop))
  have m2 : ∀ y : GL (Fin m) K, Measurable fun x => f' (x⁻¹ * rat y * mp X.s x) := fun y => mf'.comp (Continuous.measurable (by fun_prop))
  have i1 : ∀ (l y : GL (Fin m) k) t x, (rat l * realScalarOfLogDet k m t * x)⁻¹ * rat (l * y * l⁻¹) * (rat l * realScalarOfLogDet k m t * x) = x⁻¹ * rat y * x := fun l y t x => by
    have := (N.zz.2.2.2 (zr k (t / m)) (rat y)).symm.left_comm
    simp only [realScalarOfLogDet, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, this]
  have i2 : ∀ (l y : GL (Fin m) K) t x, (rat l * realScalarOfLogDet K m t * x)⁻¹ * rat (l * y * (mp (X.σ : K →+* K) l)⁻¹) * mp X.s (rat l * realScalarOfLogDet K m t * x) =
      x⁻¹ * rat y * mp X.s x := fun l y t x => by
    have := (N'.zz.2.2.2 (zr K (t / m)) (rat y)).symm.left_comm
    simp only [map_mul, twist_fixes_realCentral, s_rat]
    simp only [realScalarOfLogDet, map_inv, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, this]
  have key := hO _ _ (TwistedConjGroup (MonoidHom.id (GL (Fin m) k))) (TwistedConjGroup (mp (m := m) (X.σ : K →+* K))) I j j' D D' ((mp (algebraMap k K)).prodMap (MonoidHom.id _))
    (fun γ => TwistedConjGroup.mk _ γ.1) (fun γ => TwistedConjGroup.mk _ (δ γ)) (fun y x => f (x⁻¹ * rat ((TwistedConjGroup.mk _).symm y) * x)) (fun y x => f' (x⁻¹ * rat ((TwistedConjGroup.mk _).symm y) * mp X.s x))
    eD eD' (fun l => by rw [hj, hj', map_mul, e_rat, embedding_realCentral_eq_finrank_mul, one_mul]; rfl) m1 m2 (fun l y x => by rw [hj]; exact congrArg f (i1 l.1 y _ x))
    (fun l y x => by rw [hj']; exact congrArg f' (i2 l.1 y _ x))
    (fun p q l h => Subtype.ext (comp_eq Cp q.2.1 p.2.1 (conj_iff l.1 ((smul_iff _ _ _).1 h))).symm)
    (fun p q l h => Subtype.ext (map_inj _ (algebraMap k K).injective (comp_eq Cp (comp_map _ q.2.1) (comp_map _ p.2.1) (conj_iff l.1 (by
      rw [← nδ, ← nδ, ← N_tw, (smul_iff _ _ _).1 h])))).symm) ?_ ?_ ?_ ?_
  · change ∫⁻ g in D', ∑' y : GL (Fin m) K, f' (g⁻¹ * rat y * mp X.s g) ∂_ = c₀ * ∫⁻ x in D, ∑' y : GL (Fin m) k, f (x⁻¹ * rat y * x) ∂_ at key
    rw [iD _ (.tsum m1), iD' _ (.tsum m2), ENNReal.ofReal_one, one_mul, ENNReal.ofReal_natCast] at key
    · rw [ENNReal.coe_div (Nat.cast_ne_zero.2 r0.ne'), ENNReal.coe_natCast, ENNReal.div_eq_inv_mul, mul_assoc]
      exact ((congrArg _ key).symm.trans (ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.2 r0.ne') (ENNReal.natCast_ne_top _))).symm
    · exact fun l t x => (((Equiv.mulLeft l).trans (Equiv.mulRight (mp (X.σ : K →+* K) l)⁻¹)).tsum_eq _).symm.trans
        (tsum_congr fun y => congrArg f' (i2 l y t x))
    · exact fun l t x => (((Equiv.mulLeft l).trans (Equiv.mulRight l⁻¹)).tsum_eq _).symm.trans (tsum_congr fun y => congrArg f (i1 l y t x))
  · intro (y : GL (Fin m) k) x (h : f (x⁻¹ * rat y * x) ≠ 0)
    have ir := El.1 y x h
    obtain ⟨g, hg⟩ := Cp.conjugation₂ k m y ((charpoly_monic _).irreducible_of_irreducible_map _ _ ir)
    refine ⟨⟨g⁻¹ * y * g, hg, by rwa [Irr, ← charpoly_eq_of_isConj (conj_iff g rfl)], (hM _ hg).resolve_left fun z => h ?_⟩, (g, 1), (smul_iff _ _ y).2 rfl⟩
    simpa [mul_assoc] using z.1 ((rat g)⁻¹ * x)
  · intro (y : GL (Fin m) K) x (h : f' (x⁻¹ * rat y * mp X.s x) ≠ 0)
    obtain ⟨γ, g, c, ir, cm, n⟩ := exists_comp X Cp y (El.2 y x h)
    let p : I := ⟨γ, c, ir, (hM _ c).resolve_left fun z => h (z.2 _ (conj_iff ((rat g)⁻¹ * x) (by
      rw [nrm_tw, iter _ X.pow, N_rat, e_rat, ← n, N_tw]; simp [mul_assoc])))⟩
    obtain ⟨u, -, hu⟩ := tw_of_nrm (h90 matrix_hilbert_ninety _ (X.cyc m).1) (σ_A X γ) (commute_of_commute_comp Cp (comp_map _ c)) cm (cδ p) (n.trans (nδ p).symm)
    exact ⟨p, (g * u, 1), (smul_iff _ _ y).2 (by simpa [mul_assoc] using hu)⟩
  · intro p l'
    rw [smul_iff, stab X Cp p.2.1 (cδ p) (nδ p)]
    exact ⟨fun ⟨x, h, e⟩ => ⟨(x, l'.2), (smul_iff _ _ _).2 h, Prod.ext e rfl⟩, fun ⟨l, h, e⟩ => ⟨l.1, (smul_iff _ _ _).1 h, congrArg Prod.fst e⟩⟩
  · intro γ
    obtain ⟨c, -, p, -, cp, np, h1, h2⟩ := γ.2
    have ce := commute_of_commute_comp Cp (comp_map X.ι (comp_map (algebraMap k (Ad k)) c))
    obtain ⟨t, ct, ht⟩ := tw_of_nrm (H m) (s_e X (rat γ.1)) ce (δ := rat (δ γ)) (e_rat X γ.1 ▸ (cδ γ).map rat) cp (by rw [N_rat, nδ, np, e_rat])
    have e : ∀ g, (t * g)⁻¹ * rat (δ γ) * mp X.s (t * g) = g⁻¹ * p * mp X.s g := fun g => by simp [← ht, mul_assoc]
    refine ⟨t, fun l h => ce _ _ ct (Commute.map ?_ _), fun x c hc => (congrArg f' (e _)).trans (h1 x c hc), fun g h => h2 g (e g ▸ h)⟩
    have h' : l.1⁻¹ * γ.1 * l.1 = γ.1 := (smul_iff _ _ _).1 h
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h'
    rw [hj]
    exact (Commute.map h'.symm rat).mul_left (N.zz.2.2.2 _ _)

end GeneralLinearForms.TwistedTrace
