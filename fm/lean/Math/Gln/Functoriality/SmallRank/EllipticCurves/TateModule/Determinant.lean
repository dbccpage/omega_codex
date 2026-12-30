import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing
open scoped Classical Pointwise
noncomputable section
namespace EllipticTateModule
open GoodReductionValuationRing TorsionKernelCardinality
namespace TorsionKernelCardinality
variable {O : ValuationSubring Qb} {P : Ideal Zb} {g : G}
def fo (hm : P.IsMaximal) (h : IsValuationRingOf O P) (hg : g ∈ Dec P) : O →+* O :=
  ((g : Qb →+* Qb).comp O.subtype).codRestrict O fun x => (smul_mem_valuationSubring_iff hm h (by rwa [mem_Dec.1 hg])).2 x.2
theorem exs (hm : P.IsMaximal) (h : IsValuationRingOf O P) (hg : g ∈ Dec P) :
    ∃ σ : ResidueField O →+* ResidueField O, ∀ a, th h (g • a) = σ (th h a) := by
  have : IsLocalHom (fo hm h hg) := ⟨fun x hx => by
    have := hx.map (fo hm h (inv_mem hg))
    rwa [show fo hm h (inv_mem hg) (fo hm h hg x) = x from Subtype.ext (g.symm_apply_apply x)] at this⟩
  exact ⟨ResidueField.map (fo hm h hg), fun a => rfl⟩
end TorsionKernelCardinality

theorem tateDeterminantCyclotomic_of_chebotarev (hCh : CharactersWithLocalConditions.Chebotarev) (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hT : T.TateModuleGoodReduction) : T.TateDeterminantCyclotomic := by
  intro l hl k W e ρ hW hρ g hg
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨-, -, -, tx, tl⟩ := hX k W hW
  have n0 := pow_ne_zero n hl.out.ne_zero
  obtain ⟨hh, -, hd, -⟩ := (tl l).2 e ρ hρ
  have := fd_sup (tx _ n0).1 (fd_cyc n0.bot_lt)
  obtain ⟨N, fN, le, nN⟩ := exists_normal (tf k W (l ^ n) ⊔ cyc (l ^ n))
  have kN : k ≤ N := (le_sup_left.trans le_sup_left).trans le
  obtain ⟨B, hB'⟩ := (hB k W hW).1
  obtain ⟨P, hP, off, -, φ, hφ, hs⟩ := hCh k N fN ⟨kN, fun g _ => nN g⟩ g hg (insert l (B.filter Nat.Prime))
    (by simp +contextual [hl.out])
  obtain ⟨a, ha⟩ := hB' P hP fun p h h' => off p (by simp [h, h'])
  have lP := off l (by simp)
  obtain ⟨s, rfl⟩ : ∃ s, g = φ * s := ⟨φ⁻¹ * g, by simp⟩
  rw [inv_mul_cancel_left] at hs
  have sk := Gal_anti kN hs
  have h1 : PadicInt.toZModPow n (ρ s).val.det = 1 := by
    have : (PadicInt.toZModPow n).mapMatrix ((ρ s).val - 1) = 0 := Matrix.ext fun i j => by
      have := Ideal.mem_span_singleton.2 ((hd n s sk).1 (Gal_anti (le_sup_left.trans le) hs) i j)
      rwa [← PadicInt.ker_toZModPow] at this
    rw [RingHom.map_det, sub_eq_zero.1 ((map_sub _ _ _).symm.trans this), map_one, Matrix.det_one]
  have h2 : PadicInt.toZModPow n (cyclotomicCharacter Qb l s.toRingEquiv).val = 1 := by
    rw [cyclotomicCharacter.toZModPow]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ l ^ n = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    rw [← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ hz, pow_one]
    exact mem_Gal_cyc.1 (Gal_anti (le_sup_right.trans le) hs) _ hz
  have h3 : ((cyclotomicCharacter Qb l φ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = normOfPlaceUnder k P :=
    Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective ((LocalLiftingRing.B.eps_frob hP lP hφ).trans (by simp; rfl)))
  rw [hh φ hφ.1 s sk, Units.val_mul, Matrix.det_mul, map_mul, h1, ((hT l k W e ρ P a hW hρ hP ha lP).2 φ hφ).2.1,
    show (φ * s).toRingEquiv = φ.toRingEquiv * s.toRingEquiv from rfl, map_mul, Units.val_mul, map_mul, h2, h3]

theorem ordinaryUnramifiedQuotient_of_reduction (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (h1 : T.N1) (h2 : T.N2) (hO : T.ORD) (_hA : T.TA)
    (hX : T.TateModuleExistence) : T.OrdinaryUnramifiedQuotient := by
  intro p hp k W b ρ P a hW hρ hm h pP pa
  obtain ⟨O, C, W', h, hC, hG, ha⟩ := h
  have := hW.fd
  obtain ⟨f, f0, hf⟩ := card_pow hW.fd hm hp.out pP
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (th h), th0]; exact pP)
  have := O.isAlgClosed_residueField
  obtain ⟨e, -, he⟩ := (hP _ Qb W).2 C _ rfl
  let F := iterateFrobenius (ResidueField O) p f
  have hFq : ∀ x, F x = x ^ normOfPlaceUnder k P := fun x => by rw [normOfPlaceUnder, hf]; rfl
  have R := hR _ _ _ _ _ _ _ hG
  let r : Pt W →+ Pt W' := (AddMonoidHom.mk' _ R.2.1).comp e.symm.toAddMonoidHom
  have key : ∀ g ∈ loc k P, ∀ σ : ResidueField O →+* ResidueField O, (∀ a, th h (g • a) = σ (th h a)) →
      W'.map σ = W' ∧ ∀ Q, r (act W g Q) = pm W' W' σ (r Q) := fun g hg σ hσ => by
    have c := variableChange_map_gal_eq hC hg.2
    have w := weierstrassCurve_map_gal_eq hW hg.2
    have e1 : (C • W).map (g : Qb →+* Qb) = C • W := by rw [← map_variableChange, c, w]
    have hπ : ∀ x, O.valuation x ≤ 1 → rs O ((g : Qb →+* Qb) x) = σ (rs O x) := fun x hx =>
      residue_decomposition_smul hm h hg.1 σ hσ ((O.valuation_le_one_iff _).1 hx)
    refine ⟨map_reduction_eq hG _ σ e1 hπ, fun Q => ?_⟩
    obtain ⟨Q, rfl⟩ := e.surjective Q
    have : act W g (e Q) = e _ := (he _ w c Q).symm
    simp only [this, r, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
      AddMonoidHom.mk'_apply]
    refine reduction_map_comm_action hR hG _ σ e1 (fun x => ?_) hπ Q
    rw [O.valuation_le_one_iff, O.valuation_le_one_iff]
    exact smul_mem_valuationSubring_iff hm h (by rwa [mem_Dec.1 hg.1])
  have fr := fun φ (hφ : IsFrob k P φ) (a : Zb) => show th h (φ • a) = F (th h a) by
    rw [hFq, ← map_pow, ← sub_eq_zero, ← map_sub, th0]; exact hφ.2 a
  obtain ⟨φ₀, hφ₀⟩ := WeilDeligneTheory.ex_frob k P
  have wF := (key _ (WeilDeligneTheory.frob_loc hφ₀) F (fr _ hφ₀)).1
  obtain ⟨qd, -, cd⟩ := h2 _ p f _ W' F a hp.out f0 hf hFq wF R.1 ha
  obtain ⟨Fi, Fa, -⟩ := (hP _ _ W').1 F W' wF.symm
  have dv := (h1 _ W' p R.1 hp.out.ne_zero).1
  have c1 : Nat.card {Q : Pt W' // p • Q = 0} = p := by
    let F' := AddMonoidHom.mk' _ Fa
    have : ∀ Q, a • Q + (-1 : ℤ) • pm W' W' F Q = 0 ↔ p ^ f • Q = 0 := fun Q => by
      rw [← map_eq_zero_iff F' Fi, map_add, map_zsmul, map_zsmul, ← hf, eq_neg_of_add_eq_zero_right (qd Q)]
      simp only [F', AddMonoidHom.mk'_apply, neg_smul, one_smul, sub_eq_add_neg, neg_add_rev, neg_neg]
    have c := (cd a (-1) pa).1
    simp only [this, TorsionKernelCardinality.card_pow dv] at c
    refine Nat.pow_left_injective (by omega : f ≠ 0) (Nat.cast_injective (R := ℤ) (c.trans ?_))
    rw [hf]; ring
  obtain ⟨t, ht⟩ := ex_t dv c1
  obtain ⟨Q, hQ, rQ⟩ := hO _ _ _ _ _ _ _ p hp.out (by exact_mod_cast hp.out.ne_zero) hG (fun z => by
    obtain ⟨x, rfl⟩ := residue_surjective z
    exact ⟨x, (O.valuation_le_one_iff _).2 x.2, dif_pos x.2⟩) c1 1 (t 1) (by rw [pow_one, ht.succ, ht.zero])
  obtain ⟨X, hx⟩ := ht.tri hρ.1 r ⟨e Q, by rw [← map_nsmul, hQ, map_zero], by simpa [r] using rQ⟩
  have main := fun g (hg : g ∈ loc k P) σ hσ => hx (AddMonoidHom.mk' _ ((hX k W hW).1 g hg.2))
    (AddMonoidHom.mk' _ ((hP _ _ W').1 σ W' (key g hg σ hσ).1.symm).2.1) (ρ g) (key g hg σ hσ).2 (hρ.2 g hg.2)
  refine ⟨X, fun g hg => ?_, fun g hg => ht.one fun n => ?_, fun φ hφ =>
    ht.quad _ (main φ (WeilDeligneTheory.frob_loc hφ) F (fr φ hφ)).2 a _ qd⟩
  · obtain ⟨σ, hσ⟩ := exs hm h hg.1
    exact (main g hg σ hσ).1
  · exact (pointMap_id₃ _).symm.trans ((main g ⟨Ine_le_Dec P hg.1, hg.2⟩ (RingHom.id _) fun a => by
      rw [RingHom.id_apply, ← sub_eq_zero, ← map_sub, th0]; exact hg.1 a).2 n)
end EllipticTateModule
