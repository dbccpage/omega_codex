import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.ReciprocityMap
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.CyclotomicCharacter
noncomputable section
open scoped NumberField Classical
open Filter Topology WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.LT ClassFieldsTheory.LA WithZero IsDedekindDomain NumberField
open PadicHodge (Γ Qp)
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]

theorem ClassFieldTheory₂.eps_rat {x : WeilDeligneTheory.Pt} {j} {e : x.K →+* Qp p} (h : ClassFieldsTheory.T.Emb x j e) (hk : x.k = ⊥) {γ} {w : x.W} (h1 : w.1 = PadicHodge.res j γ) :
    ∃ m : ℤ, ep γ = e (weilReciprocityMap x w) * (p : Qp p) ^ m := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  obtain ⟨μ, m1, -⟩ := ex_mu hc h Ch_holds_ep
  have rat : ∀ a : x.k, ∃ r : ℚ, (r : x.k) = a := fun ⟨a, ha⟩ => by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 (hk ▸ ha)
    exact ⟨r, Subtype.ext (by simp)⟩
  have rk : Module.finrank ℚ x.k = 1 := by rw [hk]; exact IntermediateField.finrank_bot
  let χ : CharactersWithLocalConditions.Gal x.k →* (Qp p)ˣ := MonoidHom.toHomUnits ⟨⟨fun g => AutomorphyLiftingStatement.eps p g, GaloisComparison.eps_one p⟩, fun a b => WeilDeligneTheory.R.eps_mul' _ _⟩
  have cχ : Continuous χ := WeilDeligneTheory.R.cont_units (eps_cont.comp continuous_subtype_val)
  obtain ⟨c1, c2, -⟩ := (hecke' hc weil).spec x.k _ χ cχ
  have loc : ∀ v P hP ho (w : WW x.k P), (hecke x.k χ (WeilDeligneTheory.R.atF v (weilReciprocityMap ⟨x.k, x.fd, v, P, hP, ho⟩ w)) : Qp p) = AutomorphyLiftingStatement.eps p w :=
    fun v P hP ho w => by
      have := hP
      rw [WeilDeligneTheory.R.loc_rec hc cχ, WeilDeligneTheory.R.ext1_mem _ (weilGroup_le_loc w.2).2]; rfl
  have l1 : ∀ b, (hecke x.k χ (WeilDeligneTheory.R.atF x.v b) : Qp p) = μ b := fun b => by
    obtain ⟨w, rfl⟩ := rec_surj hc x b
    obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w.2).1
    rw [m1 γ w hγ.symm, loc x.v x.P x.max x.ov w, ← hγ, (PadicHodge.trans p).eps]
  have l2 : ∀ v, v ≠ x.v → ∀ b, (hecke x.k χ (WeilDeligneTheory.R.atF v b) : Qp p) = (Ideal.absNorm v.asIdeal : Qp p) ^ (-od b) := fun v hv b => by
    obtain ⟨P, hP, ho⟩ := exists_over x.k v
    obtain ⟨w, rfl⟩ := rec_surj hc ⟨x.k, x.fd, v, P, hP, ho⟩ b
    rw [loc, ord_weilReciprocityMap hc ⟨x.k, x.fd, v, P, hP, ho⟩, neg_neg, ← (weil.phi ⟨x.k, x.fd, v, P, hP, ho⟩).2.2.2]
    refine eps_W (fun hl => hv (HeightOneSpectrum.ext (Ideal.ext fun a => ?_))) w.2
    obtain ⟨j', hj⟩ := (PadicHodge.trans p).ex P hP hl
    obtain ⟨r, hr⟩ := rat a
    rw [← ho, ← x.ov]
    refine (hj _).trans (Iff.trans ?_ (h.1 _).symm)
    change ‖j' ((a : x.k) : CharactersWithLocalConditions.Qb)‖ < 1 ↔ ‖j ((a : x.k) : CharactersWithLocalConditions.Qb)‖ < 1
    simp [← hr]
  obtain ⟨r, r0, hr⟩ : ∃ r : ℚ, 0 < r ∧ x.v.valuation x.k r = Valued.v (weilReciprocityMap x w).1 := by
    obtain ⟨a, ha⟩ := x.v.valuation_surjective x.k (Valued.v (weilReciprocityMap x w).1)
    obtain ⟨r, rfl⟩ := rat a
    exact ⟨|r|, abs_pos.2 (by rintro rfl; simpa using ha.symm), by rcases abs_choice r with e | e <;> simpa [e] using ha⟩
  let u : x.kˣ := .mk0 r (Rat.cast_ne_zero.2 r0.ne')
  obtain ⟨S, hS⟩ := WeilDeligneTheory.R.exists_finset_ideleComponent_mem_units₂ (WeilDeligneTheory.principalIdele₄ _ u)
  have hS' : ∀ v ∉ insert x.v S, od (evI v (WeilDeligneTheory.principalIdele₄ _ u)) = 0 := fun v hv => hS v fun h => hv (Finset.mem_insert_of_mem h)
  have key := congrArg Units.val <| WeilDeligneTheory.R.prod_formula (μ := hecke x.k χ) c1 (insert x.v S) (a := WeilDeligneTheory.principalIdele₄ _ u)
    (LocalGlobalTorsion.T.CyclotomicInertia.hecke_pos hc cχ _ fun v => show 0 < InfinitePlace.embedding_of_isReal v.2 (r : x.k) by simpa)
    fun v hv => Units.ext (by simp [l2 v fun e => hv (by simp [e]), hS' v hv])
  have pf := congrArg (fun z : ℚ => (z : Qp p)) (prod_f u _ hS')
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_insert_self _ _)] at key pf
  simp only [c2, Units.val_one, Units.val_mul, l1, Units.coe_prod] at key
  rw [Finset.prod_congr rfl fun v hv => l2 v (Finset.ne_of_mem_erase hv) _] at key
  rw [show (u : x.k) = algebraMap ℚ _ r from rfl, Algebra.norm_algebraMap, rk, pow_one, abs_of_pos r0] at pf
  obtain ⟨-, -, f, -, -, -, hq, -⟩ := LocalCoefficients.Gal.lt_char h
  rw [← (weil.phi x).2.2.2, hq] at pf
  push_cast at pf
  have eb : e (evI x.v (WeilDeligneTheory.principalIdele₄ _ u)) = r := show e (algebraMap x.k x.K r) = _ by simp
  have vb : Valued.v (evI x.v (WeilDeligneTheory.principalIdele₄ _ u)).1 = Valued.v (weilReciprocityMap x w).1 := (val_alg x.v _).trans hr
  generalize evI x.v (WeilDeligneTheory.principalIdele₄ _ u) = b at key pf eb vb
  obtain ⟨w', hw'⟩ := rec_surj hc x (weilReciprocityMap x w / b)
  obtain ⟨δ, hδ⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w'.2).1
  have := LocalGlobalTorsion.T.CyclotomicInertia.cyclotomicChar_eq_localReciprocity_on_inertia hc h hk ((h.1 _).2 (by simpa [← cC_norm (l := p)] using PadicHodge.norm_p_lt (p := p))) hδ.symm
    ((weil.ker x w' w'.2).1.1 (by rw [← exp_eq_one, ← rec_val hc, hw']; simp [vb]))
  refine ⟨f * -od b, ?_⟩
  rw [← m1 γ w h1, ← eq_div_iff_mul_eq'.1 hw', map_mul, m1 δ w' hδ.symm, this, Units.val_mul, map_mul, eb, zpow_mul, zpow_natCast, mul_assoc]
  congr 1
  rw [← mul_eq_one_iff_eq_inv₀ (Rat.cast_ne_zero.2 r0.ne')] at pf
  linear_combination -μ b * pf - r * ((p : Qp p) ^ f) ^ (-od b) * key

theorem Model.eps_eq_norm (X : Model K) {g : K.fixingSubgroup} {a : Kˣ} (h : (g, a) ∈ X.R) :
    ∃ m : ℤ, ep g.1 = algebraMap ℚ_[p] _ (Algebra.norm ℚ_[p] (a : K)) * (p : Qp p) ^ m := by
  obtain ⟨w, w1, w2⟩ := X.mem_R.1 h
  obtain ⟨y, hk, hl⟩ : ∃ y : WeilDeligneTheory.Pt, y.k = ⊥ ∧ y.IsLocalExtension X.x := ⟨ptP ⊥ inferInstance X.x.P X.x.max, rfl, bot_le, rfl⟩
  obtain ⟨e, he⟩ := exists_emb (y := y) (j := X.j) (hl.2 ▸ X.emb.1)
  let w' : y.W := ⟨w, ((weil.sub y X.x hl).1.le w.2).1⟩
  refine (ClassFieldTheory₂.eps_rat he hk (w := w') w1).imp fun m h => h.trans (congrArg (· * _) ?_)
  let Y : Model (⊥ : IntermediateField ℚ_[p] (Qp p)) := ⟨y, X.j, e, he, by
    rw [((PadicHodge.trans p).op _ _ _ he.1 y.fd).2.1, hk, CharactersWithLocalConditions.Gal]; simp⟩
  obtain ⟨E, hE⟩ : ∃ E : y.K ≃+* ℚ_[p], ∀ b, algebraMap _ _ (E b) = e b := ⟨Y.E.trans (IntermediateField.botEquiv _ _).toRingEquiv,
    fun b => congrArg Subtype.val ((IntermediateField.botEquiv ℚ_[p] (Qp p)).symm_apply_apply (Y.E b))⟩
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
  let _ := f.toAlgebra
  rw [rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity y X.x hl w' w rfl, localNorm_eq₂ hl.1 hf, ← hE, Algebra.norm_eq_of_equiv_equiv E X.E
    (RingHom.ext fun b => Subtype.ext ((hE b).trans (emb_comp he X.emb hl.1 hf b).symm)), E.apply_symm_apply,
    show X.E _ = a from Subtype.ext w2]

theorem Model.eps (X : Model K) {g : K.fixingSubgroup} {a : Kˣ} (h : (g, a) ∈ X.R) (U : Unif p K) {n : ℤ} (hn : ‖(a : K)‖ = ‖U.π‖ ^ n) :
    algebraMap (Qp p) ℂ_[p] (PadicHodge.epsL g.1) = algChar 1 (a : K) / ((p : ℂ_[p]) ^ U.f) ^ n := by
  obtain ⟨m, e⟩ := X.eps_eq_norm h
  replace e := congrArg (algebraMap (Qp p) ℂ_[p]) e
  rw [map_mul, map_zpow₀, map_natCast, ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings] at e
  have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have p0 : 0 < ‖(p : ℂ_[p])‖ := by simpa using hp.out.ne_zero
  have k := congrArg norm e
  rw [norm_algebraMap', show ‖ep g.1‖ = 1 from P.PadicPeriodWeights.norm_eq P.PadicPeriodWeights.isChar_eps K.fixingSubgroup_isOpen g.2, norm_mul, _root_.norm_prod,
    Finset.prod_eq_pow_card fun τ _ => norm_emb τ _, Finset.card_univ, AlgHom.card, hn, ← zpow_natCast, zpow_comm, zpow_natCast,
    eq_inv_of_mul_eq_one_left U.norm_pow, ← inv_pow, ← np, norm_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ p0.ne', eq_comm,
    zpow_eq_one_iff_right₀ p0.le PadicHodge.norm_p_lt.ne] at k
  exact e.trans (by simp [eq_neg_of_add_eq_zero_right k, algChar, zpow_mul, div_eq_mul_inv])

end ArtinSoluble.C.Rec
