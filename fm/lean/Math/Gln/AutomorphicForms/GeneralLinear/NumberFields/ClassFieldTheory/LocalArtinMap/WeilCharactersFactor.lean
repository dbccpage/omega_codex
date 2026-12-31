import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.ReciprocityLaws
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.IntermediateWeilGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Existence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PlaceOfEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.WeilForms (IC Unram heckeCharacterSystem s_hecke)
open GeneralLinearForms.WeilForms.Hecke (eta up exists_eta characterAt_iff unram_ae prime_eq)
open GaussianFoundations.Ideles (primeClass atFin fin pnorm)

namespace LocalArtinMap₄
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p}

theorem transfer {G H A : Type} [Group G] [Finite G] [Group H] [CommGroup A] (i : H →* G) (inj : Function.Injective i) (μ : H →* A) :
    ∃ τ : G →* A, ∀ h, (∀ q ∉ i.range, ∀ (r : ℕ) h', i h' = q⁻¹ * i h ^ r * q → μ h' = 1) → τ (i h) = μ h := by
  let E := MonoidHom.ofInjective inj
  refine ⟨(μ.comp E.symm.toMonoidHom).transfer, fun h a => ?_⟩
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel (Subgroup.zpowers (i h)) (G ⧸ i.range)))
  have fix : i h • ((1 : G) : G ⧸ i.range) = (1 : G) := QuotientGroup.eq.2 (by simp)
  have mem (c : G ⧸ i.range) : c.out ∈ i.range ↔ c = (1 : G) := by rw [← c.out_eq', QuotientGroup.eq, mul_one, inv_mem_iff, c.out_eq']
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  refine (Finset.prod_eq_single_of_mem ⟦((1 : G) : G ⧸ i.range)⟧ (Finset.mem_univ _) fun c _ n =>
    a c.out.out (fun m => n (c.out_eq.symm.trans (congrArg _ ((mem _).1 m)))) _ _ (MonoidHom.apply_ofInjective_symm inj _)).trans ?_
  obtain ⟨⟨_, k, rfl⟩, e⟩ := Quotient.mk_out (s := MulAction.orbitRel (Subgroup.zpowers (i h)) (G ⧸ i.range)) (1 : G)
  replace e := e.symm.trans (zpow_mem (MulAction.mem_stabilizer_iff.2 fix) k)
  obtain ⟨q, hq⟩ := (mem _).2 e
  refine (congrArg μ (E.symm_apply_eq.2 (Subtype.ext ?_ : _ = E (q⁻¹ * h * q)))).trans (by simp)
  simp [E, MonoidHom.ofInjective_apply, hq, e, Function.minimalPeriod_eq_one_iff_isFixedPt.2 fix]

theorem exists_artin [Footing] (h : PlaceOf t v) : ∃ a, IsArtinMap t v a ∧ Function.Surjective a ∧ ∀ w, ‖(a w).val‖ = ((p : ℕ) : ℝ) ^ (-WeilGroup.deg w.1) :=
  have := Main.Top.s_Ra_adelesLocallyCompact K
  have ⟨R, L⟩ := s_laws
  (s_artin K R p t v L h).1.imp fun _ a => ⟨isArtinMap L h a.1, a.2⟩

theorem of_galois [Footing] {a : Weil t →ₜ* (kv v)ˣ} (ha : IsArtinMap t v a) {N : Type} [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (l : Gal(N/K) →* ℂ) {e : N →+* PadicAlgCl p}
    (he : e.comp (algebraMap K N) = t) : ∃ ξ : (kv v)ˣ →ₜ* Circle, ∀ w σ, (∀ x, e (σ x) = w.1 • e x) → (ξ (a w) : ℂ) = l σ := by
  obtain ⟨R, L⟩ := s_laws
  obtain ⟨χ, c, -⟩ := (lawsAt L t).galois N l
  obtain ⟨χ, rfl⟩ := exists_eta c.1
  exact ⟨loc v χ, fun w σ s => (cu_eta_eq_loc ..).symm.trans (ha.2 N l _ e w σ c he s)⟩

theorem descend [Footing] {E : Type} [Field E] [NumberField E] [Algebra K E] {t' : E →+* PadicAlgCl p} (ht : t'.comp (algebraMap K E) = t) (le : Weil t ≤ Weil t') {v' : Pl E}
    {a : Weil t →ₜ* (kv v)ˣ} (ha : IsArtinMap t v a) {a' : Weil t' →ₜ* (kv v')ˣ} (ha' : IsArtinMap t' v' a') {ξ' : (kv v')ˣ →ₜ* Circle} (f : IsOfFinOrder ξ') :
    ∃ ξ : (kv v)ˣ →ₜ* Circle, ∀ w, ξ (a w) = ξ' (a' ⟨w, le w.2⟩) := by
  have := Main.Top.s_Ra_adelesLocallyCompact E
  choose pl hp using PlaceOfEmbedding₆.place (K := E) (p := p)
  obtain ⟨χ, o, rfl, z⟩ := grunwald_one (Finset.univ.image pl) f
  obtain ⟨M, _, _, _, _, μ, _, c⟩ := takagi o
  let _ := ((algebraMap E M).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E M := .of_algebraMap_eq' rfl
  have := IsGalois.tower_top_of_isGalois ℚ K M
  obtain ⟨τ, hτ⟩ := transfer (MonoidHom.mk' (AlgEquiv.restrictScalars K) fun _ _ => rfl : Gal(M/E) →* Gal(M/K)) (AlgEquiv.restrictScalars_injective K) μ.toHomUnits
  obtain ⟨e, rfl⟩ := exists_extension t' M
  obtain ⟨ξ, hξ⟩ := of_galois ha ((Units.coeHom ℂ).comp τ) (e := e) ht
  refine ⟨ξ, fun w => Circle.ext ?_⟩
  obtain ⟨σ, s⟩ := exists_restriction rfl ⟨w, le w.2⟩
  rw [hξ w (σ.restrictScalars K) s, ← cu_eta_eq_loc, ha'.2 M μ _ e _ σ c rfl s]
  refine congrArg Units.val (hτ σ fun q n r σ' k => Units.ext ?_)
  have y : Twisted.ActsAs₂ (e.comp q) ((w.1, 1) ^ r) σ' := fun x => by
    refine .trans (congrArg e ?_) (Twisted.AsaiFrobeniusLemmas.lies_pow (g := (w.1, 1)) (σ := σ.restrictScalars K) s r (q x))
    exact DFunLike.congr_fun (eq_inv_mul_iff_mul_eq.1 (k.trans (mul_assoc ..))) x
  obtain ⟨b, hb, -⟩ := exists_artin (hp ((e.comp q).comp (algebraMap E M)))
  refine (hb.2 M μ _ _ ⟨_, Twisted.AsaiFrobeniusLemmas.lies_mem y⟩ σ' c rfl y).symm.trans ?_
  rw [cu_eta_eq_loc, z _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) fun u => n ?_]
  · rfl
  obtain ⟨w', m⟩ := ((s_fields E p _).2.1 _ v' ha'.1).1 (u ▸ hb.1)
  subst ht
  have := mem_weil.1 (le (mem_weil (w := w').2 fun x => (DFunLike.congr_fun m (algebraMap K E x)).trans (congrArg e (q.commutes x))))
  exact ⟨{ q with commutes' := fun x => e.injective ((DFunLike.congr_fun m x).symm.trans (this x)) }, rfl⟩

theorem isOpen_weil : IsOpen (Weil t : Set (WeilGroup p)) := (Uniq.isOpen_embeddingStabilizer t).preimage (f := fun w => (w, 1)) (by fun_prop)

theorem of_finite [Footing] {a : Weil t →ₜ* (kv v)ˣ} (ha : IsArtinMap t v a) {l : Weil t →ₜ* Circle} (o : IsOpen {w | l w = 1}) (f : IsOfFinOrder l) : ∃ ξ : (kv v)ˣ →ₜ* Circle, ∀ w, ξ (a w) = l w := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  replace hn (w) : l w ^ n = 1 := (pow_apply l n w).symm.trans (DFunLike.congr_fun hn w)
  have : NeZero n := ⟨n0.ne'⟩
  have : Finite l.toMonoidHom.range := .of_injective (fun z => (⟨Circle.toUnits z, by
    obtain ⟨_, w, rfl⟩ := z
    exact (map_pow ..).symm.trans ((congrArg _ (hn w)).trans (map_one _))⟩ : rootsOfUnity n ℂ)) fun _ _ e => Subtype.ext (Circle.ext (congrArg (·.1.1) e))
  obtain ⟨_, -, F⟩ := s_fields K p t
  obtain ⟨N, _, _, _, _, e, he, le⟩ := (F _ (Subgroup.map_subtype_le l.toMonoidHom.ker)).1 (isOpen_weil.isOpenMap_subtype_val _ o)
    ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨E, hE, s, su, hs⟩ := (F _ le_rfl).2 N e he (le.trans (Subgroup.map_subtype_le _))
  have k : s.ker ≤ l.toMonoidHom.ker := fun w hw => by
    obtain ⟨u, hu, e'⟩ := le (mem_weil.2 fun x => (hs w x).symm.trans (by rw [hw]; rfl))
    exact Subtype.ext e' ▸ hu
  obtain ⟨v', h'⟩ := PlaceOfEmbedding₆.place (e.comp (algebraMap E N))
  obtain ⟨a', ha', su', -⟩ := exists_artin h'
  obtain ⟨ξ', x⟩ := of_galois ha' (Circle.coeHom.comp (s.liftOfSurjective su ⟨_, k⟩)) rfl
  have y (w : Weil t) : ξ' (a' ⟨w, hE.ge w.2⟩) = l w := Circle.ext ((x _ _ (hs w)).trans (congrArg Subtype.val (s.liftOfRightInverse_comp_apply _ _ ⟨_, k⟩ w)))
  obtain ⟨w, hw⟩ := su' (unif v')
  exact (descend (E := E) he hE.ge ha ha' (finOrder_local (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, by rw [← hw, y ⟨w, hE.le w.2⟩, hn]⟩))).imp fun ξ b w => (b w).trans (y w)

end LocalArtinMap₄
open LocalArtinMap₄

theorem s_onto [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_onto K := fun p t v h => by
  obtain ⟨a, ha, s, n⟩ := exists_artin h
  refine ⟨⟨a, ha, fun _ b => artin_unique b ha⟩, fun _ b => artin_unique ha b ▸ ⟨s, n, fun l => ?_⟩⟩
  obtain ⟨w, hw⟩ := s (unif v)
  obtain ⟨y, hy⟩ := exists_nrm (v := v) (l w)
  have c : IsCompact ((WeilGroup.inertia p).subgroupOf (Weil t) : Set (Weil t)) :=
    (Subgroup.isClosed_of_isOpen _ isOpen_weil).isClosedEmbedding_subtypeVal.isCompact_preimage QuaternionForms.Local.Fields.isCompact_inertia
  have o : IsOpen ((WeilGroup.inertia p).subgroupOf (Weil t) : Set (Weil t)) := QuaternionForms.Local.Fields.isOpen_inertia.preimage continuous_subtype_val
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  obtain ⟨ξ, e⟩ := of_finite ha (small c o _).1 (finOrder c o (g := w) (l := l / (loc v (nrm K y)).comp a) (fun x => (exists_zpow (a x)).imp fun j u => by
    rw [← hw, ← map_zpow, ← map_div] at u
    exact QuaternionForms.Local.Fields.mem_inertia.2 (neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (by positivity) p1.ne').1 ((n _).symm.trans u))))
    (by rw [show (l / (loc v (nrm K y)).comp a) w = 1 from div_eq_one.2 (hy.symm.trans (congrArg _ hw.symm))]; exact .one))
  exact ⟨ξ * loc v (nrm K y), ContinuousMonoidHom.ext fun x => eq_div_iff_mul_eq'.1 (e x)⟩

end GeneralLinearForms.Deligne
