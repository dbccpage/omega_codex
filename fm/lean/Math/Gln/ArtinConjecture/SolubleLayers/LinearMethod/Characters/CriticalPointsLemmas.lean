import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderValues
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.GammaFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.PrincipalUnitPowers
noncomputable section
open Filter Topology
open PadicHodge (Qp)
namespace ArtinSoluble.C.Mix.AtZero
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {K : LimitField p} {T : Set (Place p)}
section
open P (toPadicComplex₂)
variable (fixed : IsFixedField K.toSubgroup) {χ : Z.Twist K} {χ₀ : GQ → ℂ_[p]} {k : GQ → ℤ}
include fixed
theorem algSeq' (hT : IsLevel K T) {S} (hS : Z.IsSetSeq T S) (hχ : Z.UnrOut T χ) (a : IsAlg B (fixedGrp K) χ₀ k) {ξ : K.toSubgroup → ℂ_[p]} {ξ' : ℕ → GQ → ℂ_[p]}
    {n : ℕ} (n0 : 0 < n) (pw : ∀ g, ξ g ^ n = 1) (ch : ∀ᶠ m in NatHyperfilter, Z.IsChar (fixedGrp K) .univ (ξ' m))
    (q : ∀ s (g : K.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, ξ' m (s m) = ξ g) (e : ∀ g, ξ g * χ₀ (toAbsoluteGalois p g) = toPadicComplex₂ (χ g).1) :
    IsAlgSeq B T χ k S fun m => ξ' m * χ₀ := by
  have hG := fieldSeq fixed
  have op := FixedSeq.isOpen_comap fixed
  have pw' : ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp K, ξ' m g ^ n = 1 := Z.los_eventually_forall fun s h => (q s ⟨_, (hG s).2 h⟩ rfl).mono fun m e => by rw [e, pw]
  have lim : ∀ s h, Tendsto (fun m => ξ' m (s m) * χ₀ (s m)) NatHyperfilter (𝓝 (toPadicComplex₂ (χ ⟨ofSeq p s, h⟩).1)) := fun s h => by
    rw [← e]; exact (tendsto_nhds_of_eventually_eq (q s _ rfl)).mul (lim_seq fixed (isChar a) h)
  have cst : ∀ᶠ m in NatHyperfilter, ∀ v, Place.ofQ p v ∈ T → v ∈ S m := by
    obtain ⟨r, v, mem, all⟩ := Zeta.Dist.exists_list op (S := {v | Place.ofQ p v ∈ T})
      ((hT.finite.preimage (f := Germ.const) fun _ _ _ _ => Germ.const_inj.1).subset (Set.image_subset_iff.2 fun v m => ⟨_, m, Place.char_ofSeq _⟩)) ⟨_, hT.2 (B.place_mem 1)⟩
    filter_upwards [hS.isFinPl hG hT.1, eventually_all.2 fun i => (hS fun _ => v i).1 (mem i)] with m f k w h
    obtain ⟨i, ⟨g, hg, rfl⟩, -⟩ := all w h
    exact f.1 g hg _ (k i)
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S m, ∀ g, g ∈ fixedGrp K ∧ g ∈ v.I → ξ' m g * χ₀ g = 1 := Z.los_eventually_forall fun v hv => Z.los_eventually_forall fun s hs => by
    have := lim s ((hG s).2 (hs.mono fun _ h => h.1))
    rw [hχ _ ((hS.not_mem v).2 hv) _ (Z.ofSeq_mem_I (hs.mono fun _ h => h.2)), Units.val_one, map_one] at this
    refine root_eq n0 ?_ this
    filter_upwards [pw', cst, hv, hs] with m x y hv hs
    have := congrArg (· ^ n) (e ⟨ofAbsGaloisRat p (s m), hs.1⟩)
    rw [hχ _ (mt (y _) hv) _ (Place.ofAbsGaloisRat_mem_I_ofQ.2 hs.2)] at this
    simpa [mul_pow, pw, x _ hs.1] using this
  refine ⟨hS, fun s h => (Ultra.HasLim.const _).of_sub (tendsto_sub_nhds_zero_iff.2 (lim s h)), ?_, n, n0, χ₀ ^ n, pw'.mono fun m k g h => by simp [mul_pow, k g h]⟩
  filter_upwards [ch, pw', unr] with m ch pw unr
  have b := (IsAlg.of_finite op ch n0 pw).mul a
  exact ⟨{ isChar b with unr := fun v n g x y => unr v n g ⟨x, y⟩ }, by rwa [zero_add] at b⟩

theorem exists_eta' {t : Typ B} (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) :
    ∃ η : Z.Twist K, IsPt T η ∧ (∀ g, toPadicComplex₂ (η g).1 = t.eta (toAbsoluteGalois p g)) := by
  have le : fixedGrp K ≤ t.k := fun g m => by simpa using hK _ m
  have a := ht.isEta.alg.res le (FixedSeq.isOpen_comap fixed)
  obtain ⟨μ, e, w⟩ := a.wt
  obtain ⟨f, cf, ef⟩ := exists_hom fixed (isChar a)
  replace e : ∀ g : K.toSubgroup, toPadicComplex₂ (μ (toAbsoluteGalois p g)).1 = f g := fun g => (e _ (mem_fixed fixed g)).trans (ef g).symm
  obtain ⟨η, k⟩ : ∃ η : Z.Twist K, ∀ g, η g = μ (toAbsoluteGalois p g) :=
    let η : K.toSubgroup →* (Qp p)ˣ := .mk' (fun g => μ (toAbsoluteGalois p g)) fun x y => Units.ext (toPadicComplex₂.injective (by rw [Units.val_mul, toPadicComplex₂.map_mul, e, e, e, map_mul]))
    ⟨⟨η, Continuous.of_coeHom_comp (f := η) (iso.comp_continuous_iff.1 (cf.congr fun g => (e g).symm))⟩, fun _ => rfl⟩
  simp only [← k, ef] at e
  refine ⟨η, ⟨fun w n g m => ?_, fun g => ?_⟩, e⟩
  · obtain ⟨v, x, hx, ev⟩ := Z.exists_ofSeq_mem_prime K w
    replace n : Place.ofSeq p v ∉ T := fun h => n (by simpa [← ev] using hT.stable _ (inv_mem hx) _ h)
    by_contra ne
    refine limSub_subset (U := fun m => (v m).I) (K.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun (map_continuous η) (continuous_const (y := 1)))).isClosed_compl ?_
      (show x * g * x⁻¹ ∈ limSub p _ by rw [← Place.I_ofSeq, ← ev, Place.mem_I_smul]; simpa [mul_assoc] using m)
      ⟨(⟨x, hx⟩ * g * ⟨x, hx⟩⁻¹ : K.toSubgroup), show η _ ≠ 1 by rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm], rfl⟩
    rintro s m ⟨⟨y, hg⟩, ne, rfl : y = ofSeq p s⟩
    refine ne (Units.ext (toPadicComplex₂.injective ((e _).trans ?_)))
    rw [Units.val_one, map_one]
    refine tendsto_nhds_unique (lim_seq fixed (isChar a) hg) (tendsto_nhds_of_eventually_eq ?_)
    have : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p := Ultrafilter.eventually_not.2 fun h => n (hT.2 ((Place.char_ofSeq v).trans (Germ.coe_eq.2 h)))
    filter_upwards [this, (fieldSeq fixed s).1 hg] with j x y
    exact ht.isEta.char.unr _ x _ (le y) (m j)
  · rw [← P.AtZero.nC, map_sub, map_one, e]; exact ht.isEta.pro _ (hK g g.2)

theorem exists_pow {S χ'} (h : IsAlgSeq B T χ k S χ') : ∃ χ₀, IsAlg B (fixedGrp K) χ₀ k ∧ ∃ n > 0, ∀ g, toPadicComplex₂ (χ g).1 ^ n = χ₀ (toAbsoluteGalois p g) ^ n := by
  obtain ⟨n, n0, c, e⟩ := h.const
  obtain ⟨m, ⟨-, a⟩, em⟩ := (h.alg.and e).exists
  obtain ⟨f, cf, ef⟩ := exists_hom fixed (isChar a)
  refine ⟨_, a, n, n0, congrFun (Continuous.ext_on (Dense.preimage (denseRange_ofSeq (p := p)) K.isOpen.isOpenMap_subtype_val)
    ((iso.continuous.comp (Units.continuous_val.comp χ.continuous)).pow n) ((cf.congr ef).pow n) ?_)⟩
  rintro ⟨g, hg⟩ ⟨s, rfl : _ = g⟩
  exact (algebraMap ℂ_[p] (𝕌 p)).injective ((map_pow _ _ _).trans (((h.lim s hg).pow n).unique ((Ultra.HasLim.const _).of_sub (tendsto_sub_nhds_zero_iff.2
    (((lim_seq fixed (isChar a) hg).pow n).congr' ((e.and ((fieldSeq fixed s).1 hg)).mono fun _ k => (em _ k.2).trans (k.1 _ k.2).symm))))))
end
open Z in
theorem exists_algSeq' (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) {χ : Twist K} (hχ : Z.UnrOut T χ) {χ₀ k}
    (a : IsAlg B (fixedGrp K) χ₀ k) {n : ℕ} (hn : 0 < n) (e : ∀ g, ((χ g : Qp p) : ℂ_[p]) ^ n = χ₀ (toAbsoluteGalois p g) ^ n) :
    ∃ S' χ', IsAlgSeq B T χ k S' χ' := by
  obtain ⟨S, hS⟩ := (AtZero.fieldSeq fixed).exists_setSeq hT.1
  obtain ⟨f, cf, ef⟩ := AtZero.exists_hom fixed (AtZero.isChar a)
  have f0 := fun g => ((Group.isUnit g).map f).ne_zero
  let ξ : K.toSubgroup →* ℂ_[p] := ⟨⟨fun g => P.toPadicComplex₂ (χ g).1 / f g, by simp⟩, fun _ _ => by simp [mul_div_mul_comm]⟩
  have pw : ∀ g, ξ g ^ n = 1 := fun g => (div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (f0 g))).2 (ef g ▸ e g))
  have c : Continuous ξ := (AtZero.iso.continuous.comp (Units.continuous_val.comp χ.continuous)).div cf f0
  obtain ⟨ξ', ch, q⟩ := exists_charSeq (S := .univ) (S' := fun _ => .univ) ξ
    ((IsLocallyConstant.iff_eventually_eq _).2 fun g => AtZero.root_eq hn (.of_forall pw) (c.tendsto g)) (by simp [UnrOut]) (AtZero.fieldSeq fixed) (by simp [IsSetSeq])
  exact ⟨S, _, AtZero.algSeq' fixed hT hS hχ a hn pw ch q fun g => by rw [← ef]; exact div_mul_cancel₀ _ (f0 g)⟩

theorem alg_of_pow (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) {χ ψ : Z.Twist K} {T' k} (h : ∃ S χ', IsAlgSeq B T' χ k S χ') (u : Z.UnrOut T ψ)
    {m : ℕ} (m0 : 0 < m) (e : ∀ g, ψ g ^ m = χ g ^ m) : ∃ S ψ', IsAlgSeq B T ψ k S ψ' := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨χ₀, a, n, n0, q⟩ := exists_pow fixed h
  refine exists_algSeq' fixed hT u a (mul_pos m0 n0) fun g => ?_
  rw [pow_mul, pow_mul', ← q, pow_right_comm _ n]; congr 1
  simpa [PadicComplex.coe_eq] using congrArg (P.toPadicComplex₂ ·.1) (e g)
end ArtinSoluble.C.Mix.AtZero

namespace ArtinSoluble.L.CharacterCase.CriticalPoints
open C C.Mix
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {K : LimitField p} (P : Places B K)

theorem exists_char {F : PField p} [FiniteDimensional ℚ_[p] F] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Rec.Ab F 𝒢)
    (χ : F.fixingSubgroup →ₜ* (Qp p)ˣ) (h : ∀ g, ‖(χ g).1 - 1‖ < 1) : ∃ ψ : Rec.Char p 𝒢, ∀ g, ψ (A.gal g) = χ g := by
  have := ArtinSoluble.P.PadicPeriodWeights.compactSpace F.fixingSubgroup_isOpen
  suffices le : A.gal.toMonoidHom.ker ≤ χ.toMonoidHom.ker by
    obtain ⟨ψ, e⟩ : ∃ ψ : 𝒢 →* (Qp p)ˣ, ∀ g, ψ (A.gal g) = χ g :=
      ⟨A.gal.toMonoidHom.liftOfSurjective A.gal_surj ⟨_, le⟩, A.gal.toMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
    exact ⟨⟨ψ, (A.gal.continuous.isClosedMap.isQuotientMap A.gal.continuous A.gal_surj).continuous_iff.2 (χ.continuous.congr fun g => (e g).symm)⟩, e⟩
  refine fun v (e : A.gal v = 1) => Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (not_lt.1 fun ε0 : 0 < ‖(χ v).1 - 1‖ => ?_)))
  let N : Subgroup (Qp p)ˣ := ⟨⟨⟨{x | ‖x.1 - 1‖ < ‖(χ v).1 - 1‖}, PointsOnArcs.near_mul (h v).le⟩, by simpa using ε0⟩, fun {x} (l : ‖x.1 - 1‖ < _) => show ‖x⁻¹.1 - 1‖ < _ by
    have : ‖x.1‖ = ‖(-1 : Qp p)‖ := IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_right (by simpa [sub_eq_add_neg] using l.trans (h v)))
    rwa [Units.val_inv_eq_inv_val, ← one_div, div_sub_one x.ne_zero, norm_div, this, norm_neg, norm_one, div_one, norm_sub_rev]⟩
  have := QuotientGroup.discreteTopology (N := N) (isOpen_lt (f := fun x : (Qp p)ˣ => ‖x.1 - 1‖) (by fun_prop) continuous_const)
  let f := (QuotientGroup.mk' N).comp χ.toMonoidHom
  have cf : Continuous f := continuous_quot_mk.comp χ.continuous
  have : Finite f.range := (isCompact_range cf).finite_of_discrete
  have := IsFiniteZpModule.of_isPGroup (show IsPGroup p f.range by
    rintro ⟨_, g, rfl⟩
    exact (Pow.eventually_pow p (Qp p) (h g) (half_pos ε0)).exists.imp fun n k =>
      Subtype.ext ((QuotientGroup.eq_one_iff (N := N) (χ g ^ p ^ n)).2 ((k _ le_rfl).trans_lt (half_lt_self ε0))))
  obtain ⟨ψ, k⟩ := A.gal_univ f.range ⟨f.rangeRestrict, cf.subtype_mk _⟩
  exact lt_irrefl ‖(χ v).1 - 1‖ ((QuotientGroup.eq_one_iff (N := N) (χ v)).1 (congrArg Subtype.val ((DFunLike.congr_fun k v).symm.trans ((congrArg ψ e).trans (map_one ψ)))))

theorem exists_root (hK : Ground B K) (v) : ∃ ζ : P.F v, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) p
  refine ⟨⟨ζ, (InfiniteGalois.fixedField_fixingSubgroup (P.F v)).le fun s => ?_⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  obtain ⟨c, e⟩ := hK.mu _ ((P.fld v s).1 s.2)
  rw [B.eps_dec, sub_eq_iff_eq_add] at e
  refine (cyclotomicCharacter.spec p (n := 1) s.1.toRingEquiv ζ (by simpa using h.1)).trans ?_
  rw [e, map_add, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (by simp), zero_mul, zero_add, map_one, ZMod.val_one'' (by simp [hp.out.ne_one]), pow_one]

theorem finrank (v) : Module.finrank ℚ_[p] (P.F v) = 2 * P.a v := by
  rw [← AlgHom.card ℚ_[p] (P.F v) (Qp p), ← Fintype.card_of_bijective (P.list v).bij]; simp
theorem bij (v) : Function.Bijective fun x : Bool × Fin (P.a v) => Rec.emb (P.F v) (P.s v x.1 x.2) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => (P.list v).bij.1 (AlgHom.ext fun x => ArtinSoluble.P.toPadicComplex₂.injective (DFunLike.congr_fun e x)),
    by rw [AlgHom.card, finrank]; simp⟩

theorem exists_unit (hK : Ground B K) (v) : ∃ (y : P.F v) (Y : ℂ_[p]), ‖y‖ = 1 ∧ Tendsto (fun n : ℕ => y ^ n.factorial) atTop (𝓝 1) ∧ (∀ n : ℤ, Y ^ n = 1 → n = 0) ∧
    ∀ l, Rec.algChar l y = Y ^ ∑ i, (l (Rec.emb (P.F v) (P.s v true i)) - l (Rec.emb (P.F v) (P.s v false i))) := by
  have sq : B.j B.root ^ 2 = -B.d₀ := by rw [← map_pow, B.root_sq]; simp
  have r0 : B.j B.root ≠ 0 := (map_ne_zero _).2 (TypesAndFrames.root_ne B)
  have mem : B.j B.root ∈ P.F v := (InfiniteGalois.fixedField_fixingSubgroup (P.F v)).le fun s => B.dec₀_mem_E₀.1
    ((mul_mem_cancel_left (inv_mem (P.mem v))).1 ((mul_mem_cancel_right (P.mem v)).1 (hK.le.2 ((P.fld v s).1 s.2))))
  have act : ∀ b i, P.s v b i (B.j B.root) = bif b then B.j B.root else -B.j B.root := fun b i => by
    have h := TypesAndFrames.side_s P hK v b i
    have := sq_eq_sq_iff_eq_or_eq_neg.1 (show P.s v b i (B.j B.root) ^ 2 = B.j B.root ^ 2 by rw [← map_pow, sq]; simp)
    cases b <;> simp [Base.side, mul_mem_cancel_right (P.mem v), B.dec₀_mem_E₀] at h
    exacts [this.resolve_left h, h]
  generalize B.j B.root = r at *
  have t : Tendsto (fun c : ℚ_[p] => (1 + c • r) / (1 - c • r)) (𝓝 0) (𝓝 1) := by
    simpa using (show ContinuousAt (fun c : ℚ_[p] => (1 + c • r) / (1 - c • r)) 0 from .div (by fun_prop) (by fun_prop) (by simp)).tendsto
  obtain ⟨c, l, c0 : c ≠ 0⟩ := ((((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_lt_const (Pow.inv_p_pos p)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  obtain ⟨y, l, ne, act⟩ : ∃ y : P.F v, ‖y.1 - 1‖ < (p : ℝ)⁻¹ ∧ y.1 ≠ 1 ∧ ∀ b i, P.s v b i y = bif b then y.1 else y.1⁻¹ :=
    ⟨⟨_, div_mem (add_mem (one_mem _) ((P.F v).smul_mem mem)) (sub_mem (one_mem _) ((P.F v).smul_mem mem))⟩, l,
      fun e => smul_ne_zero c0 r0 (by linear_combination eq_of_div_eq_one e / 2), fun b i => by cases b <;> simp [act, sub_eq_add_neg, Algebra.smul_def]⟩
  have n : ‖y.1‖ = ‖(-1 : Qp p)‖ := IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_right (by simpa [sub_eq_add_neg] using l.trans (Pow.inv_p_lt p)))
  rw [norm_neg, norm_one] at n
  have n' := (ArtinSoluble.P.AtZero.nC _).trans n
  refine ⟨y, ArtinSoluble.P.toPadicComplex₂ y.1, n, (AtZero.iso.isEmbedding.comp .subtypeVal).tendsto_nhds_iff.2 (by simpa [Function.comp_def] using Rec.tendsto_pow_factorial n'),
    fun m e => by_contra fun m0 => ne (Pow.eq_one_of_pow p (Int.natAbs_ne_zero.2 m0) l (ArtinSoluble.P.toPadicComplex₂.injective ?_)), fun l => ?_⟩
  · obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using e
  have y0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one n')
  rw [Rec.algChar, ← (bij P v).prod_comp, Fintype.prod_prod_type_right]
  induction (Finset.univ : Finset (Fin (P.a v))) using Finset.cons_induction with
  | empty => simp
  | cons i s _ h =>
    rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ y0, h, zpow_sub₀ y0]; congr 1
    simp [show ∀ s, Rec.emb (P.F v) s y = ArtinSoluble.P.toPadicComplex₂ (s y) from fun _ => rfl, act, div_eq_mul_inv]
end ArtinSoluble.L.CharacterCase.CriticalPoints
