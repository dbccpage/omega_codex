import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AnticyclotomicRestriction
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {y y₀ : Gen X} {S S' : LagrangianBundles.Lev D}

instance : Nonempty (SliceModulus D) := ⟨⟨D.pR, D.isGoodModulus_basePlaces.toIsLevel⟩, Set.subset_union_right, D.conjStable_basePlaces, D.isGoodModulus_basePlaces.good⟩

theorem exists_sliceModulus_unramOutside (S : LagrangianBundles.Lev D) (L : BundledLayer D.toR) : ∃ T : SliceModulus D, S.S ⊆ T.S ∧ UnramOutside D.K L.U T.S := by
  obtain ⟨U, l, u⟩ := LimitField.exists_level L.U
  have R := D.isGoodModulus_basePlaces
  have st {g w} (hg : g ∈ D.F) : w ∈ U ∩ {w | D.Good w} → g • w ∈ U ∩ {w | D.Good w} := .imp (l.stable g trivial w) (D.good_smul hg).2
  refine ⟨⟨⟨S.S ∪ (D.pR ∪ U ∩ {w | D.Good w}), ⟨fun g h w => Or.imp (S.level.stable g h w) (.imp (R.stable g h w) (st (D.K_le_F h))), ?_⟩, fun _ h => .inr (.inl (.inl h))⟩,
    fun _ h => .inr (.inl (.inr h)), fun w => Or.imp (S.cStable w) (.imp (D.conjStable_basePlaces w) (st D.c_mem_F)),
    fun w h n => h.elim (S.good w · n |>.1) (Or.rec (R.good w · n) And.right)⟩, fun _ => Or.inl, fun w n => ?_⟩
  · simp only [Set.image_union]; exact S.level.finite.union (R.finite.union (l.finite.subset (Set.image_mono Set.inter_subset_left)))
  obtain m | m := em' (w ∈ U)
  · exact inf_le_left.trans (u w m)
  obtain ⟨_, rfl | ⟨L, _, rfl⟩⟩ := L
  exacts [inf_le_right, L.unram w (fun h => n (.inr (.inl (.inl h)))) fun h => n (.inr (.inr ⟨m, h⟩))]

theorem SliceModulus.exists_lev (T : SliceModulus D) : ∃ S : LagrangianBundles.Lev D, D.R ⊆ S.S ∧ S.S ⊆ T.S ∧ ∀ w ∈ T.S, w.IsDeep D.K → w ∈ S.S := 
  have st {g} {w : Place p} (hg : g ∈ D.F) : w ∈ pPlaces p ∨ w.IsDeep D.K → g • w ∈ pPlaces p ∨ (g • w).IsDeep D.K := .imp Place.smul_mem_pPlaces.2
    fun h => h.conj fun x => ⟨fun hx => by simpa [mul_assoc] using D.conj_mem_K (inv_mem hg) hx, D.conj_mem_K hg⟩
  have l := T.lv.level
  ⟨⟨{w ∈ T.S | w ∈ pPlaces p ∨ w.IsDeep D.K}, ⟨⟨fun g h w => And.imp (l.stable g h w) (st (D.K_le_F h)), l.finite.subset (Set.image_mono fun _ => And.left)⟩,
    fun _ h => ⟨l.pPlaces_subset h, .inl h⟩⟩, fun w => And.imp (T.cStable w) (st D.c_mem_F), fun w h n => ⟨T.good w h.1 n, h.2.resolve_left n⟩⟩,
    fun w h => ⟨T.R_subset h, .inr (D.R_deep w h)⟩, fun _ => And.left, fun _ a b => ⟨a, .inr b⟩⟩

theorem Gen.Covers.mono (h : y.Covers S') (le : S ≤ S') : y.Covers S := by
  refine ⟨Set.Subset.trans le h.le, fun a e => ?_, fun a e => ?_⟩ <;> rw [← SliceDominantTwists.res_proj le h.le, RingHom.comp_apply]
  · rw [h.ker a e, RingHom.map_zero]
  · have := Ideal.mem_map_of_mem (LagrangianBundles.Lev.res X.Λ le) (h.red a e)
    rwa [Ideal.map_map, show (LagrangianBundles.Lev.res X.Λ le).comp (algebraMap X.Λ _) = algebraMap X.Λ _ from
      RingHom.ext fun a => (SliceDominantTwists.map_algebraMap_iwasawa (LagrangianBundles.Lev.isHom le) (algebraMap _ _ a)).trans (by rw [AlgHom.commutes]; rfl)] at this

theorem eventually_big {P : Gen X → Prop} : (∀ᶠ y in big X, P y) ↔ ∃ S T, ∀ y : Gen X, y.Covers S → T ≤ y.x.T → P y := by
  refine (Filter.hasBasis_iInf_principal (Antitone.directed_ge ?_)).eventually_iff.trans (by simp)
  exact fun _ _ le _ h => ⟨h.1.mono le.1, le.2.trans h.2⟩

variable (X) in
theorem eventually_unram (L : BundledLayer D.toR) : ∀ᶠ y in big X, UnramOutside D.K L.U y.x.T.S := 
  eventually_big.2 ⟨⊥, (exists_sliceModulus_unramOutside ⊥ L).imp fun _ h _ _ le w n => h.2 w fun m => n (le m)⟩

theorem Pt.coef_raise (x : Pt X O) {T} (le : x.T ≤ T) : (x.raise le).tw.coef = x.tw.coef := SliceDominantTwists.map_coef _ x.f

theorem Pt.Anti.raise {x : Pt X O} (a : x.Anti) {T} (le : x.T ≤ T) : (x.raise le).Anti := Exists.imp (fun _ => SliceDominantTwists.From.raise le) a

abbrev Gen.raise (y : Gen X) {T} (le : y.x.T ≤ T) : Gen X :=
  ⟨y.Ω, y.V, y.x.raise le, y.x.coef_raise le ▸ y.injective, y.x.coef_raise le ▸ y.axis⟩

theorem Gen.Covers.raise (h : y.Covers S) {T} (le : y.x.T ≤ T) : (y.raise le).Covers S := by
  refine ⟨h.le.trans le, fun a e => ?_, fun a e => ?_⟩ <;> rw [← SliceDominantTwists.proj_lower h.le (T' := T.lv) le]
  exacts [h.ker _ e, h.red _ e]

theorem isPrime_axis {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (E : Edge p G) :
    (X.𝔓.map (algebraMap X.Λ (E.𝔸 X.Λ))).IsPrime ∧ (X.𝔓.map (algebraMap X.Λ (E.𝔸 X.Λ))).comap (algebraMap _ _) = X.𝔓 := (SliceDominantTwists.axis X E).imp_right And.left

section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Uncountable Ω]

theorem exists_val [Algebra X.Λ O] (f : O →+* Ω) (𝔮 : Ideal O) [𝔮.IsPrime] (le : RingHom.ker f ≤ 𝔮) (e : 𝔮.comap (algebraMap _ _) = X.𝔓) :
    ∃ (V : Val p Ω) (g : O →+* V.O), V.inc.comp g = f ∧ ∀ a, V.red (g a) = 0 ↔ a ∈ 𝔮 := by
  have u (a : 𝔮.primeCompl) : IsUnit (f a) := Ne.isUnit fun h => a.2 (le h)
  obtain ⟨V, m, _⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime 𝔮) u)
  obtain ⟨g, hg, k⟩ : ∃ g : O →+* V, (algebraMap V Ω).comp g = f ∧ ∀ a, IsLocalRing.residue V (g a) = 0 ↔ a ∈ 𝔮 :=
    ⟨(RingHom.codRestrict _ _ m).comp (algebraMap _ _), IsLocalization.lift_comp u, fun a => (IsLocalRing.residue_eq_zero_iff _).trans
      ((isUnit_map_iff (RingHom.codRestrict _ _ m) _).not.trans (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔮) 𝔮 a))⟩
  let c := ((IsLocalRing.residue V).comp g).comp (algebraMap X.Λ O)
  have kc (a) : c a = 0 ↔ a ∈ X.𝔓 := e ▸ k _
  have : CharP (IsLocalRing.ResidueField V) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast c p).symm.trans ((kc _).2 X.p_mem))
  have := SliceDominantTwists.closed_residue V
  have : NeZero D.d := ⟨by have := D.le_d; have := NeZero.pos p; omega⟩
  have : Uncountable (MvPowerSeries (Fin D.d) X.𝔽) := uncountable_iff_forall_not_surjective.2 fun s h => by
    obtain ⟨n, e⟩ := h fun m => s (m 0) m + 1
    simpa using congrFun e (.single 0 n)
  have := ((RingHom.lift_injective_of_ker_le_ideal X.𝔓 (fun a => (kc a).2) fun a => (kc a).1).comp X.axis_injective).uncountable
  exact ⟨⟨V, _, IsLocalRing.residue V, IsLocalRing.residue_surjective, by simp⟩, g, hg, k⟩

theorem SliceDominantTwists.coef_inj (S : LagrangianBundles.Lev D) : Injective (algebraMap X.Λ (S.edge.𝔸 X.Λ)) := fun a b e => by
  simpa using congrArg (Iwasawa.aug X.Λ (D.T S.S)) (S.edge.algebraMap_injective (a₁ := algebraMap _ _ a) (a₂ := algebraMap _ _ b) e)

variable (X) in
theorem SliceDominantTwists.exists_generic {T : SliceModulus D} (le : S.S ⊆ T.S) : ∃ y : Gen X, y.x.T = T ∧ SliceDominantTwists.From y.x S ∧ y.Covers S := by
  have key (A : Type) [CommRing A] [IsDomain A] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Uncountable Ω) (j : A →+* Ω), Injective j :=
    let ⟨Ω, a, b, c, ⟨i⟩⟩ := G.Gauge.exists_big (K := FractionRing A)
    ⟨Ω, a, b, c, i.comp (algebraMap _ _), i.injective.comp (IsFractionRing.injective A _)⟩
  obtain ⟨Ω, _, _, _, j, hj⟩ := key (S.edge.𝔸 X.Λ)
  have inj : Injective (j.comp (algebraMap X.Λ _)) := hj.comp (SliceDominantTwists.coef_inj S)
  have := (RingHom.charZero_iff inj).1 inferInstance
  obtain ⟨_, ax⟩ := isPrime_axis (X := X) S.edge
  obtain ⟨V, g, rfl, rd⟩ := exists_val j _ (((RingHom.injective_iff_ker_eq_bot j).1 hj).trans_le bot_le) ax
  have co (a) : (Pt.tw ⟨T, g.comp (proj X le)⟩).coef a = g (algebraMap _ _ a) := RingHom.congr_fun (SliceDominantTwists.coef_proj le g) a
  exact ⟨⟨Ω, V, ⟨T, g.comp (proj X le)⟩, fun a b e => inj (congrArg V.inc ((co a).symm.trans (e.trans (co b)))), fun a => by rw [co, rd, ← Ideal.mem_comap, ax]⟩,
    rfl, ⟨le, g, rfl⟩, le, fun a e => (map_eq_zero_iff _ hj).1 (congrArg V.inc e), fun a => (rd _).1⟩

theorem exists_gen (x : Pt X Ω) (le : S.S ⊆ x.T.S) (h : ∀ a, x.f a = 0 → proj X le a = 0) :
    ∃ (V : Val p Ω) (x₀ : Pt X V.O), ∃ i, ∃ a, x₀.map V.inc = x ∧ Gen.Covers ⟨Ω, V, x₀, i, a⟩ S := by
  obtain ⟨_, ax⟩ := isPrime_axis (X := X) S.edge
  have co (a) : proj X le (algebraMap X.Λ _ a) = algebraMap X.Λ _ a := (SliceDominantTwists.map_algebraMap_iwasawa (isHom_proj le) (algebraMap _ _ a)).trans (by rw [AlgHom.commutes]; rfl)
  have mem (a) : proj X le (algebraMap X.Λ _ a) ∈ X.𝔓.map (algebraMap X.Λ _) ↔ a ∈ X.𝔓 := by rw [co, ← Ideal.mem_comap, ax]
  obtain ⟨V, g, e, rd⟩ := exists_val (X := X) x.f ((X.𝔓.map (algebraMap X.Λ _)).comap (proj X le)) (fun a e => by rw [Ideal.mem_comap, h a e]; exact Ideal.zero_mem _) (Ideal.ext mem)
  have k (a) (z : g a = 0) := h a (by rw [← e]; exact congrArg V.inc z)
  exact ⟨V, ⟨x.T, g⟩, (injective_iff_map_eq_zero _).2 fun a z => (map_eq_zero_iff _ (SliceDominantTwists.coef_inj S)).1 ((co a).symm.trans (k _ z)),
    fun a => (rd _).trans (mem a), congrArg (Pt.mk x.T) e, le, k, fun a => (rd a).1⟩
end

theorem Pt.IsFull.covers {x : Pt X O} (h : x.IsFull Q) (le : S.S ⊆ x.T.S) (a) (e : x.f a = 0) : proj X le a = 0 := by
  refine h.ker _ _ _ (isHom_proj le) (fun q _ => ?_) a e
  obtain ⟨n, a, b⟩ := q.c_fixes
  rw [cl_of_mem q.isDeep.isFrob.1, SliceDominantTwists.classToTorus_map_toCl]
  exact D.toT_eq_one_of_inert (fun m => q.not_good (S.good _ m q.notMem_pPlaces).1) (D.N_le_K a) b q.isDeep.isFrob.mem_D

theorem eventually_dominates {x₀ : Pt X O} (a : x₀.Anti) : ∃ (y₁ : Gen X) (e : y₁.x.T = x₀.T), y₁.x.Anti ∧ y₁.Covers ⊥ ∧
    (∀ r, y₁.x.f r = 0 → (x₀.raise e.ge).f r = 0) ∧ ∀ᶠ y in big X, ∃ le : y₁.x.T ≤ y.x.T, ∀ r, y.x.f r = 0 → (y₁.x.raise le).f r = 0 := by
  obtain ⟨T, f⟩ := x₀
  obtain ⟨S, a⟩ := a
  obtain ⟨y, rfl, b, c⟩ := SliceDominantTwists.exists_generic X (T := T) a.1
  exact ⟨y, rfl, ⟨S, b⟩, c.mono bot_le, (SliceDominantTwists.From.raise le_rfl a).ker c, eventually_big.2 ⟨S, _, fun _ c le => ⟨le, (b.raise le).ker c⟩⟩⟩

namespace Meas.Laws
variable (hM : M.Laws)
include hM

theorem reg_raise (h : y.Covers S) (r : M.Reg y.x) {T} (le : y.x.T ≤ T) : M.Reg (y.x.raise le) := fun t b => by
  have pR : D.pR ⊆ y.x.T.S := Set.union_subset y.x.T.lv.level.pPlaces_subset y.x.T.R_subset
  refine (congrArg IsUnit (((hM.normRel t b .K fun _ => rfl).mono pR).val_raise (x := y.x.tw) (T := T.lv) le)).mpr (.mul (System.isUnit_eul _ y.x.tw.iwasawaTwist fun w m φ f => ?_) (r t b))
  have np : w ∉ pPlaces p := fun k => m.2 (pR (.inl k))
  obtain ⟨g, n, e⟩ := SliceDominantTwists.proj_aeval h.le ((D.good_iff np f).1 (T.good w m.1 np)) ((M.sys t b .K).H w)
  refine (y.V.isUnit_iff _).2 fun z => (SliceDominantTwists.axis X S.edge).2.2 g n ((M.sys t b .K).H w) ?_ (by rw [← e]; exact h.red _ z)
  simpa [Meas.sys, R.Setting.eulerPoly, hM.H_K, Polynomial.coeff_zero_eq_eval_zero] using hM.H_coeff_zero w (m.2 ∘ @pR w)

theorem eventually_of_anti (a : y₀.x.Anti) (r : M.Reg y₀.x) :
    ∀ᶠ y in big X, M.Reg y.x ∧ ∀ Q, (⊤ : D.Layer).Splits Q → y.x.Thru Q → M.Universal y₀ Q → M.Universal y Q := by
  obtain ⟨S, a⟩ := a
  obtain ⟨z, e, b, c⟩ := SliceDominantTwists.exists_generic X a.1
  obtain ⟨r, u⟩ := SliceDominantTwists.up hM a c e.symm r
  refine eventually_big.2 ⟨S, z.x.T, fun y d le => ?_⟩
  have r := hM.reg_raise c r le
  refine (SliceDominantTwists.up hM (z := z.raise le) (b.raise le) d rfl r).imp_right fun v Q s th w => v Q s th ?_
  have th := Pt.Anti.thru ⟨S, b⟩ Q
  have e (b t) := hM.A_raise z.near (SliceDominantTwists.atK s th b) t le (by rw [SliceDominantTwists.to_K]; exact r t b)
  simp only [Meas.Universal, Meas.BaseFieldPolynomials, e]; exact u Q s th w

theorem eventually_ample (am : M.Ample) (s : (⊤ : D.Layer).Splits Q) : ∀ᶠ y in big X, M.Reg y.x ∧ (y.x.Thru Q → M.Universal y Q) := by
  obtain ⟨y, -, a, r, -, u, -⟩ := am (Classical.arbitrary _) Q Empty Empty.elim s ⟨nofun, nofun, nofun, fun i => isEmptyElim i⟩ nofun
  exact (hM.eventually_of_anti a r).mono fun _ h => ⟨h.1, (h.2 Q s · u)⟩

theorem eventually_reg (am : M.Ample) : ∀ᶠ y in big X, M.Reg y.x := (hM.eventually_ample am (Q := ∅) ⟨by simp, by simp⟩).mono fun _ => And.left

theorem eventually_universal (am : M.Ample) (s : (⊤ : D.Layer).Splits Q) : ∀ᶠ y in big X, y.x.Thru Q → M.Universal y Q := 
  (hM.eventually_ample am s).mono fun _ => And.right

end Meas.Laws
end ArtinSoluble.L.SliceTheory
