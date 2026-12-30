import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.AnticyclotomicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ResidualForms
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Lines Expansion Lead.Groups
open Lead (full)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {O O' ι : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] {L B : D.Layer} {Q Q' : Finset D.Probe} {S S' : LagrangianBundles.Lev D} {w : Place p} {Z : Set (Place p)}


def Meas.eulBar (M : Meas X) (s : L.Safe) (Z : Set (Place p)) : Iwasawa X.Λbar D.Γ :=
  X.barAt L.le_K (subset_refl (pPlaces p)) ((M.layerSystem true s).base.eul _ Z)

theorem Meas.eulBar_eq (s : L.Safe) {Y} (h : pPlaces p ⊆ Y) (k : IsPrimeSet L.U.toSubgroup Z) :
    M.eulBar s Z = X.barAt L.le_K h ((M.layerSystem true s).base.eul Y Z) := by
  rw [Meas.eulBar, ← System.lower_eul _ h k]; simp only [R.Slice.barAt_apply, R.Setting.toTorus, ← Iwasawa.push_push, System.push_push_map]

theorem Meas.eulBar_split (s : L.Safe) {Y} (h : IsStable L.U.toSubgroup Y) (k : IsPrimeSet L.U.toSubgroup Z) :
    M.eulBar s Z = M.eulBar s (Z \ Y) * M.eulBar s (Z ∩ Y) := by
  unfold Meas.eulBar
  rw [← map_mul, ← Set.diff_diff_right_self, ← System.eul_union _ (k.diff h) (k.diff (k.diff h).stable) Set.disjoint_sdiff_right, Set.union_diff_cancel Set.diff_subset]

open R.Cube in
theorem primes_marks (h : L.Splits Q) : primes L.U (marks L Q) = R.Setting.primesUnderProbes Q :=
  le_antisymm (Set.iUnion_subset fun z => System.prime_subset ((primesUnderProbes_isPrimeSet Q).stable.mono
    (L.le_K.trans D.setting_le_conjugationFixedField)) (h.isReps.mem z)) fun w hw => Set.mem_iUnion.2 (h.isReps.surj w hw)

theorem level_mono (h : L ≤ B) : X.level L ⊆ X.level B := by
  by_cases c : B.Clean X.n
  · simp [R.Slice.level, c, c.anti h]
  · exact (X.level_subset L).trans (by simp [R.Slice.level, c])

section
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] {E : Base p} {U : LimitField p} [E.Over U.toSubgroup] {x : KuriharaNumbers.BoundaryTwist E U Λ O}

theorem _root_.ArtinSoluble.L.KuriharaNumbers.Sys.Thru.exists_free [Nontrivial O] {θ : KuriharaNumbers.Sys E U Λ} {q : ι → Marked p} (t : θ.Thru x q) :
    ∃ T : KuriharaNumbers.KuriharaLevel U, Lead.Free (Lead.plus x.T.lev q) T.lev E ∧ θ.eul x (T.S \ (x.T.S ∪ primes U q)) ≠ 0 := by
  by_contra! h
  refine bot_ne_top (t.toLead.eul.eq_top (𝒢 := full U) (R := O) (Lead.le_plus (Q := q)) x.f ⊥ fun V f => ?_)
  have := h ⟨V.S, V.level⟩ f
  rw [θ.eul_toLead] at this
  rw [Ideal.mem_bot, show θ.toLead.H = θ.H from rfl]; exact this

theorem balanced_at {T} (le : x.T ≤ T) {a b : KuriharaNumbers.Rg E Λ T} {v : Λ} (e : a * b = algebraMap _ _ v) :
    x.f (KuriharaNumbers.lower le a) * x.f (KuriharaNumbers.lower le b) = x.coef v := by
  rw [← map_mul, ← map_mul, e, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ (Cl U.toSubgroup T.S)), Edge.map_algebraMap,
    Iwasawa.mapCoeff_id, AlgHom.commutes]; rfl
end

namespace Meas.Layers
variable (hM : M.Layers) (s : L.Safe) {y : D.Pt X.toSliceRing}
include hM

theorem barAt_euler {Y} (h : pPlaces p ⊆ Y) (n : w ∉ X.level L) (φ : D.GK) (f : w.IsFrob L.U φ) :
    X.barAt L.le_K h ((M.layerSystem true s).base.euler Y w φ) = (1 - D.Vtw X.toSliceRing D.toΓ φ).det := by
  refine (R.Slice.barAt_euler L.le_K h (b := false) f.1 ((congrArg _ (M.sys_frob true false (.of (lay s)) (n <| X.subset_level L ·) f)).trans ?_)).trans (by simp)
  rw [D.eulerPoly_map_char _ (CharP.cast_eq_zero X.Λbar p), hM.HL_axis s w n φ f]; simp

theorem eulBar_notMem (h : ∀ w ∈ Z, w ∉ X.level L ∧ w ∈ R.Cube.harmlessSet y) : M.eulBar s Z ∉ y.asIdeal :=
  (M.layerSystem true s).base.eul_mem (y.asIdeal.primeCompl.comap (X.barAt L.le_K (subset_refl (pPlaces p)))) fun w m φ f => by
    have n : w ∉ pPlaces p := ((h w m).1 <| X.subset_level L ·)
    rw [Submonoid.mem_comap, hM.barAt_euler s _ (h w m).1 ⟨φ, L.le_K f.1⟩ f]
    have := R.Setting.IsHarmlessFrobenius.det_notMem (g := ⟨φ, L.le_K f.1⟩) ((R.Setting.harmless_iff L.le_K n f).1 ((h w m).2.resolve_left n)) (one_pow 2)
    rwa [one_smul] at this

theorem eulBar_pow (l : L ≤ B) (k : IsPrimeSet B.U.toSubgroup Z) (n : ∀ w ∈ Z, w ∉ (layerLevel X B ⊥).S) (u : ∀ w ∈ Z, w.Unram B.U L.U) :
    M.eulBar s Z = M.eulBar (s.mono l) Z ^ L.U.toSubgroup.relIndex B.U := by
  have h := (layerLevel X B ⊥).level.pPlaces_subset
  have e (L : D.Layer) : L.Splits ∅ := ⟨by simp, by simp⟩
  have nB : (M.layerSystem true (s.mono l)).NormRel (layerLevel X B ⊥).S := (hM.layerSystem_through_anticyclotomicTwist (s.mono l) (e _) true subset_rfl (allGood_layerLevel X B ⊥)).norm
  have nL : (M.layerSystem true s).NormRel (layerLevel X B ⊥).S :=
    (hM.layerSystem_through_anticyclotomicTwist s (e _) true (S := ⊥) (T := (layerLevel X B ⊥).res l) (Set.union_subset_union_right _ (level_mono l)) (allGood_layerLevel X B ⊥)).norm
  rw [M.eulBar_eq s h (k.mono l), M.eulBar_eq (s.mono l) h k]
  refine R.Cube.eul_pow (R.Setting.Layer.isGalPExt l) nB.base nL.base (X.barAt B.le_K h) (X.barAt L.le_K h) k n u fun w m φ i a b => ?_
  lift φ to D.GK using B.le_K a.mem
  rw [← Subgroup.coe_pow] at b ⊢
  rw [hM.barAt_euler s h (n w m <| .inr <| level_mono l ·) _ b, hM.barAt_euler (s.mono l) h (n w m ∘ .inr) φ a, map_pow, R.Cube.det_one_sub_pow]

variable {κ : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] (ψ : (⊥ : LagrangianBundles.Lev D).edge.𝔸 X.Λ →+* κ)
  (hψ : ∀ a : Iwasawa X.Λ (D.T (⊥ : LagrangianBundles.Lev D).S), ψ (algebraMap _ _ a) = algebraMap (Iwasawa X.Λbar D.Γ) κ (Iwasawa.mapCoeff D.Γ (Ideal.Quotient.mk X.𝔓) a))

theorem congrL (l : L.U ≤ B.U) (T : KuriharaNumbers.KuriharaLevel B.U) (hR : D.R ⊆ T.S) (u : UnramOutside B.U L.U T.S) :
    ∃ (b : Bool → KuriharaNumbers.Rg D.B X.Λ T) (u : X.Λˣ), b true * b false = algebraMap X.Λ _ u ∧ ∀ t, (p : KuriharaNumbers.Rg D.B X.Λ T) ∣
      KuriharaNumbers.norm T l ((M.layerSystem t s).meas _) - b t * (M.layerSystem t (s.mono l)).meas T ^ L.U.toSubgroup.relIndex B.U :=
  hM.congr (.of (lay (s.mono l))) (.of (lay s)) (R.Setting.Layer.isGalPExt l) T hR u

theorem kida_at (l : L.U ≤ B.U) (hQ : L.Splits Q) (x : KuriharaNumbers.BoundaryTwist D.B B.U X.Λ κ) (hR : D.pR ⊆ x.T.S) (u : UnramOutside B.U L.U x.T.S)
    (tB : ∀ t, (M.layerSystem t (s.mono l)).Thru x (marks B Q)) (tL : ∀ t, (M.layerSystem t s).Thru (x.res l) (marks L Q))
    (eB : ∀ t Z, IsPrimeSet B.U.toSubgroup Z → (M.layerSystem t (s.mono l)).eul x Z = algebraMap _ κ (M.eulBar (s.mono l) Z))
    (eL : ∀ t Z, IsPrimeSet L.U.toSubgroup Z → (M.layerSystem t s).eul (x.res l) Z = algebraMap _ κ (M.eulBar s Z)) :
    ∃ (b : Bool → κ) (u : X.Λˣ), b true * b false = x.coef u ∧ ∀ t α β, form ((M.layerSystem t s).lead (x.res l) (marks L Q)) (α ∘ LagrangianBundles.under l) (β ∘ LagrangianBundles.under l) =
      b t * form ((M.layerSystem t (s.mono l)).lead x (marks B Q)) α β ^ L.U.toSubgroup.relIndex B.U := by
  obtain ⟨T, f, ne⟩ := (tB true).exists_free
  have le : x.T ≤ T := Lead.le_plus.trans f.le
  have k : IsPrimeSet B.U.toSubgroup (T.S \ (x.T.S ∪ primes B.U (marks B Q))) := Lead.ps T.lev (Lead.plus x.T.lev (marks B Q))
  obtain ⟨b, v, e, h⟩ := hM.congrL s l T (fun _ m => le (hR (.inr m))) fun w n => u w (n <| le ·)
  refine ⟨fun t => x.f (KuriharaNumbers.lower le (b t)), v, balanced_at le e, fun t α β => ?_⟩
  have := (tB t).artin l (tL t) (LagrangianBundles.under l)
    (fun z => ⟨(L.lift z.2 * (B.lift (R.Setting.Layer.res l z.2))⁻¹ : D.GK), B.toGal_eq_one.1 (by
      rw [map_mul, map_inv, B.toGal_lift, ← R.Setting.Layer.res_toGal l, L.toGal_lift, mul_inv_cancel]), by simp [marks, R.Setting.Layer.marked, mul_smul]⟩)
    (fun _ : Fin (L.U.toSubgroup.relIndex B.U) => tB t) (r := p) (β := b t) (by
      have : ∀ L : D.Layer, Fintype.card L.Gal = L.U.toSubgroup.relIndex D.K := fun L => Fintype.card_eq_nat_card
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, this, this, ← Subgroup.relIndex_mul_relIndex L.U.toSubgroup B.U.toSubgroup D.K.toSubgroup l B.le_K]; ring)
    (by rw [← map_natCast (algebraMap (Iwasawa X.Λbar D.Γ) κ), CharP.cast_eq_zero, map_zero]) f le (by rw [Fin.prod_const]; exact h t) α β
  rw [Fin.prod_const] at this
  rw [eB _ _ k] at ne
  rw [primes_marks hQ, ← primes_marks (hQ.mono l), eL _ _ (k.mono l), eB _ _ k, hM.eulBar_pow s l k
    (fun w m n => m.2 (.inl (hR (n.elim .inl (X.level_subset B ·))))) (fun w m => u w (m.2 ∘ .inl)), map_pow, mul_pow, mul_left_comm] at this
  exact mul_left_cancel₀ (pow_ne_zero _ ne) this

include s hψ

theorem kida_level (l : L ≤ B) (hQ : L.Splits Q) (T : KuriharaNumbers.KuriharaLevel B.U) (hR : D.pR ⊆ T.S) (u : UnramOutside B.U L.U T.S) (g : AllGood D T.S) :
    ∃ (b : Bool → κ) (u : Iwasawa X.Λbar D.Γ), IsUnit u ∧ b true * b false = algebraMap _ κ u ∧ ∀ t α β,
      algebraMap _ κ (M.eulBar s (T.S \ (layerLevel X L ⊥).S)) * form (fun J => ψ (M.layerLeadingForm ⊥ L Q t J)) (α ∘ LagrangianBundles.under l) (β ∘ LagrangianBundles.under l) =
        b t * (algebraMap _ κ (M.eulBar (s.mono l) (T.S \ (layerLevel X B ⊥).S)) * form (fun J => ψ (M.layerLeadingForm ⊥ B Q t J)) α β) ^ L.U.toSubgroup.relIndex B.U := by
  have key {L : D.Layer} (s : L.Safe) (hQ : L.Splits Q) (T : KuriharaNumbers.KuriharaLevel L.U) (hR : D.pR ⊆ T.S) (g : AllGood D T.S) (x : KuriharaNumbers.BoundaryTwist D.B L.U X.Λ κ)
      (e : x = (antiTw (S := ⊥) X L.le_K T T.level.pPlaces_subset).map ψ) : (∀ t, (M.layerSystem t s).Thru x (marks L Q)) ∧
      (∀ t Z, IsPrimeSet L.U.toSubgroup Z → (M.layerSystem t s).eul x Z = algebraMap _ κ (M.eulBar s Z)) ∧
      ∀ t J, (M.layerSystem t s).lead x (marks L Q) J = algebraMap _ κ (M.eulBar s (T.S \ (layerLevel X L ⊥).S)) * ψ (M.layerLeadingForm ⊥ L Q t J) := by
    subst e
    have l : (layerLevel X L ⊥).S ⊆ T.S := Set.union_subset T.level.pPlaces_subset ((X.level_subset L).trans hR)
    have h (Z) : ψ (algebraMap _ _ (M.layerEulerFactor ⊥ s Z)) = algebraMap _ κ (M.eulBar s Z) := hψ _
    exact ⟨fun t => (hM.layerSystem_through_anticyclotomicTwist s hQ t l g).map ψ, fun t Z k => (congrArg ψ (anti_eul (S := ⊥) L.le_K T.level.pPlaces_subset (M.layerSystem t s) k)).trans (h Z),
      fun t J => by rw [(hM.layerSystem_through_anticyclotomicTwist s hQ t l g).lead_map, hM.lead_eq s hQ t l g, map_mul, h]⟩
  obtain ⟨b1, b2, b3⟩ := key (s.mono l) (hQ.mono l) T hR g _ rfl
  have rm {A : Type} [CommRing A] (x : KuriharaNumbers.BoundaryTwist D.B B.U X.Λ A) (j : A →+* κ) : (x.map j).res l = (x.res l).map j := rfl
  obtain ⟨l1, l2, l3⟩ := key s hQ (T.res l) hR g _ ((rm _ ψ).trans (congrArg (KuriharaNumbers.BoundaryTwist.map · ψ) (anti_res (S := ⊥) B.le_K T.level.pPlaces_subset l)))
  obtain ⟨b, v, e, h⟩ := hM.kida_at s l hQ _ (by exact hR) (by exact u) b1 l1 b2 l2
  exact ⟨b, _, (v.isUnit.map (algebraMap _ (Iwasawa X.Λ D.Γ))).map (Iwasawa.mapCoeff D.Γ (Ideal.Quotient.mk X.𝔓)),
    e.trans ((congrArg ψ (anti_coef (S := ⊥) B.le_K T.level.pPlaces_subset v.1)).trans (hψ _)), fun t α β => by
      have := h t α β
      rw [funext (l3 t), funext (b3 t), ← mul_form, ← mul_form] at this
      exact this⟩

theorem kida (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)) (c : B.Clean X.n ∨ D.R ⊆ R.Cube.harmlessSet y) (hy : D.MemOpenSet y)
    (h : L ∈ R.Cube.layers B Q (R.Cube.harmlessSet y)) : ∃ b : Bool → κ, LagrangianBundles.UnitAt y (b true * b false) ∧
      ∀ t J, ψ (M.layerLeadingForm ⊥ L Q t {z | LagrangianBundles.under h.1 z ∈ J}) = b t * ψ (M.layerLeadingForm ⊥ B Q t J) ^ Nat.card (R.Setting.Layer.res h.1).ker := by
  obtain ⟨T, hR, u, g⟩ := exists_level_unramifiedOutside_allGood L
  obtain ⟨b, v, hv, e, k⟩ := hM.kida_level s ψ hψ h.1 h.2.1 ⟨T.S, T.level.mono B.le_K⟩ hR (fun w n g m => u w n ⟨m.1, B.le_K m.2⟩) g
  have n : Nat.card (R.Setting.Layer.res h.1).ker = L.U.toSubgroup.relIndex B.U := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := B.Gal)) <| by
    refine Eq.trans ?_ (Subgroup.relIndex_mul_relIndex L.U.toSubgroup B.U.toSubgroup D.K.toSubgroup h.1 B.le_K).symm
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (R.Setting.Layer.res_surjective h.1)).toEquiv]
    exact Subgroup.card_mul_index _
  have st (L : D.Layer) : IsStable L.U.toSubgroup (R.Cube.harmlessSet y) := (R.Cube.allowed hy).stable.mono (L.le_K.trans D.setting_le_conjugationFixedField)
  have ps (L : D.Layer) : IsPrimeSet L.U.toSubgroup (T.S \ (layerLevel X L ⊥).S) := Lead.ps (T.res L.le_K).lev (layerLevel X L ⊥).lev
  have sub {L : D.Layer} (l : L ≤ B) : (layerLevel X L ⊥).S ⊆ R.Cube.harmlessSet y := Set.union_subset Set.subset_union_left <| (level_mono l).trans <|
    c.elim (fun c => by simp [R.Slice.level, c, R.Cube.harmlessSet]) fun c => (X.level_subset B).trans (Set.union_subset Set.subset_union_left c)
  have sp {L : D.Layer} (s : L.Safe) (l : L ≤ B) : ∃ a ∈ y.asIdeal.primeCompl, M.eulBar s (T.S \ (layerLevel X L ⊥).S) = M.eulBar s (T.S \ R.Cube.harmlessSet y) * a := by
    rw [M.eulBar_split s (st L) (ps L), Set.diff_diff, Set.union_eq_right.2 (sub l)]
    exact ⟨_, hM.eulBar_notMem s (Z := T.S \ (layerLevel X L ⊥).S ∩ _) fun w m => ⟨m.1.2 ∘ .inr, m.2⟩, rfl⟩
  obtain ⟨a, ha, ea⟩ := sp s h.1
  obtain ⟨d, hd, ed⟩ := sp (s.mono h.1) le_rfl
  have z := (map_ne_zero_iff _ inj).2 (hM.eulBar_notMem (s.mono h.1) (y := ⊥) (Z := T.S \ R.Cube.harmlessSet y) fun w m =>
    ⟨(m.2 <| sub le_rfl <| .inr ·), .inr (R.Setting.harmless_bot.2 (g w m.1 (m.2 ∘ .inl)))⟩)
  have a0 := (map_ne_zero_iff _ inj).2 fun e : a = 0 => ha (e ▸ zero_mem _)
  rw [ea, ed, hM.eulBar_pow s h.1 ((T.level.mono B.le_K).toIsPrimeSet.diff (st B)) (fun w m => (m.2 <| sub le_rfl ·)) fun w m => h.2.2 w m.2] at k
  rw [n]
  generalize L.U.toSubgroup.relIndex B.U = n at k
  refine ⟨fun t => b t * algebraMap _ κ d ^ n / algebraMap _ κ a, ⟨_, mul_mem ha ha, _,
    mul_mem (a := v) (y.asIdeal.notMem_of_isUnit hv) (mul_mem (pow_mem hd n) (pow_mem hd n)), ?_⟩, fun t J => ?_⟩
  · simp only [map_mul, map_pow, ← e]; field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff a0]
    refine mul_left_cancel₀ (pow_ne_zero n z) ?_
    have i := form_indicator (fun J => ψ (M.layerLeadingForm ⊥ L Q t J)) {z | LagrangianBundles.under h.1 z ∈ J}
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at i
    have := k t (fun i => if i ∈ J then 1 else 0) fun i => if i ∈ J then 0 else 1
    rw [form_indicator, comp_def, comp_def, i, map_mul, map_mul, map_pow] at this
    linear_combination this

end Meas.Layers
end ArtinSoluble.L.SliceTheory
