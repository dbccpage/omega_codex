import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Pole
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Th
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev unif)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}
  {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A]

open CategoryTheory MonoidalCategory
open ArtinAllFields.Cx (cong GA)
open scoped ArtinAllFields.Cx.Tr

theorem cong_small {V : Set (Af 𝔫.K)ˣ} (h : V ∈ nhds 1) : ∀ᶠ m : ℕ in atTop, ∀ g ∈ cong (p ^ m) 𝔫.K 1, ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K) g.det ∈ V := by
  obtain ⟨q, z, s⟩ := (ArtinAllFields.Cx.Lc.hasBasis_cong (K := 𝔫.K) (N := 1)).mem_iff.1 (Matrix.GeneralLinearGroup.continuous_det.tendsto' 1 1 (map_one _) h)
  have lev := 𝔫.isLev (Gal.wildLev F) 0
  have : ∀ᶠ m : ℕ in atTop, ∀ v ∈ ArtinAllFields.Cx.wild p 𝔫.K, v.valuation 𝔫.K (p ^ m : ℕ) ≤ v.valuation 𝔫.K q := (lev.finite.subset lev.wild).eventually_all.2 fun v w => by
    obtain ⟨m, l⟩ := exists_pow_lt₀ (ArtinAllFields.Cx.Lc.mem_wild.1 w) (.mk0 (v.valuation 𝔫.K q) (by simpa))
    exact (eventually_ge_atTop m).mono fun _ k => by rw [Nat.cast_pow, map_pow]; exact (pow_le_pow_right_of_le_one' (ArtinAllFields.Cx.Lc.mem_wild.1 w).le k).trans l.le
  filter_upwards [this] with m l g c
  rw [← ArtinAllFields.Cx.Lc.det_part]
  refine s (ArtinAllFields.Cx.Lc.mem_cong_of_local fun v => ?_)
  by_cases w : v ∈ ArtinAllFields.Cx.wild p 𝔫.K
  exacts [⟨_, l v w, g, c, by simp [w]⟩, ⟨q, le_rfl, 1, one_mem _, by simp [w]⟩]

theorem eventually_coeff_eq_zero_of_fg (M : Submodule (PowerSeries (Witt p)) (LaurentRing₃ A)) (h : M.FG) : ∀ᶠ k in atBot, ∀ b ∈ M, LaurentRing₃.coeff k b = 0 := by
  induction M, h using Submodule.fg_induction with
  | singleton f =>
    filter_upwards [eventually_lt_atBot (HahnSeries.order (show LaurentSeries A from f))] with k l b m
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
    exact laurent_coeff_ofPowerSeries_mul_eq_zero (s.map (algebraMap _ A)) f k fun i h => HahnSeries.coeff_eq_zero_of_lt_order (h.trans_lt l)
  | sup _ _ _ _ a b =>
    filter_upwards [a, b] with k a b x m
    obtain ⟨x, i, y, j, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, a x i, b y j, add_zero]

section
variable {A} {L : Set (Pl 𝔫.K)} (δ : Fin (n + 1) → (Af 𝔫.K)ˣ →* Aˣ)

theorem supp : 𝔫.X.IsSupp L ∅ := by simp [ArtinAllFields.Cx.Side.IsSupp]

def VanishesAtPole (Z : Oper (n + 1) A 𝔫.X L) : Prop := ArtinAllFields.OperatorCalculus.Htpy (Z.1 ⟨A, 𝔫.X.principalSeriesAt A L δ, ∅, supp⟩) 0 ∧
  ∀ V, Sh.IsMod (ArtinAllFields.Cx.wild p 𝔫.K)ᶜ V → NullOn (Z.nat (Sh.idRel (n + 1) A L) ∅) (Sh.ps 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) δ ⊗ V) fun φ : V ⟶ V => _ ◁ φ

theorem nullOn_of_natural_chainHomotopy {ι : Type} {Z : Oper (n + 1) A 𝔫.X L} {𝔅} {V : _root_.Rep.{0} A (GA 𝔫.K (n + 1))} {U : ι → (V ⟶ V)} (H : Module.End A (Sh.sysOf 𝔫.X L 𝔅 V ∅).Ch)
    (deg : Ch.Deg 1 H) (e : ∀ x, Z.ch ⟨V, Sh.indSub 𝔅 V, ∅, supp⟩ x = Ch.d (H x) + H (Ch.d x))
    (nat : ∀ u x, H (Ch.Sys.map _ _ id ((U u).hom ∘ ·) x) = Ch.Sys.map _ _ id ((U u).hom ∘ ·) (H x)) : NullOn (Z.nat 𝔅 ∅) V U := by
  have dg : Ch.IsDifferentialGraded A (Sh.sysOf 𝔫.X L 𝔅 V ∅).Ch := 𝔫.X.valid_sys.isDifferentialGraded₂
  obtain ⟨t, k⟩ := Sh.ExactFreeChains.exists_homotopy dg (a := Z.on (Sh.indSub 𝔅 V) ∅) deg fun i x => by
    rw [Sh.Oper.on, dif_pos supp]; exact (Z.chainMap_val ⟨V, Sh.indSub 𝔅 V, ∅, supp⟩ i x).symm.trans (e _)
  have (f : Module.End A (Sh.sysOf 𝔫.X L 𝔅 V ∅).Ch) (h : Ch.IsHom 0 f) (c : ∀ x, H (f x) = f (H x)) (i j) : (dg.toHom dg f).f i ≫ t.hom i j = t.hom i j ≫ (dg.toHom dg f).f j := by
    by_cases r : j + 1 = i
    · refine ModuleCat.hom_ext (LinearMap.ext fun x => dg.val_injective (i := j) ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, k i j r, dg.val_toHom dg h, c]
    · simp [t.zero i j r]
  exact ⟨t, fun u => this _ (Sh.isHom_sysOf 𝔫.X L 𝔅 (U u) le_rfl) (nat u)⟩

theorem dies_of_null {Z : Oper (n + 1) A 𝔫.X L} (h : Z.Null) : VanishesAtPole δ Z := by
  refine ⟨⟨h.choose ⟨A, 𝔫.X.principalSeriesAt A L δ, ∅, supp⟩⟩, fun V _ => .nullOn_of_naturalHomotopy ?_⟩
  have z : (0 : Oper (n + 1) A 𝔫.X L).nat (Sh.idRel (n + 1) A L) ∅ = 0 := by rw [← zero_smul A Z, Sh.Tot.nat_smul, zero_smul]
  rw [← z]; apply Sh.Tot.naturallyHomotopic_of_null_sub; rwa [sub_zero]
end

set_option maxHeartbeats 1000000 in
theorem exists_vanishesAtPole_of_mem_polar (nil : IsNilpotent (p : A)) (e : ℕ) {V : Set (Af 𝔫.K)ˣ} (hV : V ∈ nhds 1) : ∃ k, ∀ δ : Fin (n + 1) → (Af 𝔫.K)ˣ →* Aˣ,
    (∀ i, ∀ a ∈ V, δ i (ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K) a) = 1) → ∀ L, ∀ Z ∈ polar 𝔬 A n L e k, VanishesAtPole δ Z := by
  have lev := 𝔫.isLev (Gal.wildLev F) 0
  obtain ⟨m, a, b, c⟩ := ((cong_small hV).and ((cong_small (Sh.FixedFieldPlaces.pows_nhds (lev.finite.subset lev.wild) (p ^ e))).and (eventually_ge_atTop nil.choose))).exists
  let := 𝔬.alg; have := Fact.mk B.seven_le
  have eq := @gop_eq_zop_ker p n _ E F 𝔫 B 𝔨 𝔬 A _ _ _ (nil := nil)
  generalize (𝔬.nonempty_cyc A nil).some = τ at eq
  obtain ⟨M, fg, P⟩ := τ.1.exists_pole (fun x => ⟨_, (τ.2 x).symm⟩) 𝔫.X (n + 1) m
  obtain ⟨k, z⟩ := eventually_atBot.1 (eventually_coeff_eq_zero_of_fg A M fg)
  refine ⟨k, fun δ h L Z i => ?_⟩
  induction i using Submodule.span_induction with
  | zero => exact dies_of_null δ Sh.Oper.null_zero
  | add _ _ _ _ x y => exact ⟨⟨(x.1.some.add y.1.some).trans (.ofEq (add_zero 0))⟩, fun V m => by rw [Sh.Tot.nat_add]; exact (x.2 V m).add (y.2 V m)⟩
  | smul r _ _ x =>
    exact ⟨⟨(x.1.some.compRight (r.1 ⟨A, 𝔫.X.principalSeriesAt A L δ, ∅, supp⟩)).trans (.ofEq Limits.zero_comp)⟩, fun V m => by rw [smul_eq_mul, Sh.Tot.nat_mul]; exact (x.2 V m).comp _⟩
  | mem Z i =>
    obtain i | ⟨M', U, s, k', rfl, ad, ex, l⟩ := i; · exact dies_of_null δ i
    have h₁ (x : (Af 𝔫.K)ˣ) (g) (c : g ∈ cong (p ^ m) 𝔫.K 1) : U (x * ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K) g.det) ↔ U x := by
      obtain ⟨y, e⟩ := b g c; rw [← ex x y, e, ArtinAllFields.Cx.part_part, Set.inter_self]
    have h₂ (i g) (c : g ∈ cong (p ^ m) 𝔫.K 1) : δ i (ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K) g.det) = 1 := by
      rw [← h i _ (a g c), ArtinAllFields.Cx.part_part, Set.inter_self]
    replace P := P M' (𝔬.isGlobal nil τ ad.fin ad.X) _ (cls_comp ad.cls fun P => if P then 1 else 0) (fun x g c => if_congr (h₁ x g c) rfl rfl) A
      (pow_eq_zero_of_le c nil.choose_spec) δ h₂ (rd A s k') (fun b m => z k' l.le _ (M.smul_mem s m)) L ad.lev ad.le ∅ (.inl rfl)
    generalize q : HMul.hMul (α := (Af 𝔫.fld)ˣ → LaurentRing₃ A) (γ := (Af 𝔫.fld)ˣ → LaurentRing₃ A) _ τ.1.tame = la at P
    obtain rfl : la = fn A U := q.symm.trans (funext fun a => by
      rw [Pi.mul_apply]; exact (congrArg₂ (· * ·) (MonoidWithZeroHom.map_ite_one_zero (algebraMap (PowerSeries (Witt p)) (LaurentRing₃ A)) (U a)) (τ.2 _)).trans (boole_mul _ _))
    have ch := congrFun (ch_zop_eq_coeff (ad.isZeta nil τ n) ad.le (rd A s k'))
    rw [eq]
    obtain ⟨P, H, Q⟩ := P
    refine ⟨homotopy_of_chainHomotopy (by rw [ch]; exact P A), fun V m => ?_⟩
    exact nullOn_of_natural_chainHomotopy (H V) (Q V m).1 (by rw [ch]; exact (Q V m).2.1) ((Q V m).2.2 V m)

theorem push_polar (nil : IsNilpotent (p : A)) {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] [Algebra (Witt p) A'] (φ : A →+* A')
    (w : φ.comp (algebraMap (Witt p) A) = algebraMap _ _) (L e k) : polar 𝔬 A n L e k ≤ (polar 𝔬 A' n L e k).comap (Sh.Oper.pushHom φ subset_rfl) := by
  refine Ideal.span_le.2 ?_
  rintro Z (h | ⟨M, U, s, k', rfl, h⟩)
  · exact Ideal.mem_comap.2 (Ideal.subset_span (.inl (Sh.Oper.push_null φ subset_rfl Z h)))
  · exact Ideal.mem_comap.2 (((polar 𝔬 A' n L e k).sub_mem_iff_left (Ideal.subset_span (.inr ⟨M, U, s, k', rfl, h⟩))).1 (Ideal.subset_span (.inl (h.1.push nil φ w s k'))))

theorem htpy_sop_zero_of_eventually_dies {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] {C : Type} [CommRing C]
    (odd : p ≠ 2) (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) {y : Sh.Datum (n + 1) (Sh.StageRingProduct R) S} (ok : y.Ok) (ok' : (y.map (Sh.sqMap φ)).Ok) {x : Sh.StageRingProduct R' →+* C} (ae : Sh.FactorsThroughGerm x)
    (Z : 𝔫.Ops (n + 1) S R) (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, VanishesAtPole (𝔫.stageCharacter₂ (y.map (Sh.sqMap φ)) i) (𝔫.push S φ Z i)) : ArtinAllFields.OperatorCalculus.Htpy (𝔫.sop ⊥ (x.comp (Sh.sqMap φ)) y Z) 0 := by
  have := ok'.ring
  obtain ⟨c, k, e, g, a, -⟩ := 𝔫.change_sharp φ ok ae (.inl rfl) .ord fun i => (𝔫.nonempty_baseChange_ordWild φ ok i).some
  rw [Nat.cast_one, one_pow, one_smul] at a
  refine htpy_of_retract a (e Z) ?_
  clear e a g c
  generalize y.map (Sh.sqMap φ) = y at ok' h ⊢
  refine htpy_patF_map_zero_of_eventually ae (f := fun i : StageIndex₂ => (Sh.totMap ((𝔫.push S φ Z i).nat (Sh.idRel (n + 1) _ (𝔫.lev S i.2)) ∅)).app ((𝔫.sharp y).obj (𝔫.ordWild y) i)) ?_
  filter_upwards [h, 𝔫.isChart ok'] with i h c
  have m : Sh.IsMod _ (𝔫.chartMod y i) := c.isMod odd
  have le : (Set.range fun v : Sh.Tame S => 𝔫.pl v i.2) ⊆ (ArtinAllFields.Cx.wild p 𝔫.K)ᶜ := fun _ m => ((𝔫.lev_diff S i.2).ge m).2
  exact (h.2 _ ⟨m.1, m.2, fun g => by rw [← m.3, ArtinAllFields.Cx.part_part, Set.inter_eq_left.2 le, m.3]⟩).sharp (𝔫.symMod y i) (𝔫.symAt_comm y i) _

theorem exists_polar_htpy_on_flagged_zero {L : Set (Pl 𝔫.K)} {δ : Fin (n + 1) → (Af 𝔫.K)ˣ →* Aˣ} (h : ArtinAllFields.Cx.IsChar p L δ) (e : ℕ) :
    ∃ k, ∀ Z ∈ polar 𝔬 A n L e k, ArtinAllFields.OperatorCalculus.Htpy (Z.on (𝔫.X.principalSeriesAt A L δ) ∅) 0 := by
  obtain ⟨k, z⟩ := exists_vanishesAtPole_of_mem_polar (n := n) 𝔬 A h.nil e (eventually_all.2 fun i => ((h.smooth i).comp_continuous (ArtinAllFields.Cx.Lc.continuous_part (ArtinAllFields.Cx.wild p 𝔫.K))).eventually_eq 1)
  refine ⟨k, fun Z m => ?_⟩
  rw [Sh.Oper.on, dif_pos supp]
  exact (z δ (fun i a k => by simpa only [Function.comp_apply, map_one, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 h.lev.wild] using k i) L Z m).1

theorem push_mem_polar {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra (Witt p) (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)]
    [∀ j, Algebra (Witt p) (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) (i : StageIndex₂) (nil : IsNilpotent (p : R i.1)) (w : (φ i).comp (algebraMap (Witt p) _) = algebraMap _ _)
    (Z : 𝔫.Ops (n + 1) S R) {e k} (h : Z i ∈ polar 𝔬 _ n _ e k) : 𝔫.push S φ Z i ∈ polar 𝔬 _ n _ e k :=
  Ideal.mem_comap.1 (push_polar 𝔬 _ nil (φ i) w _ e k h)

theorem exists_forall_polar_dies_of_isSt (st : Sh.IsSt p A) (e : ℕ) : ∃ k, ∀ δ : Fin (n + 1) → (Af 𝔫.K)ˣ →* Aˣ, (∀ i a, IsNilpotent ((δ i a).1 - 1)) → ∀ L, ∀ Z ∈ polar 𝔬 A n L e k, VanishesAtPole δ Z := by
  obtain ⟨j, o⟩ := Sh.FixedFieldPlaces.exists_exponent st
  have lev := 𝔫.isLev (Gal.wildLev F) 0
  refine (exists_vanishesAtPole_of_mem_polar 𝔬 A st.nil e (Sh.FixedFieldPlaces.pows_nhds (lev.finite.subset lev.wild) (p ^ j))).imp fun k z δ h => z δ fun i a ⟨c, e⟩ => ?_
  rw [← e, map_pow]; exact Units.ext (o _ (h i c))

theorem lim_mem {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] {a : StageIndex₂ → Λ} {l : ℕ} (h : ∀ᶠ i in StageUltrafilter₃, a i ∈ maximalIdeal Λ ^ l) :
    ultraLimitHom Λ a ∈ (maximalIdeal Λ ^ l).map ((ultraLimitHom Λ).comp (Pi.constRingHom _ _)) := by
  have : UltraRing.mk (fun j => UltraRing.mk fun m => a (j, m)) ∈ maximalIdeal (UltraRing (UltraRing Λ)) ^ l :=
    UltraRing.mk_mem_pow.2 ((Pat.eventually_stageUltrafilter_iff.1 h).mono fun _ => UltraRing.mk_mem_pow.2)
  rw [UltraRing.maximalIdeal_eq, UltraRing.maximalIdeal_eq, Ideal.map_map, ← Ideal.map_pow] at this
  exact this

theorem exists_cut (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] {μ : ℕ → ℕ} (le : ∀ j, μ j ≤ j) {l} (big : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, μ i.1 = l) :
    ∃ (φ : ∀ i : StageIndex₂, Sh.TruncatedStageRing Λ i.1 →+* Sh.TruncatedStageRing Λ (μ i.1)) (x : Sh.StageRingProduct (fun j => Sh.TruncatedStageRing Λ (μ j)) →+* _), (∀ i a, φ i (algebraMap Λ _ a) = algebraMap Λ _ a) ∧ Sh.FactorsThroughGerm x ∧
      x.comp (Sh.sqMap (R := Sh.TruncatedStageRing Λ) φ) = (Ideal.Quotient.mk ((maximalIdeal Λ ^ l).map ((ultraLimitHom Λ).comp (Pi.constRingHom _ _)))).comp (Sh.lim Λ) := by
  have (i : StageIndex₂) : ∃ φ : Sh.TruncatedStageRing Λ i.1 →+* Sh.TruncatedStageRing Λ (μ i.1), Function.Surjective φ ∧ ∀ a, φ (algebraMap Λ _ a) = algebraMap Λ _ a :=
    have h := Ideal.pow_le_pow_right (I := maximalIdeal Λ) (Nat.add_le_add_right (le i.1) 1)
    ⟨Ideal.Quotient.factor h, Ideal.Quotient.factor_surjective h, fun _ => rfl⟩
  choose φ s e using this
  let Φ := Sh.sqMap (R := Sh.TruncatedStageRing Λ) (R' := fun j => Sh.TruncatedStageRing Λ (μ j)) φ
  have sj : Function.Surjective Φ := Function.Surjective.piMap s
  have ker : ∀ a, (∀ᶠ i in StageUltrafilter₃, Φ a i = 0) → Sh.lim Λ a ∈ (maximalIdeal Λ ^ l).map ((ultraLimitHom Λ).comp (Pi.constRingHom _ _)) := (Sh.red_surjective Λ).forall.2 fun a h => by
    rw [Sh.lim_red]
    exact lim_mem ((h.and big).mono fun i h => Ideal.pow_le_pow_right (Nat.le_succ_of_le h.2.ge) (Ideal.Quotient.eq_zero_iff_mem.1 ((e i (a i)).symm.trans h.1)))
  simp only [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply] at ker
  have eq := Φ.liftOfSurjective_comp sj ⟨_, fun a h => RingHom.mem_ker.2 (ker a (.of_forall (congrFun h)))⟩
  exact ⟨φ, _, e, sj.forall.2 fun a h => (RingHom.congr_fun eq a).trans (ker a h), eq⟩

theorem exists_polar_htpy_sop_zero {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] [Algebra (Witt p) Λ] {y : Sh.Datum (n + 1) Λ S} (sm : y.Small)
    (dp : S.IsDeep) (nu : ¬ IsUnit (p : Λ)) (l e : ℕ) : ∃ k, ∀ Z : 𝔫.Ops (n + 1) S (Sh.TruncatedStageRing Λ), (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Z i ∈ polar 𝔬 (Sh.TruncatedStageRing Λ i.1) n (𝔫.lev S i.2) e k) →
      ArtinAllFields.OperatorCalculus.Htpy (𝔫.sop ⊥ ((Ideal.Quotient.mk ((maximalIdeal Λ ^ l).map ((ultraLimitHom Λ).comp (Pi.constRingHom _ _)))).comp (Sh.lim Λ)) y.st Z) 0 := by
  have ok := sm.ok dp nu
  choose k z using fun j => exists_forall_polar_dies_of_isSt (n := n) 𝔬 (Sh.TruncatedStageRing Λ j) (ok.ring j) e
  refine ⟨k l, fun Z h => ?_⟩
  obtain ⟨μ, le, big⟩ : ∃ μ : ℕ → ℕ, (∀ j, μ j ≤ j) ∧ ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, μ i.1 = l := ⟨(min · l), fun _ => min_le_left _ _,
    Pat.eventually_stageUltrafilter_iff.2 (Nat.hyperfilter_le_atTop ((eventually_ge_atTop l).mono fun _ h => .of_forall fun _ => min_eq_right h))⟩
  obtain ⟨φ, x, al, ae, eq⟩ := exists_cut Λ le big
  have ok' : (y.st.map (Sh.sqMap (R' := fun j => Sh.TruncatedStageRing Λ (μ j)) φ)).Ok := ⟨dp, fun _ => ok.ring _, fun i =>
    ⟨fun t a u => (ok.small (μ i.1, i.2)).δ t a ((congrArg (fun z => IsUnit (z - 1)) (al i (y.δ t a))).mp u),
      fun v t u => (ok.small (μ i.1, i.2)).η v t ((congrArg IsUnit (al i (y.η v t))).mp u)⟩⟩
  rw [← eq]
  refine htpy_sop_zero_of_eventually_dies (R' := fun j => Sh.TruncatedStageRing Λ (μ j)) (by have := B.seven_le; omega) φ ok ok' ae Z ?_
  filter_upwards [h, big] with i h b
  exact z (μ i.1) _ (𝔫.isNilpotent_chrs_sub_one ok' i) _ _ (push_mem_polar (R' := fun j => Sh.TruncatedStageRing Λ (μ j)) 𝔬 φ i (ok.ring _).nil (RingHom.ext fun w => al i (algebraMap _ _ w)) Z (by rwa [b]))

end ArtinAllFields.EF.MC.Th
