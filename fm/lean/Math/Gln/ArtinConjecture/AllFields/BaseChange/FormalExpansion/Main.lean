import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Components
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.WeierstrassRemainder
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Points
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {V : F.Lev} {N n m : ℕ} {O A : Type} [CommRing O] [IsCoef p O] [CommRing A]

theorem zeta_notMem (hT : T.Large) (h : T ≤ V) (hi : ∀ w ∈ V, w ∉ T → ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (T.toCl g)) :
    V.zeta ∉ fib V ℤ_[p] := by
  have := FormalExpansion.charP_residue (p := p) ℤ_[p]
  have K {T : F.Lev} {μ} : μ ∉ fib T ℤ_[p] ↔ IsPrimitive μ := by
    obtain ⟨c⟩ := FormalExpansion.nonempty_co T.LevelClassGroup
    rw [c.fib_eq]; exact c.red_ne
  obtain ⟨c⟩ := FormalExpansion.nonempty_co T.LevelClassGroup
  have pr : (fib T ℤ_[p]).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (K.2 (.of_isUnit isUnit_one)), fun {a b} => by simp [c.fib_eq]⟩
  obtain ⟨e, he, H⟩ := exists_euler h
  refine K.2 (.of_push (Lev.lower h) (K.1 (show down h V.zeta ∉ _ from he ▸ pr.mul_notMem ((H _ pr).2 fun w a b k => ?_) fun k => hT.l2 ?_)))
  · obtain ⟨g, m, i⟩ := hi w a b
    exact K.2 (isPrimitive_aeval i (P := .X - 1) (by simpa using Polynomial.X_sub_C_ne_zero (1 : ResidueField ℤ_[p]))) (by simpa using k g m)
  · exact Ideal.mem_sup_left (by simpa [fib, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span] using k)

section
variable {𝔰 : Ideal (S.𝔸 O N)}

open Classical in
def globAt (S T : F.Lev) (i : Fin N) : T.LevelClassGroup →ₜ* S.Tor N := if h : S ≤ T then (S.glob i).comp (Lev.lower h) else 1

def atChar (ρ : Pt O (S.Tor N) A) (i : Fin N) (T : F.Lev) : Pt O (S.Tor N × T.LevelClassGroup) (Iwasawa A T.LevelClassGroup) :=
  (ρ.germ T.LevelClassGroup).pull (((ContinuousMonoidHom.id _).coprod (globAt S T i)⁻¹).prod (.snd _ _))
def expand (θ : S.BoundedMeasures 𝔰) (ρ : Pt O (S.Tor N) A) (i : Fin N) (T : F.Lev) : Iwasawa A T.LevelClassGroup := θ.val T (atChar ρ i T)
def others (ρ : Pt O (S.Tor N) A) (i : Fin N) (T : F.Lev) : Iwasawa A T.LevelClassGroup :=
  ∏ k ∈ Finset.univ.erase i, (ρ.pull (globAt S T k / globAt S T i)).zp.taylor T.zeta

def Reduces (θ : S.BoundedMeasures 𝔰) (m : ℕ) (h : S ≤ T) : Prop :=
  ∀ (R : Type) [CommRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R), S.Over 𝔰 y.fst → S.eis O N ≤ RingHom.ker y.fst →
    Associated (θ.val T y) ((∏ i, (y.pull (Lev.mulTw h i)).zp T.zeta) ^ m)

def DvdOver (θ Θ : S.BoundedMeasures 𝔰) (T : F.Lev) (ρ : Pt O (S.Tor N) A) : Prop :=
  ∀ (R : Type) [CommRing R] (g : A →+* R) (y : Pt O (S.Tor N × T.LevelClassGroup) R), y.fst = ρ.map g → S.Over 𝔰 y.fst → tors O _ ≤ RingHom.ker y.snd →
    θ.val T y ∣ Θ.val T y

def Coprime (𝔱 : Ideal (S.𝔸 O N)) (T : F.Lev) : Prop :=
  ∀ (A : Type) [CommRing A] [CA.IsCNL A] [PComplete p A] (ρ : Pt O (S.Tor N) A), ρ.centre = 𝔱 →
    ∀ i, ∀ 𝔓 ∈ (fib T A ⊔ Ideal.span {coef T A T.zeta}).minimalPrimes, others ρ i T ∉ 𝔓

namespace FormalExpansion
open AdicCompletionLimits
variable (c : BasisModTorsion₂ p T.LevelClassGroup) {θ Θ : S.BoundedMeasures 𝔰} {h : S ≤ T}

section
variable [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] {ρ : Pt O (S.Tor N) A} (hρ : S.Near ρ) {R : Type} [CommRing R] [IsLocalRing R]
  {g : Iwasawa A T.LevelClassGroup →+* R}

theorem atChar_eq (i) : atChar ρ i T = shift ρ (globAt S T i) := by unfold atChar shift; rfl
theorem fst_at (i) : ((atChar ρ i T).map g).fst = (ρ.map (algebraMap A _)).map g := by
  rw [atChar_eq, Pt.fst, Pt.map_pull, ← Pt.fst, shift_fst]

variable (le : ρ.centre ≤ 𝔰)
include hρ le
theorem over_at (hg : Function.Surjective g) (i) : S.Over 𝔰 ((atChar ρ i T).map g).fst := by
  rw [fst_at]
  exact ((hρ.iwasawa T.LevelClassGroup).map_finite (.of_surjective _ hg)).over ((Pt.centre_map_le _ _).trans ((Pt.centre_map_le _ _).trans le))

theorem val_at (hg : Function.Surjective g) (i) : θ.val T ((atChar ρ i T).map g) = g (expand θ ρ i T) :=
  θ.val_map T _ g (over_at hρ le (g := .id _) Function.surjective_id i) (over_at hρ le hg i)

theorem formal (ht : tors O _ ≤ RingHom.ker ρ) (d : DvdOver θ Θ T ρ) (i) : c.co A (expand θ ρ i T) ∣ c.co A (expand Θ ρ i T) := by
  simp only [← val_at hρ le (c.surj A)]
  refine d _ ((c.co A).comp (algebraMap A _)) _ (fst_at i) (over_at hρ le (c.surj A) i) (augIdeal_le.2 fun a ha => ?_)
  simpa [Pt.pull_apply, Pt.map_apply, atChar_eq, shift_of,
    ρ.augIdeal_le_ker.1 ht (globAt S T i a) ((globAt S T i).toMonoidHom.isOfFinOrder ha)] using augIdeal_le.1 (c.ker_co A).ge a ha

theorem exists_red (hT : T.zeta ∉ fib T ℤ_[p]) (h : S ≤ T) (m i) :
    ∃ z ≠ 0, ∀ θ : S.BoundedMeasures 𝔰, Reduces θ m h → Associated (c.red A (expand θ ρ i T)) z := by
  have := charP_residue (p := p) A
  obtain ⟨W, hW, -⟩ := c.exists_wd (O := O) (globAt (N := N) S T) (by rwa [c.fib_eq] at hT : c.red _ T.zeta ≠ 0) 1
  refine ⟨_, pow_ne_zero m (Finset.prod_ne_zero_iff (s := .univ).2 fun k _ => W.z_ne (ρ.map (residue A)) i k), fun θ hθ => ?_⟩
  rw [← val_at hρ le (c.red_surj A)]
  refine (hθ _ _ (over_at hρ le (c.red_surj A) i) fun a ha => ?_).trans (.of_eq (congrArg (· ^ m) (Finset.prod_congr rfl fun k _ => ?_)))
  · rw [fst_at]; exact c.ker_red.le (Ideal.mem_sup_left (Ideal.mem_map_of_mem (algebraMap A _) (hρ.seed.eis_le ha)))
  · rw [hW.z, atChar_eq, show globAt S T k = _ from dif_pos h]
    exact (congrArg (c.red A) (zp_shift_eq_taylor ρ _ _ _)).trans (c.red_taylor _ _)
end

theorem exists_factor {R : Type} [CommRing R] {y : Pt O (S.Tor N × T.LevelClassGroup) R} (ht : tors O _ ≤ RingHom.ker y.snd) :
    ∃ k, y = (((Pt.univ O (S.Tor N)).germ T.LevelClassGroup).map (c.co _)).map k := by
  obtain ⟨g, rfl⟩ : ∃ g, y = ((Pt.univ O (S.Tor N)).germ T.LevelClassGroup).map g :=
    ⟨y.comp (prodEquiv O _ _).symm.toAlgHom.toRingHom, RingHom.ext fun a => by simp [Pt.map_apply, Pt.germ_apply, Pt.univ]⟩
  obtain ⟨k, rfl⟩ := AdicCompletionLimits.exists_factor (c.surj _) (g := g) ((c.ker_co _).trans_le (augIdeal_le.2 fun a ha => by
    simpa [Pt.pull_apply, Pt.map_apply, Pt.germ_of] using augIdeal_le.1 ht a ha))
  exact ⟨k, rfl⟩

theorem exists_remainder (hT : T.zeta ∉ fib T ℤ_[p]) (hθ : Reduces θ m h) (Θ : S.BoundedMeasures 𝔰) {B : Type} [CommRing B] [IsLocalRing B] {x : Pt O (S.Tor N) B}
    (near : S.Near x) {𝔱} (hx : Sheet.IsAlong p (S.eis O N) 𝔱 x) (le : 𝔱 ≤ 𝔰) : ∃ L : Ideal B,
    (∀ (R : Type) [CommRing R] (g : B →+* R) (y : Pt O _ R), y.fst = x.map g → S.Over 𝔰 y.fst → tors O _ ≤ RingHom.ker y.snd → L.map g = ⊥ →
      θ.val T y ∣ Θ.val T y) ∧
    ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] (g : B →+* A), S.Near (x.map g) → tors O _ ≤ RingHom.ker (x.map g) →
      (∀ i, Test (c.red A (coef T A T.zeta)) (.span {c.co A (expand θ (x.map g) i T)}) (c.co A (expand Θ (x.map g) i T))) → L.map g = ⊥ := by
  obtain rfl : x.centre = 𝔱 := hx.comap
  have := near.pComplete; have := charP_residue (p := p) B; have := hx.noetherian
  obtain ⟨W, hW, hZ⟩ := c.exists_wd (O := O) (globAt (N := N) S T) (by rwa [c.fib_eq] at hT : c.red _ T.zeta ≠ 0) m
  obtain ⟨Y, hY⟩ : ∃ Y, ((Pt.univ O (S.Tor N)).germ T.LevelClassGroup).map (c.co _) = Y := ⟨_, rfl⟩
  replace hZ : W.Z = (∏ i, (Y.pull (Lev.mulTw h i)).zp T.zeta) ^ m := by simp only [hZ, ← hY, globAt, dif_pos h]; rfl
  have fst {R : Type} [CommRing R] (k : _ →+* R) : (Y.map k).fst = k.comp MvPowerSeries.C := by
    rw [← hY, Pt.fst, Pt.map_pull, Pt.map_pull, ← Pt.fst, Pt.germ_fst]; exact RingHom.ext fun a => congrArg k (c.co_alg a)
  have ov {R : Type} [CommRing R] {k : _ →+* R} :
      Ov ((S.eis O N).map MvPowerSeries.C) (x.centre.primeCompl.map MvPowerSeries.C) k ↔ S.Over x.centre (Y.map k).fst := by
    rw [fst]
    exact ⟨fun h => ⟨by simpa only [Ideal.map_map] using h.1, fun a m => h.2 _ ⟨a, m, rfl⟩⟩,
      fun h => ⟨by simpa only [Ideal.map_map] using h.1, fun _ ⟨a, m, e⟩ => e ▸ h.2 a m⟩⟩
  obtain ⟨C, _, u, hu⟩ := exists_isLocalisedAdicCompletion ((S.eis O N).map (MvPowerSeries.C (σ := Fin c.n))) (x.centre.primeCompl.map MvPowerSeries.C)
  have ou := ov.1 hu.toOv
  have val (θ : S.BoundedMeasures 𝔰) {R : Type} [CommRing R] {k : C →+* R} (o : S.Over x.centre (Y.map (k.comp u)).fst) :
      θ.val T (Y.map (k.comp u)) = k (θ.val T (Y.map u)) :=
    θ.val_map T (Y.map u) k ⟨ou.1, fun a h => ou.2 a (mt (@le a) h)⟩ ⟨o.1, fun a h => o.2 a (mt (@le a) h)⟩
  have red {R : Type} [CommRing R] (k : C →+* R) (z : S.eis O N ≤ RingHom.ker ((k.comp u).comp MvPowerSeries.C)) :
      Associated (k (θ.val T (Y.map u))) (k (u W.Z)) := by
    rw [← fst] at z
    have o : S.Over x.centre (Y.map (k.comp u)).fst :=
      ⟨by rw [(Ideal.map_eq_bot_iff_le_ker _).2 z]; infer_instance, fun a h => (ou.2 a h).map k⟩
    simp only [← val θ o, hZ, map_pow, map_prod]
    exact hθ _ _ ⟨o.1, fun a h => o.2 a (mt (@le a) h)⟩ z
  have exp {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] {ρ : Pt O _ A} (hρ : S.Near ρ) (l : ρ.centre ≤ x.centre) :
      ∃ e, W.Exp u (θ.val T (Y.map u)) ρ e ∧ (tors O _ ≤ RingHom.ker ρ → ∀ (θ : S.BoundedMeasures 𝔰) i, e i (θ.val T (Y.map u)) = c.co A (expand θ ρ i T)) := by
    have K (i a) : (W.w i (.C a)).map ρ = .C (ρ a) := (congrArg _ ((W.w i).commutes a)).trans (MvPowerSeries.map_C _ _)
    have o (i) : S.Over x.centre (Y.map ((MvPowerSeries.map ρ).comp (W.w i).toAlgHom.toRingHom)).fst := by
      convert over_at hρ l (c.surj A) i using 1
      rw [fst, fst_at]; exact RingHom.ext fun a => (K i a).trans (c.co_alg _).symm
    choose e he using fun i => hu.lift (ov.2 (o i))
    have eq (i r) : e i (u r) = (W.w i r).map ρ := (RingHom.congr_fun (he i) r).symm
    refine ⟨e, ⟨eq, fun i => ?_⟩, fun ht θ i => ?_⟩
    · rw [← MvPowerSeries.map_map, ← eq]
      exact red ((MvPowerSeries.map (residue A)).comp (e i)) fun a h => by
        simp only [RingHom.mem_ker, RingHom.comp_apply, eq, K, MvPowerSeries.map_C, (residue_eq_zero_iff (ρ a)).2 (hρ.seed.eis_le h), map_zero]
    · rw [← val θ (he i ▸ o i), ← val_at hρ (l.trans le) (c.surj A), ← he, ← hY]
      exact congrArg _ (RingHom.ext (hW.w i ρ ht))
  obtain ⟨e, he, -⟩ := exp near le_rfl
  obtain ⟨j, hj, -⟩ := hx.lift C _ ou.1 ou.2
  have ux := (near.over le_rfl).2
  obtain ⟨L, h1, h2⟩ := W.exists_ideal (M := x.centre.primeCompl) ⟨near.1, ux⟩ hu ((fst u).symm.trans hj) (by
    rw [← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact (red (Ideal.Quotient.mk _) fun a h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem (u.comp MvPowerSeries.C) h)).dvd) he (Θ.val T (Y.map u))
  refine ⟨L, fun R _ g y e o ht z => ?_, fun A _ _ _ _ g hρ ht H => ?_⟩
  · replace o : S.Over x.centre y.fst := ⟨o.1, fun a h => e ▸ (ux a h).map g⟩
    obtain ⟨k, rfl⟩ := hY ▸ exists_factor c ht
    obtain ⟨k, rfl⟩ := hu.lift (ov.2 o)
    obtain rfl : k.comp j = g := (hx.lift R _ o.1 o.2).unique (congrArg k.comp hj) e
    simpa only [val _ o, Ideal.map_sup, Ideal.map_map, z, sup_bot_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
      using Ideal.mem_map_of_mem k h1
  have := charP_residue (p := p) A
  obtain ⟨e, he, K⟩ := exp hρ (x.centre_map_le g)
  exact h2 A g e ⟨hρ.1, fun a h => (ux a h).map g⟩ he (by simpa only [K ht, hW.zeta, c.red_coef] using H)

def Slope (𝔭 : Ideal T.Λ) : Prop := T.zeta ∈ 𝔭 → ∃ η ∈ T.homs ℤ_[p], ∃ η' ∈ T.homs ℤ_[p], ∀ k > 0,
  T.zetaMul η * T.zetaMul η' ^ p ^ k - T.zetaMul η' * T.zetaMul η ^ p ^ k ∉ 𝔭

theorem coprime (hT : T.zeta ∉ fib T ℤ_[p]) (h : S ≤ T) (H : ∀ i j, i < j → Slope ((S.ratios 𝔰 i j).comap (down h))) : Coprime 𝔰 T := by
  rintro A _ _ _ ρ rfl i 𝔓 h𝔓 m
  obtain ⟨c⟩ := nonempty_co T.LevelClassGroup
  have := charP_residue (p := p) A; have := h𝔓.1.1
  obtain ⟨W, hW, -⟩ := c.exists_wd (O := O) (globAt (N := N) S T) (by rwa [c.fib_eq] at hT : c.red _ T.zeta ≠ 0) 1
  have K {i k} (ne : k ≠ i) : ∀ f, W.zeta _ ∣ (W.w i (W.z k)).map (ρ.map (residue A)) * f → W.zeta _ ∣ f := by
    suffices K : ∀ {i k}, k < i → ∀ f, W.zeta _ ∣ (W.w i (W.z k)).map (ρ.map (residue A)) * f → W.zeta _ ∣ f from
      ne.lt_or_gt.elim K fun l => W.symm _ (K l)
    intro i k l
    rw [hW.z, show globAt S T k / globAt S T i = (S.glob k / S.glob i).comp (Lev.lower h) by simp only [globAt, dif_pos h]; rfl,
      ← Pt.pull_pull, Pt.zp_pull_comm]
    refine c.dvd_of_slope _ (fun z => ?_) W.zeta_ne
    obtain ⟨η, a, η', b, H⟩ := H k i l ((residue_eq_zero_iff _).1 z)
    exact ⟨η, a, η', b, fun k hk z => H k hk ((residue_eq_zero_iff _).1 z)⟩
  obtain ⟨k, ne, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m
  obtain ⟨y, n, m⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes h𝔓 m
  rw [c.fib_sup, Ideal.mem_comap, Ideal.mem_span_singleton, c.red_coef, ← hW.zeta] at n m
  rw [map_mul, c.red_taylor] at m
  exact n (K (Finset.ne_of_mem_erase ne) _ (by rwa [hW.z]))

theorem exists_level_large_forall_slope (hT : T.Full) (h : S ≤ T) {s : Set (Ideal S.Λ)} (fin : s.Finite)
    (H : ∀ 𝔭 ∈ s, IsPlain S 𝔭 ∧ (S.zeta ∈ 𝔭 → S.IsLink 𝔭)) (hs : ∀ 𝔭 ∈ s, Spares S T 𝔭) :
    HoldsAtLargerLevel T fun V hV => V.Large ∧ ∀ 𝔭 ∈ s, Slope (𝔭.comap (down (h.trans hV))) := by
  induction s, fin using Set.Finite.induction_on generalizing T with
  | empty => simpa using exists_level_large T hT.witness hT.witnessBar
  | @insert 𝔭 s _ fin ih =>
    have fr := fresh_deep.and ((fin.insert 𝔭).eventually_all.2 fun 𝔭 m => (H 𝔭 m).1.fresh)
    have tr {T V : F.Lev} {𝔭} (a : Spares S T 𝔭) (b : ∀ w ∈ V, w ∉ T → ¬ S.Collides 𝔭 w) : Spares S V 𝔭 :=
      fun w m n => (em (w ∈ T)).elim (a w · n) (b w m)
    simp only [Set.forall_mem_insert] at H hs fr ⊢
    have := H.1.1.prime
    by_cases z : S.zeta ∈ 𝔭
    · refine (exists_level_transcendental_slope hT ((isSimple_of_isLink (H.1.2 z)).up h hs.1)).bind fr fun U hU new K => ?_
      refine (ih (full_mono hT ⟨hU, fun w a b => (new w a b).1.1⟩) (h.trans hU) H.2 fun 𝔮 m => tr (hs.2 𝔮 m) fun w a b => (new w a b).2.2 𝔮 m).mono fr
        fun V hV new' k => ⟨k.1, fun _ => ?_, k.2⟩
      rw [← down_down h (hU.trans hV)]
      exact K V hV fun w a b => mt (collides_down h).1 ((em (w ∈ U)).elim (new w · b) (new' w a)).2.1
    · exact (ih hT h H.2 hs.2).mono fr fun V hV new k => ⟨k.1, fun m => (z ((zeta_mem_down _ (tr hs.1 fun w a b => (new w a b).2.1)).1 m)).elim, k.2⟩

theorem zeta_large (h : T.Large) : T.zeta ∉ fib T ℤ_[p] := zeta_notMem h le_rfl fun _ a b => (b a).elim
end FormalExpansion

theorem exists_level_large_coprime (hS : S.Full) (h : S.DeepLE T) {𝔱 : Ideal (S.𝔸 O N)} (ht : S.IsSeedPt 𝔱) (hs : ∀ 𝔭 ∈ quots S 𝔱, Spares S T 𝔭) :
    HoldsAtLargerLevel T fun V _ => V.Large ∧ Coprime 𝔱 V := by
  have K := FormalExpansion.exists_level_large_forall_slope (full_mono hS h) h.le ({a : Fin N × Fin N | a.1 < a.2}.toFinite.image fun a => S.ratios 𝔱 a.1 a.2)
  simp only [Set.forall_mem_image, Prod.forall, Set.mem_setOf] at K
  refine (K (fun i j l => ?_) fun i j l => ?_).mono Filter.univ_mem fun V hV _ k => ⟨k.1, FormalExpansion.coprime (FormalExpansion.zeta_large k.1) (h.le.trans hV) k.2⟩
  · obtain ⟨k, -, a, b⟩ := ht.seed j (Nat.zero_lt_of_lt l)
    exact ⟨(ratios_free hS ht l.ne).1, fun z => b i l z ▸ a⟩
  · exact hs _ (ratios_mem_quots l.ne)

theorem dvdOver_of_formal [CA.IsCNL A] [PComplete p A] {θ Θ : S.BoundedMeasures 𝔰} (h : S ≤ T) (hT : T.zeta ∉ fib T ℤ_[p]) (hθ : Reduces θ m h) {ρ : Pt O (S.Tor N) A}
    (hρ : S.Near ρ) (le : ρ.centre ≤ 𝔰) (ht : tors O _ ≤ RingHom.ker ρ)
    (H : ∀ i, ∀ 𝔓 ∈ (fib T A ⊔ Ideal.span {coef T A T.zeta}).minimalPrimes, DvdAt T 𝔓 (expand θ ρ i T) (expand Θ ρ i T)) :
    DvdOver θ Θ T ρ := by
  obtain ⟨c⟩ := FormalExpansion.nonempty_co T.LevelClassGroup
  obtain ⟨B, _, _, x, g, rfl, -, ch, hx⟩ := hρ.exists_along
  obtain ⟨L, h1, h2⟩ := FormalExpansion.exists_remainder c hT hθ Θ ch.near hx le
  obtain ⟨W, hW, -⟩ := c.exists_wd (O := O) (globAt (N := N) S T) (by rwa [c.fib_eq] at hT : c.red _ T.zeta ≠ 0) 1
  have := FormalExpansion.charP_residue (p := p) A
  refine fun R _ k y e o t => h1 R (k.comp g) y e o t ?_
  rw [← Ideal.map_map, h2 A g hρ ht fun i => c.test (by rw [c.red_coef, ← hW.zeta]; exact W.zeta_ne) (H i), Ideal.map_bot]
end

theorem associated_of_points {Th : Theory E O} (P : Th.ComplexesTheorems) (hS : S.Large) {𝔰 𝔱 : Ideal (S.𝔸 O (n + 1))} (h𝔰 : S.IsSeedPt 𝔰)
    (h𝔱 : S.IsSeedPt 𝔱) (le : 𝔱 ≤ 𝔰) {θ Θ : S.BoundedMeasures 𝔰} (h : S ≤ T) (hi : T.zeta ∉ fib T ℤ_[p]) (hθ : Reduces θ m h) (hΘ : Reduces Θ m h)
    (H : ∀ (W : Type) [CommRing W] [IsCoef p W] (ρ : Pt O (S.Tor (n + 1)) W), Th.IsPointOfSheet ρ → ρ.centre = 𝔱 → DvdOver θ Θ T ρ)
    [IsLocalRing A] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) A) (hy : Th.IsPointOfSheet y.fst) (hc : y.fst.centre ≤ 𝔰) (ht : tors O _ ≤ RingHom.ker y.snd) :
    Associated (θ.val T y) (Θ.val T y) := by
  obtain ⟨c⟩ := FormalExpansion.nonempty_co T.LevelClassGroup
  obtain ⟨B, _, _, x, ch, hx⟩ := h𝔰.exists_along
  have o := hy.near.over hc
  obtain ⟨g, (e : _ = x.map g), -⟩ := hx.lift A _ o.1 o.2
  rw [e] at hy
  have tor {W : Type} [CommRing W] [IsLocalRing W] {ρ : Pt O (S.Tor (n + 1)) W} (h : Th.IsPointOfSheet ρ) : tors O _ ≤ RingHom.ker ρ :=
    Ideal.map_le_iff_le_comap.1 ((le_sup_right.trans (P.le_sheet hS h.near)).trans h.eq_bot.le)
  have K {θ Θ : S.BoundedMeasures 𝔰} (hθ : Reduces θ m h) (H : ∀ (W : Type) [CommRing W] [IsCoef p W] (ρ : Pt O _ W), Th.IsPointOfSheet ρ → ρ.centre = 𝔱 →
      ∀ i, c.co W (expand θ ρ i T) ∣ c.co W (expand Θ ρ i T)) : Ideal.span {Θ.val T y} ≤ .span {θ.val T y} := by
    obtain ⟨L, h1, h2⟩ := FormalExpansion.exists_remainder c hi hθ Θ ch.near hx le_rfl
    simp only [Ideal.map_eq_bot_iff_le_ker] at h1 h2
    exact Ideal.span_singleton_le_span_singleton.2 <| h1 A g y e o ht fun b hb => (P.on_map_iff hS ch.near hy.near).1 hy <|
      FormalExpansion.mem_sheet_of_points P hS h𝔰 hx h𝔱 le fun W _ _ k a e => h2 W k a.near (tor a) (fun i => .of_mem (Ideal.mem_span_singleton.2 (H W _ a e i))) hb
  have D := fun (W : Type) [CommRing W] [IsCoef p W] (ρ : Pt O _ W) (a : Th.IsPointOfSheet ρ) (e : ρ.centre = 𝔱) =>
    FormalExpansion.formal c a.near (e.trans_le le) (tor a) (H W ρ a e)
  refine AdicCompletionLimits.associated_iff.2 (le_antisymm (K hΘ fun W _ _ ρ a e i => ?_) (K hθ D))
  obtain ⟨q, hq⟩ := D W ρ a e i
  obtain ⟨z, z0, hz⟩ := FormalExpansion.exists_red c a.near (e.trans_le le) hi h m i
  have d := ((hz Θ hΘ).trans (hz θ hθ).symm).dvd
  have ne := (hz θ hθ).ne_zero_iff.2 z0
  simp only [FormalExpansion.BasisModTorsion₂.red, RingHom.comp_apply, hq, map_mul] at d ne ⊢
  exact (IsUnit.of_map (MvPowerSeries.map (residue W)) q (isUnit_of_dvd_one ((mul_dvd_mul_iff_left ne).1 (d.mul_right 1)))).mul_right_dvd.2 dvd_rfl

end ArtinAllFields.BaseChange₃
