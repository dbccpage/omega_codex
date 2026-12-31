import Gln.ArtinConjecture.AllFields.BaseChange.Artin.UniversalTwist
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Katz
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Simple
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Level
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Measure
noncomputable section
namespace ArtinAllFields.BaseChange₃.UniversalTwistPairs
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T V : F.Lev} {S' : F'.Lev} {N n : ℕ} {O W R : Type} [CommRing O] [IsCoef p O]
  [CommRing W] [IsCoef p W] [CommRing R] {Th : Theory E O} {w : Place p}

section
variable {𝔰 𝔱 : Ideal (S.𝔸 O N)} {ρ : Pt O (S.Tor N) W} {x : Pt O (S.Tor N) R}

theorem over_mono (h : S.Over 𝔱 x) (le : 𝔱 ≤ 𝔰) : S.Over 𝔰 x := ⟨h.1, fun a m => h.2 a fun k => m (le k)⟩

def restr (θ : S.BoundedMeasures 𝔰) (le : 𝔱 ≤ 𝔰) : S.BoundedMeasures 𝔱 := ⟨θ.val, fun T _ _ _ _ y g a b => θ.val_map T y g (over_mono a le) (over_mono b le)⟩

theorem isKatz_restr {θ : S.BoundedMeasures 𝔰} (h : Th.IsKatz θ) (le : 𝔱 ≤ 𝔰) (s : S.IsSeedPt 𝔱) : Th.IsKatz (restr θ le) where
  seed := s
  reduce T d := (h.reduce T d).imp fun _ k _ _ y o => k y (over_mono o le)
  euler T d w a b φ c _ _ _ y o l := h.euler T d w a b φ c y o (l.trans le)
  cut T d L _ _ _ x a b ρ c ρ₀ e f g i l := h.cut T d L x a b ρ c ρ₀ e f g i (l.trans le)
  law x o l := h.law x o (l.trans le)

theorem over_pull (h : S.Over 𝔰 x) {f : S'.H →ₜ* S.H} {c : S'.LevelClassGroup →ₜ* S.LevelClassGroup} (e : ∀ a, S.art (f a) = c (S'.art a)) :
    S'.Over (𝔰.comap (push O (torMap N f))) (x.pull (torMap N f)) :=
  ⟨complete_of_le h.1 (Lev.eis_fg.map _) (Ideal.map_le_iff_le_comap.2 fun _ m =>
    Ideal.le_radical (Ideal.mem_map_of_mem x (Lev.eis_le_comap e le_rfl m))), fun _ m => h.2 _ m⟩

theorem over_coef [c : PComplete p R] (h : S.Near ρ) (le : ρ.centre ≤ 𝔰) (f : W →+* R) : S.Over 𝔰 (ρ.map f) :=
  ⟨complete_of_le c.out (Lev.eis_fg.map _) (Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.le_radical (Ideal.mem_span_singleton.2
    (map_natCast f p ▸ map_dvd f (Ideal.mem_span_singleton.1 (IsCoef.maximalIdeal_eq.le (h.seed.eis_le m)))))),
    fun a m => ((AdicCompletionLimits.over_of_near h le).2 a m).map f⟩

theorem atChar_eq (x : Pt O (S.Tor N) R) (i) : atChar x i T = shift x (globAt S T i) := rfl

theorem atChar_fst (x : Pt O (S.Tor N) R) (i) : (atChar x i T).fst = x.map (algebraMap R _) := shift_fst _ _

theorem globAt_eq (h : S ≤ T) (i : Fin N) : globAt S T i = (S.glob i).comp (Lev.lower h) := dif_pos h

theorem map_expand [PComplete p R] (θ : S.BoundedMeasures 𝔰) (h : S.Near ρ) (le : ρ.centre ≤ 𝔰) (i) (g : Pt W T.LevelClassGroup R) :
    θ.val T ((atChar ρ i T).map g) = g (expand θ ρ i T) := by
  refine θ.val_map _ _ _ ?_ (show S.Over 𝔰 ((atChar ρ i T).fst.map g) from ?_) <;> rw [atChar_fst]
  exacts [over_coef h le _, over_coef h le (g.comp (algebraMap W _))]

theorem map_toCl (le : F' ≤ F) (h : S.set ⊆ S'.set) (g : F'.G) : Cl.map (K := F.G) (L := F'.G) le h (S'.toCl g) = S.toCl (res le g) := by
  rw [← cl_coe, Cl.map_cl _ _ g.2]; exact cl_coe (res le g)

theorem lower_self (a) : Lev.lower (le_refl V) a = a := by rw [← V.toCl_out a, Lev.Sd.lower_toCl]

theorem lower_lower (h : S ≤ T) (h' : T ≤ V) (a) : Lev.lower h (Lev.lower h' a) = Lev.lower (h.trans h') a := by
  rw [← V.toCl_out a]; simp only [Lev.Sd.lower_toCl]

theorem push_expand (θ : S.BoundedMeasures 𝔰) (hρ : S.Near ρ) (le : ρ.centre ≤ 𝔰) (i) (h : S ≤ T) (h' : T ≤ V) :
    push W (Lev.lower h') (expand θ ρ i V) = θ.val V ((atChar ρ i T).pull (.prodMap (.id _) (Lev.lower h'))) := by
  have e : (globAt S T i).comp (Lev.lower h') = globAt S V i := by
    rw [globAt_eq h, globAt_eq (h.trans h')]; exact ContinuousMonoidHom.ext fun a => congrArg (S.glob i) (lower_lower h h' a)
  rw [atChar_eq, shift_right, e, ← atChar_eq, map_expand θ hρ le]; rfl

theorem toCl_inertia (hw : w ∉ S) (g : F.G) (h : ↑g ∈ w.I) : S.toCl g = 1 :=
  ((S.has_iff_continuous S.toCl.toMonoidHom).1 fun g m => (QuotientGroup.eq_one_iff g).2 m).2 w hw g h

theorem collides_of_frob {𝔭 : Ideal S.Λ} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) (h : of ℤ_[p] (S.toCl φ) - 1 ∈ 𝔭) : S.Collides 𝔭 w := by
  intro g m
  have := hφ.D_le (H := ((Lev.Sd.ch 𝔭).ker.comap S.toCl.toMonoidHom).map F.G.subtype)
    (F.K.isClosed.isClosedMap_subtype_val _ ((Lev.Sd.isClosed_ker 𝔭).preimage S.toCl.continuous))
    (fun a k => ⟨⟨a, k.2⟩, (congrArg (Lev.Sd.ch 𝔭) (toCl_inertia hw ⟨a, k.2⟩ k.1)).trans (map_one _), rfl⟩) ⟨φ, Lev.Sd.character_eq_one_iff_sub_one_mem.2 h, rfl⟩ ⟨m, g.2⟩
  exact Lev.Sd.character_eq_one_iff_sub_one_mem.1 ((Subgroup.mem_map_iff_mem F.G.subtype_injective).1 this)

variable [IsLocalRing R]

theorem chr_ne (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) {i j} (h : ¬ S.Collides (S.ratios x.centre i j) w) :
    residue R (x.chr (S.glob i (S.toCl φ))) ≠ residue R (x.chr (S.glob j (S.toCl φ))) := fun e => h <| collides_of_frob hw hφ <| by
  rw [Lev.Sd.mem_ratios, map_sub, map_one, mapCoeff_of, map_sub, map_one, push_of, Lev.Sd.glob_div]
  exact (chr_sub_iff x).1 (Ideal.Quotient.eq.1 e)

theorem eval_euler (h : S ≤ T) (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) (hs : ∀ 𝔭 ∈ quots S ρ.centre, ¬ S.Collides 𝔭 w) {α : Fin N → W}
    (h1 : ∀ i, α i - 1 ∈ maximalIdeal W) {k : ℕ} (hk : k = 1 ∨ k = p) (i) :
    Associated (((∏ j, (1 - Polynomial.C ((α j * ρ.chr (S.glob j (S.toCl φ))) ^ k) * Polynomial.X)).map (algebraMap W _)).eval
      (((atChar ρ i T).snd.chr (T.toCl φ) : Iwasawa W T.LevelClassGroup) ^ k)) (1 - (algebraMap W _ (α i) * of W (T.toCl φ)) ^ k) := by
  have e : globAt S T i (T.toCl φ) = S.glob i (S.toCl φ) := by rw [globAt_eq h]; exact congrArg (S.glob i) (Lev.Sd.lower_toCl h φ)
  have t (a b : W) (c : Iwasawa W T.LevelClassGroup) : ((1 - Polynomial.C (a ^ k) * Polynomial.X).map (algebraMap W _)).eval ((algebraMap W _ b * c) ^ k) =
      1 - (algebraMap W _ (a * b) * c) ^ k := by simp [mul_pow, mul_assoc]
  rw [atChar_eq, shift_snd, e, Polynomial.map_prod, Polynomial.eval_prod]
  simp only [t]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Units.mul_inv_cancel_right]
  refine associated_mul_unit_left _ _ (IsUnit.prod_iff.2 fun j m => (isUnit_iff _).2 ((residue_ne_zero_iff_isUnit _).1 fun z => ?_))
  refine chr_ne hw hφ (hs _ (ratios_mem_quots (Finset.ne_of_mem_erase m))) ?_
  generalize ρ.chr (S.glob j (S.toCl φ)) = a, ρ.chr (S.glob i (S.toCl φ)) = b at z ⊢
  have o : residue W (α j) = 1 := Ideal.Quotient.eq.2 (h1 j)
  have : CharP (ResidueField W) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff (p : W)).2 (PComplete.mem_maximalIdeal p W))
  have z : 1 = (residue W a * (residue W b)⁻¹) ^ k := by simpa [o, sub_eq_zero] using z
  refine eq_of_mul_inv_eq_one ?_
  rcases hk with rfl | rfl
  exacts [(z.trans (pow_one _)).symm, frobenius_inj _ k (z.symm.trans (map_one _).symm)]

theorem isLocalHom_coef [PComplete p R] (f : W →+* R) : IsLocalHom f := ⟨fun _ u => by_contra fun m => PComplete.mem_maximalIdeal p R
  (isUnit_of_dvd_unit (map_natCast f p ▸ map_dvd f (Ideal.mem_span_singleton.1 (IsCoef.maximalIdeal_eq.le m))) u)⟩

theorem centre_coef [PComplete p R] (f : W →+* R) : (ρ.map f).centre = ρ.centre := have := isLocalHom_coef f; ρ.centre_map f

theorem on_coef [PComplete p R] (P : Th.ComplexesTheorems) (hS : S.Large) {ρ : Pt O (S.Tor (n + 1)) W} (h : Th.IsPointOfSheet ρ) (f : W →+* R) : Th.IsPointOfSheet (ρ.map f) :=
  P.on_map hS h ⟨(over_coef h.near le_rfl f).1, by rw [centre_coef]; exact h.near.seed⟩

def spt (h : S ≤ V) (y : Pt O (S.Tor N × V.LevelClassGroup) R) (k : Fin N) : Ideal V.Λ := (y.pull (Lev.mulTw h k)).zp.centre

instance (h : S ≤ V) (y : Pt O (S.Tor N × V.LevelClassGroup) R) (k) : (spt h y k).IsPrime := Ideal.comap_isPrime _ _

structure IsAttachable (h : S ≤ V) (y : Pt O (S.Tor N × V.LevelClassGroup) R) (i : Fin N) : Prop where
  tors : tors O _ ≤ RingHom.ker y.snd
  link : V.IsLink (spt h y i)
  unit : ∀ k ≠ i, V.zeta ∉ spt h y k

def Dbl (θ : S.BoundedMeasures 𝔰) (y : Pt O (S.Tor N × V.LevelClassGroup) R) : Prop := θ.val V y = 0 ∧ V.int (θ.val V (vary y)) F.dε = 0

theorem mem_congr {J : Ideal R} {a b : R} (h : a - b ∈ J) : a ∈ J ↔ b ∈ J := by rw [← J.add_mem_iff_right h (b := b), sub_add_cancel]

theorem spt_pull_toTor (hS : S.HasSplitArtinAndInjectiveUnits) (hV : V.HasSplitArtinAndInjectiveUnits) (h : S ≤ V) {y : Pt O (V.Tor N × V.LevelClassGroup) R} (hy : V.Near y.fst) (hu : V.Unr S y.fst) :
    spt h (y.pull ((S.toTor V N le_rfl).prodMap (.id _))) = spt le_rfl y := by
  funext k
  rw [spt, Pt.pull_pull]
  refine Ideal.ext fun μ => mem_congr (J := maximalIdeal R) (y.pull_sub_mem (fun a => ?_) _)
  refine chr_sub_mem y (a := S.toTor V N le_rfl (S.emb k (S.sec (Lev.lower h a)))) (b := V.emb k (V.sec (Lev.lower le_rfl a))) ?_ a
  rw [lower_self, Lev.torMap_emb, ← map_div]
  refine hu.sub_one_mem h hy.seed.eis_le k ?_
  rw [map_div, map_div, S.map_art_mapH_eq_art h, hS.artin_section, hV.artin_section, div_self']

theorem att_of_att_pull_toTor (hS : S.HasSplitArtinAndInjectiveUnits) (hV : V.HasSplitArtinAndInjectiveUnits) (h : S ≤ V) {y : Pt O (V.Tor N × V.LevelClassGroup) R} (hy : V.Near y.fst) (hu : V.Unr S y.fst) {i}
    (a : IsAttachable h (y.pull ((S.toTor V N le_rfl).prodMap (.id _))) i) : IsAttachable le_rfl y i := by
  obtain ⟨a, b, c⟩ := a
  rw [spt_pull_toTor hS hV h hy hu] at b c
  rw [snd_pull, Pt.pull_id] at a
  exact ⟨a, b, c⟩
end

variable {𝔰 : Ideal (S.𝔸 O (n + 1))} {ρ : Pt O (S.Tor (n + 1)) W} {θ Θ : S.BoundedMeasures 𝔰} {i : Fin (n + 1)}

theorem IsAttachable.near [IsLocalRing R] {y : Pt O (V.Tor (n + 1) × V.LevelClassGroup) R} (a : IsAttachable le_rfl y i) (hV : V.HasSplitArtinAndInjectiveUnits) (hy : V.Near y.fst) :
    V.Near (y.pull (addInv V _)) ∧ ∀ ψ, V.IsTransverse (V.ratios y.fst.centre) ψ → V.zetaDifferential ψ ∉ spt le_rfl y i →
      V.IsTransverse (V.ratios (y.pull (addInv V _)).centre) ψ :=
  (near_addInv hV hy i a.link fun k n => not_not.1 (a.unit k n)).imp_right fun h ψ t u => h ψ t (not_not.1 u)

structure Raises (Th : Theory E O) [IsLocalRing R] (x : Pt O (S.Tor N) R) (x' : Pt O (V.Tor N) R) : Prop where
  low : Th.IsPointOfSheet x
  up : Th.IsPointOfSheet x'
  unr : V.Unr S x'
  eq : x'.pull (S.toTor V N le_rfl) = x

omit [IsCoef p O] [IsCoef p W] in
theorem unr_map {x : Pt O (V.Tor N) W} (h : V.Unr S x) (f : W →+* R) : V.Unr S (x.map f) := fun w a g b i =>
  Units.ext (by rw [Pt.coe_chr_map, h w a g b i]; exact map_one f)

theorem exists_raises (P : Th.ComplexesTheorems) (hS : S.Large) (hV : V.Large) (hρ : Th.IsPointOfSheet ρ) (hA : Adm S (quots S ρ.centre) V) :
    ∃ ρ' : Pt O (V.Tor (n + 1)) W, Raises Th ρ ρ' ∧ ρ'.centre = upSeed hA.1.le ρ.centre :=
  (exists_raise P hS hV hA.1.le hρ (isSeedPt_up (P.hypU hS) (P.hypU hV) _ hρ.near.seed fun _ _ l => hA.2 _ (ratios_mem_quots l.ne)).1).imp
    fun _ h => ⟨⟨hρ, h.1, h.2.1, h.2.2.1⟩, h.2.2.2.1⟩

theorem Raises.on_iff [IsLocalRing R] [PComplete p R] {ρ' : Pt O (V.Tor (n + 1)) W} (r : Raises Th ρ ρ') (P : Th.ComplexesTheorems) (hS : S.Large) (hV : V.Large)
    (hθ : Th.IsKatz θ) (le : ρ.centre ≤ 𝔰) (hr : S.IsRegularPt ρ.centre) (hA : Adm S (quots S ρ.centre) V) {f : W →+* R}
    {y : Pt O (V.Tor (n + 1) × V.LevelClassGroup) R} (e : y.fst = ρ'.map f) (a : IsAttachable le_rfl y i) :
    Th.IsPointOfSheet (y.pull (addInv V _)) ↔ Dbl θ (y.pull ((S.toTor V _ le_rfl).prodMap (.id _))) := by
  have o : Th.IsPointOfSheet y.fst := e ▸ on_coef P hV r.up f
  have e₀ : (y.pull ((S.toTor V _ le_rfl).prodMap (.id _))).fst = ρ.map f := by rw [fst_pull, e, Pt.map_pull, r.eq]
  have nr := (a.near (P.hypU hV) o.near).1
  refine Iff.trans ⟨fun h => h.eq_bot, fun h => ⟨nr, h⟩⟩ ?_
  rw [sheet_addInv P hS hV hθ o (e ▸ unr_map r.unr f) a.tors nr rfl (by rw [e₀]; exact on_coef P hS r.low f) (by rwa [e₀, centre_coef])
    (by rwa [e₀, centre_coef]) (by rwa [e₀, centre_coef]), Ideal.span_eq_bot, Set.forall_mem_insert]
  exact and_congr_right' forall_eq

theorem memAt_of_points {A : Type} [CommRing A] [IsNoetherianRing A] {𝔓 I : Ideal A} [𝔓.IsPrime] (hp : (p : A) ∈ 𝔓) {a : A}
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] [PComplete p R] (g : A →+* R), (maximalIdeal R).comap g = 𝔓 → I ≤ RingHom.ker g → g a = 0) :
    MemAt 𝔓 I a := by
  refine (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔓.primeCompl (Localization.AtPrime 𝔓) I a).1 (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ le => ?_)
  have e : (maximalIdeal R).comap (q.comp (algebraMap A _)) = 𝔓 := Ideal.ext fun a =>
    (isUnit_map_iff q _).not.trans (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔓 a)
  have : PComplete p R := .of_mem (maximalIdeal R) (by simpa using e.ge hp)
  exact h R _ e fun _ m => le (Ideal.mem_map_of_mem _ m)

theorem tors_le_ker [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} (P : Th.ComplexesTheorems) (hS : S.Large) (h : Th.IsPointOfSheet x) : tors O _ ≤ RingHom.ker x :=
  Ideal.map_le_iff_le_comap.1 (le_sup_right.trans ((P.le_sheet hS h.near).trans h.eq_bot.le))

theorem dbl_atChar [PComplete p R] (hρ : S.Near ρ) (le : ρ.centre ≤ 𝔰) (i) (g : Pt W V.LevelClassGroup R) (μ : S.BoundedMeasures 𝔰) :
    Dbl μ ((atChar ρ i V).map g) ↔ g (expand μ ρ i V) = 0 ∧ g (diff V (expand μ ρ i V)) = 0 := by
  rw [Dbl, atChar_eq, vary_shift, ← atChar_eq, map_expand μ hρ le, map_expand μ hρ le, diff, Lev.map_int _ Lev.isFn_dε, ← Pt.taylor_apply]

theorem mem_spt_iff_taylor_mem_centre [IsLocalRing R] (h : S ≤ V) (g : Pt W V.LevelClassGroup R) (k μ) :
    μ ∈ spt h ((atChar ρ i V).map g) k ↔ (ρ.pull (globAt S V k / globAt S V i)).zp.taylor μ ∈ g.centre := by
  rw [← shift_graph, globAt_eq h k, spt, Pt.map_pull, Pt.padicIntPoint_map, atChar_eq, Ideal.mem_comap, Ideal.mem_comap, Pt.map_apply, Lev.mulTw]

theorem spt_atChar_eq_comap_centre [IsLocalRing R] (h : S ≤ V) (g : Pt W V.LevelClassGroup R) : spt h ((atChar ρ i V).map g) i = g.centre.comap (coef V W) :=
  Ideal.ext fun μ => by rw [mem_spt_iff_taylor_mem_centre, div_self', taylor_one]; exact Ideal.mem_comap.symm

theorem att_map_atChar_of_isLink [IsLocalRing R] (h : S ≤ V) {g : Pt W V.LevelClassGroup R} (z : tors O _ ≤ RingHom.ker ρ) (ker : tors W _ ≤ RingHom.ker g)
    (l : V.IsLink (g.centre.comap (coef V W))) (u : others ρ i V ∉ g.centre) : IsAttachable h ((atChar ρ i V).map g) i := by
  refine ⟨(Pt.augIdeal_le_ker _).2 fun a t => Units.ext ?_, by rwa [spt_atChar_eq_comap_centre], fun k n m =>
    u (Ideal.prod_mem _ (Finset.mem_erase.2 ⟨n, Finset.mem_univ k⟩) ((mem_spt_iff_taylor_mem_centre h g k _).1 m))⟩
  rw [Pt.snd, Pt.map_pull, Pt.coe_chr_map, atChar_eq, ← Pt.snd, shift_snd,
    ρ.augIdeal_le_ker.1 z (globAt S V i a) ((globAt S V i).toMonoidHom.isOfFinOrder t), inv_one, Units.val_one, map_one, one_mul]
  exact congrArg Units.val (g.augIdeal_le_ker.1 ker a t)

theorem exists_pair_up {ρ' : Pt O (V.Tor (n + 1)) W} (r : Raises Th ρ ρ') (i) (g : Pt W T.LevelClassGroup R) :
    ∃ y : Pt O (V.Tor (n + 1) × T.LevelClassGroup) R, y.fst = ρ'.map (g.comp (algebraMap W _)) ∧
      (atChar ρ i T).map g = y.pull ((S.toTor V _ le_rfl).prodMap (.id _)) :=
  ⟨(shift ρ' ((S.toTor V _ le_rfl).comp (globAt S T i))).map g, by rw [Pt.fst, Pt.map_pull, ← Pt.fst, shift_fst, Pt.map_map],
    by rw [Pt.map_pull, shift_left, r.eq, atChar_eq]⟩

theorem comap_coef (h : T ≤ V) (𝔓 : Ideal (Iwasawa W T.LevelClassGroup)) :
    (𝔓.comap (push W (Lev.lower h))).comap (coef V W) = (𝔓.comap (coef T W)).comap (down h) := Ideal.ext fun μ => by
  simp only [Ideal.mem_comap, push_mapCoeff]; rfl

theorem hasLinks_of_points {S₁ : F.Lev} {𝓝 ψ} (P : Th.ComplexesTheorems) (hS : S.Large) (hρ : Th.IsPointOfSheet ρ) (le : ρ.centre ≤ 𝔰) (h₁ : S ≤ S₁)
    (hF : IsFrame S₁ 𝓝 ψ (others ρ i)) (Q : ∀ V : F.Lev, Ideal V.Λ → Prop)
    (later : ∀ T, Adm S₁ 𝓝 T → ∀ 𝔭, T.IsLink 𝔭 → T.zetaDifferential (bar ψ) ∉ 𝔭 → HoldsAtLargerLevel T fun V h => V.Large ∧ Q V (𝔭.comap (down h)))
    (H : ∀ V, Adm S₁ 𝓝 V → V.Large → ∃ ρ' : Pt O (V.Tor (n + 1)) W, Raises Th ρ ρ' ∧
      ∀ (R : Type) [CommRing R] [IsLocalRing R] [PComplete p R] (f : W →+* R) (y : Pt O (V.Tor (n + 1) × V.LevelClassGroup) R), y.fst = ρ'.map f →
        IsAttachable le_rfl y i → Q V (spt le_rfl y i) → V.zetaDifferential (bar ψ) ∉ spt le_rfl y i →
        Dbl θ (y.pull ((S.toTor V _ le_rfl).prodMap (.id _))) → Dbl Θ (y.pull ((S.toTor V _ le_rfl).prodMap (.id _)))) :
    HasLinks S₁ 𝓝 ψ (others ρ i) (expand θ ρ i) (expand Θ ρ i) := by
  intro T hT 𝔓 _ hυ hl ht
  have hψ := S₁.homs_mono hT.1.le hF.hom
  have hb : bar ψ ∈ T.homs (ZMod p) := ⟨fun a b => by simp [bar, hψ.1], fun a m => by simp [bar, hψ.2 a m]⟩
  replace ht := (dzeta_bar_mem hl.p_mem hψ).not.2 ht
  obtain ⟨V, h, hA, sp, hV, q⟩ := hT.exists_admissible_larger_level hF.finite hF.plain (isPlain_of_isZero (full_mono hF.large.toFull hT.1) hl.toIsZero) (later T hT _ hl ht)
  have hSV : S ≤ V := h₁.trans hA.1.le
  refine ⟨V, h, hA, sp, fun a m => memAt_of_points (p := p) (by simpa using hl.p_mem) fun R _ _ _ g c ker => ?_⟩
  have dbl := dbl_atChar hρ.near le i g
  have si := spt_atChar_eq_comap_centre (ρ := ρ) (i := i) hSV g
  have att := att_map_atChar_of_isLink (i := i) hSV (tors_le_ker P hS hρ) (le_sup_left.trans ker)
  rw [Pt.centre, c, comap_coef] at si att
  replace att := att (isLink_up hl h sp) fun m => hυ (𝔓.mem_of_dvd (hF.lower T V h hT hA).dvd m)
  obtain ⟨ρ', r, H⟩ := H V hA hV
  obtain ⟨y, e, e₀⟩ := exists_pair_up r i g
  have nr : V.Near y.fst := e ▸ (on_coef P hV r.up _).near
  have un : V.Unr S y.fst := e ▸ unr_map r.unr _
  rw [e₀] at att si dbl
  rw [spt_pull_toTor (P.hypU hS) (P.hypU hV) hSV nr un] at si
  have := (dbl Θ).1 (H R _ y e (att_of_att_pull_toTor (P.hypU hS) (P.hypU hV) hSV nr un att) (si ▸ q) (by rwa [si, dzeta_mem_down hl.toIsZero h sp hb])
    ((dbl θ).2 ⟨ker (Ideal.mem_sup_right (Ideal.subset_span (.inl rfl))), ker (Ideal.mem_sup_right (Ideal.subset_span (.inr rfl)))⟩))
  rcases m with rfl | rfl
  exacts [this.1, this.2]

end ArtinAllFields.BaseChange₃.UniversalTwistPairs
