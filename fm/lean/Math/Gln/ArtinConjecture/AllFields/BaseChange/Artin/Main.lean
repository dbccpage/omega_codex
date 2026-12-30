import Gln.ArtinConjecture.AllFields.BaseChange.Artin.Step
import Gln.ArtinConjecture.AllFields.BaseChange.Artin.Norm
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing UniversalTwistPairs
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n : ℕ} {O W : Type} [CommRing O] [IsCoef p O]
  [CommRing W] [IsCoef p W] {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Θ Θ₀ : S.BoundedMeasures 𝔰} {ψ : F.G → ℤ_[p]} {ρ : Pt O (S.Tor (n + 1)) W}

structure IsArtinPair (Th : Theory E O) (F' : Fld E) (ψ : F.G → ℤ_[p]) (θ Θ : S.BoundedMeasures 𝔰) : Prop where
  partI : Th.ComplexesTheorems
  congr : Th.Congruence
  hom : ψ ∈ S.homs ℤ_[p]
  le : F' ≤ F
  step : S.HasStep (S.above le) (bar ψ)
  katz : Th.IsKatz θ
  transverse : S.IsTransverse (S.ratios 𝔰) (bar ψ)
  upper : ∃ θ' : (S.above le).BoundedMeasures (baseChangeSeed le 𝔰), Th.IsKatz θ' ∧ ∀ (T : F.Lev) (R : Type) [CommRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R),
    Θ.val T y = θ'.val (T.above le) (y.pull (((S.above le).toTor S _ le).prodMap (Cl.map (K := F.G) (L := F'.G) le le_rfl)))

namespace IsArtinPair
variable (h : IsArtinPair Th F' ψ θ Θ)
include h

theorem exists_eq : ∃ θ' : (S.above h.le).BoundedMeasures (baseChangeSeed h.le 𝔰), Th.IsKatz θ' ∧ Θ = baseChangeMeasure h.le θ' := h.upper.imp fun _ k => ⟨k.1, by
  cases Θ; unfold baseChangeMeasure; congr 1; funext T R _ y; exact k.2 T R y⟩

theorem reduces (hT : S.DeepLE T) : Reduces Θ p hT.le := fun R _ y o ker => by
  obtain ⟨θ', k, e⟩ := h.exists_eq
  rw [e]
  refine (reduces_of_isKatz k (UniversalTwistPairs.deep_above h.le hT) R (bcP h.le y) (over_baseChangeSeed_bcP _ o) (by rw [bcP_fst]; exact Lev.eis_le_comap (art_mapH_above_eq_nu_art h.le) ker)).trans ?_
  rw [pow_one, ← Finset.prod_pow]
  exact .prod _ _ _ fun i _ => (Associated.of_eq (sub_eq_zero.1 (Ideal.mem_bot.1
    (zp_mulTw_bcP_sub_mem h.le (h.partI.hypU h.step.large) (h.partI.hypU h.step.large') hT.le (y := y) ker i _)))).trans
    (kida_pt h.step.step (S.homs_mono hT.le h.step.mem) _ (by simpa using ker Lev.p_mem_eis))

theorem transverse_le {𝔱} (le : 𝔱 ≤ 𝔰) : S.IsTransverse (S.ratios 𝔱) (bar ψ) := fun i j l a b =>
  h.transverse i j l (Ideal.comap_mono le a) (Ideal.comap_mono le b)

variable (hρ : Th.IsPointOfSheet ρ) (le : ρ.centre ≤ 𝔰) (hg : Minimal S.IsSeedPt ρ.centre) (i : Fin (n + 1))
include hρ le

theorem euler (h₀ : IsNormOf (bar ψ) θ Θ₀) (hT : S.DeepLE T) {w : Place p} (hw : w ∉ T) (hA : Adm S (quots S ρ.centre) (T.add w)) {φ : F.G}
    (hφ : w.IsFrob F.G φ) : ∃ α : W, α - 1 ∈ maximalIdeal W ∧
    Associated (push W (Lev.lower (T := T.add w) fun _ => Or.inl) (expand θ ρ i (T.add w))) ((1 - algebraMap W _ α * of W (T.toCl φ)) * expand θ ρ i T) ∧
    ∀ μ ∈ ({Θ₀, Θ} : Set _), Associated (push W (Lev.lower (T := T.add w) fun _ => Or.inl) (expand μ ρ i (T.add w)))
      ((if bar ψ φ = 0 then (1 - algebraMap W _ α * of W (T.toCl φ)) ^ p else 1 - (algebraMap W _ α * of W (T.toCl φ)) ^ p) * expand μ ρ i T) := by
  obtain ⟨θ', k, e⟩ := h.exists_eq
  have s := h.step
  have nS : w ∉ S := fun m => hw (hT.le m)
  have d := hA.1.deep w (T.mem_add_self w) nS
  obtain ⟨α, h1, hα, up⟩ := euler_baseChangeMeasure s.step s.mem h.partI h.congr s.large s.large' s.deep k hρ le (h.transverse_le le) hT hw d hφ hA
  have a := expand_euler h.partI s.large h.katz hρ le hT hw d hφ (fun _ m => hA.2 _ m w (T.mem_add_self w) nS) h1 hα i
  refine ⟨α i, h1 i, a, Set.forall_mem_insert.2 ⟨?_, fun μ m => ?_⟩⟩
  · obtain ⟨c, hc⟩ := T.mem_homs_iff.1 (S.homs_mono hT.le s.mem)
    have b := h₀.isNm_expand hρ.near le i hA.1.le (c := c.comp (Lev.lower (T.le_add w)).toMonoidHom) fun g => by rw [hc, ← Lev.Sd.lower_toCl (T.le_add w)]; rfl
    rw [hc]
    exact (b.push (φ := Lev.lower (T.le_add w)) (c' := c) fun _ => rfl).associated ((CharacterTwistNorm.isNm_euler_factor (α i) (T.toCl φ)).mul (h₀.isNm_expand hρ.near le i hT.le hc)) a
  · rw [Set.mem_singleton_iff.1 m, e]
    by_cases z : bar ψ φ = 0 <;> simpa only [z, if_true, if_false, pow_one] using up i

theorem isSystem (h₀ : IsNormOf (bar ψ) θ Θ₀) {μ} (m : μ ∈ ({Θ₀, Θ} : Set _)) (r : ∀ T (h : S.DeepLE T), Reduces μ p h.le) :
    IsSystem S (quots S ρ.centre) (others ρ i) p (expand μ ρ i) := by
  refine ⟨(Fact.out : p.Prime).pos, fun T a => (r T a.1).expand hρ.near le i, fun T a w hw b φ f => ?_⟩
  obtain ⟨α, h1, -, k⟩ := h.euler hρ le i h₀ a.1 hw b f
  have mem {a} (m : a ∈ maximalIdeal W) : algebraMap W _ a ∈ fib T W := Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m)
  have key {A : Type} [CommRing A] {J : Ideal A} (hp : (p : A) ∈ J) {a : A} (ha : a - 1 ∈ J) (x : A) :
      (if bar ψ φ = 0 then (1 - a * x) ^ p else 1 - (a * x) ^ p) - (1 - x) ^ p ∈ J := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (1 - Ideal.Quotient.mk J x) (Ideal.Quotient.mk J x)
    rw [← Ideal.Quotient.eq] at ha ⊢
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at hp
    split_ifs
    · simp [ha]
    · simpa [ha, hp, sub_eq_iff_eq_add] using e
  exact ⟨_, k μ m, key (by simpa using mem (PComplete.mem_maximalIdeal p W)) (by simpa using mem h1) _⟩

theorem mem_range : expand Θ ρ i T ∈ (push W (nu h.le T)).range := by
  obtain ⟨θ', -, e⟩ := h.upper
  have k : bcP h.le (atChar ρ i T) =
      ((UniversalTwistPairs.shift ρ ((globAt S T i).comp (nu h.le T))).pull (((S.above h.le).toTor S _ h.le).prodMap (.id _))).map (push W (nu h.le T)).toRingHom := by
    rw [← Pt.map_pull, ← shift_right, bcP, UniversalTwistPairs.atChar_eq]; exact (pull_tri _ fun _ => rfl).symm
  rw [show expand Θ ρ i T = θ'.val _ (bcP h.le (atChar ρ i T)) from e T _ _, k, θ'.val_map]
  · exact AlgHom.mem_range_self _ _
  · rw [UniversalTwistPairs.fst_pull, shift_fst]; exact UniversalTwistPairs.over_pull (over_coef hρ.near le _) (art_mapH_above_eq_nu_art h.le)
  · rw [← k]; refine over_baseChangeSeed_bcP _ ?_; rw [UniversalTwistPairs.atChar_fst]; exact over_coef hρ.near le _

theorem dvdAt (h₀ : IsNormOf (bar ψ) θ Θ₀) (d : S.DeepLE T) (hr : Reduces Θ₀ p d.le) {𝔓} (g : IsGood T ψ (others ρ i T) 𝔓)
    (dv : DvdAt T 𝔓 (expand θ ρ i T) (expand Θ ρ i T)) : DvdAt T 𝔓 (expand Θ₀ ρ i T) (expand Θ ρ i T) := by
  have s := h.step.step
  have pr := g.minimal.1.1
  obtain ⟨c, hc⟩ := T.mem_homs_iff.1 (S.homs_mono d.le h.step.mem)
  have hν (a) : c a = 1 ↔ ∃ b, nu h.le T b = a := by
    refine ⟨fun e => ⟨Lev.toCl _ ⟨T.out a, (s.ker _).2 (by rw [hc, T.toCl_out, e]; rfl)⟩, (nu_toCl _ _).trans (T.toCl_out a)⟩, ?_⟩
    rintro ⟨b, rfl⟩
    rw [← Lev.toCl_out _ b, nu_toCl, ← toAdd_eq_zero, ← hc, ← s.ker]; exact (Lev.out _ b).2
  have nm := h₀.isNm_expand hρ.near le i d.le hc
  obtain ⟨u, hu⟩ := (reduces_of_isKatz h.katz d).expand hρ.near le i
  obtain ⟨v, hv⟩ := hr.expand hρ.near le i
  obtain ⟨γ, ne⟩ := Function.ne_iff.1 s.ne_zero
  rw [pow_one, ← mul_assoc, mul_right_comm] at hu
  rw [mul_pow, ← mul_assoc, mul_right_comm] at hv
  refine dvdAt_of_invariant (S.homs_mono d.le h.hom) g ?_ ?_ hu hv (nu h.le T) (fun b => ?_)
    (nm.mem_range hν ⟨T.toCl γ, by rwa [Ne, ← toAdd_eq_zero, ← hc]⟩) (h.mem_range hρ le i)
    ⟨1, pr.one_notMem, Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (nm.dvd.mul_left _))⟩ dv
  · exact pr.mul_notMem (𝔓.notMem_of_isUnit u.isUnit) g.notMem
  · exact pr.mul_notMem (𝔓.notMem_of_isUnit v.isUnit) fun m => g.notMem (pr.mem_of_pow_mem _ m)
  · rw [hc, T.toCl_out, toAdd_eq_zero, hν]; exact ⟨b, rfl⟩

theorem exists_raises (a : Adm S (quots S ρ.centre) T) (L : T.Large) : ∃ ρ' : Pt O (T.Tor (n + 1)) W, Raises Th ρ ρ' ∧
    T.IsTransverse (T.ratios ρ'.centre) (bar ψ) ∧ ((T.above h.le).Large → Raises Th (bc ρ h.le) (bc ρ' h.le)) := by
  have s := h.step
  have P := h.partI
  obtain ⟨θ', k, -⟩ := h.upper
  obtain ⟨ρ', r, c⟩ := UniversalTwistPairs.exists_raises P s.large L hρ a
  have sd := UniversalTwistPairs.isSeedPt_baseChangeSeed_of_isTransverse s.step s.mem s.large.toFull (P.hypU s.large') hρ.near.seed le (h.transverse_le le) k.seed
  have a' := UniversalTwistPairs.adm_above s.step s.mem (P.hypU s.large) (P.hypU s.large') hρ.near.seed a
  have t : T.IsTransverse (T.ratios ρ'.centre) (bar ψ) := by
    rw [c]; exact (isSeedPt_up (P.hypU s.large) (P.hypU L) _ hρ.near.seed fun _ _ l => a.2 _ (ratios_mem_quots l.ne)).2 _ s.mem (h.transverse_le le)
  refine ⟨ρ', r, t, fun L' => ⟨on_baseChange₂ P h.congr s.step s.mem s.large s.large' (fun w m => .inr (s.deep w m)) hρ (h.transverse_le le) sd,
    on_baseChange₂ P h.congr s.step (S.homs_mono a.1.le s.mem) L L' (fun w m => .inr (s.deep.of_deepLE a.1 w m)) r.up t ?_, UniversalTwistPairs.unramified_baseChange₃ _ r.unr, ?_⟩⟩
  · rw [Pt.centre_pull, c, ← baseChangeSeed, baseChangeSeed_upSeed h.le (P.hypU s.large) (P.hypU s.large') _ hρ.near.seed.eis_le]
    exact (isSeedPt_up (P.hypU s.large') (P.hypU L') _ sd fun _ _ l => a'.2 _ (ratios_mem_quots l.ne)).1
  · rw [← r.eq]; exact pull_sq _ (UniversalTwistPairs.toTor_comm h.le)

include hg

theorem isFrame : IsFrame S (quots S ρ.centre) ψ (others ρ i) :=
  isFrame_others h.step.large hρ.near (general_regular h.step.large hg) h.hom (step_lift h.step.large.toFull h.step.step h.step.mem).2 i

theorem hasLinks : HasLinks S (quots S ρ.centre) ψ (others ρ i) (expand θ ρ i) (expand Θ ρ i) := by
  have s := h.step
  have P := h.partI
  refine hasLinks_of_points P s.large hρ le le_rfl (h.isFrame hρ le hg i) (fun V 𝔭 => (V.above h.le).Large ∧ (V.above h.le).IsLink (𝔭.comap (norm V h.le)))
    (fun T a 𝔭 l t => UniversalTwistPairs.exists_level_large_isLink_above s.step (S.homs_mono a.1.le s.mem) (full_mono s.large.toFull a.1) l t) fun V a L => ?_
  obtain ⟨ρ', r, t, r'⟩ := h.exists_raises hρ le a L
  obtain ⟨θ', k, eΘ⟩ := h.exists_eq
  obtain ⟨ψ', lay⟩ := exists_layer_of_step s.step
  refine ⟨ρ', r, fun R _ _ _ f y e att ⟨L', l⟩ tr d => ?_⟩
  have m := S.homs_mono a.1.le s.mem
  have nr : V.Near y.fst := by rw [e]; exact (on_coef P L r.up f).near
  have att' := isAttachable_bcP s.step m (P.hypU L) (P.hypU L') nr att l
  have e' : (bcP h.le y).fst = (bc ρ' h.le).map f := by rw [bcP_fst, e, bc, Pt.map_pull]
  have o := on_baseChange₂ P h.congr s.step m L L' (fun w m => .inr (s.deep.of_deepLE a.1 w m))
    ((r.on_iff P s.large L h.katz le (general_regular s.large hg) a e att).2 d) ((att.near (P.hypU L) nr).2 _ (by rwa [e, centre_coef]) tr)
  rw [bc_pull_addInv] at o
  have d' := ((r' L').on_iff P s.large' L' k (by rw [Pt.centre_pull]; exact Ideal.comap_mono le)
    (by rw [Pt.centre_pull]; exact general_regular_above s.large hg h.hom s.step.ne_zero lay (P.hypU s.large'))
    (by rw [Pt.centre_pull]; exact UniversalTwistPairs.adm_above s.step s.mem (P.hypU s.large) (P.hypU s.large') hρ.near.seed a) e' att').1
    (o (att'.near (P.hypU L') (by rw [e']; exact (on_coef P L' (r' L').up f).near)).1.seed)
  rw [eΘ]
  refine dbl_baseChangeMeasure s.step (by rw [UniversalTwistPairs.fst_pull, e, Pt.map_pull, r.eq]; exact over_coef hρ.near le f) ((congrArg (Dbl θ') ?_).mp d')
  exact pull_sq y fun t => Prod.ext (UniversalTwistPairs.toTor_comm h.le t.1) rfl

theorem dvdOver (h₀ : IsNormOf (bar ψ) θ Θ₀) (hr : ∀ T (h : S.DeepLE T), Reduces Θ₀ p h.le) : DvdOver Θ₀ Θ S ρ := by
  have L := h.step.large
  have sp (𝔭) : Spares S S 𝔭 := fun _ a b => (b a).elim
  have sy (i) := h.isSystem hρ le i h₀ (.inr rfl) fun _ => h.reduces
  refine dvdOver_of_good hρ.near le L le_rfl h.step.deep (zeta_notMem L le_rfl fun _ a b => (b a).elim) (h.isFrame hρ le hg) ⟨.refl S, fun _ _ => sp _⟩
    (fun _ _ => sp _) (fun U a => hr U a.1) (fun i => h.isSystem hρ le i h₀ (.inl rfl) hr) sy (UniversalTwistPairs.tors_le_ker h.partI L hρ) fun i U a 𝔓 g => ?_
  refine h.dvdAt hρ le i h₀ a.1 (hr U a.1) g (dvdAt_of_links (h.isFrame hρ le hg i) (isSystem_expand h.partI L h.katz hρ le i) (sy i)
    (fun T a w hw b φ f ne => ?_) (h.hasLinks hρ le hg i) a g)
  obtain ⟨α, h1, k, k'⟩ := h.euler hρ le i h₀ a.1 hw b f
  rw [if_neg ne] at k'
  exact ⟨α, h1, k, k' _ (.inr rfl)⟩
end IsArtinPair

theorem artin (P : Th.ComplexesTheorems) (C : Th.Congruence) : Th.Artin := by
  intro F F' S S' ψ s
  have le := s.step.le
  obtain rfl : S' = S.above le := SetLike.coe_injective s.set_eq.symm
  obtain ⟨ψ, hψ, rfl⟩ := (step_lift s.large.toFull s.step s.mem).1
  intro n 𝔰 𝔰' θ θ' k k' R _ _ y o c t tr y' e sd c' z η hz hη
  obtain rfl : y' = bcP le y := e
  rw [bcP_fst, Pt.centre_pull] at sd c'
  have h : IsArtinPair Th F' ψ (UniversalTwistPairs.restr θ c) (baseChangeMeasure le (UniversalTwistPairs.restr θ' c')) :=
    ⟨P, C, hψ, le, s, isKatz_restr k c o.near.seed, tr, _, isKatz_restr k' c' sd, fun _ _ _ _ => rfl⟩
  obtain ⟨Θ₀, h₀, hr⟩ := exists_normOf s.mem h.katz
  obtain ⟨𝔱, l, g⟩ := exists_general o.near.seed
  have := associated_of_points P s.large o.near.seed g.1 l le_rfl (zeta_notMem s.large le_rfl fun _ a b => (b a).elim) (hr S (.refl S)) (h.reduces (.refl S))
    (fun W _ _ ρ hρ e => h.dvdOver hρ (e.le.trans l) (by rwa [e]) h₀ hr) y o le_rfl t
  rw [h₀ S le_rfl R y (AdicCompletionLimits.over_of_near o.near le_rfl) z η hz hη] at this
  exact this.symm

end ArtinAllFields.BaseChange₃
