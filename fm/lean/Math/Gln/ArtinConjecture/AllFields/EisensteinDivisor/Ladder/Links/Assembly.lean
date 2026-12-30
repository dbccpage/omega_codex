import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Normality
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.CommutativeAlgebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.DroppingDeepPrimes
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Product
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}
open Gal (wildLev wildLev_le)
variable {𝔞 𝔟 𝔠 : Ideal (Iwasawa O S.LevelClassGroup)} {A : Set (Place p)}

variable (F) in
def general : Filter F.Lev where
  sets := {s | ∃ 𝒬 ∈ fresh F, HoldsAtLargerLevel (wildLev F) fun T _ => ∀ U, T ≤ U → (∀ w ∈ U, w ∉ wildLev F → w ∈ 𝒬) → U ∈ s}
  univ_sets := ⟨_, Filter.univ_mem, .of_self fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨_, q, a⟩ h => ⟨_, q, a.mono q fun _ _ _ H U l s => h (H U l s)⟩
  inter_sets := fun ⟨_, q, a⟩ ⟨_, q', c⟩ => ⟨_, Filter.inter_mem q q', fun 𝒬 q => let ⟨T, l, x, H⟩ := a 𝒬 q; let ⟨T', _, x', H'⟩ := c 𝒬 q
    ⟨T ⊔ T', l.trans le_sup_left, fun w h => h.elim (x w) (x' w), fun U l s =>
      ⟨H U (le_sup_left.trans l) (s · · · |>.1), H' U (le_sup_right.trans l) (s · · · |>.2)⟩⟩⟩

instance : (general F).NeBot := Filter.forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, q, a⟩ => let ⟨T, _, x, H⟩ := a _ q; ⟨T, H T le_rfl x⟩
theorem general_mem {𝒬} (q : 𝒬 ∈ fresh F) : ∀ᶠ U in general F, ∀ w ∈ U, w ∉ wildLev F → w ∈ 𝒬 := ⟨_, q, .of_self fun _ _ h => h⟩
theorem eventually_general_of_exists_level {P : F.Lev → Prop} (h : HoldsAtLargerLevel (wildLev F) fun T _ => ∀ U, T ≤ U → P U) : ∀ᶠ U in general F, P U :=
  ⟨_, Filter.univ_mem, h.mono Filter.univ_mem fun _ _ _ H U l _ => H U l⟩
theorem general_deep : ∀ᶠ U in general F, U.IsDeep := (general_mem fresh_deep).mono fun _ H w h => (em _).imp_right fun a => (H w h a).1

theorem general_normal (hF : F.IsBase (n + 1) A) {𝔩 : Ideal (Iwasawa O (wildLev F).LevelClassGroup)} (h : IsPlain _ (zp 𝔩)) :
    ∀ᶠ U in general F, Normal (zp (raise 𝔩 (wildLev_le U))) := by
  filter_upwards [eventually_general_of_exists_level (exists_larger_level_normal_comap hF h), general_deep, general_mem h.fresh] with U H d s
  rw [zp_raise_eq_comap]; exact H d s

theorem IsLinkLocusPrime.mono (h : IsLinkLocusPrime 𝔞) (l : 𝔞 ≤ 𝔟) (hp : 𝔟.IsPrime) : IsLinkLocusPrime 𝔟 := ⟨hp, hp.comap _, l h.2.2, l h.2.3, l h.2.4⟩
theorem Joined.symm (h : Joined 𝔞 𝔟) : Joined 𝔟 𝔞 := h.imp fun _ a => a.imp_right And.symm
theorem Joined.raise (h : Joined 𝔞 𝔟) (l : S ≤ T) : Joined (raise 𝔞 l) (raise 𝔟 l) :=
  let ⟨_, o, a, c⟩ := h; ⟨_, o.raise l, Ideal.comap_mono a, Ideal.comap_mono c⟩
theorem Joined.trans (h : Joined 𝔞 𝔟) (h' : Joined 𝔟 𝔠) (o : IsLinkLocusPrime 𝔟) (N : Normal (zp 𝔟)) : Joined 𝔞 𝔠 :=
  let ⟨_, g, _, _, H⟩ := exists_least o N; let ⟨_, o, a, c⟩ := h; let ⟨_, o', a', c'⟩ := h'
  ⟨_, g, (H _ c o).1.trans a, (H _ a' o').1.trans c'⟩

variable {z z' : Sd F O n} (hF : F.IsBase (n + 1) A) (h : z.IsAt S) (c : z.InCharts)
include hF h c

theorem general_drop (j) : ∃ 𝔩 : Ideal (Iwasawa O (wildLev F).LevelClassGroup), IsLinkLocusPrime 𝔩 ∧ IsPlain _ (zp 𝔩) ∧ ∀ᶠ U in general F,
    (∀ w ∈ S, w ∉ U → ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (U.toCl g)) ∧ ∃ 𝔴 ≤ raise 𝔩 (wildLev_le U), IsLinkLocusPrime 𝔴 ∧ 𝔴.height ≤ 3 ∧
      Joined (raise (RingHom.ker (link S z j)) (le_sup_left : S ≤ S ⊔ U)) (raise 𝔴 le_sup_right) := by
  obtain ⟨_, L, e⟩ := link_spec h j
  obtain ⟨𝔩, hp, pl, H⟩ := exists_drop hF h.deep h.large.toFull _ L fun w d => (c w d).imp fun _ a => ⟨a.1, by simpa only [e] using a.2 j⟩
  have G : ∀ᶠ U in general F, U.IsDeep ∧ (∀ w ∈ S, w ∈ U → w ∈ pPlaces p) ∧ Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes := by
    filter_upwards [general_deep, general_mem (fresh_avoid S.isLevel.1.2), eventually_general_of_exists_level (P := fun U => U.IsDeep → Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes)
      ((Gal.later_of_eventually Gal.wildLev_deep (Gal.eventually_homsTrivialOffAreMultiples (S := S) le_rfl)).mono Filter.univ_mem fun _ _ _ H U l d =>
        H.2 _ (l.trans le_sup_right) fun w m => m.elim (h.deep w) (d w))] with U d a l
    exact ⟨d, fun w s u => by_contra fun x => a w u x 1 (by simpa), l d⟩
  refine ⟨𝔩, ?_, pl, G.mono fun U ⟨d, a, l⟩ => ⟨fun _ => exists_infinite_order h.deep d a l, H U d a l⟩⟩
  obtain ⟨U, ⟨d, a, l⟩, s⟩ := (G.and (general_mem pl.fresh)).exists
  obtain ⟨_, le, o, -⟩ := H U d a l
  exact (o.mono le (hp.comap _)).of_raise s

variable (h' : z'.IsAt S) (c' : z'.InCharts)
include h' c'

theorem general_joined (j) : ∀ᶠ U in general F,
    Joined (raise (RingHom.ker (link S z j)) (le_sup_left : S ≤ S ⊔ U)) (raise (RingHom.ker (link S z' j)) le_sup_left) := by
  obtain ⟨𝔩, o, pl, H⟩ := general_drop hF h c j
  obtain ⟨𝔩', o', pl', H'⟩ := general_drop hF h' c' j
  have J {𝔪} (C : Relation.ReflTransGen (fun a c => Joined a c ∧ IsLinkLocusPrime c ∧ IsPlain _ (zp c)) 𝔩 𝔪) :
      (IsLinkLocusPrime 𝔪 ∧ IsPlain _ (zp 𝔪)) ∧ ∀ᶠ U in general F, Joined (raise 𝔩 (wildLev_le U)) (raise 𝔪 (wildLev_le U)) := by
    induction C with
    | refl => exact ⟨⟨o, pl⟩, .of_forall fun _ => ⟨_, o.raise _, le_rfl, le_rfl⟩⟩
    | tail _ a ih => exact ⟨a.2, (ih.2.and (general_normal hF ih.1.2)).mono fun _ x => x.1.trans (a.1.raise _) (ih.1.1.raise _) x.2⟩
  filter_upwards [H, H', (J (connected hF Gal.wildLev_deep o o' pl')).2, general_normal hF pl, general_normal hF pl']
  rintro U ⟨inf, 𝔴, l, ow, ht, J⟩ ⟨-, 𝔴', l', ow', ht', J'⟩ ⟨𝔪, om, m, m'⟩ N N'
  obtain ⟨𝔤, -, L, fin, K⟩ := exists_least (o.raise _) N
  obtain ⟨𝔤', -, -, -, K'⟩ := exists_least (o'.raise _) N'
  obtain rfl := (K _ l ow).2 ht
  obtain rfl := ((K' _ ((K _ m om).1.trans m') ow).2 ht).trans ((K' _ l' ow').2 ht').symm
  refine J.trans J'.symm (ow.raise _) ?_
  rw [zp_raise_eq_comap]
  exact fun 𝔮 le ⟨_, a, b, c⟩ _ => (isLink_up L le_sup_right fun w x u C =>
    let ⟨g, d, e⟩ := inf w (Or.resolve_right x u) u; e (fin _ (C g d))).of_le le a b c

theorem _root_.ArtinAllFields.EisensteinLadder.exists_level_common_isSeedPt : HoldsAtLargerLevel S fun T _ => z.IsAt T ∧ z'.IsAt T ∧ ∃ 𝔤, T.IsSeedPt 𝔤 ∧ 𝔤 ≤ z.pt T ∧ 𝔤 ≤ z'.pt T := fun 𝒬 q => by
  have q := Filter.inter_mem (Filter.inter_mem q fresh_deep) (Filter.inter_mem h.fresh h'.fresh)
  obtain ⟨U, J, u⟩ := ((Filter.eventually_all.2 (general_joined hF h c h' c')).and (general_mem q)).exists
  obtain ⟨T, l, t, L⟩ := exists_level_large (S ⊔ U) h.large.witness h.large.witnessBar _ q
  have x w (a : w ∈ T) (b : w ∉ S) := (em (w ∈ U)).elim (u w · fun e => b (wildLev_le S e)) fun e => t w a (not_or.2 ⟨b, e⟩)
  have d : S.DeepLE T := ⟨le_sup_left.trans l, (x · · · |>.1.2.1)⟩
  have a := h.mono d L (x · · · |>.2.1)
  have a' := h'.mono d L (x · · · |>.2.2)
  refine ⟨T, d.le, (x · · · |>.1.1), a, a', exists_common a a' fun j => ?_⟩
  have := (J j).raise l
  rwa [raise_raise, raise_raise, raise_link h, raise_link h'] at this

end ArtinAllFields.EisensteinLadder.LinkLocus
