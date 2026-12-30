import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.GaloisPoints.Special
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Main.BaseChange
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Simple
import Gln.ArtinConjecture.AllFields.BaseChange.GenericPoints.Induction
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev} {w : Place p} {ψ : F.G → ZMod p}
namespace Tr
open BaseChange₃ (HoldsAtLargerLevel fresh down)

variable (S) in
def inf : Set (Place p) := {w | ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g)}

theorem inf_above (le : F' ≤ F) (fin : F'.G.relIndex F.G ≠ 0) {S' : F'.Lev} (l : S.set ⊆ S'.set) : inf S ⊆ inf S' := fun w ⟨g, m, o⟩ => by
  obtain ⟨k, pos, -, hk⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero fin g.2
  refine ⟨⟨_, hk.1⟩, pow_mem m k, fun f => o (.of_pow ?_ pos.ne')⟩
  have : IsOfFinOrder (Cl.map (K := F.G) (L := F'.G) le l _) := (Cl.map (K := F.G) (L := F'.G) le l).toMonoidHom.isOfFinOrder f
  rw [← map_pow]; erw [← cl_coe] at this ⊢
  change IsOfFinOrder (cl F.G S.set (1 * (g : 𝔾 p) ^ k * 1⁻¹)) at this
  simpa using this

theorem inf_mono (l : S ≤ T) : inf S ⊆ inf T := inf_above le_rfl (by simp) l

theorem inf_of_place (h : (F.prime w).place ∈ inf S) : w ∈ inf S := by
  obtain ⟨a, ha, e⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime w)).symm
  obtain ⟨g, m, o⟩ := h
  exact ⟨⟨a, ha⟩ * g * ⟨a, ha⟩⁻¹, e ▸ Place.conj_mem_D_smul.2 m, by rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩

theorem exists_larger_level_infOrder (S B : F.Lev) : HoldsAtLargerLevel S fun T _ => T.InfOrder S B := by
  suffices ∀ s : Finset F.Prime, HoldsAtLargerLevel S fun T _ => ∀ v ∈ s, v ∉ S.primes → v.place ∈ inf T from
    (this B.primes).mono Filter.univ_mem fun T _ _ h w a b => inf_of_place (h _ (B.prime_mem_primes.2 a) (mt S.prime_mem_primes.1 b))
  intro s
  induction s using Finset.induction_on with
  | empty => exact .of_self (by simp)
  | insert v s _ ih =>
    by_cases hv : v ∈ S.primes
    · simpa [hv] using ih
    intro 𝒬 q
    obtain ⟨T, l, x, h⟩ := ih 𝒬 q
    obtain ⟨V, _, y, -, h'⟩ := BaseChange₃.largerLevel_exists_not_isOfFinOrder (mt S.mem_primes.2 hv) 𝒬 q
    exact ⟨T ⊔ V, l.trans le_sup_left, fun w h => h.elim (x w) (y w),
      (Finset.forall_mem_insert ..).2 ⟨fun _ => inf_mono le_sup_right h', fun u a b => inf_mono le_sup_left (h u a b)⟩⟩

theorem fresh_inf (hS : S.Full) : inf S ∈ fresh F := by
  obtain ⟨⟨𝔭, m⟩⟩ := Ideal.nonempty_minimalPrimes (I := .span {(p : S.Λ)}) <| Ideal.span_singleton_ne_top fun u =>
    (PadicInt.prime_p (p := p)).not_unit (by simpa using u.map (Iwasawa.aug ℤ_[p] S.LevelClassGroup))
  have := m.1.1
  have hp := m.1.2 (Ideal.mem_span_singleton_self _)
  filter_upwards [(BaseChange₃.isPlain_of_height hS hp ((Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ m).trans (by norm_num))).fresh] with w c
  exact by_contra fun k => c fun g m => BaseChange₃.Gen.tors_le_of this.isRadical hp (Ideal.subset_span ⟨_, by_contra fun n => k ⟨g, m, n⟩, rfl⟩)

variable (h : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) {b : Frame F} {z : Point (Y n b S)}
include hψ

theorem zeta_above (hS : S.Full) {𝔭 : Ideal S.Λ} (h𝔭 : 𝔭.IsPrime ∧ (p : S.Λ) ∈ 𝔭) :
    (S.above h.le).zeta ∈ 𝔭.comap (BaseChange₃.norm S h.le) ↔ S.zeta ∈ 𝔭 := by
  obtain ⟨η, hη, rfl⟩ := (BaseChange₃.step_lift hS h hψ).1
  obtain ⟨_, l⟩ := BaseChange₃.exists_layer_of_step h
  obtain ⟨u, d⟩ := BaseChange₃.kida h.le h.galois (l.spec hη h.ne_zero).2.2.2.1
  have := 𝔭.mem_of_dvd d h𝔭.2
  rw [h.relIndex] at this
  rw [← h𝔭.1.pow_mem_iff_mem p (NeZero.pos p), ← 𝔭.unit_mul_mem_iff_mem u.isUnit]
  exact ⟨fun a => (𝔭.sub_mem_iff_right a).1 this, fun a => (𝔭.sub_mem_iff_left a).1 this⟩

theorem seed_above (hS : S.Full) (s : z.IsSeed) (t : S.IsTransverse z.characterRatioPrimes ψ) {ℓ : Fin (n + 1) → Fin (n + 1) → Ideal S.Λ}
    (le : ∀ i j, z.characterRatioPrimes i j ≤ ℓ i j) (up : (S.above h.le).IsSeed fun i j => (ℓ i j).comap (BaseChange₃.norm S h.le)) :
    (S.above h.le).IsSeed fun i j => (z.characterRatioPrimes i j).comap (BaseChange₃.norm S h.le) := fun j pos => by
  obtain ⟨i, lt, link, -⟩ := s.seed j pos
  obtain ⟨k, -, link', un⟩ := up j pos
  beta_reduce at link' un ⊢
  have pr := spots_prime s.le i j
  have := pr.1
  have zero := (BaseChange₃.isLink_iff.1 link).1
  have z0 : S.zeta ∈ z.characterRatioPrimes i j := zero.zeta_mem
  have z1 := (zeta_above h hψ hS pr).2 z0
  obtain rfl := un i lt (Ideal.comap_mono (le i j) z1)
  have hp : (p : (S.above h.le).Λ) ∈ (z.characterRatioPrimes i j).comap (BaseChange₃.norm S h.le) := by rw [Ideal.mem_comap, map_natCast]; exact pr.2
  refine ⟨i, lt, link'.of_le (le := Ideal.comap_mono (le _ _)) (hp := hp) (h0 := z1) (h1 := ?_), fun k a c => un k a (Ideal.comap_mono (le k j) c)⟩
  obtain ⟨η, hη, rfl⟩ := (BaseChange₃.step_lift hS h hψ).1
  obtain ⟨_, l⟩ := BaseChange₃.exists_layer_of_step h
  rw [← BaseChange₃.dzeta_σ_mem hp, show F'.σ = F.σ ∘ Fld.res h.le from funext fun g => by rw [Function.comp_apply, Fld.σ, Fld.σ, h.dε_eq]]
  exact (l.isSimple hη zero (mt (BaseChange₃.dzeta_bar_mem pr.2 hη).2 (t i j lt z0))).2.2 one_pos _ S.σ_mem

theorem exists_isTransverse_and_isSeed (hF : F.IsBase (n + 1) b.A) (hS : S.IsDeep) : HoldsAtLargerLevel S fun T _ => Seeded n b T ∧ T.HasStep (T.above h.le) ψ ∧
    ∀ z : Point (Y n b T), z.ker = I0 n b T → T.IsTransverse z.characterRatioPrimes ψ ∧
      (T.above h.le).IsSeed fun i j => (z.characterRatioPrimes i j).comap (BaseChange₃.norm T h.le) := by
  refine (backports_seeded_of_isDeep hF hS).bind Filter.univ_mem fun U l _ sU => ?_
  replace hψ := Fld.Lev.homs_mono _ l hψ
  obtain ⟨𝒬, q, lasts⟩ := sU.lasts
  obtain ⟨z, hz⟩ := GenericPointOpenness.exists_point sU.isPrime_I0
  have tr : ∀ᶠ V in z.play, ∀ (j : Fin n) (l : U ≤ V), ∀ 𝔮 ≤ (z.characterRatioPrimes j.castSucc j.succ).comap (down l), Minimal V.IsLink 𝔮 → V.zetaDifferential ψ ∉ 𝔮 :=
    Filter.eventually_all.2 fun j => (BaseChange₃.exists_level_dzeta_notMem sU.full (sU.minimal_link hz j).1 hψ (BaseChange₃.step_lift sU.full h hψ).2).mono
      Filter.univ_mem fun T _ _ H V l s _ => H V l (s.spares hz.ge j.castSucc_lt_succ.ne)
  refine HoldsAtLargerLevel.bind tr q fun V l new tr => ?_
  obtain ⟨sV, sp⟩ := lasts V l new
  have le {U V : F.Lev} (l : U ≤ V) {z : Point (Y n b U)} {y : Point (Y n b V)} (hz : z.ker = I0 n b U) (hy : y.ker = I0 n b V) (i j) :
      y.characterRatioPrimes i j ≤ (z.characterRatioPrimes i j).comap (down l) :=
    (GenericPointOpenness.spots_mono (hy.le.trans ((I0_le_at l).2 hz.ge)) i j).trans (spots_at hz.ge l i j).le
  obtain ⟨y, hy⟩ := GenericPointOpenness.exists_point sV.isPrime_I0
  have s := sV.seed y hy
  have t : V.IsTransverse y.characterRatioPrimes ψ := fun i j lt m => by
    have := mt (GenericPointOpenness.seed_iff.1 ⟨s.seed, s.chain⟩ i j).2 (not_not.2 m)
    obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin n, k.castSucc = i ∧ k.succ = j := ⟨⟨i, by omega⟩, rfl, Fin.ext (by simp; omega)⟩
    exact tr V le_rfl (sp z hz).1 k l _ (le l hz hy _ _) (sV.minimal_link hy k)
  obtain ⟨𝒬, q, lasts⟩ := sV.lasts
  replace hψ := Fld.Lev.homs_mono _ l hψ
  have := fun i j => (spots_prime hy.ge i j).1
  refine (BaseChange₃.exists_level_isSeed_above sV.full h hψ (fun i j => (spots_prime hy.ge i j).2) s.seed t).mono q fun T l new ⟨a, a', _, t, up⟩ => ?_
  have sT := (lasts T l new).1
  replace hψ := Fld.Lev.homs_mono _ l hψ
  refine ⟨sT, ⟨h, rfl, hψ, sT.deep, a, a'⟩, fun x hx => ?_⟩
  have t : T.IsTransverse x.characterRatioPrimes ψ := fun i j lt m d => t i j lt (le l hy hx _ _ m) (le l hy hx _ _ d)
  exact ⟨t, seed_above h hψ sT.full (sT.seed x hx) t (le l hy hx) up⟩

omit hψ in
theorem ready_and_ready_above (hF : F.IsBase (n + 2) A) (hS : S.IsDeep) {Φ : F.Lev → Prop} (H : ∀ V, S ≤ V → V.IsDeep → HoldsAtLargerLevel V fun T _ => Φ T) :
    HoldsAtLargerLevel S fun T _ => Φ T ∧ (T.HasStep (T.above h.le) ψ → Ready (n + 1) (.std F A) T ∧ Ready (n + 1) (.std F' A) (T.above h.le)) := by
  have deep {S : F.Lev} (d : S.IsDeep) : (S.above h.le).IsDeep := fun w m => (d w m).imp_right (·.mono h.le)
  refine (EisensteinLadder.exists_larger_level_ready_std hF hS).bind Filter.univ_mem fun U l _ r 𝒬 q => ?_
  replace q := Filter.inter_mem q (Filter.inter_mem (fresh_inf r.full) BaseChange₃.fresh_deep)
  obtain ⟨U', l', new, r'⟩ := EisensteinLadder.exists_larger_level_ready_std (h.isBase hF) (deep r.deep) _ (BaseChange₃.fresh_prime q h.le)
  let V : F.Lev := ⟨{w | ∃ g ∈ F.G, g • w ∈ U'}, ⟨fun a ha w ⟨g, hg, m⟩ => ⟨g * a⁻¹, mul_mem hg (inv_mem ha), by simpa [mul_smul]⟩,
    U'.isLevel.finite.subset (Set.image_subset_iff.2 fun w ⟨g, _, m⟩ => ⟨_, m, by simp⟩)⟩,
    fun w m => ⟨1, one_mem _, by simpa using U'.isLevel.pPlaces_subset m⟩⟩
  have sub (w) (m : w ∈ U') : w ∈ V := ⟨1, one_mem _, by simpa⟩
  have le : U ≤ V := fun w m => sub w (l' m)
  have new (w) (m : w ∈ V) (o : w ∉ U) := new _ m.choose_spec.2 (mt (U.smul_mem_iff m.choose_spec.1).1 o)
    (a := w) ⟨_, inv_mem m.choose_spec.1, inv_smul_smul _ _⟩
  obtain ⟨T, lT, new', hT⟩ := H V (l.trans le) (r.deep.of_deepLE ⟨le, fun w a c => (new w a c).2.2.1⟩) _ q
  have all (w) (m : w ∈ T) (o : w ∉ U) := (em (w ∈ V)).elim (new w · o) (new' w m)
  exact ⟨T, le.trans lT, fun w a c => (all w a c).1, hT, fun s =>
    ⟨ready_mono r (s.deep.deepLE (le.trans lT)) s.large fun w a c => (all w a c).2.1,
      ready_mono r' ((deep s.deep).deepLE fun w m => lT (sub w m)) s.large' fun w a c =>
        inf_above (S := U) h.le (h.relIndex.trans_ne (NeZero.ne p)) l' (all w a fun m => c (l' m)).2.1⟩⟩

end Tr
end ArtinAllFields.EisensteinLadder
