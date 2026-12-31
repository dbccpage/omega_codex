import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Expansion
import Gln.ArtinConjecture.AllFields.BaseChange.Main.BaseChange
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃.UniversalTwistPairs
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T V : F.Lev} {N n : ℕ} {O W R : Type} [CommRing O] [IsCoef p O]
  [CommRing W] [IsCoef p W] [CommRing R] {Th : Theory E O} {w : Place p} {ψ : F.G → ZMod p}

theorem euler_iter [IsLocalRing R] {𝔰 : Ideal (S.𝔸 O N)} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ) (d : S.DeepLE T) (d' : T.DeepLE V)
    {y : Pt O (S.Tor N × T.LevelClassGroup) R} (o : Th.IsPointOfSheet y.fst) (le : y.fst.centre ≤ 𝔰) {e : R}
    (H : ∀ w ∈ V, w ∉ T → ∃ φ : F.G, w.IsFrob F.G φ ∧ (Th.hecke y.fst (F.prime w)).eval (y.snd.chr (T.toCl φ) : R) = e) :
    θ.val V (y.pull (.prodMap (.id _) (Lev.lower d'.le))) = e ^ (V.primes \ T.primes).card * θ.val T y := by
  refine T.induction_add (P := fun V => ∀ h : T ≤ V, θ.val V (y.pull (.prodMap (.id _) (Lev.lower h))) = e ^ (V.primes \ T.primes).card * θ.val T y)
    d'.le (fun h => ?_) (fun U a b w m n ih h => ?_) d'.le
  · rw [Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul, show Lev.lower h = .id _ from ContinuousMonoidHom.ext lower_self]
    exact congrArg _ y.pull_id
  · obtain ⟨φ, f, k⟩ := H w m fun k => n (a k)
    have e₁ : (y.pull (.prodMap (.id _) (Lev.lower a))).fst = y.fst := by rw [fst_pull, Pt.pull_id]
    have := hθ.euler U (d.trans ⟨a, fun w m => d'.deep w (b m)⟩) w n (d'.deep w m fun k => n (a k)) φ f (y.pull (.prodMap (.id _) (Lev.lower a)))
      (by rwa [e₁]) (by rwa [e₁])
    rw [e₁, snd_pull, Pt.chr_pull, Lev.Sd.lower_toCl, k, ih] at this
    rw [Lev.primes_add, Finset.insert_sdiff_of_notMem _ (by simpa using fun k => n (a k)), Finset.card_insert_of_notMem (by simp [n]),
      pow_succ', mul_assoc, ← this]
    exact congrArg _ (pull_tri y fun t => Prod.ext rfl (lower_lower a (U.le_add w) t.2)).symm

def nu (le : F' ≤ F) (T : F.Lev) : (T.above le).LevelClassGroup →ₜ* T.LevelClassGroup := Cl.map (K := F.G) (L := F'.G) le le_rfl

theorem nu_toCl (le : F' ≤ F) (g) : nu le T ((T.above le).toCl g) = T.toCl (res le g) := map_toCl (S' := T.above le) le le_rfl g

theorem art_mapH_above_eq_nu_art (le : F' ≤ F) (a) : S.art ((S.above le).mapH S le a) = nu le S ((S.above le).art a) := Lev.art_mapH_eq_map_art (S.above le) S le rfl a

theorem above_mono (le : F' ≤ F) (h : S ≤ T) : S.above le ≤ T.above le := h

theorem deep_above (le : F' ≤ F) (h : S.DeepLE T) : (S.above le).DeepLE (T.above le) := ⟨h.le, fun w a b => (h.deep w a b).mono le⟩

theorem lower_nu (le : F' ≤ F) (h : S ≤ T) (a) : Lev.lower h (nu le T a) = nu le S (Lev.lower (above_mono le h) a) := by
  rw [← Lev.toCl_out _ a, nu_toCl, Lev.Sd.lower_toCl, Lev.Sd.lower_toCl, nu_toCl]

def bcP (le : F' ≤ F) (y : Pt O (S.Tor N × T.LevelClassGroup) R) : Pt O ((S.above le).Tor N × (T.above le).LevelClassGroup) R :=
  y.pull (((S.above le).toTor S N le).prodMap (nu le T))

theorem bcP_fst (le : F' ≤ F) (y : Pt O (S.Tor N × T.LevelClassGroup) R) : (bcP le y).fst = bc y.fst le := fst_pull _ _ _

theorem over_baseChangeSeed_bcP (le : F' ≤ F) {y : Pt O (S.Tor N × T.LevelClassGroup) R} {𝔰} (h : S.Over 𝔰 y.fst) : (S.above le).Over (baseChangeSeed le 𝔰) (bcP le y).fst := by
  rw [bcP_fst]; exact over_pull h (art_mapH_above_eq_nu_art le)

def baseChangeMeasure (le : F' ≤ F) {𝔰 : Ideal (S.𝔸 O N)} (θ : (S.above le).BoundedMeasures (baseChangeSeed le 𝔰)) : S.BoundedMeasures 𝔰 :=
  ⟨fun T _ _ y => θ.val (T.above le) (bcP le y), fun _ _ _ _ _ y g a b => θ.val_map _ (bcP le y) g (over_baseChangeSeed_bcP le a) (over_baseChangeSeed_bcP le b)⟩

theorem zp_mulTw_bcP_sub_mem (le : F' ≤ F) (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits) (h : S ≤ T) {y : Pt O (S.Tor N × T.LevelClassGroup) R} {J : Ideal R}
    (hJ : S.eis O N ≤ J.comap y.fst) (k μ) :
    ((bcP le y).pull (Lev.mulTw (above_mono le h) k)).zp μ - (y.pull (Lev.mulTw h k)).zp (norm T le μ) ∈ J := by
  change _ - (y.pull (Lev.mulTw h k)).zp.pull (nu le T) μ ∈ J
  rw [← Pt.zp_pull_comm, bcP, Pt.pull_pull, Pt.pull_pull]
  refine y.pull_sub_mem (fun a => ?_) _
  refine chr_sub_mem y (a := (S.above le).toTor S N le (Lev.emb _ k (Lev.sec _ (Lev.lower (above_mono le h) a))))
    (b := S.emb k (S.sec (Lev.lower h (nu le T a)))) ?_ (nu le T a)
  rw [Lev.torMap_emb, ← map_div]
  refine (Lev.eis_le_iff.1 hJ).2 k _ (S.mem_U.2 ?_)
  rw [map_div, art_mapH_above_eq_nu_art, hS.artin_section, hS'.artin_section, lower_nu, div_self']

theorem toTor_comm (le : F' ≤ F) (t) : (V.above le).toTor V N le ((S.above le).toTor (V.above le) N le_rfl t) =
    S.toTor V N le_rfl ((S.above le).toTor S N le t) := funext fun i =>
  (Lev.levelNormHom_levelNormHom (S.above le) (V.above le) V le_rfl le Set.inter_subset_right (t i)).trans (Lev.levelNormHom_levelNormHom (S.above le) S V le le_rfl Set.inter_subset_left (t i)).symm

theorem unramified_baseChange₃ (le : F' ≤ F) {x : Pt O (V.Tor N) R} (h : V.Unr S x) : (V.above le).Unr (S.above le) (bc x le) := fun w a g b i => by
  by_cases m : w ∈ V.above le
  · by_cases k : g ∈ F'.G
    · rw [Pt.chr_pull, Lev.torMap_emb, Lev.levelNormHom_loc _ _ _ m k]; exact h w a g b i
    · rw [Lev.loc_of_not_mem_D _ fun h => k h.2, map_one, map_one]
  · rw [Lev.loc_of_not_mem _ m, map_one, map_one]

theorem bc_pull_addInv (le : F' ≤ F) (y : Pt O (V.Tor N × V.LevelClassGroup) R) : bc (y.pull (addInv V N)) le = (bcP le y).pull (addInv _ N) :=
  pull_sq y fun t => Prod.ext rfl ((congrArg (·⁻¹) (art_mapH_above_eq_nu_art le (t (Fin.last N)))).trans (map_inv (nu le V) _).symm)

variable (h : F.IsStep F' ψ)
include h

theorem dbl_baseChangeMeasure [PComplete p R] {𝔰 : Ideal (S.𝔸 O N)} {θ : (S.above h.le).BoundedMeasures (baseChangeSeed h.le 𝔰)} {y : Pt O (S.Tor N × V.LevelClassGroup) R} (o : S.Over 𝔰 y.fst)
    (d : Dbl θ (bcP h.le y)) : Dbl (baseChangeMeasure h.le θ) y := by
  have e : bcP h.le (vary y) = (vary (bcP h.le y)).map (push R (nu h.le V)).toRingHom := vary_pull _ _ _
  obtain ⟨c, k⟩ := Lev.isFn_dε (S := V)
  have k' : F'.dε = (c ∘ nu h.le V) ∘ Lev.toCl _ := funext fun g => by rw [h.dε_eq, k]; exact congrArg c (nu_toCl _ _).symm
  refine ⟨d.1, Eq.trans (show V.int (θ.val _ (bcP h.le (vary y))) F.dε = _ from ?_) d.2⟩
  rw [e, θ.val_map, k, k', Lev.int_comp, Lev.int_comp]
  · exact moment_push c.continuous _ _
  · rw [vary_fst]; exact Lev.BoundedMeasures.over_iwasawa (over_baseChangeSeed_bcP _ o) _
  · rw [← e]; refine over_baseChangeSeed_bcP _ ?_; rw [vary_fst]; exact Lev.BoundedMeasures.over_iwasawa o _

theorem step_pow (g : F.G) (k : ℕ) : ψ (g ^ k) = k * ψ g := (map_pow h.toHom g k).trans (nsmul_eq_mul k (ψ g))
theorem step_inv (g : F.G) : ψ g⁻¹ = -ψ g := map_inv h.toHom g

theorem step_onto {g : F.G} (n : ψ g ≠ 0) (a) : ∃ k : ℕ, ψ (g ^ k) = a := ⟨(a / ψ g).val, by simp [step_pow h, n]⟩

theorem prime_eq (g g' : F.G) : F'.prime (g.1 • w) = F'.prime (g'.1 • w) ↔ ∃ d : F.G, ↑d ∈ w.D ∧ ψ d = ψ g' - ψ g := by
  rw [prime_eq_iff]
  refine ⟨fun ⟨a, m, e⟩ => ⟨g⁻¹ * ⟨a, h.le m⟩ * g', by simp [Place.mem_D, mul_smul, e], ?_⟩,
    fun ⟨d, m, e⟩ => ⟨(g * d * g'⁻¹ : F.G), (h.ker _).2 ?_, by simp [mul_smul, Place.mem_D.1 m]⟩⟩
  · rw [h.map_mul, h.map_mul, step_inv h, (h.ker ⟨a, _⟩).1 m]; ring
  · rw [h.map_mul, h.map_mul, step_inv h, e]; ring

theorem prime_inert {φ : F.G} (m : ↑φ ∈ w.D) (n : ψ φ ≠ 0) (g : F.G) : F'.prime (g.1 • w) = F'.prime w := by
  obtain ⟨k, e⟩ := step_onto h n (ψ 1 - ψ g)
  simpa using (prime_eq h g 1).2 ⟨_, pow_mem m k, e⟩

variable (hψ : ψ ∈ S.homs (ZMod p))
include hψ

theorem step_unram : UnramOutside F.G F'.G S.set := fun w n g m => (h.ker ⟨g, m.2⟩).2 ((S.mem_homs_zmod.1 hψ).2.2 w n _ m.1)

theorem step_frob (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) : w.IsFrob F'.G (φ ^ if ψ φ = 0 then 1 else p : F.G) := by
  have k (n : ℕ) : φ.1 ^ n ∈ F'.G ↔ (if ψ φ = 0 then 1 else p) ∣ n := (h.ker (φ ^ n)).trans <| by
    by_cases e : ψ φ = 0 <;> simp [step_pow h, e, ZMod.natCast_eq_zero_iff]
  exact Place.Aux.isFrob_pow hφ (Place.Aux.resDeg_eq hφ h.le (step_unram h hψ w hw) k) ((k _).2 dvd_rfl)

theorem card_above (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) :
    (((S.add w).above h.le).primes \ (S.above h.le).primes).card = if ψ φ = 0 then p else 1 := by
  obtain ⟨γ, n⟩ := Function.ne_iff.1 h.ne_zero
  have su (a) : ∃ g, ψ g = a := (step_onto h n a).elim fun _ e => ⟨_, e⟩
  choose s hs using su
  have e : ((S.add w).above h.le).primes \ (S.above h.le).primes = Finset.univ.image fun a => F'.prime ((s a).1 • w) := by
    ext v
    rw [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rw [Lev.mem_primes, Lev.mem_primes]
      rintro ⟨m | ⟨g, m, e⟩, n⟩
      · exact (n m).elim
      · refine ⟨ψ ⟨g, m⟩, Finset.mem_univ _, ((prime_eq h _ ⟨g, m⟩).2 ⟨1, one_mem _, ?_⟩).trans (by rw [e, prime_place])⟩
        rw [hs, sub_self]; exact map_one h.toHom
    · rintro ⟨a, -, rfl⟩
      rw [Lev.prime_mem_primes, Lev.prime_mem_primes]
      exact ⟨.inr ⟨_, (s a).2, rfl⟩, (S.smul_mem_iff (s a).2).not.2 hw⟩
  rw [e]
  split_ifs with z
  · refine (Finset.card_image_of_injective _ fun a b k => ?_).trans (ZMod.card p)
    obtain ⟨d, m, k⟩ := (prime_eq h _ _).1 k
    rw [hs, hs, (h.ker d).1 (hφ.D_le (H := F'.G) F'.K.isClosed (step_unram h hψ w hw) ((h.ker φ).2 z) ⟨m, d.2⟩)] at k
    exact (sub_eq_zero.1 k.symm).symm
  · simp [prime_inert h hφ.mem_D z, Finset.image_const]

theorem kida_pt (x : S.Λ →+* R) (hp : (p : R) = 0) : Associated (x (norm S h.le (S.above h.le).zeta)) (x S.zeta ^ p) := by
  obtain ⟨u, d⟩ := kida h.le h.galois (step_unram h hψ)
  have := map_dvd x d
  rw [map_natCast, hp, zero_dvd_iff, map_sub, sub_eq_zero, h.relIndex, map_mul, map_pow] at this
  exact this ▸ associated_unit_mul_left _ _ (u.isUnit.map x)

theorem zeta_mem_norm {𝔭 : Ideal S.Λ} [𝔭.IsPrime] (hp : (p : S.Λ) ∈ 𝔭) : (S.above h.le).zeta ∈ 𝔭.comap (norm S h.le) ↔ S.zeta ∈ 𝔭 := by
  have := (kida_pt h hψ (Ideal.Quotient.mk 𝔭) (Ideal.Quotient.eq_zero_iff_mem.2 hp)).eq_zero_iff
  rwa [pow_eq_zero_iff (Fact.out : p.Prime).ne_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem] at this

theorem isAttachable_bcP [IsLocalRing R] (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above h.le).HasSplitArtinAndInjectiveUnits) {y : Pt O (S.Tor N × S.LevelClassGroup) R} (hy : S.Near y.fst) {i} (a : IsAttachable le_rfl y i)
    (l : (S.above h.le).IsLink ((spt le_rfl y i).comap (norm S h.le))) : IsAttachable le_rfl (bcP h.le y) i := by
  have e (k) : spt le_rfl (bcP h.le y) k = (spt le_rfl y k).comap (norm S h.le) :=
    Ideal.ext fun μ => mem_congr (zp_mulTw_bcP_sub_mem h.le hS hS' le_rfl hy.seed.eis_le k μ)
  have := hy.pComplete
  refine ⟨by rw [bcP, snd_pull]; exact tors_pull a.tors _, by rwa [e], fun k n => ?_⟩
  rw [e, zeta_mem_norm h hψ]
  · exact a.unit k n
  · rw [spt, Ideal.mem_comap, map_natCast]; exact PComplete.mem_maximalIdeal p R

theorem exists_level_large_isLink_above (hS : S.Full) {𝔭} (l : S.IsLink 𝔭) (t : S.zetaDifferential ψ ∉ 𝔭) :
    HoldsAtLargerLevel S fun V le => V.Large ∧ (V.above h.le).Large ∧ (V.above h.le).IsLink ((𝔭.comap (down le)).comap (norm V h.le)) := by
  have := l.prime
  refine (exists_level_isLink_above hS h hψ l.toIsZero t).bind Filter.univ_mem fun T a _ k => ?_
  have pl := (isPlain_of_isZero hS l.toIsZero).up a
  refine (exists_level_large_and_above_large h (S.homs_mono a hψ)).mono pl.fresh fun V b sp L => ⟨L.1, L.2, ?_⟩
  have := isLink_up k (above_mono h.le b) fun w m n => (collides_norm pl.p_mem h.le).not.2 (sp w m n)
  rw [Ideal.comap_comap, norm_down b] at this
  rw [← down_down a b]; exact this

theorem isZero_comap_norm (hS : S.Full) {𝔭} (l : S.IsZero 𝔭) (t : S.zetaDifferential ψ ∉ 𝔭) :
    (S.above h.le).IsZero (𝔭.comap (norm S h.le)) ∧ (S.above h.le).zeta' ∈ 𝔭.comap (norm S h.le) := by
  obtain ⟨η, m, rfl⟩ := (step_lift hS h hψ).1
  obtain ⟨η', L⟩ := exists_layer_of_step h
  obtain ⟨z, -, d⟩ := L.isSimple m l ((dzeta_bar_mem l.p_mem m).not.1 t)
  have σ : F'.σ = F.σ ∘ res h.le := funext fun g => by rw [Function.comp_apply, Fld.σ, Fld.σ, h.dε_eq g]
  exact ⟨z.toIsZero, (dzeta_σ_mem z.p_mem).1 (by rw [σ]; exact d one_pos _ S.σ_mem)⟩

theorem isSeedPt_baseChangeSeed_of_isTransverse (hS : S.Full) (hS' : (S.above h.le).HasSplitArtinAndInjectiveUnits) {𝔰 𝔱 : Ideal (S.𝔸 O N)} (s : S.IsSeedPt 𝔱) (le : 𝔱 ≤ 𝔰)
    (t : S.IsTransverse (S.ratios 𝔱) ψ) (s' : (S.above h.le).IsSeedPt (baseChangeSeed h.le 𝔰)) : (S.above h.le).IsSeedPt (baseChangeSeed h.le 𝔱) := by
  have := s.prime
  obtain ⟨a, e, -⟩ := ratios_baseChangeSeed h.le (hypU_of_full hS) hS' s.eis_le
  have mono (i j) : (S.above h.le).ratios (baseChangeSeed h.le 𝔱) i j ≤ (S.above h.le).ratios (baseChangeSeed h.le 𝔰) i j := Ideal.comap_mono (Ideal.comap_mono le)
  refine ⟨inferInstance, a, fun j pos => ?_⟩
  rw [e] at mono ⊢
  beta_reduce at mono ⊢
  obtain ⟨i, lt, l, -⟩ := s.seed j pos
  obtain ⟨i', -, l', u⟩ := s'.seed j pos
  obtain ⟨z, d⟩ := isZero_comap_norm h hψ hS l.toIsZero (t i j lt l.zeta_mem)
  obtain rfl := u i lt (mono i j z.zeta_mem)
  exact ⟨i, lt, l'.of_le (mono i j) z.p_mem z.zeta_mem d, fun k a b => u k a (mono k j b)⟩

theorem adm_above (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above h.le).HasSplitArtinAndInjectiveUnits) {𝔰 : Ideal (S.𝔸 O N)} (s : S.IsSeedPt 𝔰) (a : Adm S (quots S 𝔰) V) :
    Adm (S.above h.le) (quots _ (baseChangeSeed h.le 𝔰)) (V.above h.le) := by
  rw [(ratios_baseChangeSeed h.le hS hS' s.eis_le).2.2]
  refine ⟨deep_above _ a.1, Set.forall_mem_image.2 fun 𝔭 m w x y => ?_⟩
  have := s.prime
  have k := a.2 𝔭 m w x y
  obtain ⟨I, J, -, -, rfl⟩ := m
  rwa [collides_norm (by rw [Ideal.mem_comap, map_natCast]; exact s.eis_le Lev.p_mem_eis)]

theorem euler_baseChangeMeasure (P : Th.ComplexesTheorems) (C : Th.Congruence) (hS : S.Large) (hS' : (S.above h.le).Large) (dp : S.IsDeep) {𝔰 : Ideal (S.𝔸 O (n + 1))}
    {θ : (S.above h.le).BoundedMeasures (baseChangeSeed h.le 𝔰)} (hθ : Th.IsKatz θ) {ρ : Pt O (S.Tor (n + 1)) W} (hρ : Th.IsPointOfSheet ρ) (le : ρ.centre ≤ 𝔰)
    (t : S.IsTransverse (S.ratios ρ.centre) ψ) (hT : S.DeepLE T) (hw : w ∉ T) (hd : w.IsDeep F.G) {φ : F.G} (hφ : w.IsFrob F.G φ)
    (hA : Adm S (quots S ρ.centre) (T.add w)) : ∃ α : Fin (n + 1) → W, (∀ i, α i - 1 ∈ maximalIdeal W) ∧
      Th.hecke ρ (F.prime w) = ∏ i, (1 - Polynomial.C (α i * ρ.chr (S.glob i (S.toCl φ))) * Polynomial.X) ∧ ∀ i,
      Associated (push W (Lev.lower (T.le_add w)) (expand (baseChangeMeasure h.le θ) ρ i (T.add w)))
        ((1 - (algebraMap W _ (α i) * of W (T.toCl φ)) ^ if ψ φ = 0 then 1 else p) ^ (if ψ φ = 0 then p else 1) * expand (baseChangeMeasure h.le θ) ρ i T) := by
  have hw' : w ∉ S := fun m => hw (hT.le m)
  have sd := isSeedPt_baseChangeSeed_of_isTransverse h hψ hS.toFull (P.hypU hS') hρ.near.seed le t hθ.seed
  have o := on_baseChange₂ P C h hψ hS hS' (fun w m => .inr (dp w m)) hρ t sd
  have roots {v} (m : v ∈ T.add w) (n : v ∉ S) {φ : F.G} (f : v.IsFrob F.G φ) := hecke_baseChange_roots P C h hψ hS hS' (fun w m => .inr (dp w m)) hρ t sd
    n (.inl (hA.1.deep v m n)) (fun i j l => hA.2 _ (ratios_mem_quots l.ne) v m n) f
  obtain ⟨a, h1, e, e'⟩ := roots (T.mem_add_self w) hw' hφ
  obtain ⟨α, rfl⟩ : ∃ α : _ → W, (fun i => α i * ρ.chr (S.glob i (S.toCl φ))) = a := ⟨_, funext fun i => Units.inv_mul_cancel_right _ _⟩
  replace h1 (i) : α i - 1 ∈ maximalIdeal W := (Ideal.mul_unit_mem_iff_mem _ (ρ.chr (S.glob i (S.toCl φ))).isUnit).1 (by rw [sub_one_mul]; exact h1 i)
  have cj (g : F.G) : ψ (g * φ * g⁻¹) = ψ φ := by rw [h.map_mul, h.map_mul, step_inv h]; ring
  have same (g : F.G) : Th.hecke (bc ρ h.le) (F'.prime (g.1 • w)) = Th.hecke (bc ρ h.le) (F'.prime w) := by
    by_cases z : ψ φ = 0
    · obtain ⟨b, -, k, k'⟩ := roots (.inr ⟨_, g.2, rfl⟩) ((S.smul_mem_iff g.2).not.2 hw') (φ := g * φ * g⁻¹) (hφ.smul g.2)
      simp only [cj, z, if_true, pow_one] at k' e' e
      rw [k', e', ← k, ← e, F.prime_smul g.2]
    · rw [prime_inert h hφ.mem_D z]
  refine ⟨α, h1, e, fun i => ?_⟩
  refine (Associated.of_eq ?_).trans ((eval_euler hT.le hw' hφ (fun _ m => hA.2 _ m w (T.mem_add_self w) hw') h1 (ite_eq_or_eq _ _ _) i).pow_pow.mul_right _)
  have e₁ : (bcP h.le (atChar ρ i T)).fst = (bc ρ h.le).map (algebraMap W _) := by rw [bcP_fst, atChar_fst]; rfl
  rw [← e', push_expand _ hρ.near le i hT.le, ← card_above h (S.homs_mono hT.le hψ) hw hφ]
  refine Eq.trans (congrArg (θ.val _) (pull_sq _ fun t => ?_)) (euler_iter hθ (deep_above h.le hT) (deep_above h.le (T.deepLE_add hd))
    (y := bcP h.le (atChar ρ i T)) (by rw [e₁]; exact on_coef P hS' o _) (by rw [e₁, centre_coef]; exact fun _ m => le m) ?_)
  · exact Prod.ext rfl (lower_nu h.le (T.le_add w) t.2)
  rintro _ (m | ⟨g, m, rfl⟩) nT
  · exact (nT m).elim
  lift g to F.G using m
  have nS := (S.smul_mem_iff g.2).not.2 hw'
  have f := step_frob h hψ nS (φ := g * φ * g⁻¹) (hφ.smul g.2)
  refine ⟨⟨_, f.1⟩, f, ?_⟩
  have c : T.toCl (res h.le ⟨_, f.1⟩) = T.toCl φ ^ if ψ φ = 0 then 1 else p := by
    refine (map_pow T.toCl (g * φ * g⁻¹) _).trans ?_
    rw [cj, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  rw [e₁, (P.atLevel hS' n).hecke_map _ _ o.near (on_coef P hS' o _) _ nS, same, bcP, snd_pull, Pt.chr_pull, nu_toCl, c, map_pow, Units.val_pow_eq_pow_val]

end ArtinAllFields.BaseChange₃.UniversalTwistPairs
