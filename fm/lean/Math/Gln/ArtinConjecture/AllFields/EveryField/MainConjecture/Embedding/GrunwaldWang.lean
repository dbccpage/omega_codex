import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Units.LocalPairing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalInvariant
noncomputable section
namespace ArtinAllFields.EF.MC.CentralEmbeddingProblem
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual Function Gal
open BaseChange₃.UnitsAndCharacters (PP tr mu isDual)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev} {w : Place p} {N : ℕ} [hN : PP p N] {M : Type} [Monoid M] {χ : F.G → ZMod N}

theorem off (l : S ≤ T) : inertiaOff F.G T.set ⊆ inertiaOff F.G S.set := fun _ ⟨w, a, b⟩ => ⟨w, fun h => a (l h), b⟩

theorem mem_homs : χ ∈ S.homs (ZMod N) ↔ (∀ a b, χ (a * b) = χ a + χ b) ∧ IsLocallyConstant χ ∧ ∀ g ∈ inertiaOff F.G S.set, χ g = 0 :=
  (S.mem_homs_iff_continuous (BaseChange₃.UnitsAndCharacters.isFiniteZpModule_zmod N)).trans (and_congr .rfl (and_congr (IsLocallyConstant.iff_continuous _).symm
    ⟨fun h g ⟨w, a, b⟩ => h w a g b, fun h w a g b => h g ⟨w, a, b⟩⟩))

theorem homs_const (h : χ ∈ S.homs (ZMod N)) : IsLocallyConstant χ := (mem_homs.1 h).2.1
theorem homs_unr (h : χ ∈ S.homs (ZMod N)) {g} : g ∈ inertiaOff F.G S.set → χ g = 0 := (mem_homs.1 h).2.2 g
def toHom (h : χ ∈ S.homs (ZMod N)) : F.G →* Multiplicative (ZMod N) := .mk' (fun g => .ofAdd (χ g)) h.1
theorem homs_conj (h : χ ∈ S.homs (ZMod N)) (c g) : χ (c * g * c⁻¹) = χ g := show toHom h (c * g * c⁻¹) = toHom h g by simp
theorem homs_pow (h : χ ∈ S.homs (ZMod N)) (g) (n : ℕ) : χ (g ^ n) = n * χ g := (congrArg Multiplicative.toAdd (map_pow (toHom h) g n)).trans (nsmul_eq_mul n (χ g))

theorem exists_prime (h : w ∈ S) : ∃ (v : S.primes) (c : F.G), c.1 • w = v.1.place := ⟨⟨_, S.prime_mem_primes.2 h⟩, ⟨_, F.mover_mem w⟩, F.mover_smul w⟩

theorem exists_ext {X : Type} {f : w.D.subgroupOf F.G → X} (h : IsLocallyConstant f) : ∃ u : F.G → X, SmoothOn w.D u ∧ ∀ g, u g.1 = f g :=
  ⟨_, LocalPair.smoothOn_toLoc (K := F.K) (w := w) (h.comp_continuous (f := fun g => ⟨⟨g.1, g.2.2⟩, g.2.1⟩) (by fun_prop)), fun g => by
    simp [LocalPair.toLoc, show g.1.1 ∈ w.D from g.2]⟩

theorem exists_killing (w : Place p) {k} (g : Fin k → F.G) (h : k ≤ 1 + pDeg F.G w) : ∃ f ∈ Z1 (tr F p) w.D, (∀ i, f (g i) = 0) ∧ ∃ a : F.G, ↑a ∈ w.D ∧ f a ≠ 0 := by
  by_contra! z
  have := (card_Z1_local_euler_characteristic (isDual (F := F) (N := p)) w).ge.trans (Nat.card_le_card_of_injective (fun f => f.1 ∘ g) fun a b e => Subtype.ext (funext fun x => by
    by_cases m : ↑x ∈ w.D
    exacts [sub_eq_zero.1 (z _ (sub_mem a.2.1 b.2.1) (fun i => sub_eq_zero.2 (congrFun e i)) x m), (a.2.2 x m).trans (b.2.2 x m).symm]))
  rw [BaseChange₃.UnitsAndCharacters.mu_p, Nat.card_congr (Equiv.subtypeUnivEquiv (p := (· ∈ Z0 (tr F p) w.D)) fun _ _ _ => rfl), Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_succ,
    Nat.pow_le_pow_iff_right hp.out.one_lt] at this
  exact h.not_gt this

variable (S) in
structure Two (c : F.G → F.G → ZMod N) : Prop where
  const : IsLocallyConstant (uncurry c)
  rel : ∀ a b d, c (a * b) d + c a b = c b d + c a (b * d)
  unr : ∀ j ∈ inertiaOff F.G S.set, ∀ a b, c (a * j) b = c a b ∧ c a (b * j) = c a b

theorem Two.mem {c : F.G → F.G → ZMod N} (h : Two S c) (H) : c ∈ Z2 (tr F N) H := ⟨Selmer.smoothOn₂_of h.const H, fun a b d _ _ _ => h.rel a b d⟩

def Splits (w : Place p) (c : F.G → F.G → ZMod N) (u : F.G → ZMod N) : Prop := SmoothOn w.D u ∧ ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → c a b = u b - u (a * b) + u a

variable (hF : IsFixedField F.G) (hS : ∀ w ∈ S, w.IsFixed)
include hS

theorem exists_ge {ι : Type} [Finite ι] {T : ι → F.Lev} (h : ∀ i, Mod S (T i)) : ∃ V, Mod S V ∧ ∀ i, T i ≤ V := by
  have : Nonempty {T // Mod S T} := ⟨S, le_rfl, hS⟩
  have : IsDirectedOrder {T // Mod S T} := ⟨fun a b => ⟨⟨a.1 ⊔ b.1, le_sup_of_le_left a.2.le, fun w h => Or.elim h (a.2.fixed w) (b.2.fixed w)⟩, le_sup_left (a := a.1), le_sup_right (b := b.1)⟩⟩
  obtain ⟨V, h⟩ := Finite.exists_le fun i => (⟨_, h i⟩ : {T // Mod S T})
  exact ⟨V, V.2, h⟩

include hF

section
variable (f : F.G →* M) (c : IsLocallyConstant f) (un : ∀ g ∈ inertiaOff F.G S.set, f g = 1)
include c un

theorem exists_ker : ∃ F' ≤ F, IsFixedField F'.G ∧ ∀ g : F.G, ↑g ∈ F'.G ↔ f g = 1 :=
  have l := Subgroup.map_subtype_le f.ker
  ⟨F.extend ⟨f.ker.map F.G.subtype, F.K.isOpen.isOpenMap_subtype_val _ (c.isOpen_fiber 1)⟩ l, l,
    isFixedField_of_unramOutside hF S.isLevel.1 hS fun w hw g hg => ⟨⟨g, hg.2⟩, un _ ⟨w, hw, hg.1⟩, rfl⟩, fun _ => Subgroup.mem_map_iff_mem F.G.subtype_injective⟩

theorem exists_open : ∃ U : Subgroup GQ, IsOpen (U : Set GQ) ∧ ∀ g, toAbsoluteGalois p g ∈ U → ∃ h, f ⟨g, h⟩ = 1 := by
  obtain ⟨L, le, fx, k⟩ := exists_ker hF hS f c un
  have e : (L.G.map (toAbsoluteGalois p).toMonoidHom).comap (toAbsoluteGalois p).toMonoidHom = L.G := Subgroup.comap_map_eq_self fx
  refine ⟨L.G.map (toAbsoluteGalois p).toMonoidHom, ((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).isOpen_preimage.1 ?_,
    fun g h => ⟨le (e.le h), (k _).1 (e.le h)⟩⟩
  exact Subgroup.isOpen_mono e.ge L.K.isOpen

theorem exists_place (g : F.G) : ∃ T, Mod S T ∧ ∃ w ∈ T.set \ S.set, ∃ φ : F.G, ↑φ ∈ w.D ∧ f φ = f g := by
  obtain ⟨U, o, hU⟩ := exists_open hF hS f c un
  obtain ⟨b, hb⟩ := (S.isLevel.finite.preimage (f := Filter.Germ.const) fun _ _ _ _ => Filter.Germ.const_inj.1).bddAbove
  obtain ⟨v, lt, -, h⟩ := GQ.chebotarev o (toAbsoluteGalois p g) b
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  obtain ⟨m, e⟩ := hU (g.1⁻¹ * ofAbsGaloisRat p φ) (by simpa using inv_mem (h φ hφ))
  have ch : (Place.ofQ p v).char = .const v.char := Place.char_ofSeq _
  refine ⟨S.add (.ofQ p v), ⟨S.le_add _, ?_⟩, _, ⟨S.mem_add_self _, fun h => lt.not_ge (hb ⟨_, h, ch⟩)⟩, g * ⟨_, m⟩, ?_, by rw [map_mul, e, mul_one]⟩
  · rintro w (h | ⟨a, -, rfl⟩)
    exacts [hS w h, ⟨_, (Place.char_smul _ _).trans ch⟩]
  · rw [Subgroup.coe_mul, mul_inv_cancel_left]; exact Place.Aux.seq_mem_D fun _ => hφ
end

variable (N) in
theorem exists_detect : ∃ T, Mod S T ∧ ∀ h ∈ Z1S (mu F N) T.set, (∀ w ∈ T.set \ S.set, h ∈ B1 (mu F N) w.D) → h ∈ B1 (mu F N) ⊤ := by
  obtain ⟨n, rfl⟩ := hN.out
  have ap (g x) : mu F (p ^ n) g x = Aux.epsMod p n g * x := Aux.AuxiliaryPrimeExistence₃.mu_apply g x
  have un {w : Place p} (hw : w ∉ S.set) {g} (hg : g ∈ w.I) : Aux.epsMod p n g = 1 := by
    simp [Aux.AuxiliaryPrimeExistence₃.epsMod_apply, Place.eps_eq_one_of_mem_I (fun h => hw (S.isLevel.pPlaces_subset h)) hg]
  have := finite_Z1S (isDual (F := F) (N := p ^ n)).right S.isLevel.1
  have k (h : Z1S (mu F (p ^ n)) S.set) : ∃ T, Mod S T ∧ ((∀ w ∈ T.set \ S.set, h.1 ∈ B1 (mu F _) w.D) → ∀ g : F.G, Aux.epsMod p n g = 1 → h.1 g = 0) := by
    obtain ⟨h, h1, h2⟩ := h
    by_cases! z : ∀ g : F.G, Aux.epsMod p n g = 1 → h g = 0; · exact ⟨S, ⟨le_rfl, hS⟩, fun _ => z⟩
    obtain ⟨g, g1, g0⟩ := z
    obtain ⟨T, hT, w, hw, φ, hφ, e⟩ := exists_place hF hS ⟨⟨fun g => !![Aux.epsMod p n g, h g; 0, 1], by simp [Z1.map_one h1, Matrix.one_fin_two]⟩,
      by simp [Aux.AuxiliaryPrimeExistence₃.mu_cocycle h1, add_comm, -Subtype.forall]⟩ ((Aux.AuxiliaryPrimeExistence₃.locConst_epsMod n).comp₂ (Aux.AuxiliaryPrimeExistence₃.locConst h1.1) fun a b => !![a, b; 0, 1])
      (fun g ⟨w, a, b⟩ => by simp [un a b, h2 w a g b, Matrix.one_fin_two]) g
    obtain ⟨e1, e2⟩ : Aux.epsMod p n φ = 1 ∧ h φ = h g := by simpa [g1] using e
    refine ⟨T, hT, fun k => (k w hw).elim fun m hm => (g0 ?_).elim⟩
    simpa only [ap, e1, e2, one_mul, sub_self] using hm φ hφ
  choose T hT k using k
  obtain ⟨V, hV, le⟩ := exists_ge hS hT
  refine ⟨V, hV, fun h hh b => ?_⟩
  have m : h ∈ Z1S (mu F (p ^ n)) S.set := ⟨hh.1, fun w hw g hg => by
    by_cases m : w ∈ V.set; swap; · exact hh.2 w m g hg
    obtain ⟨m, e⟩ := b w ⟨m, hw⟩
    rw [e g (w.I_le_D hg), ap, un hw hg, one_mul, sub_self]⟩
  obtain ⟨m, hm⟩ := Aux.coboundary_of_vanish F.odd ((Aux.epsMod p n).comp F.G.subtype) (Aux.AuxiliaryPrimeExistence₃.mu_cocycle hh.1) (k ⟨h, m⟩ fun w h => b w ⟨le _ h.1, h.2⟩)
  exact ⟨m, fun g _ => by rw [ap]; exact hm g⟩

theorem wang {f : S.primes → F.G → ZMod N} (hf : ∀ v, f v ∈ Z1 (tr F N) v.1.place.D) :
    ∃ T, Mod S T ∧ ∃ χ ∈ T.homs (ZMod N), ∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → χ g = f v g := by
  obtain ⟨T, hT, det⟩ := exists_detect N hF hS
  obtain ⟨n, rfl⟩ := hN.out
  have reps : IsReps F.G S.set fun v : S.primes => v.1.place := ⟨fun v => S.mem_primes.1 v.2,
    fun w h => ⟨⟨_, S.prime_mem_primes.2 h⟩, F.prime_eq_iff.1 (by simp)⟩, fun u v g hg e => Subtype.ext (by simpa [hg] using congrArg F.prime e)⟩
  obtain ⟨χ, h, e⟩ := Aux.AuxiliaryPrimeExistence₃.extend_mod (E.complex.mono F.le) S.isLevel (T.isLevel.1.diff S.isLevel.stable) Set.disjoint_sdiff_right reps (fun _ => .univ)
    (fun v => ⟨.mk' (fun g => .ofAdd (f v ⟨g, g.2.2⟩)) fun a b => (hf v).2 ⟨a, a.2.2⟩ ⟨b, b.2.2⟩ a.2.1 b.2.1, BaseChange₃.UnitsAndCharacters.continuous_of_smooth (hf v).1⟩)
    fun h hh b _ i => pair_eq_zero_right Aux.AuxiliaryPrimeExistence₃.isPairing (Aux.AuxiliaryPrimeExistence₃.coc_mem_Z1_triv _) (B1_anti le_top (det h ⟨hh.1, fun w n => hh.2 w fun m => n (hT.le m)⟩ b))
  rw [Set.union_diff_cancel (show S.set ⊆ T.set from hT.le)] at h
  exact ⟨T, hT, χ, mem_homs.2 ⟨fun a b => h.1.2 a b trivial trivial, Aux.AuxiliaryPrimeExistence₃.locConst h.1.1, fun g ⟨w, a, b⟩ => h.2 w a g b⟩, fun v g hg => e v g hg trivial⟩

theorem exists_new (N : ℕ) [hN : PP p N] (dvd : p ∣ N) :
    ∃ T, Mod S T ∧ ∃ χ ∈ T.homs (ZMod N), (∀ w ∈ S, ∀ g : F.G, ↑g ∈ w.D → χ g = 0) ∧ ∃ j ∈ inertiaOff F.G S.set, χ j = 1 := by
  obtain ⟨T, hT, det⟩ := exists_detect p hF hS
  obtain ⟨U, hU, w, hw, -⟩ := exists_place hF hT.fixed (1 : F.G →* ℕ) (.const 1) (fun _ _ => rfl) 1
  have k (w : Place p) : ∃ f ∈ Z1 (tr F N) w.D, (w ∈ T → f = 0) ∧ (w ∉ T → ∃ g : F.G, ↑g ∈ w.D ∧ f g = 1) := by
    by_cases h : w ∈ T; · exact ⟨0, zero_mem _, by simp [h]⟩
    obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
    obtain ⟨u, a, -, b⟩ := BaseChange₃.UnitsAndCharacters.exists_unr (F := F) N (φ := ⟨φ, hφ.mem⟩) hφ
    exact ⟨u, a, (absurd · h), fun _ => ⟨_, hφ.mem_D, b⟩⟩
  choose f hf z one using k
  obtain ⟨V, hV, χ, hχ, loc⟩ := wang hF hU.fixed fun v => hf v.1.place
  have triv (w) (h : w ∈ T) (g : F.G) (hg : ↑g ∈ w.D) : χ g = 0 := by
    obtain ⟨v, c, e⟩ := exists_prime (hU.le h)
    rw [← homs_conj hχ c, loc v _ (e ▸ Place.conj_mem_D_smul.2 hg), z _ (e ▸ (T.smul_mem_iff c.2).2 h)]; rfl
  refine ⟨V, ⟨hT.le.trans (hU.le.trans hV.le), hV.fixed⟩, χ, hχ, fun w h => triv w (hT.le h), ?_⟩
  have r := ZMod.castHom dvd (ZMod p)
  obtain ⟨j, hj, ne⟩ : ∃ j ∈ inertiaOff F.G T.set, r (χ j) ≠ 0 := by
    by_contra! un
    rw [BaseChange₃.UnitsAndCharacters.mu_p] at det
    obtain ⟨v, c, e⟩ := exists_prime hw.1
    obtain ⟨g, hg, e⟩ := one v.1.place (e ▸ mt (T.smul_mem_iff c.2).1 hw.2)
    have := BaseChange₃.UnitsAndCharacters.mem_B1_tr.1 (det (r ∘ χ) ⟨⟨Selmer.smoothOn_of ((homs_const hχ).comp r) _, fun a b _ _ => by simp [hχ.1]⟩, fun w a g b => un g ⟨w, a, b⟩⟩
      fun w h => BaseChange₃.UnitsAndCharacters.mem_B1_tr.2 fun g hg => by simp [triv w h.1 g hg]) g trivial
    simp [loc v g hg, e] at this
  obtain ⟨n, rfl⟩ := hN.out
  obtain ⟨a, ha⟩ : ∃ a, a * χ j = 1 := IsUnit.exists_left_inv (by
    rw [← (χ j).natCast_zmod_val] at ne ⊢
    rw [map_natCast, ← isUnit_iff_ne_zero] at ne
    rw [ZMod.isUnit_iff_coprime] at ne ⊢; exact ne.pow_right n)
  exact ⟨j ^ a.val, off hT.le (hj.imp fun w h => ⟨h.1, pow_mem h.2 _⟩), by rwa [homs_pow hχ, ZMod.natCast_zmod_val]⟩

theorem wang_new (dvd : p ∣ N) {f : S.primes → F.G → ZMod N} (hf : ∀ v, f v ∈ Z1 (tr F N) v.1.place.D) :
    ∃ T, Mod S T ∧ ∃ χ ∈ T.homs (ZMod N), (∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → χ g = f v g) ∧ ∃ j ∈ inertiaOff F.G S.set, χ j = 1 := by
  obtain ⟨T, hT, χ, hχ, loc⟩ := wang hF hS hf
  obtain ⟨V, hV, η, hη, z, j, hj, e⟩ := exists_new hF hT.fixed N dvd
  exact ⟨V, ⟨hT.le.trans hV.le, hV.fixed⟩, _, add_mem (T.homs_mono hV.le hχ) hη, fun v g h => by simp [loc v g h, z _ (hT.le (S.mem_primes.1 v.2)) g h],
    j, off hT.le hj, by simp [e, homs_unr hχ hj]⟩

theorem solve {c : F.G → F.G → ZMod N} (hc : Two S c) (l : S.primes → F.G → ZMod N) (hl : ∀ v, Splits v.1.place c (l v)) :
    ∃ (T : F.Lev) (u : F.G → ZMod N), Mod S T ∧ IsLocallyConstant u ∧ (∀ j ∈ inertiaOff F.G T.set, u j = u 1) ∧ (∀ a b, c a b = u b - u (a * b) + u a) ∧
      ∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → u g = l v g := by
  obtain ⟨T, hT, det⟩ := exists_detect N hF hS
  obtain ⟨u, sm, un, d⟩ := hasse_level (E.complex.mono F.le) T.isLevel isDual (fun _ _ _ _ _ => rfl) (fun h a b => det h a fun w m => b w m.1) (hc.mem ⊤)
    (fun w hw a b j _ _ h => hc.unr j (off hT.le ⟨w, hw, h⟩) a b) fun w _ => by
      by_cases m : w ∈ S; swap
      · exact mem_B2_of_unram isDual.left.smooth (PP.tors N) (fun _ _ _ => rfl) (hc.mem _) fun a b j _ _ h => hc.unr j ⟨w, m, h⟩ a b
      obtain ⟨v, g, e⟩ := exists_prime m
      have mem {a : F.G} (h : ↑a ∈ w.D) : ↑(g * a * g⁻¹) ∈ v.1.place.D := e ▸ Place.conj_mem_D_smul.2 h
      have s : SmoothOn w.D fun a => l v (g * a * g⁻¹) := (hl v).1.imp fun U h a u ha hu m => by
        simpa only [conj_mul] using h _ _ (mem ha) (mem hu) (U.isNormal'.conj_mem _ m g)
      refine ⟨_, s.comp₂ (Selmer.smoothOn_of ((hc.const.comp_continuous (f := fun a => (g * a * g⁻¹, g)) (by fun_prop)).sub
        (hc.const.comp_continuous (f := fun a => (g, a)) (by fun_prop))) _) (· - ·), fun a b ha hb => ?_⟩
      have h1 := (hl v).2 _ _ (mem ha) (mem hb)
      have h2 := hc.rel (g * a * g⁻¹) (g * b * g⁻¹) g
      have h3 := hc.rel (g * a * g⁻¹) g b
      simp only [conj_mul, inv_mul_cancel_right, BaseChange₃.UnitsAndCharacters.tr_apply, Pi.sub_apply, comp_apply, uncurry_apply_pair] at h1 h2 h3 ⊢
      linear_combination h1 - h2 + h3 - hc.rel g a b
  simp only [BaseChange₃.UnitsAndCharacters.tr_apply] at d
  obtain ⟨V, hV, χ, hχ, loc⟩ := wang hF hS (f := fun v g => l v g - u g) fun v => ⟨(hl v).1.comp₂ (sm.anti le_top) (· - ·), fun a b ha hb => by
    rw [BaseChange₃.UnitsAndCharacters.tr_apply]; linear_combination (hl v).2 a b ha hb - d a b⟩
  refine ⟨T ⊔ V, u + χ, ⟨le_sup_of_le_left hT.le, fun w h => Or.elim h (hT.fixed w) (hV.fixed w)⟩, (Aux.AuxiliaryPrimeExistence₃.locConst sm).add (homs_const hχ), fun j h => ?_,
    fun a b => by simp only [d, Pi.add_apply, hχ.1]; ring, fun v g h => by simp [loc v g h]⟩
  obtain ⟨w, a, b⟩ := off le_sup_left h
  simp [← un w a 1 j b, homs_unr hχ (off le_sup_right h), show χ 1 = 0 from (toHom hχ).map_one]

end ArtinAllFields.EF.MC.CentralEmbeddingProblem
