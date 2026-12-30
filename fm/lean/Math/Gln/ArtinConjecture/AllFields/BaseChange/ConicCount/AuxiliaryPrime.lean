import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.IwasawaDerivations
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.RegularQuotient
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Simple
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.GroupTheory
noncomputable section
namespace ArtinAllFields.BaseChange₃.ConicCount
open ArtinSoluble Iwasawa Fld IsLocalRing
open PadicInt (toZMod)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T U V : F.Lev} {W : Type} [CommRing W] [IsCoef p W]
  {P : Ideal (Iwasawa W T.LevelClassGroup)} {ψ η : F.G → ℤ_[p]} {g g' τ φ : F.G} {w : Place p} {𝓝 : Set (Ideal S.Λ)} {υ : ∀ T : F.Lev, Iwasawa W T.LevelClassGroup}

theorem isUnit_of_toZMod {x : ℤ_[p]} (h : toZMod x ≠ 0) : IsUnit x := by
  rwa [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, notMem_maximalIdeal] at h

theorem bar_hom (h : η ∈ T.homs ℤ_[p]) : bar η ∈ T.homs (ZMod p) :=
  ⟨fun a b => (congrArg toZMod (h.1 a b)).trans (map_add _ _ _), fun g hg => (congrArg toZMod (h.2 g hg)).trans (map_zero _)⟩

theorem hom_congr (h : η ∈ T.homs ℤ_[p]) (e : T.toCl g = T.toCl g') : η g = η g' := by
  obtain ⟨c, rfl⟩ := Lev.isFn_of_mem h
  exact congrArg c e

theorem exists_closed {M : Type} [CommGroup M] (χ : F.G →* M) (h : IsClosed (χ.ker : Set F.G)) :
    ∃ H : Subgroup (𝔾 p), IsClosed (H : Set (𝔾 p)) ∧ ∀ g : F.G, ↑g ∈ H ↔ χ g = 1 :=
  ⟨χ.ker.map F.G.subtype, F.K.isClosed.isClosedMap_subtype_val _ h, fun _ => Subgroup.mem_map_iff_mem F.G.subtype_injective⟩

theorem kills_inertia (hq : IsNew T ⟨w, τ, φ⟩) {M : Type} [CommGroup M] (χ : F.G →* M) (h : IsClosed (χ.ker : Set F.G)) (hτ : χ τ = 1) {v : Place p}
    (hv : v ∈ T.add w) (nv : v ∉ T) (hg : ↑g ∈ v.I) : χ g = 1 := by
  obtain ⟨H, c, k⟩ := exists_closed χ h
  obtain ⟨a, ha, rfl⟩ := hv.resolve_left nv
  lift a to F.G using ha
  simpa using (k (a⁻¹ * g * a)).1 (hq.deep.isTau.I_le hq.deep.moving c ((k τ).2 hτ) ⟨Place.mem_I_smul.1 hg, SetLike.coe_mem _⟩)

theorem collides_of_smul {𝔭 : Ideal T.Λ} {a : 𝔾 p} (ha : a ∈ F.G) (h : T.Collides 𝔭 (a • w)) : T.Collides 𝔭 w := fun g hg => by
  lift a to F.G using ha
  have := h (a * g * a⁻¹) (Place.conj_mem_D_smul.2 hg)
  rwa [map_mul T.toCl, map_mul T.toCl, map_inv, mul_inv_cancel_comm] at this

theorem collides_new (hq : IsNew T ⟨w, τ, φ⟩) (le : U ≤ T) {𝔭 : Ideal U.Λ} (h : of ℤ_[p] (U.toCl φ) - 1 ∈ 𝔭) : U.Collides 𝔭 w := fun g hg => by
  obtain ⟨H, c, k⟩ := exists_closed ((Lev.Sd.ch 𝔭).comp U.toCl.toMonoidHom) ((Lev.Sd.isClosed_ker 𝔭).preimage U.toCl.continuous)
  have t : U.toCl τ = 1 := (cl_coe τ).symm.trans (cl_eq_one_of_mem_ramKer (I_le_ramKer _ (fun m => hq.notMem (le m)) hq.deep.isTau.1))
  exact Lev.Sd.character_eq_one_iff_sub_one_mem.1 ((k g).1 (Marked.IsOver.D_le (K := F.K) hq.deep.toIsOver c ((k τ).2 ((congrArg (Lev.Sd.ch 𝔭) t).trans (map_one _)))
    ((k φ).2 (Lev.Sd.character_eq_one_iff_sub_one_mem.2 h)) ⟨hg, g.2⟩))

theorem exists_eq_mk {q : Marked p} (hq : IsNew T q) : ∃ (w : Place p) (τ φ : F.G), q = ⟨w, τ, φ⟩ :=
  ⟨q.w, ⟨q.τ, hq.deep.isTau.1.2⟩, ⟨q.φ, hq.deep.isFrob.1⟩, rfl⟩

theorem adm_add (hT : Adm S 𝓝 T) (hq : IsNew T ⟨w, τ, φ⟩) (h : ∀ 𝔫 ∈ 𝓝, of ℤ_[p] (S.toCl φ) - 1 ∉ 𝔫) : Adm S 𝓝 (T.add w) := by
  refine ⟨hT.1.trans (T.deepLE_add hq.deep.deep), ?_⟩
  rintro 𝔫 m v (hv | ⟨a, ha, rfl⟩)
  exacts [hT.2 𝔫 m v hv, fun _ c => h 𝔫 m (collides_of_smul ha c φ hq.deep.isFrob.mem_D)]

theorem toCl_tau (hq : IsNew T ⟨w, τ, φ⟩) : T.toCl τ = 1 := (cl_coe τ).symm.trans (cl_eq_one_of_mem_ramKer (I_le_ramKer _ hq.notMem hq.deep.isTau.1))
theorem el_one_eq_zero_of_isNew (hq : IsNew T ⟨w, τ, φ⟩) : el T (1 : W) τ = 0 := by rw [el, toCl_tau hq, map_one, map_one, one_mul, sub_self]
theorem hom_tau (hq : IsNew T ⟨w, τ, φ⟩) (h : η ∈ T.homs ℤ_[p]) : η τ = 0 := (isDer_hom h).zero _ (toCl_tau hq ▸ .one)

theorem dvd_of_low (hq : IsNew T ⟨w, τ, φ⟩) {x y : Iwasawa W (T.add w).LevelClassGroup} (h : low (T.le_add w) x = low (T.le_add w) y) : el (T.add w) 1 τ ∣ x - y := by
  rw [el, map_one, one_mul, ← neg_sub, neg_dvd, ← Ideal.mem_span_singleton]
  have m := Ideal.mem_span_singleton_self (of W ((T.add w).toCl τ) - 1)
  generalize Ideal.span {of W ((T.add w).toCl τ) - 1} = J at m ⊢
  have : (Lev.lower (T.le_add w)).toMonoidHom.ker ≤ (Lev.Sd.ch J).ker := (Cl.ker_map F.K (T.le_add w)).le.trans
    (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
      rintro _ ⟨v, hv, x, hx, rfl⟩
      rw [cl_of_mem hx.2]
      exact kills_inertia (g := ⟨x, hx.2⟩) hq ((Lev.Sd.ch J).comp (T.add w).toCl.toMonoidHom) ((Lev.Sd.isClosed_ker J).preimage (T.add w).toCl.continuous)
        (Lev.Sd.character_eq_one_iff_sub_one_mem.2 m) hv.1 hv.2 hx.1)) (Lev.Sd.isClosed_ker J))
  exact ((ker_push (A := W) (Lev.lower (T.le_add w))).le.trans (augIdeal_le.2 fun a ha => Lev.Sd.character_eq_one_iff_sub_one_mem.1 (this ha))) ((RingHom.sub_mem_ker_iff _).2 h)

theorem hom_new (hT : T.Full) (hq : IsNew T ⟨w, τ, φ⟩) : ∃ η ∈ (T.add w).homs ℤ_[p], η τ = 1 := by
  classical
  by_contra! n
  have le : (T.add w).homs ℤ_[p] ≤ T.homs ℤ_[p] := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.iff_fg.1 inferInstance) (maximalIdeal_le_jacobson ⊥) fun η hη => ?_
    have z : bar η τ = 0 := by_contra fun k => let ⟨x, hx⟩ := (isUnit_of_toZMod k).exists_left_inv; n (x • η) (Submodule.smul_mem _ _ hη) hx
    obtain ⟨a, b, c⟩ := (Lev.mem_homs_zmod _).1 (bar_hom hη)
    obtain ⟨ξ, hξ, e⟩ := exists_lift hT (ψ := bar η) (T.mem_homs_zmod.2 ⟨a, b, fun v nv g hg => (em (v ∈ T.add w)).elim
      (fun hv => kills_inertia hq (EisensteinLadder.FieldTowers₂.IsAdd.hom a) ((isClosed_singleton (x := (0 : ZMod p))).preimage b) z hv nv hg) fun hv => c v hv g hg⟩)
      fun v _ _ g hg t => by
        have : IsOfFinOrder (Cl.map (inf_le_right : v.D ⊓ F.G ≤ F.G) (T.add w).set.subset_univ _) := MonoidHom.isOfFinOrder _ t
        rw [Cl.map_cl _ _ (show ↑g ∈ v.D ⊓ F.G from ⟨hg, g.2⟩), cl_coe] at this
        rw [bar, (isDer_hom hη).zero g this, map_zero]
    choose d hd using fun g => Lev.Sd.p_dvd (a := η g - ξ g) (by rw [map_sub]; exact sub_eq_zero.2 (congrFun e g).symm)
    have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
    refine Submodule.mem_sup.2 ⟨ξ, hξ, (p : ℤ_[p]) • d, Submodule.smul_mem_smul (PComplete.mem_maximalIdeal p _)
      ⟨fun x y => mul_left_cancel₀ p0 ?_, fun x hx => mul_left_cancel₀ p0 ?_⟩, funext fun g => by simp [← hd]⟩
    · rw [mul_add, ← hd, ← hd, ← hd, hη.1, hξ.1]; ring
    · rw [← hd, hη.2 x hx, (T.homs_mono (T.le_add w) hξ).2 x hx]; ring
  have := Submodule.finrank_mono le
  rw [finrank_homs hT, finrank_homs (full_mono hT (T.deepLE_add (w := w) hq.deep.deep)), Lev.primes_add, Finset.filter_insert,
    if_pos (F.mover_smul w ▸ hq.deep.deep.smul (F.mover_mem w)),
    Finset.card_insert_of_notMem fun m => hq.notMem (T.prime_mem_primes.1 (Finset.mem_filter.1 m).1)] at this
  omega

theorem PrimeChainAbove.add {n} (h : PrimeChainAbove (tors W T.LevelClassGroup) n P) (hT : T.Full) (hq : IsNew T ⟨w, τ, φ⟩) : PrimeChainAbove (tors W (T.add w).LevelClassGroup) (n + 1) (P.comap (low (T.le_add w))) := by
  obtain ⟨η, hη, e⟩ := hom_new hT hq
  refine h.comap (low_surjective _) prime_tors (SetLike.lt_iff_le_and_exists.2 ⟨tors_le_comap _, el _ 1 τ, ?_, fun m => ?_⟩)
  · rw [Ideal.mem_comap, low_iwasawaElement, el_one_eq_zero_of_isNew hq]; exact zero_mem _
  · have := sub_mem m ((isDer_hom hη).mem_tors m)
    rw [IsDer.D_el_of_eq_one _ e, sub_sub_cancel] at this
    exact prime_tors.one_notMem this

variable (𝓝 ψ g) in
structure AuxiliaryElementConditions : Prop where
  deep : F.ε g = 1
  inert : bar ψ g ≠ 0
  spares : ∀ 𝔫 ∈ 𝓝, of ℤ_[p] (S.toCl g) - 1 ∉ 𝔫

variable (P g g') in
structure Knot : Prop where
  free : Free T g g'
  gen : Gen (fib T W) [coef T W T.zeta, el T 1 g, el T 1 g'] P
  le : fib T W ≤ P
  ch : PrimeChainAbove (tors W T.LevelClassGroup) 4 P

theorem exists_opens (hT : T.Full) (hψ : ψ ∈ T.homs ℤ_[p]) (moves : ∃ g, F.ε g = 1 ∧ bar ψ g ≠ 0) : ∃ 𝒰 : Fin 2 → Set F.G,
    (∀ i, IsOpen (𝒰 i) ∧ (∃ g ∈ 𝒰 i, F.ε g = 1) ∧ ∀ g ∈ 𝒰 i, bar ψ g ≠ 0) ∧ ∀ g ∈ 𝒰 0, ∀ g' ∈ 𝒰 1, Free T g g' := by
  obtain ⟨a, a1, a2⟩ := moves
  have top : ∀ η : F.G → ℤ_[p], ∃ b, ∀ g, η b ∣ η g := fun η => by
    obtain ⟨_, ⟨b, rfl⟩, h⟩ := (wellFounded_dvdNotUnit (α := ℤ_[p])).has_min _ (Set.range_nonempty η)
    exact ⟨b, fun g => by_contra fun n => h _ ⟨g, rfl⟩ (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left n) n)⟩
  obtain ⟨c, c1, -, -, c3, -⟩ := F.exists_cyc
  obtain ⟨s, hs⟩ := top c
  obtain ⟨⟨ξ, hξ⟩, k, ne⟩ := (Submodule.ne_bot_iff _).1 (show LinearMap.ker (((LinearMap.proj a).prod (LinearMap.proj s)).comp (T.homs ℤ_[p]).subtype) ≠ ⊥ from
    fun e => by
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 e)
      rw [Module.finrank_prod, Module.finrank_self] at this
      have := le_finrank_homs hT
      omega)
  obtain ⟨ka, ks⟩ : ξ a = 0 ∧ ξ s = 0 := Prod.mk_eq_zero.1 k
  obtain ⟨b, hb⟩ := top ξ
  choose η e using hb
  have b0 : ξ b ≠ 0 := fun z => ne (Subtype.ext (funext fun g => (e g).trans (by simp [z])))
  have z : ∀ g, ξ g = 0 → η g = 0 := fun g h => (mul_eq_zero.1 ((e g).symm.trans h)).resolve_left b0
  have hη : η ∈ T.homs ℤ_[p] := ⟨fun x y => mul_left_cancel₀ b0 (by rw [mul_add, ← e, ← e, ← e, hξ.1]), fun x hx => z x (hξ.2 x hx)⟩
  obtain ⟨d, d1, d2⟩ : ∃ d, F.ε d = 1 ∧ η d = 1 := by
    obtain ⟨x, hx⟩ := hs b
    obtain ⟨y, hy⟩ := EisensteinLadder.FieldTowers₂.IsAdd.exists_smul (f := fun g : F.G => (c g, η g)) (fun a b => Prod.ext ((c1 T).1 a b) (hη.1 a b))
      ((T.mem_homs_padic.1 (c1 T)).2.1.prodMk (T.mem_homs_padic.1 hη).2.1) (-x) s
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hy
    exact ⟨b * y, (c3 _).1 (by rw [(c1 T).1, hy.1, hx]; ring), by rw [hη.1, hy.2, z s ks, (left_eq_mul₀ b0).1 (e b)]; ring⟩
  have op : ∀ t : Set (ZMod p), IsOpen {g | bar ψ g ≠ 0 ∧ bar η g ∈ t} := fun t =>
    ((isOpen_discrete {0}ᶜ).preimage (T.mem_homs_zmod.1 (bar_hom hψ)).2.1).inter ((isOpen_discrete t).preimage (T.mem_homs_zmod.1 (bar_hom hη)).2.1)
  refine ⟨![{g | bar ψ g ≠ 0 ∧ bar η g = 0}, {g | bar ψ g ≠ 0 ∧ bar η g = 1}], Fin.forall_fin_two.2
    ⟨⟨op {0}, ⟨a, ⟨a2, by simp [bar, z a ka]⟩, a1⟩, fun _ h => h.1⟩, op {1}, ?_, fun _ h => h.1⟩, ?_⟩
  · by_cases h : bar ψ d = 0
    · exact ⟨d * a, ⟨by rwa [(bar_hom hψ).1, h, zero_add], by simp [bar, hη.1, z a ka, d2]⟩, by simp [a1, d1]⟩
    · exact ⟨d, ⟨h, by simp [bar, d2]⟩, d1⟩
  · rintro g ⟨g1, g2⟩ g' ⟨-, g3⟩ x y
    unfold bar at g1 g2 g3
    obtain ⟨i, hi⟩ := (isUnit_of_toZMod (x := ψ g * η g' - ψ g' * η g) (by simpa [g2, g3] using g1)).exists_left_inv
    refine ⟨(i * (x * η g' - y * η g)) • ψ + (i * (y * ψ g - x * ψ g')) • η, add_mem (Submodule.smul_mem _ _ hψ) (Submodule.smul_mem _ _ hη), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination x * hi, by linear_combination y * hi⟩

theorem exists_knot (hF : IsFrame S 𝓝 ψ υ) (hT : Adm S 𝓝 T) (hP : IsGood T ψ (υ T) P) {f} (hf : f ∉ P) :
    ∃ g g', ∃ Q : Ideal (Iwasawa W T.LevelClassGroup), f ∉ Q ∧ AuxiliaryElementConditions ψ g 𝓝 ∧ AuxiliaryElementConditions ψ g' 𝓝 ∧ Knot Q g g' := by
  have full := full_mono hF.large.toFull hT.1
  obtain ⟨𝒰, h𝒰, free⟩ := exists_opens full (S.homs_mono hT.1.le hF.hom) hF.moves
  obtain ⟨⟨pr, le⟩, min⟩ := hP.minimal
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at le
  have c : PrimeChainAbove (tors W T.LevelClassGroup) 2 P := ((PrimeChainAbove.zero prime_tors le_rfl).succ prime_fib tors_lt_fib).succ pr (SetLike.lt_iff_le_and_exists.2
    ⟨le.1, _, le.2, fun m => hP.zeta' (by have := le.1 ((isDerivation_of_bool true).mem_fib m); rwa [IsDer.D_zeta] at this)⟩)
  obtain ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, Q₁, Q₂, p₁, p₂, l₁, l₂, nf, gen⟩ := exists_cut₂ (ζ := coef T W T.zeta) pr le.1
    ⟨List.forall_mem_singleton.2 le.2, fun Q a b c d => min ⟨b, sup_le c (Q.span_singleton_le_iff_mem.2 (List.forall_mem_singleton.1 d))⟩ a⟩ hf
    (fun i => el T 1 '' {g ∈ 𝒰 i | AuxiliaryElementConditions ψ g 𝓝}) fun i 𝓑 fin h𝓑 => by
      have k : ∀ B ∈ 𝓑, fib T W ≤ B ∧ IsPlain T (B.comap (coef T W)) := fun B hB => by
        obtain ⟨r, hr, x, m⟩ := h𝓑 B hB
        have := m.1.1
        have l := le_sup_left.trans m.1.2
        exact ⟨l, isPlain_of_height full (p_mem l) ((height_comap_le m).trans (by norm_cast; omega))⟩
      obtain ⟨q, hq, sub, g, hg, e⟩ := exists_fresh T ((fin.eventually_all.2 fun B hB => (k B hB).2.fresh).and
        (hF.finite.eventually_all.2 fun 𝔫 m => (hF.plain 𝔫 m).fresh)) (h𝒰 i).1 (h𝒰 i).2.1
      obtain ⟨w, τ, φ, rfl⟩ := exists_eq_mk hq
      obtain rfl : g = φ := Subtype.ext e
      obtain ⟨s1, s2⟩ := sub (w.mem_prime_self _)
      exact ⟨_, ⟨g, ⟨hg, hq.deep.deep.2 ⟨hq.deep.isFrob.mem_D, g.2⟩, (h𝒰 i).2.2 g hg, fun 𝔫 m h => s2 𝔫 m (collides_new hq hT.1.le h)⟩, rfl⟩,
        fun u => by simpa [el] using u.map (aug W T.LevelClassGroup), fun B hB h => s1 B hB (collides_new hq le_rfl ((el_mem_iff (k B hB).1 (by simp)).1 h))⟩
  exact ⟨g, g', Q₂, nf, hg.2, hg'.2, free g hg.1 g' hg'.1, gen, le.1.trans (l₁.trans l₂).le, (c.succ p₁ l₁).succ p₂ l₂⟩
end ArtinAllFields.BaseChange₃.ConicCount
