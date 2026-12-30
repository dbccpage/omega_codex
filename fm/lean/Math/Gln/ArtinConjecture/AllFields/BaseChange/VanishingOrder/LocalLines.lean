import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LagrangianDuality
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Fld
open ArtinSoluble.Tate hiding cup
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {ψ φ₀ : F.G → ℤ_[p]}

namespace LocalLines
variable {w w' : Place p} {a b χ : F.G → ZMod p} {𝒬 : Set (Place p)}

section
variable {A : Type} [CommRing A] {η : F.G → A} (h : η ∈ S.homs A)
theorem exists_conj (e : F.prime w' = F.prime w) {g : F.G} (m : ↑g ∈ w.D) : ∃ u : F.G, ↑(u * g * u⁻¹) ∈ w'.D := by
  obtain ⟨u, hu, rfl⟩ := F.prime_eq_iff.1 e
  exact ⟨⟨u, hu⟩, Place.conj_mem_D_smul.2 m⟩
include h
theorem hom_pow (g) (i : ℕ) : η (g ^ i) = i * η g := by
  induction i with
  | zero => simpa using h.1 1 1
  | succ i ih => rw [pow_succ, h.1, ih]; push_cast; ring
theorem hom_conj (u g) : η (u * g * u⁻¹) = η g := by rw [h.1, add_comm, ← h.1, inv_mul_cancel_left]
theorem van_place (w) : Van η (F.prime w).place ↔ Van η w :=
  have {w w'} (e : F.prime w' = F.prime w) (v : Van η w') : Van η w := fun g m => (exists_conj e m).elim fun u m => hom_conj h u g ▸ v _ m
  ⟨this (F.prime_place _), this (F.prime_place _).symm⟩
end

theorem bar_mem (h : ψ ∈ S.homs ℤ_[p]) : bar ψ ∈ S.homs (ZMod p) := ⟨fun _ _ => by simp [bar, h.1], fun g m => by simp [bar, h.2 g m]⟩

theorem mem_of_van (h : a ∈ T.homs (ZMod p)) (H : ∀ w ∈ T, w ∉ S → ∃ b ∈ S.homs (ZMod p), Van (a - b) w) : a ∈ S.homs (ZMod p) := by
  obtain ⟨m, c, u⟩ := T.mem_homs_zmod.1 h
  refine S.mem_homs_zmod.2 ⟨m, c, fun w n g i => (em (w ∈ T)).elim (fun t => ?_) (u w · g i)⟩
  obtain ⟨b, hb, v⟩ := H w t n
  simpa [(S.mem_homs_zmod.1 hb).2.2 w n g i] using v g (w.I_le_D i)

theorem notMem_P (h : w ∉ S) : w ∉ E.P := fun e => h (S.isLevel.2 (E.P_subset e))

theorem eq_smul_σ (h : a ∈ S.homs (ZMod p)) (H : ∀ g, F.ε g = 1 → a g = 0) : ∃ t : ZMod p, a = t • F.σ := by
  obtain ⟨c, hc, sur, cσ, c0, -⟩ := F.exists_cyc
  obtain ⟨u, hu⟩ := sur 1
  refine ⟨a u, funext fun g => ?_⟩
  obtain ⟨i, -, e⟩ := (c g).exists_mem_range
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at e
  obtain ⟨x, e⟩ := e
  obtain ⟨x, rfl⟩ := sur x
  have : F.σ g = i := by rw [← cσ, eq_add_of_sub_eq e]; simp
  rw [Pi.smul_apply, this]
  obtain ⟨g, rfl⟩ := mul_left_surjective (u ^ i * x ^ p) g
  simp only [(hc S).1, hom_pow (hc S), hu] at e
  simp [h.1, hom_pow h, H g ((c0 g).1 (by linear_combination e)), mul_comm (a u)]

theorem moves (h : a ∈ S.homs (ZMod p)) (ne : a ≠ 0) {u} (hu : F.σ u ≠ 0) (e : a u = 0) : ∃ g, F.ε g = 1 ∧ a g ≠ 0 := by
  by_contra! H
  obtain ⟨t, rfl⟩ := eq_smul_σ h H
  exact ne (by rw [(mul_eq_zero.1 e).resolve_right hu, zero_smul])

theorem moves₂ {χ a : S.homs (ZMod p)} (h0 : χ.1 ≠ 0) (ne : a ∉ ZMod p ∙ χ) {u} (hu : F.σ u ≠ 0) (e : χ.1 u = 0) (e' : a.1 u = 0) :
    ∃ g, F.ε g = 1 ∧ χ.1 g = 0 ∧ a.1 g ≠ 0 := by
  obtain ⟨h, h1, h2⟩ := moves χ.2 h0 hu e
  obtain ⟨g, g1, g2⟩ := moves (a - (a.1 h / χ.1 h) • χ).2
    (fun z => ne (Submodule.mem_span_singleton.2 ⟨_, (sub_eq_zero.1 (Subtype.ext z)).symm⟩)) hu (by simp [e, e'])
  refine ⟨g * h ^ (-χ.1 g / χ.1 h).val, by simp [g1, h1], by simp [χ.2.1, hom_pow χ.2, h2], fun z => g2 ?_⟩
  rw [a.2.1, hom_pow a.2, ZMod.natCast_zmod_val] at z
  change a.1 g - _ * χ.1 g = 0
  linear_combination z

theorem rs_eq_zero_iff_van {a : S.homs (ZMod p)} : rs w a = 0 ↔ Van a.1 w :=
  ⟨fun e g m => congrFun (congrArg Subtype.val e) ⟨g, m, g.2⟩, fun h => Subtype.ext (funext fun g => h (toK g) g.2.1)⟩

def red (f : LocalContinuousHom F w ℤ_[p]) : LocalContinuousHom F w (ZMod p) := ⟨fun g => PadicInt.toZMod (f.1 g), fun _ _ => by simp [f.2.1],
  have := zpFinite_zmod (p := p)
  (IsFiniteZpModule.continuous (p := p) (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative).comp f.2.2⟩

theorem eq_zero_of_frob (x : LocalContinuousHom F w (ZMod p)) (u : ∀ g : Loc F.G w, ↑g ∈ w.I → x.1 g = 0) {φ : Loc F.G w} (hφ : w.IsFrob F.G φ) (e : x.1 φ = 0) :
    x = 0 := by
  let f : Loc F.G w →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (x.1 g)) x.2.1
  ext g
  obtain ⟨g', m, e⟩ := hφ.D_le (K := F.K) (H := f.ker.map (Subgroup.subtype _))
    (((isClosed_singleton (x := 0)).preimage x.2.2).isCompact.image continuous_subtype_val).isClosed
    (fun g m => ⟨⟨g, w.I_le_D m.1, m.2⟩, u _ m.1, rfl⟩) ⟨φ, e, rfl⟩ g.2
  obtain rfl := Subtype.ext e
  exact m

theorem exists_factor (f : LocalContinuousHom F w ℤ_[p]) :
    ∃ f' : Cl (w.D ⊓ F.G) Set.univ →ₜ* Multiplicative ℤ_[p], ∀ g : Loc F.G w, (f' (cl _ _ g.1)).toAdd = f.1 g := by
  obtain ⟨f', h⟩ := Cl.exists_lift (K := w.D ⊓ F.G) (S := Set.univ) (A := Multiplicative ℤ_[p])
    (fun a ne => (not_forall.1 (mt IsFiniteZpModule.eq_one ne)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩)
    ⟨.mk' (fun g => .ofAdd (f.1 g)) f.2.1, f.2.2⟩ fun _ h => (h trivial).elim
  exact ⟨f', fun g => by rw [cl_coe, h]; rfl⟩

theorem exists_div (f : LocalContinuousHom F w ℤ_[p]) {d : ℤ_[p]} (hd : d ≠ 0) (h : ∀ g, d ∣ f.1 g) : ∃ f' : LocalContinuousHom F w ℤ_[p], ∀ g, f.1 g = d * f'.1 g := by
  choose f' e using h
  exact ⟨⟨f', fun g h => mul_left_cancel₀ hd (by rw [mul_add, ← e, ← e, ← e, f.2.1]),
    ((continuous_const_mul d).isClosedEmbedding (mul_right_injective₀ hd)).continuous_iff.2 (f.2.2.congr e)⟩, e⟩

theorem loc_mem_Lc (h : ψ ∈ S.homs ℤ_[p]) (w) : loc w ψ ∈ LocalContinuousHom F w ℤ_[p] :=
  ⟨fun g g' => h.1 (toK g) (toK g'), (S.mem_homs_padic.1 h).2.1.comp continuous_toK⟩

variable (F w) in
theorem exists_unram : ∃ (u : LocalContinuousHom F w ℤ_[p]) (φ : Loc F.G w), w.IsFrob F.G φ ∧ u.1 φ = 1 ∧ ∀ g : Loc F.G w, ↑g ∈ w.I → u.1 g = 0 := by
  obtain ⟨u, a, b⟩ := w.exists_unramChar F.K
  obtain ⟨φ, h⟩ := w.exists_isFrob F.K
  exact ⟨⟨fun g => (u g).toAdd, map_mul u, u.continuous⟩, ⟨φ, h.mem_D, h.mem⟩, h, b _ h, a⟩

theorem exists_ram (d : w.IsDeep F.G) : ∃ (f : LocalContinuousHom F w ℤ_[p]) (τ : Loc F.G w), f.1 τ = 1 ∧ ↑τ ∈ w.I := by
  obtain ⟨q, rfl, h⟩ := d.1.exists_marked F.K
  obtain ⟨f, e, -⟩ := Marked.IsDeep.exists_coords (K := F.K) (q := q) ⟨h, d⟩
  let τ : Loc F.G q.w := ⟨q.τ, q.w.I_le_D h.isTau.1.1, h.isTau.1.2⟩
  refine ⟨⟨fun g => (f g).toAdd.1, fun _ _ => by simp, continuous_fst.comp (continuous_toAdd.comp (map_continuous f))⟩, τ, ?_, h.isTau.1.1⟩
  simp only [e τ rfl, toAdd_ofAdd]

theorem exists_primitive (f : LocalContinuousHom F w ℤ_[p]) (h : ¬ ∀ x, f.1 x = 0) : ∃ (f' : LocalContinuousHom F w ℤ_[p]) (τ : _), f'.1 τ = 1 ∧ ∀ g, f.1 g = 0 → f'.1 g = 0 := by
  obtain ⟨τ, dv⟩ : ∃ τ, ∀ x, f.1 τ ∣ f.1 x := by
    obtain ⟨_, ⟨τ, rfl⟩, h⟩ := wellFounded_dvdNotUnit.has_min (Set.range f.1) (Set.range_nonempty _)
    exact ⟨τ, fun x => by_contra fun n => h _ ⟨x, rfl⟩ (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left n) n)⟩
  have ne : f.1 τ ≠ 0 := fun z => h fun x => zero_dvd_iff.1 (z ▸ dv x)
  obtain ⟨f', e⟩ := exists_div f ne dv
  exact ⟨f', τ, (left_eq_mul₀ ne).1 (e τ), fun g z => mul_left_cancel₀ ne (by rw [← e, z, mul_zero])⟩

theorem exists_inertia (hw : w ∈ pPlaces p) (g : F.G) : ∃ (j : Loc F.G w) (n : ℕ), n ≠ 0 ∧ ↑j ∈ w.I ∧ F.ε (toK j) = F.ε (g ^ n) := by
  obtain ⟨j, mj, e⟩ := exists_mem_I_eps_eq hw (F.ε g)
  obtain ⟨n, pos, -, hn⟩ := F.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero j
  refine ⟨⟨j ^ n, w.I_le_D (pow_mem mj n), hn⟩, n, pos.ne', pow_mem mj n, ?_⟩
  rw [map_pow, ← e, ← map_pow]; rfl

theorem exists_wild (hw : w ∈ pPlaces p) (g : Loc F.G w) (hg : F.σ (toK g) ≠ 0) : ∃ (f : LocalContinuousHom F w ℤ_[p]) (τ : _), f.1 τ = 1 ∧ f.1 g = 0 := by
  obtain ⟨u, φ, -, u1, u0⟩ := exists_unram F w
  obtain ⟨c, hc, -, cσ, c0, -⟩ := F.exists_cyc
  have hc := hc (Gal.wildLev F)
  have cg : c (toK g) ≠ 0 := fun e => hg (by rw [← cσ, e, map_zero])
  obtain ⟨j, n, pos, mj, e⟩ := exists_inertia hw (toK g)
  have hj : c (toK j) ≠ 0 := by rw [Ne, c0, e, ← c0, hom_pow hc]; exact mul_ne_zero (Nat.cast_ne_zero.2 pos) cg
  obtain ⟨f, hf⟩ : ∃ f : LocalContinuousHom F w ℤ_[p], ∀ x, f.1 x = c (toK g) * u.1 x - u.1 g * c (toK x) :=
    ⟨⟨c (toK g) • u.1 - u.1 g • loc w c, sub_mem (Submodule.smul_mem _ _ u.2) (Submodule.smul_mem _ _ (loc_mem_Lc hc w))⟩, fun _ => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]⟩
  obtain ⟨f', τ, a, b⟩ := exists_primitive f fun z => by
    have a := z j; have b := z φ
    rw [hf, u0 j mj, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at a
    rw [hf, a.resolve_right hj, u1, mul_one, zero_mul, sub_zero] at b
    exact cg b
  exact ⟨f', τ, a, b g (by rw [hf, mul_comm, sub_self])⟩

variable (F w) in
theorem exists_line : ∃ (f : LocalContinuousHom F w ℤ_[p]) (τ : Loc F.G w), f.1 τ = 1 ∧ (w.IsDeep F.G → ↑τ ∈ w.I) ∧
    (w ∈ pPlaces p → F.IsWitness w → ∃ g, F.σ (toK g) ≠ 0 ∧ f.1 g = 0) := by
  by_cases d : w.IsDeep F.G
  · obtain ⟨f, τ, a, b⟩ := exists_ram d
    exact ⟨f, τ, a, fun _ => b, fun m => (d.1.not_mem_pPlaces m).elim⟩
  by_cases h : w ∈ pPlaces p ∧ F.IsWitness w
  · obtain ⟨hw, g, m, hg⟩ := h
    obtain ⟨x, rfl⟩ : ∃ x : Loc F.G w, toK x = g := ⟨⟨g, m, g.2⟩, rfl⟩
    obtain ⟨f, τ, a, b⟩ := exists_wild hw x hg
    exact ⟨f, τ, a, (absurd · d), fun _ _ => ⟨x, hg, b⟩⟩
  · obtain ⟨u, φ, -, u1, -⟩ := exists_unram F w
    exact ⟨u, φ, u1, (absurd · d), fun a b => (h ⟨a, b⟩).elim⟩

theorem eq_zero_of_tors (h : a ∈ S.homs (ZMod p)) (hu : ∀ g : F.G, ↑g ∈ w.I → a g = 0) (g : F.G) (m : ↑g ∈ w.D)
    (t : IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g)) : a g = 0 := by
  obtain ⟨u, φ, hφ, u1, u0⟩ := exists_unram F w
  obtain ⟨f, e⟩ := exists_factor u
  have z : u.1 ⟨g, m, g.2⟩ = 0 := (e _).symm.trans (f.toMonoidHom.isOfFinOrder t).eq_one'
  have ap (x) : (rs w ⟨a, h⟩ - a (toK φ) • red u).1 x = a (toK x) - a (toK φ) * PadicInt.toZMod (u.1 x) := rfl
  have := ap ⟨g, m, g.2⟩
  rw [eq_zero_of_frob (rs w ⟨a, h⟩ - a (toK φ) • red u) (fun x i => by rw [ap, u0 x i, hu (toK x) i]; simp) hφ (by rw [ap, u1]; simp),
    z, map_zero, mul_zero, sub_zero] at this
  exact this.symm

variable (S) in
theorem exists_prime (h𝒬 : 𝒬 ∈ fresh F) {g : F.G} (hg : F.ε g = 1) : ∃ T v, S ≤ T ∧ T.primes = insert v S.primes ∧ v.place ∈ T ∧ v.place ∉ S ∧
    ∀ w ∈ T, w ∉ S → F.prime w = v ∧ w ∈ 𝒬 ∧ w.IsDeep F.G ∧ ∀ a ∈ S.homs (ZMod p), Van a w ↔ a g = 0 := by
  obtain ⟨q, new, sub, φ, m, e⟩ := exists_fresh S h𝒬 (isOpen_iInter_of_finite fun a : S.homs (ZMod p) =>
    (isOpen_discrete {a.1 g}).preimage (S.mem_homs_zmod.1 a.2).2.1) ⟨g, by simp, hg⟩
  refine ⟨S.add q.w, F.prime q.w, S.le_add _, S.primes_add _, ?_, ?_, fun w t n => ?_⟩
  · rw [← Lev.mem_primes, Lev.prime_mem_primes]; exact S.mem_add_self _
  · rw [← Lev.mem_primes, Lev.prime_mem_primes]; exact new.notMem
  obtain ⟨u, hu, rfl⟩ := Or.resolve_left t n
  refine ⟨F.prime_smul hu, sub ⟨u, hu, rfl⟩, new.deep.deep.smul hu, fun a h => ?_⟩
  have fr : q.w.IsFrob F.G φ := e ▸ new.deep.isFrob
  rw [← van_place h, F.prime_smul hu, van_place h, ← show a φ = a g from Set.mem_iInter.1 m ⟨a, h⟩]
  exact ⟨fun v => v φ fr.mem_D, fun z => rs_eq_zero_iff_van.1 (eq_zero_of_frob (rs q.w ⟨a, h⟩)
    (fun x => (S.mem_homs_zmod.1 h).2.2 _ new.notMem (toK x)) (φ := ⟨φ, fr.mem_D, φ.2⟩) fr z)⟩

theorem exists_both (ha : a ∈ S.homs (ZMod p)) (hb : b ∈ S.homs (ZMod p)) {P : F.G → Prop} {g h} (pg : P g) (ph : P h) (pm : P (g * h))
    (x : a g ≠ 0) (y : b h ≠ 0) : ∃ g, P g ∧ a g ≠ 0 ∧ b g ≠ 0 := by
  by_contra! H
  have u := H g pg x
  have v := not_not.1 (mt (H h ph) y)
  simpa [ha.1, hb.1, u, v, x, y] using H _ pm

variable (S) in
theorem exists_homs (h𝒬 : 𝒬 ∈ fresh F) (X : F.G → Prop) (hX : ∀ a ∈ S.homs (ZMod p), ∀ g, F.ε g = 1 → a g ≠ 0 → ∃ g, F.ε g = 1 ∧ a g ≠ 0 ∧ X g) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T, w ∉ S → w ∈ 𝒬 ∧ w.IsDeep F.G ∧ ∃ g, X g ∧ ∀ a ∈ S.homs (ZMod p), Van a w ↔ a g = 0) ∧
      ∀ f : ∀ v : F.Prime, LocalContinuousHom F v.place ℤ_[p], ∃ η ∈ T.homs ℤ_[p], ∀ v ∈ S.primes, ∀ g, η (toK g) = (f v).1 g := by
  have key (s : Finset (S.homs (ZMod p))) : ∃ T, S ≤ T ∧
      (∀ w ∈ T, w ∉ S → w ∈ 𝒬 ∧ w.IsDeep F.G ∧ ∃ g, X g ∧ ∀ a ∈ S.homs (ZMod p), Van a w ↔ a g = 0) ∧
      ∀ a ∈ s, (∀ w ∈ T, w ∉ S → Van a.1 w) → ∀ g, F.ε g = 1 → a.1 g = 0 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨S, le_rfl, fun _ a b => (b a).elim, by simp⟩
    | cons a s _ ih =>
      obtain ⟨T, l, h1, h2⟩ := ih
      simp only [Finset.forall_mem_cons]
      by_cases! h : ∀ g, F.ε g = 1 → a.1 g = 0
      · exact ⟨T, l, h1, fun _ => h, h2⟩
      obtain ⟨g, e, ne, x⟩ := h.elim fun g h => hX a a.2 g h.1 h.2
      obtain ⟨T', v, -, -, t, n, H⟩ := exists_prime S h𝒬 e
      exact ⟨T ⊔ T', l.trans le_sup_left, fun w t n => Or.elim t (h1 w · n) fun t => have := (H w t n).2; ⟨this.1, this.2.1, g, x, this.2.2⟩,
        fun V => (ne (((H _ t n).2.2.2 a a.2).1 (V _ (.inr t) n))).elim, fun b m V => h2 b m fun w t => V w (.inl t)⟩
  let _ := Fintype.ofFinite (S.homs (ZMod p))
  obtain ⟨T, l, h1, h2⟩ := key .univ
  refine ⟨T, l, h1, fun f => ?_⟩
  choose f' e using fun v => exists_factor (f v)
  obtain ⟨η, m, H⟩ := exists_hom (S := T) (V := T.set \ S.set) (T.isLevel.1.diff S.isLevel.1.1).1 (fun w m => ⟨m.1, (h1 w m.1 m.2).2.1⟩)
    (fun a m V => eq_smul_σ m (h2 ⟨a, mem_of_van m fun w t n => ⟨0, zero_mem _, by simpa using V w ⟨t, n⟩⟩⟩ (Finset.mem_univ _) fun w t n => V w ⟨t, n⟩))
    (T.lift fun v => f' v).toMonoidHom
  refine ⟨η, m, fun v s g => ?_⟩
  rw [S.mem_primes] at s
  rw [H v.place (l s) (·.2 s) (toK g) g.2.1, T.loc_place, ← e]
  exact congrArg _ (T.lift_incl _ ⟨v, T.mem_primes.2 (l s)⟩ _)

variable {l : ∀ v : F.Prime, LocalContinuousHom F v.place (ZMod p)}

variable (S l) in
def sel : Set (F.G → ZMod p) := {a | ∃ h : a ∈ S.homs (ZMod p), ∀ v ∈ S.primes, rs _ ⟨a, h⟩ ∈ cond (l v)}

variable (χ l) in
structure Fits : Prop where
  ne_zero : χ ≠ 0
  ne : ∀ v, l v ≠ 0
  mem : ∀ v, Van χ v.place ∨ loc v.place χ = (l v).1
  ram : ∀ v : F.Prime, v.place.IsDeep F.G → Van χ v.place → ∃ τ : Loc F.G v.place, ↑τ ∈ v.place.I ∧ (l v).1 τ ≠ 0
  wit : ∃ v g, v.place ∈ E.P ∧ (l v).1 g = 0 ∧ F.σ (toK g) ≠ 0
  exists_conjugate_place_witness : ∃ v g, v.place ∈ E.ConjugatePlaces ∧ (l v).1 g = 0 ∧ F.σ (toK g) ≠ 0

theorem Fits.step (h : Fits χ l) (h𝒬 : 𝒬 ∈ fresh F) (hχ : χ ∈ S.homs (ZMod p)) (hb : b ∈ sel S l) (nb : ∀ t : ZMod p, b ≠ t • χ) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T, w ∉ S → w ∈ 𝒬) ∧ sel T l ⊂ sel S l := by
  obtain ⟨mb, cb⟩ := id hb
  have on (v) : rs _ ⟨χ, hχ⟩ ∈ ZMod p ∙ l v := by
    rcases h.mem v with e | e
    · rw [rs_eq_zero_iff_van.2 e]; exact zero_mem _
    · exact Submodule.subset_span (Subtype.ext e)
  have nb : (⟨b, mb⟩ : S.homs _) ∉ ZMod p ∙ (⟨χ, hχ⟩ : S.homs _) := fun e =>
    (Submodule.mem_span_singleton.1 e).elim fun t e => nb t (congrArg Subtype.val e.symm)
  obtain ⟨c, nc, oc⟩ := exists_dual l h.ne (fun v _ => (Submodule.span_singleton_le_iff_mem _ _).2 self_mem_cond (on v)) cb nb
  obtain ⟨g, ⟨g1, g2⟩, gb, gc⟩ : ∃ g, (F.ε g = 1 ∧ χ g = 0) ∧ b g ≠ 0 ∧ c.1 g ≠ 0 := by
    have z {v g} (e : (l v).1 g = 0) {x} (m : x ∈ ZMod p ∙ l v) : x.1 g = 0 := by
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 m; simp [e]
    obtain ⟨v, u, mv, e, σ⟩ := h.exists_conjugate_place_witness
    obtain ⟨g, g1, g2, g3⟩ := moves₂ h.ne_zero nb σ (z e (on v)) (z e ((cond_neg mv.2).le (cb v (S.mem_primes.2 (S.isLevel.2 mv.1)))))
    obtain ⟨v, u, mv, e, σ⟩ := h.wit
    obtain ⟨k, k1, k2, k3⟩ := moves₂ h.ne_zero nc σ (z e (on v)) (z e (mem_of_cond mv (oc ⟨v, S.mem_primes.2 (S.isLevel.2 (E.P_subset mv))⟩)))
    dsimp only at g2 k2
    exact exists_both mb c.2 (P := fun g => F.ε g = 1 ∧ χ g = 0) ⟨g1, g2⟩ ⟨k1, k2⟩ (by simp [hχ.1, g1, g2, k1, k2]) g3 k3
  obtain ⟨T, v, le, pr, t, n, H⟩ := exists_prime S h𝒬 g1
  obtain ⟨-, -, d, fr⟩ := H _ t n
  have old {u} (m : u ∈ S.primes) : u ∈ T.primes := pr ▸ Finset.mem_insert_of_mem m
  have van {a} (ha : a ∈ sel T l) : Van a v.place := by
    obtain ⟨ma, ca⟩ := ha
    have r := sum_form ⟨a, ma⟩ ⟨c.1, S.homs_mono le c.2⟩
    obtain ⟨s, e⟩ := Submodule.mem_span_singleton.1 ((cond_neg (notMem_P n)).le (ca v (T.mem_primes.2 t)))
    rw [pr, Finset.sum_insert (mt S.mem_primes.1 n), Finset.sum_eq_zero fun u m => by exact oc ⟨u, m⟩ _ (ca u (old m)), add_zero, ← e,
      LinearMap.map_smul₂, smul_eq_zero] at r
    rw [r.resolve_right fun r => gc ((fr _ c.2).1 (rs_eq_zero_iff_van.1 ?_)), zero_smul] at e
    · exact rs_eq_zero_iff_van.1 e.symm
    obtain ⟨s, e⟩ := Submodule.mem_span_singleton.1 (mem_of_tame (x := rs _ c) d.1.not_mem_pPlaces (h.ne v) r)
    obtain ⟨τ, i, ne⟩ := h.ram v d ((fr χ hχ).2 g2)
    have : s * (l v).1 τ = 0 := (congrFun (congrArg Subtype.val e) τ).trans ((S.mem_homs_zmod.1 c.2).2.2 _ n (toK τ) i)
    rw [← e, (mul_eq_zero.1 this).resolve_right ne, zero_smul]
  refine ⟨T, le, fun w t n => (H w t n).2.1, fun a ha => ?_, fun e => gb ((fr b mb).1 (van (e hb)))⟩
  refine ⟨mem_of_van ha.1 fun w t n => ⟨0, zero_mem _, ?_⟩, fun u m => ha.2 u (old m)⟩
  rw [sub_zero, ← van_place ha.1, (H w t n).1]; exact van ha

theorem Fits.exists_level (h : Fits χ l) (h𝒬 : 𝒬 ∈ fresh F) (hχ : χ ∈ S.homs (ZMod p)) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T, w ∉ S → w ∈ 𝒬) ∧ ∀ b ∈ sel T l, ∃ t : ZMod p, b = t • χ := by
  induction e : (sel S l).ncard using Nat.strong_induction_on generalizing S with | _ n ih
  by_cases! H : ∀ b ∈ sel S l, ∃ t : ZMod p, b = t • χ
  · exact ⟨S, le_rfl, fun _ a b => (b a).elim, H⟩
  obtain ⟨T, le, q, lt⟩ := H.elim fun b a => h.step h𝒬 hχ a.1 a.2
  have fin : (S.homs (ZMod p) : Set (F.G → ZMod p)).Finite := (inferInstance : Finite (S.homs (ZMod p)))
  obtain ⟨V, le', q', H⟩ := ih _ (e ▸ Set.ncard_lt_ncard lt (fin.subset fun _ a => a.1)) (S.homs_mono le hχ) rfl
  exact ⟨V, le.trans le', fun w v n => (em (w ∈ T)).elim (q w · n) (q' w v), H⟩

theorem exists_level_hom_bar_ne_zero (hS : S.Full) : HoldsAtLargerLevel S fun T _ => ∃ ψ ∈ T.homs ℤ_[p], bar ψ ≠ 0 ∧ ∀ w ∈ pPlaces p, Van (bar ψ) w := fun 𝒬 h𝒬 => by
  obtain ⟨w, m, d⟩ := exists_deep hS
  obtain ⟨T, le, q, H⟩ := exists_homs S h𝒬 (fun _ => True) fun _ _ g a b => ⟨g, a, b, trivial⟩
  obtain ⟨u, φ, -, u1, -⟩ := exists_unram F (F.prime w).place
  obtain ⟨ψ, hψ, e⟩ := H (Pi.single (F.prime w) u)
  refine ⟨T, le, fun w t n => (q w t n).1, ψ, hψ, fun z => ?_, fun v hv => (van_place (bar_mem hψ) v).1 fun g m => ?_⟩
  · have := congrFun z (toK φ)
    rw [bar, e _ (S.prime_mem_primes.2 m), Pi.single_eq_same, u1, map_one] at this
    exact one_ne_zero this
  · have ne : F.prime v ≠ F.prime w := fun e => by
      obtain ⟨g, hg, rfl⟩ := F.prime_eq_iff.1 e; exact (d.smul hg).1.not_mem_pPlaces hv
    have := e _ (S.prime_mem_primes.2 (S.isLevel.2 hv)) ⟨g, m, g.2⟩
    rw [Pi.single_eq_of_ne ne] at this
    exact (congrArg PadicInt.toZMod this).trans (map_zero _)

end LocalLines

theorem Lines.mono (h : Lines S ψ φ₀) (le : S ≤ T) (hs : ∀ w ∈ T, w ∉ S → Van (bar ψ) w → Van ψ w ∧ ¬ Van (bar φ₀) w) : Lines T ψ φ₀ := by
  refine ⟨S.homs_mono le h.hom, S.homs_mono le h.hom₀, h.moves, fun w t => (em (w ∈ S)).elim (h.split w) (hs w t), fun a m h1 h2 =>
    h.line a (LocalLines.mem_of_van m fun w t n => ?_) (fun w s => h1 w (le s)) fun w s => h2 w (le s)⟩
  by_cases v : Van (bar ψ) w
  · obtain ⟨c, e⟩ := (h1 w t v).2 (LocalLines.notMem_P n); exact ⟨_, Submodule.smul_mem _ c (LocalLines.bar_mem h.hom₀), e⟩
  · obtain ⟨c, e⟩ := (h2 w t v).2 (LocalLines.notMem_P n); exact ⟨_, Submodule.smul_mem _ c (LocalLines.bar_mem h.hom), e⟩

theorem LocalLines.exists_lines_at_larger_level (hψ : ψ ∈ S.homs ℤ_[p]) (h0 : bar ψ ≠ 0)
    (hP : ∃ w ∈ E.P, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) (hP' : ∃ w ∈ E.ConjugatePlaces, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) :
    HoldsAtLargerLevel S fun T _ => ∃ ψ' φ₀, bar ψ' = bar ψ ∧ Lines T ψ' φ₀ := fun 𝒬 h𝒬 => by
  classical
  have hχ := bar_mem hψ
  choose f τ f1 fI fσ using fun v : F.Prime => exists_line F v.place
  have r1 (v) : (red (f v)).1 (τ v) ≠ 0 := by simp [red, f1]
  obtain ⟨l, l1, l2⟩ : ∃ l : ∀ v : F.Prime, LocalContinuousHom F v.place (ZMod p), (∀ {v}, Van (bar ψ) v.place → l v = red (f v)) ∧
      ∀ {v}, ¬ Van (bar ψ) v.place → l v = rs _ ⟨_, hχ⟩ := ⟨fun v => if Van (bar ψ) v.place then _ else _, fun h => if_pos h, fun h => if_neg h⟩
  have wit {Z} (hZ : IsStable F.G Z) (sub : Z ⊆ pPlaces p) : (∃ w ∈ Z, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) →
      ∃ v g, v.place ∈ Z ∧ (l v).1 g = 0 ∧ F.σ (toK g) ≠ 0 := by
    rintro ⟨w, z, g, m, a, b⟩
    have z := F.mover_smul w ▸ hZ _ (F.mover_mem w) w z
    obtain ⟨u, m⟩ := exists_conj (F.prime_place (F.prime w)) m
    rw [← hom_conj S.σ_mem u] at a; rw [← hom_conj hχ u] at b
    by_cases v : Van (bar ψ) (F.prime w).place
    · obtain ⟨g, a, b⟩ := fσ _ (sub z) ⟨_, m, a⟩
      exact ⟨_, g, z, by simp [l1 v, red, b], a⟩
    · exact ⟨_, ⟨_, m, (u * g * u⁻¹).2⟩, z, by rw [l2 v]; exact b, a⟩
  have fit : Fits (bar ψ) l := by
    refine ⟨h0, fun v e => ?_, fun v => or_iff_not_imp_left.2 fun h => by rw [l2 h]; rfl, fun v d h => ⟨τ v, fI v d, l1 h ▸ r1 v⟩,
      wit (E.isPrimeSet_P F.le).1 E.P_subset hP, wit (E.isPrimeSet_conjugatePlaces F.le).1 E.Pbar_subset_pPlaces hP'⟩
    by_cases h : Van (bar ψ) v.place
    · exact r1 v (by rw [← l1 h, e]; rfl)
    · exact h (rs_eq_zero_iff_van.1 ((l2 h).symm.trans e))
  obtain ⟨u, u1, u2⟩ : ∃ g, F.ε g = 1 ∧ bar ψ g ≠ 0 := let ⟨_, _, _, _, a, b⟩ := hP; moves hχ h0 a b
  obtain ⟨T, le, q, line⟩ := fit.exists_level h𝒬 hχ
  have hχT := S.homs_mono le hχ
  obtain ⟨V, le', q', H⟩ := exists_homs T h𝒬 (bar ψ · ≠ 0) fun a m g g1 g2 =>
    exists_both m hχT (P := (F.ε · = 1)) g1 u1 (by simp [g1, u1]) g2 u2
  have inert {w} (v : w ∈ V) (n : w ∉ T) : ¬ Van (bar ψ) w := (q' w v n).2.2.elim fun g h => mt (h.2 _ hχT).1 h.1
  have (v : F.Prime) : ∃ d : LocalContinuousHom F v.place ℤ_[p], Van (bar ψ) v.place → ∀ g, ψ (toK g) = p * d.1 g := by
    by_cases h : Van (bar ψ) v.place
    swap; · exact ⟨0, (absurd · h)⟩
    refine (exists_div ⟨_, loc_mem_Lc hψ v.place⟩ (NeZero.ne (p : ℤ_[p])) fun g => ?_).imp fun d e _ => e
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact h (toK g) g.2.1
  choose d hd using this
  obtain ⟨η, hη, eη⟩ := H d
  obtain ⟨φ₀, hφ, eφ⟩ := H f
  have eφ (v m g) : bar φ₀ (toK g) = (red (f v)).1 g := congrArg PadicInt.toZMod (eφ v m g)
  have eb : bar (ψ - (p : ℤ_[p]) • η) = bar ψ := by ext; simp [bar]
  have hψ' := sub_mem (S.homs_mono (le.trans le') hψ) (Submodule.smul_mem _ (p : ℤ_[p]) hη)
  refine ⟨V, le.trans le', fun w v n => (em (w ∈ T)).elim (q w · n) (q' w v · |>.1), _, φ₀, eb, hψ', hφ, ?_, ?_, ?_⟩ <;> rw [eb]
  · exact ⟨u, u1, u2⟩
  · intro w v h
    have t := T.prime_mem_primes.2 (not_not.1 (inert v · h))
    rw [← van_place hψ', ← van_place (bar_mem hφ)]
    refine ⟨fun g m => ?_, fun e => r1 _ ((eφ _ t _).symm.trans (e _ (τ _).2.1))⟩
    have := hd _ ((van_place hχ w).2 h) ⟨g, m, g.2⟩
    rw [← eη _ t] at this
    exact sub_eq_zero.2 this
  intro a m h1 h2
  have ma : a ∈ T.homs _ := mem_of_van m fun w v n => ((h2 w v (inert v n)).2 (notMem_P n)).elim fun c e => ⟨_, Submodule.smul_mem _ c hχT, e⟩
  refine line a ⟨ma, fun v t => ?_⟩
  obtain ⟨b, e, on⟩ : ∃ b, loc v.place b = (l v).1 ∧ OnLine a b v.place := by
    by_cases h : Van (bar ψ) v.place
    · exact ⟨_, l1 h ▸ funext (eφ v t), h1 _ (le' (T.mem_primes.1 t)) h⟩
    · exact ⟨bar ψ, by rw [l2 h]; rfl, h2 _ (le' (T.mem_primes.1 t)) h⟩
  by_cases h : v.place ∈ E.P
  · rw [cond_pos h, mem_orth, form_eq_cup (a := a) (x := rs _ ⟨a, ma⟩) rfl e]; exact on.1 h
  rw [cond_neg h, Submodule.mem_span_singleton]
  refine (on.2 h).imp fun c z => Subtype.ext ?_
  rw [Submodule.coe_smul, ← e]
  exact funext fun g => (sub_eq_zero.1 (z (toK g) g.2.1)).symm

set_option linter.unusedVariables false in
theorem exists_level_lines (hS : S.Full) (hψ : ψ ∈ S.homs ℤ_[p]) (h0 : bar ψ ≠ 0)
    (hP : ∃ w ∈ E.P, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) (hP' : ∃ w ∈ E.ConjugatePlaces, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) :
    HoldsAtLargerLevel S fun T _ => ∃ ψ' φ₀, bar ψ' = bar ψ ∧ Lines T ψ' φ₀ := LocalLines.exists_lines_at_larger_level hψ h0 hP hP'

theorem LocalLines.bind {P Q : F.Lev → Prop} (h : HoldsAtLargerLevel S fun T _ => P T) (k : ∀ T, S.DeepLE T → P T → HoldsAtLargerLevel T fun V _ => Q V) : HoldsAtLargerLevel S fun T _ => Q T :=
  h.bind fresh_deep fun T l d => k T ⟨l, fun w t n => (d w t n).1⟩

theorem LocalLines.exists_level_full_lines (S : F.Lev) (hP : ∃ w ∈ E.P, F.IsWitness w) (hP' : ∃ w ∈ E.ConjugatePlaces, F.IsWitness w) :
    HoldsAtLargerLevel S fun T _ => T.Full ∧ ∃ ψ φ₀, Lines T ψ φ₀ := by
  refine bind (exists_level_above_L1 S le_rfl) fun T _ l1 => ?_
  have full : T.Full := ⟨hP, hP', l1⟩
  refine bind (exists_level_hom_bar_ne_zero full) fun V d ⟨ψ, hψ, h0, van⟩ => bind (exists_lines_at_larger_level hψ h0 ?_ ?_) fun W d' ⟨_, _, _, h⟩ =>
    .of_self ⟨full_mono full (d.trans d'), _, _, h⟩
  · obtain ⟨w, m, g, a, b⟩ := hP; exact ⟨w, m, g, a, b, van w (E.P_subset m) g a⟩
  · obtain ⟨w, m, g, a, b⟩ := hP'; exact ⟨w, m, g, a, b, van w m.1 g a⟩

theorem LocalLines.largerLevel_full_and_exists_lines {χ : F.G → ZMod p} (h : F.IsStep F' χ) (hχ : χ ∈ S.homs (ZMod p)) :
    HoldsAtLargerLevel S fun T _ => T.Full ∧ (T.above h.le).Full ∧ ∃ ψ φ₀, Lines T ψ φ₀ ∧ ∃ ψ' : F'.G → ℤ_[p], IsLayer ψ 1 ψ' := by
  have full {F : Fld E} {S : F.Lev} (f : F.F1) (l : S.L1) : S.Full :=
    ⟨E.P_nonempty.imp fun w m => ⟨m, f w (E.P_subset m)⟩, E.nonempty_Pbar.imp fun w m => ⟨m, f w m.1⟩, l⟩
  refine bind (exists_level_above_L1 S h.le) fun T d l' => bind (exists_level_above_L1 T le_rfl) fun V d' l => ?_
  have l : V.Full := full h.f1.1 l
  obtain ⟨ψ, hψ, rfl⟩ := exists_lift l (S.homs_mono (d.trans d').le hχ) fun w _ n => (h.ram w).elim (h.torsion w)
    fun u => eq_zero_of_tors hχ fun g i => (h.ker g).1 (u.resolve_left n ⟨i, g.2⟩)
  exact bind (exists_lines_at_larger_level hψ h.ne_zero (E.P_nonempty.imp fun w m => ⟨m, h.witness w (E.P_subset m)⟩) (E.nonempty_Pbar.imp fun w m => ⟨m, h.witness w m.1⟩))
    fun W e ⟨ψ', φ₀, eb, L⟩ => .of_self ⟨full_mono l e, full_mono (full h.f1.2 l') ⟨(d'.trans e).le, fun w t n => ((d'.trans e).deep w t n).mono h.le⟩,
      ψ', φ₀, L, exists_layer_of_step (eb ▸ h)⟩

end ArtinAllFields.BaseChange₃
