import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.StableLevel
open ArtinSoluble Fld BaseChange₃ BaseChange₃.LocalLines
open ArtinSoluble.Tate hiding cup
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {ψ : F.G → ℤ_[p]}
  {w : Place p} {a b χ : F.G → ZMod p} {𝒬 : Set (Place p)} {l : ∀ v : F.Prime, LocalContinuousHom F v.place (ZMod p)}

variable (F 𝒬) in
def AdmitsPrimeExtension : Prop := ∀ (S : F.Lev) {g : F.G}, F.ε g = 1 → ∃ T v, S ≤ T ∧ T.primes = insert v S.primes ∧ v.place ∈ T ∧ v.place ∉ S ∧
  ∀ w ∈ T, w ∉ S → F.prime w = v ∧ w ∈ 𝒬 ∧ w.IsDeep F.G ∧ ∀ a ∈ S.homs (ZMod p), Van a w ↔ a g = 0

variable (S) in
theorem prescribe (h𝒬 : AdmitsPrimeExtension F 𝒬) (X : F.G → Prop) (hX : ∀ a ∈ S.homs (ZMod p), ∀ g, F.ε g = 1 → a g ≠ 0 → ∃ g, F.ε g = 1 ∧ a g ≠ 0 ∧ X g) :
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
      obtain ⟨T', v, -, -, t, n, H⟩ := h𝒬 S e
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

theorem step (h : Fits χ l) (h𝒬 : AdmitsPrimeExtension F 𝒬) (hχ : χ ∈ S.homs (ZMod p)) (hb : b ∈ sel S l) (nb : ∀ t : ZMod p, b ≠ t • χ) :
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
  obtain ⟨T, v, le, pr, t, n, H⟩ := h𝒬 S g1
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

theorem shrink (h : Fits χ l) (h𝒬 : AdmitsPrimeExtension F 𝒬) (hχ : χ ∈ S.homs (ZMod p)) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T, w ∉ S → w ∈ 𝒬) ∧ ∀ b ∈ sel T l, ∃ t : ZMod p, b = t • χ := by
  induction e : (sel S l).ncard using Nat.strong_induction_on generalizing S with | _ n ih
  by_cases! H : ∀ b ∈ sel S l, ∃ t : ZMod p, b = t • χ
  · exact ⟨S, le_rfl, fun _ a b => (b a).elim, H⟩
  obtain ⟨T, le, q, lt⟩ := H.elim fun b a => step h h𝒬 hχ a.1 a.2
  have fin : (S.homs (ZMod p) : Set (F.G → ZMod p)).Finite := (inferInstance : Finite (S.homs (ZMod p)))
  obtain ⟨V, le', q', H⟩ := ih _ (e ▸ Set.ncard_lt_ncard lt (fin.subset fun _ a => a.1)) (S.homs_mono le hχ) rfl
  exact ⟨V, le.trans le', fun w v n => (em (w ∈ T)).elim (q w · n) (q' w v), H⟩

theorem unr_place {A : Type} [CommRing A] {η} (m : η ∈ T.homs A) (h : ∀ v : F.Prime, v.place ∉ S → ∀ g : F.G, ↑g ∈ v.place.I → η g = 0)
    (w) (n : w ∉ S) (g : F.G) (i : ↑g ∈ w.I) : η g = 0 := (hom_conj m ⟨_, F.mover_mem w⟩ g).symm.trans
  (h (F.prime w) (by rwa [← Lev.mem_primes, Lev.prime_mem_primes]) _ (by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 i))

variable (𝒬) in
def IsSupportedOnAllowedPlaces (S : F.Lev) : Prop := ∀ w ∈ S, w ∈ pPlaces p ∨ w ∈ 𝒬
theorem IsSupportedOnAllowedPlaces.add (h : IsSupportedOnAllowedPlaces 𝒬 S) (k : ∀ w ∈ T, w ∉ S → w ∈ 𝒬) : IsSupportedOnAllowedPlaces 𝒬 T := fun w t => (em (w ∈ S)).elim (h w) (.inr ∘ k w t)

variable {M : LimitField p} (hM : F.K ≤ M)
include hM

theorem IsSupportedOnAllowedPlaces.sat (h : IsSupportedOnAllowedPlaces 𝒬 S) (st : IsStable M 𝒬) : ∃ T, S ≤ T ∧ (IsStable M T.set ∧ IsSupportedOnAllowedPlaces 𝒬 T) ∧ ∀ w ∈ T, w ∈ primesOf M S.set := by
  have ps := isPrimeSet_primesOf M S.isLevel.finite
  have le : S.set ⊆ primesOf M S.set := fun w m => ⟨w, m, 1, one_mem _, one_smul ..⟩
  refine ⟨⟨_, ps.mono hM, S.isLevel.2.trans le⟩, le, ⟨ps.1, ?_⟩, fun _ => id⟩
  rintro _ ⟨w, m, g, k, rfl⟩
  exact (h w m).imp Place.smul_mem_pPlaces.2 (st g k w)

set_option maxHeartbeats 600000 in
theorem exists_lines (h𝒬 : AdmitsPrimeExtension F 𝒬) (st : IsStable M 𝒬) (hS : IsSupportedOnAllowedPlaces 𝒬 S) (inv : ∀ g ∈ M, ∀ w ∈ 𝒬, Van (bar ψ) (g • w) → Van (bar ψ) w)
    (hψ : ψ ∈ S.homs ℤ_[p]) (h0 : bar ψ ≠ 0)
    (hP : ∃ w ∈ E.P, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) (hP' : ∃ w ∈ E.ConjugatePlaces, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) :
    ∃ T, S ≤ T ∧ (IsStable M T.set ∧ IsSupportedOnAllowedPlaces 𝒬 T) ∧ ∃ ψ' φ₀, bar ψ' = bar ψ ∧ Lines T ψ' φ₀ := by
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
  obtain ⟨T₀, le₀, q, line⟩ := shrink fit h𝒬 hχ
  obtain ⟨T, le₁, sT, -⟩ := (hS.add q).sat hM st
  have le := le₀.trans le₁
  obtain ⟨f, τ, l, r1, l1, l2, line⟩ : ∃ (f : ∀ v : F.Prime, LocalContinuousHom F v.place ℤ_[p]) (τ : ∀ v : F.Prime, Loc F.G v.place) (l : ∀ v : F.Prime, LocalContinuousHom F v.place (ZMod p)),
      (∀ v, (red (f v)).1 (τ v) ≠ 0) ∧ (∀ {v}, Van (bar ψ) v.place → l v = red (f v)) ∧ (∀ {v}, ¬ Van (bar ψ) v.place → l v = rs _ ⟨_, hχ⟩) ∧
      ∀ b ∈ sel T l, ∃ t : ZMod p, b = t • bar ψ := by
    choose u φ _ u1 u0 using fun v : F.Prime => exists_unram F v.place
    refine ⟨fun v => if v ∈ T₀.primes then f v else u v, fun v => if v ∈ T₀.primes then τ v else φ v,
      fun v => if v ∈ T₀.primes then l v else if Van (bar ψ) v.place then red (u v) else l v, fun v => ?_, fun h => ?_, fun h => ?_,
      fun b ⟨m, c⟩ => line b ⟨?_, fun v k => ?_⟩⟩
    · dsimp only; split_ifs; exacts [r1 v, by simp [red, u1]]
    · dsimp only; split_ifs; exacts [l1 h, rfl]
    · simp only [if_neg h, ite_self, l2 h]
    · have k := T.mem_homs_zmod.1 m
      refine T₀.mem_homs_zmod.2 ⟨k.1, k.2.1, unr_place m fun v n g i => (em (v.place ∈ T)).elim (fun t => ?_) (k.2.2 _ · g i)⟩
      obtain ⟨s, e⟩ := Submodule.mem_span_singleton.1 ((cond_neg (notMem_P n)).le (c v (T.mem_primes.2 t)))
      refine (congrFun (congrArg Subtype.val e) ⟨g, v.place.I_le_D i, g.2⟩).symm.trans (mul_eq_zero_of_right s ?_)
      simp only [if_neg (mt T₀.mem_primes.1 n)]; split_ifs with h
      · exact (congrArg PadicInt.toZMod (u0 v _ i)).trans (map_zero _)
      · rw [l2 h]; exact (S.mem_homs_zmod.1 hχ).2.2 _ (fun k => n (le₀ k)) g i
    · have := c v (T.mem_primes.2 (le₁ (T₀.mem_primes.1 k)))
      simp only [if_pos k] at this; exact this
  have hχT := S.homs_mono le hχ
  obtain ⟨V₀, le₂, q', H⟩ := prescribe T h𝒬 (bar ψ · ≠ 0) fun a m g g1 g2 =>
    exists_both m hχT (P := (F.ε · = 1)) g1 u1 (by simp [g1, u1]) g2 u2
  obtain ⟨V, le₃, sV, cj⟩ := (sT.2.add fun w a b => (q' w a b).1).sat hM st
  have le' := le₂.trans le₃
  replace H (f) := (H f).imp fun _ => And.imp_left (V₀.homs_mono le₃ ·)
  have inert {w} (v : w ∈ V) (n : w ∉ T) : ¬ Van (bar ψ) w := by
    obtain ⟨w, v', x, m, rfl⟩ := cj w v
    obtain ⟨q, -, g, h⟩ := q' w v' (mt (sT.1 x m w) n)
    exact fun k => h.1 ((h.2 _ hχT).1 (inv x m w q k))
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
  refine ⟨V, le.trans le', sV, _, φ₀, eb, hψ', hφ, ?_, ?_, ?_⟩ <;> rw [eb]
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

theorem exists_cores (st : IsStable M T.set) (hψ : ψ ∈ T.homs ℤ_[p]) (wild : ∀ w ∈ pPlaces p, Van ψ w) (sp : ∀ x ∈ M, (x • w).D ≤ F.G)
    (van : ∀ x ∈ M, x ∉ F.G → Van ψ (x • w)) : ∃ η ∈ T.homs ℤ_[p], (∀ w ∈ pPlaces p, Van η w) ∧ (∀ g : F.G, ↑g ∈ w.D → η g = ψ g) ∧
      ∀ x ∈ M, ∀ g h : F.G, ↑h = x * g * x⁻¹ → η h = η g := by
  let H := F.G.subgroupOf M.toSubgroup
  have : DiscreteTopology (_ ⧸ H) := QuotientGroup.discreteTopology (F.K.isOpen.preimage continuous_subtype_val)
  let _ := H.fintypeQuotientOfFiniteIndex
  let ι : F.G →* M.toSubgroup := Subgroup.inclusion hM
  obtain ⟨c, hc⟩ : ∃ c : _ ⧸ H → M.toSubgroup → F.G, ∀ q g, (c q g).1 = (g • q).out.1⁻¹ * (g.1 * q.out.1) :=
    ⟨fun q g => ⟨_, (QuotientGroup.eq (s := H) (a := (g • q).out) (b := g • q.out)).1 (by rw [MulAction.Quotient.mk_smul_out, QuotientGroup.out_eq'])⟩, fun _ _ => rfl⟩
  let τ (g) := ∑ q, ψ (c q g)
  have add (g h) : τ (g * h) = τ g + τ h := by
    simp only [τ]
    rw [← (MulAction.bijective h).sum_comp fun q => ψ (c q g), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => (congrArg ψ (Subtype.ext (by simp [hc, mul_smul, mul_assoc]))).trans (hψ.1 _ _)
  have zero (g : F.G) (h : ∀ x ∈ M, ∀ (n : ℕ) (k : F.G), ↑k = x * g.1 ^ n * x⁻¹ → ψ k = 0) : τ (ι g) = 0 := by
    obtain ⟨n, pos, e⟩ := (isOfFinOrder_of_finite (MulAction.toPermHom _ (_ ⧸ H) (ι g))).exists_pow_eq_one
    rw [← map_pow] at e
    have e (q : _ ⧸ H) : ι g ^ n • q = q := DFunLike.congr_fun e q
    have : n • τ (ι g) = 0 := (map_pow (MonoidHom.mk' (fun g => Multiplicative.ofAdd (τ g)) add) _ n).symm.trans
      (Finset.sum_eq_zero (M := ℤ_[p]) fun q _ => h _ (M.inv_mem q.out.2) n _ (by rw [hc, e, inv_inv, mul_assoc]; rfl))
    simpa [pos.ne'] using this
  refine ⟨fun g => τ (ι g), T.mem_homs_padic.2 ⟨fun _ _ => by rw [map_mul, add], ?_, fun w n g i => zero g fun x m n' k e => ?_⟩,
    fun w n g i => zero g fun x m _ k e => wild (x • w) (by simpa) k (e ▸ Place.conj_mem_D_smul.2 (pow_mem i _)), fun g i => ?_, fun x m g h e => ?_⟩
  · refine continuous_finset_sum _ fun q _ => (T.mem_homs_padic.1 hψ).2.1.comp (continuous_induced_rng.2 ?_)
    simp only [Function.comp_def, hc]
    exact ((continuous_of_discreteTopology (f := fun q : _ ⧸ H => q.out.1⁻¹)).comp
      ((show Continuous ι from continuous_subtype_val.subtype_mk _).smul continuous_const)).mul (continuous_subtype_val.mul continuous_const)
  · exact (T.mem_homs_padic.1 hψ).2.2 (x • w) (fun h => n (inv_smul_smul x w ▸ st _ (M.inv_mem m) _ h)) k (e ▸ Place.conj_mem_I_smul.2 (pow_mem i _))
  · have mem (q : _ ⧸ H) : q.out.1⁻¹ * (g.1 * q.out.1) ∈ (q.out.1⁻¹ • w).D := by simpa [Place.mem_D_smul] using i
    have fix (q : _ ⧸ H) : ι g • q = q := by
      have := (QuotientGroup.eq (s := H) (a := q.out) (b := ι g • q.out)).2 (sp _ (M.inv_mem q.out.2) (mem q))
      rwa [MulAction.Quotient.mk_smul_out, QuotientGroup.out_eq', eq_comm] at this
    have one (q : _ ⧸ H) : q = QuotientGroup.mk 1 ↔ q.out.1⁻¹ ∈ F.G := by
      have := QuotientGroup.eq (s := H) (a := q.out) (b := 1)
      rwa [QuotientGroup.out_eq', mul_one] at this
    refine (Fintype.sum_eq_single _ fun q ne => van _ (M.inv_mem q.out.2) (mt (one q).2 ne) _ (by rw [hc, fix]; exact mem q)).trans ?_
    exact (congrArg ψ (Subtype.ext (by rw [hc, fix]; simp [mul_assoc, ι]))).trans (hom_conj hψ ⟨_, (one _).1 rfl⟩ g)
  · change τ (ι h) = _
    rw [show ι h = ⟨x, m⟩ * ι g * ⟨x, m⟩⁻¹ from Subtype.ext e, add, add_comm, ← add, inv_mul_cancel_left]

end ArtinAllFields.EF.RankInduction₂.StableLevel
