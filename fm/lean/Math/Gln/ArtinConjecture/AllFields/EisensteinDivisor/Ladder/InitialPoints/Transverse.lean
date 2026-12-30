import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Sds
open ArtinSoluble Iwasawa Fld.Lev BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {w : Place p} {ψ : F.G → ZMod p}

theorem class_conj (h : ψ ∈ S.homs (ZMod p)) (g x : F.G) : ψ (g * x * g⁻¹) = ψ x := by
  rw [h.1, add_comm, ← h.1, inv_mul_cancel_left]

theorem van_of_place (h : ψ ∈ S.homs (ZMod p)) (v : Van ψ (F.prime w).place) : Van ψ w := fun g hg =>
  (class_conj h ⟨_, F.mover_mem w⟩ g).symm.trans (v _ (by rw [← F.mover_smul]; exact Place.conj_mem_D_smul.2 hg))

theorem van_of_frob (h : ψ ∈ S.homs (ZMod p)) (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) (e : ψ φ = 0) : Van ψ w := fun g hg => by
  obtain ⟨m, c, u⟩ := S.mem_homs_zmod.1 h
  let f : F.G →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (ψ g)) m
  exact (Subgroup.mem_map_iff_mem F.G.subtype_injective).1 <| hφ.D_le (H := f.ker.map F.G.subtype)
    ((isClosed_eq c continuous_const).isCompact.image continuous_subtype_val).isClosed
    (fun x hx => ⟨⟨x, hx.2⟩, u w hw _ hx.1, rfl⟩) ⟨φ, e, rfl⟩ ⟨hg, g.2⟩

theorem zetaMul_add {η η'} (h : η ∈ S.homs ℤ_[p]) (h' : η' ∈ S.homs ℤ_[p]) : S.zetaMul (η + η') = S.zetaMul η + S.zetaMul η' :=
  (isFn_of_mem h).int_add _ (isFn_of_mem h')

theorem exists_van_and_forall_dzeta_add_notMem (hS : S.Full) {σ : Type} [Finite σ] (𝔭 : σ → Ideal S.Λ) (h𝔭 : ∀ s, S.IsLink (𝔭 s)) (B : F.Lev) :
    HoldsAtLargerLevel S fun T le => ∃ ξ ∈ T.homs (ZMod p), (∀ w ∈ S ⊔ B, Van ξ w) ∧ ∀ s, ∀ c ∈ S.homs (ZMod p), (∃ η ∈ S.homs ℤ_[p], bar η = c) →
      T.zetaDifferential (c + ξ) ∉ (𝔭 s).comap (down le) := by
  intro 𝒬 h𝒬
  have fld (s) : ∃ (Ω : Type) (_ : Field Ω) (x : S.Λ →+* Ω), 𝔭 s = RingHom.ker x :=
    have := (h𝔭 s).prime; ⟨(𝔭 s).ResidueField, inferInstance, _, (𝔭 s).ker_algebraMap_residueField.symm⟩
  choose Ω _ x hx using fld
  obtain rfl := funext hx
  have (s : σ) : CharP (Ω s) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (x s) p).symm.trans (h𝔭 s).p_mem)
  choose ω form using fun s => exists_form (hypU_of_full hS) (x s) (isSimple_of_isLink (h𝔭 s))
    (isJet_classes (S := S) (η := ![]) (fun i => i.elim0) linearIndependent_empty_type) fun i => by
      rw [Matrix.cons_val_fin_one, zetaMul, int_one, Pt.aug_taylor]; exact (h𝔭 s).zeta_mem
  have fr : ∀ᶠ w in fresh F, w ∈ 𝒬 ∧ w ∉ B ∧ ∀ s, ¬ S.Collides (RingHom.ker (x s)) w := by
    filter_upwards [h𝒬, fresh_avoid B.isLevel.finite, Filter.eventually_all.2 fun s => (isPlain_of_isZero hS (h𝔭 s).toIsZero).fresh] with w a b c
    exact ⟨a, by simpa using b 1, c⟩
  choose q q' η pair _ sub sub' using fun h : comm₂ S => exists_fresh_pair h.2 fr isOpen_univ ⟨1, map_one _, trivial⟩
  choose φ hφ using Place.exists_isFrob F.K
  let col (h) (v : B.primes) := bar (η h) ⟨_, (hφ v.1.place).mem⟩
  choose! lift ml bl using fun c (h : ∃ η ∈ S.homs ℤ_[p], bar η = c) => h
  obtain ⟨h, hh, av⟩ := exists_avoid (σ := σ × S.homs (ZMod p) × (B.primes → ZMod p)) (fun s => form s.1) (fun _ => .proj 0)
    (fun s e => one_ne_zero (LinearMap.congr_fun e 1)) fun s => ω s.1 (Function.invFun col s.2.2).1 0 - x s.1 (S.zetaMul (lift s.2.1.1))
  lift h to comm₂ S using hh
  obtain ⟨k, hk, av⟩ : ∃ k, col k = col h ∧ ∀ s, ∀ c ∈ S.homs (ZMod p), ω s h 0 ≠ ω s k 0 - x s (S.zetaMul (lift c)) :=
    ⟨_, Function.invFun_eq ⟨h, rfl⟩, fun s c m => av (s, ⟨c, m⟩, col h)⟩
  obtain ⟨T, l₁, l₂, new⟩ : ∃ T : F.Lev, (S.add (q h).w).add (q' h).w ≤ T ∧ (S.add (q k).w).add (q' k).w ≤ T ∧
      ∀ w ∈ T, w ∉ S → w ∈ 𝒬 ∧ w ∉ B ∧ ∀ s, ¬ S.Collides (RingHom.ker (x s)) w := by
    refine ⟨_, le_sup_left, le_sup_right, ?_⟩
    rintro w (((a | a) | a) | ((a | a) | a)) o
    exacts [(o a).elim, sub _ a, sub' _ a, (o a).elim, sub _ a, sub' _ a]
  have le : S ≤ T := (le_add _ _).trans ((le_add _ _).trans l₁)
  have m₂ := homs_mono _ l₂ (pair k).hom
  have m := sub_mem (homs_mono _ l₁ (pair h).hom) m₂
  have mb : bar (η h - η k) ∈ T.homs (ZMod p) := ⟨fun a b => by simp only [bar, m.1, map_add], fun g hg => by simp only [bar, m.2 g hg, map_zero]⟩
  refine ⟨T, le, fun w a b => (new w a b).1, _, mb, fun w hw => ?_, fun s c mc ex => ?_⟩
  · by_cases o : w ∈ S
    · exact fun g hg => by simp [bar, (pair _).van w o g hg]
    have b : w ∈ B := Or.resolve_left hw o
    exact van_of_place mb (van_of_frob mb (fun a => (new w (T.prime_mem_primes.1 (T.mem_primes.2 a)) o).2.1 b) (φ := ⟨_, (hφ _).mem⟩) (hφ _)
      ((map_sub PadicInt.toZMod _ _).trans (sub_eq_zero.2 (congrFun hk ⟨_, B.prime_mem_primes.2 b⟩).symm)))
  obtain ⟨M, old, pr⟩ := (form s).level T le fun w a b => (new w a b).2.2 s
  have m₀ := homs_mono _ le (ml c ex)
  have add {a b} (ha : a ∈ T.homs ℤ_[p]) (hb : b ∈ T.homs ℤ_[p]) (y : T.Λ →+* Ω s) : jet T y ![1] (a + b) = jet T y ![1] a + jet T y ![1] b :=
    funext fun i => by simp [jet, zetaMul_add ha hb]
  rw [show c + bar (η h - η k) = bar (lift c + (η h - η k)) from (congrArg (· + _) (bl c ex).symm).trans (funext fun _ => by simp only [bar, Pi.add_apply, map_add]),
    dzeta_bar_mem (by simp) (add_mem m₀ m)]
  intro z
  have e : jet T ((x s).comp (down le)) ![1] (lift c + (η h - η k) + η k) = jet T ((x s).comp (down le)) ![1] (η k) := by
    rw [add (add_mem m₀ m) m₂, add_eq_right]
    exact funext fun i => by simpa [jet] using z
  rw [add_assoc, add m₀ (add_mem m m₂), sub_add_cancel, old _ (ml c ex),
    pr _ _ _ _ (pair h) (l₁ (le_add _ _ (mem_add_self _ _))) (l₁ (mem_add_self _ _)),
    pr _ _ _ _ (pair k) (l₂ (le_add _ _ (mem_add_self _ _))) (l₂ (mem_add_self _ _)), ← map_add] at e
  exact av s c mc (eq_sub_of_add_eq' (by simpa [jet] using congrFun (M.injective e) 0))

end ArtinAllFields.EisensteinLadder.Sds
