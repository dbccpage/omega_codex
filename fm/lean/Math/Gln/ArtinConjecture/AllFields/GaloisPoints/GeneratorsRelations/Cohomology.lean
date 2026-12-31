import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalRelationsReciprocity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalInvariant
noncomputable section
namespace ArtinAllFields.Gal.Pres
open ArtinSoluble ArtinSoluble.CA
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {X : Type} [AddCommGroup X] {B : Finset F.G}

structure IsCl (S : F.Lev) (u : F.G → X) : Prop where
  mul : ∀ g h, u (g * h) = u g + u h
  lc : IsLocallyConstant u
  unr : ∀ g ∈ inertiaOff F.G S.set, u g = 0

structure IsGens (S : F.Lev) (B : Finset F.G) : Prop where
  card : F.d + S.primes.card ≤ B.card
  surj : ∀ {X : Type} [AddCommGroup X] [Module (ZMod p) X] (m : F.G → X), ∃ u, IsCl S u ∧ ∀ g ∈ B, u g = m g
  inj : ∀ {X : Type} [AddCommGroup X] [Module (ZMod p) X] (u : F.G → X), IsCl S u → (∀ g ∈ B, u g = 0) → ∀ g, u g = 0

theorem lc_of_smoothOn {Z T : Type} [TopologicalSpace T] {H : Subgroup (𝔾 p)} {u : F.G → Z} (h : DiscreteCohomology.SmoothOn H u) (i : T → F.G)
    (c : Continuous i) (m : ∀ a, ↑(i a) ∈ H) : IsLocallyConstant fun a => u (i a) := by
  obtain ⟨U, hU⟩ := h
  refine (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨(fun b => (i a).1⁻¹ * (i b).1) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp,
    fun b hb => ?_⟩
  simpa using hU (i a) ((i a)⁻¹ * i b) (m a) (H.mul_mem (inv_mem (m a)) (m b)) hb

theorem toZMod_eps {g : 𝔾 p} (h : g ∈ F.G) : PadicInt.toZMod (eps p g : ℤ_[p]) = 1 := by
  obtain ⟨c, e⟩ := F.mu g h
  simpa [sub_eq_zero] using congrArg PadicInt.toZMod e

theorem exists_gens (S : F.Lev) : ∃ B, IsGens S B := by
  classical
  let ρ := Representation.trivial (ZMod p) F.G (ZMod p)
  have t1 (a : ZMod p) : p ^ 1 • a = 0 := by simp
  have fin : DiscreteCohomology.IsFin p ρ := ⟨inferInstance, fun _ => ⟨default, fun _ _ => rfl⟩, 1, t1⟩
  have du : Dual.IsDual ρ ρ AddMonoidHom.mul := by
    refine ⟨⟨⟨1, t1⟩, fun g x y => ?_⟩, fin, fin, inferInstance, fun x h => by simpa using h 1, fun x h => by simpa using h 1⟩
    rw [pmul_eq_of_cast t1 (k := 1), one_smul]; · rfl
    have : (eps p g : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]; exact F.mu g g.2
    simpa [sub_eq_zero] using this
  have mem (u) : u ∈ Dual.Z1S ρ S.set ↔ IsCl S u :=
    ⟨fun h => ⟨fun a b => h.1.2 a b trivial trivial, lc_of_smoothOn h.1.1 id continuous_id fun _ => trivial, fun g ⟨w, a, b⟩ => h.2 w a g b⟩,
      fun h => ⟨⟨Selmer.smoothOn_of h.lc _, fun a b _ _ => h.mul a b⟩, fun w a g b => h.unr g ⟨w, a, b⟩⟩⟩
  have fz : (Dual.Z1S ρ S.set : Set (F.G → ZMod p)).Finite := Dual.finite_Z1S fin S.isLevel.1
  obtain ⟨B, hB, min⟩ := exists_minimal_of_wellFoundedLT
    (fun B : Finset F.G => ∀ u : F.G → ZMod p, IsCl S u → (∀ g ∈ B, u g = 0) → ∀ g, u g = 0)
    ⟨fz.toFinset.image fun u => Classical.epsilon fun g => u g ≠ 0, fun u hu h g => by_contra fun ne =>
      Classical.epsilon_spec (p := fun g => u g ≠ 0) ⟨g, ne⟩ (h _ (Finset.mem_image.2 ⟨u, fz.mem_toFinset.2 ((mem u).2 hu), rfl⟩))⟩
  refine ⟨B, ?_, fun m => ?_, fun u hu h g => ?_⟩
  · have e := Dual.card_pairs (K := F.K) (E.complex.mono F.le) S.isLevel (isReps S) du (fun _ _ _ _ _ => rfl) ∅
    rw [Finset.sum_empty, pow_zero, mul_one, Nat.card_zmod, index_eq F, Nat.mul_div_cancel_left _ two_pos, Finset.compl_empty] at e
    rw [← Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt, pow_add]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (e.ge.trans ?_)
    · have : Finite (Dual.Pairs ρ S.set (fun v : S.primes => v.1.place) .univ) := (fz.prod Set.finite_univ).subset fun x h => ⟨h.1, trivial⟩
      refine le_trans ?_ (Nat.card_le_card_of_injective (α := ↥(Finset.univ : Finset S.primes) → ZMod p)
        (fun a => ⟨(0, a), zero_mem _, fun _ _ _ => (sub_self _).symm⟩) fun a b h => congrArg (·.1.2) h)
      simp
    · refine (Nat.card_le_card_of_injective (β := B → ZMod p) (fun a g => a.1.1 g) fun a b h => ?_).trans (by simp)
      exact Subtype.ext (Prod.ext (funext fun g => sub_eq_zero.1 (hB _ ((mem _).1 (sub_mem a.2.1 b.2.1))
        (fun g hg => sub_eq_zero.2 (congrFun h ⟨g, hg⟩)) g)) (Subsingleton.elim _ _))
  · have (b : B) : ∃ u : F.G → ZMod p, IsCl S u ∧ (∀ g ∈ B.erase b, u g = 0) ∧ u b ≠ 0 := by
      by_contra! c
      refine B.notMem_erase b.1 (min (fun u hu h => hB u hu fun g hg => ?_) (B.erase_subset b.1) b.2)
      by_cases e : g = b
      exacts [e ▸ c u hu h, h g (Finset.mem_erase.2 ⟨e, hg⟩)]
    choose u hu u0 u1 using this
    refine ⟨fun g => ∑ b, u b g • (u b b)⁻¹ • m b, ⟨fun g h => ?_, ?_, fun g h => ?_⟩, fun g h => ?_⟩
    · simp only [(hu _).mul, add_smul, Finset.sum_add_distrib]
    · exact ((IsLocallyConstant.iff_continuous _).2 (continuous_pi fun b => (hu b).lc.continuous)).comp
        fun x : B → ZMod p => ∑ b, x b • (u b b)⁻¹ • m b
    · simp [(hu _).unr g h]
    · refine (Fintype.sum_eq_single ⟨g, h⟩ fun b ne => ?_).trans (smul_inv_smul₀ (u1 ⟨g, h⟩) _)
      rw [u0 b g (Finset.mem_erase.2 ⟨fun e => ne (Subtype.ext e.symm), h⟩), zero_smul]
  · exact (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun l =>
      hB (l ∘ u) ⟨by simp [hu.mul], hu.lc.comp l, fun g h => by simp [hu.unr g h]⟩ (fun g hg => by simp [h g hg]) g

structure IsCoc (S : F.Lev) (c : F.G → F.G → X) : Prop where
  lc : IsLocallyConstant (Function.uncurry c)
  rel : ∀ g h l, c g h + c (g * h) l = c h l + c g (h * l)
  one : ∀ g, c g 1 = 0 ∧ c 1 g = 0
  unr : ∀ a b, ∀ j ∈ inertiaOff F.G S.set, c (a * j) b = c a b ∧ c a (b * j) = c a b

open LocalPair in
theorem IsCoc.local_invariants_only_obstruction [Module (ZMod p) X] {c : F.G → F.G → X} (hc : IsCoc S c) (hF : F.F1) (hS : S.L1) (hB : IsGens S B) :
    ∃ o : F.Prime → X, ∑ v ∈ S.primes, o v = 0 ∧
      (∀ v (U : AddSubgroup X) (w : Dec v → X), IsLocallyConstant w → (∀ g h : Dec v, c g h + w g + w h - w (g * h) ∈ U) → o v ∈ U) ∧
      ∀ U : AddSubgroup X, (∀ v ∈ S.primes, o v ∈ U) → ∀ m : F.G → X, ∃ u : F.G → X, IsLocallyConstant u ∧ u 1 = 0 ∧
        (∀ g ∈ inertiaOff F.G S.set, u g = 0) ∧ (∀ g ∈ B, u g = m g) ∧ ∀ g h, c g h + u g + u h - u (g * h) ∈ U := by
  classical
  have : IsCNL (ZMod p) := {}
  have hp : (p : ZMod p) ∈ nonunits (ZMod p) := by simp
  have e1 {g : 𝔾 p} (h : g ∈ F.G) : epsA (ZMod p) g = 1 := (epsA_eq_map_eps hp _ g).trans (toZMod_eps h)
  have two : IsTwo (ZMod p) c := ⟨hp, .of_isLocallyConstant hc.lc, fun a b d => by rw [e1 a.2, one_smul, ← hc.rel, add_comm]⟩
  have quo (U : AddSubgroup X) : ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module (ZMod p) Z) (q : X →ₗ[ZMod p] Z),
      Function.Surjective q ∧ ∀ x, x ∈ U ↔ q x = 0 :=
    ⟨_, _, _, (U.toZModSubmodule p).mkQ, Submodule.mkQ_surjective _, by simp⟩
  refine ⟨fun v => LocalPair.inv (ZMod p) fun a b => c (incl v.place a) (incl v.place b), ?_, fun v U w lc h => ?_, fun U h m => ?_⟩
  · rw [← Finset.sum_coe_sort]
    exact two.sum_inv (E.complex.mono F.le) S.isLevel (isReps S) hc.unr
  · obtain ⟨Z, _, _, q, -, hq⟩ := quo U
    let i : LG F.K v.place → Dec v := fun a => ⟨⟨a, a.2.2⟩, a.2.1⟩
    rw [hq, ← (two.res _).inv_map]
    refine inv_cobd hp (u := fun a => -q (w (i a)))
      (.of_isLocallyConstant ((lc.comp_continuous (f := i) (by fun_prop)).comp fun x => -q x)) fun a b => ?_
    have : q (c (incl _ a) (incl _ b) + w (i a) + w (i b) - w (i (a * b))) = 0 := (hq _).1 (h (i a) (i b))
    rw [e1 a.2.2, one_smul, ← sub_eq_zero, ← this]
    simp only [map_add, map_sub]; abel
  obtain ⟨Z, _, _, q, su, hq⟩ := quo U
  have k : Killed (ZMod p) Z := ⟨1, fun r h x => by
    rw [pow_one, IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h; rw [h, zero_smul]⟩
  obtain ⟨e, ce, e0, he⟩ := exists_cochain hF hS hp (fun g h => q (c g h)) (.of_isLocallyConstant (hc.lc.comp q))
    (fun g h l => by rw [← map_add, hc.rel, map_add])
    (fun g j hj => ⟨by rw [← one_mul j, (hc.unr g 1 j hj).2, (hc.one g).1, map_zero],
      by rw [← one_mul j, (hc.unr 1 g j hj).1, (hc.one g).2, map_zero]⟩)
    fun v hv => by
      have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage continuous_subtype_val).isCompact
      have t := (two.res v.place).map q
      have z := (hq _).1 (h v hv)
      rw [← (two.res _).inv_map, t.inv_disc k] at z
      obtain ⟨u, su, hu⟩ := (Dual.inv_eq_zero_iff (Dual.isTwist_twist _ _) (t.mem_Z2 k)).1 z
      refine ⟨fun g => -u g, (IsCont.of_isLocallyConstant (lc_of_smoothOn su (Subtype.val : Dec v → _) continuous_subtype_val (·.2))).neg,
        fun a b => ?_⟩
      have i (a : Dec v) : incl v.place (toLoc v.place a.1) = a.1 := by
        obtain ⟨x, e⟩ := exists_incl (w := v.place) (g := a.1) a.2
        rw [← e, toLoc_incl]
      have := hu a b a.2 b.2
      simp only [i] at this
      rw [k.twist hp, e1 a.1.2, one_smul] at this
      simp only [this, Subgroup.coe_mul]; abel
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 su)
  have hs (z) : q (s z) = z := LinearMap.congr_fun hs z
  obtain ⟨u, hu, uB⟩ := hB.surj fun g => m g - s (e g)
  have u1 : u 1 = 0 := by simpa using hu.mul 1 1
  have e1 : e 1 = 0 := by simpa [hc.one] using he 1 1
  refine ⟨fun g => s (e g) + u g, ((k.const ce).comp s).add hu.lc, by simp [u1, e1], fun g h => by simp [e0 g h, hu.unr g h],
    fun g h => by simp [uB g h], fun g h => ?_⟩
  simp only [hq, map_add, map_sub, hs, he, hu.mul]; abel

end ArtinAllFields.Gal.Pres
