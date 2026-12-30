import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Multiplicative PadicInt
variable {p : ℕ} [Fact p.Prime]
theorem nakayama_submodule_eq_top_of_dual_dvd {n : ℕ} (S : Submodule ℤ_[p] (Fin n → ℤ_[p])) (h : ∀ c : Fin n → ℤ_[p], (∀ s ∈ S, (p : ℤ_[p]) ∣ ∑ j, c j * s j) → ∀ j, (p : ℤ_[p]) ∣ c j) : S = ⊤ := by
  have d : ∀ z : ℤ_[p], (p : ℤ_[p]) ∣ z ↔ toZMod z = 0 := fun z => by rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_span_p, ← ker_toZMod]; rfl
  have : RingHomSurjective (toZMod (p := p)) := ⟨ZMod.ringHom_surjective _⟩
  let π : (Fin n → ℤ_[p]) →ₛₗ[toZMod] Fin n → ZMod p := ⟨⟨fun v j => toZMod (v j), fun _ _ => funext fun _ => map_add _ _ _⟩, fun c v => funext fun j => map_mul toZMod c (v j)⟩
  have t : S.map π = ⊤ := by_contra fun o => by
    obtain ⟨f, f0, l⟩ := (S.map π).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 o)
    choose c hc using fun i => this.1 (f fun j => if i = j then 1 else 0)
    have := h c fun s m => (d _).2 (by
      rw [← show f (π s) = 0 from l ⟨s, m, rfl⟩, f.pi_apply_eq_sum_univ, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hc, mul_comm]; rfl)
    exact f0 (LinearMap.ext fun v => by simp [f.pi_apply_eq_sum_univ v, ← hc, (d _).1 (this _)])
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal ℤ_[p]) Module.Finite.fg_top (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge fun v _ => ?_)
  obtain ⟨s, m, e⟩ := t.ge (trivial : π v ∈ _)
  choose w hw using fun j => (d (v j - s j)).2 (by rw [map_sub, sub_eq_zero]; exact (congrFun e j).symm)
  exact Submodule.mem_sup.2 ⟨s, m, (p : ℤ_[p]) • w, Submodule.smul_mem_smul (maximalIdeal_eq_span_p (p := p) ▸ Ideal.mem_span_singleton_self _) trivial, funext fun j => (eq_add_of_sub_eq' (hw j)).symm⟩
variable {P : Type} [Group P] [TopologicalSpace P]
def additiveClassHom {E : P → ℤ_[p]} (h : E ∈ HomClassModule p) : P →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun y => ofAdd (E y)) fun a b => congrArg ofAdd ((mem_homClassModule_iff.1 h).2 a b)
theorem exists_submodule_eq_image_closed_subgroup [CompactSpace P] {n : ℕ} {F : Fin n → P → ℤ_[p]} (h : ∀ j, F j ∈ HomClassModule p) (C : Subgroup P) (c : IsClosed (C : Set P)) : ∃ S : Submodule ℤ_[p] (Fin n → ℤ_[p]), ∀ s, s ∈ S ↔ ∃ d ∈ C, (F · d) = s := by
  have k : IsClosed ((fun d j => F j d) '' C) := (c.isCompact.image (continuous_pi fun j => (mem_homClassModule_iff.1 (h j)).1)).isClosed
  refine ⟨⟨⟨⟨(fun d j => F j d) '' C, ?_⟩, 1, C.one_mem, funext fun j => map_one (additiveClassHom (h j))⟩, ?_⟩, fun _ => Iff.rfl⟩
  · rintro _ _ ⟨a, u, rfl⟩ ⟨b, v, rfl⟩
    exact ⟨_, mul_mem u v, funext fun j => (mem_homClassModule_iff.1 (h j)).2 a b⟩
  rintro z _ ⟨a, u, rfl⟩
  refine denseRange_natCast.induction_on z (k.preimage (f := (· • fun j => F j a)) (by fun_prop)) fun i => ⟨_, pow_mem u i, funext fun j => ?_⟩
  exact (map_pow (additiveClassHom (h j)) a i).trans (nsmul_eq_mul i (F j a))
section
variable {N : Subgroup P} {m : ℕ} {y : Fin m → P} (fr : ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ α, ∃! t : P →* G, IsLocallyConstant t ∧ N ≤ t.ker ∧ t ∘ y = α)
include fr
theorem toZModPow_homClass_eq_zero_of_generators (k : ℕ) {E : P → ℤ_[p]} (h : E ∈ HomClassModule p) (a : ∀ d ∈ N, toZModPow k (E d) = 0) (b : E ∘ y = 0) (g : P) : toZModPow k (E g) = 0 :=
  DFunLike.congr_fun ((fr (Multiplicative (ZMod (p ^ k))) (.of_card (n := k) (by simp)) 1).unique (y₁ := (toZModPow k).toAddMonoidHom.toMultiplicative.comp (additiveClassHom h)) (y₂ := 1)
    ⟨(AbsoluteGenusZero.isLocallyConstant_toZModPow₅ k).comp_continuous (mem_homClassModule_iff.1 h).1, a, funext fun i => (congrArg (toZModPow k) (congrFun b i)).trans (map_zero _)⟩ ⟨.const _, fun _ _ => rfl, rfl⟩) g
theorem exists_homClass_comp_generators_eq (v : Fin m → ℤ_[p]) : ∃ E ∈ HomClassModule p, (∀ d ∈ N, E d = 0) ∧ E ∘ y = v := by
  choose t h un using fun k => fr (Multiplicative (ZMod (p ^ k))) (.of_card (n := k) (by simp)) fun i => ofAdd (toZModPow k (v i))
  obtain ⟨E, c, e⟩ := AbsoluteGenusZero.exists_continuous_padicInt_of_compatible (fun k g => (t k g).toAdd) (fun k => (h k).1) fun k g => by
    rw [← un k ((ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k))).toAddMonoidHom.toMultiplicative.comp (t (k + 1))) ⟨(h _).1.comp _, fun d o => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, (h _).2.1 o, map_one], funext fun i => by
      rw [Function.comp_apply, MonoidHom.comp_apply, show t _ _ = _ from congrFun (h _).2.2 i]
      exact cast_toZModPow _ _ k.le_succ _⟩]
    rfl
  exact ⟨E, mem_homClassModule_iff.2 ⟨c, fun a b => ext_of_toZModPow.1 fun k => by rw [map_add, e, e, e, map_mul, toAdd_mul]⟩, fun d o => ext_of_toZModPow.1 fun k => by rw [e, (h k).2.1 o, map_zero, toAdd_one],
    funext fun i => ext_of_toZModPow.1 fun k => (e k _).trans (congrFun (h k).2.2 i)⟩
omit [Fact p.Prime] in
theorem mem_of_generators_mem_of_open_normal_le [IsTopologicalGroup P] [CompactSpace P] [N.Normal] (K D : Subgroup P) [K.Normal] (o : IsOpen (K : Set P)) (k : ∀ g, ∃ e, g ^ p ^ e ∈ K) (a : K ≤ D) (b : N ≤ D) (c : ∀ i, y i ∈ D) (g : P) : g ∈ D := by
  have o' : IsOpen ((K ⊔ N : Subgroup P) : Set P) := Subgroup.isOpen_mono le_sup_left o
  have := Subgroup.quotient_finite_of_isOpen _ o'
  have := QuotientGroup.discreteTopology o'
  let π := QuotientGroup.mk' (K ⊔ N)
  have pg : IsPGroup p (P ⧸ (K ⊔ N)) := fun z => by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ z
    exact (k z).imp fun e u => by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left u)
  obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := fr (D.map π) (pg.to_subgroup _) fun i => ⟨_, y i, c i, rfl⟩
  have e := (fr _ pg (π ∘ y)).unique (y₁ := (D.map π).subtype.comp t) (y₂ := π) ⟨t1.comp Subtype.val, fun d u => congrArg Subtype.val (t2 u), funext fun i => congrArg Subtype.val (congrFun t3 i)⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, le_sup_right.trans (QuotientGroup.ker_mk' _).ge, rfl⟩
  exact (Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le (sup_le a b))).le (show π g ∈ D.map π from DFunLike.congr_fun e g ▸ (t g).2)
end
theorem q6_of (om : ClassesAndPairing) : Q6 := by
  classical
  rintro p _ P _ _ _ _ _ g a b p2 sf - N Λ₀ Λ ⟨nn, nc, -, m, y, fr⟩ kd le is
  have dv : ∀ z : ℤ_[p], toZModPow 1 z = 0 ↔ (p : ℤ_[p]) ∣ z := fun z => by rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton, pow_one]
  choose E e1 e2 e3 using fun i => exists_homClass_comp_generators_eq fr (Pi.single i (1 : ℤ_[p]))
  have eΛ : ∀ i, E i ∈ Λ := fun i => le ((kd _).2 ⟨e1 i, e2 i⟩)
  let L := Λ ⊓ LinearMap.ker (LinearMap.funLeft ℤ_[p] ℤ_[p] y)
  have : Module.Finite ℤ_[p] L := .of_injective (((LinearMap.funLeft ℤ_[p] ℤ_[p] a).prod (LinearMap.funLeft ℤ_[p] ℤ_[p] b)).comp L.subtype) fun u v h =>
    Subtype.ext (((om p P g a b p2 sf).1 _ _).unique ⟨is.1 u.2.1, congrArg Prod.fst h, congrArg Prod.snd h⟩ ⟨is.1 v.2.1, rfl, rfl⟩)
  have B := Module.finBasis ℤ_[p] L
  generalize Module.finrank ℤ_[p] L = n at B
  have hB := fun j => is.1 (B j).2.1
  obtain ⟨S, hS⟩ := exists_submodule_eq_image_closed_subgroup hB N nc
  obtain rfl := nakayama_submodule_eq_top_of_dual_dvd S fun c h => by
    let F : L := ∑ j, c j • B j
    choose G hG using fun g => (dv _).1 (toZModPow_homClass_eq_zero_of_generators fr 1 (is.1 F.2.1) (fun d o => (dv _).2 (by simpa [F] using h _ ((hS _).2 ⟨d, o, rfl⟩))) F.2.2 g)
    have u : F.1 = (p : ℤ_[p]) • G := funext hG
    have w : G ∈ L := ⟨(is.2 G).1 (u ▸ F.2.1), funext fun i => (mul_eq_zero.1 ((hG _).symm.trans (congrFun F.2.2 i))).resolve_left (NeZero.ne _)⟩
    intro j
    refine ⟨B.repr ⟨G, w⟩ j, ?_⟩
    rw [← congrFun (B.repr_sum_self c) j, show ∑ j, c j • B j = (p : ℤ_[p]) • (⟨G, w⟩ : L) from Subtype.ext u, map_smul]
    rfl
  choose x x1 x2 using fun j => (hS (Pi.single j 1)).1 trivial
  have sp : Submodule.span ℤ_[p] (Set.range (Sum.elim E fun j => (B j).1)) = Λ := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun F o => ?_
    · rintro _ ⟨i | j, rfl⟩
      exacts [eΛ i, (B j).2.1]
    have w : F - ∑ i, F (y i) • E i ∈ L := ⟨sub_mem o (sum_mem fun i _ => Λ.smul_mem _ (eΛ i)), funext fun j => by
      simp [LinearMap.funLeft_apply, show ∀ i, E i (y j) = _ from fun i => congrFun (e3 i) j, Pi.single_apply]⟩
    have := congrArg Subtype.val (B.sum_repr ⟨_, w⟩)
    rw [Submodule.coe_sum, eq_sub_iff_add_eq] at this
    exact this ▸ add_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr j, rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
  refine ⟨m, n, _, Sum.elim y x, _, rfl, sp, ?_, x1, e2, fun H _ _ pg => ⟨fr H pg, fun t t' c c' u u' e => ?_⟩⟩
  · rintro (i | i)
    · refine ⟨(congrFun (e3 i) i).trans (Pi.single_eq_same _ _), ?_⟩
      rintro (j | j) o
      exacts [(congrFun (e3 i) j).trans (Pi.single_eq_of_ne (fun h => o (congrArg _ h)) _), e2 i _ (x1 j)]
    · refine ⟨(congrFun (x2 i) i).trans (Pi.single_eq_same _ _), ?_⟩
      rintro (j | j) o
      exacts [congrFun (B i).2.2 j, (congrFun (x2 j) i).trans (Pi.single_eq_of_ne' (fun h => o (congrArg _ h)) _)]
  have o : IsOpen ((t.ker ⊓ t'.ker : Subgroup P) : Set P) := (c.isOpen_fiber 1).inter (c'.isOpen_fiber 1)
  have l : t.ker ⊓ t'.ker ≤ t.eqLocus t' := fun d h => h.1.trans h.2.symm
  refine MonoidHom.ext (mem_of_generators_mem_of_open_normal_le fr _ (t.eqLocus t') o (fun d => ?_) l (fun d h => ?_) fun i => congrFun e (.inl i))
  · obtain ⟨k, hk⟩ := pg.exists_card_eq
    exact ⟨k, by simp only [Subgroup.mem_inf, MonoidHom.mem_ker, map_pow, ← hk, pow_card_eq_one', and_self]⟩
  obtain ⟨T, hT⟩ := exists_submodule_eq_image_closed_subgroup hB (N ⊓ t.eqLocus t') (nc.inter (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono l o)))
  obtain ⟨d', h', q⟩ := (hT fun j => (B j).1 d).1 (by
    rw [pi_eq_sum_univ' fun j => (B j).1 d]
    exact sum_mem fun j _ => T.smul_mem _ ((hT _).2 ⟨x j, ⟨x1 j, congrFun e (.inr j)⟩, x2 j⟩))
  have r := N.mul_mem (N.inv_mem h'.1) h
  have z : d'⁻¹ * d ∈ {d ∈ N | ∀ F ∈ Λ, F d = 0} := ⟨r, fun F o => (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (d'⁻¹ * d)))).2 (by
    rintro _ ⟨i | j, rfl⟩
    · exact e2 i _ r
    show additiveClassHom (hB j) _ = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact congrFun q j) (sp.ge o)⟩
  exact mul_inv_cancel_left d' d ▸ (t.eqLocus t').mul_mem h'.2 (l ⟨u z, u' z⟩)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
