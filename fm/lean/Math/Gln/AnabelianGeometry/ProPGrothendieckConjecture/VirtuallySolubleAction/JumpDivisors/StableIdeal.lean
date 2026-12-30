import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem h6_max (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Finite P] (g : IsPGroup p P) (F : Subgroup P) (n : F ≠ ⊤) : ∃ f : P →* Multiplicative (ZMod p), F ≤ f.ker ∧ f.ker ≠ ⊤ := by
  obtain ⟨M, c, l⟩ := (eq_top_or_exists_le_coatom F).resolve_left n
  have := g.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent c
  have : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.2 c.1
  obtain ⟨k, k0, e⟩ := (g.to_quotient M).nontrivial_iff_card.1 this
  obtain ⟨y, o⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p (e ▸ dvd_pow_self p k0.ne')
  have t : (Subgroup.zpowers y).comap (QuotientGroup.mk' M) = ⊤ := c.2 _ (lt_of_le_of_ne (fun x m => by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 m]; exact one_mem _) fun z => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      rw [(QuotientGroup.eq_one_iff x).2 (z.ge (Subgroup.mem_zpowers _)), orderOf_one] at o
      exact (Fact.out : p.Prime).ne_one o.symm)
  have q : Nat.card (P ⧸ M) = p := by
    rw [← o]
    refine (orderOf_eq_card_of_forall_mem_zpowers fun x => ?_).symm
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact t.ge (Subgroup.mem_top x)
  let i : (P ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq q (by simp)
  have k : (i.toMonoidHom.comp (QuotientGroup.mk' M)).ker = M := Subgroup.ext fun x => by simp
  exact ⟨_, k.symm ▸ l, k.symm ▸ c.1⟩
theorem exists_isOpen_layer_of_surfaceGroup {p g : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {a b : Fin g → Q} (hs : IsProPSurfaceGroup p a b) : ∃ U : Subgroup Q, IsOpen (U : Set Q) ∧ LiesInFrattiniSubgroup p U := by
  have : Finite {f : Q →* Multiplicative (ZMod p) // Continuous f} := .of_injective (fun f => (f.1 ∘ a, f.1 ∘ b)) fun f f' e => Subtype.ext
    ((hs.2.2 (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) _ _ (surface_relation_eq_one_of_comm _ _)).unique ⟨(IsLocallyConstant.iff_continuous _).2 f.2, congrArg Prod.fst e, congrArg Prod.snd e⟩
      ⟨(IsLocallyConstant.iff_continuous _).2 f'.2, rfl, rfl⟩)
  refine ⟨⨅ f : {f : Q →* Multiplicative (ZMod p) // Continuous f}, f.1.ker, ?_, fun f c => iInf_le_of_le ⟨f, c⟩ le_rfl⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {1}).preimage f.2
theorem h6_fr {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (hQ : ProP p Q) {U H : Subgroup Q} (ph : LiesInFrattiniSubgroup p U) (o : IsOpen (H : Set Q)) (e : U ⊔ H = ⊤) : H = ⊤ := by
  obtain ⟨o, f, g⟩ := normalCore_open_finite_isPGroup hQ o
  have := QuotientGroup.discreteTopology o
  by_contra n
  obtain ⟨t, a, b⟩ := h6_max p _ g (H.map (QuotientGroup.mk' _)) fun z => n (by rw [← Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le H.normalCore_le), z, Subgroup.comap_top])
  refine b (eq_top_iff.2 fun y _ => QuotientGroup.induction_on y fun y => ?_)
  exact (e.ge.trans (sup_le (ph (t.comp (QuotientGroup.mk' _)) ((continuous_of_discreteTopology (f := t)).comp QuotientGroup.continuous_mk)) (Subgroup.map_le_iff_le_comap.1 a))) (Subgroup.mem_top y)
theorem sat_inf_sup_and_double_dual_env : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∃ r, ∀ U : Subgroup Q, IsOpen (U : Set Q) → IsDomain (Br p U) ∧ (∀ ψ : Pt p U, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)) ∧ (∃ ψ : Pt p U, IsGenericPointOf Set.univ ψ) ∧
    HoldsOffThinSet (fun ψ : Pt p U => ψ ≠ 1 ∧ finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = r * U.index + 1 ∧ sat TwistedCoboundaries ψ = TwistedCoboundaries ψ) ∧ (∀ ψ : Pt p U, Continuous ψ → ψ ≠ 1 → sat ContinuousTwistedCocycles ψ = ContinuousTwistedCocycles ψ) ∧ (∀ ζ ∈ FiniteOrderCharacters₂ p U, ∀ R, HoldsOffThinSet R → HoldsOffThinSet fun ψ => R (ψ * ζ)) ∧
    ∀ M M' : Fa p U, sat M = M → sat M' = M' → (∀ ψ, IsGenericPointOf Set.univ ψ → M ψ ≤ M' ψ → M ≤ M') ∧ HoldsOffThinSet (fun ψ => sat (M ⊓ M') ψ = M ψ ⊓ M' ψ ∧ sat (M ⊔ M') ψ = M ψ ⊔ M' ψ ∧ ∀ χ, χ * ψ = 1 → pp M ψ = pq ψ (M χ)) ∧ pp (pp M) = M := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5
  refine ⟨2 * (g - 1), fun U o => ?_⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U o
  have fv := fv_holds₂ (ub_of_uv h2 u)
  obtain ⟨-, ⟨_, -⟩, k1, -, -, k2⟩ := boundedRingNoetherianFactorial_holds p U fv
  have ks := fun M => saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G₀ h1 h2 h3 h4 h5 U (uc p U) M o fun _ _ => rfl
  have := fv.1
  refine ⟨‹_›, fv.2.2.2.elim fun _ ⟨x, _, d⟩ => i1_fd x d.2.2, (k1 ⊥ Ideal.isPrime_bot).elim fun Ψ e => ⟨Ψ.1, Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 e)⟩,
    Th_and_of_isDomain (th_ne u.2.1) (Th_and_of_isDomain (th_rk h1 h2 h3 u) ((ks TwistedCoboundaries fun _ _ => le_rfl).2.2.1 ⊥ bot_le fun Ψ => (sup_eq_left.2 (span_le.2 ?_)).symm)), fun ψ c n => ?_, fun ζ z R ⟨φ, f, ⟨ψ, _, c, n⟩, w⟩ => ?_,
    fun M M' r => (ks M fun χ _ => r ▸ le_sup_left).2.2.2 M' r⟩
  · rintro _ ⟨s, rfl, rfl⟩
    exact zero_mem (TwistedCoboundaries Ψ.1)
  · rw [sat_eq_vs_sc (fun χ d => span_le.2 (by rintro _ rfl; exact character_sub_one_mem_Zc d)) ⟨ψ, c⟩, sc_le_zs.antisymm fun s m => mem_sc_iff.2 ⟨m, Th_of_forall_continuous fun χ _ d => mem_zs_uc_iff.1 m ⟨χ, d⟩⟩]
    exact (((sectionsFoxVectorsFibres_holds p Q g a b G₀ h1 h2 h3 h4 h5 U h x χ U u fv (uc p U) ⟨id, 1, continuous_id, .const 1, fun _ _ => (mul_one _).symm⟩).2.2 ⟨ψ, c⟩ ψ rfl).2.1 n).1.symm
  · have z' : IsLocallyConstant ζ := z
    refine ⟨_, k2 U id (· * ζ) ζ z continuous_id (fun _ _ => rfl) φ f, ⟨ψ * invCharacter ζ, trivial, c.mul (continuous_invCharacter z'.continuous), ?_⟩, fun χ _ k o => w _ trivial (k.mul z'.continuous) o⟩
    rwa [Function.comp_apply, mul_assoc, invCharacter_mul_self, mul_one]
theorem h6_stab (yi : StableFamilyInclusion) (il : SplittingsLinearSymmetric) (i1 : I1) : ForAllLayersUnderHypothesis fun p _ _ _ _ G U₀ => ∀ U ≤ U₀, IsOpenCharacteristicSubgroup U → ∀ W, LiesInFrattiniSubgroup p W → ∀ J : Fa p U, IsIdealFamily G J → ¬ HoldsOffThinSet (fun ψ => J ψ = TwistedCoboundaries ψ) → ¬ HoldsOffThinSet (fun ψ => J ψ = ContinuousTwistedCocycles ψ) →
    ∃ I : Fa p U, IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries ∧ I ≠ sat ContinuousTwistedCocycles ∧ ∀ k : U →* U, ⇑k ∈ rs (W.map MulAut.conj) U → ∀ ψ : Pt p U, Continuous ψ → ∀ c ∈ I ψ, c ∘ k ∈ I (ψ.comp k) := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 h10 U le cr W ph J j j1 j2
  have op := cr.1
  obtain ⟨rz, rb, il⟩ := il p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 h10 U le op
  replace yi := yi p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  obtain ⟨lt, fin⟩ := i1 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 h10 U le op
  have nm := fun O c d => (((deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 O h8 c O le_rfl c.1).2 O le_rfl c).2.1 d).1
  obtain ⟨_, fd, ⟨ψ, gp⟩, t1, t2, -, ks⟩ := (sat_inf_sup_and_double_dual_env p Q g a b G₀ h1 h2 h3 h4 h5).choose_spec U op
  generalize κ.range = G at *
  have bl : ∀ {M : Fa p U}, IsRationalStableFamily G M → TwistedCoboundaries ≤ M := fun r χ => r.1 ▸ le_sup_left
  replace ks := fun M M' (r : IsRationalStableFamily G M) (r' : IsRationalStableFamily G M') => ks M M' r.1 r'.1
  have zl : ∀ {M : Fa p U}, IsRationalStableFamily G M → sat TwistedCoboundaries ≤ M ∧ M ≤ sat ContinuousTwistedCocycles := fun r => ⟨(i1_sat fun χ _ _ o => bl r χ o).trans r.1.le, r.1.ge.trans (i1_sat fun _ _ o _ => o)⟩
  have sw : ∀ {A C D}, IsRationalStableFamily G A → IsRationalStableFamily G C → IsRationalStableFamily G D → SplitsOffThinSet G A TwistedCoboundaries C D → SplitsOffThinSet G C TwistedCoboundaries A D ∧ SplitsOffThinSet G A TwistedCoboundaries (pp D) (pp C) := fun a c d s => ((il _ _ _ _ _ a c d c d).2.2.2.2.2 s).imp_right And.left
  have mo : ∀ {A C D C' D'}, IsRationalStableFamily G A → IsRationalStableFamily G C → IsRationalStableFamily G D → IsRationalStableFamily G C' → IsRationalStableFamily G D' → SplitsOffThinSet G A TwistedCoboundaries C D → C' ≤ C → D ≤ D' → SplitsOffThinSet G A TwistedCoboundaries C' D' := fun a c d c' d' s => ((il _ _ _ _ _ a c d c' d').2.2.2.2.2 s).2.2.1
  have rp : ∀ {C}, IsRationalStableFamily G C → IsRationalStableFamily G (pp C) := fun c => (il _ _ _ _ _ c c c c c).1
  have iz : ∀ {C D}, IsRationalStableFamily G C → IsRationalStableFamily G D → (SplitsOffThinSet G ContinuousTwistedCocycles TwistedCoboundaries C D ↔ SplitsOffThinSet G (sat ContinuousTwistedCocycles) TwistedCoboundaries C D) := fun c d => (il _ _ _ _ _ c c d c d).2.2.2.2.1
  have ia : ∀ {A I}, IsRationalStableFamily G A → IsIdealFamily G I → SplitsOffThinSet G A TwistedCoboundaries I I := fun a i => (sw i.1 a i.1 (mo i.1 rz i.1 a i.1 (sw rz i.1 i.1 ((iz i.1 i.1).1 i.2)).1 (zl a).2 le_rfl)).1
  have key : ∀ {M N S : Fa p U}, Minimal (fun I => IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries) M → IsIdealFamily G N → IsIdealFamily G S → ¬ M ≤ S → M ≤ sat (N ⊔ S) → M ≤ N := fun {M N S} m n s ns l => by
    have m1 := m.1.1
    have A := rp n.1
    have e : sat (S ⊓ M) = sat TwistedCoboundaries := by_contra fun o => ns ((m.2 ⟨(lt _ _ s m1).2.2, o⟩ ((i1_sat (M := S ⊓ M) fun _ _ _ c => c.2).trans m1.1.1.le)).trans ((i1_sat (M := S ⊓ M) fun _ _ _ c => c.1).trans s.1.1.le))
    have s1 : SplitsOffThinSet G (pp N) TwistedCoboundaries N S := mo A n.1 (rp rz) n.1 s.1 (sw n.1 A (rp rz) (sw n.1 rz n.1 (sw rz n.1 n.1 ((iz n.1 n.1).1 n.2)).1).2).1 le_rfl ((annihilatorFamily_anti (zl (rp s.1)).2).trans (ks _ _ s.1 s.1).2.2.le)
    have s2 := (((il _ _ _ _ _ A n.1 s.1 s.1 s.1).2.2.2.2.2 s1).2.2.2 (ia A s)).1
    rw [sup_idem, s.1.1] at s2
    have s3 := (((il _ _ _ _ _ A m1.1 s.1 m1.1 m1.1).2.2.2.2.2 (mo A (lt _ _ n s).2.1.1 s.1 m1.1 s.1 s2 l le_rfl)).2.2.2 (ia A m1)).2
    rw [inf_idem, m1.1.1, e] at s3
    have s4 := (sw m1.1 A rb (sw A m1.1 rb s3).1).2
    rw [(ks _ _ n.1 n.1).2.2] at s4
    exact yi M N m1.1 n.1 (il _ _ _ _ _ m1.1 m1.1 m1.1 m1.1 m1.1).2.2.2.1 ((iz m1.1 n.1).2 (sw m1.1 rz n.1 (mo m1.1 (rp rb) n.1 rz n.1 s4 ((ks _ _ rz rz).2.2.ge.trans (annihilatorFamily_anti (zl (rp rz)).1)) le_rfl)).1)
  have sz : ∀ {S : Fa p U}, IsRationalStableFamily G S → ∀ χ : Pt p U, Continuous χ → S χ ≤ ContinuousTwistedCocycles χ := fun ⟨_, O, d, c, h⟩ χ k => (h O le_rfl d le_rfl c χ k).2.1
  obtain ⟨I, i, m⟩ := (measure fun I : Fa p U => finrank ℂ_[p] (I ψ)).wf.has_min {I | (IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries) ∧ I ≤ J} ⟨J, ⟨j, fun e => j1 (e ▸ holdsOffThinSubset_mono t1 fun _ _ _ o => o.2.2)⟩, le_rfl⟩
  have := fd ψ
  have := finiteDimensional_of_le (sz i.1.1.1 ψ gp.2.1)
  have mi : Minimal (fun I => IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries) I := ⟨i.1, fun I' i' l => (ks _ _ i.1.1.1 i'.1.1).1 ψ gp (eq_of_le_of_finrank_le (l ψ) (not_lt.1 (m I' ⟨i', l.trans i.2⟩))).ge⟩
  have : U.Normal := ⟨fun u hu g => cr.2 (MulAut.conj g) (show Continuous fun v => g * v * g⁻¹ by fun_prop) u hu⟩
  let e : Q → U →* U := fun q => (MulAut.conjNormal q).toMonoidHom
  have ea : ∀ q y, (e q y : Q) = MulAut.conj q y := fun q y => MulAut.conjNormal_apply q y
  have ei : ∀ q, ∃ k', h6I (e q) k' := fun q => h6_inv (U := ⊤) op ⟨_, ⟨q, trivial, rfl⟩, ea q⟩
  have em : ∀ q r, e (q * r) = (e q).comp (e r) := fun q r => congrArg MulEquiv.toMonoidHom (map_mul MulAut.conjNormal q r)
  have e1 : e 1 = .id U := congrArg MulEquiv.toMonoidHom (map_one MulAut.conjNormal)
  have inn : ∀ q ∈ U, I ≤ transportFamily (e q) I := fun q n => by
    obtain ⟨k', o⟩ := ei q
    refine i.1.1.1.1.ge.trans ((h6_sat o fun χ d c m => ?_).trans_eq (congrArg _ i.1.1.1.1))
    have u : ∀ y, e q y = ⟨q, n⟩ * y * ⟨q, n⟩⁻¹ := fun y => Subtype.ext (ea q y)
    have v : ∀ y, χ (⟨q, n⟩ * y * ⟨q, n⟩⁻¹) = χ y := fun y => by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
    have z := (mem_Zc_iff_continuous_cocycle.1 (sz i.1.1.1 χ d m)).2
    rw [show χ.comp (e q) = χ from MonoidHom.ext fun y => (congrArg χ (u y)).trans (v y)]
    convert sub_mem (smul_mem _ (χ ⟨q, n⟩) m) (smul_mem _ (c ⟨q, n⟩) (bl i.1.1.1 χ (subset_span rfl))) using 1
    funext y
    have := v y
    rw [map_mul] at this
    simp only [Function.comp_apply, u, z, twistedCocycle_inv z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -c ⟨q, n⟩ * this
  obtain ⟨S, s1, s2, s3, s4⟩ := h6_lat (α := Fa p U) (T := fun q => transportFamily (e q)) (P := IsIdealFamily G) (z := sat ContinuousTwistedCocycles) (U := W) (fun x => by rw [e1]; rfl) (fun q r x => by rw [em]; rfl) (fun q x y (l : ∀ χ, x χ ≤ y χ) χ c o => l _ o)
    (fun q x => (ei q).elim fun _ o => h6_id o (h8 ⟨q, rfl⟩) (ea q) nm) (fun q => (ei q).elim fun _ => transportFamily_saturation_coboundaries) (fun x o => zl o.1)
    (fun x y u v => ⟨_, (lt x y u v).2.1, fun w o => ⟨fun l => ⟨(u.1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_left)).trans l, (v.1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_right)).trans l⟩,
      fun l => (i1_sat fun χ _ _ o => sup_le l.1 l.2 χ o).trans o.1.1.le⟩, fun m o => key o u v⟩) fin mi
    (fun o => j2 (holdsOffThinSubset_mono t1 fun χ _ c n => by rw [(zl j.1).2.antisymm (o ▸ i.2), t2 χ c n.1]))
    fun H h => h6_fr h2 ph (Subgroup.isOpen_mono (fun q n => (h q).2 (le_antisymm (fun χ c o => by
      have : c ∈ transportFamily ((e q).comp (e q⁻¹)) I χ := inn _ (inv_mem n) _ o
      rwa [← em, mul_inv_cancel, e1] at this) (inn q n))) op)
  refine ⟨S, s1, s2, s3, ?_⟩
  rintro k ⟨_, ⟨q, n, rfl⟩, u⟩ χ - c o
  rw [show k = e q from MonoidHom.ext fun y => Subtype.ext ((u y).trans (ea q y).symm)]
  exact s4 q n χ o
end ProPGrothendieck.VirtuallySolubleAction
