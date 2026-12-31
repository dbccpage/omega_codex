import Gln.GaussianModel.ArthurParameters.BaseChange.AdelicLevels
import Gln.GaussianModel.ArthurParameters.BaseChange.ThinCharacters
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place arch)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v : Place E} {w : Place F} {χ : ι → ℂˣ}
open Arithmetic
open scoped InnerProductSpace CompactlySupported

namespace Converges
variable {G} {ℓ : Tame v} {π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H} {T A B : H →L[ℂ] H}

theorem hasTrace (h : Converges G ℓ π χ T A B) (iso : Isolated G ℓ π χ T) : ∃ d : ℕ, HasTrace T B d ∧ (d = 0 → eigenvectors G ℓ π χ T = ⊥) := by
  have := iso.finite
  let b := stdOrthonormalBasis ℂ (core G ℓ π χ T)
  let P : End ℂ (core G ℓ π χ T) := B.1.restrict fun x _ => h.mem x
  have idem : IsIdempotentElem P := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun h.idem x.1)
  refine ⟨_, ⟨_, (B <| b ·), (b ·), fun _ => iso.fix (h.mem _), fun i => iso.fix (b i).2, fun x => ?_,
    (P.trace_eq_sum_inner b).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ idem).trace⟩, fun e => (Submodule.eq_bot_iff _).2 fun x m =>
    (h.fix x m).symm.trans (congrArg (fun P : End ℂ (core G ℓ π χ T) => (P ⟨x, le_core m⟩).1) (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 e)))⟩
  have := h.kill _ (Submodule.sub_starProjection_mem_orthogonal x)
  rw [map_sub, sub_eq_zero, b.starProjection_eq_sum_rankOne] at this
  simpa using this

theorem rapid {k P} (h : Converges G ℓ π χ T (T ^ k * evalAt (shift G ℓ π) P) B) (iso : Isolated G ℓ π χ T) (m : P ∈ polys (contracting C)) :
    Rapid fun N => ‖evalAt (shift G ℓ π) (P ^ N * P) * T ^ (k * (N + 1)) - B‖ := fun d => (h.decay d).congr fun N => by
  have c : Commute (T ^ k) (evalAt (shift G ℓ π) P) := (commute_evalAt m fun _ _ => (iso.commute _).smul_right _).pow_left k
  dsimp only
  rw [c.eq, c.symm.mul_pow, pow_mul, (multiplies_shift G ℓ π).pow_mul m m, ← pow_succ]

theorem eq_rankOne (h : Converges G ℓ π χ T A B) {u} (e : eigenvectors G ℓ π χ T = ℂ ∙ u) (fix : ∀ g, π g u = u) (x) : B x = (ℂ ∙ u).starProjection x := by
  have : core G ℓ π χ T = ℂ ∙ u := le_antisymm (sInf_le ⟨e.le, fun g x m => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
    simpa [coset_apply, proj_eq_self.2 fun g _ => fix g, fix] using m⟩) (e ▸ le_core)
  rw [← h.fix _ (e.ge ((ℂ ∙ u).starProjection_apply_mem x)), ← sub_eq_zero, ← map_sub]
  exact h.kill _ (by rw [this]; exact Submodule.sub_starProjection_mem_orthogonal x)

end Converges

variable {G} in
theorem HasPolynomialSublevelCover.proper {f : G.Space E → ℝ} (h : HasPolynomialSublevelCover G f) : Proper f := fun r => by
  obtain ⟨Z, c, d, k, h⟩ := h
  choose s card cover using fun N : ℕ => h (max r 1 * (N + 1)) (one_le_mul_of_one_le_of_one_le (by simp) (by simp))
  exact ⟨_, ⟨Z, c * max r 1 ^ d, d, k, fun N => ⟨s N, by rw [mul_assoc, ← mul_pow]; exact card N, rfl⟩⟩,
    fun N x le => let ⟨y, m, h⟩ := cover N x (le.trans (by gcongr; simp)); Set.mem_biUnion m h⟩

theorem regular_const {Γ X : Type} [Group Γ] [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X] (μ : Measure X) [SMulInvariantMeasure Γ X μ]
    [IsFiniteMeasure μ] (c g) : regular Γ μ g (Lp.const 2 μ c) = Lp.const 2 μ c := rfl

variable [Algebra E F]

variable (E F) in
@[reducible] def principal : Orbit (extend G E F) (G.rational F) where
  Λ := G.rational E
  μ := G.measure E
  emb := Quotient.map' (extend G E F) fun a b h => by rw [QuotientGroup.leftRel_apply] at h ⊢; rwa [← map_inv, ← map_mul, extend_mem_rational]
  emb_smul g := QuotientGroup.forall_mk.2 fun x => congrArg QuotientGroup.mk (map_mul (extend G E F) g x)

namespace Convenient
variable (c : Convenient v w)

def tame : Tame v where
  S := (Tame.whole w).S.map c.norm
  unit := by rintro _ ⟨s, m, rfl⟩; rw [c.val_norm, Tame.mem_whole.1 m, one_pow]
  ϖ := c.norm (disc w).τ
  d := w.asIdeal.inertiaDeg (𝓞 E)
  pos := w.asIdeal.inertiaDeg_pos _
  val := by rw [c.val_norm, disc_τ, ← WithZero.exp_nsmul]; simp

theorem absNorm_pow : (v.asIdeal.absNorm : ℂ) ^ c.tame.d = w.asIdeal.absNorm ^ (Tame.whole w).d :=
  have := c.liesOver
  mod_cast (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).trans (pow_one _).symm

end Convenient

variable {G} in
theorem SameFlat.translate {h : G.points 𝔸[F]} {x y : G.Space F} (f : SameFlat G h x y) (g : G.points 𝔸[F]) : SameFlat G (g * h * g⁻¹) (g • x) (g • y) := by
  obtain ⟨e, t, rfl, m, Z, k, p⟩ := f
  refine ⟨by simp [mul_smul, e], g * t * g⁻¹, by simp [mul_smul], ?_, g • Z, k.smul g, by simpa [mul_smul]⟩
  exact (AlgHom.map_adjoin_singleton (MulSemiringAction.toAlgHom 𝔸[F] (Matrix n n 𝔸[F]) (ConjAct.toConjAct g.1)) h.1.1).le ⟨_, m, rfl⟩

namespace Lifts
variable {G} {c : Convenient v w} {θ : Gal(F/E)} {m : ℕ} {S : Splitting G θ m} {L : Subgroup (G.points 𝔸[E])} {L' : Subgroup (G.points 𝔸[F])} (h : Lifts G c S L L')

def ascent : Ascent (G.points 𝔸[E]) (G.points 𝔸[F]) (RealGroup G E) m where
  S := h.level.toLevel
  S' :=
    { real := S.toMulEquiv.toMonoidHom.comp (toReal G F)
      inc := (ofReal G F).comp S.toMulEquiv.symm.toMonoidHom
      continuous_real := S.toMulEquiv.continuous.comp (continuous_toReal G)
      continuous_inc := (continuous_ofReal G).comp S.toMulEquiv.symm.continuous
      real_inc r := (congrArg S.toMulEquiv (toReal_ofReal G _)).trans (S.toMulEquiv.apply_symm_apply r)
      commute e _ := h.level'.toLevel.commute (S.toMulEquiv.map_eq_one_iff.1 e) _
      L := L'
      isOpen := h.level'.isOpen
      inc_mem _ := h.level'.real _
      isCompact := by rw [MonoidHom.ker_comp_of_injective _ _ S.toMulEquiv.injective]; exact h.level'.toLevel.isCompact }
  j := extend G E F
  θ := twist G θ
  continuous_j := (isClosedEmbedding_extend G).continuous
  continuous_θ := (isHomeomorph_twist G θ).continuous
  injective := (isClosedEmbedding_extend G).injective
  θ_j := twist_extend G θ
  real_j := S.extend
  real_θ := S.twist
  j_inc := S.ofReal
  mem := h.mem

theorem tamed : Tamed G v h.ascent.S := ⟨real_place G, h.level.component, h.level.place⟩
theorem tamed' : Tamed G w h.ascent.S' := ⟨fun x => S.toMulEquiv.map_eq_one_iff.2 (real_place G x), h.level'.component, h.level'.place⟩

variable {J : Type} [Fintype J] (O : J → Orbit (extend G E F) (G.rational F))

omit [Fintype J] in
set_option maxHeartbeats 800000 in
theorem exists_span {Λ} (le : Λ ≤ contracting C) (generic : ∀ μ ∈ Λ, ∀ a b, G.wt a ⬝ᵥ μ = G.wt b ⬝ᵥ μ → G.wt a = G.wt b) {P} (mem : P ∈ polys Λ)
    {V : J → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)] (π' : _ →* H ≃ₗᵢ[ℂ] H) (π : ∀ i, _ →* V i ≃ₗᵢ[ℂ] V i) :
    ∃ Z, IsCompact Z ∧ ∀ N : ℕ, (proj π' h.ascent.S'.K * evalAt (shift G (.whole w) (π'.comp (G.place w))) (P ^ N * P) * proj π' h.ascent.S'.K,
        fun i => proj (π i) h.ascent.S.K * evalAt (shift G c.tame ((π i).comp (G.place v))) (P ^ N * P) * proj (π i) h.ascent.S.K) ∈
      Submodule.span ℂ {p | ∃ a ∈ (Z : Set _) ^ (N + 1), ∃ a', Matched h.ascent (spin G θ) (SameFlat G <| extend G E F ·) a a' ∧
        p = (coset π' h.ascent.S'.K a', fun i => coset (π i) h.ascent.S.K a)} := by
  obtain ⟨Q, _, s, r, unit, average⟩ := exists_average G w
  obtain ⟨t, sub, f, e⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).1 mem
  let a (μ : ι → ℤ) := G.place v (toral G (c.tame.ϖ ^ μ ·))
  have first : P ∈ polys (Λ ∩ a ⁻¹' (a '' t)) := e ▸ sum_mem fun μ _ => Submodule.smul_mem _ _ (mono_mem ⟨sub μ.2, μ, μ.2, rfl⟩)
  have pow (N : ℕ) : P ^ N * P ∈ polys (Λ ∩ a ⁻¹' ((a '' t) ^ (N + 1))) := by
    induction N with
    | zero => rwa [pow_zero, one_mul, zero_add, pow_one]
    | succ N ih =>
      rw [pow_succ P]
      refine SetLike.le_def.1 (polys_mono ?_) (mul_mem_polys ih first)
      exact Set.add_subset_iff.2 fun μ p ν q => ⟨Λ.add_mem p.1 q.1, _, p.2, _, q.2, by simp [a, ← map_mul, Pi.mul_def, _root_.zpow_add]⟩
  refine ⟨insert 1 (Set.range fun q => G.place v (toral G (c.norm ∘ s q))) * a '' t, (((Set.finite_range _).insert 1).mul (t.finite_toSet.image a)).isCompact, fun N => ?_⟩
  specialize pow N
  generalize P ^ N * P = P' at pow
  induction pow using Submodule.span_induction with
  | zero => simp only [map_zero, mul_zero, zero_mul]; exact zero_mem _
  | add _ _ _ _ p q => simp only [map_add, mul_add, add_mul]; exact add_mem p q
  | smul c _ _ p => simp only [map_smul, mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c p
  | mem _ k =>
    obtain ⟨μ, ⟨p, q⟩, rfl⟩ := k
    simp only [evalAt_mono, average (.whole w) (.id _) (Subgroup.map_id _).symm (fun _ => id) h.tamed', average c.tame c.norm rfl (fun _ => c.norm_sub_one) h.tamed, c.absNorm_pow]
    suffices all : ∀ q, (coset π' h.ascent.S'.K (G.place w (toral G (s q * ((disc w).τ ^ μ ·)))),
        fun i => coset (π i) h.ascent.S.K (G.place v (toral G (c.norm ∘ s q * (c.tame.ϖ ^ μ ·))))) ∈ Submodule.span ℂ _ by
      refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (((w.asIdeal.absNorm : ℂ) ^ (Tame.whole w).d) ^ ∑ i, μ i)
        (Submodule.smul_mem _ r (Submodule.sum_mem _ (t := .univ) fun q _ => all q)))
      rw [← prod_mk_sum, Finset.sum_fn]; rfl
    intro k
    obtain ⟨index, M, good⟩ := h.matching μ (s k * ((disc w).τ ^ μ ·)) (le p) (generic μ p) (by simp [unit, disc_τ, ← WithZero.exp_zsmul])
    refine Submodule.subset_span ⟨_, ?_, _, ⟨index, h.tamed.real _, h.tamed'.real _, M, fun c => (good c).1, fun c g => ?_⟩, ?_⟩
    on_goal 2 => simp only [map_mul (extend G E F), map_inv]; exact (good c).2.translate _
    all_goals rw [show c.norm ∘ (s k * ((disc w).τ ^ μ ·)) = c.norm ∘ s k * (c.tame.ϖ ^ μ ·) from funext (by simp [Convenient.tame])]
    rw [pow_succ'] at q ⊢
    rw [map_mul, map_mul, mul_assoc]
    exact Set.mul_mem_mul (.inr ⟨k, rfl⟩) (Set.mul_subset_mul_left (Set.pow_subset_pow_left (Set.subset_mul_right _ (.inl rfl))) q)

variable (ρ : Measure (RealGroup G E)) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant] {ψ : C_c(RealGroup G E, ℝ)}

set_option maxHeartbeats 1600000 in
theorem compare (orbits : Set.BijOn (fun p : Σ i, _ ⧸ (O i).Λ => (O p.1).emb p.2) .univ {x | spin G θ x = x}) (others : ∀ i, O i = principal G E F ∨ (O i).IsCompact)
    (d : Damps ρ ψ) (dom : Dominant χ) (tight : ¬Escapes G c.tame χ) (tight' : ¬Escapes G (.whole w) χ) (r : ℕ) (le : r ≤ 1)
    (line : eigenvectors G (.whole w) ((automorphic G F).comp (G.place w)) χ (h.ascent.S'.smooth (.pi fun _ => ρ) (automorphic G F) (tensor _ ψ)) =
      ℂ ∙ Lp.const 2 (G.measure F) (r : ℂ)) :
    {i | eigenvectors G c.tame ((regular _ (O i).μ).comp (G.place v)) χ (h.ascent.S.smooth ρ (regular _ (O i).μ) ψ) ≠ ⊥}.ncard ≤ r := by
  classical
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨X⟩ := exists_truncation G θ S
  have iso' := h.tamed'.isolated (d.tensor _) (fun φ a b c => tight' ⟨φ, a, b, c⟩) (exists_thin G (.whole w))
  have each (O : Orbit (extend G E F) (G.rational F)) (k : O = principal G E F ∨ O.IsCompact) : (Proper fun x => ‖X.height (O.emb x)‖) ∧
      Isolated G c.tame ((regular _ O.μ).comp (G.place v)) χ (h.ascent.S.smooth ρ (regular _ O.μ) ψ) := by
    obtain rfl | k := k
    · exact ⟨by convert X.slim.proper using 4 with x; exact congrArg (principal G E F).emb x.out_eq'.symm,
        h.tamed.isolated d (fun φ a b c => tight ⟨φ, a, b, c⟩) (exists_thin G c.tame)⟩
    exact ⟨k.proper _, h.tamed.isolated d (fun _ s e => k.not_null s e.1) ((thin_of_tight G c.tame ((regular _ O.μ).comp (G.place v))).imp fun _ t =>
      ⟨t.1, fun χ ⟨φ, s, e⟩ => t.2 χ φ e (k.not_null s e.1)⟩)⟩
  choose proper iso using fun i => each _ (others i)
  obtain ⟨Λ, sub, generic, often⟩ := frequently_peaks (C := C) dom (Finset.univ.image fun p : n × n => G.wt p.1 - G.wt p.2)
  obtain ⟨P, mem, p, q⟩ := (often.and_eventually (iso'.converges.and (eventually_all.2 fun i => (iso i).converges))).exists
  obtain ⟨k, ⟨B', lim'⟩, lim⟩ := (p.and (eventually_all.2 q)).exists
  choose B lim using lim
  choose rank trace zero using fun i => (lim i).hasTrace (iso i)
  obtain ⟨Z, compact, span⟩ := h.exists_span (V := fun i => Lp ℂ 2 (O i).μ) sub (fun μ m a b e => sub_eq_zero.1 (generic μ m _ (by simp) (by simp [e]))) mem
    (automorphic G F) fun i => regular (G.points 𝔸[E]) (O i).μ
  have := Cutoff.count (U := h.ascent) (σ := spin G θ) (Flat := (SameFlat G <| extend G E F ·)) (r' := r) ρ ψ k
    ⟨X.height, X.measurable, fun k m x => X.level k x (S.toMulEquiv.map_eq_one_iff.1 m.2) (h.level'.integral k m.1), X.lipschitz, X.τ, X.smooth, X.compact, X.zero, X.mean⟩
    (G.measure F) O (h.ascent.continuous_θ.quotient_map' _) (isHomeomorph_twist G θ).surjective (spin_smul G θ) orbits X.slim'.proper proper d compact span
    (lim'.rapid iso' (polys_mono sub mem)) (fun i => (lim i).rapid (iso i) (polys_mono sub mem)) (fun x y => ?_) trace
  · rw [show r = ∑ i, rank i from mod_cast this, Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun i m => Nat.pos_of_ne_zero (mt (zero i) (by simpa only [Set.mem_toFinset, Set.mem_ofPred_eq] using m))).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  rw [lim'.eq_rankOne line fun _ => rfl]
  exact h.ascent.S'.inner_const _ _ _ le (line.ge (Submodule.mem_span_singleton_self _)).1 x y

end Lifts
end ArthurParameters.Change
