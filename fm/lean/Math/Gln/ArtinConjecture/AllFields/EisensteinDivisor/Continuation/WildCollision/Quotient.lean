import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Descent
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open Matrix IsLocalRing FlagBlowupChart Ideal.Quotient
variable {Λ D U B X A ι : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing D] [CommRing B] [CommRing X] [CommRing A] {S : Eis Λ U} {r h : ℕ}
  {ψ : Λ →+* D} {φ : B →+* X}

theorem coordAt_equiv [Fintype ι] (e : A ≃+* B) {𝔭 : Ideal A} {y : ι → A} (h : CoordAt 𝔭 y) : CoordAt (𝔭.map e) (e ∘ y) := by
  obtain ⟨_, h⟩ := h
  let f := Localization.localRingEquiv 𝔭 (𝔭.map e) e (Ideal.comap_map_of_bijective e e.bijective).symm
  have := coord_quot (τ := ![]) (σ := fun i => algebraMap A _ (y i)) (coord_congr h (by simp) (by simp)) f.toRingHom f.surjective (by
    rw [ConeAux.ideal_nil]; exact (RingHom.injective_iff_ker_eq_bot _).1 f.injective)
  exact ⟨inferInstance, (congrArg IsCoord (funext fun i => Localization.localRingHom_to_map 𝔭 (𝔭.map e) e (Ideal.comap_map_of_bijective e e.bijective).symm (y i))).mp this⟩

variable [IsLocalRing B] (G : S.Germ r (maximalIdeal Λ) ψ φ) (s : B →+* B) (y : Fin h → B) (N I : Ideal B) (C C' : Matrix (Fin 2) (Fin 2) B) (a₁ : U)

structure Pre : Prop where
  φ_le : ∀ x ∈ N, φ x = 0
  π_le : ∀ x ∈ N, G.π x = 0
  s_le : N ≤ N.comap s
  pos : ∃ γ', S.PositiveFor (maximalIdeal Λ) ψ (C.map G.π) (C'.map G.π) γ' ∧ S.Iso (maximalIdeal Λ) ψ (G.ρ ∘ G.γ) γ'
  invol : ∀ b, s (s b) = b
  sub_mem : ∀ b, s b - b ∈ ideal y ⊔ N
  coll : ∀ i, ∃ b ∈ I, s b - b = y i
  u_mem : ∀ a, G.u a ∈ I
  I_le : I ≤ RingHom.ker G.π
  w_inv : ∀ j, s (G.w j) = G.w j
  t_eq : G.t = φ (G.u a₁)
  t_inv : s (G.u a₁) = G.u a₁
  col : ∀ i, C i 0 ∈ ideal y
  unit : IsUnit (C' 0 0)
  coord : IsCoord (Sum.elim (G.π ∘ y) ![(S.p : Λ), G.π (C 0 1), G.π (C 1 1), (C'.map G.π).det])
  gen : ∃ T ∈ I, T - s T ∈ Ideal.span {C 0 0, C 1 0} ⊔ maximalIdeal B * (ideal y ⊔ N) ∧
    I ≤ Ideal.span (insert T {b ∈ I | s b = b}) ⊔ (ideal (φ ∘ G.w)).comap φ
  curve : ∃ 𝔢 : Ideal B, 𝔢.IsPrime ∧ (ideal (φ ∘ G.w)).comap φ ≤ 𝔢 ∧ ¬ I ≤ 𝔢 ∧ I ≤ 𝔢.comap s ∧
    s (C + S.q • C').det ∈ 𝔢 ∧ ∀ b ∈ 𝔢, S.q * G.π b ∈ ideal (G.π ∘ y) ⊔ Ideal.span {S.L₁}

include G in
theorem isUnit_two : IsUnit (2 : B) := by
  by_contra n
  obtain ⟨u, v, e⟩ := ((Nat.coprime_primes S.prime Nat.prime_two).2 S.odd).cast (R := B)
  exact (maximalIdeal B).one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ (G.mem_maximalIdeal_of_mem_𝔪 (by simpa using G.p_mem_𝔪))) (Ideal.mul_mem_left _ _ n))

namespace Pre
variable {G s y N I C C' a₁} (W : Pre G s y N I C C' a₁)
include W
local notation "𝔮" => Ideal.Quotient.mk N

theorem ample : S.Ample (maximalIdeal Λ) ψ (G.ρ ∘ G.γ) := let ⟨_, p, i⟩ := W.pos; i.ample G.site G.isLaw p.positive
theorem nodal : S.Nodal (maximalIdeal Λ) := let ⟨_, p, _⟩ := W.pos; p.presents.nodal

theorem isLocal : IsLocalRing (B ⧸ N) := have := (lift N G.π W.π_le).domain_nontrivial; .of_surjective' 𝔮 mk_surjective

def germ : S.Germ r (maximalIdeal Λ) ψ (lift N φ W.φ_le) :=
  ⟨lift N G.π W.π_le, G.ρ, G.t, 𝔮 ∘ G.w, 𝔮 ∘ G.u, G.γ, G.site, .of_comp (g := 𝔮) G.π_onto, G.ρ_onto, mk_surjective.forall.2 G.comm, G.ker, G.frame,
    G.lead, G.modp, fun 𝔤 le g a ha => mk_surjective.forall.2 fun b hb n =>
      let ⟨c, hc, x, hx, e⟩ := G.smooth 𝔤 le g a ha b hb n
      ⟨𝔮 c, hc, 𝔮 x, by simpa only [vecCons, Fin.comp_cons, map_natCast, Function.comp_apply] using Box.map_mem 𝔮 hx, e⟩⟩

theorem wild [IsLocalRing (B ⧸ N)] : W.germ.Wild (Ideal.quotientMap N s W.s_le) (𝔮 ∘ y) (I.map 𝔮) (C.map 𝔮) (C'.map 𝔮) a₁ := by
  have ey : (ideal y ⊔ N).map 𝔮 = ideal (𝔮 ∘ y) := by simp [Ideal.map_sup, map_ideal]
  refine ⟨rfl, W.pos, mk_surjective.forall.2 fun b => congrArg 𝔮 (W.invol b), mk_surjective.forall.2 fun b => ey.le (Ideal.mem_map_of_mem 𝔮 (W.sub_mem b)),
    ideal_le.2 fun i => let ⟨b, m, e⟩ := W.coll i; Ideal.subset_span ⟨_, Ideal.mem_map_of_mem 𝔮 m, congrArg 𝔮 e⟩, fun a => Ideal.mem_map_of_mem 𝔮 (W.u_mem a),
    Ideal.map_le_iff_le_comap.2 W.I_le, fun j => congrArg 𝔮 (W.w_inv j), W.t_eq, congrArg 𝔮 W.t_inv, fun i => Box.map_mem 𝔮 (W.col i), W.unit.map 𝔮, ?_, ?_, ?_⟩
  · convert W.coord using 1
    ext (i | i); · rfl
    fin_cases i <;> simp [germ, det_fin_two]
  · obtain ⟨T, m, e, le⟩ := W.gen
    refine ⟨_, Ideal.mem_map_of_mem 𝔮 m, ?_, Ideal.map_le_iff_le_comap.2 (le.trans (sup_le (Ideal.span_le.2 fun x hx => ?_) fun x hx => Ideal.mem_sup_right hx))⟩
    · have := Ideal.mem_map_of_mem 𝔮 e
      rwa [Ideal.map_sup, Ideal.map_mul, ey, Ideal.map_span, Set.image_pair, map_maximalIdeal_of_surjective _ mk_surjective] at this
    · exact Ideal.mem_sup_left (Ideal.subset_span (hx.imp (congrArg 𝔮) fun h => ⟨Ideal.mem_map_of_mem 𝔮 h.1, congrArg 𝔮 h.2⟩))
  · obtain ⟨𝔢, _, a, b, c, d, e⟩ := W.curve
    have le : N ≤ 𝔢 := fun x hx => a (by simp [W.φ_le x hx])
    obtain ⟨𝔢, pr, rfl⟩ : ∃ K : Ideal (B ⧸ N), K.IsPrime ∧ K.comap 𝔮 = 𝔢 := ⟨_, Ideal.isPrime_map_quotientMk_of_isPrime le, Ideal.comap_map_mk le⟩
    refine ⟨𝔢, pr, SetLike.le_def.2 (mk_surjective.forall.2 fun x hx => a hx), mt Ideal.map_le_iff_le_comap.1 b, Ideal.map_le_iff_le_comap.2 c, ?_, mk_surjective.forall.2 e⟩
    have := (𝔮).map_det (C + S.q • C')
    rw [map_add, map_nsmul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    rwa [← this]

theorem surface {𝔓} (h : W.germ.IsSurface (𝔮 ∘ y) a₁ 𝔓) : G.IsSurface y a₁ (𝔓.comap 𝔮) := by
  have le : N ≤ RingHom.ker φ := W.φ_le
  have ker : RingHom.ker (lift N φ W.φ_le) = (RingHom.ker φ).map 𝔮 := Ideal.ker_quotient_lift φ le
  have e : (RingHom.ker (lift N φ W.φ_le) ⊔ ideal (𝔮 ∘ y)).comap 𝔮 = RingHom.ker φ ⊔ ideal y := by
    rw [ker, ← map_ideal, ← Ideal.map_sup, Ideal.comap_map_mk (le_sup_of_le_left le)]
  refine ⟨h.prime.comap _, e ▸ Ideal.comap_mono h.le, h.good.imp fun _ g => ⟨g.1, fun _ m => g.2 m⟩, h.p_notMem, h.t_notMem, h.w_notMem, ?_, fun b m => ?_⟩
  · have := h.coord
    rw [ker] at this
    have := coordAt_equiv (DoubleQuot.quotQuotEquivQuotOfLE le) this
    rwa [← Ideal.map_comap_of_surjective 𝔮 mk_surjective 𝔓, Ideal.map_map, ← Ideal.map_coe, Ideal.map_map] at this
  · obtain ⟨c, hc, m⟩ := mk_surjective.exists.1 (h.generate _ m)
    exact ⟨c, hc, e.le m⟩

theorem exists_inv {x} (h : Ideal.quotientMap N s W.s_le x = x) : ∃ b, s b = b ∧ 𝔮 b = x := by
  obtain ⟨b, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := (isUnit_two G).dvd (a := b)
  rw [Ideal.quotientMap_mk, map_mul, map_ofNat, map_mul, map_mul, ((isUnit_two G).map 𝔮).mul_right_inj] at h
  exact ⟨s b + b, by rw [map_add, W.invol, add_comm], by rw [two_mul, map_add, map_add, h]⟩

theorem kills {𝔓 : Ideal (B ⧸ N)} {F} : Kills φ s (𝔓.comap 𝔮) F → Kills (lift N φ W.φ_le) (Ideal.quotientMap N s W.s_le) 𝔓 (𝔮 F) := by
  rintro ⟨K, _, ξ, a, b, c, ⟨x, d⟩, e⟩
  have le : ∀ x ∈ N, ξ x = 0 := fun x h => a (W.φ_le x h)
  refine ⟨K, _, lift N ξ le, SetLike.le_def.2 (mk_surjective.forall.2 fun _ h => a h), mk_surjective.forall.2 b, mk_surjective.forall.2 fun x h => ?_, ⟨𝔮 x, d⟩, e⟩
  have h : ξ (s x) = ξ x := congrArg (lift N ξ le) h
  have := c (s x + x) (by rw [map_add, W.invol, add_comm])
  rw [map_add, h, TrivSqZeroExt.snd_add, ← two_mul] at this
  have two := ((isUnit_two G).map ξ).map (TrivSqZeroExt.fstHom K K K)
  rw [map_ofNat, map_ofNat] at two
  exact two.mul_right_eq_zero.1 this

variable [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [IsNoetherianRing X] [IsLocalRing X] [IsDomain A]

open ArtinSoluble ArtinSoluble.CA in
theorem isCNL_quotient₂ : ArtinSoluble.CA.IsCNL (B ⧸ N) := by
  have := W.isLocal
  have := complete_of_finite (I := maximalIdeal B) inferInstance (.of_surjective 𝔮 mk_surjective)
  rw [map_maximalIdeal_of_surjective _ mk_surjective] at this
  exact { }

theorem monogenic : ∃ T : B, ∀ b, ∃ P : Polynomial B, P.map s = P ∧ φ b = φ (P.eval T) := by
  have := W.isCNL_quotient₂
  refine (mk_surjective.exists.1 W.wild.monogenic).imp fun T H b => ?_
  obtain ⟨b, rfl⟩ := (isUnit_two G).dvd (a := b)
  obtain ⟨P, inv, e⟩ := (Polynomial.map_surjective 𝔮 mk_surjective).exists.1 (H (𝔮 b))
  refine ⟨P.map s + P, by rw [Polynomial.map_add, Polynomial.map_map, show s.comp s = .id _ from RingHom.ext W.invol, Polynomial.map_id, add_comm], ?_⟩
  rw [Polynomial.map_map, Ideal.quotientMap_comp_mk, ← Polynomial.map_map] at inv
  have e' := e
  rw [← inv] at e'
  rw [Polynomial.eval_map_apply, lift_mk, lift_mk] at e e'
  rw [two_mul, Polynomial.eval_add, map_add, map_add, ← e, ← e']

theorem early (Ω : B →+* DualNumber A) (ker : RingHom.ker φ ≤ RingHom.ker Ω) (coll : ∀ i, (Ω (y i)).fst = 0) (inv : ∀ b, s b = b → (Ω b).snd = 0)
    (𝔞₁ 𝔞₀ : Ideal A) [𝔞₁.IsPrime] [𝔞₀.IsPrime] (le : 𝔞₁ ≤ 𝔞₀) (hw : ∀ j, (Ω (G.w j)).fst ∈ 𝔞₁) (ht₁ : (Ω (G.u a₁)).fst ∉ 𝔞₁)
    (ht₀ : (Ω (G.u a₁)).fst ∈ 𝔞₀) (char : (S.p : A) ∉ 𝔞₀) (dvd : ∀ a, (Ω (G.u a)).fst ∈ Ideal.span {(Ω (G.u a₁)).fst} ⊔ 𝔞₁) :
    ∃ 𝔓, G.IsSurface y a₁ 𝔓 ∧ (∀ b ∈ 𝔓, (Ω b).fst = 0) ∧ ∀ j (m : ℕ) f, Kills φ s 𝔓 (G.w j ^ m * f) → (Ω f).snd = 0 := by
  have := W.isCNL_quotient₂
  obtain ⟨𝔓, a, b, c⟩ := W.wild.early (lift N Ω fun x h => ker (W.φ_le x h)) (SetLike.le_def.2 (mk_surjective.forall.2 fun _ h => ker h)) coll
    (fun _ h => by obtain ⟨b, h, rfl⟩ := W.exists_inv h; exact inv b ‹_›) 𝔞₁ 𝔞₀ le hw ht₁ ht₀ char dvd
  exact ⟨_, W.surface a, fun _ m => b _ m, fun j m f k => c _ (W.kills k) j m (𝔮 f) rfl⟩

theorem last (hr : r = 0) {R R' : Type} [CommRing R] [CommRing R'] {c : R →+* R'} (inj : Function.Injective c) (k : X →+* R') (g : B →+* R)
    (hg : ∀ b, c (g b) = k (φ b)) (reg : ∀ a, ∃ w, c w = k (G.γ a)) (Ω : R →+* DualNumber A) (coll : ∀ i, (Ω (g (y i))).fst = 0)
    (ht : (Ω (g (G.u a₁))).fst = 0) (inv : ∀ b, s b = b → (Ω (g b)).snd = 0) (char : (S.p : A) ≠ 0) {m : ℕ} {f} (fn : G.IsFun (G.t ^ m * f)) :
    ∃ 𝔓, G.IsSurface y a₁ 𝔓 ∧ (∀ b ∈ 𝔓, (Ω (g b)).fst = 0) ∧ ∃ F w, φ F = G.t ^ m * f ∧ k f = c w ∧ (Kills φ s 𝔓 F → (Ω w).snd = 0) := by
  subst hr
  have := W.isCNL_quotient₂
  have := Box.frame_isDomain G.frame
  let _ := (lift N φ W.φ_le).toAlgebra
  let 𝔅 := Algebra.adjoin (B ⧸ N) (Set.range G.γ)
  let ι : B →+* 𝔅 := (algebraMap _ _).comp 𝔮
  obtain ⟨g', hg'⟩ := CollisionDescent.exists_factor inj (k.comp 𝔅.val.toRingHom) fun x =>
    Algebra.adjoin_le (R := B ⧸ N) (S := ⟨c.rangeS.comap k, mk_surjective.forall.2 fun b => ⟨_, hg b⟩⟩) (Set.range_subset_iff.2 reg) x.2
  obtain rfl : g = g'.comp ι := RingHom.ext fun b => inj ((hg b).trans (hg' (ι b)).symm)
  obtain ⟨𝔓, a, b, H⟩ := Eis.Germ.Wild.last (X := X) (G := W.germ) W.wild (Ω.comp g') (Fin.cases ht coll)
    (fun _ h => by obtain ⟨b, h, rfl⟩ := W.exists_inv h; exact inv b ‹_›) char
  have nil {R : Type} [CommRing R] (w : Fin 0 → R) : ideal w = ⊥ := le_bot_iff.1 (ideal_le.2 (·.elim0))
  obtain ⟨F, mem, e⟩ := fn.exists_eq rfl W.ample (m := m) (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 ⟨f, rfl⟩))
  rw [nil, sup_bot_eq] at mem
  have le : ideal G.u ≤ (Ideal.span {ι (G.u a₁)}).comap ι := ideal_le.2 fun a => Ideal.mem_span_singleton.2 ⟨⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩,
    Subtype.ext (by have := G.lead a; rwa [nil, Ideal.mem_bot, sub_eq_zero, W.t_eq] at this)⟩
  have d := Ideal.le_comap_pow ι m (Ideal.pow_right_mono le m mem)
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at d
  obtain ⟨x, d⟩ := d
  replace d : φ F = G.t ^ m * x := by rw [W.t_eq]; exact congrArg Subtype.val d
  obtain rfl := mul_left_cancel₀ (pow_ne_zero m (by simpa using Box.frame_notMem G.frame (Set.notMem_empty 1))) (e.symm.trans d)
  exact ⟨_, W.surface a, fun _ m => b _ m, F, g' x, e, (hg' x).symm, fun k => H _ (W.kills k) m x d⟩

end Pre
end ArtinAllFields.EisensteinContinuation₃.WildCollision
