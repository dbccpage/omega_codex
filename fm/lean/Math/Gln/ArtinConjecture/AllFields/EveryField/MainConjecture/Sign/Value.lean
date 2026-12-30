import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Relation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Gauss
noncomputable section
namespace ArtinAllFields.EF.MC.CharacterRelations
open ArtinSoluble ArtinSoluble.CA Iwasawa
open MonoidAlgebra (single mapRingHom)
attribute [local instance] Gauss.ring
variable {p : ℕ} [Fact p.Prime] {R R' G H Δ : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R']
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommGroup Δ] [Fintype Δ]

theorem unit_of_aug {C : Type} [CommRing C] (pg : IsPGroup p Δ) (jac : ∀ z : C, IsUnit (1 + p * z)) {y} (h : IsUnit (MonoidAlgebra.lift C C Δ 1 y)) : IsUnit y := by
  by_contra no
  obtain ⟨M, mx, hy⟩ := exists_max_ideal_of_mem_nonunits no
  have hp : (p : C) ∈ M.comap (algebraMap C _) := Ideal.mem_sInf.1 (Ideal.mem_jacobson_bot.2 fun z => add_comm (1 : C) _ ▸ jac z)
    ⟨bot_le, CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M⟩
  obtain ⟨Q, _, _, q, hq⟩ : ∃ (Q : Type) (_ : CommRing Q) (_ : IsDomain Q) (q : MonoidAlgebra C Δ →+* Q), ∀ x ∈ M, q x = 0 :=
    ⟨_ ⧸ M, inferInstance, inferInstance, _, fun _ => Ideal.Quotient.eq_zero_iff_mem.2⟩
  have : CharP Q p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [map_natCast] using hq _ (Ideal.mem_comap.1 hp))
  have : (q.comp (algebraMap C _)).comp (MonoidAlgebra.lift C C Δ 1).toRingHom = q := MonoidAlgebra.ringHom_ext (by simp) fun δ =>
    (pg δ).elim fun n e => iterateFrobenius_inj Q p n (by simp [iterateFrobenius_def, ← map_pow, e])
  exact (h.map (q.comp (algebraMap C _))).ne_zero (congr($this y).trans (hq y hy))

variable [TopologicalSpace Δ] [DiscreteTopology Δ] (𝒢 : Gauss p G) (ν : H →ₜ* G) (π : H →ₜ* Δ) (U : OpenSubgroup H) (φ : Δ → ℤ)

def toB : 𝔸 R H →+* MonoidAlgebra (𝒢.B R) Δ := (mapRingHom Δ 𝒢.ι).comp (sp ν π)
def ratio (θ : 𝔸 R H) : MonoidAlgebra (𝒢.B R) Δ := toB 𝒢 ν π (nm U θ) * Ring.inverse (toB 𝒢 ν π (θ ^ U.index))
def LogPushforward (θ : 𝔸 R H) (k : 𝒢.Λ) : R := lg p (pair (𝒢.ℓ k) φ) (ratio 𝒢 ν π U θ)

variable {𝒢 ν π U φ} {θ θ' : 𝔸 R H} {k : 𝒢.Λ}

variable (ν θ) in
def Prim : Prop := IsPrimitive (push _ ν θ)
include p
theorem Prim.mul (h : Prim ν θ) (h' : Prim ν θ') : Prim ν (θ * θ') := by rw [Prim, map_mul]; exact (isPrimitive_mul (p := p)).2 ⟨h, h'⟩
theorem Prim.unit (h : IsUnit θ) : Prim ν θ := .of_isUnit (h.map _)
theorem prim_map (f : R →+* R') [IsLocalHom f] : Prim ν (measureRingMap f θ) ↔ Prim ν θ := by rw [Prim, measureRingMap, push_mapCoeff]; exact isPrimitive_mapCoeff _
theorem Prim.sim (h : Prim ν θ) {N} : Sim N θ' θ → Prim ν θ' := fun ⟨_, _, u, b, _, e⟩ => e ▸ (Prim.unit ((u.map _).mul b)).mul h

variable (pg : IsPGroup p Δ)
include pg

variable (𝒢 π) in
theorem Prim.isUnit (h : Prim ν θ) (n : ℕ) : IsUnit (toB 𝒢 ν π (θ ^ n)) := by
  rw [map_pow]
  refine (unit_of_aug pg (by simpa using 𝒢.unit (θ := (1 : 𝔸 R G)) (.of_isUnit isUnit_one)) ?_).pow n
  convert 𝒢.unit h 0 using 1
  rw [← augmentation_splitHom_eq_push ν π, toB, RingHom.comp_apply]
  refine MonoidAlgebra.induction_linear (sp ν π θ) ?_ ?_ ?_ <;> simp +contextual

theorem Prim.ratio_eq (h : Prim ν θ) {y} : ratio 𝒢 ν π U θ = y ↔ y * toB 𝒢 ν π (θ ^ U.index) = toB 𝒢 ν π (nm U θ) :=
  eq_comm.trans (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (h.isUnit 𝒢 π pg _))

theorem Prim.one (h : Prim ν θ) : (p : MonoidAlgebra (𝒢.B R) Δ) ∣ ratio 𝒢 ν π U θ - 1 := by
  rw [← (h.isUnit 𝒢 π pg U.index).dvd_mul_right, sub_mul, (h.ratio_eq pg).1 rfl]
  simpa using map_dvd (toB 𝒢 ν π) (prime_dvd_measureNorm_sub_pow_index U θ)

variable [Fact (p ≠ 2)]

theorem pushLog_mul (h : Prim ν θ) (h' : Prim ν θ') : LogPushforward 𝒢 ν π U φ (θ * θ') k = LogPushforward 𝒢 ν π U φ θ k + LogPushforward 𝒢 ν π U φ θ' k := by
  refine (congrArg (lg p _) (((h.mul h').ratio_eq pg).2 ?_)).trans (formLog_mul _ (h.one pg) (h'.one pg))
  rw [measureNorm_mul₂, mul_pow, map_mul, map_mul, mul_mul_mul_comm, (h.ratio_eq pg).1 rfl, (h'.ratio_eq pg).1 rfl]

theorem lg_amap_eq_map_lg (h : Prim ν θ) (f : R →+* R') [IsLocalHom f] : LogPushforward 𝒢 ν π U φ (measureRingMap f θ) k = f (LogPushforward 𝒢 ν π U φ θ k) := by
  obtain ⟨g, e₁, e₂⟩ := 𝒢.nat f
  have e (x : 𝔸 R H) : toB 𝒢 ν π (measureRingMap f x) = mapRingHom Δ g (toB 𝒢 ν π x) := by ext; simp [toB, measureRingMap, sp_mapCoeff_eq_mapRingHom, e₁]
  refine (congrArg (lg p _) ((((prim_map f).2 h).ratio_eq pg).2 ?_)).trans
    (formLog_map (pair (𝒢.ℓ k) φ) (mapRingHom Δ g) f.toAddMonoidHom (by simp [pair_apply, e₂]) (h.one pg))
  rw [← map_pow, e, ← map_mul, (h.ratio_eq pg).1 rfl, ← e, measureRingMap, mapCoeff_measureNorm₂]

theorem lg_inc_eq_zero_of_isUnit {u : 𝕀 R H} (h : IsUnit u) : LogPushforward 𝒢 ν π U φ (inc R H u) k = 0 := by
  obtain ⟨y, e⟩ : u ^ U.index ∣ nm U u := (h.pow _).dvd
  have d := prime_dvd_measureNorm_sub_pow_index U u
  rw [e, ← mul_sub_one, (h.pow _).dvd_mul_left] at d
  have z (v : 𝕀 R G) : 𝒢.ℓ k (𝒢.ι (mapCoeff G (𝕆.of R) v)) = 0 := (𝒢.cut ⊥ _).2 ⟨v, by simp [inc]⟩ k
  refine (congrArg (lg p _) (((Prim.unit (h.map (inc R H))).ratio_eq pg).2 ?_)).trans
    (formLog_map (0 : _ →+ R) ((toB 𝒢 ν π).comp (inc R H)) (0 : R →+ R) (by simp [pair_apply, toB, inc, sp_mapCoeff_eq_mapRingHom, z]) d)
  simp only [inc, ← mapCoeff_measureNorm₂, e, map_mul, map_pow, RingHom.comp_apply, mul_comm]

theorem lg_eq_of_sim (h : Prim ν θ) (s : Sim U θ' θ) : LogPushforward 𝒢 ν π U φ θ' k = LogPushforward 𝒢 ν π U φ θ k := by
  obtain ⟨u, b, hu, hb, s, rfl⟩ := s
  rw [pushLog_mul pg (.unit ((hu.map _).mul hb)) h, pushLog_mul pg (.unit (hu.map _)) (.unit hb), lg_inc_eq_zero_of_isUnit pg hu, zero_add, add_eq_right]
  exact (congrArg (lg p _) (((Prim.unit hb).ratio_eq pg).2 (by rw [one_mul, nm_eq_pow_index_of_supp U b s]))).trans (formLog_one _)

theorem star_of_pushLog_sub_mem {π : G →ₜ* Δ} {ν : G →ₜ* G} (id : ν = .id G) {U} {θ Ξ : 𝔸 R G} (h : Prim ν θ) (h' : Prim ν Ξ) {J : Ideal R}
    (H : ∀ k, LogPushforward 𝒢 ν π U 1 θ k - LogPushforward 𝒢 ν π U 1 Ξ k ∈ J) : Star J U θ Ξ := by
  have ex {θ : 𝔸 R G} (h : Prim ν θ) : ∃ y : 𝒢.B R, (p : 𝒢.B R) ∣ y - 1 ∧ (∀ k, lg p (𝒢.ℓ k) y = LogPushforward 𝒢 ν π U 1 θ k) ∧ y * 𝒢.ι (θ ^ U.index) = 𝒢.ι (nm U θ) := by
    obtain ⟨a, ha⟩ : ∃ a : MonoidAlgebra (𝒢.B R) Δ →+* 𝒢.B R, ∀ δ x, a (single δ x) = x := ⟨(MonoidAlgebra.lift _ _ Δ 1).toRingHom, by simp⟩
    have e (x : 𝔸 R G) : a (toB 𝒢 ν π x) = 𝒢.ι x := by
      conv_rhs => rw [← push_id x, ← id, ← augmentation_splitHom_eq_push ν π]
      rw [toB, RingHom.comp_apply]
      refine MonoidAlgebra.induction_linear (sp ν π x) ?_ ?_ ?_ <;> simp +contextual [ha]
    refine ⟨a (ratio 𝒢 ν π U θ), by simpa using map_dvd a (h.one pg), fun k => formLog_map _ a (.id R) (fun x => MonoidAlgebra.induction_linear x ?_ ?_ ?_) (h.one pg),
      by rw [← e, ← map_mul, (h.ratio_eq pg).1 rfl, e]⟩ <;> simp +contextual [ha]
  obtain ⟨y, d, l, e⟩ := ex h
  obtain ⟨y', d', l', e'⟩ := ex h'
  have u : IsUnit y' := d'.elim fun z k => by simpa [← k] using 𝒢.unit (θ := (1 : 𝔸 R G)) (.of_isUnit isUnit_one) z
  obtain ⟨y, rfl⟩ : y' ∣ y := u.dvd
  replace d := d.sub d'
  rw [sub_sub_sub_cancel_right, ← mul_sub_one, u.dvd_mul_left] at d
  simp only [← l, ← l', formLog_mul _ d' d, add_sub_cancel_left] at H
  obtain ⟨v, hv⟩ := (𝒢.cut J y).1 (mem_of_formLog_mem 𝒢.ℓ (fun J => ⟨((Ideal.Quotient.mk (J.map (𝒢.ι.comp (algebraMap R (𝔸 R G))))).comp (𝒢.ι.comp (inc R G))).range.comap (Ideal.Quotient.mk _),
    fun z => .trans (exists_congr fun _ => eq_comm.trans Ideal.Quotient.eq) (𝒢.cut J z).symm⟩) d H)
  refine ⟨v, 𝒢.pure J _ (Ideal.mem_of_dvd _ ⟨y' * 𝒢.ι (θ ^ U.index) * 𝒢.ι (Ξ ^ U.index), ?_⟩ hv)⟩
  simp only [map_sub, map_mul, ← e, ← e']; ring

omit pg in
theorem InSpan.sum_smul_pushLog_eq_zero [IsDomain R] [CharZero R] {I : Type} [Fintype I] {Δ H : I → Type} [∀ i, CommGroup (Δ i)] [∀ i, Fintype (Δ i)] [∀ i, CommGroup (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsFiniteZpModule p (H i)] [∀ i, TopologicalSpace (Δ i)] [∀ i, DiscreteTopology (Δ i)] {N} {φ : ∀ i, Δ i → ℤ} {z : I → ℤ}
    (s : InSpan N fun i δ => z i * φ i δ) (pg : ∀ i, IsPGroup p (Δ i)) (c : Cyc Δ) {ν : ∀ i, H i →ₜ* G} (π : ∀ i, H i →ₜ* Δ i) (U : ∀ i, OpenSubgroup (H i))
    {θ : ∀ i, 𝔸 R (H i)} (h : ∀ i, Prim (ν i) (θ i))
    (m : ∀ n ∈ N, c.Mult n (fun i => sp (ν i) (π i) (nm (U i) (θ i))) fun i => sp (ν i) (π i) (θ i ^ (U i).index)) (k) :
    ∑ i, z i • LogPushforward 𝒢 (ν i) (π i) (U i) (φ i) (θ i) k = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (s.lg_eq_zero_of_inSpan (c := c) (y := fun i => ratio 𝒢 (ν i) (π i) (U i) (θ i))
    (fun i => (h i).isUnit 𝒢 (π i) (pg i) (U i).index) (fun i => (h i).one (pg i)) (fun n hn => ?_) (𝒢.ℓ k))
  · rw [formLog_eq_sum_smul _ {i} z (fun _ => pair (𝒢.ℓ k) (φ i)) (by simp [pair_apply, Finset.mul_sum, mul_assoc]) ((h i).one (pg i)), Finset.sum_singleton, LogPushforward]
  · simp only [fun i => ((h i).ratio_eq (𝒢 := 𝒢) (π := π i) (U := U i) (pg i)).1 rfl]
    exact (m n hn).map 𝒢.ι

end ArtinAllFields.EF.MC.CharacterRelations
