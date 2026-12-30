import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ConductorShift
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSoluble.X.A12.GlEx
open ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence (lf)
open ArtinGaloisProofs.DeepPlaceData (exists_measureData_normalized exists_neg)
section gen
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem deg_stab [IsGalois F k] {w : RamanujanSelberg.Pl k} {e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)} (he : e.Over) :
    e.deg = Nat.card (MulAction.stabilizer (k ≃ₐ[F] k) w.asIdeal) ∧
      (w.asIdeal.inertia (k ≃ₐ[F] k) = ⊥ → (lf w).q = (lf (w.under (𝓞 F))).q ^ e.deg) := by
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.e_deg.deg_eq w e he
  have a := Ideal.card_stabilizer_eq (G := k ≃ₐ[F] k) (w.asIdeal.under (𝓞 F)) w.asIdeal
  have b := Ideal.card_inertia_eq_ramificationIdxIn (G := k ≃ₐ[F] k) (w.asIdeal.under (𝓞 F)) w.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (k ≃ₐ[F] k)] at a b
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal (k ≃ₐ[F] k)] at a
  refine ⟨h1.trans a.symm, fun h => ?_⟩
  rw [h1, ← b, h, Subgroup.card_bot, one_mul, h2]

theorem pull (hS : LocalCorrespondence.LocalDataNonempty) {x y : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (d : x.K) (f : y.K →+* x.K) (hf : Continuous f)
    (h : ∀ z, ∃ a, D.ψ z = D.ψ (d * f a)) : ∃ E : LocalCorrespondence.Ms y, IsCompactMeasureNormalized E ∧ ∀ a, E.ψ a = D.ψ (d * f a) := by
  obtain ⟨E, e1, e2⟩ := exists_measureData_normalized hS ((D.ψ.mulShift d).compAddMonoidHom f.toAddMonoidHom)
    (D.cont.comp (continuous_const.mul hf)) fun h0 => D.ne (AddChar.ext _ _ fun z =>
      let ⟨a, ha⟩ := h z; ha.trans (DFunLike.congr_fun h0 a))
  exact ⟨E, e2, fun a => DFunLike.congr_fun e1 a⟩

theorem exists_split_local_data (hS : LocalCorrespondence.LocalDataNonempty) (G : Glob F k) {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl k} {e : LocalCorrespondence.Ext (lf v) (lf w)} (he : e.Over)
    (h : e.deg = 1) (D : ∀ w : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (lf w)) : ∃ Q : QS G, Q.w = w ∧ IsCompactMeasureNormalized Q.Dy ∧ Q.D = D Q.w := by
  have hd : 2 * algebraMap k (lf w).K G.δ ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero _).2 G.δne)
  have hs : Function.Surjective e.f := by
    let _ := e.f.toAlgebra
    exact fun z => Algebra.mem_bot.1 ((Subalgebra.bot_eq_top_of_finrank_eq_one h).ge Algebra.mem_top)
  obtain ⟨Dy, y1, y2⟩ := pull hS (D w) (2 * algebraMap k (lf w).K G.δ) e.f e.cont fun z =>
    (((mul_left_surjective₀ hd).comp hs) z).imp fun _ h => congrArg _ h.symm
  obtain ⟨DF, -, f2⟩ := pull hS (D w) (2 * algebraMap k (lf w).K G.δ) (y := lf w) (.id _) continuous_id fun z =>
    (mul_left_surjective₀ hd z).imp fun _ h => congrArg _ h.symm
  obtain ⟨Dm, m⟩ := exists_neg (D w)
  exact ⟨⟨v, w, e, he, h, D w, Dy, y2, Dm, m, DF, f2⟩, rfl, y1, rfl⟩

theorem fix_two {A B : Type} [Field A] [Field B] (f : A →+* B) (h : letI := f.toAlgebra; Module.finrank A B = 2)
    (σ : B →+* B) (h1 : ∀ a, σ (f a) = f a) {d : B} (hd : σ d ≠ d) (z : B) : σ z = z ↔ z ∈ Set.range f := by
  let _ := f.toAlgebra
  refine ⟨fun hz => ?_, by rintro ⟨a, rfl⟩; exact h1 a⟩
  rcases (Subalgebra.isSimpleOrder_of_finrank h).eq_bot_or_eq_top
    (AlgHom.equalizer (⟨σ, h1⟩ : B →ₐ[A] B) (AlgHom.id A B)) with e | e
  · exact Algebra.mem_bot.1 (e.le hz)
  · exact (hd (e.ge Algebra.mem_top)).elim

theorem two_parts {B : Type} [Field B] [CharZero B] (σ : B →+* B) (h : ∀ z, σ (σ z) = z) {d : B} (d0 : d ≠ 0)
    (hd : σ d = -d) (z : B) : ∃ a b, σ a = a ∧ σ b = b ∧ z = a + d * b := by
  refine ⟨(z + σ z) / 2, (z - σ z) / 2 / d, ?_, ?_, ?_⟩
  · rw [map_div₀, map_add, h, map_ofNat, add_comm]
  · rw [map_div₀, map_div₀, map_sub, h, map_ofNat, hd]; field_simp; ring
  · field_simp; ring

theorem exists_inert_local_data (hS : LocalCorrespondence.LocalDataNonempty) (G : Glob F k) {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl k} {e : LocalCorrespondence.Ext (lf v) (lf w)} (he : e.Over)
    (h : e.deg = 2) (hq : (lf w).q = (lf v).q ^ 2) (D : ∀ w : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (lf w))
    (σ : (lf w).K ≃+* (lf w).K) (hc : Continuous σ)
    (hx : ∀ a : k, σ (algebraMap k (lf w).K a) = algebraMap k (lf w).K (G.c.σ a)) (ht : ∀ z, σ z = z → (D w).ψ z = 1) :
    ∃ Q : QL G, Q.w = w ∧ IsCompactMeasureNormalized Q.Dy ∧ Q.Dx = D Q.w := by
  have d0 : algebraMap k (lf w).K G.δ ≠ 0 := (map_ne_zero _).2 G.δne
  have hd : σ (algebraMap k (lf w).K G.δ) = -algebraMap k (lf w).K G.δ := by rw [hx, G.δσ, map_neg]
  have h1 : ∀ a, σ (e.f a) = e.f a := WeilDeligneTheory.F.dense_ext (v := v) (f := fun a => σ (e.f a)) (hc.comp e.cont) e.cont fun a => by
    show σ (e.f (algebraMap F _ a)) = e.f (algebraMap F _ a)
    rw [he a, hx, AlgEquiv.commutes]
  have h2 : ∀ a, σ (σ a) = a := WeilDeligneTheory.F.dense_ext (v := w) (f := fun a => σ (σ a)) (hc.comp hc) continuous_id fun a => by
    show σ (σ (algebraMap k (lf w).K a)) = algebraMap k (lf w).K a
    rw [hx, hx, G.c.inv]
  have fx := fix_two e.f h σ.toRingHom h1 (d := algebraMap k (lf w).K G.δ) fun h => d0 (CharZero.neg_eq_self_iff.1 (hd.symm.trans h))
  obtain ⟨Dy, y1, y2⟩ := pull hS (D w) (algebraMap k (lf w).K G.δ) e.f e.cont fun z => by
    obtain ⟨a, b, ha, hb, rfl⟩ := two_parts σ.toRingHom h2 d0 hd z
    obtain ⟨b, rfl⟩ := (fx b).1 hb
    exact ⟨b, by rw [AddChar.map_add_eq_mul, ht a ha, one_mul]⟩
  exact ⟨⟨v, w, e, he, h, hq, σ, hc, hx, fx, D w, Dy, fun a => ht _ (h1 a), y2⟩, rfl, y1, rfl⟩
end gen

open IsCMField
variable {k : Type} [Field k] [NumberField k] [IsCMField k]

variable (k) in
theorem exists_glob : ∃ G : Glob (maximalRealSubfield k) k, ∀ a, G.c.σ a = complexConj k a := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 (complexConj_ne_one k)
  refine ⟨⟨⟨complexConj k, complexConj_apply_apply k, fun x => ?_, complexConj_ne_one k⟩, complexConj k x - x, ?_,
    sub_ne_zero.2 hx⟩, fun _ => rfl⟩
  · rw [complexConj_eq_self_iff]; exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  · simp

theorem card_gal : Nat.card (k ≃ₐ[maximalRealSubfield k] k) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

theorem sub_bot {H : Subgroup (k ≃ₐ[maximalRealSubfield k] k)} (h : complexConj k ∉ H) : H = ⊥ := by
  have : Fact (Nat.card (k ≃ₐ[maximalRealSubfield k] k)).Prime := ⟨by rw [card_gal]; exact Nat.prime_two⟩
  exact H.eq_bot_or_eq_top_of_prime_card.resolve_right fun e => h (e.ge trivial)

theorem mem_conj (I : Ideal (𝓞 k)) (x : 𝓞 k) : x ∈ complexConj k • I ↔ complexConj k • x ∈ I := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    inv_eq_of_mul_eq_one_left (AlgEquiv.ext (complexConj_apply_apply k) : complexConj k * complexConj k = 1)]

theorem exists_split_local_data_of_cm (hS : LocalCorrespondence.LocalDataNonempty) (G : Glob (maximalRealSubfield k) k) {w : RamanujanSelberg.Pl k} (h : complexConj k • w.asIdeal ≠ w.asIdeal)
    (D : ∀ w : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (lf w)) : ∃ Q : QS G, Q.w = w ∧ IsCompactMeasureNormalized Q.Dy ∧ Q.D = D Q.w := by
  obtain ⟨e, he⟩ := hS.2.2 (maximalRealSubfield k) k w
  exact exists_split_local_data hS G he (by rw [(deg_stab he).1, sub_bot (H := MulAction.stabilizer _ w.asIdeal) h, Subgroup.card_bot]) D

theorem exists_inert_local_data_of_cm (hS : LocalCorrespondence.LocalDataNonempty) (G : Glob (maximalRealSubfield k) k) (hG : ∀ a, G.c.σ a = complexConj k a) {w : RamanujanSelberg.Pl k}
    (h : complexConj k • w.asIdeal = w.asIdeal) (hu : ∃ x y : 𝓞 k, (y : k) = complexConj k x ∧ y - x ∉ w.asIdeal)
    (D : ∀ w : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (lf w))
    (ht : ∀ σ : (lf w).K → (lf w).K, Continuous σ →
      (∀ a : k, σ (algebraMap k (lf w).K a) = algebraMap k (lf w).K (complexConj k a)) → ∀ z, σ z = z → (D w).ψ z = 1) :
    ∃ Q : QL G, Q.w = w ∧ IsCompactMeasureNormalized Q.Dy ∧ Q.Dx = D Q.w := by
  obtain ⟨e, he⟩ := hS.2.2 (maximalRealSubfield k) k w
  have d2 : e.deg = 2 := by
    have : MulAction.stabilizer (k ≃ₐ[maximalRealSubfield k] k) w.asIdeal = ⊤ := by
      rw [eq_top_iff, ← zpowers_complexConj_eq_top]; exact Subgroup.zpowers_le.2 h
    rw [(deg_stab he).1, this, Subgroup.card_top, card_gal]
  obtain ⟨σ, s1, s2⟩ := WeilDeligneTheory.F.PlaceLiesOverAlong₂.equiv (σ := (complexConj k).toRingEquiv) (v := w) (w := w)
    (Eq.trans (Ideal.ext fun x => (mem_conj w.asIdeal x).symm) h)
  refine exists_inert_local_data hS G he d2 ?_ D σ s1 (fun a => by rw [hG]; exact s2 a) (ht σ s1 s2)
  rw [← d2]
  refine (deg_stab he).2 (sub_bot fun hi => ?_)
  obtain ⟨x, y, a, b⟩ := hu
  obtain rfl : y = complexConj k • x := RingOfIntegers.ext a
  exact b (hi x)
end ArtinSoluble.X.A12.GlEx
