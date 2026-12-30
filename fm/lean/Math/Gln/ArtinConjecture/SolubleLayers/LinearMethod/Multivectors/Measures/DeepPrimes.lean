import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.FrobeniusSequences
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.ModulusOfContinuity
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Z Place Deep
variable {p : ℕ} [hp : Fact p.Prime] {L : LimitField p} {S : Set (Place p)} {G : ℕ → Subgroup GQ} {S' : ℕ → Set QPlace}
  {B : Base p} {e : B.PrimesAboveP L → ℕ → GQ}

theorem dec₀_mem (s : PadicAbsoluteGaloisGroup₂ p) : B.dec₀ s ∈ (ofQ p B.v₀).D := by
  simpa [Base.place, Base.dec_apply] using (B.mem_D (g := 1)).2 ⟨s, rfl⟩

theorem toAbsoluteGalois_dec_mem_decompositionGroup (s : PadicAbsoluteGaloisGroup₂ p) : toAbsoluteGalois p (B.dec₀ s) ∈ B.v₀.D := (bijOn_ofQ _).1.mapsTo (dec₀_mem s)

theorem ofSeq_decompositionEmbedding (e : ℕ → GQ) {s : ℕ → PadicAbsoluteGaloisGroup₂ p} {x} (h : Tendsto s NatHyperfilter (𝓝 x)) :
    ofSeq p (fun m => decompositionEmbedding₃ B (e m) (s m)) = B.dec (ofSeq p e) x := by
  rw [Base.dec_apply, tendsto_nhds_unique (((map_continuous B.dec₀).tendsto _).comp h)
    ((tendsto_ofAbsGaloisRat (.of_forall fun m => toAbsoluteGalois_dec_mem_decompositionGroup (B := B) (s m))).congr fun m => ofAbsGaloisRat_toGQ_of_mem_decomposition (dec₀_mem _)),
    ← map_inv, ← map_mul, ← map_mul]
  simp only [decompositionEmbedding_apply]; rfl

variable (B L) in
theorem exists_embSeq : ∃ e : B.PrimesAboveP L → ℕ → GQ, IsEmbSeq e := Classical.skolem.1 fun v : B.PrimesAboveP L => L.exists_ofSeq v.emb

namespace IsEmbSeq
variable (he : IsEmbSeq e) (hG : IsFieldSeq L.toSubgroup G)
include he hG

theorem conj_mem : ∀ᶠ m in NatHyperfilter, ∀ v, ∀ d ∈ B.v₀.D, (e v m)⁻¹ * d * e v m ∈ G m ↔ v.emb⁻¹ * ofAbsGaloisRat p d * v.emb ∈ L.toSubgroup :=
  eventually_all.2 fun v => (eventually_conj_mem hG B.v₀ (e v)).mono fun m h d hd => by
    rw [h d hd, ← Place.Aux.conj_iff (he v)]; simp [mul_assoc]

theorem eventually_decompositionEmbedding_mem_iff : ∀ᶠ m in NatHyperfilter, ∀ v s, decompositionEmbedding₃ B (e v m) s ∈ G m ↔ s ∈ v.K.fixingSubgroup :=
  (he.conj_mem hG).mono fun m h v s => by
    rw [decompositionEmbedding_apply, h v _ (toAbsoluteGalois_dec_mem_decompositionGroup s), ofAbsGaloisRat_toGQ_of_mem_decomposition (dec₀_mem s), B.fixingSubgroup_fld]; rfl

theorem isSetSeq (v) : IsSetSeq ((B.place v.emb).prime L) fun m => primeOf (G m) ((e v m)⁻¹ • B.v₀) := by
  have := hG.prime fun m => (e v m)⁻¹ • B.v₀
  rwa [← prime_eq_of_mem (v := B.place v.emb) ⟨_, he v, by simp [mul_smul, ofSeq_smul, Base.place, ofQ]⟩] at this

theorem inj : ∀ᶠ m in NatHyperfilter, ∀ v w, (e w m)⁻¹ • B.v₀ ∈ primeOf (G m) ((e v m)⁻¹ • B.v₀) → v = w :=
  eventually_all.2 fun v => eventually_all.2 fun w => los_eventually_imp fun h => .of_forall fun _ => by
    obtain ⟨g, hg, k⟩ := ((prime_eq_of_mem ((he.isSetSeq hG w _).2 (.of_forall fun _ => ⟨1, one_mem _, one_smul _ _⟩))).symm.trans
      (prime_eq_of_mem ((he.isSetSeq hG v _).2 h))).subset (mem_prime_self _ _)
    exact (B.isReps L).inj v w g hg k

theorem surj : ∀ᶠ m in NatHyperfilter, ∀ w : QPlace, w.char = p → ∃ v, w ∈ primeOf (G m) ((e v m)⁻¹ • B.v₀) := los_eventually_forall fun w h => by
  obtain ⟨v, k⟩ := (B.isReps L).surj (.ofSeq p w) ((char_ofSeq _).trans (Germ.coe_eq.2 h))
  exact ((he.isSetSeq hG v w).1 k).mono fun _ h => ⟨v, h⟩

theorem tends {χ : LimitFieldTwist L} {f} (h : Tends f (fn χ)) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ m in NatHyperfilter, ∀ (v : B.PrimesAboveP L) (s : v.K.fixingSubgroup), ∀ g ∈ G m,
    dist (f m (g * decompositionEmbedding₃ B (e v m) s)) (χ (B.loc L v.emb s) * f m g) < ε :=
  eventually_all.2 fun v => los fun s => los_eventually_forall fun g hg => by
    have : CompactSpace v.K.fixingSubgroup := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed v.K).isCompact
    have t := tendsto_ultralimit s
    obtain ⟨a, ha⟩ : ∃ a : L.toSubgroup, a = v.emb⁻¹ * ofSeq p (e v) := ⟨⟨_, he v⟩, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : L.toSubgroup, ofSeq p g = x := ⟨⟨_, (hG g).2 hg⟩, rfl⟩
    refine ((h (g * fun m => decompositionEmbedding₃ B (e v m) (s m)) (x * (a⁻¹ * B.loc L v.emb (ulim s) * a)) ?_).dist
      ((((fn (χ.comp (B.loc L v.emb))).continuous.tendsto _).comp t).mul (h g x hx))).eventually_lt_const ?_
    · rw [map_mul, ofSeq_decompositionEmbedding _ (tendsto_subtype_rng.1 t), hx]; simp [ha, Base.dec_apply, mul_assoc]
    · simpa [mul_comm] using ε0

end IsEmbSeq

theorem exists_deep_chars (hμ : HasMu L.toSubgroup) (hG : IsFieldSeq L.toSubgroup G) (he : IsEmbSeq e) {φ : L.toSubgroup} {U}
    (hU : Shrinks S φ U) (a b : ℕ → ℕ) : ∃ d, ∀ᶠ m in NatHyperfilter, ∃ q : Fin d → QPlace, AuxiliaryPlaces (U m) (b m) q ∧ ∃ k,
      ∀ ψ : L.toSubgroup →ₜ* Multiplicative ℤ_[p], ∃ F : GQ → Multiplicative (ZMod k), IsChar (G m) (plus (G m) {w | w.char = p} q) F ∧
        ∀ u : ∀ v : B.PrimesAboveP L, v.K.fixingSubgroup, ∏ v, F (decompositionEmbedding₃ B (e v m) (u v)) = 1 →
          (p : ℤ_[p]) ^ a m ∣ (∏ v : B.PrimesAboveP L, ψ (B.loc L v.emb (u v))).toAdd := by
  obtain ⟨ι, _, h⟩ := exists_gens hG
  refine ⟨p ^ Nat.card ι, ?_⟩
  filter_upwards [h, hμ.eventually hG, hU.deep, hU.subset hG, he.conj_mem hG, he.eventually_decompositionEmbedding_mem_iff hG, he.inj hG]
  rintro m ⟨K, hK, k, x, hx⟩ mu ⟨s, hs, s1⟩ sub cj dm inj
  rw [← k] at mu sub cj dm inj ⊢
  obtain ⟨c, c0, hc⟩ := exists_fixed (by have := B.seven_le; omega) hK (fun g hg => mu g ((FixedSeq.ofAbsGaloisRat_mem hK).2 hg)) hx
    ⟨_, sub s hs⟩ s1 (hU.isOpen m) (by simpa)
  obtain ⟨n, y, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (Nat.cast_ne_zero.2 c0) (PadicInt.irreducible_p (p := p))
  obtain ⟨q, q1, q2, ext⟩ := hc (n + a m) (b m)
  refine ⟨q, ⟨q1, fun j => (q2 j).1, fun j => (q2 j).2⟩, p ^ (n + a m), fun ψ => ?_⟩
  have mem (v : B.PrimesAboveP L) (g : ↥((ofQ p ((e v m)⁻¹ • B.v₀)).D ⊓ K.toSubgroup)) : MulAut.conj (v.emb⁻¹ * ofAbsGaloisRat p (e v m)) g.1 ∈ L.toSubgroup := by
    have r := ofAbsGaloisRat_toGQ_of_mem_decomposition g.2.1
    simpa [mul_assoc, r] using (cj v _ (QPlace.mem_D_smul.1 ((bijOn_ofQ _).1.mapsTo g.2.1))).1 (by simpa [mul_assoc, r] using g.2.2)
  obtain ⟨F, hF, val⟩ := ext _ (fun v => (e v m)⁻¹ • B.v₀) (fun _ => by simpa [Base.place, ofQ_mem_pPlaces] using B.place_mem 1)
    (fun v w g hg k => inj v w ⟨g, hg, k⟩) fun v => ψ.comp
      ⟨((MulAut.conj _).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ (mem v),
        ((IsTopologicalGroup.continuous_conj _).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨F, hF, fun u hu => ?_⟩
  have (v : B.PrimesAboveP L) : F (decompositionEmbedding₃ B (e v m) (u v)) = ArtinSoluble.Aux.red p _ (ψ (B.loc L v.emb (u v)) ^ c) := by
    refine (val v _ ⟨ofAbsGaloisRat_mem_D_ofQ.2 (QPlace.mem_D_smul.2 ?_), (dm v _).2 (u v).2⟩).trans
      (congr_arg (fun g => ArtinSoluble.Aux.red p _ (ψ g ^ c)) (Subtype.ext ?_))
    · simpa [decompositionEmbedding_apply, mul_assoc] using toAbsoluteGalois_dec_mem_decompositionGroup (B := B) (u v)
    · show MulAut.conj _ (ofAbsGaloisRat p _) = _
      simp [decompositionEmbedding_apply, mul_assoc, Base.dec_apply, ofAbsGaloisRat_toGQ_of_mem_decomposition (dec₀_mem (B := B) (u v))]
  simp only [this] at hu
  rw [← map_prod, Finset.prod_pow] at hu
  have d : _ ∣ Multiplicative.toAdd (_ ^ c) := ArtinSoluble.Aux.toZModPow_eq_zero.1 hu
  rwa [toAdd_pow, nsmul_eq_mul, hn, mul_assoc, Units.dvd_mul_left, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at d

theorem exists_deep (hμ : HasMu L.toSubgroup) (hG : IsFieldSeq L.toSubgroup G) (hS : IsLevel L.toSubgroup S) (hS' : IsSetSeq S S')
    (he : IsEmbSeq e) {T} {φ : L.toSubgroup} {U} (hU : Shrinks T φ U) {ρ : ℕ → ℝ} (ρ0 : ∀ m, 0 < ρ m) (b : ℕ → ℕ) :
    ∃ (d : ℕ) (q : ℕ → Fin d → QPlace), (∀ᶠ m in NatHyperfilter, AuxiliaryPlaces (U m) (b m) (q m)) ∧ ∀ χ : LimitFieldTwist L, UnrOut S χ → ∃ f, Tends f (fn χ) ∧
      ∀ᶠ m in NatHyperfilter, Almost B (G m) (plus (G m) (S' m) (q m)) (e · m) (fun v => χ.comp (B.loc L v.emb)) (ρ m) (f m) := by
  have tp := tendsto_pow_atTop_nhds_zero_of_lt_one (Pow.inv_p_pos p).le (Pow.inv_p_lt p)
  choose a ha using fun m : ℕ => ((tp.const_mul (m : ℝ)).eventually_le_const (u := ρ m) (by simpa using ρ0 m)).exists
  obtain ⟨d, h⟩ := exists_deep_chars hμ hG he hU a b
  obtain ⟨q, hq⟩ := h.choice
  refine ⟨d, q, hq.mono fun _ h => h.1, fun χ hχ => ?_⟩
  obtain ⟨r, ψ, lip⟩ := exists_lip hS
  obtain ⟨C, hC⟩ := lip χ hχ
  obtain ⟨f₀, t, isFn, vals⟩ := exists_tends (isLimFn_twist hχ) hG hS'
  have key (n : ℕ) : ∀ᶠ m in NatHyperfilter, ∃ f : GQ → ℂ_[p], (∀ g, dist (f g) (f₀ m g) < (p : ℝ)⁻¹ ^ n) ∧
      Almost B (G m) (plus (G m) (S' m) (q m)) (e · m) (fun v => χ.comp (B.loc L v.emb)) (ρ m) f := by
    have p0 := hp.out.pos
    have ε0 : 0 < min 1 (min ((p : ℝ)⁻¹ ^ n) (2 * p : ℝ)⁻¹) := by positivity
    filter_upwards [hq, isFn, he.tends hG t ε0, he.eventually_decompositionEmbedding_mem_iff hG,
      Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C),
      IsSetSeq.subset (S' := fun _ => {w | w.char = p}) (fun v => (Eq.congr_left (char_ofSeq _)).trans Germ.coe_eq) hS' hS.pPlaces_subset]
    rintro m ⟨-, k, hF⟩ isFn hε dm (hm : C ≤ m) sub
    choose F hF ker using fun j => hF (ψ j)
    refine (exists_fn (G := G m) (S := plus (G m) (S' m) (q m)) (D := fun v : B.PrimesAboveP L => v.K.fixingSubgroup) (ρ := ρ m) (f := f₀ m)
      (fun v => (decompositionEmbedding₃ B (e v m)).toMonoidHom.comp (Subgroup.subtype _)) (fun v u => (dm v _).2 u.2)
      (fun v => (Units.coeHom _).comp (χ.comp (B.loc L v.emb)).toMonoidHom) (fun _ _ => norm_twist χ _)
      { isFn with unr := fun v h => isFn.unr v (mt Or.inl h) } (fun g => (vals m g).elim fun _ h => h ▸ norm_twist χ _)
      (F := fun g j => F j g) ⟨continuousOn_pi.2 fun j => (hF j).cont, funext fun j => (hF j).one,
        fun x hx y hy => funext fun j => (hF j).mul x hx y hy,
        fun v hv i hi k => funext fun j => (hF j).unr v (mt (Or.imp_left (sub ·)) hv) i hi k⟩
      ε0 (min_le_left _ _) hε fun u h1 h2 => ?_).imp fun f h => ⟨fun g => (h.1 g).trans_le (by simp), h.2.1, h.2.2.1, h.2.2.2⟩
    obtain ⟨g, hg⟩ : ∃ g, ∀ {M : Type} [CommMonoid M] (α : L.toSubgroup →* M), α g = ∏ v : B.PrimesAboveP L, α (B.loc L v.emb (u v)) :=
      ⟨(Finset.univ.toList.map fun v : B.PrimesAboveP L => B.loc L v.emb (u v)).prod, fun α => by simp [map_list_prod]⟩
    have := hC (a m) g
    rw [← dist_eq_norm, show (χ g : ℂ_[p]) = _ from hg ((Units.coeHom _).comp χ.toMonoidHom)] at this
    refine (this (h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) fun j => ?_).trans (le_trans (by gcongr) (ha m))
    rw [show ψ j g = _ from hg (ψ j).toMonoidHom]
    exact ker j u ((Finset.prod_apply j _ _).symm.trans (congr_fun h2 j))
  choose f hf using fun n => (key n).choice
  obtain ⟨j, hj⟩ := Ultra.exists_diag hf
  refine ⟨fun m => f (j m) m, fun s g k => (t s g k).congr_dist ?_, (hj 0).mono fun _ h => h.2.2⟩
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg) ((hj 0).mono fun m h => (dist_comm _ _).trans_le (h.2.1 _).le)
    (tp.comp (tendsto_atTop.2 fun n => (hj n).mono fun _ h => h.1))

end ArtinSoluble.L.Multivectors
