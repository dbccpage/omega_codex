import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Embedding.GrunwaldWang
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
noncomputable section
namespace ArtinAllFields.EF.MC.CentralEmbeddingProblem
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual Function Gal
open BaseChange₃.UnitsAndCharacters (PP tr mu isDual)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev} {w : Place p} {M R : Type} [Monoid M]

theorem σ_ne_zero {K : Fld E} (l : F ≤ K) {g : K.G} (m : ↑g ∈ F.G) (h : K.σ g ≠ 0) : F.σ ⟨g, m⟩ ≠ 0 := by
  obtain ⟨n, e, hn⟩ := K.q_spec'
  obtain ⟨n', e', hn'⟩ := F.q_spec'
  simp only [Ne, Fld.σ_eq_zero_iff, e, e', Nat.cast_pow] at h ⊢
  exact mt (mul_dvd_mul_right (pow_dvd_pow _ ((hn' n).1 fun g hg => (hn n).2 le_rfl g (l hg))) _).trans h

theorem isBase_of_le {K : Fld E} {N A} (h : K.IsBase N A) (l : F ≤ K) (f : F.F1) (s : ∀ w ∈ pPlaces p, w.Split K.G F.G) : F.IsBase N A := by
  have d : F.d = F.G.relIndex K.G * K.d := (Subgroup.relIndex_mul_relIndex F.G K.G _ l K.le).symm
  have loc (w) (hw : w ∈ pPlaces p) : w.locDeg F.G = Place.locDeg K.G w := by rw [Fld.locDeg_of_le l, Subgroup.relIndex_eq_one.2 (s w hw), one_mul]
  have deg {B} (b : IsPrimeSet K.G B) := Fld.degOn_of_le l (B := A ∩ B)
    ⟨fun g hg w => And.imp (h.stable g hg w) (b.stable g hg w), b.finite.subset (Set.image_mono Set.inter_subset_right)⟩
  have P := deg (E.isPrimeSet_P K.le)
  refine ⟨f, fun w hw => loc w hw ▸ h.deg_ge w hw, fun w hw => ?_, h.subset, h.stable.mono l, by rw [P, deg (E.isPrimeSet_conjugatePlaces K.le), h.half_eq], ?_, ?_⟩
  · rw [loc w hw, d]; exact (h.deg_le w hw).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero))
  · rw [P, d]; nlinarith [Nat.mul_le_mul_left (F.G.relIndex K.G) h.half_ge]
  · rw [P, d]; nlinarith [Nat.mul_le_mul_left (F.G.relIndex K.G) h.half_le]

theorem tame_cyclic (hF : IsFixedField F.G) (hS : ∀ w ∈ S, w.IsFixed) (f : F.G →* M) (c : IsLocallyConstant f) (un : ∀ g ∈ inertiaOff F.G S.set, f g = 1)
    (hw : w ∈ tames S) (pg : ∀ g : F.G, ↑g ∈ w.I → ∃ e, f g ^ p ^ e = 1) : ∃ t : F.G, ↑t ∈ w.I ∧ ∀ g : F.G, ↑g ∈ w.I → ∃ k : ℕ, f g = f (t ^ k) := by
  obtain ⟨U, o, hU⟩ := exists_open hF hS f c un
  obtain ⟨v, ch, -, -, bij, -⟩ := (hS w hw.1).exists_qPlace
  obtain ⟨N, hN, eN⟩ := GQ.exists_field o
  obtain ⟨e, he, H⟩ := FrobeniusInertiaGalois₂.wild v.isMaximal v.char_prime v.char_mem N
  have e0 := FrobeniusInertiaGalois₂.cop_pos v.char_prime he
  have := NeZero.of_pos e0
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : ArtinSoluble.Qb) e0
  have z0 := FrobeniusInertiaGalois₂.root_ne v.char_prime e0 hz
  let θ : w.I.subgroupOf F.G →* ArtinSoluble.Qb := ⟨⟨fun g => toAbsoluteGalois p g.1.1 z / z, by simp [z0]⟩, fun a b => by
    have := QPlace.apply_root_of_mem_I (bij.1 (show a.1.1 ∈ w.I from a.2)) he (FrobeniusInertiaGalois₂.ratio_pow (g := toAbsoluteGalois p b.1.1) v.char_prime hz)
    simp only [Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply]
    rw [← this, map_div₀, div_mul_div_cancel₀' (by simpa)]⟩
  have : Finite θ.toHomUnits.range := Finite.of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity e ArtinSoluble.Qb) (by
    rintro _ ⟨g, rfl⟩; exact Units.ext (FrobeniusInertiaGalois₂.ratio_pow v.char_prime hz)))
  obtain ⟨⟨_, t, rfl⟩, gen⟩ := IsCyclic.exists_monoid_generator (α := θ.toHomUnits.range)
  refine ⟨t, t.2, fun g hg => (gen ⟨_, ⟨g, hg⟩, rfl⟩).imp fun k hk => ?_⟩
  obtain ⟨a, a1, rfl⟩ : ∃ a, θ a = 1 ∧ t.1 ^ k * a.1 = g := ⟨(t ^ k)⁻¹ * ⟨g, hg⟩, by
    rw [map_mul, ← show θ t ^ k = θ ⟨g, hg⟩ from congrArg (·.1.1) hk, ← map_pow, ← map_mul, inv_mul_cancel, map_one], by simp⟩
  obtain ⟨i, hi⟩ := H z hz _ (bij.1 (show a.1.1 ∈ w.I from a.2)) (eq_of_div_eq_one a1)
  obtain ⟨_, h1⟩ := hU (a.1.1 ^ v.char ^ i) (by rw [map_pow]; exact eN ▸ hi)
  obtain ⟨j, h2⟩ := pg a a.2
  rw [map_mul, (pow_eq_one_iff_of_coprime (Nat.coprime_pow_primes i j v.char_prime hp.out fun h => hw.2 (ch.trans (congrArg _ h)))).1 ⟨(map_pow f _ _).symm.trans h1, h2⟩, mul_one]

theorem tame_step (hF : IsFixedField F.G) (hS : ∀ w ∈ S, w.IsFixed) (f : F.G →* M) (c : IsLocallyConstant f) (un : ∀ g ∈ inertiaOff F.G S.set, f g = 1)
    (hw : w ∈ tames S) {ψ} (hψ : ψ ∈ S.homs (ZMod p)) (ram : ∃ g : F.G, ↑g ∈ w.I ∧ ψ g ≠ 0) {e : ℕ} (pg : ∀ g : F.G, ↑g ∈ w.I → f (g ^ p ^ (e + 1)) = 1)
    (g : F.G) (hg : ↑g ∈ w.I) (z : ψ g = 0) : f (g ^ p ^ e) = 1 := by
  obtain ⟨t, ht, gen⟩ := tame_cyclic hF hS (f.prod (toHom hψ)) (c.prodMk (homs_const hψ)) (fun g h => Prod.ext (un g h) (homs_unr hψ h)) hw
    fun g h => ⟨e + 1, (map_pow _ _ _).symm.trans (Prod.ext (pg g h) (show ψ _ = 0 by simp [homs_pow hψ]))⟩
  replace gen (g : F.G) (h : ↑g ∈ w.I) : ∃ k : ℕ, f g = f (t ^ k) ∧ ψ g = k * ψ t :=
    (gen g h).imp fun k h => ⟨congrArg Prod.fst h, (congrArg (·.2.toAdd) h).trans (homs_pow hψ t k)⟩
  obtain ⟨a, ha, ne⟩ := ram
  obtain ⟨_, -, h⟩ := gen a ha
  obtain ⟨k, h1, h2⟩ := gen g hg
  obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff k p).1 ((mul_eq_zero.1 (h2 ▸ z)).resolve_right (right_ne_zero_of_mul (h ▸ ne)))
  rw [map_pow, h1, ← map_pow, pow_mul', ← pow_mul, ← pow_succ']
  exact pg _ (pow_mem ht k)

theorem image_class (f : F.G →* M) (c : IsLocallyConstant f) (pg : ∀ g, ∃ e : ℕ, f (g ^ p ^ e) = 1) {a : F.G} (ha : ↑a ∈ w.D) (ne : f a ≠ 1) :
    ∃ η ∈ Z1 (tr F p) w.D, (∃ g : F.G, ↑g ∈ w.D ∧ η g ≠ 0) ∧ ∀ g : F.G, ↑g ∈ w.D → f g = 1 → η g = 0 := by
  have := Subgroup.quotient_finite_of_isOpen f.ker (c.isOpen_fiber 1)
  have : f.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨U, le, _, ix⟩ := Cheb.exists_index_prime (p := p) (f.ker.subgroupOf (w.D.subgroupOf F.G)) _ (fun g => pg g) le_rfl fun h => ne (Subgroup.subgroupOf_eq_top.1 h ha)
  have e : _ ⧸ U ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq ix (by simp)
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_mono le ((c.isOpen_fiber 1).preimage continuous_subtype_val))
  obtain ⟨η, sm, h⟩ := exists_ext (w := w) (F := F) ((IsLocallyConstant.of_discrete fun g => (e g).toAdd).comp_continuous (QuotientGroup.continuous_mk (N := U)))
  obtain ⟨g, hg⟩ := SetLike.exists_not_mem_of_ne_top U fun h => hp.out.ne_one (ix.symm.trans (Subgroup.index_eq_one.2 h))
  refine ⟨η, ⟨sm, fun a b ha hb => ?_⟩, ⟨g, g.2, by simpa [h]⟩, fun g hg k => (h ⟨g, hg⟩).trans (by simpa using le (x := ⟨g, hg⟩) k)⟩
  lift a to w.D.subgroupOf F.G using ha
  lift b to w.D.subgroupOf F.G using hb
  rw [← Subgroup.coe_mul, h, h, h]; simp

def IsWildPlaceClass (f : F.G →* M) (ψ : F.G → ZMod p) (w : Place p) : Prop := (∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ f g = 1 ∧ ψ g = 0) ∧ (∃ g : F.G, ↑g ∈ w.D ∧ ψ g ≠ 0) ∧
  ((∀ g : F.G, ↑g ∈ w.D → f g = 1) ∨ ∀ g : F.G, ↑g ∈ w.D → f g = 1 → ψ g = 0)

theorem exists_wildPlaceClass (hF : IsFixedField F.G) (f : F.G →* M) (c : IsLocallyConstant f) (pg : ∀ g, ∃ e : ℕ, f (g ^ p ^ e) = 1)
    (thin : ∀ w ∈ pPlaces p, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ f g = 1) (k : F.G) (k1 : f k = 1) (hk : ∃ w ∈ pPlaces p, ↑k ∈ w.D) :
    ∃ T, Mod (wildLev F) T ∧ ∃ ψ ∈ T.homs (ZMod p), ψ k = 0 ∧ ∀ w ∈ pPlaces p, IsWildPlaceClass f ψ w := by
  have cj (a g) : f (a * g * a⁻¹) = 1 ↔ f g = 1 := f.normal_ker.mem_comm_iff.trans (by rw [inv_mul_cancel_left]; rfl)
  obtain ⟨u, hu, hk⟩ := hk
  obtain ⟨u', b, eb⟩ := exists_prime (S := wildLev F) hu
  have loc (v : (wildLev F).primes) : ∃ η ∈ Z1 (tr F p) v.1.place.D, (↑(b * k * b⁻¹) ∈ v.1.place.D → η (b * k * b⁻¹) = 0) ∧ IsWildPlaceClass f η v.1.place := by
    have wd : v.1.place ∈ pPlaces p := (wildLev F).mem_primes.1 v.2
    obtain ⟨g, g1, g2, g3⟩ := thin _ wd
    by_cases! h : ∀ g : F.G, ↑g ∈ v.1.place.D → f g = 1
    · obtain ⟨η, m, z, ne⟩ := exists_killing v.1.place ![b * k * b⁻¹, g] (by
        have : v.1.place.locDeg F.G ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
        rw [pDeg, if_pos wd]; omega)
      exact ⟨η, m, fun _ => z 0, ⟨g, g1, g2, g3, z 1⟩, ne, .inl h⟩
    obtain ⟨a, ha, ne⟩ := h
    obtain ⟨η, m, ne, z⟩ := image_class f c pg ha ne
    exact ⟨η, m, fun h => z _ h ((cj _ _).2 k1), ⟨g, g1, g2, g3, z g g1 g3⟩, ne, .inr z⟩
  choose η m z nm using loc
  obtain ⟨T, hT, ψ, hψ, loc⟩ := wang hF (fun _ h => ⟨p, h⟩) m
  have hk : ↑(b * k * b⁻¹) ∈ u'.1.place.D := eb ▸ Place.conj_mem_D_smul.2 hk
  refine ⟨T, hT, ψ, hψ, by rw [← homs_conj hψ b, loc u' _ hk, z _ hk], fun w hw => ?_⟩
  obtain ⟨v, a, e⟩ := exists_prime (S := wildLev F) hw
  have mem {g : F.G} : ↑(a * g * a⁻¹) ∈ v.1.place.D ↔ ↑g ∈ w.D := e ▸ Place.conj_mem_D_smul
  have l {g} (h) := (homs_conj hψ a g).symm.trans (loc v _ h)
  obtain ⟨h1, h2, h3⟩ := nm v
  obtain ⟨g, g1, g2, g3, g4⟩ := (MulAut.conj a).surjective.exists.1 h1
  obtain ⟨x, x1, x2⟩ := (MulAut.conj a).surjective.exists.1 h2
  exact ⟨⟨g, mem.1 g1, (homs_conj T.σ_mem a g).symm.trans_ne g2, (cj a g).1 g3, (l g1).trans g4⟩, ⟨x, mem.1 x1, (l x1).trans_ne x2⟩,
    h3.imp (fun h g m => (cj a g).1 (h _ (mem.2 m))) fun h g m o => (l (mem.2 m)).trans (h _ (mem.2 m) ((cj a g).2 o))⟩

open IsLocalRing
variable [CommRing R] [CA.IsCNL R] {n e : ℕ} {P : Rep p n R} {N : Set (Place p)} (h : IsRep E F.G N P) {𝔞 : Ideal R}

theorem omul_apply_mem_ideal_mul {t} {x y : Gal.Mat n R} {I J : Ideal R} (a : ∀ i k, x i k ∈ I) (b : ∀ i k, y i k ∈ J) (i k) : triangularAlgebraMul t x y i k ∈ I * J :=
  by rw [orderMul_apply]; exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_mul (I.mul_mem_left _ (a _ _)) (b _ _)

theorem eq_one_of_forall_dies_pow {g} (d : ∀ e, P.IsOneMod (maximalIdeal R ^ e) g) : P.x g = 1 := sub_eq_zero.1 (Matrix.ext fun i k =>
  ((maximalIdeal R).iInf_pow_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top').le (Ideal.mem_iInf.2 fun e => d e i k))

include h

theorem x_one : P.x 1 = 1 := eq_one_of_forall_dies_pow fun e => by
  have m := h.mul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at m
  have : -triangularAlgebraMul P.t (P.x 1 - 1) (P.x 1 - 1) = P.x 1 - 1 := (Ot.of P.t).injective (by
    simp only [map_neg, Ot.of_algebraMul, map_sub, Ot.of_one, mul_sub, sub_mul]; rw [← Ot.of_algebraMul, ← m]; simp)
  induction e with
  | zero => simp [Rep.IsOneMod]
  | succ e ih => intro i k; rw [← this]; exact neg_mem (omul_apply_mem_ideal_mul ih (h.x_mem 1 (one_mem _)) i k)

variable (𝔞) in
def red : F.G →* Ot (Ideal.Quotient.mk 𝔞 ∘ P.t) :=
  ⟨⟨fun g => Ot.of _ ((P.x g).map (Ideal.Quotient.mk 𝔞)), by simp [x_one h]⟩, fun a b => by simp [h.mul a a.2 b b.2, map_orderMul]⟩

theorem red_eq {a b} : red h 𝔞 a = red h 𝔞 b ↔ ∀ i k, P.x a i k - P.x b i k ∈ 𝔞 :=
  (Ot.of _).injective.eq_iff.trans (Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => Ideal.Quotient.eq))

theorem red_eq_one {g} : red h 𝔞 g = 1 ↔ P.IsOneMod 𝔞 g := by rw [← (red h 𝔞).map_one, red_eq, Subgroup.coe_one, x_one h]; rfl

theorem red_of_one {g : F.G} (o : P.x g = 1) : red h 𝔞 g = 1 := by simp [red_eq_one, Rep.IsOneMod, o]

theorem red_const (op : maximalIdeal R ^ e ≤ 𝔞) : IsLocallyConstant (red h 𝔞) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  simp only [red_eq, Filter.eventually_all]
  exact fun i k => (isCont_self_iff.1 (h.cont i k) e g).mono fun _ m => op m

theorem dies_maximalIdeal_pow_pow_prime_pow (pm : (p : R) ∈ maximalIdeal R) {g} (hg : g ∈ F.G) (e : ℕ) : P.IsOneMod (maximalIdeal R ^ e) (g ^ p ^ e) := by
  induction e with
  | zero => simp [Rep.IsOneMod]
  | succ e ih =>
  rw [pow_succ p, pow_mul]
  replace hg := pow_mem hg (p ^ e)
  generalize g ^ p ^ e = g at hg ih
  intro i k
  have l (m : ℕ) : (P.x (g ^ m) - 1) i k - (P.x g - 1) i k * m ∈ maximalIdeal R ^ e * maximalIdeal R := by
    induction m with
    | zero => simp [x_one h]
    | succ m l =>
      have : P.x (g ^ (m + 1)) - 1 = triangularAlgebraMul P.t (P.x g - 1) (P.x (g ^ m) - 1) + (P.x g - 1) + (P.x (g ^ m) - 1) := (Ot.of P.t).injective (by
        simp only [pow_succ', h.mul g hg _ (pow_mem hg m), map_add, map_sub, Ot.of_algebraMul, Ot.of_one]; noncomm_ring)
      rw [this]
      convert add_mem l (omul_apply_mem_ideal_mul (t := P.t) ih (h.x_mem _ (pow_mem hg m)) i k) using 1
      simp only [Matrix.add_apply, Nat.cast_succ]; ring
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_mul (ih i k) pm)).1 (l p)

end ArtinAllFields.EF.MC.CentralEmbeddingProblem
