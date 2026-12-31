import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Tower02
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LocalLines
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
open ArtinSoluble Gal ArtinSoluble.CA PadicInt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {r : ℕ} {A B : Type} [CommRing A] [CommRing B]

def toHom {η : F.G → A} (h : η ∈ S.homs A) : F.G →* Multiplicative A := .mk' (fun g => .ofAdd (η g)) h.1
theorem homs_map {η : F.G → A} (h : η ∈ S.homs A) (f : A →+* B) : (fun g => f (η g)) ∈ S.homs B := ⟨by simp [h.1], fun g m => by simp [h.2 g m]⟩
theorem homs_le {η : F.G → A} (h : η ∈ S.homs A) {T} (l : S ≤ T) : η ∈ T.homs A := ⟨h.1, fun g m => h.2 g (S.clKer_anti l m)⟩
theorem homs_unr {η : F.G → A} (h : η ∈ S.homs A) {g} (m : g ∈ inertiaOff F.G S.set) : η g = 0 := m.elim fun w k => h.2 g (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w k.1 k.2)
theorem homs_tors {η} (h : η ∈ S.homs ℤ_[p]) {v : F.Prime} (w : Wild v) {g} (t : g ∈ Tors v) : η g = 0 := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
  rw [e, ← S.artin_loc (S.isLevel.2 w) g t.1, S.loc_place]
  exact (f.isOfFinOrder (S.art.toMonoidHom.isOfFinOrder ((S.incl v).toMonoidHom.isOfFinOrder t.2))).eq_one'

variable (S) in
structure IsBasis (b : Fin r → F.G) (π : Fin r → F.G → ℤ_[p]) : Prop where
  mem : ∀ m, π m ∈ S.homs ℤ_[p]
  dual : ∀ m m', π m (b m') = if m = m' then 1 else 0
  gen : ∀ (U : Subgroup F.G) (a : ℕ), clKer F.G S.set ≤ U → (∀ g, g ^ p ^ a ∈ U) → (∀ v, Wild v → ∀ g ∈ Tors v, g ∈ U) → (∀ m, b m ∈ U) → ∀ g, g ∈ U

theorem exists_basis (hF : F.F1) (hS : S.L1) (hd : S.IsDeep) : ∃ (r : ℕ) (b : Fin r → F.G) (π : _), IsBasis S b π := by
  obtain ⟨r, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) (G := S.LevelClassGroup)
  have su : Function.Surjective S.toCl := toCl_surjective _ _
  choose b hb using fun m => su (e.symm (1, .ofAdd (Pi.single m 1)))
  refine ⟨r, b, fun m g => (e (S.toCl g)).2.toAdd m, fun m => ⟨by simp, fun g h => by simp [show S.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 h]⟩,
    by simp [hb, Pi.single_apply], fun U a le pw t mb g => ?_⟩
  suffices ∀ c, c ∈ U.map S.toCl.toMonoidHom from (this (S.toCl g)).elim fun u h => (U.mul_mem_cancel_left (inv_mem h.1)).1 (le (QuotientGroup.eq.1 h.2))
  refine e.symm.surjective.forall.2 fun c => ?_
  choose y hy using fun m => Ideal.mem_span_singleton.1 ((c.2.toAdd m).appr_spec a)
  have : c = (c.1, 1) * (∏ m, (1, .ofAdd (Pi.single m 1)) ^ (c.2.toAdd m).appr a) * (1, .ofAdd y) ^ p ^ a :=
    Prod.ext (by simp [Prod.fst_prod]) (Multiplicative.toAdd.injective (funext fun m => by simp [Prod.snd_prod, ← hy, Pi.single_apply]))
  obtain ⟨u, hu⟩ := su (e.symm (1, .ofAdd y))
  rw [this, map_mul, map_mul, he, map_prod, map_pow, ← hu, ← map_pow]
  exact mul_mem (mul_mem (FlagPathCongruence.torsion_le (U := U.map S.toCl.toMonoidHom) hF hS hd (fun v w g m => ⟨g, t v w g m, rfl⟩) c.1.2)
    (prod_mem fun m _ => by rw [map_pow]; exact Subgroup.pow_mem _ (Subgroup.mem_map.2 ⟨_, mb m, hb m⟩) _)) ⟨_, pw u, rfl⟩

theorem exists_gamma (hF : F.F1) {a} (h : a ∈ S.homs (ZMod p)) (triv : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → a g = 0) {s} (ne : a s ≠ 0) : ∃ g, F.ε g = 1 ∧ a g ≠ 0 := by
  obtain ⟨c, m, su, red, z, -⟩ := F.exists_cyc
  obtain ⟨d, md, nd⟩ := hF _ E.v_mem
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (-F.σ s / F.σ d)
  have : c s + k * c d ∈ RingHom.ker toZMod := by simp [red, hk, nd]
  rw [ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨y, e⟩ := this
  obtain ⟨u, hu⟩ := su (-y)
  have pw {A : Type} [CommRing A] {η : F.G → A} (h : η ∈ S.homs A) (g) (k : ℕ) : η (g ^ k) = k • η g := (toHom h).map_pow g k
  exact ⟨s * d ^ k * u ^ p, (z _).1 (by simp [(m S).1, pw (m S), e, hu]), by simpa [h.1, pw h, triv _ E.v_mem d md]⟩

structure IsLift {i : ℕ} (S : F.Lev) (α : F.G → ZMod (p ^ i)) (β : F.G → ℤ_[p]) : Prop where
  mem : β ∈ S.homs ℤ_[p]
  red : ∀ g, toZModPow i (β g) = α g
  wild : ∀ v, Wild v → ∀ g ∈ Dec v, β g = 0
  deep : ∀ v, Deep v → β (tau v) = 0 ∨ IsUnit (β (frob v))

theorem exists_isLift (hF : F.F1) (dp : S.IsDeep) {i : ℕ} {α} (hα : α ∈ (wildLev F).homs (ZMod (p ^ i))) (triv : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → α g = 0)
    (onto : α = 0 ∨ Function.Surjective α) : ∃ T ≥ S, T.IsDeep ∧ T.L1 ∧ ∃ β, IsLift T α β := by
  obtain ⟨S, le, dp, -, l1⟩ := isFrobeniusDense_univ.exists_level dp eventually_L1
  by_cases z : α = 0
  · exact ⟨S, le, dp, l1 S le_rfl dp, 0, zero_mem _, by simp [z], by simp, by simp⟩
  have i0 : i ≠ 0 := by rintro rfl; exact z (funext fun _ => Subsingleton.elim (α := ZMod 1) _ _)
  have mα := homs_le hα (wildLev_le S)
  obtain ⟨β, mβ, red⟩ : ∃ β ∈ S.homs ℤ_[p], ∀ g, toZModPow i (β g) = α g := by
    obtain ⟨r, b, π, B⟩ := exists_basis hF (l1 S le_rfl dp) dp
    obtain ⟨β, m, e⟩ : ∃ β ∈ S.homs ℤ_[p], ∀ m, toZModPow i (β (b m)) = α (b m) :=
      ⟨∑ m, (α (b m)).val • π m, sum_mem fun m _ => nsmul_mem (B.mem m) _, fun m => by simp [B.dual, -ZMod.natCast_val, ZMod.natCast_zmod_val]⟩
    have m' := homs_map m (toZModPow i)
    have ex (x : Multiplicative (ZMod (p ^ i))) : x ^ p ^ i = 1 := by simpa using pow_card_eq_one (x := x)
    exact ⟨β, m, B.gen ((toHom m').eqLocus (toHom mα)) i (fun g h => (m'.2 g h).trans (mα.2 g h).symm) (fun g => show toHom m' _ = toHom mα _ by simp only [map_pow, ex])
      (fun v w g t => show toZModPow i (β g) = α g by rw [homs_tors m w t, triv _ w g t.1, map_zero]) e⟩
  let ρ := ZMod.castHom (dvd_pow_self p i0) (ZMod p)
  have ma := homs_map mα ρ
  obtain ⟨s, hs⟩ := onto.resolve_left z 1
  obtain ⟨s, s1, s2⟩ := exists_gamma hF ma (fun w m g d => by simp only [triv w m g d, map_zero]) (s := s) (by simp [hs])
  obtain ⟨T, lT, new, H⟩ := BaseChange₃.LocalLines.exists_homs S Filter.univ_mem (fun g => ρ (α g) ≠ 0) fun a m g g1 g2 => by
    by_cases x : a s = 0; swap
    · exact ⟨s, s1, x, s2⟩
    by_cases y : ρ (α g) = 0; swap
    · exact ⟨g, g1, g2, y⟩
    exact ⟨g * s, by simp [g1, s1], by rwa [m.1, x, add_zero], by rwa [mα.1, map_add, y, zero_add]⟩
  have dT : T.IsDeep := fun w m => (em (w ∈ S)).elim (dp w) fun h => .inr (new w m h).2.1
  have (g) (h : α g = 0) : ∃ y, β g = (p : ℤ_[p]) ^ i * y := Ideal.mem_span_singleton.1 ((ker_toZModPow i).le ((red g).trans h))
  choose! y hy using this
  have inj := mul_right_injective₀ (pow_ne_zero i (NeZero.natCast_ne p ℤ_[p]))
  have τI {v : F.Prime} (d : Deep v) := (isTau_tau d.not_wild).1.1.1
  have (v : F.Prime) : ∃ f : Dec v → ℤ_[p], (∀ g h, f (g * h) = f g + f h) ∧ Continuous f ∧ ∀ g : Dec v, Wild v ∨ Deep v ∧ g.1 = tau v → β g = (p : ℤ_[p]) ^ i * f g := by
    by_cases w : Wild v
    · have e (g : Dec v) := hy g (triv _ w g g.2)
      exact ⟨fun g => y g, fun g h => inj (by simp only [mul_add, ← e]; exact mβ.1 _ _), ((continuous_const.mul continuous_id).isClosedEmbedding inj).continuous_iff.2
        (((S.mem_homs_padic.1 mβ).2.1.comp continuous_subtype_val).congr e), fun g _ => e g⟩
    by_cases d : Deep v; swap
    · exact ⟨0, by simp, continuous_const, by simp [w, d]⟩
    obtain ⟨B, -, e, -⟩ := Pres.exists_deepBasis d
    refine ⟨fun g => y (tau v) * (B.l 0 g).toAdd, fun _ _ => by simp only [map_mul, toAdd_mul, mul_add], continuous_const.mul (B.l 0).continuous, fun g h => ?_⟩
    rw [show g = B.g 0 from Subtype.ext ((h.resolve_left w).2.trans e.symm)]
    simpa [B.dual, e] using hy _ (homs_unr hα ⟨_, w, τI d⟩)
  choose f f1 f2 f3 using this
  obtain ⟨η, mη, e⟩ := H fun v => ⟨fun g => f v ⟨⟨g, g.2.2⟩, g.2.1⟩, fun g h => f1 v ⟨⟨g, g.2.2⟩, g.2.1⟩ ⟨⟨h, h.2.2⟩, h.2.1⟩, (f2 v).comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩
  obtain ⟨γ, m, red, van⟩ : ∃ γ ∈ T.homs ℤ_[p], (∀ g, toZModPow i (γ g) = α g) ∧ ∀ v ∈ S.primes, ∀ g ∈ Dec v, Wild v ∨ Deep v ∧ g = tau v → γ g = 0 :=
    ⟨β - (p : ℤ_[p]) ^ i • η, sub_mem (homs_le mβ lT) (Submodule.smul_mem _ _ mη), fun g => by simp [red, ZMod.natCast_pow_eq_zero_of_le p le_rfl], fun v m g d h =>
      sub_eq_zero.2 ((f3 v ⟨g, d⟩ h).trans (congrArg (_ * ·) (e v m ⟨g, d, g.2⟩).symm))⟩
  refine ⟨T, le.trans lT, dT, l1 T lT dT, γ, m, red, fun v w g d => van v (w.mem S) g d (.inl w), fun v d => ?_⟩
  by_cases a : v.place ∈ S
  · exact .inl (van v (S.mem_primes.2 a) _ (tau_mem d.not_wild) (.inr ⟨d, rfl⟩))
  by_cases b : v.place ∈ T; swap
  · exact .inl (homs_unr m ⟨_, b, τI d⟩)
  obtain ⟨g, ne, e⟩ := (new _ b a).2.2
  refine .inr (not_not.1 fun u => ne ((e _ ma).1 fun g h => FlagPathCongruence.dec_mem ((toHom ma).comp (Dec v).subtype)
    (((IsLocallyConstant.iff_continuous _).2 (S.mem_homs_zmod.1 ma).2.1).comp_continuous continuous_subtype_val) ⊥ (fun g i => homs_unr ma ⟨_, a, i⟩) ?_ ⟨g, h⟩))
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (maximalIdeal_eq_span_p.le u)
  change ρ (α (frob v)) = 0
  simp [← red, e]

end ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
