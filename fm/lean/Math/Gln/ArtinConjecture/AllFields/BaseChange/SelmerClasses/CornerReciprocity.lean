import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.HassePrinciple
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.CorankOne
noncomputable section
namespace ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
open ArtinSoluble Iwasawa Fld IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {A R R' Ω : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [CommRing R'] [Algebra A R'] [Field Ω] [Algebra A Ω] {w : Place p} {Z : Set (Place p)}
set_option linter.unusedSectionVars false
open Function
variable {ℓ : F.G →* R} {b c e u u' : F.G → R} {θ θ' : S.H → R}

variable (S A ℓ b c e) in
structure Triple : Prop extends Coch S A e where
  p_mem : (p : A) ∈ nonunits A
  contℓ : IsCont A ℓ
  free : ∀ w ∈ S, Free ℓ w
  fst : ∃ a, Fam S A (S.set \ E.P) ℓ b a
  snd : ∃ a, Fam S A E.P (inv ℓ) c a
  mul : ∀ g h, e (g * h) = e g + e h + -(b g * inv ℓ g * c h)

variable (ℓ b c u w) in
def Spl : Prop := ∃ s, w ∉ E.P ∧ (∀ g : F.G, ↑g ∈ w.D → b g = ℓ g * s - s) ∧ u = (fun g => s * c g) ∨
  w ∈ E.P ∧ (∀ g : F.G, ↑g ∈ w.D → c g = inv ℓ g * s - s) ∧ u = fun g => -(s * inv ℓ g * b g)

variable (S ℓ b c e θ) in
structure IsTheta : Prop where
  ch : θ ∈ UnitsAndCharacters.Ch S.H R
  loc : ∀ w ∈ S, ∃ u, Spl w ℓ b c u ∧ ∀ g : F.G, ↑g ∈ w.D → θ (S.loc w g) = e g - u g

theorem mul_inv' (ℓ : F.G →* R) (g) : ℓ g * inv ℓ g = 1 := mul_inv ℓ g

theorem Spl.bounds {a a'} (h : Spl w ℓ b c u) (cℓ : IsCont A ℓ) (hb : Fam S A Z ℓ b a) (hc : Fam S A E.P (inv ℓ) c a') :
    IsCont A u ∧ Bounds (fun g h => -(b g * inv ℓ g * c h)) w u := by
  obtain ⟨s, ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩⟩ := h
  · exact ⟨(IsCont.const s).mul hc.cont, fun g h hg _ => by simp only [hc.mul, t g hg]; linear_combination s * c h * mul_inv' ℓ g⟩
  · exact ⟨(((IsCont.const s).mul (cℓ.comp continuous_inv)).mul hb.cont).neg, fun g h _ hh => by
      simp only [hb.mul, t h hh, map_mul]; linear_combination -s * inv ℓ h * b h * mul_inv' ℓ g⟩

theorem Spl.unique (h : Spl w ℓ b c u) (h' : Spl w ℓ b c u') (f : Free ℓ w) : u = u' := by
  obtain ⟨s, ⟨m, t, rfl⟩ | ⟨m, t, rfl⟩⟩ := h <;> obtain ⟨s', ⟨m', t', rfl⟩ | ⟨m', t', rfl⟩⟩ := h' <;> try contradiction
  · rw [f.unique t t']
  · rw [f.inv.unique t t']

theorem exists_spl {a a'} (hb : Fam S A (S.set \ E.P) ℓ b a) (hc : Fam S A E.P (inv ℓ) c a') (v : S.primes) : ∃ u, Spl v.1.place ℓ b c u :=
  (em _).elim (fun h => ⟨_, _, .inr ⟨h, hc.eq _ h, rfl⟩⟩) fun h => ⟨_, _, .inl ⟨h, hb.eq _ ⟨S.mem_primes.1 v.2, h⟩, rfl⟩⟩

theorem IsTheta.unique (h : IsTheta S ℓ b c e θ) (h' : IsTheta S ℓ b c e θ') (f : ∀ w ∈ S, Free ℓ w) : θ = θ' :=
  congrArg DFunLike.coe <| S.hom_ext (f := UnitsAndCharacters.additiveCharacterHom h.ch) (f' := UnitsAndCharacters.additiveCharacterHom h'.ch) fun w hw g hg => by
    obtain ⟨u, s, k⟩ := h.loc w hw
    obtain ⟨u', s', k'⟩ := h'.loc w hw
    cases s.unique s' (f w hw)
    exact (k ⟨g, hg.2⟩ hg.1).trans (k' ⟨g, hg.2⟩ hg.1).symm

theorem IsTheta.pull (h : IsTheta S ℓ b c e θ) {S' : F'.Lev} (le : F' ≤ F) (s : S'.set ⊆ S.set) (π : R →+* R') :
    IsTheta S' (π.toMonoidHom.comp (ℓ.comp (Fld.res le).toMonoidHom)) (fun g => π (b (Fld.res le g))) (fun g => π (c (Fld.res le g)))
      (fun g => π (e (Fld.res le g))) fun a => π (θ (S'.mapH S le a)) := by
  refine ⟨fun x y => by simp [UnitsAndCharacters.additiveCharacter_mul h.ch], fun w hw => ?_⟩
  obtain ⟨u, ⟨s, hs⟩, k⟩ := h.loc w (s hw)
  refine ⟨fun g => π (u (Fld.res le g)), ⟨π s, hs.imp ?_ ?_⟩, fun g hg => by rw [S'.levelNormHom_loc S le hw g.2, ← map_sub]; exact congrArg π (k (Fld.res le g) hg)⟩
  all_goals rintro ⟨m, t, rfl⟩; exact ⟨m, fun g hg => by simp only [t (Fld.res le g) hg, map_sub, map_mul]; rfl, by simp only [map_mul, map_neg] <;> rfl⟩

theorem Fam.pull {a} (h : Fam S A Z ℓ b a) (le : F' ≤ F) (π : R →ₐ[A] R') :
    Fam (S.above le) A Z (fun g => π (ℓ (Fld.res le g))) (fun g => π (b (Fld.res le g))) fun w => π (a w) :=
  ⟨(h.1.res le).map π, fun _ _ => by simp [h.mul], fun w hw g hg => by simp [h.eq w hw (Fld.res le g) hg]⟩

theorem Triple.pull (h : Triple S A ℓ b c e) (le : F' ≤ F) (π : R →ₐ[A] R') (f : ∀ w ∈ S, Free (ℓ.comp (Fld.res le).toMonoidHom) w) :
    Triple (S.above le) A (π.toMonoidHom.comp (ℓ.comp (Fld.res le).toMonoidHom)) (fun g => π (b (Fld.res le g))) (fun g => π (c (Fld.res le g)))
      fun g => π (e (Fld.res le g)) :=
  ⟨(h.1.res le).map π, h.p_mem, (h.contℓ.comp (Fld.res le).continuous).map π.toLinearMap,
    fun w hw => (f w hw).imp fun g m => ⟨m.1, by have := m.2.map π; rwa [map_sub, map_one] at this⟩,
    ⟨_, h.fst.choose_spec.pull le π⟩, ⟨_, h.snd.choose_spec.pull le π⟩, fun _ _ => by simp only [map_mul, h.mul, map_add, map_neg]; rfl⟩

theorem Triple.raise (h : Triple S A ℓ b c e) (le : S ≤ T) (f : ∀ w ∈ T, Free ℓ w) : Triple T A ℓ b c e :=
  ⟨h.1.mono le, h.p_mem, h.contℓ, f, h.fst.choose_spec.raise le f, ⟨_, h.snd.choose_spec.mono le⟩, h.mul⟩

variable [CharP R p]

theorem exists_triple {x : S.Λ →+* R} (o : Over A x) (s : Surjective S.art) (f : ∀ w ∈ S, Free (chi x) w) {a a'} (hb : Fam S A (S.set \ E.P) (chi x) b a)
    (hc : Fam S A E.P (inv (chi x)) c a') : ∃ e, Triple S A (chi x) b c e :=
  let ⟨e, e1, e2, e3⟩ := hasse (A := A) (f := fun g h => -(b g * inv (chi x) g * c h)) (by simp) s
    ⟨fun g h k => by simp only [hb.mul, hc.mul, map_mul]; linear_combination -b h * inv (chi x) h * c k * mul_inv' (chi x) g,
      fun g j m => by simp [hb.unr j m, hc.unr j m]⟩
    (((hb.cont.mul (o.cont.comp continuous_inv)).comp continuous_fst).mul (hc.cont.comp continuous_snd)).neg
    fun v => (exists_spl hb hc v).imp fun _ k => k.bounds o.cont hb hc
  ⟨e, ⟨e1, e2⟩, o.p_mem, o.cont, f, ⟨a, hb⟩, ⟨a', hc⟩, e3⟩

theorem Triple.conj (h : Triple S A ℓ b c e) (y g) : e (y * g * y⁻¹) = e g - b y * inv ℓ y * c g + b (y * g * y⁻¹) * inv ℓ g * c y := by
  have := h.mul (y * g * y⁻¹) y
  rw [map_conj, inv_mul_cancel_right, h.mul y g] at this
  linear_combination -this

theorem Triple.exists_theta (h : Triple S A ℓ b c e) : ∃ θ, IsTheta S ℓ b c e θ := by
  obtain ⟨a, hb⟩ := h.fst
  obtain ⟨a', hc⟩ := h.snd
  choose u hu using exists_spl hb hc
  have bd v := (hu v).bounds h.contℓ hb hc
  choose θ ch hθ using fun v : S.primes => exists_local v.1 (h.cont.sub (bd v).1) fun x y hx hy => by rw [h.mul, (bd v).2 x y hx hy]; ring
  refine ⟨fun t => ∑ v, θ v (S.proj v t), fun x y => by simp [UnitsAndCharacters.additiveCharacter_mul (ch _), Finset.sum_add_distrib], fun w hw => ?_⟩
  obtain ⟨v, y, rfl⟩ := exists_place hw
  have all (P : F.G → Prop) (k : ∀ g : F.G, ↑g ∈ v.1.place.D → P (y * g * y⁻¹)) (g : F.G) (hg : ↑g ∈ (y.1 • v.1.place).D) : P g := by
    simpa [mul_assoc] using k (y⁻¹ * g * y) (Place.mem_D_smul.1 hg)
  have ev (g : F.G) (hg : ↑g ∈ v.1.place.D) : ∑ z, θ z (S.proj z (S.loc (y.1 • v.1.place) ↑(y * g * y⁻¹))) = e g - u v g := by
    push_cast
    rw [S.loc_smul y.2, S.loc_place, Fintype.sum_eq_single v fun z ne => by rw [S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne), UnitsAndCharacters.additiveCharacter_one (ch z)],
      S.proj_incl, hθ v g hg]
  have iy := mul_inv' ℓ y
  obtain ⟨s, ⟨m, t, k⟩ | ⟨m, t, k⟩⟩ := hu v <;> rw [← (E.isPrimeSet_P F.le).stable.smul_mem_iff y.2] at m
  · refine ⟨_, ⟨ℓ y * s - b y, .inl ⟨m, all _ fun g hg => by rw [hb.conj, map_conj, t g hg]; ring, rfl⟩⟩, all _ fun g hg => ?_⟩
    simp only [ev g hg, k, h.conj, hb.conj, hc.conj, t g hg]
    linear_combination s * c g * iy - (ℓ y * s - b y) * c y * mul_inv' ℓ g
  · refine ⟨_, ⟨inv ℓ y * s - c y, .inr ⟨m, all _ fun g hg => by rw [hc.conj, map_conj, t g hg]; ring, rfl⟩⟩, all _ fun g hg => ?_⟩
    simp only [ev g hg, k, h.conj, hb.conj, map_conj, t g hg]
    linear_combination -s * inv ℓ g * b g * iy + inv ℓ y * s * b y * mul_inv' ℓ g

open Tate

theorem ep_smul_eq_self₂ {g : 𝔾 p} (hg : g ∈ F.G) (r : R) : ep A g • r = r := by
  have : algebraMap A R (ep A g) = _ := map_epsChar (Algebra.ofId A R) _
  rw [Algebra.smul_def, this, epsChar_eq_one_of_char (K := ⊤) (g := ⟨g, trivial⟩) (CharP.cast_eq_zero R p) (F.mu g hg)]; exact one_mul r

section
variable (hp : (p : A) ∈ nonunits A) (ch : θ ∈ UnitsAndCharacters.Ch S.H R) {ϑ ξ : F.G → R} (cϑ : IsCont A ϑ) (k : ∀ g : F.G, ↑g ∈ w.D → θ (S.loc w g) = ϑ g)
include ch k

theorem loc_add (a b : Loc F.G w) : ϑ (toK a * toK b) = ϑ (toK a) + ϑ (toK b) := by
  rw [← k (toK a) a.2.1, ← k (toK b) b.2.1, ← k (toK a * toK b) (a * b).2.1, ← UnitsAndCharacters.additiveCharacter_mul ch]; exact congrArg θ (S.loc_mul a.2 b.2)

include hp cϑ
theorem isC2_mul (cξ : IsCont A ξ) (h : ∀ a b, ξ (a * b) = ξ a + ξ b) : IsTateTwistTwoCocycle A fun a b : Loc F.G w => ϑ (toK a) * ξ (toK b) :=
  have i := continuous_inclusion (inf_le_right : w.D ⊓ F.G ≤ F.G)
  ⟨hp, (cϑ.comp i.fst').mul (cξ.comp i.snd'), fun a b d => by simp only [ep_smul_eq_self₂ a.2.2, map_mul, loc_add ch k, h]; ring⟩

theorem cinv_kummer_eq_neg_theta_part (s : Surjective S.art) {t} (ht : t ∈ S.U) (v : S.primes) (hv : F.prime w = v) (r : R) :
    IsTateTwistTwoCocycle A (fun a b : Loc F.G w => ϑ (toK a) * (r * fp R (S.kummerClass t (toK b)))) ∧
    localInvariantCoeff A (fun a b : Loc F.G w => ϑ (toK a) * (r * fp R (S.kummerClass t (toK b)))) = -(r * θ (S.part {v} t)) := by
  have m := (UnitsAndCharacters.isKummer_kummerClass s ht).1
  have C := isC2_mul hp ch cϑ k ((IsCont.const r).mul (cont_class m).cont) fun a b => by rw [m.1, map_add, mul_add]
  refine ⟨C, cinv_eq_of_forall_dual (by simp) C fun l => ?_⟩
  have : l (r * θ (S.part {v} t)) = -BaseChange₃.cup w (fun g : F.G => l (r * θ (S.loc w g))) _ :=
    UnitsAndCharacters.character_part_eq_neg_cup_kummerClass s ht (UnitsAndCharacters.additiveCharacterHom (χ := fun a => l (r * θ a)) fun a b => by simp [UnitsAndCharacters.additiveCharacter_mul ch, mul_add]) v w hv
  rw [map_neg, this, neg_neg]
  refine Dual.inv_congr fun a b ha hb => ?_
  rw [show toK (toD a) = a from Subtype.ext (coe_toD ha), show toK (toD b) = b from Subtype.ext (coe_toD hb), cupOneOne, m.1, add_sub_cancel_left, k a ha,
    ← ZMod.natCast_zmod_val (S.kummerClass t b), map_natCast, AddMonoidHom.mul_apply, ← mul_assoc, ← nsmul_eq_mul', ← nsmul_eq_mul', map_nsmul, mul_comm]
end

theorem sum_part (ch : θ ∈ UnitsAndCharacters.Ch S.H R) (t) : ∑ v, θ (S.part {v} t) = θ t := by simp only [UnitsAndCharacters.part_single, ← UnitsAndCharacters.additiveCharacter_eq_sum_incl_proj ch]

set_option maxHeartbeats 400000 in
theorem Triple.reciprocity (h : Triple S A ℓ b c e) (H : IsTheta S ℓ b c e θ) (s : Surjective S.art) {ι : Type} [Fintype ι] {f : ι → _}
    (hf : ∀ i, IsDir S (f i)) {t : ι → S.H} (ht : ∀ i, t i ∈ S.U) (kt : ∀ i, S.kummerClass (t i) = bar (f i)) {r : ι → R} {a b'}
    (ha : ∀ w ∈ S.set \ E.P, ∀ g : F.G, ↑g ∈ w.D → b g = ℓ g * a w - a w) (L : Lift S A ℓ (comb f r) b a b') : ∑ i, r i * θ (t i) = 0 := by
  classical
  obtain ⟨_, hb⟩ := h.fst
  obtain ⟨_, hc⟩ := h.snd
  have cξ := coch_comb (A := A) hf r
  have aξ g g' : comb f r (g * g') = comb f r g + comb f r g' := by simp only [comb, (hf _).mem.1, map_add, mul_add, Finset.sum_add_distrib]
  have ci : IsCont A (inv ℓ) := h.contℓ.comp continuous_inv
  let C (g g' : F.G) := comb f r g * e g' - b' g * inv ℓ g * c g'
  have two : Two S C := ⟨fun x y z => by
    simp only [C, aξ, L.mul, h.mul, hc.mul, map_mul]; linear_combination -(b' y + comb f r x * b y) * inv ℓ y * c z * mul_inv' ℓ x,
    fun x j m => by simp [C, h.unr j m, hc.unr j m, cξ.unr j m, L.unr j m]⟩
  have C2 : IsTateTwistTwoCocycle A C := ⟨h.p_mem, ((cξ.cont.comp continuous_fst).mul (h.cont.comp continuous_snd)).sub
    (((L.cont.mul ci).comp continuous_fst).mul (hc.cont.comp continuous_snd)), fun x y z => by rw [ep_smul_eq_self₂ x.2, two.eq]⟩
  rw [← C2.sum_localInvariant_eq_zero (UnitsAndCharacters.complex F) S.isLevel (v := fun v : S.primes => v.1.place) (UnitsAndCharacters.isReps S UnitsAndCharacters.chosenPlaceAbove₃) fun w => two.unram _ w]
  simp only [← sum_part H.ch (t _), Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => ?_)
  have hv := S.mem_primes.1 v.2
  obtain ⟨u, hu, k⟩ := H.loc _ hv
  have cϑ := h.cont.sub (hu.bounds h.contℓ hb hc).1
  have sum (I : Finset ι) : IsTateTwistTwoCocycle A (fun x y : Loc F.G v.1.place => (e (toK x) - u (toK x)) * ∑ i ∈ I, r i * fp R (S.kummerClass (t i) (toK y)) + C (toK x) (toK y)) ∧
      localInvariantCoeff A (fun x y : Loc F.G v.1.place => (e (toK x) - u (toK x)) * ∑ i ∈ I, r i * fp R (S.kummerClass (t i) (toK y)) + C (toK x) (toK y)) =
        -∑ i ∈ I, r i * θ (S.part {v} (t i)) + localInvariantCoeff A fun x y : Loc F.G v.1.place => C (toK x) (toK y) := by
    induction I using Finset.induction with
    | empty => simpa using C2.res inf_le_right
    | insert i I n ih =>
      have K := cinv_kummer_eq_neg_theta_part h.p_mem H.ch cϑ k s (ht i) v (F.prime_place _) (r i)
      simp only [Finset.sum_insert n, mul_add, add_assoc, neg_add]
      exact ⟨K.1.add ih.1, by rw [K.1.localInvariant_add ih.1, K.2, ih.2]⟩
  obtain ⟨z, cz, hz⟩ : ∃ z, IsCont A z ∧ ∀ x y : F.G, ↑x ∈ v.1.place.D → ↑y ∈ v.1.place.D → C x y = comb f r x * (e y - u y) + (z y - z (x * y) + z x) := by
    obtain ⟨s, ⟨m, t, rfl⟩ | ⟨m, t, rfl⟩⟩ := hu
    · obtain ⟨s', t'⟩ := L.eq _ ⟨hv, m⟩
      rw [← (h.free _ hv).unique t (ha _ ⟨hv, m⟩)] at t'
      exact ⟨_, (IsCont.const (-s')).mul hc.cont, fun x y hx _ => by
        simp only [C, hc.mul, t' x hx]; linear_combination -(s' + comb f r x * s) * c y * mul_inv' ℓ x⟩
    · exact ⟨_, ((IsCont.const s).mul ci).mul L.cont, fun x y _ hy => by
        simp only [C, L.mul, map_mul, t y hy]; linear_combination s * inv ℓ y * (b' y + comb f r x * b y) * mul_inv' ℓ x⟩
  rw [← neg_add_eq_zero, ← (sum _).2, ← localInvariant_coboundary (K := F.K) (w := v.1.place) h.p_mem
    ((cz.sub (cξ.cont.mul cϑ)).comp (f := toK) (continuous_inclusion (inf_le_right : v.1.D ≤ F.G)))]
  refine congrArg (localInvariantCoeff A) (funext₂ fun x y => ?_)
  simp only [kt, d1, ep_smul_eq_self₂ x.2.2, map_mul, loc_add H.ch k, aξ, hz (toK x) (toK y) x.2.1 y.2.1]
  rw [← comb]; ring

theorem theta_deep (hp : (p : A) ∈ nonunits A) (ch : θ ∈ UnitsAndCharacters.Ch S.H R) {ϑ : F.G → R} (cϑ : IsCont A ϑ) (k : ∀ g : F.G, ↑g ∈ w.D → θ (S.loc w g) = ϑ g)
    (s : Surjective S.art) {t} (ht : t ∈ S.U) (v : S.primes) (hv : F.prime w = v) {τ φ : F.G} (q : IsNew T ⟨w, τ, φ⟩) (z : ϑ τ = 0) :
    θ (S.part {v} t) = ϑ φ * fp R (S.kummerClass t τ) := by
  have K := cinv_kummer_eq_neg_theta_part hp ch cϑ k s ht v hv 1
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hp
  have : ψ (w.tame τ) • _ = ϑ τ * _ - ϑ φ * (1 * fp R (S.kummerClass t τ)) :=
    K.1.localInvariantCoeff_of_isDeep (τ := ⟨τ, w.I_le_D q.deep.isTau.1.1, τ.2⟩) (φ := ⟨φ, q.deep.isFrob.mem_D, φ.2⟩) q.deep (w.I_le_D.trans q.one) ψ
  rw [K.2, z, q.tame] at this
  simpa using this

end ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
