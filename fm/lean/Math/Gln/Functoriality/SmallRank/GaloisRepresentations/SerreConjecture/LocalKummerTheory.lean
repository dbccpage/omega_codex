import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalNorms
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.LocalHerbrandQuotients
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT
open TotallyRealModularity.P.H TotallyRealModularity.H.r TotallyRealModularity.Q
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.H.qb
variable {l : ℕ} [hl : Fact l.Prime] {x y : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {e' : y.K →+* Ql l} {ζ : Qb}
lemma lc_iff {A : Type} {D : Subgroup G} {c : G → A} : IsOpenSubgroupInvariant D c ↔ EventuallyNearOne D fun h => ∀ g ∈ D, c (g * h) = c g :=
  (exists_congr fun _ => and_congr_right fun _ => ⟨fun H h a g b => H g b h a, fun H g b h a => H h a g b⟩).trans nr_iff.symm
lemma modCyclotomic_mul (g h : G) : eb l (g * h) = eb l g * eb l h := by simp only [eb, padicCyclotomic_mul, map_mul, Units.val_mul]
lemma modCyclotomic_one : eb l 1 = 1 := by
  have := modCyclotomic_mul (l := l) 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (Units.ne_zero _)).1 this.symm
def gmSec (j : Qb →+* Ql l) (g : G) : PadicHodge.Γ l := Function.invFun (PadicHodge.res j) g
lemma gm_res (h : T.Emb x j e) {g : G} (hg : g ∈ x.D) : PadicHodge.res j (gmSec j g) = g :=
  Function.invFun_eq (LarsenPink.res_surj x.max h.1 hg.1)
lemma gm_mul (h : T.Emb x j e) {g g' : G} (a : g ∈ x.D) (a' : g' ∈ x.D) (u) : gmSec j (g * g') u = gmSec j g (gmSec j g' u) := by
  rw [← AlgEquiv.mul_apply]; congr 2
  exact ((PadicHodge.trans l).inj j).1 (by rw [map_mul, gm_res h a, gm_res h a', gm_res h (mul_mem a a')])
lemma gm_j (h : T.Emb x j e) {g : G} (a : g ∈ x.D) (u) : gmSec j g (j u) = j (g u) := by rw [← PadicHodge.res_spec, gm_res h a]
lemma gm_e (h : T.Emb x j e) {g : G} (a : g ∈ x.D) (u) : gmSec j g (e u) = e u :=
  (mem_decompositionSubgroup_iff_fixes h).1 (by rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, gm_res h a]; exact a) u
lemma gm_fix (h : T.Emb x j e) {s : Ql l} (H : ∀ g ∈ x.D, gmSec j g s = s) : ∃ a, e a = s :=
  mem_of_fix h.2.1 e.fieldRange (fun a => ⟨a, rfl⟩) fun δ m => by
    have := H _ ((mem_decompositionSubgroup_iff_fixes h).2 fun a => m _ ⟨a, rfl⟩)
    rwa [gmSec, Function.leftInverse_invFun ((PadicHodge.trans l).inj j).1] at this
def zeta (j : Qb →+* Ql l) (ζ : Qb) (a : ZMod l) : Ql l := j (zp ζ a)
lemma zeta_add₂ (z : IsPrimitiveRoot ζ l) (a b : ZMod l) : zeta j ζ (a + b) = zeta j ζ a * zeta j ζ b := by
  rw [zeta, zmodPow_add z.pow_eq_one, map_mul]; rfl
lemma zeta_ne_zero₂ (z : IsPrimitiveRoot ζ l) (a : ZMod l) : zeta j ζ a ≠ 0 := (map_ne_zero _).2 (zmodPow_ne_zero z.pow_eq_one a)
lemma zeta_pow₂ (z : IsPrimitiveRoot ζ l) (a : ZMod l) : zeta j ζ a ^ l = 1 := by rw [zeta, ← map_pow, zmodPow_pow_eq_one z.pow_eq_one, map_one]
lemma zeta_mul₂ (z : IsPrimitiveRoot ζ l) (r a : ZMod l) : zeta j ζ (r * a) = zeta j ζ a ^ r.val := by
  rw [zeta, mul_comm, zmodPow_mul₂ z.pow_eq_one, map_pow]; rfl
lemma galois_zeta (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {g : G} (m : g ∈ x.D) (a : ZMod l) :
    gmSec j g (zeta j ζ a) = zeta j ζ (eb l g * a) := by rw [zeta, gm_j h m, galois_zmodPow_eq_modCyclotomic_mul g z.pow_eq_one]; rfl
lemma zeta_injective (z : IsPrimitiveRoot ζ l) {a b : ZMod l} (h : zeta j ζ a = zeta j ζ b) : a = b :=
  ZMod.val_injective _ (z.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) (j.injective h))
lemma exists_zeta_eq_of_pow_eq_one (z : IsPrimitiveRoot ζ l) {u : Ql l} (h : u ^ l = 1) : ∃ a, zeta j ζ a = u := by
  obtain ⟨i, -, e⟩ := (z.map_of_injective j.injective).eq_pow_of_pow_eq_one h
  exact ⟨i, by rw [zeta, zmodPow_natCast z.pow_eq_one, map_pow, e]⟩
def IsModLCocycle (D : Subgroup G) (f : G → ZMod l) : Prop := Coc D (eb l) f ∧ IsOpenSubgroupInvariant D f
def IsKummerCocycleOf (j : Qb →+* Ql l) (ζ : Qb) (e : x.K →+* Ql l) (f : G → ZMod l) (a : x.Kˣ) : Prop :=
  ∃ β : Ql l, β ^ l = e a ∧ ∀ g ∈ x.D, gmSec j g β = zeta j ζ (f g) * β
lemma ne_zero_of_pow_eq_unit {β : Ql l} {a : x.Kˣ} (h : β ^ l = e a) : β ≠ 0 := by
  rintro rfl; exact (map_ne_zero e).2 a.ne_zero (by rw [← h, zero_pow hl.out.ne_zero])
variable (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {f f' : G → ZMod l} {a a' : x.Kˣ}
include z h
lemma exists_isKummerCocycleOf_of_cocycle (hf : IsModLCocycle x.D f) : ∃ a, IsKummerCocycleOf j ζ e f a := by
  obtain ⟨hf, N, fN, hN⟩ := hf
  have f1 : f 1 = 0 := by simpa [modCyclotomic_one] using hf 1 (one_mem _) 1 (one_mem _)
  obtain ⟨X, X0, hX⟩ := h90 (H := x.D) (c := fun g => zp ζ (f g)) fN (fun _ _ => zmodPow_ne_zero z.pow_eq_one _)
    (fun g hg g' hh => by rw [galois_zmodPow_eq_modCyclotomic_mul g z.pow_eq_one, ← zmodPow_add z.pow_eq_one, hf g hg g' hh]) fun g hg => by
      rw [← one_mul g, hN 1 (one_mem _) g hg, f1, zmodPow_zero]
  have H : ∀ g ∈ x.D, gmSec j g (j X) = zeta j ζ (f g) * j X := fun g hg => by rw [gm_j h hg, hX g hg, map_mul]; rfl
  obtain ⟨a, ha⟩ := gm_fix h (s := j X ^ l) fun g hg => by rw [map_pow, H g hg, mul_pow, zeta_pow₂ z, one_mul]
  exact ⟨Units.mk0 a (by rintro rfl; exact pow_ne_zero l ((map_ne_zero j).2 X0) (by rw [← ha, map_zero])), _, ha.symm, H⟩
lemma exists_isModLCocycle_isKummerCocycleOf (a : x.Kˣ) : ∃ f, IsModLCocycle x.D f ∧ IsKummerCocycleOf j ζ e f a := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (e a) hl.out.pos
  have β0 := ne_zero_of_pow_eq_unit hβ
  have : ∀ g ∈ x.D, ∃ c, gmSec j g β = zeta j ζ c * β := fun g hg => by
    obtain ⟨c, hc⟩ := exists_zeta_eq_of_pow_eq_one (j := j) z (u := gmSec j g β / β) (by
      rw [div_pow, ← map_pow, hβ, gm_e h hg, div_self ((map_ne_zero e).2 a.ne_zero)])
    exact ⟨c, by rw [hc, div_mul_cancel₀ _ β0]⟩
  choose! f hf using this
  obtain ⟨y, yz, hy⟩ := exists_y h β
  refine ⟨f, ⟨fun g hg g' hg' => zeta_injective (j := j) z (mul_right_cancel₀ β0 ?_), y.k, y.fd,
    fun g hg g' hg' => zeta_injective (j := j) z (mul_right_cancel₀ β0 ?_)⟩, β, hβ, hf⟩
  · rw [← hf _ (mul_mem hg hg'), gm_mul h hg hg', hf _ hg', map_mul, hf _ hg, galois_zeta z h hg, zeta_add₂ z]; ring
  · rw [← hf _ (mul_mem hg hg'.1), gm_mul h hg hg'.1, ← hf _ hg, ((hy _).1 (by
      rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, gm_res h hg'.1]; exact ⟨yz.2 ▸ hg'.1.1, hg'.2⟩)).2]
lemma isKummerCocycleOf_unique_mod_pow (k : IsKummerCocycleOf j ζ e f a) (k' : IsKummerCocycleOf j ζ e f a') : ∃ b, a = a' * b ^ l := by
  obtain ⟨β, e1, H⟩ := k
  obtain ⟨β', e2, H'⟩ := k'
  have := ne_zero_of_pow_eq_unit e2
  obtain ⟨b, hb⟩ := gm_fix h (s := β / β') fun g hg => by
    rw [map_div₀, H g hg, H' g hg, mul_div_mul_left _ _ (zeta_ne_zero₂ z _)]
  refine ⟨Units.mk0 b (by rintro rfl; exact div_ne_zero (ne_zero_of_pow_eq_unit e1) this (by rw [← hb, map_zero])), Units.ext (e.injective ?_)⟩
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, map_mul, map_pow, hb, ← e1, ← e2, div_pow]
  field_simp
lemma isKummerCocycleOf_linear_combination (k : IsKummerCocycleOf j ζ e f a) (k' : IsKummerCocycleOf j ζ e f' a') (r b : ZMod l) :
    IsKummerCocycleOf j ζ e (fun g => r * f g + f' g + (eb l g - 1) * b) (a ^ r.val * a') := by
  obtain ⟨β, e1, H⟩ := k
  obtain ⟨β', e2, H'⟩ := k'
  refine ⟨β ^ r.val * β' * zeta j ζ b, ?_, fun g hg => ?_⟩
  · rw [mul_pow, mul_pow, zeta_pow₂ z, ← pow_mul, mul_comm r.val, pow_mul, e1, e2]; simp
  · have : zeta j ζ (eb l g * b) = zeta j ζ ((eb l g - 1) * b) * zeta j ζ b := by rw [← zeta_add₂ z]; congr 1; ring
    rw [map_mul, map_mul, map_pow, H g hg, H' g hg, galois_zeta z h hg, zeta_add₂ z, zeta_add₂ z, zeta_mul₂ z r, this]; ring
lemma coboundary_of_isKummerCocycleOf_pow (k : IsKummerCocycleOf j ζ e f (a ^ l)) : ∃ b, ∀ g ∈ x.D, f g = (eb l g - 1) * b := by
  obtain ⟨β, e1, H⟩ := k
  have a0 := (map_ne_zero e).2 a.ne_zero
  obtain ⟨b, hb⟩ := exists_zeta_eq_of_pow_eq_one (j := j) z (u := β / e a) (by rw [div_pow, e1, ← map_pow]; exact div_self (by simp))
  obtain rfl : β = zeta j ζ b * e a := by rw [hb, div_mul_cancel₀ _ a0]
  refine ⟨b, fun g hg => ?_⟩
  have := H g hg
  rw [map_mul, gm_e h hg, galois_zeta z h hg, ← mul_assoc, ← zeta_add₂ z] at this
  linear_combination -zeta_injective z (mul_right_cancel₀ a0 this)
def homAdd {D : Subgroup G} {η : G → ZMod l} (t : IsAdditiveCharacterModL D η) : D →* Multiplicative (ZMod l) :=
  MonoidHom.mk' (fun g => .ofAdd (η g)) fun a b => congrArg Multiplicative.ofAdd (t.1 _ a.2 _ b.2)
theorem core {η c : G → ZMod l} (t : IsAdditiveCharacterModL x.D η) (n : ∃ g ∈ x.D, η g ≠ 0) (k : IsKummerCocycleOf j ζ e f a) (lc : IsOpenSubgroupInvariant x.D c)
    (hc : ∀ g ∈ x.D, ∀ g' ∈ x.D, c (g * g') = c g + eb l g * c g' + eb l g * η g * f g') :
    ∃ b, (a / b) ^ l = 1 ∧ ∀ g : x.D, localArtinMap₂ x b = toAb g → η g = 0 := by
  obtain ⟨g₀, m₀, n⟩ := n
  have su : Function.Surjective (homAdd t) := fun u => ⟨⟨g₀, m₀⟩ ^ (u.toAdd / η g₀).val, by
    rw [map_pow]
    change (u.toAdd / η g₀).val • η g₀ = u.toAdd
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ n]⟩
  obtain ⟨s, hs⟩ := su (.ofAdd 1)
  replace hs : η s = 1 := hs
  have η1 : η 1 = 0 := map_one (homAdd t)
  obtain ⟨N, fN, hN⟩ := t.2
  obtain ⟨y, xy, hy⟩ := exists_pt x (V := (homAdd t).ker.map x.D.subtype) (N := N) (Subgroup.map_subtype_le _)
    fun g hg => ⟨⟨g, hg.1⟩, show η g = 0 by rw [← one_mul g, hN 1 (one_mem _) g hg, η1], rfl⟩
  have hD : ∀ g : x.D, g ∈ (homAdd t).ker ↔ (g : G) ∈ y.D := fun g => by
    rw [hy]; exact ⟨fun m => ⟨g, m, rfl⟩, fun ⟨g', m, e⟩ => by rwa [← show g' = g from Subtype.ext e]⟩
  have le : y.D ≤ x.D := hy ▸ Subgroup.map_subtype_le _
  have η0 : ∀ g ∈ y.D, η g = 0 := fun g m => (hD ⟨g, le m⟩).2 m
  have η2 : ∀ g ∈ x.D, η g = 0 → g ∈ y.D := fun g m a => (hD ⟨g, m⟩).1 a
  have ηi : ∀ g ∈ x.D, η g⁻¹ = -η g := fun g m => map_inv (homAdd t) ⟨g, m⟩
  obtain ⟨e', h'⟩ := exists_emb (y := y) (xy.2 ▸ h.1)
  obtain ⟨M, fM, hM⟩ := lc
  obtain ⟨b, Y, hb, hY⟩ := exists_isKummerCocycleOf_of_cocycle z h' (f := c) ⟨fun g m g' m' => by rw [hc g (le m) g' (le m'), η0 g m]; ring,
    M, fM, fun g m g' m' => hM g (le m) g' ⟨le m'.1, m'.2⟩⟩
  obtain ⟨β, hβ, H⟩ := k
  have Y0 := ne_zero_of_pow_eq_unit hb
  have b0 := (map_ne_zero e').2 b.ne_zero
  obtain ⟨u, hu⟩ := gm_fix h' (s := gmSec j s (Y * β) / (Y * zeta j ζ (c s))) fun g m => by
    obtain ⟨d, m', e1⟩ : ∃ d ∈ y.D, g * s = s * d := ⟨(s : G)⁻¹ * g * s, η2 _ (mul_mem (mul_mem
      (inv_mem s.2) (le m)) s.2) (by
        rw [t.1 _ (mul_mem (inv_mem s.2) (le m)) _ s.2, t.1 _ (inv_mem s.2) _ (le m), ηi _ s.2, η0 g m]; ring), by group⟩
    have e2 := hc g (le m) s s.2
    rw [e1, hc s s.2 _ (le m'), η0 g m, hs] at e2
    have e3 := congrArg (zeta j ζ) (show eb l s * c d + eb l s * f d + c s = c g + eb l g * c s by linear_combination e2)
    rw [zeta_add₂ z, zeta_add₂ z, zeta_add₂ z] at e3
    have := zeta_ne_zero₂ (j := j) z
    rw [map_div₀, ← gm_mul h (le m) s.2, e1, gm_mul h s.2 (le m'), map_mul, hY _ m', H _ (le m'), map_mul (gmSec j g), hY g m,
      galois_zeta z h (le m), div_eq_div_iff (by simp [this, Y0]) (by simp [this, Y0])]
    simp only [map_mul, galois_zeta z h s.2]
    linear_combination (gmSec j s Y * gmSec j s β * Y) * e3
  have u1 : e' u ^ l * e' b = gmSec j s (e' b) * e a := by
    rw [hu, div_pow, mul_pow, zeta_pow₂ z, mul_one, hb, div_mul_cancel₀ _ b0, ← map_pow, mul_pow, hb, hβ, map_mul, gm_e h s.2]
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [hl.out.ne_zero] at u1
  let q := QuotientGroup.quotientKerEquivOfSurjective _ su
  have := Fintype.ofEquiv _ q.symm.toEquiv
  have cd : Fintype.card (x.D ⧸ (homAdd t).ker) = l := by rw [Fintype.card_congr q.toEquiv]; simp
  obtain ⟨nm, hn⟩ := exists_localNorm_hom xy
  have N := norm_eq_prod_cosetRep h h' xy hD (γ := gmSec j) (fun g hg => gm_res h hg) u
  have p : ∏ r : x.D ⧸ (homAdd t).ker, gmSec j (ot r) (gmSec j s (e' b)) = ∏ r : x.D ⧸ (homAdd t).ker, gmSec j (ot r) (e' b) := by
    rw [← Equiv.prod_comp (Equiv.mulRight (s : x.D ⧸ (homAdd t).ker)) fun r => gmSec j (ot r) (e' b)]
    refine Finset.prod_congr rfl fun r _ => ?_
    obtain ⟨d, hd⟩ := QuotientGroup.mk_out_eq_mul (homAdd t).ker (r.out * s)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hd
    rw [Equiv.coe_mulRight, ot, ot, hd, Subgroup.coe_mul, Subgroup.coe_mul, gm_mul h (mul_mem r.out.2 s.2) (d : x.D).2,
      gm_e h' ((hD _).1 d.2), gm_mul h r.out.2 s.2]
  refine ⟨nm (Units.mk0 u u0), ?_, fun g e1 => η0 _ ((((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y ⟨xy, fun g m g' m' =>
    η2 _ (mul_mem (mul_mem (mul_mem m m') (inv_mem m)) (inv_mem m')) ?_⟩).1 _ g e1).2 ⟨_, hn _⟩)⟩
  · rw [div_pow, div_eq_one]
    refine Units.ext (e.injective ?_)
    have := Finset.prod_congr (s₁ := Finset.univ) rfl fun (r : x.D ⧸ (homAdd t).ker) _ => congrArg (gmSec j (ot r)) u1
    simp only [map_mul, map_pow, Finset.prod_mul_distrib, p, gm_e h (cosetRep_mem _), Finset.prod_const, Finset.card_univ, cd,
      Finset.prod_pow, ← N] at this
    rw [mul_comm] at this
    simp only [Units.val_pow_eq_pow_val, map_pow, hn, Units.val_mk0]
    exact (mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => (map_ne_zero _).2 b0) this).symm
  · rw [t.1 _ (mul_mem (mul_mem m m') (inv_mem m)) _ (inv_mem m'), t.1 _ (mul_mem m m') _ (inv_mem m), t.1 _ m _ m',
      ηi _ m, ηi _ m']; ring
end TotallyRealModularity.H.qb
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT
open TotallyRealModularity.P.H TotallyRealModularity.H.r TotallyRealModularity.Q
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.H.qb
variable {l : ℕ} [hl : Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {ζ : Qb}
def IsHomToZMod {A : Type} [CommGroup A] (ω : A → ZMod l) : Prop := ∀ a b, ω (a * b) = ω a + ω b
section grp
variable {A : Type} [CommGroup A] {ω : A → ZMod l}
def IsHomToZMod.homM (h : IsHomToZMod ω) : A →* Multiplicative (ZMod l) := MonoidHom.mk' (fun a => .ofAdd (ω a)) fun a b => congrArg Multiplicative.ofAdd (h a b)
lemma IsHomToZMod.powL (h : IsHomToZMod ω) (a : A) (n : ℕ) : ω (a ^ n) = n * ω a := (map_pow h.homM a n).trans (nsmul_eq_mul n (ω a))
lemma card_eq_pow_finrank_zmod (V : Type) [AddCommGroup V] [Module (ZMod l) V] [Finite V] : Nat.card V = l ^ Module.finrank (ZMod l) V := by
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod l), Nat.card_zmod]
lemma exists_additive_injective_of_card_le_pow (V : Type) [AddCommGroup V] [Module (ZMod l) V] [Finite V] {m : ℕ} (h : Nat.card V ≤ l ^ m) :
    ∃ f : V → Fin m → ZMod l, (∀ a b, f (a + b) = f a + f b) ∧ Function.Injective f := by
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  rw [card_eq_pow_finrank_zmod (l := l), Nat.pow_le_pow_iff_right hl.out.one_lt] at h
  obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := ZMod l) (M := V) (M' := Fin m → ZMod l)).1
    (by rw [Module.finrank_fin_fun]; exact h)
  exact ⟨f, map_add f, hf⟩
lemma dual (H : Subgroup A) (hH : ∀ a, a ^ l ∈ H) {m : ℕ} (h0 : H.index ≠ 0) (hm : H.index ≤ l ^ m) :
    ∃ ω : Fin m → A → ZMod l, (∀ k, IsHomToZMod (ω k)) ∧ ∀ a, (∀ k, ω k a = 0) ↔ a ∈ H := by
  have tor : ∀ v : Additive (A ⧸ H), l • v = 0 := fun v => by
    obtain ⟨a, e⟩ := QuotientGroup.mk_surjective v.toMul
    change v.toMul ^ l = 1
    rw [← e, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hH a
  have : NeZero l := ⟨hl.out.ne_zero⟩
  let _ : Module (ZMod l) (Additive (A ⧸ H)) := AddCommMonoid.zmodModule tor
  have : Finite (A ⧸ H) := Nat.finite_of_card_ne_zero h0
  have : Finite (Additive (A ⧸ H)) := ‹Finite (A ⧸ H)›
  obtain ⟨f, fa, hf⟩ := exists_additive_injective_of_card_le_pow (l := l) (Additive (A ⧸ H)) (m := m) hm
  refine ⟨fun k a => f (Additive.ofMul (a : A ⧸ H)) k, fun k a b => ?_, fun a => ?_⟩
  · show f (Additive.ofMul ((a * b : A) : A ⧸ H)) k = _
    rw [QuotientGroup.mk_mul, ofMul_mul, fa]; rfl
  have f0 : f 0 = 0 := by simpa using fa 0 0
  rw [← QuotientGroup.eq_one_iff, ← ofMul_eq_zero]
  conv_rhs => rw [← hf.eq_iff, f0, funext_iff]
  rfl
end grp
lemma ord_pos_of_mem (m : (l : Zb) ∈ x.P) : 0 < od (K.nu hl.out.pos x.v) := by
  have : (l : 𝓞 x.k) ∈ x.v.asIdeal := by rw [← x.ov, Ideal.mem_under, map_natCast]; exact m
  have h := (x.v.valuation_lt_one_iff_mem (K := x.k) _).2 this
  have e : Valued.v (algebraMap x.k (FinitePlaceCompletion x.v) ((l : 𝓞 x.k) : x.k)) = Valued.v (K.nu hl.out.pos x.v : FinitePlaceCompletion x.v) := by
    rw [K.nu_val]; congr 1; simp
  rw [← val_alg, e, completion_valued_eq_exp_neg_ord₂, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega
lemma q_deg (m : (l : Zb) ∈ x.P) :
    Ideal.absNorm x.v.asIdeal ^ (od (K.nu hl.out.pos x.v)).toNat ≤ l ^ PerfectRingCohomology.deg l x.k x.P := by
  have := x.fd
  have := x.max
  let o := ptP ⊥ inferInstance x.P x.max
  have le : o.IsLocalExtension x := ⟨bot_le, rfl⟩
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ (k := ⊥) (k' := x.k) bot_le x.P
  obtain ⟨g, hg⟩ := (liesOver_inclusion_of_le le).ex
  have a1 := L.ex_val hg (L.val_e le) (K.nu hl.out.pos o.v : o.K)
  rw [K.nu_val, map_natCast, ← K.nu_val hl.out.pos, ← K.nu_val hl.out.pos, completion_valued_eq_exp_neg_ord₂, completion_valued_eq_exp_neg_ord₂, ← WithZero.exp_nsmul,
    WithZero.exp_inj] at a1
  have a2 := L.relIndex_eq_inertia_relIndex_mul le f0 hf
  have a3 := K.prod_norm hl.out.pos {o.v}
  rw [Finset.prod_singleton, ← (weil.phi o).2.2.2, show Module.finrank ℚ o.k = 1 from IntermediateField.finrank_bot,
    pow_one] at a3
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (ord_pos_of_mem (x := o) m).le
  generalize (LocalInertiaGroup x.k o.P).relIndex (LocalInertiaGroup o.k o.P) = E at a1 a2
  have a4 : od (K.nu hl.out.pos x.v) = (E * n : ℕ) := by
    rw [hn] at a1; simpa using a1
  rw [hn, Int.toNat_natCast] at a3
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex x.P x.max m
  have : Finite (x.k →+* Ql l) := Finite.of_equiv _ (RingHom.equivRatAlgHom (R := x.k) (S := Ql l)).symm
  have a5 : x.D.relIndex o.D ≤ PerfectRingCohomology.deg l x.k x.P := by
    rw [PerfectRingCohomology.deg, ← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective (fun t : o.D ⧸ x.D.subgroupOf o.D => (⟨(j.comp (ot t : Qb →+* Qb)).comp (algebraMap x.k Qb),
      _, PadicHodge.Ind.smul (by rw [show ot t • x.P = x.P from mem_Dec.1 (Subgroup.mem_inf.1 (cosetRep_mem t)).1]; exact hj), fun _ => rfl⟩ : PerfectRingCohomology.Emb l x.k x.P)) fun t t' H => ?_
    rw [← t.out_eq', ← t'.out_eq']
    refine QuotientGroup.eq.2 ⟨(Dec x.P).mul_mem ((Dec x.P).inv_mem (Subgroup.mem_inf.1 (cosetRep_mem t)).1)
      (Subgroup.mem_inf.1 (cosetRep_mem t')).1, mem_Gal.2 fun a ha => ?_⟩
    have : ot t a = ot t' a := j.injective (DFunLike.congr_fun (congrArg Subtype.val H) ⟨a, ha⟩)
    change (ot t)⁻¹ (ot t' a) = a
    rw [← this]; exact (ot t).symm_apply_apply a
  rw [a4, Int.toNat_natCast, ← (weil.phi x).2.2.2, Pt.q, show GaloisComparison.qq x.k x.P = o.q ^ f from hf, ← pow_mul,
    show f * (E * n) = n * (E * f) by ring, pow_mul]
  exact (Nat.pow_le_pow_left a3 _).trans (Nat.pow_le_pow_right hl.out.pos (a2 ▸ a5))
lemma mu_fin : Finite {z : x.K // z ^ l = 1} ∧ Nat.card {z : x.K // z ^ l = 1} ≤ l := by
  let e : {z : x.K // z ^ l = 1} ≃ rootsOfUnity l x.K :=
    (Equiv.subtypeEquivRight fun z => (Polynomial.mem_nthRoots hl.out.pos).symm).trans (rootsOfUnityEquivNthRoots _ _).symm
  exact ⟨.of_equiv _ e.symm, by rw [Nat.card_congr e]; exact card_rootsOfUnity _ _⟩
theorem chars (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) (m : (l : Zb) ∈ x.P) :
    ∃ ω : Fin (PerfectRingCohomology.deg l x.k x.P + 1 + if ∀ g ∈ x.D, ek l g = 1 then 1 else 0) → x.Kˣ → ZMod l,
      (∀ k, IsHomToZMod (ω k)) ∧ ∀ a, (∀ k, ω k a = 0) ↔ ∃ b, b ^ l = a := by
  refine dual (K.PowerSubgroup₂ l x.Kˣ) (fun a => ⟨a, rfl⟩) (K.idx_fin (locPow herbrandQuotientProperties_holds) hl.out.pos x.v).1 ?_
  rw [locPow herbrandQuotientProperties_holds _ _ _ _ (K.nu_val hl.out.pos x.v), pow_add, pow_succ, mul_assoc (l ^ _), mul_comm (l ^ _)]
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) (q_deg m)
  split_ifs with c
  · rw [pow_one]; exact mu_fin.2
  push Not at c
  obtain ⟨g, hg, c⟩ := c
  have := (mu_fin (l := l) (x := x)).1
  have : ∀ u : {z : x.K // z ^ l = 1}, u.1 = 1 := fun u => by
    obtain ⟨i, hi⟩ := exists_zeta_eq_of_pow_eq_one (j := j) z (u := e u) (by rw [← map_pow, u.2, map_one])
    have := gm_e h hg u
    rw [← hi, galois_zeta z h hg] at this
    obtain rfl : i = 0 := by_contra fun n => c (by rw [ek, (mul_eq_right₀ n).1 (zeta_injective z this), natCast_val_eq_zmodEmbedding, map_one])
    exact e.injective (by rw [← hi, zeta, zmodPow_zero, map_one, map_one])
  exact Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => Subtype.ext (by rw [this, this])⟩
theorem ramChar (m : (l : Zb) ∈ x.P) : ∃ (ω : x.Kˣ → ZMod l) (u : x.Kˣ), IsHomToZMod ω ∧ od u = 0 ∧ ω u ≠ 0 ∧ ∀ z, z ^ l = 1 → ω z = 0 := by
  let H := K.PowerSubgroup₂ l x.Kˣ ⊔ (powMonoidHom l : x.Kˣ →* x.Kˣ).ker
  have i0 := (K.idx_fin (locPow herbrandQuotientProperties_holds) hl.out.pos x.v).1
  have h0 : H.index ≠ 0 := fun e => i0 (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le le_sup_left))
  obtain ⟨ω, a, b⟩ := dual H (fun a => Subgroup.mem_sup_left ⟨a, rfl⟩) h0 (Nat.lt_pow_self hl.out.one_lt).le
  obtain ⟨u, u0, hu⟩ : ∃ u, od u = 0 ∧ u ∉ H := by
    by_contra! c
    obtain ⟨π, hπ⟩ := ex_pi x.v
    have := (mu_fin (l := l) (x := x)).1
    have hc := Nat.card_le_card_of_surjective (fun p : ZMod l × {z : x.K // z ^ l = 1} => ((π ^ p.1.val * Units.mk0 p.2.1 (fun e => by
      simpa [e, hl.out.ne_zero] using p.2.2) : x.Kˣ) : x.Kˣ ⧸ K.PowerSubgroup₂ l x.Kˣ)) fun v => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective v
        obtain ⟨_, ⟨y, rfl⟩, w, hw, e⟩ := Subgroup.mem_sup.1 (c (a * π ^ (-od a)) (by rw [completion_ord_mul, completion_ord_zpow, hπ]; ring))
        obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((od a : ZMod l).val : ℤ) (od a) l).1 (by simp)
        have ea : a = y ^ l * w * π ^ od a := by
          rw [powMonoidHom_apply] at e
          rw [e, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
        refine ⟨⟨od a, w, by simpa using congrArg Units.val hw⟩, ?_⟩
        have q1 : ((y ^ l : x.Kˣ) : x.Kˣ ⧸ K.PowerSubgroup₂ l x.Kˣ) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨y, rfl⟩
        have q2 : ((π : x.Kˣ) : x.Kˣ ⧸ K.PowerSubgroup₂ l x.Kˣ) ^ l = 1 := by
          rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 ⟨π, rfl⟩
        have ev : od a = ((od a : ZMod l).val : ℤ) + l * t := by linarith
        simp only [Units.mk0_val]
        rw [QuotientGroup.mk_mul]
        conv_rhs => rw [ea, QuotientGroup.mk_mul, QuotientGroup.mk_mul, q1, one_mul, QuotientGroup.mk_zpow, ev, zpow_add, zpow_mul]
        simp only [zpow_natCast, q2, one_zpow, mul_one, QuotientGroup.mk_pow]
        exact mul_comm _ _
    rw [Nat.card_prod, Nat.card_zmod] at hc
    change (K.PowerSubgroup₂ l x.Kˣ).index ≤ _ at hc
    rw [locPow herbrandQuotientProperties_holds _ _ _ _ (K.nu_val hl.out.pos x.v)] at hc
    have : Nonempty {z : x.K // z ^ l = 1} := ⟨⟨1, one_pow _⟩⟩
    have M0 := Nat.card_pos (α := {z : x.K // z ^ l = 1})
    refine absurd hc (not_le.2 (lt_mul_of_one_lt_right (Nat.mul_pos hl.out.pos M0) (one_lt_pow₀ ?_ ?_)))
    · rw [← (weil.phi x).2.2.2]; exact (weil.phi x).2.2.1
    · have := ord_pos_of_mem m; omega
  obtain ⟨k, hk⟩ := not_forall.1 (mt (b u).1 hu)
  exact ⟨ω k, u, a k, u0, hk, fun z hz => (b z).2 (Subgroup.mem_sup_right hz) k⟩
theorem galChar {ω : x.Kˣ → ZMod l} (h : IsHomToZMod ω) : ∃ η, IsAdditiveCharacterModL x.D η ∧ ∀ a (g : x.D), localArtinMap₂ x a = toAb g → η g = ω a := by
  obtain ⟨y, hy, e⟩ := (ClassFieldsTheory.classFieldTheory_of_reciprocity.le x h.homM.ker).2 ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1)
    ((pow_nhds x.v hl.out.ne_zero).mono (by
      rintro _ ⟨a, rfl⟩; show Multiplicative.ofAdd (ω (a ^ l)) = Multiplicative.ofAdd 0; rw [h.powL]; simp)), inferInstance⟩
  obtain ⟨p, q⟩ := (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y hy
  choose a r a1 a2 using q
  let η : G → ZMod l := fun g => if m : g ∈ x.D then ω (a ⟨g, m⟩) else 0
  have key : ∀ b (g' g : x.D), localArtinMap₂ x b = toAb g' → (g' : G)⁻¹ * g ∈ y.D → η g = ω b := fun b g' g e1 m => by
    have := (p ((a g)⁻¹ * b) ((r g)⁻¹ * g') (by rw [map_mul, map_inv, a1, e1]; rfl)).1
      (by simpa [mul_assoc] using mul_mem (a2 g) (inv_mem m))
    rw [← e] at this
    have e2 := h (a g) ((a g)⁻¹ * b)
    rw [mul_inv_cancel_left, show ω ((a g)⁻¹ * b) = 0 from ofAdd_eq_one.1 (MonoidHom.mem_ker.1 this), add_zero] at e2
    rw [e2]; exact dif_pos g.2
  refine ⟨η, ⟨fun g m g' m' => ?_, y.k, y.fd, fun g m g' m' => ?_⟩, fun b g e1 => key b g g e1 (by simp)⟩
  · lift g to x.D using m
    lift g' to x.D using m'
    rw [key _ _ g (a1 g) (a2 g), key _ _ g' (a1 g') (a2 g'), ← h]
    refine key _ (r g * r g') (g * g') (by rw [map_mul, a1, a1]; rfl) ?_
    simpa [mul_assoc] using mul_mem (mul_mem (hy.2 _ (x.D.inv_mem (r g').2) _ (x.D.mul_mem (x.D.inv_mem (r g).2) g.2)) (a2 g)) (a2 g')
  · rw [key _ _ ⟨g, m⟩ (a1 _) (a2 _)]
    refine key _ _ ⟨_, mul_mem m m'.1⟩ (a1 _) ?_
    simpa [mul_assoc] using mul_mem (a2 ⟨g, m⟩) (ab_D hy.1 ▸ m')
theorem unrNorm {η : G → ZMod l} (t : IsAdditiveCharacterModL x.D η) (u : ∀ g ∈ Ine x.P ⊓ Gal x.k, η g = 0) (n : ∃ g ∈ x.D, η g ≠ 0) {b : x.Kˣ}
    (hb : ∀ g : x.D, localArtinMap₂ x b = toAb g → η g = 0) : (od b : ZMod l) = 0 := by
  have := x.fd
  have := x.max
  obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
  have m := WeilDeligneTheory.frob_loc hφ
  have key : ∀ g ∈ x.D, ∀ n, IsDeg x.k x.P g n → η g = n * η φ := fun g hg n d => by
    have e1 := t.1 _ (x.D.zpow_mem m n) _ (x.D.mul_mem (x.D.inv_mem (x.D.zpow_mem m n)) hg)
    rw [mul_inv_cancel_left, u _ ((isDeg_iff hφ).1 d), add_zero] at e1
    exact e1.trans ((map_zpow (homAdd t) ⟨φ, m⟩ n).trans (zsmul_eq_mul (η φ) n))
  obtain ⟨g, e1⟩ := toAb_surj (localArtinMap₂ x b)
  refine (mul_eq_zero.1 ((key _ g.2 _ (phi_deg (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x) e1)).symm.trans (hb g e1))).resolve_right fun c => ?_
  obtain ⟨g, hg, n⟩ := n
  obtain ⟨N, fN, hN⟩ := t.2
  obtain ⟨w, a, b⟩ := exists_mem_weilGroup_inv_mul_mem_gal N hg
  have := hN w (weilGroup_le_loc a) _ ⟨x.D.mul_mem (x.D.inv_mem (weilGroup_le_loc a)) hg, b⟩
  rw [mul_inv_cancel_left, key w (weilGroup_le_loc a) _ (isDeg_deg a), c, mul_zero] at this
  exact n this
end TotallyRealModularity.H.qb
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT
open TotallyRealModularity.P.H TotallyRealModularity.H.r TotallyRealModularity.Q
open TotallyRealModularity.G (ek)
open Module
noncomputable section
namespace TotallyRealModularity.H.qb
variable {l : ℕ} [hl : Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {ζ : Qb}
abbrev algKl (l : ℕ) [Fact l.Prime] : Algebra (ZMod l) (kl l) := ZMod.algebra (kl l) l
attribute [local instance] algKl
lemma ek_eq_algebraMap_eb (g : G) : ek l g = algebraMap (ZMod l) (kl l) (eb l g) := ZMod.natCast_val _
lemma val_alg (r : ZMod l) : ((r.val : ℕ) : kl l) = algebraMap (ZMod l) (kl l) r := ZMod.natCast_val _
lemma dual_alg (φ : Module.Dual (ZMod l) (kl l)) (r : ZMod l) (y : kl l) : φ (algebraMap (ZMod l) (kl l) r * y) = r * φ y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
def dualMulLeft₂ (φ : Module.Dual (ZMod l) (kl l)) (a : kl l) : Module.Dual (ZMod l) (kl l) :=
  φ ∘ₗ (LinearMap.mulLeft (ZMod l) a)
lemma dualMulLeft_apply₂ (φ : Module.Dual (ZMod l) (kl l)) (a y : kl l) : dualMulLeft₂ φ a y = φ (a * y) := rfl
lemma isKummerCocycleOf_congr {f f' : G → ZMod l} (h : ∀ g ∈ x.D, f g = f' g) : IsKummerCocycleOf j ζ e f = IsKummerCocycleOf j ζ e f' :=
  funext fun a => propext (exists_congr fun β => and_congr_right fun _ => forall₂_congr fun g m => by rw [h g m])
lemma isKummerCocycleOf_one {f : G → ZMod l} (h : ∀ g ∈ x.D, f g = 0) : IsKummerCocycleOf j ζ e f 1 :=
  ⟨1, by simp, fun g m => by rw [map_one, h g m, zeta, zmodPow_zero, map_one, mul_one]⟩
lemma isKummerCocycleOf_add (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {f f' : G → ZMod l} {a a' : x.Kˣ} (k : IsKummerCocycleOf j ζ e f a)
    (k' : IsKummerCocycleOf j ζ e f' a') : IsKummerCocycleOf j ζ e (f + f') (a * a') := by
  have := isKummerCocycleOf_linear_combination z h k k' 1 0
  rwa [ZMod.val_one, pow_one, isKummerCocycleOf_congr (f' := f + f') fun g _ => by simp] at this
lemma isKummerCocycleOf_sum (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {I : Type} (s : Finset I) {f : I → G → ZMod l} {a : I → x.Kˣ}
    (k : ∀ i, IsKummerCocycleOf j ζ e (f i) (a i)) : IsKummerCocycleOf j ζ e (∑ i ∈ s, f i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isKummerCocycleOf_one (j := j) (e := e) (ζ := ζ) (f := 0) fun _ _ => rfl
  | insert i s n ih => rw [Finset.sum_insert n, Finset.prod_insert n]; exact isKummerCocycleOf_add z h (k i) ih
def kummerClassValue (j : Qb →+* Ql l) (ζ : Qb) (e : x.K →+* Ql l) (ω : x.Kˣ → ZMod l) (f : G → ZMod l) : ZMod l :=
  ω (Classical.epsilon (IsKummerCocycleOf j ζ e f))
lemma nu_congr (ω : x.Kˣ → ZMod l) {f f' : G → ZMod l} (h : ∀ g ∈ x.D, f g = f' g) : kummerClassValue j ζ e ω f = kummerClassValue j ζ e ω f' := by
  rw [kummerClassValue, kummerClassValue, isKummerCocycleOf_congr h]
lemma nu_eq (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {ω : x.Kˣ → ZMod l} (hω : IsHomToZMod ω) {f : G → ZMod l} {a : x.Kˣ}
    (k : IsKummerCocycleOf j ζ e f a) : kummerClassValue j ζ e ω f = ω a := by
  obtain ⟨b, hb⟩ := isKummerCocycleOf_unique_mod_pow z h (Classical.epsilon_spec (p := IsKummerCocycleOf j ζ e f) ⟨a, k⟩) k
  rw [kummerClassValue, hb, hω, hω.powL]; simp
lemma isModLCocycle_dual {D : Subgroup G} {c : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle ⊤ D c) (φ : Module.Dual (ZMod l) (kl l)) : IsModLCocycle D fun g => φ (c g) := by
  refine ⟨fun g m g' m' => show φ (c (g * g')) = φ (c g) + eb l g * φ (c g') by
    rw [hc.1 g m g' m', map_add, ek_eq_algebraMap_eb, dual_alg], ?_⟩
  obtain ⟨N, fN, hN⟩ := hc.2.1
  exact ⟨N, fN, fun g m g' m' => show φ (c (g * g')) = φ (c g) by rw [hN g m g' m']⟩
lemma fin_im {D : Subgroup G} {c : G → kl l} (hc : IsOpenSubgroupInvariant D c) : (c '' D).Finite := by
  obtain ⟨N, fN, hN⟩ := hc
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  have : Finite (D ⧸ (Gal N).subgroupOf D) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range fun q : D ⧸ (Gal N).subgroupOf D => c (q.out : D)).subset ?_
  rintro _ ⟨g, m, rfl⟩
  obtain ⟨h, e1⟩ := QuotientGroup.mk_out_eq_mul ((Gal N).subgroupOf D) ⟨g, m⟩
  refine ⟨(⟨g, m⟩ : D), ?_⟩
  show c ((Quotient.out ((⟨g, m⟩ : D) : D ⧸ (Gal N).subgroupOf D) : D) : G) = c g
  rw [e1, Subgroup.coe_mul]
  exact hN g m _ ⟨(h : D).2, h.2⟩
def kummerClassInvariant (j : Qb →+* Ql l) (ζ : Qb) (e : x.K →+* Ql l) (ω : x.Kˣ → ZMod l) (c : G → kl l) : kl l :=
  Classical.epsilon fun t => ∀ φ : Module.Dual (ZMod l) (kl l), φ t = kummerClassValue j ζ e ω fun g => φ (c g)
lemma kummerClassInvariant_congr (ω : x.Kˣ → ZMod l) {c c' : G → kl l} (h : ∀ g ∈ x.D, c g = c' g) : kummerClassInvariant j ζ e ω c = kummerClassInvariant j ζ e ω c' := by
  rw [kummerClassInvariant, kummerClassInvariant]; congr; funext t; refine propext (forall_congr' fun φ => ?_)
  rw [nu_congr ω fun g m => by rw [h g m]]
section
variable (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {ω : x.Kˣ → ZMod l} (hω : IsHomToZMod ω)
include z h hω
lemma nu_lin {D : Subgroup G} (hD : D = x.D) {c : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle ⊤ D c) (r : ZMod l) (φ ψ : Module.Dual (ZMod l) (kl l)) :
    kummerClassValue j ζ e ω (fun g => (r • φ + ψ) (c g)) = r * kummerClassValue j ζ e ω (fun g => φ (c g)) + kummerClassValue j ζ e ω (fun g => ψ (c g)) := by
  subst hD
  obtain ⟨a, k⟩ := exists_isKummerCocycleOf_of_cocycle z h (isModLCocycle_dual hc φ)
  obtain ⟨a', k'⟩ := exists_isKummerCocycleOf_of_cocycle z h (isModLCocycle_dual hc ψ)
  have := isKummerCocycleOf_linear_combination z h k k' r 0
  rw [isKummerCocycleOf_congr (f' := fun g => (r • φ + ψ) (c g)) fun g _ => by simp] at this
  rw [nu_eq z h hω this, nu_eq z h hω k, nu_eq z h hω k', hω, hω.powL, ZMod.natCast_zmod_val]
lemma dual_kummerClassInvariant {c : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle ⊤ x.D c) (φ : Module.Dual (ZMod l) (kl l)) :
    φ (kummerClassInvariant j ζ e ω c) = kummerClassValue j ζ e ω fun g => φ (c g) := by
  refine Classical.epsilon_spec (p := fun t => ∀ φ : Module.Dual (ZMod l) (kl l), φ t = kummerClassValue j ζ e ω fun g => φ (c g)) ?_ φ
  have w1 : ω 1 = 0 := by have := hω 1 1; rw [mul_one] at this; linear_combination -this
  have nz : kummerClassValue j ζ e ω (fun _ => 0) = 0 := by rw [nu_eq z h hω (isKummerCocycleOf_one (f := fun _ => 0) fun _ _ => rfl)]; exact w1
  let S := Submodule.span (ZMod l) (c '' x.D)
  have : FiniteDimensional (ZMod l) S := FiniteDimensional.span_of_finite _ (fin_im hc.2.1)
  let Λ : Module.Dual (ZMod l) (Module.Dual (ZMod l) (kl l)) :=
    { toFun := fun φ => kummerClassValue j ζ e ω fun g => φ (c g)
      map_add' := fun φ ψ => by simpa using nu_lin z h hω rfl hc 1 φ ψ
      map_smul' := fun r φ => by simpa [nz] using nu_lin z h hω rfl hc r φ 0 }
  have m : Λ ∈ S.dualAnnihilator.dualAnnihilator := (Submodule.mem_dualAnnihilator _).2 fun φ hφ => by
    have e0 : ∀ g ∈ x.D, φ (c g) = 0 := fun g m =>
      (Submodule.mem_dualAnnihilator _).1 hφ _ (Submodule.subset_span ⟨g, m, rfl⟩)
    change kummerClassValue j ζ e ω _ = 0
    rw [nu_eq z h hω (isKummerCocycleOf_one e0)]; exact w1
  rw [Subspace.dualAnnihilator_dualAnnihilator_eq_map] at m
  obtain ⟨t, -, ht⟩ := m
  exact ⟨t, fun φ => LinearMap.congr_fun ht φ⟩
end
lemma sepDual {u v : kl l} (H : ∀ φ : Dual (ZMod l) (kl l), φ u = φ v) : u = v := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff (ZMod l)]
  intro φ; rw [map_sub, H φ, sub_self]
lemma dual_residualCyclotomic_sub_one_mul (φ : Dual (ZMod l) (kl l)) (g : G) (y : kl l) : φ ((ek l g - 1) * y) = (eb l g - 1) * φ y := by
  rw [ek_eq_algebraMap_eb, ← map_one (algebraMap (ZMod l) (kl l)), ← map_sub, dual_alg]
lemma eb_eq_one_of_fixes_primitiveRoot (z : IsPrimitiveRoot ζ l) {g : G} (h : g ζ = ζ) : eb l g = 1 := by
  have := act_z g z.pow_eq_one
  rw [h] at this
  exact ZMod.val_injective _ (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by rw [← zp, ← this, ZMod.val_one, pow_one]))
lemma ZK_top_mul_add_add_coboundary (z : IsPrimitiveRoot ζ l) {D : Subgroup G} {c c' : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle ⊤ D c) (hc' : IsLocallyConstantCyclotomicCocycle ⊤ D c') (a b : kl l) :
    IsLocallyConstantCyclotomicCocycle ⊤ D fun g => a * c g + c' g + (ek l g - 1) * b := by
  refine ⟨fun g m g' m' => ?_, lc_iff.2 ((((lc_iff.1 hc.2.1).and (lc_iff.1 hc'.2.1)).and (nr_fix D ζ)).mono
    fun h _ p g m => ?_), fun _ _ => Subfield.mem_top _⟩
  · have e1 : ek l (g * g') = ek l g * ek l g' := by rw [ek_eq_algebraMap_eb, ek_eq_algebraMap_eb, ek_eq_algebraMap_eb, modCyclotomic_mul, map_mul]
    simp only [e1, hc.1 g m g' m', hc'.1 g m g' m']; ring
  · rw [p.1.1 g m, p.1.2 g m, ek_eq_algebraMap_eb, ek_eq_algebraMap_eb, modCyclotomic_mul, eb_eq_one_of_fixes_primitiveRoot z p.2, mul_one]
lemma cob_of {D : Subgroup G} {C : G → kl l} (H : ∀ φ : Dual (ZMod l) (kl l), ∃ β, ∀ g ∈ D, φ (C g) = (eb l g - 1) * β) :
    ∃ B, ∀ g ∈ D, C g = (ek l g - 1) * B := by
  have inj := (algebraMap (ZMod l) (kl l)).injective
  by_cases hh : ∃ g₀ ∈ D, eb l g₀ ≠ 1
  · obtain ⟨g₀, m₀, n⟩ := hh
    have n' : ek l g₀ - 1 ≠ 0 := by
      rw [ek_eq_algebraMap_eb, sub_ne_zero, ← map_one (algebraMap (ZMod l) (kl l))]; exact fun e => n (inj e)
    refine ⟨C g₀ / (ek l g₀ - 1), fun g m => ?_⟩
    have : (ek l g₀ - 1) * C g = (ek l g - 1) * C g₀ := sepDual fun φ => by
      obtain ⟨β, hβ⟩ := H φ
      rw [dual_residualCyclotomic_sub_one_mul, dual_residualCyclotomic_sub_one_mul, hβ g m, hβ g₀ m₀]; ring
    field_simp; linear_combination this
  · push Not at hh
    refine ⟨0, fun g m => sepDual fun φ => ?_⟩
    obtain ⟨β, hβ⟩ := H φ
    rw [hβ g m, hh g m, mul_zero, map_zero]; ring
lemma isHomToZMod_map_prod {A : Type} [CommGroup A] {ω : A → ZMod l} (hω : IsHomToZMod ω) {I : Type} (s : Finset I) (a : I → A) :
    ω (∏ i ∈ s, a i) = ∑ i ∈ s, ω (a i) := by
  induction s using Finset.induction_on with
  | empty => have := hω 1 1; rw [mul_one] at this; simp only [Finset.prod_empty, Finset.sum_empty]; linear_combination -this
  | insert i s n ih => rw [Finset.prod_insert n, Finset.sum_insert n, hω, ih]
section
variable (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e)
include z h
lemma kummerClassInvariant_linear {ω : x.Kˣ → ZMod l} (hω : IsHomToZMod ω) {c c' : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle ⊤ x.D c) (hc' : IsLocallyConstantCyclotomicCocycle ⊤ x.D c') (a b : kl l) :
    kummerClassInvariant j ζ e ω (fun g => a * c g + c' g + (ek l g - 1) * b) = a * kummerClassInvariant j ζ e ω c + kummerClassInvariant j ζ e ω c' := sepDual fun φ => by
  obtain ⟨a₁, k₁⟩ := exists_isKummerCocycleOf_of_cocycle z h (isModLCocycle_dual hc (dualMulLeft₂ φ a))
  obtain ⟨a₂, k₂⟩ := exists_isKummerCocycleOf_of_cocycle z h (isModLCocycle_dual hc' φ)
  have k := isKummerCocycleOf_linear_combination z h k₁ k₂ 1 (φ b)
  rw [isKummerCocycleOf_congr (f' := fun g => φ (a * c g + c' g + (ek l g - 1) * b)) fun g _ => by
    rw [map_add, map_add, dual_residualCyclotomic_sub_one_mul, ← dualMulLeft_apply₂, one_mul]] at k
  rw [dual_kummerClassInvariant z h hω (ZK_top_mul_add_add_coboundary z hc hc' a b), nu_eq z h hω k, map_add, ← dualMulLeft_apply₂, dual_kummerClassInvariant z h hω hc, dual_kummerClassInvariant z h hω hc',
    nu_eq z h hω k₁, nu_eq z h hω k₂, hω, ZMod.val_one, pow_one]
lemma kummerClassInvariant_mem {ω : x.Kˣ → ZMod l} (hω : IsHomToZMod ω) {k : Subfield (kl l)} {c : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle k x.D c) : kummerClassInvariant j ζ e ω c ∈ k := by
  have w1 : ω 1 = 0 := by have := hω 1 1; rw [mul_one] at this; linear_combination -this
  have hc' : IsLocallyConstantCyclotomicCocycle ⊤ x.D c := ⟨hc.1, hc.2.1, fun _ _ => Subfield.mem_top _⟩
  let W := Submodule.span (ZMod l) (k : Set (kl l))
  have m : kummerClassInvariant j ζ e ω c ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ hφ => by
    rw [dual_kummerClassInvariant z h hω hc', nu_eq z h hω (isKummerCocycleOf_one fun g m => (Submodule.mem_dualAnnihilator _).1 hφ _
      (Submodule.subset_span (hc.2.2 g m))), w1]
  refine Submodule.span_induction (fun y hy => hy) k.zero_mem (fun _ _ _ _ => k.add_mem) (fun r y _ hy => ?_) m
  rw [Algebra.smul_def, ← val_alg]; exact k.mul_mem (natCast_mem k _) hy
lemma exists_coboundary_relation_of_lt {m : ℕ} (ω : Fin m → x.Kˣ → ZMod l) (hω : ∀ k, IsHomToZMod (ω k)) (hk : ∀ a, (∀ k, ω k a = 0) ↔ ∃ b, b ^ l = a)
    {n : ℕ} (c : Fin n → G → kl l) (hn : m < n) (hc : ∀ i, IsLocallyConstantCyclotomicCocycle ⊤ x.D (c i)) :
    ∃ (a : Fin n → kl l) (b : kl l), a ≠ 0 ∧ ∀ g ∈ x.D, ∑ i, a i * c i g = (ek l g - 1) * b := by
  let w : Fin n → Fin m → kl l := fun i k => kummerClassInvariant j ζ e (ω k) (c i)
  have : ¬ LinearIndependent (kl l) w := fun li => by
    have := LinearIndependent.fintype_card_le_finrank li
    rw [Fintype.card_fin, Module.finrank_fin_fun] at this; omega
  obtain ⟨a, s0, i, ai⟩ := Fintype.not_linearIndependent_iff.1 this
  obtain ⟨b, hb⟩ := cob_of (D := x.D) (C := fun g => ∑ i, a i * c i g) fun φ => by
    choose A k using fun i => exists_isKummerCocycleOf_of_cocycle z h (isModLCocycle_dual (hc i) (dualMulLeft₂ φ (a i)))
    have K := isKummerCocycleOf_sum z h Finset.univ k
    rw [isKummerCocycleOf_congr (f' := fun g => φ (∑ i, a i * c i g)) fun g _ => by simp [map_sum, dualMulLeft_apply₂]] at K
    obtain ⟨B, e1⟩ := (hk _).1 fun q => by
      rw [isHomToZMod_map_prod (hω q)]
      have : ∀ i, ω q (A i) = φ (a i * w i q) := fun i => by
        rw [← nu_eq z h (hω q) (k i), ← dual_kummerClassInvariant z h (hω q) (hc i), dualMulLeft_apply₂]
      rw [Finset.sum_congr rfl fun i _ => this i, ← map_sum]
      have := congrFun s0 q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [this, map_zero]
    rw [← e1] at K
    exact coboundary_of_isKummerCocycleOf_pow z h K
  exact ⟨a, b, fun H => ai (congrFun H i), hb⟩
end
def ordModL (l : ℕ) (x : Pt) (a : x.Kˣ) : ZMod l := ((od a : ℤ) : ZMod l)
lemma isHomToZMod_ordModL : IsHomToZMod (ordModL l x) := fun a b => by simp only [ordModL, completion_ord_mul, Int.cast_add]
lemma ord_one_unit : od (1 : x.Kˣ) = 0 := by have := completion_ord_mul (1 : x.Kˣ) 1; rw [mul_one] at this; omega
lemma torsion_od_eq_zero_of_pow_eq_one {u : x.Kˣ} (hu : u ^ l = 1) : od u = 0 := by
  have e1 := completion_ord_zpow u (l : ℤ)
  rw [zpow_natCast, hu, ord_one_unit, eq_comm, mul_eq_zero] at e1
  exact e1.resolve_left (by exact_mod_cast hl.out.ne_zero)
lemma ZK_bot_algebraMap_of_isModLCocycle {D : Subgroup G} {f : G → ZMod l} (hf : IsModLCocycle D f) : IsLocallyConstantCyclotomicCocycle ⊥ D fun g => algebraMap (ZMod l) (kl l) (f g) := by
  obtain ⟨hf, N, fN, hN⟩ := hf
  exact ⟨fun g m g' m' => by simp only [hf g m g' m', map_add, map_mul, ek_eq_algebraMap_eb], ⟨N, fN,
    fun g m g' m' => congrArg _ (hN g m g' m')⟩, fun g _ => show algebraMap (ZMod l) (kl l) (f g) ∈ ⊥ by rw [← val_alg]; exact natCast_mem _ _⟩
lemma ZK_top_of_ZK {k : Subfield (kl l)} {D : Subgroup G} {c : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle k D c) : IsLocallyConstantCyclotomicCocycle ⊤ D c :=
  ⟨hc.1, hc.2.1, fun _ _ => Subfield.mem_top _⟩
lemma dual_one (φ : Dual (ZMod l) (kl l)) (r : ZMod l) : φ (algebraMap (ZMod l) (kl l) r) = r * φ 1 := by
  rw [← dual_alg, mul_one]
lemma cup_dual {D : Subgroup G} {η : G → ZMod l} {c c₁ : G → kl l}
    (hc₁ : ∀ g ∈ D, ∀ h ∈ D, c₁ (g * h) = c₁ g + ek l g * c₁ h + ek l g * ((η g).val : kl l) * c h)
    (φ : Dual (ZMod l) (kl l)) : ∀ g ∈ D, ∀ h ∈ D,
      φ (c₁ (g * h)) = φ (c₁ g) + eb l g * φ (c₁ h) + eb l g * η g * φ (c h) := fun g m h m' => by
  rw [hc₁ g m h m', map_add, map_add, ek_eq_algebraMap_eb, dual_alg, val_alg, ← map_mul, dual_alg]
lemma lc_dual {D : Subgroup G} {c : G → kl l} (hc : IsOpenSubgroupInvariant D c) (φ : Dual (ZMod l) (kl l)) : IsOpenSubgroupInvariant D fun g => φ (c g) := by
  obtain ⟨N, fN, hN⟩ := hc
  exact ⟨N, fN, fun g m g' m' => congrArg φ (hN g m g' m')⟩
section
variable (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e)
include z h
lemma exists_kummerClassInvariant_ordModL_ne_zero : ∃ c, IsLocallyConstantCyclotomicCocycle ⊥ x.D c ∧ kummerClassInvariant j ζ e (ordModL l x) c ≠ 0 := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨f, hf, k⟩ := exists_isModLCocycle_isKummerCocycleOf z h π
  obtain ⟨φ, φ1⟩ := Projective.exists_dual_eq_one (ZMod l) (one_ne_zero (α := kl l))
  refine ⟨_, ZK_bot_algebraMap_of_isModLCocycle hf, fun H => ?_⟩
  have := dual_kummerClassInvariant z h isHomToZMod_ordModL (ZK_top_of_ZK (ZK_bot_algebraMap_of_isModLCocycle hf)) φ
  rw [H, map_zero, nu_congr _ (f' := f) fun g _ => by rw [dual_one, φ1, mul_one], nu_eq z h isHomToZMod_ordModL k, ordModL, hπ] at this
  exact zero_ne_one (this.trans Int.cast_one)
lemma kummerClassInvariant_eq_zero_of_unramified_cup {η : G → ZMod l} (t : IsAdditiveCharacterModL x.D η) (u : ∀ g ∈ Ine x.P ⊓ Gal x.k, η g = 0) (n : ∃ g ∈ x.D, η g ≠ 0)
    {c : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle ⊤ x.D c) (cup : CupProductIsCoboundary x.D (fun g => ((η g).val : kl l)) c) : kummerClassInvariant j ζ e (ordModL l x) c = 0 :=
  sepDual fun φ => by
    obtain ⟨c₁, lc₁, hc₁⟩ := cup
    obtain ⟨a, k⟩ := exists_isKummerCocycleOf_of_cocycle z h (isModLCocycle_dual hc φ)
    obtain ⟨b, hb, hη⟩ := core z h t n k (lc_dual lc₁ φ) (cup_dual hc₁ φ)
    have u0 := unrNorm t u n hη
    rw [map_zero, dual_kummerClassInvariant z h isHomToZMod_ordModL hc, nu_eq z h isHomToZMod_ordModL k, ordModL, (div_mul_cancel a b).symm, completion_ord_mul, torsion_od_eq_zero_of_pow_eq_one hb,
      zero_add, u0]
lemma exists_unit_cup_ne_zero_of_ramified (m : (l : Zb) ∈ x.P) : ∃ η : G → ZMod l, IsAdditiveCharacterModL x.D η ∧ ∃ c, IsLocallyConstantCyclotomicCocycle ⊥ x.D c ∧ kummerClassInvariant j ζ e (ordModL l x) c = 0 ∧
    ¬ CupProductIsCoboundary x.D (fun g => ((η g).val : kl l)) c := by
  obtain ⟨ω, u, hω, u0, un, uz⟩ := ramChar m
  obtain ⟨η, t, hη⟩ := galChar hω
  obtain ⟨f, hf, k⟩ := exists_isModLCocycle_isKummerCocycleOf z h u
  refine ⟨η, t, _, ZK_bot_algebraMap_of_isModLCocycle hf, sepDual fun φ => ?_, fun ⟨c₁, lc₁, hc₁⟩ => ?_⟩
  · have k' := isKummerCocycleOf_linear_combination z h k (isKummerCocycleOf_one (j := j) (ζ := ζ) (e := e) (f := 0) fun _ _ => rfl) (φ 1) 0
    rw [isKummerCocycleOf_congr (f' := fun g => φ (algebraMap (ZMod l) (kl l) (f g))) fun g _ => by simp [dual_one, mul_comm]] at k'
    rw [map_zero, dual_kummerClassInvariant z h isHomToZMod_ordModL (ZK_top_of_ZK (ZK_bot_algebraMap_of_isModLCocycle hf)), nu_eq z h isHomToZMod_ordModL k', isHomToZMod_ordModL, isHomToZMod_ordModL.powL, ordModL, ordModL, u0, ord_one_unit]
    simp
  · obtain ⟨φ, φ1⟩ := Projective.exists_dual_eq_one (ZMod l) (one_ne_zero (α := kl l))
    obtain ⟨g, eg⟩ := toAb_surj (localArtinMap₂ x u)
    have hc := cup_dual hc₁ φ
    simp only [dual_one, φ1, mul_one] at hc
    obtain ⟨b, hb, hb'⟩ := core z h t ⟨g, g.2, by rw [hη u g eg]; exact un⟩ k (lc_dual lc₁ φ) hc
    obtain ⟨g', eg'⟩ := toAb_surj (localArtinMap₂ x b)
    have := hω (u / b) b
    rw [div_mul_cancel, uz _ hb, ← hη b g' eg', hb' g' eg', add_zero] at this
    exact un this
end
end TotallyRealModularity.H.qb
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT
open TotallyRealModularity.P.H TotallyRealModularity.H.r TotallyRealModularity.H.qb
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.Q
theorem kummerLocalCohomologyValuation_holds : KummerLocalCohomologyValuation := by
  intro l _ F P _ t
  have := t.1
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P t.2.1 t.2.2
  obtain ⟨e, h⟩ := exists_emb (y := ptP F t.1 P t.2.1) hj
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  obtain ⟨ω, hω, hk⟩ := chars z h t.2.2
  refine ⟨kummerClassInvariant j ζ e (ordModL l (ptP F t.1 P t.2.1)), ?_, fun c c' a b hc hc' => ?_, fun c c' H => ?_, fun k c hc => ?_,
    fun n c hn hc => ?_, fun η u r n c hc cup => ?_, ?_⟩
  · obtain ⟨c, h1, h2⟩ := exists_kummerClassInvariant_ordModL_ne_zero z h
    exact ⟨c, h1, h2⟩
  · exact kummerClassInvariant_linear z h isHomToZMod_ordModL hc hc' a b
  · exact kummerClassInvariant_congr _ H
  · exact kummerClassInvariant_mem z h isHomToZMod_ordModL hc
  · exact exists_coboundary_relation_of_lt z h ω hω hk c hn hc
  · exact kummerClassInvariant_eq_zero_of_unramified_cup z h u r n hc cup
  · obtain ⟨η, u, c, h1, h2, h3⟩ := exists_unit_cup_ne_zero_of_ramified z h t.2.2
    exact ⟨η, u, c, h1, h2, h3⟩
theorem kummerLocalCohomology_holds : KummerLocalCohomology := fun l _ F P l2 t => by
  obtain ⟨v, -, r⟩ := kummerLocalCohomologyValuation_holds l F P l2 t
  exact ⟨v, r⟩
end TotallyRealModularity.Q
end
end
