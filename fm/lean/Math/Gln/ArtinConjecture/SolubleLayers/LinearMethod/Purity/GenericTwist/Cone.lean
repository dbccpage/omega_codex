import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.PolynomialWitnesses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.AuxiliaryFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.WreathPlucker
namespace ArtinSoluble.L.Purity₂.Gen
open Sys PreBlocks
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NontriviallyNormedField C] {Z : Sys p C} {N M L : Subgroup (𝔾 p)} {S T : Set (Place p)}
  {χ ν : 𝔾 p → Cˣ} {b h : Z.B.S} {c : 𝔾 p → ℤ_[p]} {n : ℕ} {v : Place p}

theorem hsub (h : IsHom L S c) {a b} (i : a ∈ L) (j : b ∈ L) : c (a * b⁻¹) = c a - c b :=
  eq_sub_of_add_eq (by rw [← h.add _ (mul_mem i (inv_mem j)) _ j, inv_mul_cancel_right])

theorem hpow (h : IsHom L S c) {a} (i : a ∈ L) (m : ℕ) : c (a ^ m) = m • c a := map_pow (toContinuousMonoidHom₂ h) ⟨a, i⟩ m

variable (N L S c n) in
structure Layer : Prop where
  hom : IsHom L S c
  one : ∃ g ∈ L, c g = 1
  mem : ∀ g, g ∈ N ↔ g ∈ L ∧ (p : ℤ_[p]) ^ n ∣ c g

namespace Layer
variable (k : Layer N L S c n)
include k

theorem le : N ≤ L := fun g m => ((k.mem g).1 m).1

theorem ab : ⁅L, L⁆ ≤ N := Subgroup.commutator_le.2 fun a i b j => (k.mem _).2 ⟨L.commutator_le_self (Subgroup.commutator_mem_commutator i j), by
  rw [commutatorElement_def, hsub k.hom (mul_mem (mul_mem i j) (inv_mem i)) j, hsub k.hom (mul_mem i j) i, k.hom.add a i b j]; simp⟩

theorem gal : Galois N L := ⟨k.le, fun _ i _ j => (N.mul_mem_cancel_right (inv_mem j)).1 (k.ab (Subgroup.commutator_mem_commutator i (k.le j)))⟩

theorem unr (s : S ⊆ T) : UnramOutside L N T := fun w n g m => (k.mem g).2 ⟨m.2, by simp [k.hom.unr w (mt (@s w) n) g m.1 m.2]⟩

theorem index : N.relIndex L = p ^ n := by
  let f := ((Aux.red p n).comp (toContinuousMonoidHom₂ k.hom)).toMonoidHom
  obtain ⟨g, m, e⟩ := k.one
  rw [Subgroup.relIndex, show N.subgroupOf L = f.ker from Subgroup.ext fun g => (k.mem g).trans ((and_iff_right g.2).trans Aux.toZModPow_eq_zero.symm),
    Subgroup.index_ker, f.range_eq_top.2 fun a => ⟨⟨g, m⟩ ^ a.toAdd.val, ?_⟩]
  · simp
  change (c (g ^ a.toAdd.val)).toZModPow n = a.toAdd
  rw [hpow k.hom m, e, nsmul_one, map_natCast, ZMod.natCast_zmod_val]
end Layer

theorem odd (Z : Sys p C) : Odd p := hp.1.odd_of_ne_two (by have := Z.seven_le; omega)

theorem smul_iff {a l : 𝔾 p} : a • b = l • b ↔ a • Z.place b = l • Z.place b := by
  rw [← inv_smul_eq_iff, ← mul_smul, Z.smul_eq, ← inv_smul_eq_iff, ← mul_smul]; exact MulAction.mem_stabilizer_iff

theorem nonSplit (h : ∀ l ∈ L, ∃ g ∈ (Z.place b).D, l * g⁻¹ ∈ N) : NonSplit N L b := fun l m =>
  let ⟨g, d, k⟩ := h l m; ⟨_, k, by rw [mul_smul, (Z.smul_eq _ _).2 (inv_mem d)]⟩

variable (Z) in
theorem at_smul : ∀ l ∈ L, ∀ s, l • s ∈ Z.at L v ↔ s ∈ Z.at L v := fun l m s => by
  rw [PreSys.at, Set.mem_preimage, Z.place_smul]; exact smul_mem_orb m

variable [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] [CharZero C] (t : Z.Twist L S χ)

theorem PolynomialWitness.ev {A} (w : PolynomialWitness (B := Z.B) N L ν A) (k : Z.Twist N S ν) (a : A χ (Z.z N S (χ * ν))) : ∀ᶠ a in gen t, A a.2 (Z.z N a.1 (a.2 * ν)) :=
  ((isOpenProp' Z N L ν w.le A w.smul w.wit).ev t t.level le_rfl t1 ⟨k, by rwa [mul_one]⟩).mono fun _ => And.right

theorem PolynomialWitness.ev_one {A} (w : PolynomialWitness (B := Z.B) L L 1 A) (a : A χ (Z.z L S χ)) : ∀ᶠ a in gen t, A a.2 (Z.z L a.1 a.2) := by
  simpa only [mul_one] using w.ev t (twist_of_toral (F := ∅) t t1) (by rwa [mul_one])

theorem ev_regular (o : Z.Ok N) (gal : Galois N L) (l : IsLevel Z.K T) (u : UnramOutside L N T) : ∀ᶠ a in gen t, Z.Regular N L a.1 a.2 := by
  obtain ⟨_, _, a, b, c, d⟩ := exists_regular (twist_mono_level t (t.level.union (l.1.mono (Z.reach t.ok).le)) Set.subset_union_left) o gal fun w n => u w (fun m => n (Or.inr m))
  exact (isOpenProp_regular o t.ok gal).ev t a (Set.subset_union_left.trans b) c d

theorem Layer.ev (k : Layer N L T c n) (l : IsLevel Z.K T) [N.FiniteIndex] (e : ∀ᶠ a in gen t, Mixed L b h a.2 (Z.z M a.1 (a.2 * ν))) (le : M ≤ L) :
    ∀ᶠ a in gen t, ∀ η, CharOf N L η → Mixed L b h (a.2 * η) (Z.z M a.1 (a.2 * (ν * η))) := by
  have tor : ∀ η : {η : 𝔾 p → Cˣ // CharOf N L η}, ∃ θ, ∀ g ∈ L, tw c θ g = η.1 g := fun ⟨η, ch⟩ => by
    obtain ⟨g, m, e⟩ := k.one
    have pw : ∀ j : ℕ, η g ^ j = η (g ^ j) := fun j => (map_pow ch.1.hom ⟨g, m⟩ j).symm
    refine (root_char ((pw (p ^ n)).trans (ch.2 _ ((k.mem _).2 ⟨pow_mem m _, by simp [hpow k.hom m]⟩)))).imp fun θ hθ a i => ?_
    have d := Ideal.mem_span_singleton.1 ((c a).appr_spec n)
    have j := pow_mem m ((c a).appr n)
    have := ch.2 _ ((k.mem _).2 ⟨mul_mem i (inv_mem j), by rwa [hsub k.hom i j, hpow k.hom m, e, nsmul_one]⟩)
    rw [ch.1 _ i _ (inv_mem j), ch.1.map_inv j, mul_inv_eq_one, ← pw] at this
    exact (hθ _ _ d).trans this.symm
  choose θ hθ using tor
  obtain ⟨Q, _, o, -, sur⟩ := reps fun η : {η : 𝔾 p → Cˣ // CharOf N L η} => η.2
  have sh : ∀ ω, Toral L T ∅ ω → ∀ᶠ a in gen t, Mixed L b h (a.2 * ω) (Z.z M a.1 (a.2 * ω * ν)) := fun ω tor => by
    obtain ⟨U, o, has, imp⟩ := e
    obtain ⟨S', ψ, -, s, to', w, sub, u⟩ := exists_of_ev t ((ev_sub t (l.mono (Z.reach t.ok).le)).and (q := fun a => U a.1 a.2) ⟨U, o, has, fun _ _ _ _ _ => id⟩)
    replace tor := tmono tor le_rfl sub
    refine ⟨_, o.mul (twist_of_toral w tor), ⟨S', twist_mono_level t w.level s, _, tmul to' (toral_inv₂ tor), le_rfl, by simpa [mul_assoc] using u⟩, fun S ψ a b c d => ?_⟩
    simpa only [Set.mem_setOf_eq, mul_assoc] using imp S _ a b (tmul c (tmono tor le_rfl d.1)) (mul_assoc χ _ _ ▸ d.2)
  filter_upwards [Filter.eventually_all.2 fun q => sh _ (toral_tw_of_isHom k.hom (θ (o q)))] with a m η ch
  obtain ⟨q, e⟩ := sur ⟨η, ch⟩
  replace e := fun g m => (hθ _ g m).trans (e g m)
  rw [Z.congr (χ' := a.2 * tw c (θ (o q)) * ν) fun g m => by simp only [Pi.mul_apply, e g (le m)]; ac_rfl]
  exact (m q).congr (by simpa using e)

variable (W : Z.Wreath L v) (hv : v ∈ pPlaces p)

theorem nonSplit_inf_wreath (s : Z.B.S) : NonSplit (W.L₁ ⊓ W.L₂) L s := nonSplit fun l m =>
  let ⟨g, i, a, c⟩ := W.onto _ (Z.place_mem s) (W.a l) (W.c l)
  ⟨g, i.1, by simp [W.mem₁, W.mem₂, mul_mem m (L.inv_mem i.2), hsub W.a_hom m i.2, hsub W.c_hom m i.2, a, c]⟩

include hv

theorem layers : Layer W.L₁ L W.S W.a 1 ∧ Layer W.L₂ L W.S W.c 1 ∧ Layer (W.L₁ ⊓ W.L₂) W.L₂ W.S W.a 1 := by
  obtain ⟨g, i, a, c⟩ := W.onto v hv 1 0
  obtain ⟨g', j, -, d⟩ := W.onto v hv 0 1
  have k : Layer W.L₂ L W.S W.c 1 := ⟨W.c_hom, ⟨g', j.2, d⟩, by simp [W.mem₂]⟩
  exact ⟨⟨W.a_hom, ⟨g, i.2, a⟩, by simp [W.mem₁]⟩, k, hmono W.a_hom k.le le_rfl, ⟨g, (W.mem₂ g).2 ⟨i.2, by simp [c]⟩, a⟩,
    fun g => by simp only [Subgroup.mem_inf, W.mem₁, W.mem₂, pow_one]; tauto⟩

include t in
theorem cone (l : IsLevel L S) (sub : W.S ⊆ S) (t₁ : Z.Twist W.L₁ S χ) {y} (hy : IsHom W.L₁ S y) (tv : TrivAt W.L₁ (pPlaces p \ v.prime L) y)
    {θ : Chars (Multiplicative ℤ_[p]) C} (fo : IsOfFinOrder θ) (ne : θ ≠ 1) {f} (ef : f = Z.z W.L₁ S (χ * tw (W.y + p • y) θ)) :
    PolyOn (pts Z.B L) 0 f ∧
    (∀ y, Inv W.L₁ y → Z.B.VanishesOutsideSlots (Z.at L v) y → ∃ y', Inv L y' ∧ Z.B.VanishesOutsideSlots (Z.at L v) y' ∧ ∀ x, Inv W.L₁ x → f (x + y) = f (x + y')) ∧
    ∀ b ∉ Z.at L v, ∀ h ∈ Z.at L v, Mixed L b h χ f → ¬ Impure L b χ f := by
  subst ef
  have sat : S ⊆ primesOf Z.K S := fun w m => ⟨w, m, 1, one_mem _, one_smul ..⟩
  replace l : IsLevel Z.K (primesOf Z.K S) := ⟨isPrimeSet_primesOf _ l.finite, l.2.trans sat⟩
  obtain ⟨k₁, k₂, k₃⟩ := layers W hv
  have hw := hmono W.y_hom le_rfl sub
  have hY : IsHom W.L₁ S (W.y + p • y) := ⟨fun a i b j => by simp [hw.add a i b j, hy.add a i b j]; ring, hw.cont.add (hy.cont.nsmul p),
    fun w n g i j => by simp [hw.unr w n g i j, hy.unr w n g i j]⟩
  have tY : TrivAt W.L₁ (pPlaces p \ v.prime L) (W.y + p • y) := fun w n g i j => by simp [W.y_triv w n g i j, tv w n g i j]
  obtain ⟨⟨g, ⟨gD, gM⟩, g1, g0⟩, fld⟩ := W.cone _ y _ l (hmono hy le_rfl sat) tv rfl
  generalize W.y + p • y = Y at *
  have tν := twist_of_toral t₁ (toral_tw_of_isHom hY θ)
  have z : ∀ {g}, Y g = 0 → tw Y θ g = 1 := by simp +contextual [tw]
  have kill : ∀ m : ℕ, θ ^ m = 1 → ∀ a : ℤ_[p], ↑m ∣ a → θ (.ofAdd a) = 1 := by
    rintro m e _ ⟨a, rfl⟩
    rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]; simpa using DFunLike.congr_fun e (.ofAdd a)
  have ext : ∀ θ : Chars (Multiplicative ℤ_[p]) C, θ (.ofAdd 1) = 1 → θ = 1 := fun θ e => DFunLike.ext _ _ fun a =>
    PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => θ (.ofAdd a) = 1) a.toAdd
      (isClosed_eq ((map_continuous θ).comp continuous_ofAdd) continuous_const) fun n => by rw [← nsmul_one, ofAdd_nsmul, map_pow, e, one_pow]
  have sq : tw Y θ g ^ 2 ≠ 1 := fun e => ne (DFunLike.ext _ _ fun a => kill 2 (ext _ (by simpa [tw, g1] using e)) a.toAdd
    (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (odd Z).coprime_two_right)).dvd)
  obtain ⟨m, m0, e⟩ := fo.exists_pow_eq_one
  obtain ⟨N, ok, gal, ns, ⟨j, idx⟩, mem⟩ := fld (m : ℤ_[p]).valuation
  have le : N ≤ W.L₁ ⊓ W.L₂ := fun g m => ((mem g).1 m).1
  have ch : CharOf N W.L₁ (tw Y θ) := ⟨tν.isChar, fun g i => kill m e _ (by
    rw [PadicInt.unitCoeff_spec (x := m) (Nat.cast_ne_zero.2 m0.ne'), Units.mul_left_dvd]; simpa using ((mem g).1 i).2 1)⟩
  have diff : ∀ s ∈ Z.at L v, ∀ l ∈ L, l ∉ W.L₁ → ¬ SameAt (W.L₁ ⊓ W.L₂) s (tw Y θ) fun m => tw Y θ (l * m * l⁻¹) := by
    rintro s ⟨a, i, e⟩ l hl n same
    obtain ⟨a, i, e⟩ := e ▸ ns a i
    replace i := le i
    have := same (a * g * a⁻¹) (mul_mem (mul_mem i gM) (inv_mem i)) (by rwa [Z.smul_eq, ← e, Place.conj_mem_D_smul])
    beta_reduce at this
    rw [show l * (a * g * a⁻¹) * l⁻¹ = l * a * l⁻¹ * (l * g * l⁻¹) * (l * a * l⁻¹)⁻¹ by group, ch.1.conj i.1 gM.1,
      ch.1.conj (k₁.gal.2 l hl a i.1) (k₁.gal.2 l hl g gM.1), z (g0 l hl n)] at this
    exact sq (by rw [this, one_pow])
  have form := Z.isForm (twist_mul₂ t₁ tν)
  refine ⟨poly form k₁.le, fun _ => form.exists_inv k₁.gal t.isChar (fun l m s => (at_smul Z l m s).2)
    fun s a l b c k => diff s a l b c fun g m => k g m.1, fun b hb h hh mx im => ?_⟩
  have := fin ok
  have := Subgroup.finiteIndex_of_le (le.trans inf_le_right)
  have u : UnramOutside L N S := fun w n g i => (mem g).2 ⟨⟨k₁.unr sub w n i, k₂.unr sub w n i⟩, fun l m => by
    rw [hY.unr (l • w) (fun k => n (by simpa using t.level.stable _ (inv_mem m) _ k)) _ (Place.mem_I_smul.2 (by simpa [mul_assoc] using i.1))
      (k₁.gal.2 l m g (k₁.unr sub w n i))]; simp⟩
  obtain ⟨T, ψ, -, -, -, w, reg, cp, x, φ, φ', e, e', hx, a, a', c, c', n⟩ := exists_of_ev t ((ev_regular t ok gal l fun w n => u w (mt (@sat w) n)).and
    ((k₂.ev t W.level ((polynomialWitness_mixed k₁.le).ev t tν mx) k₁.le).and ((polynomialWitness_impure k₁.le).ev t tν im)))
  have oh : orb L h ⊆ Z.at L v := fun _ ⟨l, m, e⟩ => e ▸ (at_smul Z l m h).2 hh
  refine n ((reg.tower w ok gal).transfer (h := h) k₁.le k₂.le le (le_inf k₁.ab k₂.ab) ((sup_le k₁.le k₂.le).antisymm fun l m => ?_)
    (k₂.index ▸ (odd Z).pow) (fun e => hp.1.ne_one (by simpa [e] using k₂.index.symm)) (nonSplit_inf_wreath W) ch
    (fun g i e => z (tY _ ⟨Z.place_mem b, hb⟩ g ((Z.smul_eq _ _).1 e) i)) (mt (@oh b) hb) (fun x y hx hy on => ?_) (fun ω c => ?_) hx _ _ _ _ a a' c c')
  · obtain ⟨g, i, a, c⟩ := W.onto v hv (W.a l) 0
    simpa using Subgroup.mul_mem_sup ((W.mem₁ _).2 ⟨mul_mem m (L.inv_mem i.2), by simp [hsub W.a_hom m i.2, a]⟩) ((W.mem₂ g).2 ⟨i.2, by simp [c]⟩)
  swap
  · obtain ⟨x, y, _, _, hx, hy, o, a, c, n⟩ := cp ω c
    exact ⟨x, y, hx, hy.mono k₁.le, o, _, Glue.mem a c, n⟩
  have r : Reach L W.L₂ := .single ⟨k₂.le, k₂.ab⟩
  have le₂ := le.trans inf_le_right
  have ok₂ := Z.admissibleMono ok le₂ ((Z.reach t.ok).trans r)
  have w₂ := twist_restrict_of_wide w ok₂ (Z.wide_mono reg.1 ok ok₂ le₂ le_rfl) k₂.le
  have tow := Regular.tower ⟨reg.1, fun w n g i => reg.2.1 w n ⟨i.1, k₂.le i.2⟩, fun M η a b c =>
    (reg.2.2 M η a (r.trans b) c).imp fun _ => And.imp_left (·.mono k₂.le)⟩ w₂ ok ⟨le₂, fun g m => gal.2 g (k₂.le m)⟩
  have ch₃ := charOf_mono ch le_rfl (inf_le_left (b := W.L₂))
  obtain ⟨y', hy', -, eq⟩ := (tow.isForm _ _ le (.single ⟨k₃.le, k₃.ab⟩) ch₃).exists_inv k₃.gal w₂.isChar (fun l m s => (smul_mem_orb (k₂.le m)).2)
    (fun s m l i n => diff s (oh m) l (k₂.le i) fun j => n ⟨j, i⟩) hy on
  have pure := tow.pureAt (h := h) hp.1 (((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.relIndex_mul_relIndex _ _ _ le₂ k₂.le).trans idx))).imp fun _ => And.right)
    k₃.gal (k₃.index.trans (pow_one p)) le (Subgroup.commutator_le.2 fun a i b j => (mem _).2
      ⟨Subgroup.commutator_le_self _ (Subgroup.commutator_mem_commutator i j), fun l m => by
        replace i := k₁.gal.2 l m a i.1
        replace j := k₁.gal.2 l m b j.1
        rw [conjugate_commutatorElement, commutatorElement_def, hsub hY (mul_mem (mul_mem i j) (inv_mem i)) j, hsub hY (mul_mem i j) i, hY.add _ i _ j]; simp⟩)
    (fun l m => by
      obtain ⟨a, i, e⟩ := hh
      have := ns _ (mul_mem (k₂.le m) i)
      rw [← orb_eq (ns a i), mul_smul, e] at this
      exact this.imp fun _ => And.imp_right smul_iff.2) ch₃ ⟨g, gM, sq, fun l i n => z (g0 l (k₂.le i) fun j => n ⟨j, i⟩)⟩ (hx.add hy')
  intro φ φ' e e' a a' c c'
  replace hx := hx.mono k₃.le
  rw [← pure φ φ' e e' a a' c c']
  simp only [defect, mix, add_right_comm _ y, add_right_comm _ y', eq _ hx, eq _ (hx.add (a.inv_smul c)), eq _ (hx.add (a'.inv_smul c)),
    eq _ (hx.add (a.inv_smul c')), eq _ (hx.add (a'.inv_smul c')), eq _ ((hx.add (a.inv_smul c)).add (a'.inv_smul c'))]

end ArtinSoluble.L.Purity₂.Gen
