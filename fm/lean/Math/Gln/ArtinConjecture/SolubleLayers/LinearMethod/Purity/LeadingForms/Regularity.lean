import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Purity₂
open Filter Chars PurityLeadingForms Gen Sys
variable {p : ℕ} [Fact p.Prime] {C ι σ : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p] C] [Fintype ι] [Fintype σ] {Z : Sys p C} {E : Site Z ι} {N M L : Subgroup (𝔾 p)}
  {S A : Set (Place p)} {χ η ψ : 𝔾 p → Cˣ} {x : Z.B.Pt} {t : E.Q → C} {U U' : (𝔾 p → Cˣ) → Prop}

namespace PurityLeadingForms
variable (L S U) in
structure Big : Prop where
  near : ∀ ψ, Toral L S ∅ ψ → U ψ → ∀ (I : Type) [Fintype I] (y : 𝔾 p → I → ℤ_[p]), IsHom L S y → Near fun θ => U (ψ * tw y θ)
  ex : ∃ ψ, Toral L S ∅ ψ ∧ U ψ

theorem Big.and (h : Big L S U) (k : Big L S U') : Big L S fun ψ => U ψ ∧ U' ψ := by
  refine ⟨fun ψ t u I _ y m => (h.near ψ t u.1 I y m).and (k.near ψ t u.2 I y m), ?_⟩
  obtain ⟨ψ, t, u⟩ := h.ex
  obtain ⟨ψ', t', u'⟩ := k.ex
  obtain ⟨I, _, y, θ, m, -, e⟩ := tmul (toral_inv₂ t) t'
  obtain rfl := inv_mul_eq_iff_eq_mul.1 e
  obtain ⟨θ, h⟩ := (((h.near ψ t u I y m).ev 1).and ((k.near _ t' u' I y m).ev' 1)).exists
  exact ⟨_, tmul t (toral_twist m _), h⟩

theorem big {U} (o : Z.IsOpenProp L U) (t : Z.Twist L A χ) (sub : S ⊆ A) (h : ∃ ψ, Toral L S ∅ ψ ∧ U A (χ * ψ)) : Big L S fun ψ => U A (χ * ψ) :=
  ⟨fun ψ k u I _ y m => by simp only [← mul_assoc]; exact o.zariskiOpenCondition _ _ (twist_mul_of_toral t (tmono k le_rfl sub)) u I y (hmono m le_rfl sub), h⟩

theorem near_ne (g : Multiplicative (σ → ℤ_[p])) {a c : Cˣ} (n : a ≠ c) : Near fun θ : Disc p C σ => a * θ g ≠ c := fun r _ => by
  have h := (Approx.apply (U := ball C .univ r) g).sub (.const ((a⁻¹ * c : Cˣ) : C))
  refine ⟨_, h, ?_⟩
  simp only [ne_eq, sub_eq_zero, ← Units.ext_iff, eq_inv_mul_iff_mul_eq]
  exact ⟨by simpa, fun _ _ => id⟩

theorem Big.avoid (h : Big L S U) {y : 𝔾 p → ℤ_[p]} (m : IsHom L S y) {φ} (ne : y φ ≠ 0) (a : Cˣ) (s : Finset Cˣ) :
    Big L S fun ψ => a * ψ φ ∉ s ∧ U ψ := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons c s _ ih => ?_
  simp only [Finset.mem_cons, not_or, and_assoc]
  refine Big.and (U := fun ψ => a * ψ φ ≠ c) ⟨fun ψ _ u I _ y _ => (near_ne (.ofAdd (y φ)) u).mono fun θ n => by rwa [mul_assoc] at n, ?_⟩ ih
  obtain ⟨θ, n⟩ := exists_char C ne
  by_contra! k
  exact n (mul_left_cancel ((k _ (toral_tw_of_isHom m θ)).trans (k 1 t1).symm))

theorem primes_ind (o : IsOpen (L : Set (𝔾 p))) (l : IsLevel L S) (hA : IsPrimeSet L A) (P : Set (Place p) → Prop) (base : P S)
    (step : ∀ T, IsLevel L T → S ⊆ T → P T → ∀ w ∈ A, w ∉ T → P (T ∪ w.prime L)) : P (S ∪ A) := by
  obtain ⟨n, v, hv⟩ := hA.exists_reps (K := ⟨L, o⟩)
  refine (?_ : IsLevel L (S ∪ A) ∧ _).2
  rw [show A = ⋃ i ∈ Finset.univ, (v i).prime L from Set.Subset.antisymm (fun w m => by simpa [Place.prime] using hv.surj w m)
    (Set.iUnion₂_subset fun i _ _ ⟨g, m, e⟩ => e ▸ hA.stable g m _ (hv.mem i))]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp [l, base]
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert, Set.union_left_comm, Set.union_comm]
    by_cases k : v i ∈ S ∪ ⋃ i ∈ s, (v i).prime L
    · rwa [(Set.union_eq_left (t := (v i).prime L)).2 fun _ ⟨g, m, e⟩ => e ▸ ih.1.stable g m _ k]
    exact ⟨ih.1.union ((v i).isPrimeSet_prime L), step _ ih.1 Set.subset_union_left ih.2 _ (hv.mem i) k⟩

theorem factor_ne (o : Z.Ok N) (f : Subgroup (𝔾 p) → (𝔾 p → Cˣ) → C) (top : ∀ η, CharOf N N η → f N η ≠ 0)
    (artin : ∀ M M' η, N ≤ M' → Reach Z.K.toSubgroup M → CharOf N M η → ∀ (I : Type) [Fintype I] (θ : I → 𝔾 p → Cˣ), Lists M' M θ →
      ∃ c, f M' η = c * ∏ i, f M (η * θ i)) (le : N ≤ M) (r : Reach Z.K.toSubgroup M) (ch : CharOf N M η) : f M η ≠ 0 := by
  have := fin o
  induction Gen.reach (Z.reach o) le r.le using Relation.ReflTransGen.head_induction_on with
  | refl => exact top η ch
  | head st r' ih =>
    have := Subgroup.finiteIndex_of_le (rle r')
    have := charZero p C
    obtain ⟨J, _, θ, l, out, su⟩ := WreathDefect.exists_lists st.1 st.2 (1 : 𝔾 p → Cˣ)
    obtain ⟨j, hj⟩ := su 1 c1
    obtain ⟨c, e⟩ := artin _ _ η (rle r') r ch J θ l
    have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (e ▸ ih (rle r') (r.tail st) (charOf_mono ch le_rfl st.1))) j (Finset.mem_univ _)
    rwa [show θ j = 1 from funext fun g => (em _).elim (hj g) (out j g), mul_one] at this

variable (Z N S χ) in
def Reg : Prop := ∃ ψ, Toral Z.K S (pPlaces p) ψ ∧ Z.Regular N Z.K S (χ * ψ)

theorem Reg.artin (h : Reg Z N S χ) (t : Z.Twist Z.K S χ) (o : Z.Ok N) (gal : Galois N Z.K) {M'} (le : N ≤ M') (r : Reach Z.K.toSubgroup M)
    (ch : CharOf N M η) {θ : σ → 𝔾 p → Cˣ} (l : Lists M' M θ) : ∃ (c : C) (g : _), ∀ ψ : 𝔾 p → Cˣ, Toral M S (pPlaces p) ψ → ∀ x, Inv M x →
      Z.z M' S (χ * η * ψ) x = c * ψ g * ∏ i, Z.z M S (χ * (η * θ i) * ψ) x := by
  obtain ⟨ν, tor, h⟩ := h
  obtain ⟨c, g, -, e⟩ := h.artin (twist_mul_of_toral t tor) o gal le r ch l
  refine ⟨c * ν⁻¹ g, g, fun ψ k x hx => ?_⟩
  have this (η) : χ * ν * η * (ν⁻¹ * ψ) = χ * η * ψ := by rw [mul_right_comm χ]; group
  simpa only [this, Pi.mul_apply, Units.val_mul, mul_assoc (c : C)] using e _ (toral_mul (toral_inv (toral_restrict tor r.le)) k) x hx
end PurityLeadingForms

namespace Site

theorem Fld.split (f : E.Fld N) (sub : E.S ⊆ S) (h : Toral Z.K S ∅ ψ) :
    ∃ ν μ, Toral Z.K S (pPlaces p) ν ∧ Toral Z.K E.S E.P μ ∧ ψ = ν * μ := by
  obtain ⟨I, _, y, θ, a, b, rfl⟩ := h
  obtain ⟨n, v, r⟩ := (isLevel_pPlaces Z.K.toSubgroup).1.exists_reps
  have this (j) : ∃ y' ∈ homs Z.K E.S E.P, (y · j) - y' ∈ homs Z.K S (pPlaces p) := by
    have m := hom_pi.1 ⟨a, b⟩ j
    have out {w} (n : w ∉ E.S) (i) : w ∉ (v i).prime Z.K := fun ⟨g, _, e⟩ => n (E.level.2 (e ▸ Place.smul_mem_pPlaces.2 (r.mem i)))
    obtain ⟨F, h₁, h₂, h₃⟩ := (f.onto Z.K f.le le_rfl).exists_char v (fun i => .inl (r.mem i)) r.inj fun i =>
      (toContinuousMonoidHom₂ m.1).comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩
    obtain ⟨y', k, e⟩ := exists_fun F fun w n => h₃ w n (out n)
    have s := (Submodule.sub_mem _ m ⟨hmono k le_rfl sub, fun _ => False.elim⟩).1
    exact ⟨y', ⟨k, fun w m g i j => (e g j).trans (h₂ w (.inr m) (out (notMem_S m)) _ i)⟩, s, fun w m =>
      (r.surj w m).elim fun i => triv_prime s (fun g a b => sub_eq_zero.2 ((e g b).trans (h₁ i ⟨g, b⟩ a)).symm) w⟩
  choose y' h k using this
  replace h := (hom_pi (y := fun g j => y' j g)).2 h
  replace k := (hom_pi (y := y - fun g j => y' j g)).2 k
  exact ⟨_, _, ⟨I, ‹_›, _, θ, k.1, k.2, rfl⟩, ⟨I, ‹_›, _, θ, h.1, h.2, rfl⟩, funext fun g => by simp [tw]⟩

theorem Fld.regular (f : E.Fld N) (gal : Galois N Z.K) (h : E.Thru χ) (tor : Toral Z.K E.T ∅ ψ) (hx : Inv Z.K.toSubgroup x)
    (ne : Z.z N E.T (χ * ψ) x ≠ 0) : Has Z.K E.T χ (Z.Regular N Z.K) := by
  have t := twist_mono_level h.twist E.levelT E.subT
  have o := isOpenProp_ne Z 1 f.le le_rfl
  let P (S) := (Has Z.K S χ fun S χ => Z.Twist N S 1 ∧ ∃ x, Inv Z.K.toSubgroup x ∧ Z.z N S (χ * 1) x ≠ 0) ∧
    (Has Z.K S χ (Z.Regular N Z.K) → Has Z.K E.T χ (Z.Regular N Z.K))
  have un {S} (s : E.S ⊆ S) : UnramOutside Z.K N S := fun w n => f.unram w (mt (@s w) n)
  have up {S A B} (l : IsLevel Z.K S) (s : E.S ⊆ S) (hA : IsPrimeSet Z.K A) (mv : ∀ w ∈ A, Moves Z.K B w) (sB : B ⊆ S) (k : P S) : P (S ∪ A) := by
    refine primes_ind Z.K.isOpen l hA P k fun T l sub k w m n => ?_
    obtain ⟨φ, y, fr, hy, y0⟩ := mv w m
    obtain ⟨bad, lv⟩ := o.level w φ fr
    replace s := s.trans sub
    have s' : T ⊆ T ∪ w.prime Z.K := Set.subset_union_left
    have t := twist_mono_level h.twist l s
    have t' := twist_mono_level t (l.union (w.isPrimeSet_prime _)) s'
    have b := (big o t le_rfl k.1).avoid (hmono hy le_rfl (sB.trans sub)) y0 (χ φ) bad
    refine ⟨b.ex.imp fun ψ ⟨a, b, c⟩ => ⟨tmono a le_rfl s', lv _ _ (twist_mul_of_toral t a) n b c⟩, fun ⟨ψ, tor, r⟩ => k.2 ?_⟩
    obtain ⟨ν, μ, hν, hμ, rfl⟩ := f.split (s.trans s') tor
    obtain ⟨ψ, tor, ⟨b, c⟩, r⟩ := (b.and (big (isOpenProp_regular f.ok t.ok gal) (twist_mul_of_toral t' hν) s' ⟨μ, tmono hμ le_rfl s, by rwa [mul_assoc]⟩)).ex
    obtain ⟨-, x, hx, ne⟩ := lv _ _ (twist_mul_of_toral t tor) n b c
    have wd := Z.wide_mono f.wide f.ok f.ok le_rfl s
    refine ⟨ψ, tor, wd, un s, fun M η le re ch => ⟨x, hx, fun z => ?_⟩⟩
    have tM := twist_mul_charOf (twist_mul_of_toral t tor) f.ok gal wd (un s) le re ch
    refine factor_ne f.ok (fun M η => Z.z M (T ∪ w.prime Z.K) (χ * ψ * η) x) (fun η c => by rwa [Z.congr (χ' := χ * ψ * 1) (by simpa using c.2)])
      (fun M M' η le re ch I _ θ l => ?_) le re ch (primes_ind (Z.isOpen tM.ok) tM.level ((w.isPrimeSet_prime _).mono re.le)
        (Z.z M · (χ * ψ * η) x = 0) z fun T l s z v _ n => ?_)
    · obtain ⟨c, g, e⟩ := Reg.artin ⟨ν, hν, by rwa [mul_right_comm]⟩ (twist_mul_of_toral t' (tmono tor le_rfl s')) f.ok gal le re ch l
      exact ⟨c, by simpa using e 1 t1 x (hx.mono re.le)⟩
    · obtain ⟨φ, fr⟩ := v.exists_isFrob ⟨M, Z.isOpen tM.ok⟩
      exact (Z.norm (twist_mono_level tM l s) n fr x (hx.mono re.le)).trans (mul_eq_zero_of_right _ z)
  obtain ⟨S, ν, l, sub, r⟩ := exists_regular t f.ok gal (un E.subT)
  obtain ⟨A, hA, a, b⟩ := exists_moves t.ok l (t.sub.trans sub)
  refine (up (E.levelT.union hA) (E.subT.trans Set.subset_union_left) l.1 b Set.subset_union_right
    (up E.levelT E.subT hA a t.sub ⟨⟨ψ, tor, twist_of_toral (F := ∅) (f.fac h).twist t1, x, hx, by rwa [mul_one]⟩, id⟩)).2 ?_
  rw [Set.union_right_comm, Set.union_eq_right.2 sub]
  exact ((isOpenProp_regular f.ok t.ok gal).raise (twist_mono_level t l sub) ⟨ν, r⟩ hA a (t.sub.trans sub)).2

theorem Fld.ev_reg (f : E.Fld N) (gal : Galois N Z.K) (h : E.Thru χ) {y} (fl : E.Full y) {θ₁} (hx : Inv Z.K.toSubgroup x)
    (ne : E.form N (χ * tw y θ₁) 1 0 x ≠ 0) (θ₀) : ∀ᶠ θ in zariskiBallGenericFilter p C σ, Reg Z N E.T (χ * tw y (θ₀ * θ)) := by
  obtain ⟨a, arc, n⟩ := (f.mono f.le h.twist.ok).dense fun _ : Unit => ⟨0, fun _ _ _ => rfl, ne⟩
  have h₁ := h.mul (fl.toral θ₁)
  obtain ⟨ξ, n⟩ := (Tendsto.eventually_ne ((f.fac h₁).lead (arc.mono f.le) (hx.mono f.le)) (n ())).exists
  obtain ⟨ψ, tor, r⟩ := f.regular gal h₁ (toral_tw_of_isHom arc.hom ξ) hx (by simpa using right_ne_zero_of_smul n)
  obtain ⟨ν, μ, hν, hμ, rfl⟩ := f.split E.subT tor
  obtain ⟨θ, e⟩ := fl.full μ hμ
  have m := hmono fl.hom le_rfl E.subT
  refine (Near.ev' ((isOpenProp_regular f.ok h.twist.ok gal).zariskiOpenCondition _ _ (twist_mul_of_toral (twist_mul_of_toral (twist_mono_level h.twist E.levelT E.subT) hν) (toral_twist m (θ₁ * θ)))
    ⟨r.1, r.2.1, fun M η a b c => ?_⟩ σ y m) θ₀).mono fun θ r => ⟨ν, hν, by rwa [mul_right_comm]⟩
  rw [Z.congr (χ' := χ * tw y θ₁ * (ν * μ) * η) fun g m => by simp only [tw_mul, Pi.mul_apply, e g (b.le m)]; ac_rfl]
  exact r.2.2 M η a b c

theorem Fld.factor (f : E.Fld N) (gal : Galois N Z.K) (h : E.Thru χ) (le : N ≤ M) (r : Reach Z.K.toSubgroup M) (ch : CharOf N M η) : E.Fac M χ η :=
  have t := twist_of_charOf h.twist f.ok gal f.wide f.unram le r ch
  ⟨f.mono le t.ok, h, t⟩

theorem Fld.artin (f : E.Fld N) (gal : Galois N Z.K) (h : E.Thru χ) (reg : Reg Z N E.T χ) {M'} (le : N ≤ M') (r : Reach Z.K.toSubgroup M)
    (ch : CharOf N M η) {θ : σ → 𝔾 p → Cˣ} (l : Lists M' M θ) :
    ∃ c, ∀ t x, E.Slope M t → Inv M x → E.form M' χ η t x = c * ∏ i, E.form M χ (η * θ i) t x := by
  obtain ⟨c, g, e⟩ := reg.artin (twist_mono_level h.twist E.levelT E.subT) f.ok gal le r ch l
  have := fin f.ok
  have := Subgroup.finiteIndex_of_le le
  have fM := (f.factor gal h (le.trans l.le) r ch).fld
  have fi (i) := f.factor gal h (le.trans l.le) r (ch.mul (charOf_mono (l.char i) le le_rfl))
  obtain ⟨n, w, re⟩ := E.exists_reps fM.ok
  have this (i) := (re.ord r.le (fi i).char.isChar).1
  obtain ⟨c', k⟩ : ∃ c' : C, ∀ (F : Crys.Disc p C → C) v, Crys.Lead F (∑ i, ord M (η * θ i) E.Q) (c * v) → Crys.Lead F (ord M' η E.Q) (c' * v) :=
    (ord_le (Q := E.Q) l ch.1 fun _ m _ => smul_mem (r.le m)).eq_or_lt.elim (fun e => ⟨c, by simp [e]⟩) fun lt => ⟨0, fun _ _ k => by simpa using k.lower lt⟩
  refine ⟨c', fun t x s hx => (fM.ext _ (.C c' * ∏ i, E.lead M χ (η * θ i) x) s fun y a => ?_).trans (by simp [form])⟩
  rw [map_mul, map_prod, MvPolynomial.eval_C]
  exact (((f.factor gal h le (r.tail ⟨l.le, abel l⟩) (charOf_mono ch le_rfl l.le)).lead (a.mono l.le) (hx.mono l.le)).congr
    fun ξ _ => e _ (a.toral ξ) x hx).unique (k _ _ (lead_tw (lead_prod fun i => (fi i).lead a hx) c y g))

theorem Fld.form_ne (f : E.Fld N) (gal : Galois N Z.K) (h : E.Thru χ) (reg : Reg Z N E.T χ) (hx : Inv Z.K.toSubgroup x) (ne : E.form N χ 1 0 x ≠ 0) :
    N ≤ M → Reach Z.K.toSubgroup M → CharOf N M η → E.form M χ η 0 x ≠ 0 :=
  factor_ne f.ok (E.form · χ · 0 x) (fun η c => by rwa [(f.factor gal h le_rfl (Z.reach f.ok) c).shift t1 fun g m => (c.2 g m).symm, mul_one])
    fun _ _ _ le r c _ _ _ l => (f.artin gal h reg le r c l).imp fun _ e => e _ _ (fun _ _ _ => rfl) (hx.mono r.le)

theorem Fac.conj (h : E.Fac M χ η) {g} (hg : g ∈ Z.K) (k : ∀ m ∈ M, g * m * g⁻¹ ∈ M ∧ η (g * m * g⁻¹) = η m) : ∃ c, ∀ t x, E.Slope M t → Inv M x →
    E.form M χ η (t ∘ fun z => ⟨_, smul_mem (inv_mem hg) z.2⟩) (tr g x) = c * E.form M χ η t x := by
  obtain ⟨c, l, -, e⟩ := Z.conj h.twist g hg (E.levelT.stable g hg) fun m i =>
    ⟨(k m i).1, by simp only [Pi.mul_apply, (k m i).2, h.thru.twist.isChar.conj hg (h.fld.le i)]⟩
  have no (m) (i : m ∈ M) : g⁻¹ * m * g⁻¹⁻¹ ∈ M := by
    obtain ⟨_ | n, pos, -, j⟩ := M.exists_pow_mem_of_index_ne_zero (fin h.fld.ok).1 g
    · cases pos
    have this (n : ℕ) : g ^ n * m * (g ^ n)⁻¹ ∈ M := n.rec (by simpa) fun n ih => by simpa [pow_succ', mul_assoc] using (k _ ih).1
    simpa [pow_succ, mul_assoc] using mul_mem (mul_mem (inv_mem j) (this n)) j
  refine ⟨c, fun t x s hx => ?_⟩
  rw [form, form, ← MvPolynomial.eval_rename, ← MvPolynomial.smul_eval]
  refine h.fld.ext _ _ s fun y a => ?_
  rw [MvPolynomial.eval_rename, MvPolynomial.smul_eval]
  exact ((h.lead (x := tr g x) (a.conj (inv_mem hg) no) fun m i r => by simpa [tr, mul_smul] using hx _ (no m i) (g⁻¹ • r)).congr
    fun ξ _ => by rw [inv_inv]; exact e _ (a.toral ξ) x hx).unique (lead_tw (h.lead a hx) c y l)

end Site
end ArtinSoluble.L.Purity₂
