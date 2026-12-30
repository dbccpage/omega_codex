import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.MixedDifferences
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.Arcs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.Order
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Purity₂
open Filter Topology Chars PurityLeadingForms Gen
open Crys (Lead)
variable {p : ℕ} [Fact p.Prime] {C ι κ σ : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p] C] [Fintype ι] [Fintype σ] [Fintype κ] [DecidableEq κ] {Z : Sys p C} {E : Site Z ι} {N M L : Subgroup (𝔾 p)} {z : Marked p}
  {y : 𝔾 p → ℤ_[p]} {S F : Set (Place p)} {w : κ → Marked p} {χ η ψ : 𝔾 p → Cˣ} {x : Z.B.Pt} {t : E.Q → C}

namespace PurityLeadingForms
def proj {A B : Type} (f : A → B) : Multiplicative (B → ℤ_[p]) →ₜ* Multiplicative (A → ℤ_[p]) :=
  ArtinSoluble.Aux.mulHom (LinearMap.funLeft ℤ ℤ_[p] f).toAddMonoidHom (continuous_pi fun _ => continuous_apply _)

def coord {A : Type} (a : A) : Multiplicative (A → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
  ArtinSoluble.Aux.mulHom (Pi.evalAddMonoidHom _ a) (continuous_apply _)

theorem toral (h : y ∈ homs L S F) (ξ : Crys.Disc p C) : Toral L S F (tw y ξ) :=
  have k := (hom_pi (y := fun g (_ : Unit) => y g)).2 fun _ => h
  ⟨Unit, inferInstance, _, ξ.comp (coord ()), k.1, k.2, rfl⟩

theorem toral_mul : Toral L S F χ → Toral L S F ψ → Toral L S F (χ * ψ) := by
  rintro ⟨I, _, y, θ, a, b, rfl⟩ ⟨J, _, z, η, c, d, rfl⟩
  have k := (hom_pi (y := fun g => Sum.elim (y g) (z g))).2 (Sum.forall.2 ⟨hom_pi.1 ⟨a, b⟩, hom_pi.1 ⟨c, d⟩⟩)
  exact ⟨I ⊕ J, inferInstance, _, θ.comp (proj .inl) * η.comp (proj .inr), k.1, k.2, rfl⟩

theorem toral_inv : Toral L S F ψ → Toral L S F ψ⁻¹ := fun ⟨I, f, y, θ, a, b, e⟩ => ⟨I, f, y, θ⁻¹, a, b, e ▸ rfl⟩

theorem toral_one (h : Toral L S F ψ) {v g} (m : v ∈ F) (d : g ∈ v.D) (l : g ∈ L) : ψ g = 1 := by
  obtain ⟨I, _, y, θ, -, b, rfl⟩ := h
  simp [tw, b v m g d l]

theorem tame_same (h : Toral L S (pPlaces p) ψ) (s : Z.B.S) : SameAt L s ψ 1 := fun _ m e => toral_one h (Z.place_mem s) ((Z.smul_eq _ _).1 e) m

theorem interpolate (t : κ → C) : ∃ c : (κ → Bool) → C, ∀ D, G.ev D t = ∑ b, c b * G.ev D fun i => (b i).toNat := by
  refine ⟨fun b => ∏ i, if b i then t i else 1 - t i, fun D => ?_⟩
  simp only [G.ev, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [mul_left_comm _ (D J), ← Finset.mul_sum, ← Fintype.prod_ite_mem J, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (b : Bool) => (if b then t i else 1 - t i) * if i ∈ J then (b.toNat : C) else 1]
  congr 2; ext i
  by_cases h : i ∈ J <;> simp [h]
end PurityLeadingForms

namespace Site

theorem Arc.toral (h : E.Arc L y) (ξ : Crys.Disc p C) : Toral L E.T (pPlaces p) (tw y ξ) := PurityLeadingForms.toral ⟨h.hom, h.triv⟩ ξ

theorem Full.toral {y} (h : E.Full y) (θ : Disc p C σ) : Toral Z.K E.S E.P (tw y θ) := ⟨σ, ‹_›, y, θ, h.hom, h.triv, rfl⟩

theorem Thru.mul (h : E.Thru χ) (k : Toral Z.K E.S E.P ψ) : E.Thru (χ * ψ) :=
  ⟨twist_mul_of_toral h.twist k, fun z m => by simpa [toral_one k (w_mem m) (isDeep m).isFrob.mem_D (isDeep m).isFrob.mem] using h.root z m⟩

theorem Reps.ord (r : E.Reps L w) (le : L ≤ Z.K) (c : IsChar L η) :
    FiniteDimensional C (eigs L η E.Q) ∧ ord L η E.Q = Nat.card {i // SameAt L (w i) η 1} :=
  ord_eq c (fun _ => ⟨r.surj le, fun ⟨i, _, m, e⟩ => e ▸ smul_mem (le m) (r.mem i)⟩) fun _ _ => r.inj

theorem Reps.ord_one (r : E.Reps L w) (le : L ≤ Z.K) : PurityLeadingForms.ord L (1 : 𝔾 p → Cˣ) E.Q = Fintype.card κ := by
  simp [(r.ord le .one).2, SameAt]

section
variable (E L χ η)
def lead (x : Z.B.Pt) : MvPolynomial E.Q C := Classical.epsilon fun P => ∀ y, E.Arc L y →
  Lead (fun ξ => Z.z L E.T (χ * η * tw y ξ) x) (ord L η E.Q) (P.eval (E.sl y))

def form (t : E.Q → C) (x : Z.B.Pt) : C := (E.lead L χ η x).eval t

structure Fac : Prop where
  fld : E.Fld L
  thru : E.Thru χ
  char : Z.Twist L E.S η
end

theorem Fld.fac (f : E.Fld L) (t : E.Thru χ) : E.Fac L χ 1 := ⟨f, t, twist_of_toral (F := ∅) (twist_restrict_of_wide t.twist f.ok f.wide f.le) t1⟩

theorem lead_of {D : Finset κ → C} {v : κ → E.Q} (f : E.Fld L)
    (h : ∀ y, E.Arc L y → Lead (fun ξ => Z.z L E.T (χ * η * tw y ξ) x) (ord L η E.Q) (G.ev D (E.sl y ∘ v))) (s : E.Slope L t) :
    E.form L χ η t x = G.ev D (t ∘ v) := by
  obtain ⟨P, e⟩ : ∃ P : MvPolynomial E.Q C, ∀ t, G.ev D (t ∘ v) = P.eval t := ⟨∑ J, .C (D J) * ∏ i ∈ J, .X (v i), by simp [G.ev]⟩
  simp only [e] at h ⊢
  exact f.ext _ _ s fun y a => (Classical.epsilon_spec (p := fun P : MvPolynomial E.Q C => ∀ y, E.Arc L y →
    Lead (fun ξ => Z.z L E.T (χ * η * tw y ξ) x) (ord L η E.Q) (P.eval (E.sl y))) ⟨P, h⟩ y a).unique (h y a)

theorem IsLead.form {A} (h : E.IsLead L χ w x A) (f : E.Fld L) (r : E.Reps L w) (s : E.Slope L t) :
    E.form L χ 1 t x = G.ev A fun i => t ⟨_, r.mem i⟩ :=
  lead_of (v := fun i => ⟨_, r.mem i⟩) f (by rw [mul_one, r.ord_one f.le]; exact h) s

namespace Fac
variable (h : E.Fac L χ η)
include h

theorem twistS : Z.Twist L E.S (χ * η) := twist_mul₂ (twist_restrict_of_wide h.thru.twist h.fld.ok h.fld.wide h.fld.le) h.char
theorem twist : Z.Twist L E.T (χ * η) := twist_mono_level h.twistS (E.levelT.mono h.fld.le) E.subT

theorem vanish (m : z ∈ E.Q) (s : SameAt L z η 1) (hy : y ∈ homs L E.T (z.w.prime L)) (ξ) (hx : Inv L x) : Z.z L E.T (χ * η * tw y ξ) x = 0 := by
  obtain ⟨φ, fr⟩ := z.w.exists_isFrob ⟨L, Z.isOpen h.fld.ok⟩
  have sub : E.S ⊆ E.T \ z.w.prime L := fun v k => ⟨.inl k, fun n => notMem_S (h.fld.prime m n) k⟩
  have t := twist_mul_of_toral (twist_mono_level h.twistS ⟨h.twist.level.1.diff (z.w.isPrimeSet_prime L).1, E.level.2.trans sub⟩ sub) (toral_tw_of_isHom (y := y) (S := E.T \ z.w.prime L)
    ⟨hy.1.add, hy.1.cont, fun v n g i j => (em _).elim (hy.2 v · g (v.I_le_D i) j) fun k => hy.1.unr v (n ⟨·, k⟩) g i j⟩ ξ)
  have := Z.norm t (·.2 (z.w.mem_prime_self L)) fr x hx
  rw [Set.diff_union_of_subset (s := E.T) fun _ k => .inr (h.fld.prime m k)] at this
  simp [this, toral_one (toral hy ξ) (z.w.mem_prime_self L) fr.mem_D fr.mem,
    s φ fr.mem (w_inj (smul_mem (h.fld.le fr.mem) m) m (Place.mem_D.1 fr.mem_D)),
    Z.H_root h.fld.ok h.thru.twist (notMem_S (w_mem m)) (isDeep m).isFrob fr (h.thru.root z m)]

theorem exists_form [DecidableEq σ] (r : E.Reps L w) (e : σ ↪ κ) (s : ∀ i, SameAt L (w (e i)) η 1) (hx : Inv L x) {d : κ → ℕ}
    (dp : ∀ i, Marked.IsDeep ⟨(w i).w, (w i).τ, (w i).φ ^ d i⟩ L) : ∃ D : Finset σ → C, ∀ y ∈ homs L E.T (pPlaces p), ∀ t : σ → ℤ_[p],
      (∀ i, y ((w (e i)).φ ^ d (e i)) = -(t i * d (e i))) → Lead (fun ξ => Z.z L E.T (χ * η * tw y ξ) x) (Fintype.card σ)
        (∑ J, D J * ((∏ i ∈ J, algebraMap ℚ_[p] C (y (w (e i)).τ)) * ∏ i ∈ Jᶜ, algebraMap ℚ_[p] C (t i))) := by
  choose a ha aτ aφ using fun j => h.fld.coord dp r.reps (fun i => if i = e j then 1 else 0) 0
  choose b hb bτ bφ using fun j => h.fld.coord dp r.reps 0 fun i => if i = e j then -d i else 0
  dsimp only at aτ aφ bτ bφ
  have key {y} (m : y ∈ homs L E.T (pPlaces p)) (i) (a : y (w i).τ = 0) (b : y ((w i).φ ^ d i) = 0) : y ∈ homs L E.T ((w i).w.prime L) :=
    ⟨m.1, (triv_marked (Z.isOpen h.fld.ok) m.1 (dp i) a b :)⟩
  refine (PurityLeadingForms.exists_coeffs (Φ := fun ψ => Z.z L E.T (χ * η * ψ) x) (Y := homs L E.T (pPlaces p)) (fun I _ y m => ?_)
    (fun i _ m ξ => h.vanish (r.mem _) (s i) m ξ hx) ha hb (fun i j n => key (ha j) _ (by simp [aτ, n.symm]) (aφ _ _))
    fun i j n => key (hb j) _ (bτ _ _) (by simp [bφ, n.symm])).imp fun D k y hy t fr => ?_
  · have m := (hom_pi (y := fun g j => y j g)).2 m
    obtain ⟨Φ, loc, one, hol⟩ := Z.hol h.twist h.fld.ok le_rfl I _ m.1 2⁻¹ (by norm_num)
    refine (hol x hx).congr fun θ b => ?_
    have tor : Toral L E.T (pPlaces p) _ := ⟨I, ‹_›, _, θ, m.1, m.2, rfl⟩
    rw [← one _ tor x hx]
    unfold PreBlocks.Deform.pt
    rw [loc θ b 1 (one_mem_ball (by norm_num)) (tame_same tor)]
  have m : y - ∑ i, (y (w (e i)).τ • a i + t i • b i) ∈ homs L E.T (pPlaces p) :=
    sub_mem hy (sum_mem fun i _ => add_mem (Submodule.smul_mem _ _ (ha i)) (Submodule.smul_mem _ _ (hb i)))
  have := k _ m (fun i => key m _ (by simp [aτ, bτ]) (by simp [aφ, bφ, fr])) (fun i => y (w (e i)).τ) t
  rwa [sub_add_cancel] at this

theorem exists_coeffs (r : E.Reps L w) (e : σ ↪ κ) (s : ∀ i, SameAt L (w (e i)) η 1) (hx : Inv L x) : ∃ D, E.IsLead L (χ * η) (w ∘ e) x D := by
  classical
  choose d dv dp using fun i => h.fld.deg (r.mem i)
  exact (h.exists_form r e s hx dp).imp fun D k y a => by
    simpa [G.ev] using k y ⟨a.hom, a.triv⟩ 1 fun i => by simp [a.frob _ (r.mem _) _ ((dv (e i) _).2 dvd_rfl)]

theorem exists_poly (hx : Inv L x) : ∃ (κ : Type) (_ : Fintype κ) (v : κ → E.Q) (D : Finset κ → C), (∀ i, SameAt L (v i).1 η 1) ∧
    (∀ i j, (v i).1 ∈ orb L (v j).1 → i = j) ∧
    ∀ y, E.Arc L y → Lead (fun ξ => Z.z L E.T (χ * η * tw y ξ) x) (ord L η E.Q) (G.ev D (E.sl y ∘ v)) := by
  obtain ⟨n, w, r⟩ := E.exists_reps h.fld.ok
  have := Fintype.ofFinite {i // SameAt L (w i) η 1}
  obtain ⟨D, k⟩ := h.exists_coeffs r (.subtype fun i => SameAt L (w i) η 1) (·.2) hx
  rw [(r.ord h.fld.le h.char.isChar).2, Nat.card_eq_fintype_card]
  exact ⟨_, this, fun i => ⟨_, r.mem i⟩, D, (·.2), fun _ _ m => Subtype.ext (r.inj m), k⟩

theorem lead (a : E.Arc L y) (hx : Inv L x) : Lead (fun ξ => Z.z L E.T (χ * η * tw y ξ) x) (ord L η E.Q) ((E.lead L χ η x).eval (E.sl y)) := by
  classical
  obtain ⟨κ, _, v, D, -, -, k⟩ := h.exists_poly hx
  rw [← form, lead_of h.fld k (h.fld.slope a)]; exact k y a

theorem isForm (s : E.Slope L t) : Z.B.IsForm L (χ * η) (E.form L χ η t) := by
  have f {y} (a : E.Arc L y) (ξ) := Z.isForm (twist_mul_of_toral h.twist (a.toral ξ))
  refine ⟨fin h.fld.ok, h.twist.isChar, fun x b φ e hx row col c => ?_, fun x x' hx hx' n => h.fld.ext _ _ s fun y a => ?_⟩
  · have i := row.inv_smul col
    refine (h.fld.ext _ (E.lead L χ η x + .C c * (E.lead L χ η (x + φ • e) - E.lead L χ η x)) s fun y a => ?_).trans (by simp [form])
    rw [map_add, map_mul, map_sub, MvPolynomial.eval_C]
    refine ((h.lead a (hx.add (i.smul c))).congr fun ξ _ => ?_).unique ((h.lead a hx).add (lead_mul (lead_sub (h.lead a (hx.add i)) (h.lead a hx)) c))
    obtain ⟨u, ne, r, k⟩ := exists_same (s := b) h.twist.isChar (f a ξ).isChar fun l m e => by simpa using tame_same (a.toral ξ) b l m e
    rw [show φ • e = ((u ∘ Z.B.slot)⁻¹ * φ) • (u ∘ Z.B.slot) • e from funext fun r => by simp [smul_smul, mul_right_comm _ (φ r), ne]]
    exact (f a ξ).affine x b _ _ hx ((r _).1 row) ((k _).1 col) c
  refine ((h.lead a hx).congr fun ξ _ => (f a ξ).null x x' hx hx' fun r => (sup_le_sup_left (Submodule.span_mono ?_) _ :
    Z.B.null L _ r ≤ Z.B.null L _ r) (n r)).unique (h.lead a hx')
  rintro _ ⟨e, c, l, m, k, rfl⟩
  exact ⟨e, c, l, m, k, by simp [tame_same (a.toral ξ) _ l m k]⟩

theorem congr {t'} (hx : Inv L x) (s : E.Slope L t) (s' : E.Slope L t') (e : ∀ z : E.Q, SameAt L z.1 η 1 → t z = t' z) :
    E.form L χ η t x = E.form L χ η t' x := by
  classical
  obtain ⟨κ, _, v, D, m, -, k⟩ := h.exists_poly hx
  rw [lead_of h.fld k s, lead_of h.fld k s']
  exact congrArg _ (funext fun i => e _ (m i))

theorem affine {d} (hx : Inv L x) (s : E.Slope L t) (s' : E.Slope L d) (on : ∀ v : E.Q, d v ≠ 0 → v.1 ∈ orb L z) (c : C) :
    E.form L χ η (t + c • d) x = E.form L χ η t x + c * (E.form L χ η (t + d) x - E.form L χ η t x) := by
  classical
  obtain ⟨κ, _, v, D, -, inj, k⟩ := h.exists_poly hx
  rw [lead_of h.fld k s, lead_of h.fld k fun a b m => by simp [s a b m, s' a b m], lead_of h.fld k fun a b m => by simp [s a b m, s' a b m]]
  simp only [G.ev, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  obtain ⟨a, b, e⟩ : ∃ a b, ∀ c : C, ∏ i ∈ J, ((t + c • d) ∘ v) i = a + c * b := by
    by_cases! n : ∀ i ∈ J, d (v i) = 0
    · exact ⟨∏ i ∈ J, t (v i), 0, by simp +contextual [n]⟩
    obtain ⟨i, m, n⟩ := n
    refine ⟨t (v i) * ∏ j ∈ J.erase i, t (v j), d (v i) * ∏ j ∈ J.erase i, t (v j), fun c => ?_⟩
    rw [← Finset.mul_prod_erase _ _ m, ← mul_assoc, ← add_mul]
    exact congrArg _ (Finset.prod_congr rfl fun j m => by
      simp [show d (v j) = 0 from by_contra fun k => Finset.ne_of_mem_erase m (inj _ _ (orb_eq (on _ n) ▸ on _ k))])
  have e₀ := e 0
  have e₁ := e 1
  simp only [zero_smul, one_smul, add_zero] at e₀ e₁
  rw [e, e₀, e₁]; ring
end Fac

theorem Fld.exists_lead (f : E.Fld L) (h : E.Thru χ) (r : E.Reps L w) (hx : Inv L x) : ∃ D, E.IsLead L χ w x D :=
  mul_one χ ▸ (f.fac h).exists_coeffs r (.refl κ) (fun _ _ _ _ => rfl) hx

theorem Fac.shift (h : E.Fac L χ η) (tor : Toral Z.K E.S E.P ψ) (e : ∀ g ∈ L, ψ g = η g) : E.form L χ η = E.form L (χ * ψ) 1 := by
  obtain ⟨n, w, r⟩ := E.exists_reps h.fld.ok
  have s (i) : SameAt L (w i) η 1 := fun l m k =>
    (e l m).symm.trans (toral_one tor (w_mem (r.mem i)) (Place.mem_D.2 (congrArg Marked.w k)) (h.fld.le m))
  have o : ord L η E.Q = ord L (1 : 𝔾 p → Cˣ) E.Q := by simp [r.ord_one h.fld.le, (r.ord h.fld.le h.char.isChar).2, s]
  have k (ν) : Z.z L E.T (χ * η * ν) = Z.z L E.T (χ * ψ * 1 * ν) := Z.congr fun g m => by simp [e g m]
  unfold form Site.lead
  simp only [o, k]

theorem Fld.near (f : E.Fld L) (h : E.Thru χ) {y : 𝔾 p → σ → ℤ_[p]} (fl : E.Full y) {I : Type} (x : I → Z.B.Pt) (t : I → E.Q → C)
    (hx : ∀ i, Inv L (x i)) (ht : ∀ i, E.Slope L (t i)) {P : MvPolynomial I C} (ne : P.eval (fun i => E.form L χ 1 (t i) (x i)) ≠ 0) :
    Near fun θ => ∃ Φ : Z.B.Deform L (tw y θ), P.eval (fun i => E.form L (χ * tw y θ) 1 (t i) (Φ.pt (x i))) ≠ 0 := by
  intro ρ lt
  obtain ⟨n, w, r⟩ := E.exists_reps f.ok
  choose a arc sl using fun b : Fin n → Bool => f.exists_arc r fun i => (b i).toNat
  have k := (hom_pi (F := ∅) (y := fun g => Sum.elim (y g) (a · g))).2
    (Sum.forall.2 ⟨hom_pi.1 ⟨hmono fl.hom f.le E.subT, fun _ => False.elim⟩, fun b => ⟨(arc b).hom, fun _ => False.elim⟩⟩)
  have lt' : max ρ 2⁻¹ < 1 := max_lt lt (by norm_num)
  obtain ⟨Φ, loc, one, hol⟩ := Z.hol (f.fac h).twist f.ok le_rfl _ _ k.1 _ lt'
  have inv (θ i) : Inv L ((Φ θ).pt (x i)) := fun l m r => by simp only [PreBlocks.Deform.pt, hx i l m r, (Φ θ).inv l m r]
  refine ⟨fun θ => P.eval fun i => E.form L (χ * tw y θ) 1 (t i) ((Φ (θ.comp (proj .inl))).pt (x i)), ?_, ?_, fun θ _ n => ⟨Φ (θ.comp (proj .inl)), n⟩⟩
  swap
  · refine ne_of_eq_of_ne (congrArg (P.eval ·) (funext fun i => ?_)) ne
    rw [tw_one, mul_one]
    exact f.ext _ _ (ht i) fun y a => (((f.fac h).lead a (inv 1 i)).congr fun ξ _ => one _ (a.toral ξ) _ (hx i)).unique ((f.fac h).lead a (hx i))
  clear ne
  induction P using MvPolynomial.induction_on with
  | C c => simpa using .const c
  | add _ _ a b => simpa using a.add b
  | mul_X _ i ih => ?_
  simp only [map_mul, MvPolynomial.eval_X]
  refine ih.mul (affinoid_ball lt) ?_
  obtain ⟨c, hc⟩ := interpolate fun j => t i ⟨_, r.mem j⟩
  refine (UnifLim.sum .univ fun b _ => ((Approx.const (c b)).mul (affinoid_ball lt)
    (g := fun θ => E.form L (χ * tw y θ) 1 (E.sl (a b)) ((Φ (θ.comp (proj .inl))).pt (x i))) ?_).unif).approx.congr fun θ _ => ?_
  swap
  · obtain ⟨D, l⟩ := f.exists_lead (h.mul (fl.toral θ)) r (inv (θ.comp (proj .inl)) i)
    simp only [l.form f r (ht i), hc, fun b => l.form f r (f.slope (arc b))]
    simp [Site.sl, sl]
  replace hol := hol _ (hx i)
  obtain ⟨B, hB⟩ := hol.unif.bdd (affinoid_ball lt').unif
  have m₁ {θ : Disc p C σ} (m : θ ∈ ball C .univ ρ) : θ.comp (proj (B := σ ⊕ (Fin n → Bool)) .inl) ∈ ball C .univ (max ρ 2⁻¹) :=
    fun _ _ => le_max_of_le_left (m _ trivial)
  have mem {θ} (m) {ξ} (k : ξ ∈ Crys.Disc.half p C) := mul_mem_ball (ψ := ξ.comp (PurityLeadingForms.coord (.inr b))) lt' (@m₁ θ m) fun _ _ => le_max_of_le_right (k _ trivial)
  refine Lead.approx (m := ord L (1 : 𝔾 p → Cˣ) E.Q) (fun θ m => hol.affine Crys.Disc.affinoid (θ.comp (proj .inl)) (PurityLeadingForms.coord (.inr b)) fun _ => mem m)
    (fun ξ k => (hol.affine (affinoid_ball lt) (ξ.comp (PurityLeadingForms.coord (.inr b))) (proj .inl) fun θ m => by rw [mul_comm]; exact mem m k).congr
      fun θ _ => by rw [mul_comm (ξ.comp _)]) (fun θ m ξ k => hB _ (mem m k))
    fun θ m => ((f.fac (h.mul (fl.toral θ))).lead (arc b) (inv _ i)).congr fun ξ k => ?_
  unfold PreBlocks.Deform.pt
  rw [loc _ (mem m k) _ (m₁ m) fun s l i j => mul_eq_left.2 (tame_same ((arc b).toral ξ) s l i j), mul_one, mul_one, mul_assoc]
  rfl

end Site
end ArtinSoluble.L.Purity₂
