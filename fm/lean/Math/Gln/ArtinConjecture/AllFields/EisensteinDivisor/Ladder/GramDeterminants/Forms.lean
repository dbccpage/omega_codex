import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.GramDeterminants.TameFields
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symbol
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Effacement
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev} {σ : Site Th n A S}
namespace GramDeterminants
open MvPolynomial
variable {Λ ι B : Type} [Fintype ι] [CommRing B]

def ev {L : Type} (f : L → R) : MvPolynomial L ℤ →+* R := eval₂Hom (Int.castRingHom R) f
@[simp] theorem ev_X {L : Type} (f : L → R) (a) : ev f (X a) = f a := eval₂Hom_X' ..
theorem map_ev {L : Type} (φ : R →+* B) (f : L → R) (G) : φ (ev f G) = ev (fun a => φ (f a)) G :=
  RingHom.congr_fun (f := φ.comp (ev f)) (ringHom_ext' (Subsingleton.elim _ _) (by simp)) G

theorem dvd_ev {L : Type} {f g : L → R} {d : R} (G) (h : ∀ a, d ∣ f a - g a) : d ∣ ev f G - ev g G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ a b => rw [map_add, map_add, add_sub_add_comm]; exact a.add b
  | mul_X _ i a => rw [map_mul, map_mul, ev_X, ev_X]; exact dvd_mul_sub_mul a (h i)
theorem newton_one (N) (a : ℕ → R) : newton N a 1 = -a 1 := by rw [newton]; simp

structure Shape (n : ℕ) (Λ ι : Type) where
  G : ι → MvPolynomial (Λ × Full (n + 1)) ℤ
  h : ι → MvPolynomial (Λ × Λ) ℤ
  w : ℕ
  weight : ∀ {R : Type} [CommRing R] (ξ : Derivation ℤ R R) (y : Λ → Mat (n + 1) R) (col), (∀ a i l, ξ (y a i l) = edge col (y a) i l) →
    ∀ i, ξ (ev (fun a => y a.1 a.2.1 a.2.2) (G i)) = w * ev (fun a => y a.1 a.2.1 a.2.2) (G i)

namespace Shape
variable (Φ : Shape n Λ ι) (a : σ.Arc) (u : Λ → F.G)
variable (σ) in
def co (i : ι) : σ.𝒜.A := ev (fun b => flat σ.𝒜.P.t (σ.𝒜.P.x (u b.1)).y b.2.1 b.2.2) (Φ.G i)
def fn (i : ι) : σ.Γ.X := ev (fun b => a.tr (u b.1 * u b.2)) (Φ.h i)
def lead (m : ℕ) : σ.Γ.C := ∑ i, σ.Γ.c (Φ.co σ u i) * σ.Γ.lead m (Φ.fn a u i)
def coef (u : Λ → 𝔾 p) (i : ι) : Coef p n :=
  ev (fun b => flat (fun j => X (.inl j)) (.of fun i l => X (.inr (u b.1, i, l))) b.2.1 b.2.2) (Φ.G i)
def poly (w : Λ × Λ → Place p) (i : ι) : MvPolynomial (HVar p (n + 2)) ℤ := ev (fun b => -X (.hecke (w b) 1)) (Φ.h i)

theorem ev_coef (i) : Coef.ev σ.𝒜.P (Φ.coef (fun b => (u b : 𝔾 p)) i) = Φ.co σ u i := by
  rw [coef, map_ev, co]; congr 2; ext b
  rw [← Matrix.map_apply (f := Coef.ev _), map_flat]
  congr 1
  · ext; exact eval₂Hom_X' ..
  · ext; exact (eval₂Hom_X' ..).trans (dif_pos (u _).2)

theorem vars_ev {L L' : Type} {s : Set L'} (f : L → MvPolynomial L' ℤ) (h : ∀ a, f a ∈ supported ℤ s) (G) :
    ∀ v ∈ (ev f G).vars, v ∈ s := by
  have := (ev (fun a => (⟨f a, h a⟩ : (supported ℤ s).toSubring)) G).2
  rw [← Subring.coe_subtype, map_ev] at this
  exact mem_supported.1 this

theorem coef_in (i) : (Φ.coef (fun b => (u b : 𝔾 p)) i).IsSupportedOnFieldGroup F := fun _ => by
  refine vars_ev (s := {v : Fin (n + 1) ⊕ 𝔾 p × Full (n + 1) | v.elim (fun _ => True) (·.1 ∈ F.G)}) _ (fun b => ?_) _ _
  rw [flat, toMat_apply]
  refine mul_mem (prod_mem fun j _ => ?_) (X_mem_supported.2 (u _).2)
  rw [Function.update_apply]; split_ifs
  exacts [one_mem _, X_mem_supported.2 trivial, one_mem _]

omit [Fact p.Prime] in
theorem vars_poly (w : Λ × Λ → Place p) (Q : HVar p (n + 2) → Prop) (h : ∀ b, Q (.hecke (w b) 1)) (i) :
    ∀ v ∈ (Φ.poly w i).vars, Q v := vars_ev (s := {v | Q v}) _ (fun b => neg_mem (X_mem_supported.2 (h b))) _

variable (Th m e c) in
structure Good : Prop where
  hyp : Hyp Th n
  mode : Mode Th n c
  cyc : Cyc Th n (m + 1)
  ord : ∀ {F : Fld E} {A} {S : F.Lev} {σ : Site Th n A S} (a : σ.Arc) (u i), σ.t ^ m ∣ Φ.fn a u i
  dvd : ∀ {F : Fld E} {A} {S : F.Lev} {σ : Site Th n A S} (a : σ.Arc) (u), (p : σ.Γ.C) ^ e ∣ Φ.lead a u m

theorem lead_congr {u u' : Λ → F.G} (h : ∀ b, toG S (u b) = toG S (u' b)) : Φ.lead a u m = Φ.lead a u' m := by
  have t {g h} (e : toG S g = toG S h) : a.tr g = a.tr h := by rw [← a.level g (g⁻¹ * h) (toG_eq_iff_mem_pKer.1 e), mul_inv_cancel_left]
  have this (b b') : a.tr (u b * u b') = a.tr (u' b * u' b') := t (by simp [h])
  simp only [lead, co, fn, this, y_congr σ (h _)]

variable (S) in
def Reps (w : Λ × Λ → Place p) : Prop := ∀ b, FrobIs S (w b) (u b.1 * u b.2)
variable (S) in
theorem exists_reps : ∃ w, Reps S u w := by
  choose w _ h using fun b : Λ × Λ => exists_frobIs S (u b.1 * u b.2).2
  exact ⟨w, h⟩

variable {u Φ} {w : Λ × Λ → Place p}
theorem Reps.anti (r : Reps T u w) (l : S ≤ T) : Reps S u w := fun b => (r b).anti l
theorem Reps.ok (r : Reps T u w) (H : Hyp Th n) (l : S ≤ T) (i) : Fam.Ok Th (heckeFam F Th (Φ.poly w i)) S T :=
  heckeFamily_isAdmissibleFamily H (Φ.vars_poly w _ (fun b => ⟨(r.anti l b).1, (r b).1⟩) i)

variable (G : Φ.Good Th m e c)
include G

theorem Good.form_eq (r : Reps S u w) : (∀ i, σ.Ord m (heckeFam F Th (Φ.poly w i))) ∧
    σ.form m (Φ.coef fun b => (u b : 𝔾 p)) (fun i => heckeFam F Th (Φ.poly w i)) = Φ.lead a u m := by
  have this (i) : ∃ f g, Φ.fn a u i = σ.t ^ m * f ∧ σ.val (heckeFam F Th (Φ.poly w i)) = σ.t ^ m * (f + σ.t * g) := by
    obtain ⟨f, hf⟩ := G.ord a u i
    obtain ⟨g, hg⟩ : σ.t ^ (m + 1) ∣ ev (Th.heckeVariableValue σ.Γ.x) (Φ.poly w i) - Φ.fn a u i := by
      rw [poly, map_ev (ev (Th.heckeVariableValue σ.Γ.x)), fn]
      refine dvd_ev _ fun b => ?_
      obtain ⟨v, f, e⟩ := a.hecke (u b.1 * u b.2)
      rw [e, map_neg, ev_X, neg_sub_neg, sub_eq_add_neg]
      have := (G.cyc σ).pow _ v _ 1 (r b) (by simpa using f)
      rwa [newton_one] at this
    exact ⟨f, g, hf, show ev (Th.heckeVariableValue σ.Γ.x) (Φ.poly w i) = _ by linear_combination hg + hf⟩
  choose f g hf hg using this
  refine ⟨fun i => ⟨_, hg i⟩, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [ev_coef, hg, hf, σ.lead_eq G.hyp, σ.lead_eq G.hyp, map_add, (σ.j_eq_zero G.hyp).2 (dvd_mul_right _ _), add_zero]

variable (σ) in
theorem Good.form (r : Reps S u w) : (∀ i, σ.Ord m (heckeFam F Th (Φ.poly w i))) ∧
    (p : σ.Γ.C) ^ e ∣ σ.form m (Φ.coef fun b => (u b : 𝔾 p)) fun i => heckeFam F Th (Φ.poly w i) :=
  let ⟨a⟩ := σ.nonempty_arc G.hyp
  ⟨(G.form_eq a r).1, (G.form_eq a r).2 ▸ G.dvd a u⟩

variable (u) in
theorem Good.exists_sym : ∃ s, σ.IsSym e c (Φ.lead a u m) s := by
  obtain ⟨B, l, -, h⟩ := σ.exists_isSym_form G.hyp _ Filter.univ_mem
  obtain ⟨w, r⟩ := exists_reps B u
  obtain ⟨s, hs, -⟩ := h G.mode _ _ m e (r.ok G.hyp l) (fun _ τ _ l => (G.form τ (r.anti l)).1) (G.form σ (r.anti l)).2
  exact ⟨s, (G.form_eq a (r.anti l)).2 ▸ hs⟩

theorem Good.exists_up {L : Type} [Fintype L] (g : L → F.G) :
    ∃ (T : F.Lev) (τ : Site Th n A T) (b : τ.Arc) (V : Quo τ c) (ℓ : L → F.G) (δ : τ.𝒜.A) (π : τ.𝒜.A →+* σ.𝒜.A),
      (∀ a, toG S (ℓ a) = toG S (g a)) ∧ EisensteinLadder.Indep V.tame V.x ℓ (V.π δ) ∧ τ.𝒜.P.map π = σ.𝒜.P ∧ π δ ∉ σ.ideal c ∧
      τ.ideal c ≤ (σ.ideal c).comap π ∧ ∀ u u' s, (∀ a, toG S (u a) = toG S (u' a)) → τ.IsSym e c (Φ.lead b u' m) s →
        π s ∈ σ.ideal c → σ.IsSym e c (Φ.lead a u m) 0 := by
  obtain ⟨T, τ, ℓ, δ, d, hℓ, ind, ne⟩ := exists_letters σ G.hyp g
  obtain ⟨π, loc, eq, -, h⟩ := d.exists_lower G.hyp σ τ
  obtain ⟨b⟩ := τ.nonempty_arc G.hyp
  obtain ⟨V⟩ := nonempty_quo τ (G.mode.imp_right And.left)
  refine ⟨T, τ, b, V, ℓ, δ, π.toRingHom, hℓ, ind V, eq, fun h => ne _ loc eq (ideal_le_p σ V.hc h),
    ideal_le τ (by simp [c_mem]) (by have := t_mem σ (c := c); rwa [← eq] at this), fun u u' s hu hs z => ?_⟩
  obtain ⟨w, r⟩ := exists_reps T u'
  rw [← (G.form_eq b r).2] at hs
  rw [Φ.lead_congr a hu, ← (G.form_eq a (r.anti d.le)).2]
  exact (h G.mode _ _ m e (r.ok G.hyp d.le) (G.form τ r).1 s hs).iff.2 (by simpa using z)

variable {s : σ.𝒜.A} (hs : σ.IsSym e c (Φ.lead a u m) s) (V : Quo σ c)
include hs

theorem Good.kill {d} (hd : d ∈ Der V.π ∅) (ht : ∀ j, d (σ.𝒜.P.t j) = 0)
    (tame : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i l, d ((σ.𝒜.P.x g).y i l) ∈ (σ.𝒜.P.trivialityIdeal g).map V.π)
    (hu : ∀ b i l, d ((σ.𝒜.P.x (u b)).y i l) = 0) : d s = 0 := by
  obtain ⟨s', e'⟩ := V.surj (d s)
  obtain ⟨Z, hZ, thin⟩ := σ.exists_thin
  refine e' ▸ V.ker.2 (thin c V.hc s' fun W k hW => ?_)
  set J := σ.ideal c ⊔ σ.𝒜.P.thinIdeal W ⊔ maximalIdeal _ ^ k
  by_cases top : J = ⊤
  · simp [top]
  obtain ⟨R, _, _, _, _, y, loc, ker⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsArtinianRing R) (_ : Algebra O R)
      (y : σ.𝒜.A →ₐ[O] R), IsLocalHom y.toRingHom ∧ ∀ {a}, y a = 0 ↔ a ∈ J := by
    have := Ideal.Quotient.nontrivial_iff.2 top
    have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    refine ⟨σ.𝒜.A ⧸ J, inferInstance, this, (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 ⟨k, ?_⟩, inferInstance,
      Ideal.Quotient.mkₐ O J, .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_mem⟩
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
    exact Ideal.map_mk_eq_bot_of_le le_sup_right
  have le (a) (h : a ∈ σ.ideal c) : y a = 0 := ker.2 (Ideal.mem_sup_left (Ideal.mem_sup_left h))
  obtain ⟨q, hq⟩ := V.lift y.toRingHom le
  have mk : IsMarked (σ.𝒜.P.map y) (σ.𝒜.P.map fun a => q (d a)) none := by
    refine ⟨by ext; simp [ht], fun v hv => ?_, by simp, by simp⟩
    have D : W v ∈ Dec v := (Subgroup.closure_le _).2 (hZ v).2 (hW v hv).1
    have z (a) (h : a ∈ σ.𝒜.P.trivialityIdeal (W v)) : y a = 0 :=
      ker.2 (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem v (Ideal.mem_iSup_of_mem hv h))))
    refine ⟨W v, D, (hW v hv).2, ?_, ?_⟩ <;> ext i l
    · simpa [Matrix.one_apply, sub_eq_zero] using z _ (Ideal.subset_span ⟨i, l, rfl⟩)
    · exact (Ideal.map_le_iff_le_comap (K := RingHom.ker q)).2 (fun a h => (hq a).trans (z a h)) (tame v hv _ D i l)
  obtain ⟨F', T, lay, l, -, unr, sees, eff⟩ := σ.efface G.hyp G.mode (y := y) ⟨loc, by simpa using le _ (c_mem σ), le _ (t_mem σ)⟩
    (d := fun a => q (d a)) ⟨by simp [hd.1], by simp [hd.2.1, hq], by simp⟩ mk S
  choose v hv ve using fun b => sees.lift (u b) (by ext; simp [hu])
  let u' (b) : F.G := ⟨v b, lay.le (hv b)⟩
  obtain ⟨w, r⟩ := exists_reps T u'
  rw [Φ.lead_congr a (u' := u') fun b => toG_eq_iff_mem_pKer.2 (ve b), ← (G.form_eq a (r.anti l)).2] at hs
  refine ker.1 ((hq s').symm.trans ?_)
  rw [e']
  refine eff (Φ.coef v) (Φ.poly w) m e (Φ.coef_in fun b => (⟨v b, hv b⟩ : F'.G))
    (Φ.vars_poly w _ fun b => ⟨(r.anti l b).1, (r b).1, ((r b).layer (S' := T.above lay.le) lay unr (mul_mem (hv _) (hv _)) le_rfl).1⟩)
    (fun K U τ k le _ l => G.form τ (u := fun b => ⟨v b, le (hv b)⟩) fun b => ?_) s hs
  exact ((r b).layer k (fun w h => (unr w h).trans le) (le (mul_mem (hv _) (hv _))) l).2

theorem Good.effaced {Y : Set F.G} (hY : ∀ b, u b ∈ Y) : Effaced V.tame V.x Y (m + Φ.w) (V.π s) := by
  intro ξ hξ β γ sc
  choose η sym hη _ using σ.exists_euler
  have en (col g i l) : η col ((σ.𝒜.P.x g).y i l) = edge col (σ.𝒜.P.x g).y i l := congrFun₂ (hη col g) i l
  have wt (col) : V.π (η col s) = (m + Φ.w) * V.π s := by
    obtain ⟨w, r⟩ := exists_reps S u
    rw [← (G.form_eq a r).2] at hs
    have := V.ker.2 <| hs.weight G.hyp σ (w := Φ.w) (sym col) fun i => by
      rw [ev_coef, co, Φ.weight (η col) (fun b => flat σ.𝒜.P.t (σ.𝒜.P.x (u b)).y) col fun b i l => ?_]
      · simp
      rw [der_flat _ fun j h => by simp [(sym col).t, h], hη]
      simp [flat, toMat_apply, edge]
    simp only [map_sub, map_mul, map_add, map_natCast, map_one] at this
    linear_combination this
  have := G.kill a hs V (d := fun a => ξ (V.π a) - β * V.π (η true a) - γ * V.π (η false a))
    ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring, by simp⟩ (fun j => ?_) (fun v hv g hg i l => ?_) fun b i l => ?_
  · simp only [wt] at this; push_cast; linear_combination this
  · simp only [hξ.1, (sym _).t]; split_ifs with h <;> simp [h, V.ker.2 (t_mem σ)]
  · have mem : V.π (((σ.𝒜.P.x g).y - 1) i l) ∈ (σ.𝒜.P.trivialityIdeal g).map V.π := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, l, rfl⟩)
    have this (col) : V.π (η col ((σ.𝒜.P.x g).y i l)) ∈ (σ.𝒜.P.trivialityIdeal g).map V.π := by
      rw [en, edge, Matrix.of_apply]
      generalize (if col then l else i) = k
      split_ifs with h
      exacts [by simpa [h.1] using mem, by simp]
    refine sub_mem (sub_mem ?_ (Ideal.mul_mem_left _ _ (this _))) (Ideal.mul_mem_left _ _ (this _))
    simpa [Matrix.one_apply, apply_ite ξ] using hξ.2 v hv g hg _ mem
  · have := sc _ (hY b) i l
    rw [V.der_entry hξ, V.entry, mul_left_comm] at this
    rw [mul_left_cancel₀ (fun h => fac_notMem σ i l (ideal_le_p σ V.hc (V.ker.1 h))) this, en, en]
    by_cases hi : i = .last _ <;> by_cases hl : l = .last _ <;> simp [edge, Same, hi, hl, eq_comm (a := Fin.last _)]

end Shape
end GramDeterminants
end ArtinAllFields.EisensteinLadder
