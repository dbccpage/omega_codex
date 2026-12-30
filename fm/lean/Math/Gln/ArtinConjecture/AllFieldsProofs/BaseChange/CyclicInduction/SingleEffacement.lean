import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Level
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Effacement
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.AnnihilatingField
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.PowerSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicColumnMatrices
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble IsLocalRing ArtinAllFields.EisensteinContinuation₃

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {Th : Theory E O} {n : ℕ} {A : Set (Place p)} {S T : F.Lev}

abbrev Poly (p n : ℕ) : Type := MvPolynomial (HVar p (n + 2)) ℤ

def heckeNewtonDefectPoly (n : ℕ) (v w : Place p) (k : ℕ) : Poly p n :=
  MvPolynomial.X (HVar.hecke w 1) + newton (n + 2) (fun i => MvPolynomial.X (HVar.hecke v i)) k
def heckeLocalDefectPoly (n : ℕ) (v : Place p) (g : 𝔾 p) (w : Place p) : Poly p n :=
  MvPolynomial.X (HVar.hecke w 1) - MvPolynomial.X (HVar.sym v g 1)
def heckePrimeDifferencePoly (n : ℕ) (w w' : Place p) : Poly p n :=
  MvPolynomial.X (HVar.hecke w' 1) - MvPolynomial.X (HVar.hecke w 1)

theorem heckeNewtonDefectPoly_one (v w : Place p) : heckeNewtonDefectPoly n v w 1 = heckePrimeDifferencePoly (p := p) n v w := by
  rw [heckeNewtonDefectPoly, heckePrimeDifferencePoly, newton]
  simp
  ring

theorem heckeNewtonDefectPoly_change (v w w' : Place p) (k : ℕ) : heckeNewtonDefectPoly n v w k = heckeNewtonDefectPoly (p := p) n v w' k + heckePrimeDifferencePoly n w' w := by
  simp only [heckeNewtonDefectPoly, heckePrimeDifferencePoly]; ring
theorem heckePrimeDifferencePoly_change (u w w' : Place p) : heckePrimeDifferencePoly (p := p) n u w = heckePrimeDifferencePoly n u w' + heckePrimeDifferencePoly n w' w := by
  simp only [heckePrimeDifferencePoly]; ring
theorem heckeLocalDefectPoly_change (v : Place p) (g : 𝔾 p) (w w' : Place p) : heckeLocalDefectPoly n v g w = heckeLocalDefectPoly (p := p) n v g w' + heckePrimeDifferencePoly n w' w := by
  simp only [heckeLocalDefectPoly, heckePrimeDifferencePoly]; ring

theorem vars_heckeNewtonDefectPoly {v w : Place p} {k : ℕ} {x : HVar p (n + 2)} (h : x ∈ (heckeNewtonDefectPoly n v w k).vars) :
    ∃ i, x = .hecke v i ∨ x = .hecke w i := by
  let U : Subalgebra ℤ (Poly p n) := MvPolynomial.supported ℤ {x : HVar p (n + 2) | ∃ i, x = .hecke v i ∨ x = .hecke w i}
  have hX : ∀ i, MvPolynomial.X (HVar.hecke v i) ∈ U := fun i => MvPolynomial.X_mem_supported.2 ⟨i, .inl rfl⟩
  have hN : newton (n + 2) (fun i => (MvPolynomial.X (HVar.hecke v i) : Poly p n)) k ∈ U := by
    have e := map_newton' (U.val : U →+* Poly p n) (n + 2) (fun i => (⟨_, hX i⟩ : U)) k
    simp only [RingHom.coe_coe, Subalgebra.coe_val] at e
    rw [← e]
    exact SetLike.coe_mem _
  have hW : MvPolynomial.X (HVar.hecke w 1) ∈ U := MvPolynomial.X_mem_supported.2 ⟨1, .inr rfl⟩
  have hU : heckeNewtonDefectPoly n v w k ∈ U := add_mem hW hN
  exact MvPolynomial.mem_supported.1 hU h

theorem vars_heckePrimeDifferencePoly {v w : Place p} {x : HVar p (n + 2)} (h : x ∈ (heckePrimeDifferencePoly n v w).vars) :
    ∃ i, x = .hecke v i ∨ x = .hecke w i := vars_heckeNewtonDefectPoly (k := 1) (by rwa [heckeNewtonDefectPoly_one])

theorem vars_heckeLocalDefectPoly {v w : Place p} {g : 𝔾 p} {x : HVar p (n + 2)} (h : x ∈ (heckeLocalDefectPoly n v g w).vars) :
    x = .sym v g 1 ∨ x = .hecke w 1 :=
  by
  let Q : Set (HVar p (n + 2)) := {x | x = .sym v g 1 ∨ x = .hecke w 1}
  have hU : heckeLocalDefectPoly n v g w ∈ MvPolynomial.supported ℤ Q :=
    sub_mem (MvPolynomial.X_mem_supported.2 (show HVar.hecke w 1 ∈ Q from Or.inr rfl))
      (MvPolynomial.X_mem_supported.2 (show HVar.sym v g 1 ∈ Q from Or.inl rfl))
  exact MvPolynomial.mem_supported.1 hU h

section
variable (σ : Site Th n A S)

abbrev ev (h : Poly p n) : σ.Γ.X := σ.val (heckeFam F Th h)

theorem ev_add (h h' : Poly p n) : ev σ (h + h') = ev σ h + ev σ h' := by simp [ev, Site.val, heckeFam]

theorem ev_heckeNewtonDefectPoly (v w : Place p) (k : ℕ) : ev σ (heckeNewtonDefectPoly n v w k) = (Th.hecke σ.Γ.x (F.prime w)).coeff 1 +
    newton (n + 2) (Th.hecke σ.Γ.x (F.prime v)).coeff k := by
  simp only [ev, Site.val, heckeFam, heckeNewtonDefectPoly, map_add, map_newton', MvPolynomial.eval₂Hom_X']
  rfl

theorem ev_heckeLocalDefectPoly (v w : Place p) (g : 𝔾 p) : ev σ (heckeLocalDefectPoly n v g w) = (Th.hecke σ.Γ.x (F.prime w)).coeff 1 -
    (S.locPoly σ.Γ.x v g).coeff 1 := by
  simp [ev, Site.val, heckeFam, heckeLocalDefectPoly, Theory.heckeVariableValue]

abbrev frm (m : ℕ) (h : Poly p n) : σ.Γ.C :=
  σ.form m (fun _ : Unit => (1 : Coef p n)) (fun _ : Unit => heckeFam F Th h)

theorem frm_eq (m : ℕ) (h : Poly p n) : frm σ m h = σ.Γ.lead m (ev σ h) := by simp [frm, Site.form]

theorem coef_in (F'' : Fld E) : (1 : Coef p n).IsSupportedOnFieldGroup F'' := fun a ha => by simp at ha

theorem weight_hyp (ξ : Derivation ℤ σ.𝒜.A σ.𝒜.A) :
    ξ (Coef.ev σ.𝒜.P (1 : Coef p n)) - 0 * Coef.ev σ.𝒜.P (1 : Coef p n) ∈ σ.ideal 0 := by simp

variable (H : Hyp Th n)
include H

theorem frm_add {m : ℕ} {h h' : Poly p n} (a : σ.t ^ m ∣ ev σ h) (a' : σ.t ^ m ∣ ev σ h') :
    frm σ m (h + h') = frm σ m h + frm σ m h' := by
  obtain ⟨f, ef⟩ := a
  obtain ⟨f', ef'⟩ := a'
  rw [frm_eq, frm_eq, frm_eq, ev_add, ef, ef', ← mul_add, σ.lead_eq H, σ.lead_eq H, σ.lead_eq H, map_add, add_mul]

theorem frm_self {m : ℕ} (v : Place p) : frm σ m (heckePrimeDifferencePoly n v v) = 0 := by
  rw [frm_eq, show ev σ (heckePrimeDifferencePoly n v v) = σ.t ^ m * 0 by simp [ev, Site.val, heckeFam, heckePrimeDifferencePoly], σ.lead_eq H, map_zero, zero_mul]

theorem pow_dvd_of_frm {m : ℕ} {h : Poly p n} (a : σ.t ^ m ∣ ev σ h) (z : frm σ m h = 0) : σ.t ^ (m + 1) ∣ ev σ h := by
  obtain ⟨f, ef⟩ := a
  rw [frm_eq, ef, σ.lead_eq H] at z
  obtain ⟨f', rfl⟩ := (σ.j_eq_zero H).1 ((IsUnit.mul_left_eq_zero ((σ.Γ.isUnit).pow m)).1 z)
  exact ⟨f', by rw [ef, pow_succ, mul_assoc]⟩

end

section sym
variable {σ : Site Th n A S} {e c : ℕ} {r r' : σ.Γ.C} {s s' : σ.𝒜.A}

theorem sym_add (h : σ.IsSym e c r s) (h' : σ.IsSym e c r' s') : σ.IsSym e c (r + r') (s + s') := by
  unfold Site.IsSym at h h' ⊢
  rw [map_add, show r + r' - (p : σ.Γ.C) ^ e * (σ.Γ.c s + σ.Γ.c s') =
    (r - (p : σ.Γ.C) ^ e * σ.Γ.c s) + (r' - (p : σ.Γ.C) ^ e * σ.Γ.c s') by ring]
  exact dvd_add h h'

theorem sym_zero (h : (p : σ.Γ.C) ^ e * c ∣ r) : σ.IsSym e c r 0 := by
  unfold Site.IsSym; rwa [map_zero, mul_zero, sub_zero]

theorem dvd_of_sym (h : σ.IsSym e c r s) (hs : s ∈ σ.ideal c) : (p : σ.Γ.C) ^ e * c ∣ r := by
  unfold Site.IsSym at h
  simpa using dvd_add h (mul_dvd_mul_left ((p : σ.Γ.C) ^ e) ((σ.dvd_c_iff c).2 hs))

theorem mem_of_sym (h : σ.IsSym e c r s) (d : (p : σ.Γ.C) ^ e * c ∣ r) : s ∈ σ.ideal c := by
  simpa using (Site.IsSym.iff σ h).1 (sym_zero d)

end sym

theorem symbol_vanish (H : Hyp Th n) (σ : Site Th n A S) {c m e : ℕ} (hc : c = p ∨ c = 0) (hm : (m : σ.𝒜.A) ∉ σ.ideal c)
    {P : Place p → Prop} (K : Killer σ c P) {h : Poly p n} {s : σ.𝒜.A} (hs : σ.IsSym e c (frm σ m h) s)
    (kill : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra O R] (y : σ.𝒜.A →ₐ[O] R), σ.IsPoint c y →
      ∀ d ∈ Der y.toRingHom ∅, (∀ v, P v → IsMarked (σ.𝒜.P.map y) (σ.𝒜.P.map d) (some v)) → d s = 0) :
    s ∈ σ.ideal c := by
  obtain ⟨Z, hZ, hthin⟩ := σ.exists_thin
  have hξ : K.ξ s ∈ σ.ideal c := hthin c hc _ fun ω k hω => by
    set J := σ.ideal c ⊔ σ.𝒜.P.thinIdeal ω ⊔ maximalIdeal σ.𝒜.A ^ k with hJ
    rcases eq_or_ne J ⊤ with e0 | e0
    · rw [e0]; trivial
    have : Nontrivial (σ.𝒜.A ⧸ J) := Ideal.Quotient.nontrivial_iff.2 e0
    have : IsLocalRing (σ.𝒜.A ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have : IsArtinianRing (σ.𝒜.A ⧸ J) := by
      have : IsArtinianRing (σ.𝒜.A ⧸ maximalIdeal σ.𝒜.A ^ k) := isArtinianRing_iff_krullDimLE_zero.2
        (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2 fun J ⟨⟨pr, le⟩, _⟩ =>
          (maximalIdeal.isMaximal _).eq_of_le pr.ne_top (pr.le_of_pow_le le) ▸ inferInstance)
      exact (Ideal.Quotient.factor_surjective (show maximalIdeal σ.𝒜.A ^ k ≤ J from le_sup_right)).isArtinianRing
    have hcJ : σ.ideal c ≤ J := le_sup_left.trans le_sup_left
    let y : σ.𝒜.A →ₐ[O] σ.𝒜.A ⧸ J := Ideal.Quotient.mkₐ O J
    have hy : σ.IsPoint c y := {
      isLocalHom := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      c := by
        rw [← map_natCast (Ideal.Quotient.mk J) c]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hcJ (Ideal.subset_span (.inl rfl)))
      t := Ideal.Quotient.eq_zero_iff_mem.2 (hcJ (t_mem σ c)) }
    have hd : (fun a => Ideal.Quotient.mk J (K.ξ a)) ∈ Der y.toRingHom ∅ :=
      ⟨fun a b => by simp, fun a b => by simp [y], fun a ha => ha.elim⟩
    refine Ideal.Quotient.eq_zero_iff_mem.1 (kill y hy _ hd fun v hv => ?_)
    constructor
    · funext j
      show Ideal.Quotient.mk J (K.ξ (σ.𝒜.P.t j)) = 0
      rw [K.sym.t, Ideal.Quotient.eq_zero_iff_mem]
      split_ifs with e
      · exact hcJ (e ▸ Ideal.mul_mem_left _ _ (t_mem σ c))
      · exact zero_mem _
    · intro u hu
      obtain ⟨hcl, hσ⟩ := hω u hu
      have hy1 : ∀ i l, ((σ.𝒜.P.x (ω u)).y - 1) i l ∈ J := fun i l => le_sup_left (b := maximalIdeal σ.𝒜.A ^ k)
        (le_sup_right (a := σ.ideal c) (le_iSup₂ (f := fun u (_ : Wild u) => σ.𝒜.P.trivialityIdeal (ω u)) u hu (Ideal.subset_span ⟨i, l, rfl⟩)))
      refine ⟨ω u, (Subgroup.closure_le _).2 (fun g hg => (hZ u).2 g hg) hcl, hσ, ?_, ?_⟩
      · ext i l
        have := Ideal.Quotient.eq_zero_iff_mem.2 (hy1 i l)
        rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
        show Ideal.Quotient.mk J ((σ.𝒜.P.x (ω u)).y i l) = _
        rw [this]
        by_cases hil : i = l <;> simp [Matrix.one_apply, hil]
      · ext i l
        exact Ideal.Quotient.eq_zero_iff_mem.2 (K.thin J hcJ _ hy1 i l)
    · intro u hu
      obtain rfl : v = u := by simpa using hu
      refine ⟨funext fun i => ?_, fun g hg => ?_⟩
      · exact Ideal.Quotient.eq_zero_iff_mem.2 (by rw [K.sym.η]; exact zero_mem _)
      · ext i l
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hcJ (K.marked v hv g hg i l))
    · intro u hu hw
      obtain rfl : v = u := by simpa using hu
      obtain ⟨e1, e2⟩ := K.flag v hv hw
      exact ⟨e1, Matrix.ext fun i l => Ideal.Quotient.eq_zero_iff_mem.2 (hcJ (e2 i l))⟩
  have hw := Site.IsSym.weight H σ hs (w := 0) K.sym fun _ => weight_hyp σ K.ξ
  have h2 : (m : σ.𝒜.A) * K.β * s ∈ σ.ideal c := by
    have := sub_mem hξ hw
    simpa using this
  exact ((σ.isPrime hc).mem_or_mem h2).resolve_left fun h3 => ((σ.isPrime hc).mem_or_mem h3).elim hm K.notMem

theorem effacement_single_error (H : Hyp Th n) (σ : Site Th n A S) {c : ℕ} (hc : Mode Th n c) {R : Type} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [Algebra O R] {y : σ.𝒜.A →ₐ[O] R} (hy : σ.IsPoint c y) {d : σ.𝒜.A → R} (hd : d ∈ Der y.toRingHom ∅)
    {V : Option (Place p)} (hV : IsMarked (σ.𝒜.P.map y) (σ.𝒜.P.map d) V) (B : F.Lev) :
    ∃ (F' : Fld E) (T : F.Lev), F' ≤ F ∧ S ≤ T ∧ (∀ w ∈ T, w ∈ B → w ∈ S) ∧ (∀ v ∈ V, v.Split F.G F'.G) ∧
      pKer T ≤ F'.G ∧ (∀ {w : Place p} {g : 𝔾 p}, FrobIs T w g → g ∈ F'.G → w.Split F.G F'.G) ∧
      ∀ (h : Poly p n) (m e : ℕ), (∀ x ∈ h.vars, x.Ok S ∧ x.Ok T ∧ x.place.Split F.G F'.G) →
        (∀ (K : Fld E) (U : K.Lev) (τ : Site Th n A U), F' ≤ K → K ≤ F → (∀ {w : Place p} {g : 𝔾 p}, FrobIs T w g →
            g ∈ F'.G → FrobIs U w g) → S.set ⊆ U.set →
          τ.Ord m (heckeFam K Th h) ∧ (p : τ.Γ.C) ^ e ∣ frm τ m h) →
        ∀ s, σ.IsSym e c (frm σ m h) s → d s = 0 := by
  obtain ⟨F', T, hL, hST, hav, hur, hsees, hkill⟩ := Site.efface H σ hc hy hd hV B
  refine ⟨F', T, hL.le, hST, hav, fun v hv => hsees.split v hv,
    (Layer.pKer_eq (T := T) hL hur).ge.trans pKer_le, fun hw hg => (hw.layer hL hur hg (S' := T.above hL.le) subset_rfl).1, fun h m e hv hall s hs => ?_⟩
  refine hkill (fun _ : Unit => (1 : Coef p n)) (fun _ => h) m e (fun _ => coef_in F') (fun _ => hv) ?_ s hs
  intro K U τ hSK hK hSU hUT
  have huK : UnramOutside F.G K.G T.set := fun w hw g hg => hK (hur w hw hg)
  obtain ⟨o, d⟩ := hall K U τ hK hSK.le (fun hw hg => (hw.layer hSK huK (hK hg) hUT).2) hSU
  exact ⟨fun _ => o, d⟩

end ArtinAllFieldsProofs.CyclicColumnMatrices
