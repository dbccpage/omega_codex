import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symbol
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Effacement
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Level
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.FrobeniusOrder
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.SingleEffacement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicColumnMatrices
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble IsLocalRing ArtinAllFields.EisensteinContinuation₃

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S : F.Lev}

structure Below (Th : Theory E O) (n m e : ℕ) : Prop where
  pow : ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S) (v w : Place p) (g : 𝔾 p) (k : ℕ),
    FrobIs S v g → FrobIs S w (g ^ k) → σ.t ^ m ∣ ev σ (heckeNewtonDefectPoly n v w k) ∧ (p : σ.Γ.C) ^ e ∣ frm σ m (heckeNewtonDefectPoly n v w k)
  loc : ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S) (v w : Place p) (g : 𝔾 p),
    v ∈ S → g ∈ v.D → FrobIs S w g → σ.t ^ m ∣ ev σ (heckeLocalDefectPoly n v g w) ∧ (p : σ.Γ.C) ^ e ∣ frm σ m (heckeLocalDefectPoly n v g w)

theorem Below.diff (h : Below Th n m e) (σ : Site Th n A S) {v w : Place p} {g : 𝔾 p} (hv : FrobIs S v g)
    (hw : FrobIs S w g) : σ.t ^ m ∣ ev σ (heckePrimeDifferencePoly n v w) ∧ (p : σ.Γ.C) ^ e ∣ frm σ m (heckePrimeDifferencePoly n v w) := by
  rw [← heckeNewtonDefectPoly_one]; exact h.pow σ v w g 1 hv (by rwa [pow_one])

theorem ok_hecke_of_notMem {T : F.Lev} {w : Place p} (h : w ∉ T) (i : ℕ) : (HVar.hecke w i : HVar p (n + 2)).Ok T := h

theorem ok_of_mem_vars_polE {T T' : F.Lev} {v w : Place p} {k : ℕ} (hv : v ∉ T ∧ v ∉ T') (hw : w ∉ T ∧ w ∉ T') :
    ∀ x ∈ (heckeNewtonDefectPoly n v w k).vars, HVar.Ok T x ∧ HVar.Ok T' x := fun x hx => by
  obtain ⟨i, rfl | rfl⟩ := vars_heckeNewtonDefectPoly hx
  · exact hv
  · exact hw

theorem avoid_set (B : F.Lev) : {w : Place p | w ∉ B} ∈ BaseChange₃.fresh F :=
  Filter.mem_of_superset (BaseChange₃.fresh_avoid (X := B.set) B.isLevel.1.finite) fun w hw => by simpa using hw 1

theorem sym_level (H : Hyp Th n) (hc : Mode Th n c) (σ : Site Th n A S) (B : F.Lev) :
    ∃ T : F.Lev, S ≤ T ∧ (∀ w ∈ T, w ∈ B → w ∈ S) ∧ ∀ (h : Poly p n) (m e : ℕ), (∀ x ∈ h.vars, x.Ok S ∧ x.Ok T) →
      (∀ T' (τ : Site Th n A T'), S ≤ T' → T' ≤ T → τ.t ^ m ∣ ev τ h) → (p : σ.Γ.C) ^ e ∣ frm σ m h →
      ∃ s, σ.IsSym e c (frm σ m h) s := by
  obtain ⟨T, le, hnew, hT⟩ := Site.exists_isSym_form H σ _ (avoid_set B)
  refine ⟨T, le, fun w hw hB => by_contra fun h => hnew w hw h hB, fun h m e hv ho hd => ?_⟩
  obtain ⟨s, hs, -⟩ := hT hc (fun _ : Unit => (1 : Coef p n)) (fun _ => heckeFam F Th h) m e
    (fun _ => heckeFamily_isAdmissibleFamily H hv) (fun T' τ a b _ => ho T' τ a b) hd
  exact ⟨s, hs⟩

section sym
variable {σ : Site Th n A S} {r r' : σ.Γ.C} {s s' : σ.𝒜.A}

theorem sym_sub (h : σ.IsSym e c (r + r') s) (h' : σ.IsSym e c r s') : σ.IsSym e c r' (s - s') := by
  unfold Site.IsSym at h h' ⊢
  rw [map_sub, show r' - (p : σ.Γ.C) ^ e * (σ.Γ.c s - σ.Γ.c s') =
    (r + r' - (p : σ.Γ.C) ^ e * σ.Γ.c s) - (r - (p : σ.Γ.C) ^ e * σ.Γ.c s') by ring]
  exact dvd_sub h h'

end sym

theorem der_ideal {R : Type} [CommRing R] [Algebra O R] (σ : Site Th n A S) {y : σ.𝒜.A →ₐ[O] R} (hy : σ.IsPoint c y)
    {d : σ.𝒜.A → R} (hd : d ∈ Der y.toRingHom ∅) {V : Option (Place p)}
    (hV : IsMarked (σ.𝒜.P.map y) (σ.𝒜.P.map d) V) {s : σ.𝒜.A} (hs : s ∈ σ.ideal c) : d s = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hs
  have hadd : ∀ a b, d (a + b) = d a + d b := hd.1
  have hmul := hd.2.1
  have h0 : d 0 = 0 := by simpa using hadd 0 0
  have h1 : d 1 = 0 := by simpa using hmul 1 1
  have hn : ∀ j : ℕ, d (j : σ.𝒜.A) = 0 := fun j => by induction j <;> simp [*, Nat.cast_succ]
  have ht : d (σ.𝒜.P.t (Fin.last n)) = 0 := congrFun hV.t (Fin.last n)
  rw [hadd, hmul, hmul, hn, ht]
  simp [hy.c, hy.t]

variable (H : Hyp Th n) (hc : Mode Th n c) (hcc : c = p ∨ c = 0) (hB : Below Th n m e) (hm : 0 < m)
  (hmI : ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S), (m : σ.𝒜.A) ∉ σ.ideal c)
include H hc hcc hB hmI

omit hc hcc hmI in
theorem frm_heckePrimeDifferencePoly_add (σ : Site Th n A S) {g g' : 𝔾 p} {w₀ u x : Place p} (h₀ : FrobIs S w₀ g) (hx : FrobIs S x g)
    (hu : FrobIs S u g) : frm σ m (heckePrimeDifferencePoly n w₀ u) = frm σ m (heckePrimeDifferencePoly n w₀ x) + frm σ m (heckePrimeDifferencePoly n x u) := by
  rw [heckePrimeDifferencePoly_change w₀ u x]
  exact frm_add σ H (hB.diff σ h₀ hx).1 (hB.diff σ hx hu).1

theorem diff_inf (σ : Site Th n A S) {w₀ w : Place p} {g : 𝔾 p} (h₀ : FrobIs S w₀ g) (hw : FrobIs S w g)
    (hinf : ¬ IsOfFinOrder (S.toCl ⟨g, h₀.mem⟩)) : (p : σ.Γ.C) ^ e * c ∣ frm σ m (heckePrimeDifferencePoly n w₀ w) := by
  have hex : ∀ u, FrobIs S u g → ∃ s, σ.IsSym e c (frm σ m (heckePrimeDifferencePoly n w₀ u)) s := by
    let f : Place p → Prop := fun u => FrobIs S u g → ∃ s, σ.IsSym e c (frm σ m (heckePrimeDifferencePoly n w₀ u)) s
    have st : ∀ x, FrobIs S x g → IsEventuallyConstantNear S f x := fun x hx B hxB => by
      obtain ⟨T, le, hav, hT⟩ := sym_level H hc σ B
      refine ⟨T, hav, fun u g' hxT huT => ?_⟩
      have hu : FrobIs S u g := same_frob (huT.anti le) (hxT.anti le) hx
      obtain ⟨s, hs⟩ := hT (heckePrimeDifferencePoly n x u) m e
        (fun y hy => ok_of_mem_vars_polE ⟨hx.1, hxT.1⟩ ⟨hu.1, huT.1⟩ y (by rwa [← heckeNewtonDefectPoly_one] at hy))
        (fun T' τ _ b => (hB.diff τ (hxT.anti b) (huT.anti b)).1) (hB.diff σ hx hu).2
      have e1 := frm_heckePrimeDifferencePoly_add H hB (g' := g) σ h₀ hx hu
      refine propext ⟨fun a _ => ?_, fun a _ => ?_⟩
      · obtain ⟨t, ht⟩ := a hu
        refine ⟨t - s, sym_sub (r := frm σ m (heckePrimeDifferencePoly n x u)) ?_ hs⟩
        rwa [add_comm, ← e1]
      · obtain ⟨t, ht⟩ := a hx
        exact ⟨t + s, by rw [e1]; exact sym_add ht hs⟩
    have f0 : f w₀ := fun _ => ⟨0, by rw [frm_self σ H]; exact sym_zero (dvd_zero _)⟩
    intro u hu
    have f1 : f u := by
      rw [← IsEventuallyConstantNear.eq (st w₀ h₀) (st u hu) h₀ hu]; exact f0
    exact f1 hu
  obtain ⟨K⟩ := exists_killer_unr σ hcc (g := ⟨g, h₀.mem⟩) hinf
  obtain ⟨s, hs⟩ := hex w hw
  refine dvd_of_sym hs (symbol_vanish H σ hcc (hmI σ) K hs fun {R} _ _ _ _ y hy d hd hV => ?_)
  let f : Place p → Prop := fun u => FrobIs S u g → ∀ t, σ.IsSym e c (frm σ m (heckePrimeDifferencePoly n w₀ u)) t → d t = 0
  have st : ∀ x, FrobIs S x g → IsEventuallyConstantNear S f x := fun x hx B hxB => by
    obtain ⟨F', T, le', le, hav, hsplit, hk, hlay, hkill⟩ := effacement_single_error H σ hc hy hd (hV x hx) B
    refine ⟨T, hav, fun u g' hxT huT => ?_⟩
    have hu : FrobIs S u g := same_frob (huT.anti le) (hxT.anti le) hx
    have hg' : g' ∈ F'.G := frobIs_mem hxT (hsplit x rfl) hk
    have key : ∀ t, σ.IsSym e c (frm σ m (heckePrimeDifferencePoly n x u)) t → d t = 0 := hkill (heckePrimeDifferencePoly n x u) m e
      (fun y hy => by
        obtain ⟨i, rfl | rfl⟩ := vars_heckePrimeDifferencePoly hy
        · exact ⟨hx.1, hxT.1, hsplit x rfl⟩
        · exact ⟨hu.1, huT.1, hlay huT hg'⟩)
      (fun K U τ _ _ hF _ => hB.diff τ (hF hxT hg') (hF huT hg'))
    have e1 := frm_heckePrimeDifferencePoly_add H hB (g' := g) σ h₀ hx hu
    have hadd : ∀ a b, d (a + b) = d a + d b := hd.1
    refine propext ⟨fun a _ t ht => ?_, fun a _ t ht => ?_⟩
    · obtain ⟨t', ht'⟩ := hex u hu
      have k1 := key (t' - t) (sym_sub (by rwa [← e1]) ht)
      have k2 := hadd (t' - t) t
      rw [sub_add_cancel, k1, zero_add, a hu t' ht'] at k2
      exact k2.symm
    · obtain ⟨t', ht'⟩ := hex x hx
      have k1 := key (t - t') (sym_sub (by rwa [← e1]) ht')
      have k2 := hadd (t - t') t'
      rwa [sub_add_cancel, k1, zero_add, a hx t' ht'] at k2
  have f0 : f w₀ := fun _ t ht => by
    rw [frm_self σ H] at ht
    exact der_ideal σ hy hd (hV w₀ h₀) (mem_of_sym ht (dvd_zero _))
  have f1 : f w := by
    rw [← IsEventuallyConstantNear.eq (st w₀ h₀) (st w hw) h₀ hw]; exact f0
  exact f1 hw s hs

omit hmI in
theorem lower_zero {T : F.Lev} (hd : Dom n A S T) (σ : Site Th n A S) (τ : Site Th n A T) {h : Poly p n}
    (hv : ∀ x ∈ h.vars, x.Ok S ∧ x.Ok T) (ho : τ.t ^ m ∣ ev τ h) (z : (p : τ.Γ.C) ^ e * c ∣ frm τ m h) :
    (p : σ.Γ.C) ^ e * c ∣ frm σ m h := by
  obtain ⟨π, -, -, -, hπ⟩ := hd.exists_lower H σ τ
  have := hπ hc (fun _ : Unit => (1 : Coef p n)) (fun _ => heckeFam F Th h) m e (fun _ => heckeFamily_isAdmissibleFamily H hv)
    (fun _ => ho) 0 (sym_zero z)
  rw [map_zero] at this
  exact dvd_of_sym this (zero_mem _)

omit hc hcc hB hmI in
theorem raise_site (σ : Site Th n A S) (B : F.Lev) : ∃ T : F.Lev, S ≤ T ∧ Dom n A S T ∧ Nonempty (Site Th n A T) ∧
    (∀ w ∈ T, w ∈ B → w ∈ S) ∧ ∀ w ∈ B, ∀ g : 𝔾 p, ∀ hw : FrobIs T w g, ¬ IsOfFinOrder (T.toCl ⟨g, hw.mem⟩) := by
  classical
  have hr := σ.Γ.ready
  let Q := {w : Place p | ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g)} ∩ {w | w ∉ B} ∩ {w | w.IsDeep F.G}
  have hQ : Q ∈ BaseChange₃.fresh F := Filter.inter_mem (Filter.inter_mem (fresh_infOrder hr.large.toFull) (avoid_set B))
    (Filter.Eventually.mono BaseChange₃.fresh_deep fun _ h => h.1)
  obtain ⟨T₁, l₁, n₁, i₁⟩ := exists_larger_level_frobenius_infOrder S B Q hQ
  have d₁ : T₁.IsDeep := fun w hw => if h : w ∈ S then hr.deep w h else .inr (n₁ w hw h).2
  obtain ⟨T, l₂, n₂, r₂⟩ := exists_larger_level_ready_std hr.base d₁ Q hQ
  have hnew : ∀ w ∈ T, w ∉ S → w ∈ Q := fun w hw h => if h' : w ∈ T₁ then n₁ w h' h else n₂ w hw h'
  refine ⟨T, l₁.trans l₂, Dom.of_infOrder hr (l₁.trans l₂) (fun w hw h => (hnew w hw h).1.1), Site.nonempty H r₂,
    fun w hw hwB => by_contra fun h => (hnew w hw h).1.2 hwB, fun w hwB g hw => ?_⟩
  obtain ⟨g₀, hg₀, hi⟩ := i₁ w hwB fun h => hw.1 ((l₁.trans l₂) h)
  exact not_finite_frob hw ⟨g₀, hg₀, not_finite_up l₂ hi⟩

theorem diff_dvd (σ : Site Th n A S) {w₀ w : Place p} {g : 𝔾 p} (h₀ : FrobIs S w₀ g) (hw : FrobIs S w g) :
    (p : σ.Γ.C) ^ e * c ∣ frm σ m (heckePrimeDifferencePoly n w₀ w) := by
  let f : Place p → Prop := fun u => FrobIs S u g → (p : σ.Γ.C) ^ e * c ∣ frm σ m (heckePrimeDifferencePoly n w₀ u)
  have st : ∀ x, FrobIs S x g → IsEventuallyConstantNear S f x := fun x hx B hxB => by
    obtain ⟨T, le, hd, ⟨τ⟩, hav, hinf⟩ := raise_site H σ B
    refine ⟨T, hav, fun u g' hxT huT => ?_⟩
    have hu : FrobIs S u g := same_frob (huT.anti le) (hxT.anti le) hx
    have z := lower_zero H hc hcc hB hd σ τ
      (fun y hy => ok_of_mem_vars_polE ⟨hx.1, hxT.1⟩ ⟨hu.1, huT.1⟩ y (by rwa [← heckeNewtonDefectPoly_one] at hy))
      (hB.diff τ hxT huT).1 (diff_inf H hc hcc hB hmI τ hxT huT (hinf x hxB g' hxT))
    have e1 := frm_heckePrimeDifferencePoly_add H hB (g' := g) σ h₀ hx hu
    exact propext ⟨fun a _ => (dvd_add_left z).1 (e1 ▸ a hu), fun a _ => e1 ▸ dvd_add (a hx) z⟩
  have f0 : f w₀ := fun _ => by rw [frm_self σ H]; exact dvd_zero _
  have f1 : f w := by
    rw [← IsEventuallyConstantNear.eq (st w₀ h₀) (st w hw) h₀ hw]; exact f0
  exact f1 hw

theorem change_pow (σ : Site Th n A S) {v w w' : Place p} {g : 𝔾 p} {k : ℕ} (hv : FrobIs S v g)
    (hw : FrobIs S w (g ^ k)) (hw' : FrobIs S w' (g ^ k)) :
    (p : σ.Γ.C) ^ e * c ∣ frm σ m (heckeNewtonDefectPoly n v w k) - frm σ m (heckeNewtonDefectPoly n v w' k) := by
  rw [heckeNewtonDefectPoly_change v w w' k, frm_add σ H (hB.pow σ v w' g k hv hw').1 (hB.diff σ hw' hw).1, add_sub_cancel_left]
  exact diff_dvd H hc hcc hB hmI σ hw' hw

theorem pow_inf (σ : Site Th n A S) {v w : Place p} {g : 𝔾 p} {k : ℕ} (hv : FrobIs S v g) (hw : FrobIs S w (g ^ k))
    (hinf : ¬ IsOfFinOrder (S.toCl ⟨g, hv.mem⟩)) : (p : σ.Γ.C) ^ e * c ∣ frm σ m (heckeNewtonDefectPoly n v w k) := by
  have transfer : ∀ {w' s}, FrobIs S w' (g ^ k) → σ.IsSym e c (frm σ m (heckeNewtonDefectPoly n v w' k)) s →
      σ.IsSym e c (frm σ m (heckeNewtonDefectPoly n v w k)) s := fun {w' s} hw' hs => by
    unfold Site.IsSym at hs ⊢
    have := dvd_add hs (change_pow H hc hcc hB hmI σ hv hw hw')
    convert this using 1
    ring
  obtain ⟨T, le, hav, hT⟩ := sym_level H hc σ (S.add v)
  obtain ⟨φ, -, hφ⟩ := exists_frob (S := T) fun h => hv.1 (hav v h (mem_add_v S v))
  obtain ⟨w₁, -, hw₁⟩ := exists_frobIs T (pow_mem hφ.mem k)
  have hw₁S : FrobIs S w₁ (g ^ k) := frob_pow hv (hφ.anti le) (hw₁.anti le)
  obtain ⟨s, hs⟩ := hT (heckeNewtonDefectPoly n v w₁ k) m e (ok_of_mem_vars_polE ⟨hv.1, hφ.1⟩ ⟨hw₁S.1, hw₁.1⟩)
    (fun T' τ _ b => (hB.pow τ v w₁ φ k (hφ.anti b) (hw₁.anti b)).1) (hB.pow σ v w₁ g k hv hw₁S).2
  replace hs := transfer hw₁S hs
  obtain ⟨K⟩ := exists_killer_unr σ hcc (g := ⟨g, hv.mem⟩) hinf
  refine dvd_of_sym hs (symbol_vanish H σ hcc (hmI σ) K hs fun {R} _ _ _ _ y hy d hd hV => ?_)
  obtain ⟨F', T, le', le, hav, hsplit, hk, hlay, hkill⟩ := effacement_single_error H σ hc hy hd (hV v hv) (S.add v)
  obtain ⟨φ, -, hφ⟩ := exists_frob (S := T) fun h => hv.1 (hav v h (mem_add_v S v))
  obtain ⟨w₂, -, hw₂⟩ := exists_frobIs T (pow_mem hφ.mem k)
  have hw₂S : FrobIs S w₂ (g ^ k) := frob_pow hv (hφ.anti le) (hw₂.anti le)
  have hφ' : φ ∈ F'.G := frobIs_mem hφ (hsplit v rfl) hk
  refine hkill (heckeNewtonDefectPoly n v w₂ k) m e (fun y hy => ?_) (fun K U τ _ _ hF _ => hB.pow τ v w₂ φ k (hF hφ hφ') (hF hw₂ (pow_mem hφ' k))) s ?_
  · obtain ⟨i, rfl | rfl⟩ := vars_heckeNewtonDefectPoly hy
    · exact ⟨hv.1, hφ.1, hsplit v rfl⟩
    · exact ⟨hw₂S.1, hw₂.1, hlay hw₂ (pow_mem hφ' k)⟩
  · unfold Site.IsSym at hs ⊢
    have := dvd_sub hs (change_pow H hc hcc hB hmI σ hv hw hw₂S)
    convert this using 1
    ring

theorem pow_dvd (σ : Site Th n A S) {v w : Place p} {g : 𝔾 p} {k : ℕ} (hv : FrobIs S v g) (hw : FrobIs S w (g ^ k)) :
    (p : σ.Γ.C) ^ e * c ∣ frm σ m (heckeNewtonDefectPoly n v w k) := by
  obtain ⟨T, le, hd, ⟨τ⟩, hav, hinf⟩ := raise_site H σ (S.add v)
  obtain ⟨φ, -, hφ⟩ := exists_frob (S := T) fun h => hv.1 (hav v h (mem_add_v S v))
  obtain ⟨w₂, -, hw₂⟩ := exists_frobIs T (pow_mem hφ.mem k)
  have hw₂S : FrobIs S w₂ (g ^ k) := frob_pow hv (hφ.anti le) (hw₂.anti le)
  have z := lower_zero H hc hcc hB hd σ τ (ok_of_mem_vars_polE ⟨hv.1, hφ.1⟩ ⟨hw₂S.1, hw₂.1⟩) (hB.pow τ v w₂ φ k hφ hw₂).1
    (pow_inf H hc hcc hB hmI τ hφ hw₂ (hinf v (mem_add_v S v) φ hφ))
  simpa using dvd_add (change_pow H hc hcc hB hmI σ hv hw hw₂S) z

theorem loc_place (σ : Site Th n A S) {v w : Place p} {g : 𝔾 p} (hv : v ∈ S) (hg : g ∈ v.D) (hw : FrobIs S w g)
    (hplace : v = (F.prime v).place) : (p : σ.Γ.C) ^ e * c ∣ frm σ m (heckeLocalDefectPoly n v g w) := by
  have hgF : g ∈ F.G := hw.mem
  have transfer : ∀ {w' s}, FrobIs S w' g → σ.IsSym e c (frm σ m (heckeLocalDefectPoly n v g w')) s →
      σ.IsSym e c (frm σ m (heckeLocalDefectPoly n v g w)) s := fun {w' s} hw' hs => by
    unfold Site.IsSym at hs ⊢
    rw [heckeLocalDefectPoly_change v g w w', frm_add σ H (hB.loc σ v w' g hv hg hw').1 (hB.diff σ hw' hw).1]
    have := dvd_add hs (diff_dvd H hc hcc hB hmI σ hw' hw)
    convert this using 1
    ring
  have back : ∀ {w' s}, FrobIs S w' g → σ.IsSym e c (frm σ m (heckeLocalDefectPoly n v g w)) s →
      σ.IsSym e c (frm σ m (heckeLocalDefectPoly n v g w')) s := fun {w' s} hw' hs => by
    unfold Site.IsSym at hs ⊢
    rw [heckeLocalDefectPoly_change v g w w', frm_add σ H (hB.loc σ v w' g hv hg hw').1 (hB.diff σ hw' hw).1] at hs
    have := dvd_sub hs (diff_dvd H hc hcc hB hmI σ hw' hw)
    convert this using 1
    ring
  obtain ⟨T, le, -, hT⟩ := sym_level H hc σ S
  obtain ⟨w₁, -, hw₁⟩ := exists_frobIs T hgF
  obtain ⟨s, hs⟩ := hT (heckeLocalDefectPoly n v g w₁) m e
    (fun y hy => by
      rcases vars_heckeLocalDefectPoly hy with rfl | rfl
      · exact ⟨⟨hv, hg, hgF⟩, le hv, hg, hgF⟩
      · exact ⟨(hw₁.anti le).1, hw₁.1⟩)
    (fun T' τ a b => (hB.loc τ v w₁ g (a hv) hg (hw₁.anti b)).1) (hB.loc σ v w₁ g hv hg (hw₁.anti le)).2
  replace hs := transfer (hw₁.anti le) hs
  have ⟨K⟩ : Nonempty (Killer σ c fun u => u = v) := by
    by_cases hp : v ∈ pPlaces p
    · rw [hplace]
      exact exists_killer_wild σ hcc (show Wild (F.prime v) by unfold Wild; rwa [← hplace])
    · exact exists_killer_tame σ hcc hv hp
  refine dvd_of_sym hs (symbol_vanish H σ hcc (hmI σ) K hs fun {R} _ _ _ _ y hy d hd hV => ?_)
  obtain ⟨F', T, le', le, hav, hsplit, hk, hlay, hkill⟩ := effacement_single_error H σ hc hy hd (hV v rfl) S
  obtain ⟨w₂, -, hw₂⟩ := exists_frobIs T hgF
  have hg' : g ∈ F'.G := hsplit v rfl ⟨hg, hgF⟩
  refine hkill (heckeLocalDefectPoly n v g w₂) m e (fun y hy => ?_) (fun K U τ _ _ hF hSU => hB.loc τ v w₂ g (hSU hv) hg (hF hw₂ hg'))
    s (back (hw₂.anti le) hs)
  rcases vars_heckeLocalDefectPoly hy with rfl | rfl
  · exact ⟨⟨hv, hg, hgF⟩, ⟨le hv, hg, hgF⟩, hsplit v rfl⟩
  · exact ⟨(hw₂.anti le).1, hw₂.1, hlay hw₂ hg'⟩

theorem loc_dvd (σ : Site Th n A S) {v w : Place p} {g : 𝔾 p} (hv : v ∈ S) (hg : g ∈ v.D) (hw : FrobIs S w g) :
    (p : σ.Γ.C) ^ e * c ∣ frm σ m (heckeLocalDefectPoly n v g w) := by
  have hm' := F.mover_mem v
  have := loc_place H hc hcc hB hmI σ (v := F.mover v • v) (w := F.mover v • w) ((S.smul_mem_iff hm').2 hv)
    (Place.conj_mem_D_smul.2 hg) (hw.smul hm') (by rw [F.prime_smul hm', F.mover_smul])
  have e1 : ev σ (heckeLocalDefectPoly n (F.mover v • v) (F.mover v * g * (F.mover v)⁻¹) (F.mover v • w)) = ev σ (heckeLocalDefectPoly n v g w) := by
    rw [ev_heckeLocalDefectPoly, ev_heckeLocalDefectPoly, F.prime_smul hm', Fld.Lev.locPoly, Fld.Lev.locPoly, S.loc_smul hm']
  rwa [frm_eq, e1, ← frm_eq] at this

end ArtinAllFieldsProofs.CyclicColumnMatrices
