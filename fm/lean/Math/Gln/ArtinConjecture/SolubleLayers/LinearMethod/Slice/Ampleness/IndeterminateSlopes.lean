import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.Representations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ArcPolynomials
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {P : AnticyclotomicAxisPoint M κ}
  {y : Gen X}

abbrev red (y : Gen X) : Pt X y.V.κ := y.x.map y.V.red

theorem Sound.map {x : Pt X O} (h : Sound x) {j : O →+* O'} (inj : Injective j) : Sound (x.map j) := by
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨g, H, a, e, n⟩ := h.inv u hu
    refine ⟨g, H, a, e, fun b => ?_⟩
    have := (map_ne_zero_iff j inj).2 (n b)
    rwa [Polynomial.hom_eval₂, map_mul, D.map_branch] at this
  · obtain ⟨u, hu, g, hg, n⟩ := h.ram
    exact ⟨u, hu, g, hg, fun m k e => n m k (inj (by rwa [map_pow, map_one]))⟩

theorem exists_lift [IsDomain O] [IsDomain O'] (y : Gen X) (x : Pt X O) {j : y.V.O →+* O} (inj : Injective j) {π : O →+* O'} (sur : Surjective π)
    (ker : ∀ a, π (j a) = 0 ↔ y.V.red a = 0) (e : x.tw.coef = j.comp y.x.tw.coef) :
    ∃ (y' : Gen X) (g : O →+* y'.V.O) (i : O' →+* y'.V.κ), Injective i ∧ y'.x = x.map g ∧ red y' = (x.map π).map i := by
  obtain ⟨Ω, _, _, f, hf⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (f : O →+* Ω), Injective f :=
    ⟨AlgebraicClosure (FractionRing O), _, inferInstance, (algebraMap (FractionRing O) _).comp (algebraMap _ _),
      (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).injective.comp (IsFractionRing.injective O (FractionRing O))⟩
  have : CharZero Ω := charZero_of_injective_ringHom (f := f.comp j) (hf.comp inj)
  have := y.V.red_surjective.uncountable
  have := (hf.comp inj).uncountable
  have := RingHom.ker_isPrime π
  let := x.tw.coef.toAlgebra
  have ax (a : X.Λ) : π (x.tw.coef a) = 0 ↔ a ∈ X.𝔓 := by rw [e]; exact (ker _).trans (y.axis a)
  obtain ⟨V, g, rfl, h⟩ := exists_val (X := X) f (RingHom.ker π) (((RingHom.injective_iff_ker_eq_bot f).1 hf).trans_le bot_le) (Ideal.ext ax)
  obtain ⟨i, hi⟩ : ∃ i : O' →+* V.κ, ∀ a, i (π a) = V.red (g a) :=
    ⟨π.liftOfSurjective sur ⟨V.red.comp g, fun a => (h a).2⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  exact ⟨⟨Ω, V, x.map g, (Injective.of_comp (f := V.inc) (g := g) hf).comp (f := x.tw.coef) (e ▸ inj.comp y.injective), fun a => (h _).trans (ax a)⟩,
    g, i, (injective_iff_map_eq_zero i).2 (sur.forall.2 fun a k => (h a).1 (hi a ▸ k)), rfl, congrArg (Pt.mk _) (RingHom.ext fun _ => (hi _).symm)⟩

theorem Sound.up (h : Sound (red y)) (hM : M.Laws) [IsDomain O] {x : Pt X O} (f : O →+* y.V.κ) (e1 : f.comp x.tw.coef = (red y).tw.coef)
    (e2 : ∀ g : D.GK, f (x.tw.ch g) = (red y).tw.ch g) {T : SliceModulus D} (un : ∀ b, IsUnit ((M.sys false b .K).eul y.x.tw (T.S \ y.x.T.S)))
    (ram : ∀ u ∈ x.T.S, u ∉ T.S → ∃ g : D.GK, ↑g ∈ u.I ∧ x.tw.ch g ≠ 1) : Sound x := by
  refine ⟨fun u hu => ?_, let ⟨u, hu, g, hg, n⟩ := h.ram; ⟨u, hu, g, hg, fun m k e => n m k (by rw [← e2, ← map_pow, e, map_one])⟩⟩
  by_cases hT : u ∈ T.S
  swap
  · obtain ⟨g, hg, n⟩ := ram u hu hT
    refine ⟨g, (1 - .X) ^ p, u.I_le_D hg, ?_, fun b => ?_⟩
    · rw [MatRep.map_apply, D.V_unram _ (fun k => hT (T.lv.level.2 k)) hg]
      simp only [charpolyRev, Matrix.map_one _ (map_zero _) (map_one _), smul_one_eq_diagonal]
      rw [← diagonal_one, diagonal_sub, det_diagonal]; simp
    · simp [D.branch_Kω b (D.K1_le_Kω (D.K1_unram u ⟨hg, D.K_le_F g.2⟩)), Polynomial.eval₂_pow, sub_eq_zero, n.symm]
  suffices ∃ (g : D.GK) (H : Polynomial X.Λ), ↑g ∈ u.D ∧ H.map (Ideal.Quotient.mk X.𝔓) = (X.V g).charpolyRev ∧
      ∀ b, H.eval₂ (red y).tw.coef (D.branch y.V.κ b g * (red y).tw.ch g) ≠ 0 by
    obtain ⟨g, H, a, e, n⟩ := this
    exact ⟨g, H, a, e, fun b => ne_zero_of_map (f := f) (by rw [Polynomial.hom_eval₂, map_mul, D.map_branch, e1, e2]; exact n b)⟩
  by_cases old : u ∈ y.x.T.S
  · exact h.inv u old
  have fr := D.isFrob_someFrob D.K le_rfl u
  refine ⟨_, _, fr.mem_D, hM.H_axis u (fun k => old (y.x.T.ramifiedPlaces_subset_sliceModulus k)) _ fr, fun b => ?_⟩
  have ps := KuriharaNumbers.BoundaryExpansions.ps T.lv y.x.T.lv
  have k : (M.sys false b .K).eul (red y).tw (T.S \ y.x.T.S) ≠ 0 := ((un b).map y.V.red).ne_zero
  rw [← Set.union_diff_cancel (show u.prime D.K ⊆ T.S \ y.x.T.S from fun _ ⟨g, hg, e⟩ => e ▸ ps.stable g hg u ⟨hT, old⟩), KuriharaNumbers.Sys.eul,
    System.eul_union (K := D.K) (h := u.isPrimeSet_prime _) (h' := ps.diff (u.isPrimeSet_prime _).stable) (hd := Set.disjoint_sdiff_right), map_mul,
    ((hM.normRel false b .K fun _ => rfl).mono (T := y.x.T.lv) y.x.T.ramifiedPlaces_subset_sliceModulus).base.eul_prime old fr] at k
  replace k := (SliceEulerFactors.iw_euler_eq_eval (red y).tw (M.sys false b .K) _ _).symm.trans_ne (left_ne_zero_of_mul k)
  have one (g : D.GK) : (red y).tw.coef (algebraMap ℤ_[p] _ (D.sqrtEps g)) = 1 := by
    obtain ⟨c, e⟩ : (p : ℤ_[p]) ∣ D.sqrtEps g - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.sqrtEps_spec.2.1]
    simp [eq_add_of_sub_eq e]
  simp only [Meas.sys, R.Setting.eulerPoly, hM.H_K, Polynomial.eval₂_comp, Polynomial.eval₂_mul_X, Polynomial.eval₂_C] at k
  rwa [map_mul, one, one_mul, D.map_branch] at k

structure Stage (T : SliceModulus D) (w : ι → Marked p) (y : Gen X) : Prop where
  le : T ≤ y.x.T
  anti : y.x.Anti
  passes : ∀ i, y.x.Passes (w i)
  sound : Sound (red y)

theorem anti_map {x : Pt X O} (h : x.Anti) (j : O →+* O') : (x.map j).Anti := let ⟨S, h, i, e⟩ := h; ⟨S, h, j.comp i, congrArg j.comp e⟩

theorem arc_map {x : Pt X O} {A : Pt X (PowerSeries O)} {a a'} (h : x.tw.IsArc A.tw w a a') (j : O →+* O') :
    (x.map j).tw.IsArc (A.map (PowerSeries.map j)).tw w (j ∘ a) (j ∘ a') :=
  ⟨h.le, h.mem, fun r => congrArg j (h.const r), fun r => congrArg j (h.arc.const r),
    fun r => (congrArg (PowerSeries.map j) (h.arc.alg r)).trans (PowerSeries.map_C _ _), fun i => (congrArg j (h.arc.tau i)).trans (j.map_mul _ _),
    fun i => (congrArg j (h.arc.phi i)).trans ((j.map_neg _).trans (congrArg _ (j.map_mul _ _)))⟩

theorem Sound.arc (h : Sound (red y)) (hM : M.Laws) [IsDomain O] {j : y.V.κ →+* O} {A : Pt X (PowerSeries O)} {a a'}
    (arc : ((red y).map j).tw.IsArc A.tw w a a') (f : O →+* y.V.κ) (e : ∀ r, f (j r) = r) {T : SliceModulus D}
    (un : ∀ b, IsUnit ((M.sys false b .K).eul y.x.tw (T.S \ y.x.T.S))) (lv : A.T.S = T.S ∪ ⋃ i, (w i).w.prime D.K)
    (d : ∀ i, (w i).τ ∈ (w i).w.I ∧ (w i).τ ∈ D.K) (a0 : ∀ i, a i ≠ 0) : Sound A := by
  obtain ⟨⟨le, e1⟩, -, e2, e3, -⟩ := SliceEulerFactors.arc_iff.1 arc
  refine h.up hM (f.comp PowerSeries.constantCoeff) (RingHom.ext fun r => ?_) (fun g => ?_) un fun u hu n => ?_
  · rw [RingHom.comp_apply, e2, RingHom.comp_apply, PowerSeries.constantCoeff_C]; exact e _
  · exact (congrArg f ((congrArg (·.ch g) e1).trans (SliceEulerFactors.ch_raise_eq _ le g.2))).trans (e _)
  obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 (Or.resolve_left (lv.le hu) n)
  refine ⟨⟨_, D.conj_mem_K (D.K_le_F hg) (d i).2⟩, Place.conj_mem_I_smul.2 (d i).1, fun k => ?_⟩
  rw [SliceEulerFactors.twistCharacter_conj _ hg] at k
  exact mul_ne_zero (SliceEulerFactors.isUnit_twistCharacter ..).ne_zero (a0 i) ((e3 i).symm.trans (by simp [k]))

theorem exists_unit_kur_arc_specialises {K : Type} [Field K] [IsDomain O] {θ : KuriharaNumbers.Sys D.B D.K X.Λ} {x : Pt X κ} (th : θ.Through x.tw (Sum.elim w z)) {j : κ →+* O}
    {A : Pt X (PowerSeries O)} {a a'} (arc : (x.map j).tw.IsArc A.tw z a a') (f : O →+* κ) (e : ∀ r, f (j r) = r) {i : PowerSeries O →+* K}
    (inj : Injective i) {S : G.TwistRankBound.Sp K κ} (hS : ∀ r, S.R (i r) (f r.constantCoeff)) {s : σ → κ} (n : ∀ k, (w k).w ∉ A.T.S)
    (put : ∀ k, A.tw.ch (w k).φ = .C (j (x.tw.ch (w k).φ))) (ne : θ.eul x.tw (A.T.S \ (x.T.S ∪ ⋃ k, (z k).w.prime D.K)) ≠ 0)
    (hs : ∀ k, f (a' k) ≠ 0 ∧ f (a k) = s k * f (a' k)) :
    ∃ u, ∃ c ≠ 0, ∀ J, S.R (u * θ.kurihara₂ (A.map i).tw w J) (c * G.ev (fun J' => θ.kurihara₂ x.tw (Sum.elim w z) (J.disjSum J')) s) := by
  obtain ⟨tF, ex⟩ := (th.map j).unfold arc n put
  choose g g1 g2 using ex
  have y0 : ∏ k, f (a' k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (hs k).1
  refine ⟨(i (.X ^ Fintype.card σ))⁻¹, _, mul_ne_zero (mul_ne_zero ne (KuriharaNumbers.BoundaryExpansions.cof_unit (th.comp .inr) .univ).ne_zero) y0, fun J => ?_⟩
  rw [show θ.kurihara₂ (A.map i).tw w J = _ from (congrFun (tF.kuriharaNumber_map i) J).trans (congrArg i (g1 J)), i.map_mul,
    inv_mul_cancel_left₀ ((map_ne_zero_iff _ inj).2 (pow_ne_zero _ PowerSeries.X_ne_zero)), mul_assoc, ← SliceInductiveStep.form_ev]
  refine (congrArg (S.R _) ?_).mp (hS (g J))
  rw [g2, f.map_mul, f.map_mul, map_prod, th.kuriharaNumber_map, Expansion.map_form]
  exact congrArg₂ _ (congrArg₂ _ (e _) (Finset.prod_congr rfl fun _ _ => e _))
    (congrFun (congrArg₂ Expansion.form (funext fun _ => e _) (funext fun k => (hs k).2)) _)

theorem Stage.absorb {T} (h : Stage T w y) (hM : M.Laws) (hz : IsPairs y.x.T (Sum.elim w z)) : ∃ y' : Gen X, Stage T w y' ∧
    ∀ s : σ → y.V.κ, ∃ S : G.TwistRankBound.Sp y'.V.κ y.V.κ, ∀ {t b} {ν : Type} [Fintype ν] [DecidableEq ν] {W : ν → Marked p},
      (M.sys t b .K).Through (red y).tw (Sum.elim W (pairs D z)) → (∀ i, (∃ q : D.Probe, W i = q.toMarked) ∨ ∃ a, W i = pairs D w a) →
      ∃ u, ∃ c ≠ 0, ∀ J, S.R (u * (M.sys t b .K).kurihara₂ (red y').tw W J)
        (c * G.ev (fun J' => (M.sys t b .K).kurihara₂ (red y).tw (Sum.elim W (pairs D z)) (J.disjSum J')) (Sum.elim s (-s))) := by
  obtain ⟨T₁, _, le, p1, p2, lv, un, ex⟩ := hM.exists_arcs h.anti hz
  obtain ⟨A, rfl, an, arc, put⟩ := ex (MvPolynomial σ y.V.O) MvPolynomial.C .X 1
  have coef : A.tw.coef = (PowerSeries.C.comp MvPolynomial.C).comp y.x.tw.coef := RingHom.ext arc.arc.alg
  have ps (i : ι) : A.Passes (w i) := passes_congr (h.passes i) (PowerSeries.C.comp MvPolynomial.C) (p2.deep i) (p2.notMem i)
    (by rw [coef, Polynomial.map_map]) (put (.inl i))
  obtain ⟨y', g, i, inj, e1, e2⟩ := exists_lift y A (j := PowerSeries.C.comp MvPolynomial.C) (PowerSeries.C_injective.comp (MvPolynomial.C_injective _ _))
    (PowerSeries.map_surjective _ (MvPolynomial.map_surjective _ y.V.red_surjective)) (by simp [map_eq_zero_iff _ PowerSeries.C_injective]) coef
  have arc' := arc_map arc (MvPolynomial.map y.V.red)
  rw [show (y.x.map MvPolynomial.C).map (MvPolynomial.map y.V.red) = (red y).map (MvPolynomial.C (σ := σ)) from
    congrArg (Pt.mk _) (RingHom.ext fun _ => MvPolynomial.map_C _ _)] at arc'
  refine ⟨y', ⟨e1 ▸ h.le.trans (c := A.T) arc.le, e1 ▸ anti_map an g,
    fun i => e1 ▸ passes_congr (x' := A.map g) (ps i) g (p2.deep i) (p2.notMem i) (Polynomial.map_map A.tw.coef g _).symm rfl, ?_⟩, fun s => ?_⟩
  · rw [e2]
    refine .map (h.sound.arc hM arc' (MvPolynomial.eval 0) MvPolynomial.eval_C (un false) lv ?_ (by simp)) inj
    rintro (a | a) <;> have := (hz.deep (.inr a)).isTau.1
    exacts [this, ⟨Place.conj_mem_I_smul.2 (inv_mem this.1), D.conj_mem_K D.c_mem_F (inv_mem this.2)⟩]
  obtain ⟨S, hS⟩ := G.TwistRankBound.Sp.of_spec (Spec.of_inj i inj ((MvPolynomial.eval s).comp PowerSeries.constantCoeff) id)
  refine ⟨S, fun {t b ν} _ _ W th hW => ?_⟩
  rw [e2]
  refine exists_unit_kur_arc_specialises th arc' (MvPolynomial.eval s) MvPolynomial.eval_C inj hS (fun j => ?_) (fun j => ?_) ?_ (by simp)
  · obtain ⟨q, e⟩ | ⟨a, e⟩ := hW j <;> rw [e]
    exacts [by simpa [PlaceAboveAuxiliaryPrime.w] using PlaceAboveAuxiliaryPrime.notMem (q, 1) A.T, by
      rcases a with a | a; exacts [p2.notMem a, mt (A.T.cStable.mem_of_c_smul A.T.lv.level.stable _) (p2.notMem a)]]
  · have : A.tw.ch (W j).φ = .C (.C (y.x.tw.ch (W j).φ)) := by
      obtain ⟨q, e⟩ | ⟨a, e⟩ := hW j <;> rw [e]
      exacts [by simp [an.thru {q} q, h.anti.thru {q} q], put a]
    exact (congrArg (PowerSeries.map (MvPolynomial.map y.V.red)) this).trans (by rw [PowerSeries.map_C, MvPolynomial.map_C]; rfl)
  · have st : A.T.S \ (y.x.T.S ∪ ⋃ i, (pairs D z i).w.prime D.K) = T₁.S \ y.x.T.S := by
      rw [lv, Set.union_comm y.x.T.S, ← Set.diff_diff, Set.union_diff_right, sdiff_eq_left.2 (KuriharaNumbers.BoundaryExpansions.disj (T := T₁.lv) (Q := pairs D z)
        (Sum.rec (fun i => p1.notMem (.inr i)) fun i => mt (T₁.cStable.mem_of_c_smul T₁.lv.level.stable _) (p1.notMem (.inr i))))]
    exact (congrArg _ st).trans_ne ((un t b).map y.V.red).ne_zero

end ArtinSoluble.L.SliceTheory.SliceAmpleness
