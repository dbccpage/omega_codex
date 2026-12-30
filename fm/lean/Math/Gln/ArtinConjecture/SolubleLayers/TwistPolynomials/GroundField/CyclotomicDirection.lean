import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.DifferenceQuotient
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.DualNumbers
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Ampleness
namespace ArtinSoluble.G.Base
open R Charts TrivSqZeroExt Matrix MatRep

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p} {c : ι → ι}
  {P : Pt C} {ν : D.GK →* (DualNumber C.κ)ˣ} {ρ : MatRep D.GK (ZMod p) (DualNumber C.κ)}

theorem Pt.IsCyclotomicTwist.herm (h : P.IsCyclotomicTwist false ν ρ) (h1 : ∀ g, (ν g).1.fst = 1) (r : P.Regular) (n : Norm D w c) (t : ∀ i, P.PassesThroughLine false (w i)) (e) :
    Herm c (P.green ρ w e) := by
  have tower : ∀ a, bar.toRingHom (algebraMap P.A (DualNumber C.κ) a) = algebraMap P.A _ (RingHom.id _ a) := fun a => bar.commutes (algebraMap P.A C.κ a)
  have inv : ∀ g, (ν⁻¹ g).1 = bar (ν g).1 := fun g => Units.inv_eq_of_mul_eq_one_right (by ext <;> simp [h1])
  have L := h.lined n.distinct t e
  have h' : P.IsCyclotomicTwist false ν⁻¹ (ρ.map bar.toRingHom) := ⟨fun g => Matrix.ext fun i j => by rw [inv]; simp [h.eq], fun g e => by simp [h.triv g e], (L.map _ _ tower).rep⟩
  have hG := L.green_map (h.isUnit_selmerDet_of_twist h1 r e) _ _ tower
  rw [show (fun i => bar.toRingHom ∘ rows C (DualNumber C.κ) w i) = rows C _ w by funext i j; simp [rows, Pi.single_apply]] at hG
  intro i j
  refine (L.green_dagger (h'.lined n.distinct t e) (h.isUnit_selmerDet_of_twist h1 r e) (h'.isUnit_selmerDet_of_twist (fun g => by rw [inv, fst_bar, h1]) r e) (h'.dualLines t)
    (P.polar false n).conj_mem (P.polar false n).level (h.equiv h') n.invol (h.polar_line n) (P.c_Z e) i j).trans ?_
  rw [hG]; rfl

theorem triple_apply {K B σ : Type} [CommRing K] [CommRing B] [Algebra K B] [Fintype σ] [DecidableEq σ] (G : Matrix (ι ⊕ σ ⊕ σ) (ι ⊕ σ ⊕ σ) B) (s : σ → K) (i j) :
    (G * diagonal (fun a => algebraMap K B (Sum.elim (0 : ι → K) (Sum.elim s (-s)) a)) * G).submatrix Sum.inl Sum.inl i j =
      ∑ a, s a • (G (.inl i) (.inr (.inl a)) * G (.inr (.inl a)) (.inl j) - G (.inl i) (.inr (.inr a)) * G (.inr (.inr a)) (.inl j)) := by
  rw [submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_eq_zero (by simp), zero_add, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp [Algebra.smul_def]; ring

theorem Pt.IsCyclotomicTwist.exists_span (h : P.IsCyclotomicTwist false ν ρ) (h1 : ∀ g, (ν g).1.fst = 1) (h2 : ∃ g, (ν g).1.snd = 1) (r : P.Regular) (n : Norm D w c)
    (t : ∀ i, P.PassesThroughLine false (w i)) (e) : ∃ (m : ℕ) (z : Fin m → Place p), P.Tests (Set.range w) z ∧ ∀ Y, Herm c Y →
      ∃ t : ι ⊕ Fin m ⊕ Fin m → C.κ, (∀ a, t (Sum.map c Sum.swap a) = -t a) ∧ (∀ i, t (.inl i) = 0) ∧
      (P.green ρ (Sum.elim w (pairs D z)) e * diagonal (fun a => algebraMap C.κ _ (t a)) * P.green ρ (Sum.elim w (pairs D z)) e).submatrix Sum.inl Sum.inl = Y := by
  choose k hk k1 kG using fun i => h.exists_class (h.isUnit_selmerDet_of_twist h1 r e) (t i)
  have hT : ∀ i, k i ∈ ρ.cocycles P.A (P.S ∪ ArtinSoluble.Lines.primes D.K (marks C w)) := fun i =>
    cocycles_mono (P.level_le w i) (hk i)
  have all : ∀ x j, x ∈ values C k j := fun x j => by
    have one : ∀ y, y ∈ (values C k j).map ((fstHom C.κ C.κ C.κ).toLinearMap.compLeft ι) := fun y => by
      rw [values, Submodule.map_span, ← Set.range_comp]
      refine Pt.mem_values (P := P) (b := false) (T := P.S ∪ ArtinSoluble.Lines.primes D.K (marks C w)) (k := fun i g j => (k i g j).fst) (fun i => ?_) (fun a ha => ?_) j
      · exact {
          mul := fun a b => funext fun j => by simp [Pt.cocycle_mul (hk i), mulVec, dotProduct, fst_sum, h.fst_apply h1]
          unr := fun g hg => by rw [(hT i).unr g hg]; rfl
          cont := (hk i).cont.map ((fstHom P.A C.κ C.κ).toLinearMap.compLeft _) }
      obtain ⟨y, hy⟩ := Bundle.mem_range_iff.mp ha
      have L := (P.tw false).lined n.distinct t e
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _
      have h : ∀ i', k i' (ArtinSoluble.Lines.inK D.K (C.τ (w i))) (idx C (w i)) = if i' = i then 1 else 0 := fun i' => by
        split_ifs with h
        · exact h ▸ k1 i'
        · exact congrFun ((hk i').unr _ (Bundle.τ_mem (L.new.deep i) fun m => m.elim (t i).notMem fun m => h (n.distinct _ _ m))) _
      have := congrFun (hy (ArtinSoluble.Lines.inK D.K (marks C w i).τ)) (idx C (w i))
      rw [L.τ_eq] at this
      simpa [h, apply_ite fst] using this
    choose y hy ey using one
    replace ey : ∀ a i, (y a i).fst = a i := fun a => congrFun (ey a)
    obtain ⟨g, hg⟩ := h2
    have m := hy fun i => (x i - y (fun i => (x i).fst) i).snd
    convert add_mem (hy fun i => (x i).fst) (sub_mem (Pt.mul_mem_values (fun _ => h) hT g m) m) using 1
    ext i <;> simp [ey, h1, hg]
  have : FiniteDimensional C.κ (DualNumber C.κ) := inferInstanceAs (FiniteDimensional C.κ (C.κ × C.κ))
  obtain ⟨m, z, hz, sp⟩ := Pt.exists_bilinear (fun _ => h) hT (M := ι → ι → DualNumber C.κ)
    (LinearMap.mk₂ C.κ (fun x y i j => bar (x (c i)) * y j - bar (y (c i)) * x j) (by intros; funext; simp; ring) (by intros; funext; simp [smul_sub])
      (by intros; funext; simp; ring) (by intros; funext; simp [smul_sub])) (Bundle.level P.level _).toIsPrimeSet (bdd_range w)
  refine ⟨m, z, hz, fun Y hY => ?_⟩
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (Submodule.smul_mem _ (2⁻¹ : C.κ) (Submodule.sum_mem _ (t := .univ) fun a _ => sp (Pi.single a 1) (Y (c a)) (all _) (all _)))
  refine ⟨Sum.elim 0 (Sum.elim s (-s)), by simp, fun _ => rfl, Matrix.ext fun i j => ?_⟩
  have n' := n.sum hz.norm hz.new
  have t' := Pt.thr_sum_elim t (hz.thr false)
  have col := fun i a => kG i n'.distinct t' (.inl i) rfl (.inr a)
  have row := fun i (a : Fin m ⊕ Fin m) => h.herm h1 r n' t' e (.inr a.swap) (.inl (c i))
  simp only [Sum.map_inl, Sum.map_inr, n.invol _, Sum.swap_swap] at row
  replace hs := congrFun₂ hs i j
  simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.mk₂_apply] at hs
  refine (triple_apply _ s i j).trans (Eq.trans ?_ (hs.trans ?_))
  · simp only [row, col]
    simp only [pairs, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, neg_mul, neg_sub_neg]
  · simp [Pi.single_apply, n.invol i, hY i j, ← two_smul C.κ, two_ne C]

theorem exists_cyc (r : P.Regular) (n : Norm D w c) (t : ∀ i, P.PassesThroughLine false (w i)) (e) : ∃ (χ : C.UnitValuedFunctions) (a : Finset ι → C.O), C.Nice D.K χ w ∧ C.Reg D.K (χ * C.om) ∧
    (∀ J, C.A D.K (χ * C.cyc) w e J = C.A D.K χ w e J + (C.ζ - 1) * a J) ∧
    ∀ H : Matrix ι ι (DualNumber C.κ), Herm c H → Spec (Sum.elim (fun J => C.red (C.A D.K χ w e J)) fun J => C.red (a J)) (dualMinorCoeffs H) := by
  obtain ⟨ν, ρ, h, h1, h2, bridge⟩ := r.exists_cyc
  obtain ⟨m, z, hz, sp⟩ := h.exists_span h1 h2 r n t e
  obtain ⟨χ', ψ, adj, th, nice, reg, dom⟩ := r.unfold n t hz
  have n' := n.sum hz.norm hz.new
  have t' := Pt.thr_sum_elim t (hz.thr false)
  obtain ⟨x, xm, xj⟩ := bridge adj n'.distinct t' th e
  have ex : ∀ J : Finset ι, ∃ a, C.A D.K (ψ * C.cyc) w e J = C.A D.K ψ w e J + (C.ζ - 1) * a := fun J =>
    ((sub_one_dvd_coef_cyc_sub nice.reg).2 e _ (J.finite_toSet.image w) (Set.forall_mem_image.mpr fun i _ => nice.through i)).imp fun _ => eq_add_of_sub_eq'
  choose a ha using ex
  refine ⟨ψ, a, nice, reg, ha, fun H hH g hg => dominant_dual (two_ne C) n.invol n'.invol (e := Sum.inl) (fun _ => rfl) (h.herm h1 r n' t' e) sp g (fun s s1 s0 hu => ?_) hH⟩
  choose s' hs using fun i => C.red_surjective (s (.inr (.inl i)))
  obtain ⟨T, Tm, Tj⟩ : ∃ T : _ → Cong C, (∀ d i, pairMemberHom C d (T i) = Sum.elim (0 : ι → C.O) (Sum.elim s' (-s')) i) ∧ ∀ i, jet C (T i) = algebraMap C.κ _ (s i) :=
    ⟨fun i => ⟨Sum.elim 0 (Sum.elim s' (-s')) i, 0⟩, by simp [memb_eq_re_add_mul_im], by
      have : ∀ i, s (.inr (.inr i)) = _ := fun i => s1 (.inr (.inl i))
      simp [jet_apply, algebraMap_eq_inl, s0, hs, this]⟩
  have un : IsUnit (ev x T) := by
    have : IsUnit (jet C (ev x T)) := by simpa only [map_ev, xj, Tj] using hu
    exact isUnit_cong (by simpa [jet_apply] using isUnit_iff_isUnit_fst.mp this)
  have sl : ∀ d J, slope (C.A D.K (χ' * cy C d) (Sum.elim w (pairs D z)) e) (Sum.elim 0 (Sum.elim s' (-s'))) J = pairMemberHom C d (slope x T J) := fun d J => by
    simp only [map_slope _ un, xm, Tm]
  have dm := dom s' (Bool × Finset ι) (cy C ·.1) (fun _ => e) (fun _ => ι) (fun _ => id) (·.2)
    (fun _ => ⟨Function.injective_id, isFin_cyclotomicTwist _, (sub_one_dvd_coef_cyc_sub (by simpa [ob] using adj.reg false)).1 _⟩) (fun _ i => through_mul_cyclotomicTwist (th i) _)
    fun d => by simpa only [map_ev, xm, Tm, Function.comp_id] using un.map (pairMemberHom C d.1)
  simp only [Function.comp_id, sl] at dm
  have := (dom_quotient (a := a) (b := fun J => (slope x T (J.image .inl)).im) (π_ne C) dm (by simpa [cy] using ha) (by simp [memb_eq_re_add_mul_im])).spec C.red g
    (.trans (congrArg (MvPolynomial.aeval · g) (by ext (J | J) <;> simp [cy])) hg)
  have hp : ∀ J, pminor ((matrixResolventSlope (P.green ρ (Sum.elim w (pairs D z)) e) fun i => algebraMap C.κ _ (s i)).submatrix Sum.inl Sum.inl) J =
      jet C (slope x T (J.image .inl)) := fun J => by
    simp only [map_slope _ un, xj, Tj]
    rw [slope_pminor hu, ← part_pminor_eq_pminor_submatrix Sum.inl_injective]; rfl
  exact .trans (congrArg (MvPolynomial.aeval · g) (by ext (J | J) <;> simp [dualMinorCoeffs, hp, jet_apply, memb_eq_re_add_mul_im])) this

end ArtinSoluble.G.Base
