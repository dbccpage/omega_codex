import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.OneBranch
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Axis
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.MatrixLemmas
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.Statement
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.PrimitiveMeasures
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {Y : Slice D} (M : MainRep Y)
  {ρ : MatRep D.GK (ZMod p) M.A}

variable {M} in
noncomputable def tw (ρ : MatRep D.GK (ZMod p) M.A) (b : Bool) : MatRep D.GK (ZMod p) M.A :=
  (ρ.twist (D.halfEps M.A)).twist (D.branch M.A b)

theorem tw_apply (b : Bool) {g : D.GK} (hg : eps p g = 1) : tw ρ b g = (D.branch M.A b g : M.A) • ρ g := by
  simp [tw, D.sqrtEps_eq_one hg]

theorem isRep_tw (h : ρ.IsRep M.A D.pR) (b : Bool) : (tw ρ b).IsRep M.A D.pR :=
  Main.isRep_branch D (h.twist (χ := D.halfEps M.A) (IsCont.padic M.p_mem (algebraMap ℤ_[p] M.A) D.sqrtEps_spec.2.2) fun g ⟨w, hw, hg⟩ =>
    Units.ext (by simp [D.sqrtEps_eq_one (Place.eps_eq_one_of_mem_I (fun h => hw (.inl h)) hg)])) b

theorem eps_frob {w : Place p} (hd : w.IsDeep D.K) {φ : D.GK} (hφ : w.IsFrob D.K φ) : eps p φ = 1 := hd.2 ⟨hφ.mem_D, φ.2⟩

theorem sys_H (t b : Bool) {w : Place p} (hd : w.IsDeep D.K) : ((Y.sys t b).map (algebraMap Y.Λ M.A)).H w =
    ((Y.H w).map (algebraMap Y.Λ M.A)).comp (C (D.branch M.A b (D.someFrob D.K le_rfl w) : M.A) * X) := by
  cases b <;> simp [Slice.sys, Setting.eulerPoly, map_comp, D.sqrtEps_eq_one (eps_frob hd (D.isFrob_someFrob D.K le_rfl w))]

theorem charP_residue : CharP (ResidueField M.A) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [map_natCast] using (residue_eq_zero_iff _).mpr M.p_mem)

theorem two_ne_zero_residue : (2 : ResidueField M.A) ≠ 0 := by
  have := charP_residue M
  exact Ring.two_ne_zero ((ringChar.eq _ p).trans_ne (odd D))

variable (Y) in
theorem axis₀_injective : Function.Injective Y.axis₀ := Y.axis_injective.comp fun a b h => MvPowerSeries.ext fun n =>
  (ZMod.castHom (dvd_refl p) Y.𝔽).injective (by simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff n) h)

variable (hY : Y.Laws)
include hY

theorem charpolyRev_frob {w : Place p} (hw : w ∉ D.pR) (hg : D.Good w) (hd : w.IsDeep D.K) {ψ : D.GK}
    (hψ : w.IsFrob D.K ψ) : (M.ρ ψ).charpolyRev = (Y.H w).map (algebraMap Y.Λ M.A) := by
  have hφ := D.isFrob_someFrob D.K le_rfl w
  have key := fun b => euler_dvd (Main.side_le D false) (isRep_tw M M.isRep b) ((hY.Z1 false b).map (algebraMap Y.Λ M.A))
    (fun v hv => by
      simp only [System.map_H, Slice.sys, Setting.eulerPoly, coeff_map, comp_C_mul_X_coeff, hY.H_coeff_zero v hv]; simp)
    (fun S hS => by
      have := System.zpFinite hS.toIsLevel
      have : PComplete p Y.Λ := .of_mem _ Y.p_mem_maximalIdeal
      exact (isPrimitive_mapCoeff (algebraMap Y.Λ M.A)).mpr (hS.isPrimitive_Θ hY false b))
    (M.main false b) hw hg hd hφ
  simp only [sys_H M _ _ hd, tw_apply M _ (eps_frob hd hφ), Amitsur.charpolyRev_smul, aeval_comp, map_mul, aeval_C, aeval_X] at key
  generalize D.someFrob D.K le_rfl w = φ at *
  rw [← mul_inv_cancel_left φ ψ, map_mul, M.isRep.unr (φ⁻¹ * ψ) ⟨w, hw, (hφ.isFrob_iff.mp hψ).1⟩, mul_one]
  have := charP_residue M
  obtain ⟨a, b, hab⟩ := charpolyRev_permutationModuleBar_dvd D (ResidueField M.A) φ
  obtain ⟨h1, h2⟩ := charpolyRev_lead ((Group.isUnit φ).map M.ρ)
  refine (eq_of_dvd_branches (e := ((D.ω φ : ℤ) : M.A)) (a := a) (b := b)
    ((residue_ne_zero_iff_isUnit _).mp (by rw [map_ofNat]; exact two_ne_zero_residue M))
    ((Int.units_eq_one_or (D.ω φ)).imp (by simp [·]) (by simp [·])) h1
    (by rw [h2, ZMod.card]; exact natDegree_map_le.trans (hY.H_natDegree w hw)) (charpolyRev_coeff_zero _)
    (by simp [hY.H_coeff_zero w hw]) ?_ ?_).symm
  · rwa [← Amitsur.charpolyRev_map, ← MatRep.map_apply, M.residual, map_intCast]
  · rintro _ (rfl | rfl); exacts [key false, key true]

theorem main_good_of (t b : Bool) (hρ : ρ.IsRep M.A D.pR)
    (hH : ∀ w ∉ D.pR, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → (ρ φ).charpoly = (M.ρ φ).charpoly)
    (hmain : ∀ S, D.IsLarge S → D.CStable S → Associated (mapCoeff _ (algebraMap Y.Λ M.A) (Y.Θ t b S)) (xi (tw ρ b) (D.side t) S))
    (hS : D.IsGoodModulus S) : Associated (mapCoeff _ (algebraMap Y.Λ M.A) (Y.Θ t b S)) (xi (tw ρ b) (D.side t) S) := by
  refine main_of_large (θ := (Y.sys t b).map (algebraMap Y.Λ M.A)) (Main.side_le D t) (isRep_tw M hρ b) ((hY.Z1 t b).map (algebraMap Y.Λ M.A)) (fun w hw hg hd => ?_) hmain hS
  have hφ := D.isFrob_someFrob D.K le_rfl w
  refine ⟨_, hφ, ?_⟩
  rw [sys_H M _ _ hd, tw_apply M _ (eps_frob hd hφ), Amitsur.charpolyRev_smul, ← Matrix.reverse_charpoly, hH w hw hg hd _ hφ,
    Matrix.reverse_charpoly, charpolyRev_frob M hY hw hg hd hφ]

theorem main_good (t b : Bool) (hS : D.IsGoodModulus S) :
    Associated (mapCoeff _ (algebraMap Y.Λ M.A) (Y.Θ t b S)) (xi (tw M.ρ b) (D.side t) S) :=
  main_good_of M hY t b M.isRep (by intros; rfl) (M.main t b) hS

theorem exists_trace {g : D.GK} (hg : eps p g = 1) :
    ∃ l : Y.Λ, algebraMap Y.Λ M.A l = (M.ρ g).trace ∧ Ideal.Quotient.mk Y.𝔓 l = (Y.V g).trace := by
  have near : ∀ {A : Type} [CommRing A] [IsLocalRing A] {r : MatRep D.GK (ZMod p) A}, r.Cont A → ∀ n : ℕ,
      ∀ᶠ x in nhds g, (r g).trace - (r x).trace ∈ maximalIdeal A ^ n := fun h n =>
    (isCont_self_iff.mp (IsCont.sum Finset.univ fun i _ => h i i) n g).mono fun _ h => sub_mem_comm_iff.mp h
  have loc : ∀ {A : Type} [CommRing A] [IsLocalRing A] (f : Y.Λ →+* A) [IsLocalHom f] (n : ℕ),
      maximalIdeal Y.Λ ^ n ≤ (maximalIdeal A ^ n).comap f := fun f _ n =>
    (Ideal.pow_right_mono (show _ ≤ Ideal.comap f _ from map_nonunit f) n).trans (Ideal.le_comap_pow _ n)
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk Y.𝔓) Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := CA.chevalley_closed ((algebraMap Y.Λ M.A).prod (Ideal.Quotient.mk Y.𝔓))
    (fun n : ℕ => Ideal.prod (maximalIdeal M.A ^ n) (maximalIdeal Y.Λbar ^ n))
    (Antitone.directed_ge fun a b h => Ideal.prod_mono (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h))
    (eq_bot_iff.mpr fun x hx => by
      rw [Submodule.mem_iInf] at hx
      exact Prod.ext ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal M.A).ne_top).le ((Submodule.mem_iInf _).mpr fun n => (hx n).1))
        ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Y.Λbar).ne_top).le ((Submodule.mem_iInf _).mpr fun n => (hx n).2)))
    (fun n => ⟨n, fun x hx => ⟨loc (algebraMap Y.Λ M.A) n hx, loc (Ideal.Quotient.mk Y.𝔓) n hx⟩⟩) ((M.ρ g).trace, (Y.V g).trace)
    (fun n => by
      obtain ⟨φ, ⟨h1, h2⟩, w, hw, hg, hd, hφ⟩ := (((near M.isRep.cont n).and (near (Moduli.isRep_V Y le_rfl).cont n)).and_frequently
        (mem_closure_iff_frequently.mp (mem_closure_frob D D.isGoodModulus_basePlaces.toIsLevel hg))).exists
      refine ⟨-(Y.H w).coeff 1, ?_⟩
      rw [RingHom.prod_apply, map_neg, map_neg, ← coeff_map, ← coeff_map, ← charpolyRev_frob M hY hw hg hd hφ, hY.H_axis w hw φ hφ]
      simp only [Matrix.coeff_charpolyRev_eq_neg_trace, neg_neg]
      exact ⟨h1, h2⟩)
  exact ⟨l, congrArg Prod.fst hl, congrArg Prod.snd hl⟩

theorem gram_ne_zero {g : ZMod p × ZMod p → D.GK} (hg : ∀ i, eps p (g i) = 1)
    (h : (Matrix.of fun i k => (D.V₀ (g i * g k)).trace).det ≠ 0) :
    (Matrix.of fun i k => (M.ρ (g i * g k)).trace).det ≠ 0 := by
  choose l h1 h2 using fun i k => exists_trace M hY (g := g i * g k) (by simp [hg])
  intro h0
  have : (Matrix.of l).det = 0 := M.injective (by
    rw [RingHom.map_det, map_zero, ← h0]; congr 1; ext i k; exact h1 i k)
  refine h (axis₀_injective Y ?_)
  rw [map_zero, ← (Ideal.Quotient.mk Y.𝔓).map_zero, ← this, RingHom.map_det, RingHom.map_det]
  congr 1; ext i k
  exact (AddMonoidHom.map_trace Y.axis₀ _).trans (h2 i k).symm

theorem exists_separable : ∃ g : D.GK, ↑g ∈ D.K1 ∧ (∃ w ∉ D.pR, D.Good w ∧ w.IsDeep D.K ∧ w.IsFrob D.K g) ∧
    ∀ (κ : Type) [Field κ] (j : M.A →+* κ), Function.Injective j → ((M.ρ g).charpoly.map j).Separable := by
  obtain ⟨g, ⟨h1, h2⟩, w, hw, hg, hd, hφ⟩ := exists_separating_frob D
  refine ⟨g, h1, ⟨w, hw, hg, hd, hφ⟩, fun κ _ j hj => ?_⟩
  have a := reflect_charpolyRev (M.ρ g)
  have b := reflect_charpolyRev (Y.V g)
  rw [charpolyRev_frob M hY hw hg hd hφ, reflect_map] at a
  rw [← hY.H_axis w hw g hφ, reflect_map] at b
  rw [← a, map_map, Separable, derivative_map]
  refine isCoprime_of_map (monic_of_injective M.injective (a ▸ Matrix.charpoly_monic _))
    ((algebraMap Y.Λbar (FractionRing Y.Λbar)).comp (Ideal.Quotient.mk Y.𝔓)) _ (hj.comp M.injective) ?_
  rw [← derivative_map, ← Separable, ← map_map, b, MatRep.map_apply, D.V_K1 _ h1, ← Matrix.charpoly_map,
    Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _), Matrix.charpoly_diagonal, separable_prod_X_sub_C_iff]
  exact fun i k h => h2 (D.θ₀_injective (Units.ext (axis₀_injective Y (IsFractionRing.injective Y.Λbar (FractionRing Y.Λbar) h))))

end ArtinSoluble.R.Nine
