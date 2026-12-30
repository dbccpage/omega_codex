import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP ValLat PeriodBoundConeSystems.Gw JetModuleSystems.Ww
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
open MumfordTateTateForms.LU (Fr Red)
open scoped ENNReal
namespace LowDistanceReduction
variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ] (P : Nat.Primes) (d : ℕ)
abbrev r1 : ℤ →+* Matrix Unit Unit ℤ := Int.castRingHom _
abbrev J (ι : Type) : Matrix (ι × Unit) ι ℤ := sel ℤ Prod.fst
omit [Fintype ι] [Fintype κ] in
theorem mm1 (θ : Matrix κ ι ℤ) : mm r1 θ = θ.submatrix Prod.fst Prod.fst := by ext p q; simp [Ww.mm, Matrix.intCast_apply]
theorem restrictScalarsMatrix_rank_one_intertwine (θ : Matrix κ ι ℤ) : mm r1 θ * J ι = J κ * θ := by
  ext p q; simp [mm1, mul_apply, sel, Fintype.sum_prod_type]
theorem K1 : ((oo A P Unit).map (r1 (P.1 ^ d))).rows ι = PlaceTorsion.win (A.pl P).T d (ι × Unit) := by
  rw [rows_map, rows_pow, ← PeriodBoundJetGap.Wi.b_eq]
  congr 1
  ext p q; simp [mm1, diagonal_apply, one_apply, Prod.ext_iff]
theorem m1 (x y : ℤ) : (oo A P _).map (r1 (x * y)) ≤ (oo A P _).map (r1 x) := by
  rw [map_mul, ← Sub.map_map]; exact Sub.map_mono _ (Sub.map_pow_le _ _)
theorem window_mem_level : PlaceTorsion.win (A.pl P).T d ι ∈ (A.pl P).T.L ι := Closed.uniformizerPow_mem_L _ ((A.pl P).T.o_mem _)
variable (A) in
def qd : Qd (A.pl P).T.toNormSys r1 (Int.castRingHom (ZMod (P.1 ^ d))) where
  A := oo A P _
  K := (oo A P _).map (r1 (P.1 ^ d))
  le := Sub.map_pow_le _ _
  surj := ZMod.intCast_surjective
  sc c := ⟨c, by simp⟩
  sA _ := Sub.map_pow_le _ _
  sK a := by rw [Sub.map_map, ← map_mul, mul_comm a]; exact m1 P _ _
  ker a h := by
    obtain ⟨y, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
    rw [Nat.cast_pow]; exact m1 P _ _
  mA ι _ := by rw [rows_pow]; exact (A.pl P).T.o_mem _
  mK ι _ := by rw [K1]; exact window_mem_level P d
open Qd
theorem ex_w0 (dg : Degree A) (p : 0 < d) : ∃ (M : FiniteLengthSystem.{0} (ZMod (P.1 ^ d))) (α : FiniteLengthSystem.Act (GG Name) M), Nonempty (W0 A P d α) := by
  let D := qd A P d
  let T := (A.pl P).T
  let a := A.actT P
  have p' : (0 : ℝ) < d := Nat.cast_pos.2 p
  have c0 : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 p'
  let M := D.fl.rescale ⟨_, c0.le⟩ fun z => c0.ne' (congrArg NNReal.toReal z)
  have eK : ∀ ι [Fintype ι], D.K.rows ι = PlaceTorsion.win T d _ := fun ι _ => K1 P d
  have eA : ∀ ι [Fintype ι], D.A.rows ι = oo A P _ := fun ι _ => rows_pow _
  have lM : ∀ {ι} [Fintype ι] (S : D.pp.Sub ι), lg (M := M) S = (d : ℝ)⁻¹ * (T.rel (lam S) (PlaceTorsion.win T d _)).toReal := fun S =>
    (length_rescale₂ D.fl ⟨_, c0.le⟩ _ S).trans (congrArg _ ((subquotient_length_eq_relative D S).trans (by rw [eK])))
  have lo : ∀ {ι} [Fintype ι] (S : D.pp.Sub ι), PlaceTorsion.win T d _ ≤ lam S := fun S => (eK _).ge.trans lam_lo
  have hi : ∀ {ι} [Fintype ι] (S : D.pp.Sub ι), lam S ≤ oo A P _ := fun S => lam_hi.trans (eA _).le
  have ex : ∀ {ι} [Fintype ι] {X : LocalSubobjects A P (ι × Unit)}, X ∈ T.L _ → PlaceTorsion.win T d _ ≤ X → X ≤ oo A P _ → ∃ S : D.pp.Sub ι, lam S = X :=
    fun m h h' => ex_lam m ((eK _).trans_le h) (h'.trans (eA _).ge) fun c => by
      rw [show mm r1 (diagonal fun _ => c) = c • 1 from by ext p q; simp [mm1, diagonal_apply, one_apply, Prod.ext_iff]]
      exact (Sub.map_smul_le _ _ _).trans (Sub.map_one _).le
  have mC : ∀ {ι} [Fintype ι] (S : D.pp.Sub ι), lam S ∈ T.C _ := fun S => T.L_le _ (lam_mem S)
  have kC : ∀ ι [Fintype ι], PlaceTorsion.win T d ι ∈ T.C _ := fun ι _ => T.L_le _ (window_mem_level P d)
  have aK : ∀ g ι [Fintype ι], a.app g (PlaceTorsion.win T d ι) = PlaceTorsion.win T d ι := fun g ι _ => by
    rw [← PeriodBoundJetGap.Wi.b_eq, a.map g _ _ Closed.o_mem_C, a.o]
  have wo : ∀ ι [Fintype ι], PlaceTorsion.win T d ι ≤ oo A P ι := fun ι _ => PeriodBoundJetGap.Wi.b_eq A P d ι ▸ Sub.map_pow_le _ _
  have fin : ∀ {ι} [Fintype ι] {X Y : LocalSubobjects A P ι}, X ≤ oo A P _ → PlaceTorsion.win T d _ ≤ Y → T.rel X Y ≠ ∞ := fun h h' =>
    ne_top_of_le_ne_top (PlaceTorsion.rel_window_ne_top_of_pure PlaceTorsion.pure_o (Nat.cast_nonneg d)) ((T.rel_mono_left h _).trans (T.rel_anti_right _ h'))
  choose ac ha using fun g (ι : Type) (_ : Fintype ι) (S : D.pp.Sub ι) => ex (a.mem_L g (lam_mem S))
    ((aK g _).ge.trans ((a.le_iff g (kC _) (mC S)).2 (lo S))) (((a.le_iff g (mC S) Closed.o_mem_C).2 (hi S)).trans (a.o g _).le)
  choose r hr using fun (ι : Type) (_ : Fintype ι) (x : A.M.Sub ι) => ex (X := (A.bar P x).map (J ι) ⊔ PlaceTorsion.win T d _)
    (T.window_mem _ _ (T.map_mem'' _ _ (A.bar_pure _ _).1.1)) le_sup_right (sup_le ((Sub.map_mono _ (bar_o _)).trans (Sub.map_pow_le _ _)) (wo _))
  have rm : ∀ ι (_ : Fintype ι), Monotone (r ι ‹_›) := fun ι _ x y l => lam_le.1 (by
    rw [hr, hr]; exact sup_le_sup_right (Sub.map_mono _ ((A.bar _).monotone l)) _)
  have rl : ∀ ι (_ : Fintype ι) x, lg (M := M) (r ι ‹_› x) = lg x := fun ι _ x => by
    have e : (PlaceTorsion.win T d _).comap (J ι) = PlaceTorsion.win T d ι := le_antisymm (fun y h =>
      PlaceTorsion.map_window_le_window (sel ℤ fun i => (i, ())) _ (Sub.mem_map_selection_iff.2 ⟨_, Sub.mem_comap_selection_iff.1 h, rfl⟩)) (Sub.map_le_iff.1 (PlaceTorsion.map_window_le_window _ _))
    rw [lM, hr, T.rel_map, e, PlaceTorsion.rel_window_of_pure₂ (A.bar_pure _ x).1 (Nat.cast_nonneg _), (A.bar_pure _ x).2,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_length_nonneg _)), inv_mul_cancel_left₀ p'.ne']
  have lmp : ∀ {ι κ} [Fintype ι] [Fintype κ] (θ : Matrix κ ι ℤ) x,
      lam ((r ι ‹_› x).map (θ.map (Int.castRingHom _))) = ((A.bar P x).map θ).map (J κ) ⊔ PlaceTorsion.win T d _ := fun θ x => by
    rw [lam_map, hr, eK, Sub.map_sup, sup_assoc, sup_eq_right.2 (PlaceTorsion.map_window_le_window _ _), Sub.map_map, Sub.map_map, restrictScalarsMatrix_rank_one_intertwine]
  have rp : ∀ {ι κ} [Fintype ι] [Fintype κ] (θ : Matrix κ ι ℤ) x, (r ι ‹_› x).map (θ.map (Int.castRingHom _)) ≤ r κ ‹_› (Arith.img θ x) := fun θ x =>
    lam_le.1 (by rw [lmp, hr]; exact sup_le_sup_right (Sub.map_mono _ (A.bar_map _ _ _)) _)
  refine ⟨M,
      { hom := fun g =>
          { app := fun ι _ =>
              { toFun := ac g ι _
                map_sup' := fun (x y : D.pp.Sub ι) => lam_inj (S := ac g ι _ (x ⊔ y)) (S' := ac g ι _ x ⊔ ac g ι _ y) (by
                  rw [ha, lam_sup, lam_sup, ha, ha, a.sup g _ (mC _) _ (mC _)])
                map_inf' := fun (x y : D.pp.Sub ι) => lam_inj (S := ac g ι _ (x ⊓ y)) (S' := ac g ι _ x ⊓ ac g ι _ y) (by
                  rw [ha, lam_inf, lam_inf, ha, ha, a.inf g (mC _) (mC _)])
                map_top' := lam_inj (S := ac g ι _ ⊤) (S' := ⊤) (by rw [ha, lam_top, eA, a.o])
                map_bot' := lam_inj (S := ac g ι _ ⊥) (S' := ⊥) (by rw [ha, lam_bot, eK, aK]) }
            app_map := fun t (x : D.pp.Sub _) => by
              obtain ⟨θ, rfl⟩ := D.lm t
              refine lam_inj (D := D) (S := ac g _ _ (x.map _)) (S' := (ac g _ _ x).map _) ?_
              rw [ha, lam_map, lam_map, ha, eK, a.sup g _ (T.map_mem'' _ _ (mC _)) _ (kC _), a.map g _ _ (mC _), aK]
            app_comap := fun t (x : D.pp.Sub _) => by
              obtain ⟨θ, rfl⟩ := D.lm t
              refine lam_inj (D := D) (S := ac g _ _ (x.comap _)) (S' := (ac g _ _ x).comap _) ?_
              rw [ha, lam_comap, lam_comap, ha, eA, a.inf_comap g _ _ Closed.o_mem_C _ (mC _), a.o] }
        one := fun ι _ x => lam_inj (D := D) ((ha _ _ _ x).trans (a.one _ (mC _)))
        mul := fun g h ι _ x => lam_inj (D := D) ((ha _ _ _ x).trans ((a.mul _ _ _ (mC _)).trans
          ((ha _ _ _ _).trans (congrArg _ (ha _ _ _ x))).symm))
        lg := fun g ι _ (x : D.pp.Sub ι) => (lM (ac g ι _ x)).trans (Eq.trans (by rw [ha, ← a.rel g _ (mC x) _ (kC _), aK]) (lM x).symm) }, ⟨{
    mass := by
      have := rl Unit inferInstance ⊤
      rw [show r Unit inferInstance ⊤ = ⊤ from top_unique (lam_le.1 (by
        rw [hr, Arith.bar_top, lam_top, eA]
        exact le_sup_of_le_left fun y h => Sub.mem_map_selection_iff.2 ⟨fun _ => y ((), ()), Sub.mem_pow.2 fun _ => Sub.mem_pow.1 h _, rfl⟩))] at this
      exact this.trans A.mass
    z := fun ι _ => ⟨r ι _, rm ι _⟩
    length_z := rl
    z_map := rp
    z_act := fun ι _ g x => lam_inj (D := D) (S := r ι _ _) (S' := ac g ι _ (r ι _ x)) (by
      rw [ha, hr, hr, a.sup g _ (T.map_mem'' _ _ (A.bar_pure _ _).1.1) _ (kC _), aK, a.map g _ _ (A.bar_pure _ _).1.1, A.actT_bar])
    d_map := fun {ι κ _ _} θ x w => ?_ }⟩⟩
  refine le_trans (le_of_eq (congrArg (fun y => (d : ℝ) * (_ - y)) (lM ((r ι _ x).map (θ.map (Int.castRingHom _)))))) ?_
  beta_reduce
  rw [← rl, lM, T.rel_add (lo _) (lam_le.2 (rp θ x)), ENNReal.toReal_add (fin (hi _) (lo _)) (fin (hi _) le_rfl), mul_add, add_sub_cancel_right,
    mul_inv_cancel_left₀ p'.ne', hr, lmp]
  exact ENNReal.toReal_mono (Arith.tauAtE_ne_top P (dg.summable θ x w)) ((T.rel_sup_le _ _ _).trans (T.rel_map_le _ _ _))
end LowDistanceReduction

end TranscendenceDegreeOne.E
