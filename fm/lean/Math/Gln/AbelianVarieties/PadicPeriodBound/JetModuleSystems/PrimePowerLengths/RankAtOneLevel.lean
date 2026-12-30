import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.ColengthAdditivity

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical ValLat PeriodBoundConeSystems.Gw
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
open scoped ENNReal
namespace Ww
variable {L O : Type} [Field L] [NumberField L] [CommRing O] {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ] (v : Plc L) (d : ℕ)
def cw : ℝ := Real.log v.p.1 / (d * Real.log (Nat.card v.k))
theorem lq : 0 < Real.log (Nat.card v.k) := by
  haveI : Finite v.k := Ideal.finiteQuotientOfFreeOfNeBot v.I fun z => v.unr (by
    rw [show (v.p.1 : 𝓞 L) = 0 from by simpa [z] using v.mem]; exact zero_mem _)
  exact Real.log_pos (by exact_mod_cast Finite.one_lt_card)
theorem lp : 0 < Real.log v.p.1 := Real.log_pos (by exact_mod_cast v.p.2.one_lt)
theorem levelWeight_nonneg : 0 ≤ cw v d := div_nonneg (lp v).le (mul_nonneg (Nat.cast_nonneg _) (lq v).le)
structure OneLevelWindow (mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf L)) (ρ : 𝓞 L →+* O) where
  M : FiniteLengthSystem.{0} O
  mass : M.mass = 1
  α : FiniteLengthSystem.Act (GG Name) M
  r : ∀ (ι : Type) [Fintype ι], mo.M.Sub ι →o M.Sub ι
  preserves_length : ∀ ι [Fintype ι] x, lg (r ι x) = lg x
  r_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (𝓞 L)) x, (r ι x).map (θ.map ρ) ≤ r κ (x.map (up θ))
  r_act : ∀ ι [Fintype ι] g x, r ι ((mo.a.hom g).app ι x) = (α.hom g).app ι (r ι x)
  d_sup : ∀ ι [Fintype ι] x y, lg (r ι (x ⊔ y)) - lg (r ι x ⊔ r ι y) =
    cw v d * df (av v) d (A.bar v.p (mo.ε ι x ⊔ mo.ε ι y)) (A.bar v.p (mo.ε ι x) ⊔ A.bar v.p (mo.ε ι y))
  d_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (𝓞 L)) x, lg (r κ (x.map (up θ))) - lg ((r ι x).map (θ.map ρ) : M.Sub κ) =
    cw v d * df (av v) d (A.bar v.p (Arith.img (zM θ) (mo.ε ι x))) ((A.bar v.p (mo.ε ι x)).map (zM θ))
variable {v d} {ρ : 𝓞 L →+* O} (s : Function.Surjective ρ) (kr : ∀ a, ρ a = 0 ↔ a ∈ v.I ^ d)
theorem mul_le' {P} (x y : 𝓞 L) : (oo A P _).map (rz L (x * y)) ≤ (oo A P _).map (rz L x) := by
  rw [map_mul, ← Sub.map_map]; exact Sub.map_mono _ (Sub.map_pow_le _ _)
theorem K_rows {P} (a : 𝓞 L) : ((oo A P _).map (rz L (a ^ d)) ⊔ (oo A P _).map (rz L ((P.1 : 𝓞 L) ^ d))).rows ι = Kw A ι P a d := by
  rw [rows_sup, rows_map, rows_map, rows_pow, restrictedMatrix_eq_integerMatrix, restrictedMatrix_eq_integerMatrix]; rfl
variable (A) in
def qd : Qd (A.pl v.p).T.toNormSys (rz L) ρ where
  A := oo A v.p _
  K := (oo A v.p _).map (rz L (av v ^ d)) ⊔ (oo A v.p _).map (rz L ((v.p.1 : 𝓞 L) ^ d))
  le := sup_le (Sub.map_pow_le _ _) (Sub.map_pow_le _ _)
  surj := s
  sc c := ⟨c, by rw [map_intCast, zsmul_one]⟩
  sA _ := Sub.map_pow_le _ _
  sK a := by
    rw [Sub.map_sup, Sub.map_map, Sub.map_map, ← map_mul, ← map_mul, mul_comm a, mul_comm a]
    exact sup_le_sup (mul_le' _ _) (mul_le' _ _)
  ker a h := by
    obtain ⟨y, z, rfl⟩ := (uf v).two ((kr a).1 h)
    rw [map_add]
    exact (PeriodBoundJetGap.Wi.map_add_le _ _ _).trans (sup_le_sup (mul_le' _ _) (mul_le' _ _))
  mA ι _ := by rw [rows_pow]; exact (A.pl v.p).T.o_mem _
  mK ι _ := by rw [K_rows]; exact weightedLattice_mem _ _ _ _ _
theorem stable_embedding (mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf L)) (x : mo.M.Sub ι) : Stable (mo.ε ι x) := Gw.stable_iff_for_grading.1 ((mo.range ι).le ⟨x, rfl⟩)
theorem ε_up (mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf L)) (θ : Matrix κ ι (𝓞 L)) (x : mo.M.Sub ι) : mo.ε κ (x.map (up θ)) = Arith.img (zM θ) (mo.ε ι x) := by
  rw [mo.ε_map, FieldMatrixRepresentation.nf_m, Arith.img, cast_integralMatrix_eq_rationalMatrix]
open Qd
include s kr in
theorem ex_wd (dg : Degree A) (mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf L)) (p : 0 < d) : Nonempty (OneLevelWindow v d mo ρ) := by
  let D := qd A s kr
  let T := (A.pl v.p).T
  let a := A.actT v.p
  have p' : (0 : ℝ) < d := Nat.cast_pos.2 p
  have c0 : 0 < cw v d := div_pos (lp v) (mul_pos p' (lq v))
  let M := D.fl.rescale ⟨_, c0.le⟩ fun z => c0.ne' (congrArg NNReal.toReal z)
  have eK : ∀ ι [Fintype ι], D.K.rows ι = Kw A ι v.p (av v) d := fun ι _ => K_rows _
  have eA : ∀ ι [Fintype ι], D.A.rows ι = oo A v.p _ := fun ι _ => rows_pow _
  have lM : ∀ {ι} [Fintype ι] (S : D.pp.Sub ι), lg (M := M) S = cw v d * (T.rel (lam S) (Kw A ι v.p (av v) d)).toReal := fun S =>
    (length_rescale₂ D.fl ⟨_, c0.le⟩ _ S).trans (congrArg _ ((subquotient_length_eq_relative D S).trans (by rw [eK])))
  have lo : ∀ {ι} [Fintype ι] (S : D.pp.Sub ι), Kw A ι v.p (av v) d ≤ lam S := fun S => (eK _).ge.trans lam_lo
  have hi : ∀ {ι} [Fintype ι] (S : D.pp.Sub ι), lam S ≤ oo A v.p _ := fun S => lam_hi.trans (eA _).le
  have ex : ∀ {ι} [Fintype ι] {X : LocalSubobjects A v.p (ι × B L)}, X ∈ T.L _ → Kw A ι v.p (av v) d ≤ X → X ≤ oo A v.p _ → ColengthSubobjectCondition X → ∃ S : D.pp.Sub ι, lam S = X :=
    fun m h h' s => ex_lam m ((eK _).trans_le h) (h'.trans (eA _).ge) fun c => by rw [restrictedMatrix_eq_integerMatrix]; exact s c
  have mC : ∀ {ι} [Fintype ι] (S : D.pp.Sub ι), lam S ∈ T.C _ := fun S => T.L_le _ (lam_mem S)
  have kC : ∀ ι [Fintype ι], Kw A ι v.p (av v) d ∈ T.C _ := fun ι _ => T.L_le _ (weightedLattice_mem _ _ _ _ _)
  have aK : ∀ g ι [Fintype ι], a.app g (Kw A ι v.p (av v) d) = Kw A ι v.p (av v) d := fun g ι _ => by
    rw [Kw, a.sup g _ (T.map_mem'' _ _ Closed.o_mem_C) _ (T.map_mem'' _ _ Closed.o_mem_C), a.map g _ _ Closed.o_mem_C,
      a.map g _ _ Closed.o_mem_C, a.o]
  choose ac ha using fun g (ι : Type) (_ : Fintype ι) (S : D.pp.Sub ι) => ex (a.mem_L g (lam_mem S))
    ((aK g ι).ge.trans ((a.le_iff g (kC ι) (mC S)).2 (lo S))) (((a.le_iff g (mC S) Closed.o_mem_C).2 (hi S)).trans (a.o g _).le) fun c => by
      rw [← a.map g _ _ (mC S)]
      exact (a.le_iff g (T.map_mem'' _ _ (mC S)) (mC S)).2 (by rw [Gw.sc, ← restrictedMatrix_eq_integerMatrix]; exact lam_st c)
  choose r hr using fun (ι : Type) (_ : Fintype ι) (x : mo.M.Sub ι) => ex (X := A.bar v.p (mo.ε ι x) ⊔ Kw A ι v.p (av v) d) (by
      rw [← sup_eq_right.2 (window_le_auxSubobject A ι v.p (av v) d), ← sup_assoc]
      exact (T.L _).sup_mem (T.window_mem _ _ (A.bar_pure _ _).1.1) (weightedLattice_mem _ _ _ _ _))
    le_sup_right (sup_le (bar_o _) (weightedLattice_le_standardLattice _ _ _ _ _)) ((stable_at_prime_of_stable (stable_embedding mo x)).sup stable_weightedLattice)
  have rm : ∀ ι (_ : Fintype ι), Monotone (r ι ‹_›) := fun ι _ x y l => lam_le.1 (by
    rw [hr, hr]; exact sup_le_sup_right ((A.bar _).monotone (OrderHomClass.mono (mo.ε ι) l)) _)
  have rl : ∀ ι (_ : Fintype ι) x, lg (M := M) (r ι ‹_› x) = lg x := fun ι _ x => by
    have := df_bar (v := v) (d := d) dg (stable_embedding mo x)
    have g : (0 : ℝ) < card (B L) := Nat.cast_pos.2 card_pos
    have := lp v; have := lq v
    rw [df, bot_sup_eq, mo.length_eq_card_mul_length] at *
    rw [lM, hr, T.rel_sup_left, ‹ENNReal.toReal _ = _›, cw]; field_simp
  have lmp : ∀ {ι κ} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (𝓞 L)) x,
      lam ((r ι ‹_› x).map (θ.map ρ)) = (A.bar v.p (mo.ε ι x)).map (zM θ) ⊔ Kw A κ v.p (av v) d := fun θ x => by
    have := lam_map (D := D) (S := ⊥) θ
    rw [Sub.map_bot, lam_bot, lam_bot, eK, eK, restrictedMatrix_eq_integerMatrix] at this
    rw [lam_map, hr, eK, restrictedMatrix_eq_integerMatrix, Sub.map_sup, sup_assoc, ← this]
  have rp : ∀ {ι κ} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (𝓞 L)) x, (r ι ‹_› x).map (θ.map ρ) ≤ r κ ‹_› (x.map (up θ)) := fun θ x =>
    lam_le.1 (by rw [lmp, hr, ε_up]; exact sup_le_sup_right (A.bar_map _ _ _) _)
  have dd : ∀ {ι} [Fintype ι] {S S' : D.pp.Sub ι} {X Y}, S' ≤ S → lam S = X ⊔ Kw A ι v.p (av v) d → lam S' = Y ⊔ Kw A ι v.p (av v) d →
      lg (M := M) S - lg (M := M) S' = cw v d * df (av v) d X Y := fun {_ _ S S' X Y} l e e' => by
    rw [lM, lM, T.rel_add (lo S') (lam_le.2 l), ENNReal.toReal_add (fin_K (hi S) (lo S')) (fin_K (hi S') le_rfl), mul_add, add_sub_cancel_right,
      e, e', df, ← T.rel_sup_left (X ⊔ _), sup_assoc, sup_eq_right.2 (le_sup_right (a := Y)), T.rel_sup_left]
  exact ⟨{
    M := M
    mass := by
      have := rl Unit inferInstance ⊤
      rw [show r Unit inferInstance ⊤ = ⊤ from lam_inj (by
        rw [hr, TopHomClass.map_top, Arith.bar_top, lam_top, eA, sup_eq_left.2 (weightedLattice_le_standardLattice _ _ _ _ _)])] at this
      exact this.trans mo.mass
    α :=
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
        lg := fun g ι _ (x : D.pp.Sub ι) => (lM (ac g ι _ x)).trans (Eq.trans (by rw [ha, ← a.rel g _ (mC x) _ (kC ι), aK]) (lM x).symm) }
    r := fun ι _ => ⟨r ι _, rm ι _⟩
    preserves_length := rl
    r_map := rp
    r_act := fun ι _ g x => lam_inj (D := D) (S := r ι _ _) (S' := ac g ι _ (r ι _ x)) (by
      rw [ha, hr, hr, a.sup g _ (A.bar_pure _ _).1.1 _ (kC ι), aK, A.actT_bar, mo.ε_act])
    d_sup := fun ι _ x y => dd (S := r ι _ (x ⊔ y)) (S' := r ι _ x ⊔ r ι _ y) ((rm ι _).le_map_sup x y) (by rw [hr, SupHomClass.map_sup]) (by rw [lam_sup, hr, hr, ← sup_sup_distrib_right])
    d_map := fun θ x => dd (rp θ x) ((hr _ _ _).trans (by rw [ε_up])) (lmp θ x) }⟩
variable {mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf L)} (w : OneLevelWindow v d mo ρ) (dg : Degree A) (p : 0 < d)
theorem OneLevelWindow.top : w.r ι ⊤ = ⊤ := RkLat.eq_top_of_val (show lg ⊤ ≤ lg _ by rw [w.preserves_length, length_top_eq, length_top_eq, w.mass, mo.mass])
theorem OneLevelWindow.bot : w.r ι ⊥ = ⊥ := RkLat.eq_bot_of_val (show lg _ ≤ 0 by rw [w.preserves_length, length_bot₂])
include dg
theorem df_tau {P a} (t : Matrix (κ × B L) ι ℤ) {S : A.M.Sub ι} (h : A.Word S) :
    df a d (A.bar P (Arith.img t S)) ((A.bar P S).map t) ≤ A.tauAt P t S :=
  ENNReal.toReal_mono (Arith.tauAtE_ne_top P (dg.summable t S h)) ((A.pl P).T.rel_anti_right _ le_sup_left)
include kr p
theorem OneLevelWindow.low {x : mo.M.Sub Unit} (h : A.Word (mo.ε _ x)) {n} (l : n ≤ d) :
    (⊤ : w.M.Sub Unit).map (s1 (ρ (av v) ^ n)) ⊓ w.r _ x ≤ (w.r _ x).map (s1 (ρ (av v) ^ n)) ∧
      d * lg ((w.r _ x).map (s1 (ρ (av v) ^ n)) : w.M.Sub Unit) = (d - n : ℝ) * lg (w.r _ x) := by
  refine pure_of_length_lower_bounds (by rw [← map_pow, kr]; exact Ideal.pow_mem_pow (uf v).mem d) (fun n _ => ?_) p l
  obtain ⟨_, -, -, t⟩ := (uf v).tau
  have e : zM (s1 (av v ^ n)) = Gw.sc Unit (av v ^ n) := congrArg zM (by ext; simp)
  have a := (w.d_map (s1 (av v ^ n)) x).trans_le (mul_le_mul_of_nonneg_left (df_tau dg _ h) (levelWeight_nonneg v d))
  have c := mo.length_eq_card_mul_length _ (x.map (up (s1 (av v ^ n))))
  have g : (0 : ℝ) < card (B L) := Nat.cast_pos.2 card_pos
  have p' : (0 : ℝ) < d := Nat.cast_pos.2 p
  have := lp v; have := lq v
  rw [ε_up, e, img_sc (stable_embedding mo x) (pow_ne_zero n (uf v).ne), mo.length_eq_card_mul_length, mul_right_inj' g.ne'] at c
  rw [w.preserves_length, ← c, e, tau_pow dg (stable_embedding mo x) h _ (uf v).ne, eq_div_of_mul_eq (by positivity) (t dg (stable_embedding mo x) h).2, mo.length_eq_card_mul_length,
    diagonal_map (map_zero _), map_pow, show cw v d * _ = n * lg x / d from by unfold cw; field_simp, le_div_iff₀ p'] at a
  rw [w.preserves_length]; linarith
include s
omit dg p in
theorem exists_eq_unit_mul_uniformizer_pow (x : O) : ∃ n ≤ d, ∃ u : Oˣ, x = u * ρ (av v) ^ n := by
  obtain ⟨u, ⟨a, c, e⟩, g⟩ := (uf v).gen
  exact dec v.max s kr (uf v).mem (fun h => v.max.ne_top ((Ideal.eq_top_iff_one _).2
    (e ▸ add_mem (v.I.mul_mem_left _ h) (v.I.mul_mem_left _ v.mem)))) g x
theorem OneLevelWindow.pure_reduction_of_word {x : mo.M.Sub Unit} (h : A.Word (mo.ε _ x)) : Pur (w.r _ x) := pure_of_inf_le_map_pow (exists_eq_unit_mul_uniformizer_pow s kr) fun _ l => (w.low kr dg p h l).1
theorem OneLevelWindow.rk (θ : Matrix κ ι O) : lg ((⊤ : w.M.Sub ι).map θ : w.M.Sub κ) = Real.log (cr θ) / Real.log (Nat.card O) := by
  obtain ⟨u, ⟨a, c, e⟩, g⟩ := (uf v).gen
  have k := fun n => card_range_pow_mul_card_residue (n := n) v.max s kr (uf v).mem (fun h => v.max.ne_top ((Ideal.eq_top_iff_one _).2
    (e ▸ add_mem (v.I.mul_mem_left _ h) (v.I.mul_mem_left _ v.mem)))) g
  have q : 0 < Real.log (Nat.card (𝓞 L ⧸ v.I)) := lq v
  have q' : Nat.card (𝓞 L ⧸ v.I) ≠ 0 := fun z => by simp [z] at q
  have o := k d le_rfl
  rw [show ρ (av v) ^ d = 0 from by rw [← map_pow, kr]; exact Ideal.pow_mem_pow (uf v).mem d] at o
  simp only [zero_mul, Set.range_const, Nat.card_unique, one_mul] at o
  haveI : Finite O := Nat.finite_of_card_ne_zero (o ▸ pow_ne_zero _ q')
  refine length_map_eq_log_card_range_div (exists_eq_unit_mul_uniformizer_pow s kr) (fun n l => ?_) θ
  have p' : (0 : ℝ) < d := Nat.cast_pos.2 p
  have t := (w.low kr dg p (x := ⊤) (by rw [TopHomClass.map_top]; exact Word.top _) l).2
  have y := congrArg (fun m : ℕ => Real.log m) ((k n l).trans o.symm)
  rw [w.top, length_top_eq, w.mass] at t
  simp only [Nat.cast_mul, Nat.cast_pow] at y
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨_, 0, rfl⟩, inferInstance⟩)) (by positivity), Real.log_pow, Real.log_pow] at y
  rw [← o, Nat.cast_pow, Real.log_pow, eq_div_iff (by positivity), eq_sub_of_add_eq y, ← mul_assoc, mul_comm _ (d : ℝ), t]
  simp [sub_mul]
end Ww

end JetModuleSystems
