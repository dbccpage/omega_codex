import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RealTripod.Functor
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.MatrixAlgebra
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function
open RealPair (ix mid lowerShiftMatrix scal)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {D : Setting p} {S : D.K.Lev} {E : Scal O} {z : U₃ O D →ₐ[O] E.Λ} {n : ℕ}
  {o : Lo.TriangularComponentFamily D (2 * D.b) E.κ} {X : Set (WildPrime D.K)} {μ : WildPrime D.K → ℤ} {R R' : ArtinLocalAlgebra E.κ} {s : Fin 3 → R} {e : Bool} {P : Pl D (Fin 3) (n₃ D) R}

theorem toMat_one_add_lowM (ζ t : R) (s) : toMat s (1 + lowerShiftMatrix ζ (s * mid n t)) = scal n !![1, 0; ζ * ∏ j, s j, 1] := RealPair.matrix_ext_ix fun i a j b => by
  have := RealPair.halfIndex_cases i a; have := RealPair.halfIndex_cases j b
  have e : wt s (ix i a) (ix j b) * lowerShiftMatrix ζ (s * mid n t) (ix i a) (ix j b) = if a = b ∧ j < i then ζ * ∏ j, s j else 0 := by
    rw [lowerShiftMatrix, Matrix.of_apply, mul_ite, mul_zero]
    refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
    rw [mul_left_comm, wt, Finset.prod_filter, ← Finset.prod_mul_distrib]
    congr! 2 with e; split_ifs
    exacts [mul_one _, by simp [mid, show e.1 ≠ n by omega]]
  rw [toMat_apply, Matrix.add_apply, mul_add, e, ← toMat_apply, toMat_one, ← RealPair.scal_one]
  by_cases h : a = b <;> fin_cases i <;> fin_cases j <;> simp [scal, h]

theorem half_apply (P : Pl D Empty (n + n + 1) R) (v g a b i k) :
    P.half v g a b i k = toMat (update P.t ⟨n, by omega⟩ 1) (tr (up v.1) (P.c v g).y) (ix a i) (ix b k) := rfl
theorem map_half (f : R →ₐ[E.κ] R') (P : Pl D Empty (n + n + 1) R) (v g a b i k) : f (P.half v g a b i k) = (P.map f).half v g a b i k := by
  rw [half_apply, half_apply]
  refine (congrFun₂ (map_toMat _ f.toRingHom _) _ _).trans ?_
  rw [comp_update, map_one]; cases up v.1 <;> rfl

theorem summandIndex_halfIndex (a i) : ab D (ix a i) = vx D a.castSucc i := Fin.ext (RealPair.halfIndex_val a i)
theorem ab_ne (x i) : ab D x ≠ vx D 2 i := Fin.ne_of_val_ne (by simp; omega)
theorem ab_bij : Bijective (Sum.elim (ab D) (vx D 2)) := (Fintype.bijective_iff_injective_and_card _).2
  ⟨.sumElim (fun _ _ e => Fin.ext (congrArg Fin.val e :)) (fun _ _ e => (vx_eq_vx_iff.1 e).2) ab_ne, by simp [n₃]; omega⟩
theorem sIx_mem (a) : sIx D a ∈ Q₂ D := by fin_cases a <;> simp [sIx, Q₂]
theorem inl_off {j : Fin (n₃ D)} (a : j.1 ≠ 2 * D.b) (b : j.1 ≠ 4 * D.b + 1) : .inl j ∉ Set.range (sIx D) := by simp [sIx, Fin.ext_iff, a, b]
theorem isFigure_summand : IsFigure (d₃ D) (Q₂ D) {sIx D 2} (ab D) := isFigure_ab rfl (Set.singleton_subset_iff.2 (sIx_mem 2))
theorem isFig_vx_two : IsFigure (d₃ D) (Q₂ D) {sIx D 2} (vx D 2) := isFigure_vx rfl (Set.singleton_subset_iff.2 (sIx_mem 2))
theorem le₃ : 0 + (2 * D.b + 2 * D.b + 1) ≤ n₃ D := by unfold n₃; omega

variable (z R) in
def tI (j : Fin (2 * D.b + 2 * D.b + 1)) : R := algebraMap E.κ R (un z (.inl (Summands₂.ed le₃ j)))
variable (z R) in
def cJ : Tay E (U₃ O D) R := ⟨(IsScalarTower.toAlgHom O E.Λ R).comp z, z, fun _ => Lat.r_const _, 1, Submodule.fg_unit 1, fun _ => Submodule.algebraMap_mem _⟩

theorem mon_par (x y) : mon (d₃ D) (Q₂ D)ᶜ (par (un z) s) x y = algebraMap E.κ R (un z (.inr 0) ^ d₃ D 0 x y * un z (.inr 2) ^ d₃ D 2 x y).1 := by
  rw [mon₂, par_off (by simp [sIx]), par_off (by simp [sIx])]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]; rfl

theorem figureParam_C : figureParam (d₃ D) (Q₂ D) (vx D 2) (par (un z) 0) = figureParam (d₃ D) (Q₂ D) (vx D 2) (par (un z) s) := funext fun j => by
  obtain ⟨k, e⟩ : ∃ k : Fin (n₃ D), k.1 = 2 * (2 * D.b + 1) + j := ⟨⟨2 * (2 * D.b + 1) + j, by unfold n₃; omega⟩, rfl⟩
  simp only [figureParam_vx (a := 2) _ e, par_off (inl_off (j := k) (by omega) (by omega))]

variable [IsScal p O] (sh : Shape μ z)
include sh
theorem prm_cJ_sol_eq_par : parameters₂ (cJ z R).sol = par (un z) 0 := by rw [par_zero sh]; ext (_ | _) <;> rfl

theorem figureParam_par : figureParam (d₃ D) (Q₂ D) (ab D) (par (un z) s) = tI z R * mid _ (s 0 * s 1) := funext fun j => by
  rw [figureParam_ab _ (j' := Summands₂.ed le₃ j) (zero_add _), Pi.mul_apply, tI, mid]
  split_ifs with h
  · rw [show Sum.inl (Summands₂.ed le₃ j) = sIx D 0 from congrArg Sum.inl (Fin.ext ((zero_add _).trans h)), show Sum.inr 1 = sIx D 1 from rfl]
    simp [par_s sh, un_sIx_eq_one sh]
  · rw [par_off (inl_off (by simpa) (by simp; omega))]

theorem update_tI_mul_mid (t t' h) : update (tI z R * mid _ t) ⟨2 * D.b, h⟩ t' = tI z R * mid _ t' := funext fun j => by
  by_cases h : j.1 = 2 * D.b <;> simp [update_apply, Fin.ext_iff, h, mid]
  simp [tI, show Sum.inl (Summands₂.ed le₃ j) = sIx D 0 from congrArg Sum.inl (Fin.ext ((zero_add _).trans h)), un_sIx_eq_one sh]

theorem figure_ab_t_eq (h : parameters₂ P = par (un z) s) : (figureAux (d₃ D) (Q₂ D) (ab D) P).t = tI z R * mid _ (s 0 * s 1) := by rw [← figureParam_par sh, ← h]; rfl
theorem update_one (h : parameters₂ P = par (un z) s) (l) : update (figureAux (d₃ D) (Q₂ D) (ab D) P).t ⟨2 * D.b, l⟩ 1 = tI z R := by
  rw [figure_ab_t_eq sh h, update_tI_mul_mid sh]; ext; simp [mid]

theorem toMat_tr_figureMatrix_eq_bl (y a b i k) :
    toMat (tI z R) (tr e (figureMatrix (d₃ D) (Q₂ D) (ab D) (par (un z) s) y)) (ix a i) (ix b k) = bl (un z) e i k y a.castSucc b.castSucc := by
  rw [scaledBlock_apply, ← summandIndex_halfIndex, ← summandIndex_halfIndex]
  generalize ix a i = v, ix b k = w
  have this (τ) : tr e (figureMatrix (d₃ D) (Q₂ D) (ab D) τ y) v w = mon (d₃ D) (Q₂ D)ᶜ τ (ab D v) (ab D w) * tr e y (ab D v) (ab D w) := by
    cases e
    swap; rfl
    rw [mon₂, Nat.dist_comm, if_congr eq_comm rfl rfl, ← mon₂]; rfl
  rw [toMat_apply, this, mon_par, Algebra.smul_def, ← mul_assoc, sc, Fintype.prod_sum_type, map_mul, map_prod]
  congr 2
  · refine Summands₂.prod_eq_prod_of_eq_one_off_block le₃ (fun j h => ?_) fun j => ?_
    · simp [ex, show ¬ j.1 < v.1 by omega]
    · simp [ex, tI, apply_ite (algebraMap E.κ R)]
  · simp [Fin.prod_univ_three, ex, show un z (.inr 1) = 1 from un_sIx_eq_one sh 1]

theorem fig_half_eq_bl (h : parameters₂ P = par (un z) s) (v g a b i k) :
    (figureAux (d₃ D) (Q₂ D) (ab D) P).half v g a b i k = bl (un z) (up v.1) i k (P.c v g).y a.castSucc b.castSucc := by
  rw [half_apply, update_one sh h, ← toMat_tr_figureMatrix_eq_bl (s := s) sh, ← h]; rfl

theorem figureMatrix_tn_low (ζ t) : figureMatrix (d₃ D) (Q₂ D) (ab D) (par (un z) s) (tn (un z) e 1 (low ![ζ * ∏ j, tI z R j, 0, 0])) = tr e (1 + lowerShiftMatrix ζ (tI z R * mid _ t)) := by
  refine (tr_tr (e := e) _).symm.trans (congrArg _ (RealPair.matrix_ext_ix fun a i b k => ?_))
  have u : IsUnit (wt (tI z R) (ix a i) (ix b k)) := IsUnit.prod_univ_iff.2 fun j => by split; exacts [(Units.isUnit _).map _, isUnit_one]
  rw [← u.mul_right_inj, ← toMat_apply, ← toMat_apply, toMat_tr_figureMatrix_eq_bl sh, toMat_one_add_lowM, bl_tn_eq_smul]
  clear u; by_cases h : i = k <;> fin_cases a <;> fin_cases b <;> simp [scal, h, low, Matrix.one_apply]

theorem fig_turn_comm {m} (h : parameters₂ P = par (un z) s) (l : P.toLoc = loc z o s m) (s₂ : s 2 = 0) (le : X ⊆ DistinguishedWildPrimes D) (ζ) :
    figureAux (d₃ D) (Q₂ D) (ab D) (turn z X s ![ζ * ∏ j, tI z R j, 0, 0] P) = (figureAux (d₃ D) (Q₂ D) (ab D) P).turn ζ := by
  have mul := isFigure_summand.mul (t := par (un z) s ∘ .inl) (l := par (un z) s ∘ .inr)
  rw [Sum.elim_comp_inl_inr] at mul
  replace mul := mul (by rintro _ rfl; rw [par_s sh, s₂])
  have mk (a : R) (v) : mask X ![a, 0, 0] v = ![if v ∈ DistinguishedWildPrimes D then a else 0, 0, 0] := ite_eq_right_iff.2 fun m => by rw [if_pos (le m)]; try rfl
  have F (ζ v) : figureMatrix (d₃ D) (Q₂ D) (ab D) (par (un z) s) (fr z X s ![ζ * ∏ j, tI z R j, 0, 0] v) =
      turnMat D (if up v.1 then ζ else -ζ) (figureParam (d₃ D) (Q₂ D) (ab D) (par (un z) s)) v := by
    rw [fr, mk, RealPair.turnMat_eq, figureParam_par sh]
    by_cases m : v ∈ DistinguishedWildPrimes D
    · rw [if_pos m, if_pos m]; refine .trans ?_ (figureMatrix_tn_low (s := s) (e := up v.1) sh _ _)
      cases up v.1 <;> simp [oneTensorSwitch, Form.lowInv]
    · rw [if_neg m, if_neg m, show ![(0 : R), 0, 0] = 0 by simp, low_zero, lowInv_zero, oneTensorSwitch_one, isFigure_summand.one]
  have G (a : R) (v) : rf z X s ![a, 0, 0] v = fr z X s ![-a, 0, 0] v := by rw [rf, fr, mk, mk]; split <;> simp [Form.lowInv]
  have h' (n) : parameters₂ (turn z X s n P) = par (un z) s := h
  refine Pl.ext rfl (funext₃ fun v g x => ?_) rfl ?_ rfl rfl ?_ rfl rfl
  rotate_left
  iterate 2 simp only [figureAux, h', h]; simp only [Pl.push, Pl.turn, turn, mu, mul, G, ← neg_mul, F]
  show P.δ v g (ab D x) = P.δ v g (ab D (if v ∈ DistinguishedWildPrimes D then RankInduction₂.sh _ x else x))
  split; swap; rfl
  obtain ⟨a, i, rfl⟩ := RealPair.exists_ix_eq x
  have k (a) : P.δ v g (ab D (ix a i)) = top z v g i i • 1 := by
    rw [l, summandIndex_halfIndex]
    refine (congrArg (algebraMap E.Λ R) (sh.flag.chr v g _)).symm.trans ((scaledBlock_diag (y := cs z R v g) (un z) (up v.1)).symm.trans ?_)
    rw [cs_eq sh, bl_tn_eq_smul]; fin_cases a <;> rfl
  rw [k, ← k (a + 1)]
  refine congrArg _ (congrArg _ (Fin.ext ?_))
  have := RealPair.halfIndex_cases (a + 1) i
  rw [RankInduction₂.sh, Fin.val_ofNat]
  obtain h | h := RealPair.halfIndex_cases a i
  exacts [by rw [Nat.mod_eq_of_lt] <;> omega, by rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega]

theorem splitAt : SplitAt (ab D) ((u₃ O D).map z).toLoc := fun v g x y m => by
  obtain ⟨k | k, rfl⟩ := ab_bij.2 y
  · exact (m ⟨k, rfl⟩).elim
  obtain ⟨a, i, rfl⟩ := RealPair.exists_ix_eq x
  rw [summandIndex_halfIndex]; exact ⟨(sh.c ..).trans (if_neg a.castSucc_ne_last), (sh.c ..).trans (if_neg a.castSucc_ne_last.symm)⟩

theorem loc_eq {m : Mat 1 R} (h : parameters₂ P = par (un z) s) (ce : ∀ v g, (P.c v g).e = 0) (sp : SplitAt (ab D) P.toLoc)
    (C : (figureAux (d₃ D) (Q₂ D) (vx D 2) P).toLoc = (figureAux (d₃ D) (Q₂ D) (vx D 2) (cJ z R).sol).toLoc)
    (pa : (figureAux (d₃ D) (Q₂ D) (ab D) P).toPar = (figureAux (d₃ D) (Q₂ D) (ab D) (cJ z R).sol).toPar)
    (ha : ∀ v g a b i k, (figureAux (d₃ D) (Q₂ D) (ab D) P).half v g a b i k = (figureAux (d₃ D) (Q₂ D) (ab D) (cJ z R).sol).half v g a b i k + o v g i k • m a b) :
    P.toLoc = loc z o s (pad m) := by
  simp only [fig_half_eq_bl sh h, fig_half_eq_bl sh (prm_cJ_sol_eq_par sh)] at ha
  refine Loc.ext ((congrArg Par.w pa).trans ((congrArg (algebraMap E.Λ R) sh.flag.w).trans (map_zero _))) (funext₃ fun v g x => ?_)
    (congrArg (· ∘ Sum.inl) h) (funext₂ fun v g => El.ext (eq_of_forall_bl_eq (un z) (up v.1) fun i k => ?_) (ce v g))
  · obtain ⟨k | k, rfl⟩ := ab_bij.2 x
    exacts [congrArg (·.δ v g k) pa, congrArg (·.δ v g k) C]
  have x (a : Fin 2) (i k) : (P.c v g).y (vx D a.castSucc i) (vx D 2 k) = cs z R v g (vx D a.castSucc i) (vx D 2 k) ∧
      (P.c v g).y (vx D 2 k) (vx D a.castSucc i) = cs z R v g (vx D 2 k) (vx D a.castSucc i) := by
    have n : vx D 2 k ∉ Set.range (ab D) := fun ⟨_, e⟩ => ab_ne _ _ e
    have t {a : R} {b : E.Λ} (h : a = 0) (k : b = 0) : a = algebraMap _ _ b := by rw [h, k, map_zero]
    rw [← summandIndex_halfIndex]; exact ⟨t (sp v g _ _ n).1 (splitAt sh v g _ _ n).1, t (sp v g _ _ n).2 (splitAt sh v g _ _ n).2⟩
  have y (i k) : (P.c v g).y (vx D 2 i) (vx D 2 k) = cs z R v g (vx D 2 i) (vx D 2 k) := by
    have := congrArg (fun P => (P.c v g).y i k) C
    simp only [figureAux, Pl.push, figureMatrix, Matrix.of_apply, h, prm_cJ_sol_eq_par sh, mon_par] at this
    exact ((Units.isUnit _).map (algebraMap E.κ R)).mul_left_cancel this
  have w : ∀ a, pad m a 2 = 0 ∧ pad m 2 a = 0 := by simp [Fin.forall_fin_succ, pad]
  have c : ∀ a : Fin 3, (∃ b : Fin 2, b.castSucc = a) ∨ a = 2 := by decide
  ext a b
  simp only [loc, cm, map_add, bl_tn_eq_smul, Matrix.add_apply, Matrix.smul_apply]
  obtain ⟨a, rfl⟩ | rfl := c a <;> obtain ⟨b, rfl⟩ | rfl := c b
  · rw [ha, pad_castSucc]; rfl
  all_goals cases up v.1 <;> simp [w, scaledBlock_apply, tr, x, y]

theorem Pt.summand {G G₂} (r : IsRatio S z G G₂) (y : Pt S z o R') (u : Upper y.m) (s₂ : y.s 2 = 0) {j : R →ₐ[E.κ] R'} (inj : Injective j) {x : Tay E _ R}
    (e : y.jet.comp (leg O D (ab D)) = x.map j) : At S 0 (z.comp (leg O D (ab D))) x ∧ G R' y.jet = j (G₂ R x) := by
  have a := y.isAt sh u
  have s := (y.parameters_jet_sIx sh 2).trans s₂
  suffices k : At S 0 (z.comp (leg O D (ab D))) x from ⟨k, by rw [r.c _ a s, e, r.nat₂ j x k]⟩
  have f (b) : j (x.f b) = y.jet.f (leg O D (ab D) b) := congrArg (·.f b) e.symm
  refine ⟨(congrArg Tay.pt e).symm.trans (by rw [Tay.comp_pt, y.pt]), fun b m => (map_eq_zero_iff j inj).1 ((f b).trans ?_), fun v g i => inj ?_⟩
  · exact (fl_le_ker_iff (Z := {sIx D 2}) y.jet.f).2 ⟨y.mem, by rintro _ rfl; exact s, ((fl_le_ker_iff _).1 a.mem).2.2⟩ (isFigure_summand.fl_le_comap_figureAlgHom (π := 1) (fun _ _ h => h) m)
  have k : leg O D (ab D) ((uP O D Empty _).δ v g i) = (u₃ O D).δ v g (ab D i) := congrArg (·.δ v g i) (isFigure_summand.map_eq (.id O _))
  refine (f _).trans (.trans ?_ (j.commutes _).symm)
  rw [AlgHom.comp_apply, k]; exact a.δ v g _

end ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
