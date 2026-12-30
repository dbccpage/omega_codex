import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.IndexFormula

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
variable {A : Arith} {L O ι κ γ : Type} [Field L] [NumberField L] [CommRing O] [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq γ] {P : Nat.Primes} {d : ℕ}
theorem pi_bd {M : FiniteLengthSystem.{0} O} (t : Matrix κ ι O) (X : M.Sub ι) : (Sub.pi fun _ : γ => X).map (blockDiagonal fun _ => t) = Sub.pi fun _ => X.map t := by
  have e : ∀ (x : ι × γ → M.W) c, (fun k => act M.W (blockDiagonal fun _ => t) x (k, c)) = act M.W t fun i => x (i, c) := fun x c => by
    ext k; simp [act_apply, blockDiagonal_apply, Fintype.sum_prod_type, ite_smul]
  refine Sub.ext fun y => Iff.trans ⟨?_, fun h => ?_⟩ Sub.mem_pi.symm
  · rintro ⟨x, hx, rfl⟩ c
    exact ⟨_, Sub.mem_pi.1 hx c, (e x c).symm⟩
  · choose z hz ez using h
    exact ⟨fun p => z p.2 p.1, Sub.mem_pi.2 hz, funext fun p => congrFun ((e (fun p => z p.2 p.1) p.2).trans (ez p.2)) p.1⟩
abbrev el (y : ι × B L → ℤ) (i : ι) : 𝓞 L := ∑ c, y (i, c) • RingOfIntegers.basis L c
theorem basisMatrix_mulVec_intCast (ρ : 𝓞 L →+* O) (y : ι × B L → ℤ) (i) : (eL ρ ι *ᵥ fun q => (y q : O)) i = ρ (el y i) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, eL, mul_comm]
theorem sc_vec (a : 𝓞 L) (y : ι × B L → ℤ) (p) : (Gw.sc ι a *ᵥ y) p = (RingOfIntegers.basis L).repr (a * el y p.1) p.2 := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p.1 (fun j _ n => by simp [Gw.sc, zM, n.symm]) (by simp), Finset.mul_sum, map_sum,
    Finsupp.finset_sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [mul_smul_comm, map_smul]; simp [Gw.sc, zM, mul_comm]
theorem dvd_iff (q : ℕ) (x : 𝓞 L) : (q : 𝓞 L) ∣ x ↔ ∀ c, ((RingOfIntegers.basis L).repr x c : ZMod q) = 0 := ⟨by
  rintro ⟨y, rfl⟩ c
  rw [← nsmul_eq_mul, map_nsmul]; simp, fun h => by
  rw [← (RingOfIntegers.basis L).sum_repr x]
  refine Finset.dvd_sum fun c _ => ?_
  rw [zsmul_eq_mul]
  exact Dvd.dvd.mul_right (by exact_mod_cast Int.cast_dvd_cast (α := 𝓞 L) _ _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (h c))) _⟩
omit [Fintype κ] in
theorem cast_vec (R : Type) [CommRing R] (t : Matrix κ ι ℤ) (y : ι → ℤ) (k) : (intCastMatrix₂ R t *ᵥ fun i => (y i : R)) k = ((t *ᵥ y) k : ℤ) := by
  simp [mulVec, dotProduct, intCastMatrix₂]
theorem z_st {M : FiniteLengthSystem.{0} O} {α : FiniteLengthSystem.Act (GG Name) M} (w : W0 A P d α) {S : A.M.Sub (ι × B L)} (s : Stable S) (a : 𝓞 L) :
    (w.z _ S).map (intCastMatrix₂ O (Gw.sc ι a)) ≤ w.z _ S := (w.z_map _ S).trans ((w.z _).monotone (by rw [Arith.img, sc_cast]; exact s _))
theorem lip_map {M : FiniteLengthSystem.{0} O} {z : A.M.Sub ι → M.Sub ι} (h : Monotone z) (l : ∀ S, lg (z S) = lg S) (t : Matrix κ ι O) (S S') :
    lg ((z S).map t : M.Sub κ) ≤ lg ((z S').map t : M.Sub κ) + 1 * d1 S S' := by
  rw [one_mul, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans ((abs_val_sub_le (L := M.Sub κ) _ _).trans ((d1_map _ _ _).trans (d1_map_le h l _ _)))
variable [Algebra (ZMod (P.1 ^ d)) O] (β : Module.Basis γ (ZMod (P.1 ^ d)) O) {M : FiniteLengthSystem.{0} (ZMod (P.1 ^ d))} {α : FiniteLengthSystem.Act (GG Name) M}
theorem window_place_log_card_identity (w : W0 A P d α) (dg : Degree A) (p : 0 < d) {ρ : 𝓞 L →+* O} (h : Fr (P.1 ^ d) ρ) {S : A.M.Sub (ι × B L)} (s : Stable S) (o : A.Word S) :
    lg (Ov.ep ((bc β (w.z _ S)).map (eL ρ ι))) * (d * (Real.log P.1 * card (B L))) = Real.log (Nat.card O) * lg S := by
  obtain ⟨a, a', e₀, dv, ⟨u, e₁⟩, n, n', t⟩ := tau_fr (ι := ι) dg h p
  obtain ⟨t₁, t₂⟩ := t S s o
  obtain ⟨z, -, m, b, sp, ind⟩ := h
  let E : Matrix (ι × γ) ((ι × B L) × Fin m) (ZMod (P.1 ^ d)) := fun p q => co β (b q.2 • eL ρ ι) p q.1
  have e : Ov.ep ((bc β (w.z _ S)).map (eL ρ ι)) = (Sub.pi fun _ => w.z _ S).map E := le_antisymm (baseChange_map_le_of_forall β fun y => by
    obtain ⟨c, rfl⟩ := sp y
    rw [show co β _ = E * Matrix.of fun (x : (ι × B L) × Fin m) (q : ι × B L) => intCastMatrix₂ (ZMod (P.1 ^ d)) (Gw.sc ι (c x.2)) x.1 q from ?_, ← Sub.map_map]
    · exact Sub.map_mono _ (map_le_pi fun k => z_st w s (c k))
    ext x q
    rw [mul_apply, Fintype.sum_prod_type_right, co, Finset.sum_smul, Matrix.sum_apply, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ => Eq.symm ((co_vec β (b k • eL ρ ι) (fun i => (Gw.sc ι (c k) i q : ℤ)) x).trans ?_)
    have := congrFun₂ (evalMatrix_mul_castMatrix ρ (diagonal fun _ : ι => c k)) x.1 q
    rw [diagonal_map (map_zero _), diagonal_mul] at this
    simp only [map_intCast, smul_mulVec, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_comm (ρ _), mul_assoc, ← this]; rfl) (pi_map_le fun k => map_coords_le_baseChange_map β _ (b k) _)
  have k : ∀ y, E *ᵥ y = 0 ↔ (blockDiagonal fun _ : Fin m => intCastMatrix₂ (ZMod (P.1 ^ d)) (Gw.sc ι a')) *ᵥ y = 0 := fun y => by
    obtain ⟨y, rfl⟩ := (ZMod.intCast_surjective (n := P.1 ^ d)).comp_left y
    have k₁ : ∀ x, (E *ᵥ (Int.cast ∘ y)) x = β.repr (∑ k, ρ (el (fun q => y (q, k)) x.1) * b k) x.2 := fun x => by
      rw [mulVec, dotProduct, Fintype.sum_prod_type_right, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun k _ => (co_vec β (b k • eL ρ ι) (fun i => (y (i, k) : ℤ)) x).trans ?_
      simp only [map_intCast, smul_mulVec, Pi.smul_apply, smul_eq_mul, basisMatrix_mulVec_intCast, mul_comm]
    have k₂ : ∀ x, ((blockDiagonal fun _ : Fin m => intCastMatrix₂ (ZMod (P.1 ^ d)) (Gw.sc ι a')) *ᵥ (Int.cast ∘ y)) x =
        ((RingOfIntegers.basis L).repr (a' * el (fun q => y (q, x.2)) x.1.1) x.1.2 : ℤ) := fun x => by
      rw [← sc_vec, ← cast_vec, mulVec, dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => by simp [blockDiagonal_apply]
    refine ⟨fun h => funext fun x => (k₂ x).trans ((dvd_iff _ _).1 (dv _ (ind (fun k => el (fun q => y (q, k)) x.1.1) (β.repr.map_eq_zero_iff.1 (Finsupp.ext fun c =>
      (k₁ (x.1.1, c)).symm.trans (congrFun h _))) x.2)) _), fun h => funext fun x => (k₁ x).trans ?_⟩
    rw [Finset.sum_eq_zero fun k _ => ?_]
    · simp
    have := map_dvd ρ ((dvd_iff _ (a' * el (fun q => y (q, k)) x.1)).2 fun c => (k₂ ((x.1, c), k)).symm.trans (congrFun h _))
    rw [z, map_mul, e₀, one_mul, zero_dvd_iff] at this
    rw [this, zero_mul]
  have l₁ := w.d_map (Gw.sc ι a) S o
  have l₂ := w.d_map (Gw.sc ι a') S o
  have l₃ := length_eq_map_add_ker (intCastMatrix₂ _ (Gw.sc ι a')) (w.z _ S)
  have l₄ := mul_le_mul_of_nonneg_left (sub_length_mono (le_inf (z_st w s a) (Sub.map_le_iff.1 (show _ ≤ ⊥ by
    rw [Sub.map_map, ← cast_mul, ← Gw.sc_mul, e₁, Gw.sc_mul, sc_nat, cast_mul, castMatrix_smul_one, Int.cast_natCast, ZMod.natCast_self, zero_smul, Matrix.zero_mul]
    exact (Sub.map_zero_matrix _).le) : _ ≤ Sub.comap (intCastMatrix₂ _ (Gw.sc ι a')) ⊥))) (Nat.cast_nonneg (α := ℝ) d)
  rw [img_sc s n] at l₁
  rw [img_sc s n'] at l₂
  rw [w.length_z] at l₃
  have l₅ := congrArg ((d : ℝ) * ·) l₃
  rw [e, le_antisymm (length_map_le_of_ker_le (length_map_top_eq_log_div p w) (fun y => (k y).2) _) (length_map_le_of_ker_le (length_map_top_eq_log_div p w) (fun y => (k y).1) _), pi_bd, length_pi₂, MumfordTateTateForms.LU.card_eq_card_quotient_ker_pow sp ind,
    Nat.cast_pow, Real.log_pow, mul_assoc, ← t₂, show A.tauAt P (Gw.sc ι a) S = d * lg ((w.z _ S).map (intCastMatrix₂ _ (Gw.sc ι a')) : M.Sub _) by linarith]
  simp; ring
end LowDistanceReduction
open LowDistanceReduction
theorem window_at_one_level : WindowFirstProperty := fun A dg P d O _ p _ ⟨z, _, n, b, sp, ind⟩ kr => by
  haveI : NeZero (P.1 ^ d) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  haveI := Fact.mk P.2
  have z' : ((P.1 ^ d : ℕ) : O) = 0 := by simpa using z
  haveI : CharP O (P.1 ^ d) := ⟨fun a => ⟨fun h => by exact_mod_cast kr a (by simpa using h), fun ⟨c, e⟩ => by rw [e, Nat.cast_mul, z', zero_mul]⟩⟩
  letI := ZMod.algebra O (P.1 ^ d)
  let β : Module.Basis (Fin n) (ZMod (P.1 ^ d)) O := .mk (v := b) (Fintype.linearIndependent_iff.2 fun g h i => by
    obtain ⟨y, rfl⟩ := (ZMod.intCast_surjective (n := P.1 ^ d)).comp_left g
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast kr _ (ind y (by simpa [Algebra.smul_def] using h) i))) fun y _ => by
    obtain ⟨a, rfl⟩ := sp y
    exact Submodule.sum_mem _ fun i _ => by
      simpa using zsmul_mem (Submodule.subset_span (R := ZMod (P.1 ^ d)) (Set.mem_range_self (f := b) i)) (a i)
  haveI := β.index_nonempty
  have g : (0 : ℝ) < card (Fin n) := Nat.cast_pos.2 card_pos
  have p' : (0 : ℝ) < d := Nat.cast_pos.2 p
  have q : 0 < Real.log P.1 := Real.log_pos (by exact_mod_cast P.2.one_lt)
  have c : Real.log (Nat.card O) = card (Fin n) * (d * Real.log P.1) := by
    rw [Nat.card_congr β.equivFun.toEquiv]; simp
  obtain ⟨M, α, ⟨w⟩⟩ := ex_w0 P d dg p
  have bl : ∀ {ι} [Fintype ι] (X : M.Sub ι), lg (M := Ov.L M (rr β)) (bc β X) = lg X := fun X => Ov.length_eq_of_underlyingSub (by rw [baseChange_eq_pi, length_pi₂]; simp)
  have bm : ∀ {ι} [Fintype ι] {X Y : M.Sub ι}, X ≤ Y → bc β X ≤ bc β Y := fun l => Ov.underlyingSub_le_iff.1 (by rw [baseChange_eq_pi, baseChange_eq_pi]; exact Sub.pi_mono fun _ => l)
  have cm : ∀ {ι κ} [Fintype ι] [Fintype κ] (θ : Matrix κ ι ℤ) (X : M.Sub ι), (bc β X).map (intCastMatrix₂ O θ) = bc β (X.map (intCastMatrix₂ _ θ)) := fun θ X => by
    rw [← baseChange_map_submodule]; congr 1; ext; simp [intCastMatrix₂]
  have tp : ∀ ι [Fintype ι], Ov.ep (⊤ : (Ov.P M (rr β)).Sub ι) = ⊤ := fun ι _ => (Ov.ε ι).map_top'
  refine ⟨Ov.L M (rr β), Ov.act' _ α, ⟨{
    mass := Ov.mass_L.trans w.mass
    z := fun ι _ => ⟨fun S => bc β (w.z ι S), fun _ _ l => bm ((w.z ι).monotone l)⟩
    length_z := fun ι _ S => (bl _).trans (w.length_z ι S)
    z_map := fun θ S => (cm θ _).trans_le (bm (w.z_map θ S))
    z_act := fun ι _ g S => Ov.underlyingSub_injective ((baseChange_eq_pi β _).trans (Eq.symm ((Ov.underlying_groupAction α g _).trans ((congrArg _ (baseChange_eq_pi β _)).trans
      ((Hom.app_pi _ _).trans (congrArg _ (funext fun _ => (w.z_act ι g S).symm)))))))
    d_map := fun θ S o => le_of_eq_of_le (congrArg (fun y => (d : ℝ) * (_ - y)) ((congrArg _ (cm θ _)).trans (bl _))) (w.d_map θ S o)
    fin := .of_equiv _ β.equivFun.toEquiv.symm
    pur := fun U o ι κ _ _ θ => Ov.underlyingSub_injective ((Ov.underlying_map_matrix θ _).trans ((congrArg _ (baseChange_pow_submodule β _)).trans ((pure_of_word w p o _ _ _).trans (Eq.symm
      (((Ov.ε κ).map_inf' _ _).trans (congrArg₂ _ ((Ov.underlying_map_matrix θ _).trans (congrArg _ (tp ι))) (baseChange_pow_submodule β _)))))))
    rk := fun θ => Ov.length_eq_of_underlyingSub ((congrArg lg ((Ov.underlying_map_matrix θ _).trans (congrArg _ (tp _)))).trans (by
      rw [length_map_top_eq_log_div p w, imageLength_restrictScalars_eq, c, cr]; field_simp))
    ker := fun {ι κ _ _} u a S o h => ?_
    plc := fun {L ι _ _ _} ρ S f s => ?_ }⟩⟩
  · choose u' hu using fun i => h (Pi.single i (P.1 ^ d : ℕ)) (by
      rw [show (fun j => ((Pi.single i ((P.1 ^ d : ℕ) : ℤ) : ι → ℤ) j : O)) = 0 from funext fun j => by
        rw [Pi.single_apply]; split_ifs; exacts [(Int.cast_natCast _).trans z', Int.cast_zero], mulVec_zero])
    have e : u * (Matrix.of u')ᵀ = ((P.1 ^ d : ℕ) : ℤ) • 1 := by
      ext i j
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact (congrFun (hu j) i).symm.trans (Pi.single_apply _ _ _)
    have e' : (Matrix.of u')ᵀ * u = ((P.1 ^ d : ℕ) : ℤ) • 1 := by
      have q0 : ((P.1 ^ d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
      change intCastMatrix₂ ℚ _ = intCastMatrix₂ ℚ _
      rw [cast_mul, castMatrix_smul_one, Int.cast_natCast, ← inv_smul_eq_iff₀ q0, ← Matrix.smul_mul, mul_eq_one_comm, Matrix.mul_smul, ← cast_mul, e, castMatrix_smul_one,
        Int.cast_natCast, inv_smul_smul₀ q0]
    have t := fun l => tau_two dg (NeZero.ne _) e o l
    have l₁ := w.d_map (Matrix.of u')ᵀ S o
    have l₂ := (length_map_le_of_ker_le (length_map_top_eq_log_div p w) (a := co β ((1 : O) • a)) (u := intCastMatrix₂ _ (Matrix.of u')ᵀ) (fun y k => by
      obtain ⟨y, rfl⟩ := (ZMod.intCast_surjective (n := P.1 ^ d)).comp_left y
      obtain ⟨y', rfl⟩ := h y (funext fun i => β.repr.map_eq_zero_iff.1 (Finsupp.ext fun c => by
        simpa using (co_vec β ((1 : O) • a) (Int.cast ∘ y) (i, c)).symm.trans (congrFun k _)))
      refine funext fun i => (cast_vec _ _ _ i).trans ?_
      rw [mulVec_mulVec, e', smul_mulVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]; rfl) _).trans
      ((sub_length_mono (map_coords_le_baseChange_map β a 1 (w.z ι S))).trans_eq (Ov.length_underlying _))
    have t₁ := (t P).2
    rw [padicValNat.prime_pow] at t₁
    rw [(t P).1] at l₁
    rw [Arith.tau, tsum_eq_single P fun l hl => by
      have := (t l).2
      rw [padicValNat.eq_zero_of_not_dvd fun d => hl (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.2 P.2).1 (l.2.dvd_of_dvd_pow d))),
        Nat.cast_zero, zero_mul] at this
      rw [le_antisymm (by linarith [PeriodBoundJetGap.Gq.tauAt_nonneg l (Matrix.of u')ᵀ S]) (PeriodBoundJetGap.Gq.tauAt_nonneg l u _), mul_zero], c]
    refine (mul_le_mul_of_nonneg_left (le_trans (by linarith) (mul_le_mul_of_nonneg_left l₂ p'.le)) q.le).trans_eq ?_
    exact (show ∀ x : ℝ, Real.log P.1 * (d * (card (Fin n) * x)) = card (Fin n) * (d * Real.log P.1) * x from fun _ => by ring) _
  · have g' : (0 : ℝ) < card (B L) := Nat.cast_pos.2 card_pos
    refine (congrArg _ (by_dense dg (f := fun S => lg (M := Ov.L M (rr β)) ((bc β (w.z _ S)).map (eL ρ ι))) (c := 1) (m := (card (B L) : ℝ)⁻¹)
      (fun S S' => ?_) (fun S s o => Ov.length_eq_of_underlyingSub ?_) s)).trans (mul_inv_cancel_left₀ g'.ne' _)
    · exact lip_map (M := Ov.L M (rr β)) (z := fun S => bc β (w.z _ S)) (fun _ _ l => bm ((w.z _).monotone l)) (fun S => (bl _).trans (w.length_z _ S)) _ _ _
    · refine (eq_div_of_mul_eq (by positivity) (window_place_log_card_identity β w dg p f s o)).trans ?_
      rw [c]; field_simp

end TranscendenceDegreeOne.E
