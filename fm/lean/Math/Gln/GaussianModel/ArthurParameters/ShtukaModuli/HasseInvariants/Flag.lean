import Gln.GaussianModel.ArthurParameters.ShtukaModuli.HasseInvariants.FormalSections
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.IdentityTheorem
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Lifting
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lefschetz.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety Finset

variable (𝔖) in
def Setup.Surfaces : Prop := ∀ (R : Type) [CommRing R] [Algebra 𝔊.k R] [IsDomain R] (π : R →ₐ[𝔊.k] 𝔊.k) (x : Family R 𝔖), x.J = RingHom.ker π →
  #x.stratum ≤ 2 → ∀ e f, IsSection e f → (∀ z : Path 𝔊.k 𝔖, #z.stratum ≤ 2 → f z.family = 0) → f x = 0

instance instIsLocalRingQuotientIdealOfIsPrime {A : Type} [CommRing A] [IsLocalRing A] (P : Ideal A) [P.IsPrime] : IsLocalRing (A ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective

theorem Path.exists_branch (z : Path 𝔊.k 𝔖) (P : Ideal (MvPowerSeries (Fin w.length) 𝔊.k)) [prime : P.IsPrime] :
    ∃ (π : (_ ⧸ P) →ₐ[𝔊.k] 𝔊.k) (x : Family (_ ⧸ P) 𝔖), x.J = RingHom.ker π ∧ z.deform.J ≤ x.J.comap (Ideal.Quotient.mk P) ∧
      ∀ e f, IsSection e f → f x = Ideal.Quotient.mkₐ 𝔊.k P (f z.deform) := by
  let π := Ideal.Quotient.liftₐ P (origin (k := 𝔊.k)) fun _ m => by_contra fun ne =>
    prime.1 (P.eq_top_of_isUnit_mem m (MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ne)))
  have := IsHausdorff.of_isDomain _ (RingHom.ker_ne_top π)
  have : IsPrecomplete (RingHom.ker π) (_ ⧸ P) := by
    rw [← (RingHom.ker π).map_comap_of_surjective (algebraMap (MvPowerSeries (Fin w.length) 𝔊.k) _) Ideal.Quotient.mk_surjective, IsPrecomplete.map_algebraMap_iff]
    refine (AdicCompletion.of_surjective_iff (I := z.deform.J)).1 fun a => ?_
    obtain ⟨a, rfl⟩ := (AdicCompletion.map_surjective z.deform.J P.mkQ_surjective).comp (AdicCompletion.of_surjective _ _) a
    exact ⟨_, (AdicCompletion.map_of ..).symm⟩
  refine ⟨π, { toShtuka := z.deform.map (Ideal.Quotient.mkₐ 𝔊.k P), J := RingHom.ker π, complete := ⟨⟩, radical := (RingHom.ker_isPrime π).isRadical, frob := ?_ },
    rfl, le_rfl, fun e f p => p.map _ rfl le_rfl⟩
  rw [Shtuka.family_chamber_map, Shtuka.map_frame, Ground.map_map, Ground.map_map]
  exact map_eq_of_le (Ideal.Quotient.mkₐ_surjective _ z.deform.J) (fun c h => by
    have : c ∈ z.deform.J := Ideal.Quotient.eq_zero_iff_mem.1 h
    exact (Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker π) (a := Ideal.Quotient.mk P c)).2 this) z.deform.frob

theorem Embedding.HasFlag.exists_flag {E : Embedding 𝔖} (h : E.HasFlag) (M : Germs.Model E.germ) (surfaces : 𝔖.Surfaces) {c} (dim : 2 + c = w.length)
    {I : Ideal M.X.A} [M.X.Homog I] (points : ∀ x, x ∈ M.X.zeros I ∧ IsMax x ↔ ∃ z : Path 𝔊.k 𝔖, #z.stratum ≤ 2 ∧ (M.germ z).pt = x) :
    ∃ H, M.X.Ample H ∧ Nonempty (Flag M.X I H c) := by
  obtain ⟨H, τ, s, t, pos, deg, h⟩ := h
  have mem (z : Path 𝔊.k 𝔖) (a : E.P.Form) : M.map.ring a.val ∈ (M.germ z).pt.ideal ↔ E.eval z.family a.val = 0 :=
    (Coords.mem_pt _ (M.map.map_mem a.mem)).trans (by simp [Germ.coords, M.germ_map])
  have branch {y z} (l : y ≤ (M.germ z).pt) (a : M.X.Form) (no : a.val ∉ y.ideal) : ∃ P : Ideal _, P.IsPrime ∧ (M.germ z).eval a.val ∉ P ∧
      (∀ b, M.map.ring b ∈ y.ideal → Ideal.Quotient.mkₐ 𝔊.k P (E.eval z.deform b) = 0) ∧
      ∀ b, E.eval z.family b ≠ 0 → Ideal.Quotient.mkₐ 𝔊.k P (E.eval z.deform b) ≠ 0 := by
    have : (M.germ z).eval a.val ∉ (y.ideal.map (M.germ z).eval).radical := fun ⟨k, m⟩ =>
      no (y.isPrime.mem_of_pow_mem k (M.mem_of_germ (a := ⟨_, _, M.X.pow_mem a.mem k⟩) l (by simpa using m)))
    simp only [Ideal.radical_eq_sInf, Ideal.mem_sInf, not_forall] at this
    obtain ⟨P, ⟨le, prime⟩, ne⟩ := this
    exact ⟨P, prime, ne, fun b m => Ideal.Quotient.eq_zero_iff_mem.2 (Set.mem_of_eq_of_mem (M.germ_map z b).symm (le (Ideal.mem_map_of_mem _ m))),
      fun b ne => ((MvPowerSeries.isUnit_iff_constantCoeff.2 (by simpa using ne)).map _).ne_zero⟩
  let m (j : Fin c) : Fin (w.length + 1) := ⟨w.length - j, by omega⟩
  have down {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsDomain R] [IsLocalRing R] (x : Family R 𝔖) {i} (ne : E.eval x (s i).val ≠ 0) {j} (le : j ≤ c)
      (z : ∀ l : Fin c, l < j → E.eval x (t i (m l)).val = 0) : #x.stratum ≤ w.length - j := by
    induction j with
    | zero => exact card_finset_fin_le _
    | succ j ih => exact Nat.le_pred_of_lt ((h.zero_iff x (m := m ⟨j, le⟩) ne (ih (by omega) fun l p => z l (by omega))).1 (z _ j.lt_succ_self))
  refine ⟨M.map.deg H, fun x => M.bijective.2.forall.2 fun g => ((polarises_spaces 𝔊.k _ pos).ample (M.map.pt x) g).mono fun k ⟨a, p, q⟩ =>
    ⟨M.map.ring a, by simpa only [map_add, map_nsmul] using M.map.map_mem p, mt (M.map.mem_pt p).2 q⟩,
    ⟨τ, fun i => M.map.form (s i), fun i j => M.map.ring (t i (m j)).val, fun i j => ?_, fun p q => ?_, fun {i x y} p q ne l => ?_, fun {i i' j x y} p q ne _ l z => ?_⟩⟩
  · simpa [← deg i (m j)] using M.map.map_mem (t i (m j)).mem
  · obtain ⟨z, -, rfl⟩ := (points _).1 ⟨p, q⟩
    exact (h.free z).imp fun i => mt (mem z _).1
  · obtain ⟨z, -, rfl⟩ := (points _).1 ⟨p, q⟩
    refine ⟨fun my j => by_contra fun no => ?_, fun zero => by_contra fun no => ?_⟩
    · obtain ⟨x, l', max, ne⟩ := Point.exists_isMax_notMem (y.isPrime.mul_notMem (mt (@l _) ne) no)
      obtain ⟨z, two, rfl⟩ := (points x).1 ⟨le_trans (α := Ideal _) my l', max⟩
      have : #z.stratum < m j := by simp only [m]; omega
      exact ne (Ideal.mul_mem_left _ _ ((mem z _).2 ((h.zero_iff z.family (fun e => ne (Ideal.mul_mem_right _ _ ((mem z _).2 e))) this.le).2 this)))
    obtain ⟨a, ma, no⟩ := exists_form no
    obtain ⟨P, _, no, kill, unit⟩ := branch l a no
    obtain ⟨π, x, eJ, le, ev⟩ := z.exists_branch P
    simp only [← E.eval_map _ ev] at kill unit
    have two := down x (unit _ (mt (mem z (s i)).2 ne)) le_rfl fun j _ => kill _ (zero j)
    obtain ⟨g, eg⟩ := M.bijective.2 a.deg
    refine no (Ideal.Quotient.eq_zero_iff_mem.1 (x.complete.haus _ fun N => ?_))
    obtain ⟨u, hu, b, hb, near⟩ := M.formal (eg ▸ a.mem) z (N + 1)
    have zero := surfaces _ π x eJ (by omega) _ _ (E.isSection ⟨_, b, hb⟩) fun y two => by
      have e : ((M.germ y).eval a.val).constantCoeff = 0 := (Coords.mem_pt _ a.mem).1 (((points _).2 ⟨y, two, rfl⟩).1 ma)
      simpa [e] using Ideal.pow_le_self N.succ_ne_zero (Monomials.mem_pow_iff.2 (near y))
    have := Ideal.pow_le_pow_right N.le_succ (Ideal.mem_comap.1 (Ideal.le_comap_pow _ _ (Ideal.pow_right_mono le _ (Monomials.mem_pow_iff.2 (near z)))))
    rw [map_sub, show Ideal.Quotient.mk P ((E.germ z).eval b) = 0 from (E.eval_map _ ev b).symm.trans zero, sub_zero, map_mul,
      Ideal.unit_mul_mem_iff_mem _ (((MvPowerSeries.isUnit_iff_constantCoeff (φ := (E.germ z).eval u.val)).2 (Ne.isUnit (mt ((E.germ z).coords.mem_pt u.mem).2 hu))).map _)] at this
    simpa [SModEq.zero] using this
  · obtain ⟨o, -, rfl⟩ := (points _).1 ⟨p, q⟩
    let a : E.P.Form := ⟨_, _, sub_mem (E.P.mul_mem (s i').mem (t i (m j)).mem rfl)
      (E.P.mul_mem (s i).mem (t i' (m j)).mem (by simp only [eq_add_of_sub_eq (deg ..)]; abel))⟩
    by_contra no
    obtain ⟨P, _, no, kill, unit⟩ := branch l (M.map.form a) (by simpa [a] using no)
    obtain ⟨_, x, -, -, ev⟩ := o.exists_branch P
    simp only [← E.eval_map _ ev] at kill unit
    refine no (Set.mem_of_eq_of_mem (M.germ_map o a.val) (Ideal.Quotient.eq_zero_iff_mem.1 ((E.eval_map _ ev _).symm.trans ?_)))
    simpa [a, sub_eq_zero] using h.agree x i i' (m := m j) (down x (unit _ (mt (mem o (s i)).2 ne)) j.2.le fun l p => kill _ (z l p))

end ArthurParameters.Carrier
