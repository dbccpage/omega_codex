import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.ReductionOfFamilies

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem PP Tower Tower.Sight WF
namespace Gr

theorem dist_toFiltration_le {P L : Type} [Fintype P] [Nonempty P] [RkLat L] {x y : P → Fil L} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p, dist (x p) (y p) ≤ ε) : dist (FamT.toFil (weightAux P) x) (FamT.toFil (weightAux P) y) ≤ ε := by
  refine (pow_le_pow_iff_left₀ dist_nonneg hε two_ne_zero).1 ?_
  have := Finset.sum_le_sum (s := Finset.univ) fun p _ => pow_le_pow_left₀ dist_nonneg (h p) 2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [FamT.dist_toFil]
  exact (inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos)).2 this

theorem lookGoal (h : Head) (hP : ConeLatticeDataStatement) (hM : ConeLatticeAuxiliaryStatement) (hS : SpanGoal) : LookGoal := by
  intro A dg R Z
  obtain ⟨W⟩ := nonempty_limitLatticeOverField h (limitLatticeCrossStatement_holds h) dg R.tower
  obtain ⟨io, ii, hio, im⟩ := exists_induced_lattice_map h Z W
  have iI := LengthPreservingMonotoneMap.iso (ultraproductMap_inf Z.U W.U io ii)
  refine ⟨world W, (um Z.U W.U io).fil, ⟨fun c x _ => iI.2.1 c x, fun x _ y _ => ⟨iI.1.dist_eq x y, iI.2.2 x y⟩⟩,
    fun x hx => St_map _ im hx, fun S hH => ?_⟩
  obtain ⟨V⟩ := nonempty_limitLatticeAtPlaces h (limitLatticeCrossStatement_holds h) W S
  obtain ⟨Pk⟩ := hP Z.U S.P Z.g R.le
  obtain ⟨r, ri, rc, ro⟩ := exists_red h Z V hH io hio Pk.UF
  obtain ⟨ψ, hi, hf⟩ := Pk.red₁ _ r ri
  refine ⟨{
    Y := Fil V.Λ.W
    red := Fil.mapVal V.red V.red_val V.red_top
    red_lip := Fil.mapVal_lip V.red V.red_val V.red_top
    red_nrm := fun x => (Fil.inner_le_mapVal V.red V.red_val V.red_top x x).2
    red_iso := fun h => ⟨fun c x _ => Fil.mapVal_smul V.red V.red_val V.red_top c x, fun x hx y hy =>
      mapBox _ _ _ _ _ x y fun a b => inf_cl V.red.monotone V.red_val (V.red_inf h) (hx a) (hy b)⟩
    φ := ψ
    reduce_inclusion := fun x _ => ?_
    act := fun t => (LengthPreservingMonotoneMap.ofIso (V.act t) (V.act_val t)).fil
    act_iso := fun t _ => LengthPreservingMonotoneMap.iso (V.act t).map_inf
    act_mul := fun t t' t'' a b c y => Fil.ext (funext fun s => V.act_mul t t' t'' a b c (y.step s))
    off_red := fun t θ a b c x => Fil.ext (funext fun s => V.off_red t θ a b c (Fil.step x s))
    act_fam := fun k t y hz hy => ?_
    span := fun n k t ϱ ϱ' c θ y hy ha hϱ _ hx hθ ho => ?_ }⟩
  · rw [hf, Pk.const]
    exact Fil.ext (funext fun a => rc _)
  · rw [hi] at hy ⊢
    obtain ⟨m₁, m₂⟩ := Pk.mv (fun j p => mvV A.toLeveledPartitionPartyModel (R.π j (k j p)⁻¹) (intCastMatrix₂ ℚ (t j).1)) y hy fun C =>
      (Z.mv_low _ hz C).imp fun C' a => a.mono fun j a p => (a true).2 _
    refine ⟨m₁, Eq.trans ?_ ((hf _).trans (congrArg r.fil m₂)).symm⟩
    rw [hf]
    refine Fil.ext (funext fun a => ?_)
    change V.act _ (r.f ((Pk.φ.fam y).step a)) = r.f ((um _ _ _).f ((Pk.φ.fam y).step a))
    refine ValLat.eq_of_le_of_val_le ?_ (by rw [V.act_val, LengthPreservingMonotoneMap.hv, LengthPreservingMonotoneMap.hv, LengthPreservingMonotoneMap.hv])
    obtain ⟨x, e⟩ := Pk.UF.surj ((Pk.φ.fam y).step a)
    rw [← e, ultraproductMap_class]
    exact ro _ (fun _ => Unit) (fun j p _ => k j p) (fun j _ => (t j).1) (fun _ _ _ => 1) (tame_translationKronecker hH k t hz)
      ⟨0, le_rfl, fun ε hε => .of_forall fun j p => ⟨0, by simp; positivity, fun v _ => by simp; positivity⟩⟩
      (fun j _ => isUnit_castMatrix ℚ (t j).mul_inv) x _ fun _ _ _ => le_rfl
  · rw [hi] at hy
    obtain ⟨x, ⟨ui, rp⟩, e⟩ := Pk.rep y hy
    have hu : ∀ j a, IsUnit (intCastMatrix₂ ℚ (t j a)) := fun j a => isUnit_castMatrix ℚ (t' := t j (-a)) (by
      rw [← (ha j a (-a)).2.1, add_neg_cancel, (ha j a a).2.2])
    have k0 : ∀ j, k j 0 = 1 := fun j => by simpa using (ha j 0 0).1
    let m : ∀ j, (Fin n → ℤ) → LengthPreservingMonotoneMap (T0 A R j) (T0 A R j) := fun j a =>
      mvV A.toLeveledPartitionPartyModel (R.π j (k j a)⁻¹) (intCastMatrix₂ ℚ (t j a))
    rw [hf, e]
    refine hS Pk.UF V.Λ.W ((LengthPreservingMonotoneMap.ofIso (V.act θ) (V.act_val θ)).comp r) r n (fun j a => famV (fun j _ => m j a) j) ϱ ϱ' (tf x)
      (fun j a u v => funext fun p => Z.mv_iso j _ _ (u p) (v p)) (fun j a b z => funext fun p => ?_)
      (fun j z => funext fun p => ?_) hϱ ui (fun ε hε => ?_) fun s z l => ?_
    · change (mvV _ _ _).f _ = _
      rw [(ha j a b).2.1, add_comm a, (ha j b a).1, _root_.mul_inv_rev, map_mul, castM_mul]
      exact (hM ℚ _ _).mul _ _ _ _ (hu j a) (hu j b) _
    · change (mvV _ _ _).f _ = _
      rw [k0, (ha j 0 0).2.2, inv_one, map_one, castM_one]
      exact (hM ℚ _ _).one _
    · have : ∀ j, ∃ q : S.P j × {a : Fin n → ℤ // ∀ i, |a i| ≤ ϱ' j}, dist ((m j q.2).fil (x j q.1)) (x j q.1) ≤ ε →
          ∀ p (a : Fin n → ℤ), (∀ i, |a i| ≤ ϱ' j) → dist ((m j a).fil (x j p)) (x j p) ≤ ε := fun j => by
        by_cases g : ∀ p (a : Fin n → ℤ), (∀ i, |a i| ≤ ϱ' j) → dist ((m j a).fil (x j p)) (x j p) ≤ ε
        · exact ⟨(Classical.arbitrary _, ⟨0, fun _ => by simp⟩), fun _ => g⟩
        · push Not at g
          obtain ⟨p, a, g₁, g₂⟩ := g
          exact ⟨(p, ⟨a, g₁⟩), fun g => absurd g g₂.not_ge⟩
      choose q hq using this
      obtain ⟨u₁, u₂⟩ := rp fun j => (q j).1
      obtain ⟨v₁, v₂⟩ := ultraproductMap_lim Z.U Z.U (fun j => m j (q j).2) u₁
      have td := Z.U.tendsto_dist v₁ u₁
      have fx : (um Z.U Z.U fun j => m j (q j).2).fil (y fun j => (q j).1) = y fun j => (q j).1 :=
        hx (fun j => (q j).1) (fun j => (q j).2) fun j => (q j).2.2
      rw [← v₂, u₂, fx, dist_self] at td
      filter_upwards [td.eventually_le_const hε] with j g a b
      exact dist_toFiltration_le (x := fun p => (m j a).fil (x j p)) hε.le fun p => hq j g p a b
    · refine ro θ (fun j => (Finset.Icc (fun _ => -(ϱ j : ℤ)) (fun _ => ϱ j) : Finset (Fin n → ℤ))) (fun j _ a => k j a)
        (fun j a => t j a) (fun j p a => c j p a) hθ ?_ (fun j a => hu j a) s z fun j p a => l j a (fun i => ?_) p
      · convert ho using 3 with j p
        exact Finset.sum_coe_sort _ fun a => c j p a • kr ℂ (k j a) (intCastMatrix₂ ℂ (t j a))
      · have := Finset.mem_Icc.1 a.2
        exact abs_le.2 ⟨this.1 i, this.2 i⟩

end Gr
end HeightLimitLattices
