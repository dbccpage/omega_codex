import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Presentation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HodgeTateWeights
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Places

namespace ArtinSoluble.C.Zeta
open Z Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)}

open TateFactorsClassNumber Topology Matrix in
set_option maxHeartbeats 800000 in
theorem exists_pres (h : t.Good) (hK : ∀ g ∈ K, toAbsoluteGalois p g ∈ t.k) (hT : IsLevel K T) (F : ℕ → IntermediateField ℚ Qb)
    [∀ m, NumberField (F m)] (hF : IsFieldSeq K.toSubgroup fun m => grp (F m)) {d r : ℕ} (σ : ℕ → Fin d → GQ)
    (hσ : ∀ᶠ m in NatHyperfilter, t.IsEnum (grp (F m)) (σ m)) (v : Fin (r + 1) → ℕ → QPlace)
    (hv : t.IsEtale K T fun i => Place.ofSeq p (v i)) (x : ∀ m, Fin d ⊕ Fin r → (F m)ˣ)
    (hx : ∀ᶠ m in NatHyperfilter, IsUnitBasis (Set.range fun i => pl (F m) (v i m)) (x m)) :
    ∃ (P : t.Pres K T fun i => Place.ofSeq p (v i)) (u : Ultra ℂ_[p]), ‖u‖ = 1 ∧ ∀ l : Dir p (Cl K.toSubgroup T),
      Ultra.HasLim (fun m => classNo (Set.range fun i => pl (F m) (v i m)) * residue (F m) t *
        (Matrix.of fun i => Sum.elim (logs (F m) B (σ m) (x m i)) fun j =>
          (l (toCl _ T (Lines.inK _ (ofSeq p fun m => art (F m) (v j.succ m) (x m i))))).toAdd • (1 : ℂ_[p])).det)
        (u * algebraMap ℂ_[p] _ (P.det l)) := by
  have := Classical.decEq (t.Off K)
  have le : ∀ᶠ m in NatHyperfilter, ∀ a ∈ grp (F m), a ∈ t.k := los_eventually_forall fun s hs => (toGQ_ofSeq_mem_iff_eventually t.k s).1 (hK _ ((hF s).2 hs))
  obtain ⟨T', hT'⟩ := hF.exists_setSeq hT.1
  obtain ⟨V, _, _, g, ε, hε, hg⟩ := exists_places hF h hK hσ
  obtain ⟨inj, onto⟩ := eventually_and.1 (eventually_pls_injective_and_range_eq hF h hT hT' hv hg le)
  obtain ⟨μ, _, _, e, M, hM, vM⟩ := exists_global hF ε hg
  have := Classical.decEq μ
  choose ζ oζ gζ using fun m => exists_zeta (F m)
  have fin m : IsOfFinOrder (ζ m) := orderOf_pos_iff.1 (oζ m ▸ NumberField.Units.torsionOrder_pos _)
  obtain ⟨z, ez, oz⟩ := exists_lm_zeta hF e fin
  obtain ⟨N, k, dN, rN⟩ := exists_rows e z
  obtain ⟨J, _, _, δ, y, L, dL, gen, rel⟩ := exists_presentation_characters hF hT.1 hT' (le.mono fun m le => h.isTotallyComplex _ le) inj onto
    (fun (i : Option (Fin d ⊕ Fin r)) m => i.elim (ζ m) (x m)) (hx.mono fun m hx => closure_basis hx (fin m) (gζ m))
  have M0 : M.det ≠ 0 := fun o => by obtain ⟨m, k⟩ := vM.exists; simpa [o] using k.symm
  let Λ (j j' : J) : ℤ_[p] := ulim fun m => (L m j j' : ℤ_[p])
  obtain ⟨P, hP⟩ : ∃ P : t.Pres K T fun i => Place.ofSeq p (v i), ∀ l, P.det l * M.det =
      (N.map fun a : ℤ => (a : PadicHodge.Qp p)).det * (of fun j j' => Λ j j' • (1 : PadicHodge.Qp p)).det *
        (fromCols (((of fun i a => co e (lm B K g (x · i)) (.inl a) • (1 : PadicHodge.Qp p)) * M).submatrix id .inl)
          (of fun i (j : Fin r) => (l (toCl _ T (up (sy hF (v j.succ) (x · i))))).toAdd • (1 : PadicHodge.Qp p))).det := by
    refine ⟨
      { α := ((Fin d ⊕ t.Off K) ⊕ μ) ⊕ J
        β := ((Fin d ⊕ Fin r) ⊕ μ) ⊕ J
        rows := cols.symm.trans sw2
        γ := Sum.elim (fun a => SemilocalArtinSymbol hF (gens e a)) δ
        c := Sum.elim (Sum.elim (fun i => Sum.elim (co e (lm B K g (x · i))) fun _ => 0)
          fun j => Sum.elim (Sum.elim (fun _ => 0) fun a => N j a) fun _ => 0) fun j => Sum.elim (co e (lm B K g (y j))) (Λ j)
        x := fun j i => j.elim (Sum.elim (fun j => sy hF (v i) (x · j)) fun j => sy hF (v i) ζ ^ k j) fun j => sy hF (v i) (y j)
        gen := fun n f hu o _ => gen n f hu fun j => o (.inr j)
        rel := fun n b l => ?rel
        sen := fun o => Sum.elim (Sum.elim (M⁻¹ (.inr o)) fun _ => 0) fun _ => 0
        wt := fun o l => ?wt }, fun l => ?det⟩
    case rel =>
      have R := rN n (fun a => b (.inl a)) (∑ i, (l i (sy hF _ ζ)).toAdd) (by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun i _ => by simpa using congrArg Multiplicative.toAdd (artinSymbol_pow_eq_one hF (l i) oz))
      have S β := rel n β (fun j => .ofAdd (b (.inr j))) l
      simp only [Option.forall, Option.elim, ez, ← toAdd_eq_zero, toAdd_mul, toAdd_prod] at S
      trans ((∀ j, ∑ a, (co e (lm B K g (x · j)) a).toZModPow n * b (.inl a) + ∑ i, (l i (sy hF _ (x · j))).toAdd = 0) ∧
        ∀ j, ∑ a, N j a * b (.inl (.inr a)) + k j * ∑ i, (l i (sy hF _ ζ)).toAdd = 0) ∧
        ∀ j, ∑ a, (co e (lm B K g (y j)) a).toZModPow n * b (.inl a) + ∑ j', (Λ j j').toZModPow n * b (.inr j') +
          ∑ i, (l i (sy hF _ (y j))).toAdd = 0
      · rw [R]; constructor
        · rintro ⟨f, hu, o, hl⟩
          obtain ⟨β, eβ, ⟨a1, a2⟩, a3⟩ := (S _).1 ⟨f, hu, fun _ => rfl, fun j => o (.inr j), hl⟩
          have o a : (β (gens e a)).toAdd = b (.inl a) := eβ ▸ o (.inl a)
          exact ⟨⟨by simpa only [← o, sum_co] using a2, β, o, a1⟩, fun j => by rw [add_right_comm]; simp only [← o, sum_co]; exact a3 j⟩
        · rintro ⟨⟨a2, β, o, a1⟩, a3⟩
          simp only [← o, sum_co] at a2 a3
          obtain ⟨f, hu, e1, e2, hl⟩ := (S β).2 ⟨β, rfl, ⟨a1, a2⟩, fun j => (add_right_comm ..).trans (a3 j)⟩
          exact ⟨f, hu, Sum.rec (fun a => (e1 _).trans (o a)) e2, hl⟩
      · simp [Finset.mul_sum]
    case wt =>
      let W s := ArtinSoluble.P.wtHom (lf (l.comp (toCl _ T)) ∘ decAt B (ofSeq p (g (ε s).1))) (ε s).2.out
      have E a : (l (toCl _ T (SemilocalArtinSymbol hF (gens e (.inl a))))).toAdd • (1 : PadicHodge.Qp p) = (M *ᵥ W) a := by
        refine (congrArg (·.toAdd • (1 : PadicHodge.Qp p)) (map_artin_eq_prod hF (l.comp (toCl _ T)) (gens e (.inl a)))).trans ?_
        simp only [toAdd_prod, Finset.sum_smul, (tendsToLocalUnit_sequence hF _ _).wt hF]
        rw [← Fintype.sum_sigma', ← ε.sum_comp]
        refine Finset.sum_congr rfl fun s _ => (mul_comm ..).trans (congrArg (· * W s) ((hM _ s).trans ?_))
        simp [Pi.single_apply]
      have : W (.inr o) = (M⁻¹ *ᵥ M *ᵥ W) (.inr o) := by simp [M0]
      refine ((wt_cs (l.comp (toCl _ T)) ((hε (.inr o)).trans (QuotientGroup.out_eq' o.1).symm)).trans this).trans ?_
      rw [← funext E]; simp [mulVec, dotProduct]
    case det =>
      rw [← det_big _ (of fun i a => co e (lm B K g (x · i)) (.inr a) • 1) (of fun j a => co e (lm B K g (y j)) a • 1)
        (of fun j (i : Fin r) => (l (toCl _ T (up (sy hF (v i.succ) (y j))))).toAdd • 1) _ _ _ M0.isUnit]
      refine congrArg (fun X => (submatrix X (cols.symm.trans sw2) id).det * M.det) (fromBlocks_inj.2 ⟨?_, ?_, ?_, rfl⟩)
      · ext ((i | i) | i) ((j | j) | j) <;> simp [Algebra.smul_def]
      · ext ((i | i) | i) j
        · rfl
        · change (l (toCl _ T (up (sy hF (v j.succ) ζ ^ k i)))).toAdd • (1 : PadicHodge.Qp p) = 0
          simp [dir_zeta hF l _ (orderOf_pos z) oz]
        · rfl
      · ext i ((j | j) | j) <;> rfl
  let ι := algebraMap (PadicHodge.Qp p) ℂ_[p]
  let c m := ι (N.det * (L m).det / M.det)
  have nu : ∀ᶠ m in NatHyperfilter, ‖classNo (PlaceRange F v m) * residue (F m) t / c m‖ = 1 := by
    filter_upwards [vM, dL, oz] with m vM ⟨a, ha, dL⟩ oz
    have ab (n : ℤ) : ‖(n.natAbs : ℂ_[p])‖ = ‖(n : ℂ_[p])‖ := norm_natAbs n
    have a1 : ‖(a : ℂ_[p])‖ = 1 := by
      rwa [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out]
    have e1 : ‖((L m).det : ℂ_[p])‖ = ‖(classNo (PlaceRange F v m) : ℂ_[p])‖ := by rw [← dL, Nat.cast_mul, norm_mul, a1, mul_one, ab]
    have e2 : ‖(N.det : ℂ_[p])‖ * ‖(orderOf z : ℂ_[p])‖ = ‖(Nat.card μ : ℂ_[p])‖ := by rw [← dN, Nat.cast_mul, norm_mul, ab]
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 (e2.trans_ne (by simp))
    have n3 : ‖(classNo (PlaceRange F v m) : ℂ_[p])‖ ≠ 0 := by simpa using classNo_ne _
    simp only [c, ι, residue, ← oζ, ← oz, map_div₀, _root_.map_mul, map_intCast, map_natCast, norm_div, norm_mul, norm_algebraMap', e1]
    field_simp; linarith
  obtain ⟨u, hu⟩ := Ultra.exists_hasLim (nu.mono fun _ h => h.le)
  refine ⟨P, u, tendsto_nhds_unique hu.tendsto_norm (tendsto_nhds_of_eventually_eq nu), fun l => ?_⟩
  refine (hu.mul (b := fun m => c m * _) (Ultra.hasLim_const_iff.2 ?_)).congr (nu.mono fun m o =>
    (mul_assoc ..).symm.trans (congrArg (· * _) (div_mul_cancel₀ _ fun k : c m = 0 => by simp [k] at o)))
  have ci : Continuous ι := continuous_algebraMap _ _
  have D {X A : Type} [Fintype X] [DecidableEq X] [NormedField A] {a : ℕ → Matrix X X A} {b : Matrix X X A}
      (h : ∀ i j, Tendsto (a · i j) NatHyperfilter (𝓝 (b i j))) : Tendsto (fun m => (a m).det) NatHyperfilter (𝓝 b.det) :=
    (continuous_id.matrix_det.tendsto b).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i))
  rw [PadicComplex.coe_eq, eq_div_of_mul_eq M0 (hP l), mul_div_right_comm, _root_.map_mul, RingHom.map_det]
  refine .mul ((ci.tendsto _).comp ?_) (D fun i j => ?_)
  · simp only [Int.cast_det]
    refine ((D fun i j => ?_).const_mul _).div_const _
    have : Continuous (algebraMap ℤ_[p] (PadicHodge.Qp p)) := (continuous_algebraMap ℚ_[p] (PadicHodge.Qp p)).comp continuous_subtype_val
    simpa [Function.comp_def, Algebra.smul_def] using (this.tendsto _).comp (tendsto_ultralimit fun m => (L m i j : ℤ_[p]))
  rcases j with j | j
  · have tn a : TendsToLocalUnit (x · i) (lm B K g (x · i) a) := Classical.epsilon_spec (exists_tendsToLocalUnit hF ((hx.and inj).mono fun m h =>
      (HeckeSeries₂.ord_eq_zero _ (Units.ne_zero _)).2 (h.1.mem i _ (place_notMem_of_injective h.2 a))))
    have E := hM (e.symm (lm B K g (x · i))) (.inl j)
    rw [e.apply_symm_apply] at E
    simp only [RingHom.mapMatrix_apply, map_apply, fromCols_apply_inl, submatrix_apply, Matrix.mul_apply, of_apply, co, Sum.elim_inl,
      smul_one_mul, id, ← E]
    refine ((ci.tendsto _).comp ((tn _).log _)).congr' ?_
    filter_upwards [em_cs hF (hε (.inl j)), (tn (ε (.inl j)).1).norm] with m a b
    rw [logs, ← coe_em, a]
    refine (Tendsto.limUnder_eq (((ci.tendsto _).comp (ArtinSoluble.P.tendsto_padicLogarithm ((norm_gal _ _).trans b))).congr fun n => ?_)).symm
    simp only [Function.comp, map_div₀, _root_.map_sub, _root_.map_pow, _root_.map_one, map_natCast]; rfl
  · refine tendsto_nhds_of_eventually_eq (.of_forall fun m => ?_)
    change (l (toCl _ T (Lines.inK _ (up (sy hF (v j.succ) (x · i))).1))).toAdd • (1 : ℂ_[p]) = ι ((l (toCl _ T (up (sy hF (v j.succ) (x · i))))).toAdd • 1)
    rw [TateFactorsClassNumber.toSubgroup_coe_eq]
    have : UniformContinuousConstSMul ℤ_[p] (PadicHodge.Qp p) := ⟨fun c => uniformContinuous_const_smul (X := PadicHodge.Qp p) c.1⟩
    exact (UniformSpace.Completion.coe_smul _ (1 : PadicHodge.Qp p)).symm

end ArtinSoluble.C.Zeta
