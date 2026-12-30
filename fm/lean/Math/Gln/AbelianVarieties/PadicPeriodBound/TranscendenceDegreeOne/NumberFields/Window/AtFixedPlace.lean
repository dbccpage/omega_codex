import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.PlaceOfExtension
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.IndicesBoundedByHeights
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Freeness
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.ValuationRing
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Idempotent
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Eigenvector

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP ValLat PeriodBoundConeSystems.Gw JetModuleSystems.Ww
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
open MumfordTateTateForms.LU (Fr Red)
open PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq
open MumfordTateTateForms.LU LowDistanceReduction
theorem window_at_fixed_place₂ : NumberFieldGivesPlace := fun p _ k r V O _ π h => ⟨(card_residueRing_eq_pow_finrank h).1, fun L _ _ io m => by
  haveI : Finite O := Nat.finite_of_card_ne_zero ((card_residueRing_eq_pow_finrank h).1.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let f : 𝓞 L →+* V := (io.comp (algebraMap _ L)).codRestrict V fun x => (h.mem _).2 ⟨m _, norm_embedding_integer_le_one₃ io x⟩
  obtain ⟨t, t1, mx⟩ := exists_padic_uniformizer_integer io
  obtain ⟨j, j1, dv⟩ := exists_near_one_p_pow_dvd_mul io r
  refine ⟨π.comp f, ⟨(h.ker _).2 (norm_embedding_integer_p_pow io r).le, ⟨j, sub_eq_zero.1 ?_, fun a z => dv a ((h.ker _).1 z)⟩, exists_spanning_independent_residue_family h f t t1 mx (exists_unit_mul_eq_mul_of_norm_embedding_le io)⟩,
    fun x => ⟨_, rfl⟩⟩
  rw [← map_one (π.comp f), ← map_sub]
  exact (h.ker _).2 (by rw [← ringOfIntegers_coe_sub_one] at j1; exact j1)⟩
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} (o : Pw io r)
omit [NumberField K] in
theorem Pw.red (j) : Red (o.k j) (r j) _ (o.π j) := ⟨(o.fin j).1, (o.fin j).2.1, mem_closure_unitBall_iff _, o.surj j, o.ker j⟩
theorem Pw.mem (j) (x : 𝓞 K) : io x ∈ PadicFieldIntegerSubring (o.k j) := ((o.red j).mem _).2 ⟨(o.fin j).2.2 _, norm_embedding_integer_le_one₃ io x⟩
theorem Pw.rho (j) (x : 𝓞 K) : o.ρ₀ j x = o.π j ⟨io x, o.mem j x⟩ := (o.ρ₀_eq j x (o.mem j x)).trans (o.ρ_eq j _)
theorem Pw.fr (j) : Fr (p ^ r j) (o.ρ₀ j) := by
  obtain ⟨ρ, f, e⟩ := (window_at_fixed_place₂ p _ _ _ _ _ (o.red j)).2 K io (o.fin j).2.2
  rwa [show o.ρ₀ j = ρ from RingHom.ext fun x => (o.rho j x).trans (e x).2.symm]
theorem localGlobalPower : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
theorem small_index_reduction : SmallIndexReductionStatement := fun _ _ _ _ _ _ _ m _ _ _ _ _ o w f => ⟨fun j => ⟨f.idx j, (card_residueRing_eq_pow_finrank (f.red j)).1⟩, fun _ _ hH n0 l =>
  Bd.fine (m := m) (R := w.D.r) ⟨w.D.e_v, w.D.preserves_length, fun j => (f.idx j).map, f.d_map, f.d_sup, f.d_gr⟩ hH (fun j => (o.fin j).2.1) localGlobalPower n0 l⟩
section
variable {j : ℕ} {M : FiniteLengthSystem.{0} (o.O j)} {α : FiniteLengthSystem.Act (GG Name) M} (Z : WindowAtLevel A ⟨p, Fact.out⟩ (r j) α) (mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf K))
  {ι κ : Type} [Fintype ι] [Fintype κ]
theorem Pw.map (θ : Matrix κ ι ((PadicFieldIntegerSubring (o.k j)).comap io)) (x) :
    (rK Z mo (o.ρ₀ j) ι x).map (θ.map (o.ρ j)) ≤ rK Z mo (o.ρ₀ j) κ (x.map (θ.map ((PadicFieldIntegerSubring (o.k j)).comap io).subtype)) := by
  obtain ⟨s, c, s1, e⟩ := exists_common_unit_denominator io (fun y : κ × ι => (θ y.1 y.2).1) fun y => (((o.red j).mem _).1 (θ y.1 y.2).2).2
  obtain ⟨u, hu⟩ := exists_eq_mul_of_norm_le (o.red j) 1 ⟨_, o.mem j s⟩ (norm_ne_zero_iff.1 (s1.trans_ne one_ne_zero)) (norm_one.trans s1.symm).le
  have t := placeReduction_map_le Z (o.ρ₀ j) (Matrix.of fun k i => c (k, i)) x
  rw [show up (Matrix.of fun k i => c (k, i)) = (s : K) • θ.map ((PadicFieldIntegerSubring (o.k j)).comap io).subtype from Matrix.ext fun k i => (e (k, i)).symm] at t
  rw [show θ.map (o.ρ j) = o.π j u • (Matrix.of fun k i => c (k, i)).map (o.ρ₀ j) from Matrix.ext fun k i => ?_]
  · exact (sub_map_smul_le _ _ _).trans (t.trans ((rK Z mo _ κ).monotone (sub_map_smul_le _ _ _)))
  change o.ρ j _ = _ * o.ρ₀ j (c (k, i))
  rw [o.rho, o.ρ_eq, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  change io _ = u.1 * io _
  rw [← e, map_mul, ← mul_assoc, mul_comm u.1, ← show (1 : ℂ_[p]) = io s * u.1 from congrArg Subtype.val hu, one_mul]
theorem Pw.length_reduction_at_place_le {L ν : Type} [Field L] [Algebra K L] [Fintype ν] (ψ : L →ₐ[K] Matrix ν ν K) (s : L →+* ℂ_[p]) (lam : ν → PadicFieldIntegerSubring (o.k j))
    (U : mo.M.Sub (ι × ν)) (n : card ν = Module.finrank K L) (h : ∀ x, s (algebraMap K L x) = io x)
    (e : ∀ x, (fun a => (lam a).1) ᵥ* (ψ x).map io = s x • fun a => (lam a).1) (t : ∀ x, U.map ((1 : Matrix ι ι K) ⊗ₖ ψ x) ≤ U) :
    card ν * lg ((rK Z mo (o.ρ₀ j) _ U).map (fun i y => if i = y.1 then o.π j (lam y.2) else 0 : Matrix ι (ι × ν) (o.O j)) : M.Sub ι) ≤ lg U := by
  by_cases z : (fun a => (lam a).1) = 0
  · rw [show (fun i y => if i = y.1 then o.π j (lam y.2) else 0 : Matrix ι (ι × ν) (o.O j)) = (0 : Matrix ι (ι × ν) (o.O j)) from Matrix.ext fun i y => by
      rw [show lam y.2 = 0 from Subtype.ext (congrFun z _), map_zero, ite_self]; rfl, Sub.map_zero_matrix, length_bot₂, mul_zero]
    exact sub_length_nonneg _
  haveI : Nonempty ν := not_isEmpty_iff.1 fun _ => z (Subsingleton.elim _ _)
  haveI : Module.Finite K L := Module.finite_of_finrank_pos (n ▸ card_pos)
  haveI := NumberField.of_module_finite K L
  obtain ⟨sk, g, c, ck, c1, el, eg⟩ := exists_integral_eigenvector (o.k j) io (o.fin j).2.2 ψ s _ (fun a => ((o.red j).mem _).1 (lam a).2) z n h e
  obtain ⟨ρ, f, q⟩ := (window_at_fixed_place₂ p _ _ _ _ _ (o.red j)).2 L s sk
  have := card_mul_length_placeReduction_map_le Z (ρ := o.ρ₀ j) ψ f (fun x => (q _).2.trans ((congrArg _ (Subtype.ext (h x))).trans (o.rho j x).symm)) g
    (o.π j ⟨c, ((o.red j).mem _).2 ⟨ck, c1⟩⟩) eg n t
  have k : ∀ a, o.π j (lam a) = o.π j ⟨c, ((o.red j).mem _).2 ⟨ck, c1⟩⟩ * ρ (g a) := fun a => by
    rw [(q _).2, ← map_mul]; exact congrArg _ (Subtype.ext (el a))
  simpa only [k] using this
end
theorem window_at_fixed_place : WindowSecondProperty := fun A dg b K _ _ W m _ p _ io r o => by
  have r0 := fun j => (o.fin j).2.1
  choose M α Z using fun j => window_at_one_level A dg ⟨p, Fact.out⟩ (r j) (o.O j) (r0 j) ⟨1, 0, fun z => ((o.ker j 1).1 ((map_one _).trans z)).not_gt
    ((inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (r0 j).ne')).trans_eq norm_one.symm)⟩
    (card_residueRing_eq_pow_finrank (o.red j)).2.1 (card_residueRing_eq_pow_finrank (o.red j)).2.2
  replace Z := fun j => (Z j).some
  obtain ⟨Ta, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  let S : UltrafilterModuleSystem b o.O CoverAuxTypeFamily := UltrafilterModuleSystem.of b α fun j => (Z j).mass
  let D : Dg m.ms S (fun j => ((PadicFieldIntegerSubring (o.k j)).comap io).subtype) o.ρ (fun _ => MonoidHom.id _) fun _ => MonoidHom.id _ :=
    { r := fun j => rK (Z j) (m.mo j) (o.ρ₀ j)
      preserves_length := fun j _ _ => length_placeReduction _ (o.fr j)
      r_map := fun j _ _ _ _ => o.map _ _
      r_act := fun j _ _ => placeReduction_action _ _
      v := fun ι j => m.ms.vm S (rK (Z j) (m.mo j) (o.ρ₀ j) _) (length_placeReduction _ (o.fr j))
      e_v := fun _ => S.e.apply_symm_apply _ }
  have h : Bd m S o.ρ₀ D.v D.r fun j => r j * Real.log p := ⟨D.e_v, D.preserves_length, fun j _ _ _ _ => placeReduction_map_le _ _,
    fun j _ _ _ _ θ x w => one_tau (P := ⟨p, Fact.out⟩) dg _ w (length_map_sub_placeReduction_le_tauAt _ (o.fr j) θ w), fun C l j ι _ x y w w' => by
      rw [SupHomClass.map_sup, InfHomClass.map_inf]
      exact (add_le_add (add_le_add (one_tau (P := ⟨p, Fact.out⟩) dg _ (Arith.word_osum_of_word w w') (length_sup_sub_placeReduction_le_tauAt _ (o.fr j) w w')) le_rfl) le_rfl).trans
        (tau_dif Ta l w w' (chartLaws_holds.pos _)), fun C l j ι _ d s x f w => height_gradedTranslateSubmodule_le (Z j) (o.fr j) Ta l f w⟩
  have g : ∀ c : Chain, GrW S (fun j i => D.r j Unit (m.chn c j i)) fun j => 2 * c.n j := fun c => (gradedStatement_holds _ _ _ _ _ _ fun j => by
    have ch := PeriodBoundGradedLattices.Gd.isChain_filtrationChain (A.F (c.x j)) _ (c.pos j)
    refine ⟨⟨fun _ _ l => (D.r j _).monotone (OrderHomClass.mono (m.mo j).up (ch.1 l)), ?_, ?_⟩,
      fun i => (congrArg Pur (placeReduction_up (Z j) (o.fr j) _)).mpr ((Z j).pur _ (Arith.word_step (stp c j i)))⟩
    · change rK (Z j) _ _ _ ((m.mo j).up (PeriodBoundGradedLattices.chn _ _ 0)) = (⊤ : (M j).Sub _)
      rw [ch.2.1, TopHomClass.map_top]; exact placeReduction_top (Z j) (o.fr j)
    · change rK (Z j) _ _ _ ((m.mo j).up (PeriodBoundGradedLattices.chn _ _ _)) = (⊥ : (M j).Sub _)
      rw [ch.2.2, BotHomClass.map_bot]; exact placeReduction_bot (Z j) (o.fr j)).some
  exact ⟨{
    S := S, D := D, g := g
    rk := fun j _ _ _ _ => (Z j).rk
    red_iso := fun H ι hH l => ⟨fun c x _ => ((gradingProjectionStatement_holds D).lip ι).2.2 c x, fun x hx y hy => have e := h.iso hH r0 localGlobalPower l hx hy
      ⟨e, map_box ((gradingProjectionStatement_holds D).lip ι).1 ((gradingProjectionStatement_holds D).lip ι).2.2 e⟩⟩
    red_gr := fun H ι d s hH l f x hx => h.gr hH r0 localGlobalPower l f hx
    red_Gr := fun H ι c hH l n x hx y hy => h.dist_reduction_eq_dist_graded hH r0 localGlobalPower l c (g c) (fun j => placeReduction_pow _ (o.fr j)) n hx hy
    plc := fun j L ι ν _ _ _ _ => o.length_reduction_at_place_le (Z j) (m.mo j) }, ⟨{
    red := o.red, fr := o.fr, Z := Z, r_eq := fun _ _ _ _ => rfl, r_up := fun j => placeReduction_up _ (o.fr j)
    d_map := h.d_map, d_sup := h.d_sup, d_gr := h.d_gr, idx := fun j => placeReduction_index _ _ }⟩⟩

end TranscendenceDegreeOne.E
