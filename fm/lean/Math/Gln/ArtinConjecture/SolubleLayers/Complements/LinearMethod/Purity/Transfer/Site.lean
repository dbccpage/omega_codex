import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.FieldsAndLines
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Defs
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory Filter Function
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) {Q : Finset D.Probe} {T : SliceModulus D}
  (s : (G.Can.BundledLayer.K D.toR).Splits Q)

theorem site_P : (site P T s).P = R.Setting.primesUnderProbes Q := by
  change ⋃ q : Q, q.1.w.prime P.K.toSubgroup = _
  rw [P.K_eq]; ext; simp [R.Setting.primesUnderProbes]

theorem aux {L M N : D.Layer} (a : IsAux Q L M N) (g : Gives T Q N.U) (ok : P.Ok N.U.toSubgroup) (w : P.Wide N.U.toSubgroup T.S) :
    (site P T s).Aux N.U.toSubgroup M.U.toSubgroup := by
  have eK : P.sys.K = D.K := P.K_eq
  have eω : P.sys.Kω = D.Kω := P.Kω_eq
  have gal (N : D.Layer) : Galois N.U.toSubgroup P.sys.K := eK ▸ ⟨N.le_K, fun g h => N.conj_mem g (D.setting_le_conjugationFixedField h)⟩
  refine { ok, wide := w, unram := eK ▸ g.unram, onto := by rw [site_P, eK]; exact g.onto, free := fun g r e => ?_, galois := gal N, galoisM := gal M, le := a.le
           leω := eω ▸ M.le_Kω, sep := by rw [site_P, eω]; exact a.sep, index := a.index, nonSplit := a.nonSplit, split := fun v hv => ?_, top := ?_ }
  · exact inv_eq_one.1 (mul_eq_left.1 (congrArg Mod.Row.g e))
  · refine ⟨D.σK, eK.ge D.σK.2, fun ⟨x, hx, e⟩ => ?_⟩
    have d : x⁻¹ * D.σK ∈ v.D := Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul])
    have : x⁻¹ * D.σK ∈ D.Kω := D.K1_le_Kω (D.K1_split v hv ⟨d, D.K_le_F (D.K.mul_mem (inv_mem (N.le_K hx)) D.σK.2)⟩)
    simpa using congrArg (R.Setting.Layer.ωGal ⊤) ((R.Setting.Layer.toGal_eq_one (⊤ : D.Layer) (g := D.σK)).2 ((mul_mem_cancel_left (inv_mem (N.le_Kω hx))).1 this))
  rw [site_P, eK]
  obtain ⟨k, hk⟩ := Fields.exists_pow D one_pos
  obtain ⟨n, hn⟩ := a.ell
  have : ∀ g ∈ D.K, ∃ y : ℤ_[p], (y : ℚ_[p]) = p ^ k • D.B.ell g := fun g h => ⟨⟨_, hk g h⟩, (Fields.ellK D).map_pow ⟨g, h⟩ _⟩
  choose! y e using this
  have z {g} (h : g ∈ D.K) (z : D.B.ell g = 0) : y g = 0 := PadicInt.coe_eq_zero.1 (by rw [e g h, z, smul_zero])
  refine ⟨y, k + n, ⟨fun a ha b hb => PadicInt.ext (by rw [PadicInt.coe_add, e a ha, e b hb, e _ (mul_mem ha hb), Fields.ell_mul ha hb, smul_add]),
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((D.B.continuous_ell.nsmul _).continuousOn.congr e),
    fun w n g i h => z h (D.B.ell_unr (fun m => n (T.lv.level.2 m)) i)⟩, ?_, fun g h => (hn g h).trans ?_⟩
  · rintro _ ⟨q, -, x, hx, rfl⟩ g d h
    exact z h (by_contra fun ne => q.not_good ((D.good_smul (D.K_le_F hx)).1 ⟨by simpa [pPlaces] using q.notMem_pPlaces, g, d, Lead.goodElt_of_ell h ne⟩))
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def, e g (M.le_K h), nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p,
    zpow_neg, zpow_natCast, ← inv_pow, pow_add, mul_le_mul_iff_right₀ (by have := NeZero.pos p; positivity)]

theorem exists_rows {L : LimitField p} (le : L ≤ D.K) : ∃ ρ : Fin (G.rk D.toR L) → Mod.Row p D.basic.N,
    (∀ r : Mod.Row p D.basic.N, r.g ∈ D.B.E₀ → ∃ i, r ∈ orb L.toSubgroup (ρ i)) ∧ ∀ a, ∃ i, a ∈ orb L.toSubgroup (P.sys.B.slot (ρ i)) := by
  have o : D.B.Over D.K.toSubgroup := inferInstance
  have a := Subgroup.relIndex_mul_index (le_trans (a := L.toSubgroup) le o.le_E₀)
  have b := Subgroup.relIndex_mul_index (H := L.toSubgroup) (K := D.E.E.toSubgroup) (le.trans D.K_le_E)
  rw [D.B.index_E₀] at a; rw [D.E.index_eq] at b
  let H := L.toSubgroup.subgroupOf D.B.E₀.toSubgroup
  have e : (Fin D.basic.N × (D.B.E₀.toSubgroup ⧸ H)) ≃ Fin (G.rk D.toR L) := Finite.equivFinOfCardEq (by
    rw [Nat.card_prod, Nat.card_fin]; exact congrArg₂ _ D.N_eq (Nat.eq_of_mul_eq_mul_right two_pos (a.trans b.symm)))
  let ρ i : Mod.Row p D.basic.N := ⟨(e.symm i).2.out.1, (e.symm i).1⟩
  have all (r : Mod.Row p D.basic.N) (h : r.g ∈ D.B.E₀) : ∃ i, r ∈ orb L.toSubgroup (ρ i) := by
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul H ⟨_, h⟩
    exact ⟨e (r.i, QuotientGroup.mk ⟨_, h⟩), l.1.1, l.2, by simp only [ρ, e.symm_apply_apply, hl]; simp⟩
  refine ⟨ρ, all, P.E.pre.slot_surj.forall.2 fun r => ?_⟩
  obtain ⟨g, hg, eq⟩ := D.B.exists_place (D.B.place_mem r.g)
  obtain ⟨d, hd⟩ := D.B.place_eq_iff.1 eq.symm
  obtain ⟨i, l, hl, e⟩ := all ⟨g, r.i⟩ hg
  obtain ⟨e1, e2⟩ := Mod.Row.mk.inj e
  exact ⟨i, P.E.mem_orb.2 ⟨d, l, hl, Mod.Row.ext (by rw [mul_assoc, e1, hd]) e2.symm⟩⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : LimitField p} {W : κ → PlaceAboveAuxiliaryPrime D} {π : κ → Q}

theorem reps (le : L ≤ D.K) (o : Above D.K L (lnK Q) W π) : (site P T s).Reps L.toSubgroup fun i => mk (W i) := by
  have mem i : mk (W i) ∈ (site P T s).Q := ⟨π i, (W i).2, P.K_eq.ge (W i).2.2, by rw [mk, o.fst]; rfl⟩
  refine ⟨mem, fun i => Set.mem_iUnion.2 ((mem i).imp fun _ => .imp fun _ => .imp_right (congrArg Marked.w)), fun w h => ?_, fun i j g h e => o.upper i j ⟨g, h, e⟩⟩
  obtain ⟨q, m, h⟩ := (site_P P s).le h
  exact o.surj ⟨q, m⟩ w (by simpa [PlaceAboveAuxiliaryPrime.w, lnK] using h)

theorem T_eq (le : L ≤ D.K) (o : Above D.K L (lnK Q) W π) : (site P T s).T = T.S ∪ ⋃ i, (W i).w.prime L := by
  have r := (reps (T := T) P s le o).reps
  refine congrArg (T.S ∪ ·) (subset_antisymm (fun w h => Set.mem_iUnion.2 (r.surj w h)) (Set.iUnion_subset fun i => System.prime_subset ?_ (r.mem i)))
  rw [site_P]; exact (D.isPrimeSet_primesUnderProbes Q).1.mono (le.trans D.setting_le_conjugationFixedField)

end ArtinSoluble.L.Purity₂.Tr


