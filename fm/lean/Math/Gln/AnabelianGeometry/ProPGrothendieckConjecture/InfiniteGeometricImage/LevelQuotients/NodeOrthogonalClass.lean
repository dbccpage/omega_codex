import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DescentChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AnnihilatingDirectionStatements

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
def NodeGivesOrthogonalClass : Prop := ForallInfiniteOuterGroups fun p _ _ G => (∃ x, HoldsForPowersOnAllLayers p G x) → ∃ a, HoldsForPowersOnAllLayers p G a ∧ ∀ b, HoldsForPowersOnAllLayers p G b → Og a b
theorem pairing_pow_eq_zero_of_cyclic_quotient {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I} (h : IsIntersectionPairingFamily I) {O U : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup O) (o : IsOpen (U : Set Y.Q)) {a z} (m : a ∈ U) (g : ∀ q ∈ U, ∃ j : ℤ, (a ^ j)⁻¹ * q ∈ O) (k : ∀ q (n : ℕ), I U a (q * z ^ n * q⁻¹) = 0) (n : ℕ) : I O (a ^ n) z = 0 := by
  by_contra c
  have aO : a ^ n ∈ O := by_contra fun m => c (u_off h cr.1 m z)
  have zO : z ∈ O := by_contra fun m => c ((u_ho h cr.1 aO).2.1 z m)
  have := normal_of_Cr cr
  have oW := Subgroup.isOpen_mono (le_sup_right (a := Subgroup.zpowers a)) cr.1
  have aW := Subgroup.mem_sup_left (T := O) (Subgroup.mem_zpowers a)
  obtain ⟨N, n1, n2⟩ := exists_Cr_subset_of_isOpen Y o U.one_mem
  obtain ⟨i0, i1⟩ := index_ne_zero_and_pow_index_mem n1
  have e := ((h _ oW).2.2.2.1 U (fun q w => let ⟨j, b⟩ := g q w; by simpa using mul_mem (zpow_mem aW j) (Subgroup.mem_sup_right b)) o a m).2.2 (z ^ N.index) fun y _ => n2 ((normal_of_Cr n1).conj_mem' _ (i1 z) y)
  rw [AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_zero_of_forall_eq_zero fun q => by simpa using k q.out.1⁻¹ _, u_n (u_ho h oW aW) (Subgroup.mem_sup_right zO), smul_eq_zero, or_iff_right i0] at e
  have := O.quotient_finite_of_isOpen cr.1
  have := O.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (↥(.zpowers a ⊔ O) ⧸ O.subgroupOf _)
  have t := ((h _ oW).2.2.2.1 O le_sup_right cr.1 _ aO).2.2 z fun y _ => (normal_of_Cr cr).conj_mem' _ zO y
  rw [← pow_one z, intersectionPairing_pow_pow h oW aW (Subgroup.mem_sup_right zO), e, mul_zero, pow_one, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, Finset.sum_congr rfl (g := fun _ => I O (a ^ n) z) fun q _ => by
    obtain ⟨s, w, _, ⟨i, rfl⟩, v⟩ := (Subgroup.normal_mul O _).le ((sup_comm _ O).le (inv_mem q.out.2))
    have := (h O cr.1).2.2.1 _ 1 (hasMultiplier_conj_one (a ^ i)) (Ke_of_Cr cr (hasMultiplier_conj_one _).1) (a ^ n) z
    rw [← congrFun (form_comp_conj (u_ho h cr.1 (cr.2 _ (hasMultiplier_conj_one _).1 _ aO)) w), show conj (a ^ i) (a ^ n) = a ^ n by rw [MulAut.conj_apply]; group] at this
    simpa [inv_eq_iff_eq_inv.1 v.symm, mul_assoc, -map_zpow] using this] at t
  exact c (by simpa using t)
theorem nodeGivesOrthogonalClass_of_steps (pa : IntersectionNumbers) (v1 : V1) (v3 : V3) (v4 : V4) (x0 : X0) (e1 : E1) (e4 : E4) (e5 : E5) (g1 : G1') (g2 : G2) (ni : VirtuallySolubleAction.NoIdempotentAtTrivialCharacter) (oc : LevelFamilyChain) (ks : SaturatedFamilies₂) : NodeGivesOrthogonalClass := by
  intro p _ Y G cG inf fo ⟨x, nx⟩
  have cP : ∀ k ∈ G, Continuous k := let ⟨_, _, _, _, _, _, κ, cκ, eP⟩ := cG; by rintro _ m; obtain ⟨e, rfl⟩ := eP.le m; exact cκ.comp (continuous_const.prodMk continuous_id)
  by_contra! nr
  obtain ⟨U, lo⟩ := (v4 p Y G cG inf fo nr).2
  obtain ⟨U, -, lo, xz⟩ := x0 p Y G cG inf fo nr U lo
  refine (u_as' oc Y G cG.1 cP U (RankJumpSets G) (VertexPerpPointSets G) lo.1 (fun O le o => let ⟨a, b, c⟩ := e1 p Y G cG inf fo nr U lo xz O le o; ⟨a, fun S m => ⟨m.1, fun _ ⟨k, u, v⟩ => image_comp_mem_jv (Subgroup.le_normalizer u) o (cP k u) v m⟩, b, c,
    (e4 p Y G cG inf fo nr U lo xz O le o).1, e5 p Y G cG inf fo nr U lo xz O le o⟩) ?_).elim fun a ⟨na, w⟩ => ?_
  swap
  · obtain ⟨b, nb, z⟩ := nr a na
    obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
    refine z fun O cr g i => by_contra fun z => ?_
    have pw : ∀ {y}, HoldsForPowersOnAllLayers p G y → y ^ i ≠ 1 → HoldsForPowersOnAllLayers p G (y ^ i) := fun {y} a b => ⟨b, fun O j c => pow_mul y i j ▸ a.2 O _ c⟩
    have nm := fun q => Subgroup.le_normalizer (cG.1 ⟨q, rfl⟩)
    obtain ⟨r, -, F', v', -, m', -⟩ := v1 p Y G cG inf fo O _ _ cr.1 (pw na fun e => z ((pairing_zero_iff h cr.1).2 (u_cm h cr.1 (e ▸ .one_left _)))) (nd_apply_of_continuous (nm g) (hasMultiplier_conj_one g).1 (pw nb fun e => z ((pairing_zero_iff h cr.1).2 (u_cm h cr.1 (by simp [e]))))) z
    obtain ⟨V, le, t, o, ⟨F, v, po⟩, ⟨u, -, aV, au⟩, gn, wl⟩ := w O cr
    refine z ((pairing_zero_iff h cr.1).2 (pairing_pow_eq_zero_of_cyclic_quotient h cr o aV gn (fun q n => ?_) i))
    obtain ⟨F', v', m'⟩ : ∃ F', IsVertexSubgroup G F' ∧ q * (g * b ^ i * g⁻¹) ^ n * q⁻¹ ∈ F' := ⟨_, vertex_map_mulAut (nm (q * r⁻¹)) v', _, pow_mem m' n, by rw [conj_pow (a := r)]; show q * r⁻¹ * (r * (g * b ^ i * g⁻¹) ^ n * r⁻¹) * (q * r⁻¹)⁻¹ = _; generalize (g * b ^ i * g⁻¹) ^ n = y; group⟩
    generalize q * _ * q⁻¹ = y at m'
    refine by_contra fun c => ?_
    have yV : y ∈ V := by_contra fun m => c ((u_ho h o aV).2.1 y m)
    have k : ∀ y ∈ V, ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ (∀ s : V, I V y s = (l s).toAdd) ∧ ((∀ s : Pt p V, Continuous s → l.ker ≤ s.ker → ∀ ψ ∈ characterWall t 1, ψ * s ∈ characterWall t 1) → I V y t = 0) := fun y m => by
      obtain ⟨l, e⟩ := exists_monoidHom_eq_form (u_ho h o m)
      have c : Continuous l := ((u_ho h o m).1.comp continuous_subtype_val).congr e
      exact ⟨l, c, e, fun w => (e t).trans (killedByPadicCharacters_of_finiteOrderCharacters (t := l t) (fun E q => by simpa using (w (E.comp l) (q.continuous.comp c) (fun s o => show E (l s) = 1 by rw [o, map_one]) 1 ⟨continuous_const, rfl⟩).2) (.id _) continuous_id)⟩
    suffices I V y t = 0 from c (by rw [(h V o).2.1, au _ (u_ho h o yV), this, mul_zero, neg_zero])
    by_cases s : ∀ q ∈ V, F' ≠ F.map (conj q).toMonoidHom
    · obtain ⟨l, c, e, w⟩ := k y yV
      exact w (g1 p Y G cG inf fo nr U lo xz V le o F v _ po l c fun f m => (e f).symm.trans (by rw [(h V o).2.1, (pairing_zero_iff h o).1 (((v3 p Y G cG inf fo nr F F' V v v' o).2 s).1 f m y m'), neg_zero]; rfl))
    push Not at s
    obtain ⟨q, qV, rfl⟩ := s
    obtain ⟨y, m, rfl⟩ := m'
    replace yV : y ∈ V := by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem qV) yV) qV
    rw [(h V o).2.1, show I V t ((conj q).toMonoidHom y) = I V t y from congrFun (form_comp_conj (u_ho h o t.2) qV) y, ← (h V o).2.1]
    obtain ⟨l, c, e, w⟩ := k y yV
    refine (g2 p Y G cG inf fo nr U lo xz V le o F v _ po ⟨y, yV⟩ l m ((isPairingDual_iff h o yV l).2 ⟨1, by simp [e]⟩)).elim (fun s => ?_) w
    obtain ⟨d, s⟩ := wl _ s
    rw [(h V o).2.1, s _ (u_ho h o t.2), self_eq_neg.1 ((h V o).2.1 _ _), mul_zero, neg_zero]
  obtain ⟨b, nb, z⟩ := nr x nx
  simp only [Og, not_forall] at z
  obtain ⟨O, cr, g, i, z⟩ := z
  have pw : ∀ {y}, HoldsForPowersOnAllLayers p G y → y ^ i ≠ 1 → HoldsForPowersOnAllLayers p G (y ^ i) := fun {y} a b => ⟨b, fun O j c => pow_mul y i j ▸ a.2 O _ c⟩
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  obtain ⟨-, -, F, v, -⟩ := v1 p Y G cG inf fo O _ _ cr.1 (pw nx fun e => z ((pairing_zero_iff h cr.1).2 (u_cm h cr.1 (e ▸ .one_left _)))) (nd_apply_of_continuous (k := conj g) (Subgroup.le_normalizer (cG.1 ⟨g, rfl⟩)) (hasMultiplier_conj_one g).1
    (pw nb fun e => z ((pairing_zero_iff h cr.1).2 (u_cm h cr.1 (by simp [e]))))) z
  exact (u_as' ni Y Y.Q conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop) (fun g => ⟨(hasMultiplier_conj_one g).1, by simp, fun u _ => ⟨1, trivial, fun l a => by
    have := fun s t => (a.2.2.2 s trivial t trivial).2
    have t := this g g⁻¹
    have s := this 1 1
    simp only [MulAut.conj_apply, this, Pi.one_apply, one_mul, mul_inv_cancel] at s t ⊢
    linear_combination (p - 1 : ℂ_[p]) * s - t⟩⟩) U le_rfl lo.1 U le_rfl lo.1.1 _ (u_as' ks Y U (uc p U) _ lo.1.1 (fun _ _ => rfl) fun ψ c => le_iInf₂ fun χ z => bc_le_pq z c
      (sup_le (bc_le_zc (continuous_of_mul_eq_one z c)) (Submodule.span_le.2 (by rintro _ ⟨s, -, a, -, rfl⟩; exact a χ (continuous_of_mul_eq_one z c))))).1 ((e4 p Y G cG inf fo nr U lo xz U le_rfl lo.1.1).2 F v)).imp fun S w => ⟨⟨F, v, w.1⟩, w.2⟩
end ProPGrothendieck.SO.U
