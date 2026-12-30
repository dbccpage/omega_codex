import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAtConjugatePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem additive_map_alternating_product {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {g : Fin 4 → Q} (h : ∀ i, g i ∈ O) {o o' : Q} (m : o ∈ O) (m' : o' ∈ O) :
    l (g 0 * (g 1)⁻¹ * (g 2)⁻¹ * g 3 * o * o'⁻¹) = l (g 0) - l (g 1) - l (g 2) + l (g 3) - (l o' - l o) := by
  have a := mul_mem (h 0) (inv_mem (h 1))
  have b := mul_mem a (inv_mem (h 2))
  have c := mul_mem b (h 3)
  rw [trivial_cocycle_map_mul z (mul_mem c m) (inv_mem m'), trivial_cocycle_map_mul z c m, trivial_cocycle_map_mul z b (h 3), trivial_cocycle_map_mul z a (inv_mem (h 2)), trivial_cocycle_map_mul z (h 0) (inv_mem (h 1)), additive_cocycle_inv z (h 1), additive_cocycle_inv z (h 2), additive_cocycle_inv z m']
  ring
theorem formZerosStatement_of_genericForm (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ri : RowsStatement) (bb : BB) (we : WeightsZeroAndOne₂) (gn : GenericForm) (kernel_lifts : KU') : FormZerosStatement := by
  classical
  obtain ⟨ec, -, -, -, -, tt, -, co, -, zo, -, -, -, -, ga⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  by_cases hu : ∃ u, A.IsUnitFunction ⊥ u
  swap
  · exact ⟨⊤, fun _ _ _ _ _ _ _ h => absurd h hu⟩
  obtain ⟨u, u1, u2, u3⟩ := hu
  obtain ⟨N₁, n1⟩ := exists_layer_mem_fibreSums tg u2
  obtain ⟨N₂, n2⟩ := gn p X hp Q A tg na cs
  refine ⟨N₁ ⊓ N₂, fun O le r x ch r1 fr _ S hS => ?_⟩
  have un : A.IsUnitFunction O u := ⟨u1, fun s m => n1 s ⟨m.1, (le m.2).1⟩, u3⟩
  let O' : OpenNormalSubgroup Q := { toSubgroup := O, isOpen' := fr.1, isNormal' := normal_of_ch ch }
  obtain ⟨m, n, e, l, G, -, lw, he, hl, uq⟩ := we p X hp Q A tg O'
  obtain ⟨lu, wu, ku⟩ := kernel_lifts p X hp Q A O' u tg un
  have gk : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ := nearOne_mono ((ga p X hp Q A tg).2.2.1 ⊤).1 fun _ o => o.imp fun _ o => o.1
  obtain ⟨β, hβ⟩ := weight_one_class_no_weight_zero_part hp tt ch gk (fun i => (he i).1) (fun i => (hl i).1) uq wu
  obtain ⟨a, k, V, li, gd, vS, ze, ky⟩ := n2 O (fun _ m => (le m).2) r x ch r1 fr u n G (Finset.univ.image fun ij : Fin n × Fin (r + 1) => l ij.1 (x ij.2)) S hS un lw
  have zl : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l i) := fun i => (hl i).1.1
  have lG : ∀ i, A.Lw O (G i) := fun i => (lw _).2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨M, hM⟩ := O'.toOpenSubgroup.isClosed.isCompact.exists_bound_of_continuousOn (cocycle_finset_sum_and_form_sum (A := A) hp co O'.toOpenSubgroup .univ zl fun i => (a i : ℂ_[p])).1.2.1
  have M0 : 0 < |M| + 1 := by positivity
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt (Qb p) (inv_pos.2 M0)
  have t2 : (t : ℂ_[p]) ≠ 0 := by rw [← norm_pos_iff, PadicComplex.norm_extends]; exact t0
  have cm : ∀ a b : Qb p, ((a * b : Qb p) : ℂ_[p]) = a * b := fun a b => by simp only [PadicComplex.coe_eq, map_mul]
  obtain ⟨zL, bL⟩ := cocycle_finset_sum_and_form_sum (A := A) hp co O'.toOpenSubgroup .univ zl fun i => ((t * a i : Qb p) : ℂ_[p])
  generalize hL : ∑ i, ((t * a i : Qb p) : ℂ_[p]) • l i = L at zL bL
  have e0 : ∀ v, L v = ∑ i, ((t * a i : Qb p) : ℂ_[p]) * l i v := fun v => by rw [← hL, Finset.sum_apply]; rfl
  have e1 : ∀ v, L v = t * ∑ i, (a i : ℂ_[p]) * l i v := fun v => by simp only [e0, cm, Finset.mul_sum, mul_assoc]
  have e2 : ∀ W : A.P, A.bz 1 L W = ∑ i, ((t * a i : Qb p) : ℂ_[p]) * X.ev W (G i) := fun W => by
    rw [bL, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← (hl i).2]; rfl
  have e3 : ∀ W : A.P, A.bz 1 L W = t * X.ev W (∑ i, a i • G i) := fun W => by
    rw [e2, (sum_smul_mem_and_ev_sum_smul₂ W.2.1 (fun i => (lG i).2.1 W) a).2]
    simp only [PadicComplex.coe_eq, map_mul, map_sum, Finset.mul_sum, mul_assoc]
  have hb : IsBoundedHom O L := ⟨zL, fun v o => by
    have := hM v o
    rw [Finset.sum_apply] at this
    rw [e1, norm_mul, PadicComplex.norm_extends]
    exact (mul_le_mul t1.le (this.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (inv_pos.2 M0).le).trans_eq (inv_mul_cancel₀ M0.ne')⟩
  have wv : A.HasWeight₂ O 1 L := ⟨zL, nearOne_mono (nearOne_and (nearOne_forall fun i => (hl i).1.2) (nearOne_forall fun i => nearOne_res_smul_eq (t * a i))) fun s o κ g v mv => by
    rw [e0, e0, galois_smul_sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [o.1 i κ g v mv, o.2 i]; ring⟩
  have z0 : ∀ i, A.bz 1 L (V i) = 0 := fun i => by
    rw [e3, (ze _).2 ⟨i, 1, ⟨one_mem _, (co_one A.mp).symm ▸ one_mem O⟩, one_smul _ _⟩]; simp
  refine ⟨L, k, V, ⟨⟨hb, wv, fun i => ?_⟩, fun j z ψ c ow nz zc h => ?_, ?_⟩, vS⟩
  · obtain ⟨J', j1, -, j2⟩ := (co p X hp _ _ _ Q _ A.mp O'.toOpenSubgroup).1
    obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp A.mp.rc.1
    have ej : (J' : Set X.Au) = A.LayerAutomorphismSet O := Set.ext j1
    obtain ⟨ρ, b, sh, bd⟩ := zo p X hp _ _ _ Q _ (j2 Q id continuousOn_id fun _ _ _ _ => rfl) n G (fun i => ((t * a i : Qb p) : ℂ_[p])) D 1 hD
      (fun i => ⟨fun s o => (lG i).1 s ((j1 s).1 o), fun W o => (lG i).2.1 ⟨W, o⟩, fun W w w' o => ((lG i).2.2 W w w' o).1⟩) (V i) (V i).2 fun j hj => by
        obtain rfl : j = 0 := by omega
        exact (e2 _).symm.trans (z0 i)
    exact ⟨ρ, b, ej ▸ sh, fun W o => (e2 W).symm ▸ bd W o⟩
  · have e4 : ∀ W, A.bz ψ.1 (ψ.1 - 1) W = z * t * X.ev W (∑ i, a i • G i) := fun W => by
      rw [((ri p X hp Q A O r x r1 fr).2.2.2 L hb).1 j z ψ ow, mul_assoc, ← e3]; rfl
    refine bb p X hp Q A O'.toOpenSubgroup _ ψ.1 c (z * t) tg gd (mul_ne_zero nz t2) zc e4 fun W o => ?_
    obtain ⟨i, cj⟩ := (ze W).1 o
    exact form_zero_at_conjugate_place hp co O'.toOpenSubgroup zc cj (h i) (by rw [e4, o]; simp)
  · rintro i _ ⟨o, mo, rfl⟩ qd
    have kl : ∀ v ∈ O, L v = 0 → lu v = 0 := fun v mv h => by
      obtain ⟨c, hc⟩ := (ec p Q O r x hp r1 fr).2.2.2.2.2 v mv
      have := Fintype.linearIndependent_iff.1 li (fun i => ⟨l i v, by
        rw [hc _ (zl i)]
        exact sum_mem fun j _ => mul_mem (IntermediateField.algebraMap_mem _ (c j : ℚ_[p])) (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))⟩)
        ((Finset.sum_congr rfl fun i _ => mul_comm _ _).trans ((mul_eq_zero.1 ((e1 v).symm.trans h)).resolve_left t2))
      rw [hβ v mv]
      exact Finset.sum_eq_zero fun i _ => by rw [show l i v = 0 from congrArg Subtype.val (this i), mul_zero]
    obtain ⟨c, c0, hc⟩ := ku (V ∘ i) _ ⟨o, mo, rfl⟩ (nearOne_mono (nearOne_and (nearOne_and gk qd) (nearOne_and wv.2 wu.2)) fun s ⟨⟨⟨κ, g⟩, q⟩, w1, w2⟩ γ hγ => by
      have mκ := (ch κ g.1 o).2 mo
      have mγ : ∀ j, (A.π ∘ γ) j ∈ O := fun j => (hγ j).1.2
      have := kl _ (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mγ 0) (inv_mem (mγ 1))) (inv_mem (mγ 2))) (mγ 3)) mo) (inv_mem mκ)) (by
        rw [additive_map_alternating_product zL mγ mo mκ, w1 κ g o mo, pow_one]
        exact sub_eq_zero.2 (q γ hγ))
      rw [additive_map_alternating_product wu.1 mγ mo mκ, w2 κ g o mo, pow_one] at this
      exact sub_eq_zero.1 this)
    exact ky i c c0 hc
end ProPGrothendieck.HyperbolicCurves
