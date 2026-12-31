import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.TraceInvariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.OuterSemilinearAction

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (Fr bc TransformsBy cb)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem j2_of (jd : RigidityOfNilpotentPart) (je : FirstJetsAtFiniteOrderCharacters) : J2 := fun p _ X G g1 g2 g3 Θ T O y l z nt rg op hO hl tl hz ψ cψ n1 ⟨_, n, hn⟩ hs k hk B γ on hγ => by
  classical
  obtain ⟨ζ, c, c1, cm, hζ⟩ := (jd p X G g1 g2 g3 Θ nt rg).2 z hz
  obtain ⟨R, _, _, _, _, _, χ, σ, cχ, cs, hσ, sp, -, _, _, hf⟩ := je p X O n hO
  obtain ⟨f, f1, f2, f3⟩ := hf ψ cψ n1 hn
  have := f.toRingHom.domain_nontrivial
  have := IsModuleTopology.isTopologicalRing ℚ_[p] R
  let b := finBasis ℚ_[p] R
  have : T2Space R := .of_injective_continuous b.equivFun.injective (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)
  obtain ⟨⟨e, he, ke⟩, kl⟩ := as_to.1 hk
  obtain ⟨r, L, l1, l2, l3, l4, l5⟩ := j1_co hO χ σ cs hσ sp
  obtain ⟨su, A, a1, a2, a3⟩ := l5 e k ke fun y => j1_fix hO.1 χ cχ fun l cl => kl l cl y
  obtain ⟨t1, t2⟩ := f3 k A B a1 on (continuous_induced_rng.2 (((continuous_frame_action e).comp continuous_subtype_val).congr fun y => (ke y).symm)) fun u v => Subtype.ext (by simp [ke])
  obtain rfl : γ = f (L e⁻¹).trace := (a2.map f).mul_right_cancel (by rw [← map_mul, a3, map_pow, t1, t2, hγ, f2])
  let i := algebraMap ℂ_[p] (DualNumber ℂ_[p])
  have q := j2_tr (ζ := fun ι _ _ ρ => (ζ ι ρ).map i) ⟨by beta_reduce; rw [(hζ Unit Unit 1 1 continuous_const continuous_const).2.1 rfl]; simp, fun ι κ _ _ _ _ ρ ρ' a a' => ⟨fun M m =>
      (Matrix.map_mul (f := i) (L := bc M)).symm.trans ((congrArg (Matrix.map · i) ((hζ ι κ ρ ρ' a a').2.2.2.1 M (.of_forall m))).trans Matrix.map_mul), by
      beta_reduce; rw [(hζ ι κ ρ ρ' a a').2.2.2.2 (SurfaceGroupOuterActions.matrixRepTensor ρ ρ') fun _ => rfl]; exact Matrix.ext fun _ _ => map_mul i _ _⟩⟩ σ cs L l1 l2 l3 (continuous_matrix fun u v => continuous_action_comp σ b cs continuous_id ((l3.comp continuous_inv).matrix_elem u v)) e su
    (fun d ρ a s => (cm _ ρ ⟨a, fun u m => (l4 u⁻¹ 1 O.one_mem (by rw [map_inv, show X.κ u = 1 from m, inv_one, map_one])).elim (s u),
      Filter.mem_of_superset (hO.1.mem_nhds O.one_mem) fun u m => (l4 _ _ (O.inv_mem m) (by rw [map_inv, map_inv, (X.inn 1 u).2.1])).elim (s _)⟩ e he).map i.mapMatrix) f
  generalize (L e⁻¹).trace = g at q ⊢
  let φ j (u : X.Q) := if h : u ∈ O then b.repr (χ ⟨u, h⟩) j else 0
  have cρ : Continuous (dualRepMatrixHom (j2S σ)) := j2_con cs
  have tf : TransformsBy (dualRepMatrixHom (j2S σ)) φ := ⟨cρ, fun j => ⟨?_, fun u v => ?_⟩⟩
  rotate_left
  · rw [← continuousOn_univ, ← Set.union_compl_self (O : Set X.Q)]
    exact (continuousOn_iff_continuous_domRestrict.2 (((IsModuleTopology.continuous_of_linearMap (b.coord j)).comp cχ).congr fun y => by exact (dif_pos (t := fun h => b.repr (χ ⟨y, h⟩) j) (e := fun _ => 0) y.2).symm)).union_of_isClosed
      (continuousOn_const.congr fun y m => dif_neg m) (O.isClosed_of_isOpen hO.1) hO.1.isClosed_compl
  · by_cases m : v ∈ O
    · have m' := hO.2 _ (continuous_frame_action u⁻¹) v m
      simp only [φ, dif_pos m, dif_pos m', ← hσ u⁻¹ ⟨v, m⟩ ⟨_, m'⟩ rfl]
      conv_lhs => rw [← b.sum_repr (χ _), map_sum]
      simp only [map_smul, map_sum]
      simp [dualRepMatrixHom, j2S, LinearMap.toMatrix_apply, mul_comm, b]
    · simp [φ, m, show X.κ u⁻¹ v ∉ O from fun o => m (by simpa using hO.2 _ (continuous_frame_action u) _ o), -map_inv]
  have cv (v) (u : O) : cb φ v u = b.constr ℚ_[p] v (χ u) := by simp [cb, φ, Basis.constr_apply_fintype]
  have c0 (v) (u) (m : u ∉ O) : cb φ v u = 0 := by simp [cb, φ, m]
  have cl (m : DualNumber ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p]) (a) : b.constr ℚ_[p] (fun j => m (f (b j))) a = m (f a) := LinearMap.congr_fun (b.constr_self ℚ_[p] (m ∘ₗ f.toLinearMap)) a
  have x0 := cl (TrivSqZeroExt.fstHom ℚ_[p] ℂ_[p] ℂ_[p]).toLinearMap
  have x1 := cl ((TrivSqZeroExt.sndHom ℂ_[p] ℂ_[p]).restrictScalars ℚ_[p])
  change ∀ a, b.constr ℚ_[p] (fun j => (f (b j)).fst) a = (f a).fst at x0
  change ∀ a, b.constr ℚ_[p] (fun j => (f (b j)).snd) a = (f a).snd at x1
  have lc : IsLocallyConstant (cb φ fun j => (f (b j)).fst) := by
    have : Finite (insert 0 (Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).toFinset : Finset ℂ_[p]) := inferInstance
    refine ((IsLocallyConstant.iff_continuous _).2 ((SurfaceGroupOuterActions.continuous_combination_of_transformsBy tf _).subtype_mk (p := (· ∈ (insert 0 (Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).toFinset : Finset ℂ_[p]))) fun u => ?_)).comp Subtype.val
    rw [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos n)]
    exact (em' (u ∈ O)).imp (c0 _ u) fun m => by rw [cv _ ⟨u, m⟩, x0, f1]; exact hn _
  have ml : (cb φ fun j => (f (b j)).snd) = (cb φ fun j => (f (b j)).fst) * l := funext fun u => by
    by_cases m : u ∈ O
    · rw [Pi.mul_apply, cv _ ⟨u, m⟩, cv _ ⟨u, m⟩, x0, x1, f1, hs]
    · rw [Pi.mul_apply, c0 _ u m, c0 _ u m, zero_mul]
  have ev := op _ _ _ tf fun j => (f (b j)).snd
  rw [ml, j1_lc nt op hO.1 hl lc, tl, mul_smul_comm, ← ml] at ev
  have ez := (hζ _ _ _ _ cρ cρ).2.2.1 _ ((b.constr ℚ_[p]).injective (LinearMap.ext_on_range sp fun u => (cv _ u).symm.trans
    ((congrFun (ev.symm.trans ((SurfaceGroupOuterActions.ntL φ).map_smul z _).symm) u).trans (cv _ u))))
  have : (f g).snd = c * (f g).snd := by
    conv_lhs => rw [← q]
    have ez := fun j => congrFun ez j
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at ez
    rw [← x1 g]
    simp [familyActionOnLinearMaps, Basis.constr_apply_fintype, TrivSqZeroExt.snd_sum, i, TrivSqZeroExt.algebraMap_eq_inl, b, ez, Finset.mul_sum]
  exact (mul_eq_zero.1 (by linear_combination this : (1 - c) * (f g).snd = 0)).resolve_left (sub_ne_zero.2 c1.symm)
end ProPGrothendieck.IR
