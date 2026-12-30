import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.UniformIntegrability
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LawStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gd
section
variable {R G ι κ ν : Type} [CommRing R] [Group G] [Fintype ι] [Fintype κ] [Fintype ν] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M}
def inB (R : Type) [CommRing R] (ι : Type) (q : ν) : Matrix (ι × ν) ι R := fun y a => if y = (a, q) then 1 else 0
omit [Fintype ν] in
theorem act_blockInclusion_apply (q : ν) (x : ι → M.W) (y) : act M.W (inB R ι q) x y = if y.2 = q then x y.1 else 0 := by
  obtain ⟨a, c⟩ := y
  by_cases e : c = q <;> simp [act_apply, inB, e, ite_smul]
theorem pi_le {S : ν → M.Sub ι} {Y : M.Sub (ι × ν)} : Sub.pi S ≤ Y ↔ ∀ q, (S q).map (inB R ι q) ≤ Y := by
  refine ⟨fun h q => le_trans ?_ h, fun h => (Sub.map_one _).ge.trans (pi_map_le fun q => ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine Sub.mem_pi.2 fun c => ?_
    simp only [act_blockInclusion_apply]
    split_ifs with e
    exacts [e ▸ hx, Submodule.zero_mem _]
  · convert h q using 2; ext y a; simp [inB, one_apply]
theorem le_pi {S : ν → M.Sub ι} {Y : M.Sub (ι × ν)} : Y ≤ Sub.pi S ↔ ∀ q, Y.map (sel R fun a => (a, q)) ≤ S q :=
  ⟨fun h q _ a => let ⟨_, c, e⟩ := Sub.mem_map_selection_iff.1 a; e ▸ Sub.mem_pi.1 (h c) q,
    fun h x a => Sub.mem_pi.2 fun q => h q (Sub.mem_map_selection_iff.2 ⟨x, a, rfl⟩)⟩
theorem gradedTranslateSubmodule_pi {d : ι × ν → ℕ} {ρ : ι × ν → G} (f : ∀ a a', d a = d a' → ρ a = ρ a') (S : ν → M.Sub ι) :
    gradedTranslateSubmodule α d ρ (Sub.pi S) = Sub.pi fun q => gradedTranslateSubmodule α (fun a => d (a, q)) (fun a => ρ (a, q)) (S q) := by
  refine (ValLat.eq_of_le_of_val_le (pi_le.2 fun q => (map_gradedTranslateSubmodule_le_of_triangular (t := inB R ι q) (fun _ _ => f _ _) (fun a c => ?_) fun a c n => ?_).trans
    (gradedTranslateSubmodule_mono (pi_le.1 le_rfl q))) (le_of_eq ?_)).symm
  · by_cases e : a = (c, q) <;> simp [e, inB]
  · rw [(by_contra fun e => n (if_neg e) : a = (c, q))]
  · rw [val_eq_length, val_eq_length, length_graded_over_ring f, length_pi₂, length_pi₂]
    exact Finset.sum_congr rfl fun q _ => (length_graded_over_ring fun _ _ => f _ _).symm
theorem gradedTranslateSubmodule_const [Nonempty ι] (c : ℕ) (S : M.Sub ι) : gradedTranslateSubmodule α (fun _ => c) (fun _ => 1) S = S :=
  (ValLat.eq_of_le_of_val_le (((le_gradedPiece le_rfl fun _ _ => mem_vanishingOnSubmodule.2 fun _ n => (n rfl).elim).trans (α.one _ _).ge).trans
    (le_grR (d := fun _ => c) (ρ := fun _ => 1) (Classical.arbitrary _))) (length_graded_over_ring fun _ _ _ => rfl).le).symm
theorem pi_comap_blockInclusion_gradedTranslateSubmodule {d : ν → ℕ} (h : Function.Injective d) (S : M.Sub (ι × ν)) :
    (Sub.pi fun q => (gradedTranslateSubmodule α (fun a => d a.2) (fun _ => 1) S).comap (inB R ι q)) = gradedTranslateSubmodule α (fun a => d a.2) (fun _ => 1) S := by
  refine le_antisymm (pi_le.2 fun q => Sub.map_le_iff.2 le_rfl) (iSup_le fun a x hx => Sub.mem_pi.2 fun q => Sub.mem_comap.2 ?_)
  have z := mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule ((α.one (ι × ν) _).le hx))
  by_cases e : q = a.2
  · convert le_grR (α := α) (d := fun a : ι × ν => d a.2) (ρ := fun _ => 1) a hx
    ext y; rw [act_blockInclusion_apply]; split_ifs with c
    exacts [c ▸ rfl, (z y fun n => c ((h n).trans e.symm)).symm]
  · convert Submodule.zero_mem _
    ext y; rw [act_blockInclusion_apply]; split_ifs
    exacts [z _ fun n => e (h n), rfl]
theorem map_blockDiagonal_pi [DecidableEq ν] (t : ν → Matrix κ ι R) (S : ν → M.Sub ι) : (Sub.pi S).map (blockDiagonal t) = Sub.pi fun q => (S q).map (t q) := by
  have e : ∀ x q, (fun a => act M.W (blockDiagonal t) x (a, q)) = act M.W (t q) fun a => x (a, q) := fun x q => by
    ext a; simp [act_apply, blockDiagonal_apply, Fintype.sum_prod_type, ite_smul]
  refine Sub.ext fun y => ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact Sub.mem_pi.2 fun q => ⟨_, Sub.mem_pi.1 hx q, (e x q).symm⟩
  · choose x a c using Sub.mem_pi.1 h
    exact ⟨fun p => x p.2 p.1, Sub.mem_pi.2 a, funext fun p => congrFun ((e (fun p => x p.2 p.1) p.2).trans (c p.2)) p.1⟩
end
section
variable {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N) {x : ∀ j, Fil (T j)}
theorem lim_le_cls (h : Fil.UniformlySquareIntegrable 𝒰 x) {c' c} (l : c' < c) : (U.lim x).step c ≤ U.cls fun j => (x j).step c' := U.lim_step h c ▸ iInf₂_le c' l
theorem cls_le_lim (h : Fil.UniformlySquareIntegrable 𝒰 x) (c) : U.cls (fun j => (x j).step c) ≤ (U.lim x).step c :=
  U.lim_step h c ▸ le_iInf₂ fun _ l => lim_anti U x (le_of_lt l)
theorem rat_two {c' c : ℝ} (l : c' < c) : ∃ a' a : ℚ, c' < a' ∧ (a' : ℝ) < a ∧ (a : ℝ) < c :=
  let ⟨a, h, k⟩ := exists_rat_btwn l; let ⟨a', h', k'⟩ := exists_rat_btwn h; ⟨a', a, h', k', k⟩
theorem le_of_rat {u v : Fil N} {A : ℝ → N} (h : ∀ c' c, c' < c → u.step c ≤ A c') (k : ∀ a' a : ℚ, (a' : ℝ) < a → A a ≤ v.step a') : u ≤ v :=
  fun c => v.left c ▸ le_iInf₂ fun _ l => let ⟨_, _, a₁, a₂, a₃⟩ := rat_two l; ((h _ _ a₃).trans (k _ _ a₂)).trans (v.anti a₁.le)
end
variable {b : Base} {R G R' G' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] {ι κ ν : ExponentialSizeIndexSets b}
theorem most_rat {p : ℚ → ℚ → (∀ j, ν.ι j) → Prop} (h : ∀ a' a : ℚ, (a' : ℝ) < a → ∀ᶠ q in most ν, p a' a q) :
    ∀ᶠ q in most ν, ∀ a' a : ℚ, (a' : ℝ) < a → p a' a q :=
  eventually_countable_forall.2 fun a' => eventually_countable_forall.2 fun a => eventually_countable_forall.2 (h a' a)
namespace UltrafilterModuleSystem
variable (S : UltrafilterModuleSystem b R G)
theorem opc {θ : Mat R κ ι} (h : S.AsymptoticMatrixCondition θ) (x) : (S.opV θ h).f ((S.U ι).cls x) = (S.U κ).cls fun j => S.mp (θ j) (x j) := S.op_cls θ h x
theorem le_hull (𝒱 : RenamingMatrixPairSets R G κ ι) (u : ∀ j, S.T ι j) {j g θ} (h : (g, θ) ∈ 𝒱 j) :
    (((S.a j).hom g).app _ (S.e (u j))).map θ ≤ S.e (S.hull 𝒱 u j) := (S.hull_le (𝒱 := 𝒱) (u := u)).1 le_rfl (g, θ) h
theorem asymptoticCondition_blockDiagonal_iff (θ : ∀ j, ν.ι j → Matrix (κ.ι j) (ι.ι j) (R j)) : S.AsymptoticMatrixCondition (blockDiagonalFamily θ) ↔ ∀ᶠ q in most ν, S.AsymptoticMatrixCondition fun j => θ j (q j) := by
  have e : S.AsymptoticMatrixCondition (blockDiagonalFamily θ) ↔ ν.Lil fun j => ∑ q, (card (ι.ι j) + card (κ.ι j) - 2 * S.rk (θ j q)) / card (ι.ι j) := tendsto_congr fun j => by
    have := (ι.pos j).ne'; have := (ν.pos j).ne'
    beta_reduce
    rw [S.rk_eq, ← Sub.pi_top, map_blockDiagonal_pi, length_pi₂]
    simp only [S.rk_eq, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_prod, Nat.cast_mul]
    field_simp
  have p : ∀ j q, 0 ≤ (card (ι.ι j) + card (κ.ι j) - 2 * S.rk (θ j q)) / card (ι.ι j) := fun j q =>
    div_nonneg (by have := S.rk_le (θ j q); linarith) (ι.pos j).le
  refine e.trans ⟨most_zero p, fun h => (negligible_sum_iff_eventually_most_tendsto_zero 3 p (h.exists.choose_spec.sim.le.mono fun j a q => ?_)).2 h⟩
  rw [div_le_iff₀ (ι.pos j)]; linarith [S.rk_nn (θ j q)]
abbrev ps (z : ∀ j, ν.ι j → Fil (S.T ι j)) (j : ℕ) : Fil (S.T (ι.mul ν) j) := (S.piV ι ν j).fil (FamT.toFil _ (z j))
abbrev pl (z : ∀ j, ν.ι j → S.T ι j) : S.N (ι.mul ν) := (S.U _).cls fun j => (S.piV ι ν j).f (z j)
theorem e_pi' {j} (x : ν.ι j → S.T ι j) : S.e ((S.piV ι ν j).f x) = Sub.pi fun q => S.e (x q) := S.e_pi x
variable {S} {S' : UltrafilterModuleSystem b R' G'} {z z' : ∀ j, ν.ι j → Fil (S.T ι j)} {x x' : S.X (ι.mul ν)} {y y' : (∀ j, ν.ι j) → S.X ι}
theorem uniformIntegrable_blocks_iff : Fil.UniformlySquareIntegrable b.U (S.ps z) ↔ Fil.UniformlySquareIntegrable b.U (tf z) :=
  ⟨fun h => h.of_law (.of_forall fun _ => (Fil.law_mapVal _ _ _ _).symm), fun h => h.of_law (.of_forall fun _ => Fil.law_mapVal _ _ _ _)⟩
theorem isDirectSum_lim_of_unifIntegrable (h : Fil.UniformlySquareIntegrable b.U (S.ps z)) : S.IsDirectSumOfPieces ((S.U _).lim (S.ps z)) fun q => (S.U ι).lim fun j => z j (q j) :=
  ⟨z, h, rfl, (eventually_most_uniformIntegrable (uniformIntegrable_blocks_iff.1 h)).mono fun _ a => ⟨a, rfl⟩⟩
theorem IsDirectSumOfPieces.congr (h : S.IsDirectSumOfPieces x y) (e : ∀ᶠ q in most ν, y q = y' q) : S.IsDirectSumOfPieces x y' :=
  let ⟨z, a, c, d⟩ := h; ⟨z, a, c, (d.and e).mono fun _ k => ⟨k.1.1, k.1.2.trans k.2⟩⟩
theorem productClass_le_iff {u u' : ∀ j, ν.ι j → S.T ι j} : S.pl u ≤ S.pl u' ↔ ∀ᶠ q in most ν, (S.U ι).cls (fun j => u j (q j)) ≤ (S.U ι).cls fun j => u' j (q j) := by
  simp only [RkLat.IsUltra.cls_le_cls]
  refine (tendsto_congr fun j => ?_).trans (negligible_sum_iff_eventually_most_tendsto_zero (f := fun j q => ValLat.rel (u j q) (u' j q)) 1 (fun _ _ => ValLat.rel_nonneg _ _)
    (.of_forall fun j q => (sub_le_self _ (RkLat.val_nonneg _)).trans ((RkLat.val_le_mass _).trans_eq S.mass_T)))
  beta_reduce
  exact (congrArg₂ (· - ·) (LengthPreservingMonotoneMap.hv _ _) ((congrArg val (S.pi_inf (u j) (u' j)).symm).trans (LengthPreservingMonotoneMap.hv _ _))).trans
    ((FamT.val_sub _ _).trans (div_eq_inv_mul _ _).symm)
theorem IsDirectSumOfPieces.map (k : ∀ j, ν.ι j → LengthPreservingMonotoneMap (S.T ι j) (S'.T κ j)) (F : LengthPreservingMonotoneMap (S.N (ι.mul ν)) (S'.N (κ.mul ν)))
    (e : ∀ u, F.f (S.pl u) = S'.pl fun j q => (k j q).f (u j q)) (h : S.IsDirectSumOfPieces x y) :
    S'.IsDirectSumOfPieces (F.fil x) fun q => (um (S.U ι) (S'.U κ) fun j => k j (q j)).fil (y q) := by
  obtain ⟨z, a, rfl, d⟩ := h
  have u : Fil.UniformlySquareIntegrable b.U (S'.ps fun j q => (k j q).fil (z j q)) :=
    uniformIntegrable_blocks_iff.2 ((uniformIntegrable_blocks_iff.1 a).of_law (.of_forall fun j => Fil.law_mapVal (famV k j).f (famV k j).hv (famV k j).ht (Gr.tf z j)))
  refine ⟨fun j q => (k j q).fil (z j q), u, (fil_lim (S.U _) (S'.U _) F a u fun c => e fun j q => (z j q).step c).symm, d.mono fun q a => ?_⟩
  have t := ultraproductMap_lim (S.U ι) (S'.U κ) (fun j => k j (q j)) a.1
  rw [a.2] at t
  exact ⟨t.1, t.2.symm⟩
theorem IsDirectSumOfPieces.two (h : S.IsDirectSumOfPieces x y) (h' : S.IsDirectSumOfPieces x' y') : ∃ f g : ∀ j, ν.ι j → ℝ,
    (Tendsto (fun j => (∑ q, f j q ^ 2) / card (ν.ι j)) b.U (𝓝 (dist x x' ^ 2)) ∧ IsUniformlyIntegrableFamily (fun j q => f j q ^ 2) ∧
      ∀ᶠ q in most ν, Tendsto (fun j => f j (q j)) b.U (𝓝 (dist (y q) (y' q)))) ∧
    Tendsto (fun j => (∑ q, g j q) / card (ν.ι j)) b.U (𝓝 (ip x x')) ∧ IsUniformlyIntegrableFamily g ∧ ∀ᶠ q in most ν, Tendsto (fun j => g j (q j)) b.U (𝓝 (ip (y q) (y' q))) := by
  obtain ⟨z, a, rfl, d⟩ := h
  obtain ⟨z', a', rfl, d'⟩ := h'
  have u := fun {f} => (uniformIntegrable_norm_sq (fun _ => S.mass_T) (uniformIntegrable_blocks_iff.1 a)).of_le (f := f) (uniformIntegrable_norm_sq (fun _ => S.mass_T) (uniformIntegrable_blocks_iff.1 a')) 2
  have i : ∀ j q, |ip (z j q) (z' j q)| * 2 ≤ nrm (z j q) ^ 2 + nrm (z' j q) ^ 2 := fun j q => by
    nlinarith [abs_coneInner_le (z j q) (z' j q), sq_nonneg (nrm (z j q) - nrm (z' j q))]
  refine ⟨fun j q => dist (z j q) (z' j q), fun j q => ip (z j q) (z' j q), ⟨(((S.U _).tendsto_dist a a').pow 2).congr fun j => ?_,
    u (.of_forall fun j q => ?_), (d.and d').mono fun q k => k.1.2 ▸ k.2.2 ▸ (S.U ι).tendsto_dist k.1.1 k.2.1⟩,
    ((S.U _).tendsto_inner_lim a a').congr fun j => ?_, u (.of_forall fun j q => ?_),
    (d.and d').mono fun q k => k.1.2 ▸ k.2.2 ▸ (S.U ι).tendsto_inner_lim k.1.1 k.2.1⟩
  · rw [(LengthPreservingMonotoneMap.iso S.pi_inf).1.dist_eq, FamT.dist_toFil, div_eq_inv_mul]; rfl
  · simp only [abs_pow, sq_abs]; rw [dist_sq_eq]; linarith [i j q, neg_abs_le (ip (z j q) (z' j q))]
  · rw [map_coneInner (LengthPreservingMonotoneMap.iso S.pi_inf).1 (Fil.mapVal_zero _ _ _), inner_toFiltration_eq_mul_sum, div_eq_inv_mul]; rfl
  · simp only [abs_pow, sq_abs]; linarith [i j q, abs_nonneg (ip (z j q) (z' j q))]
variable (S ι) in
def gV (d : ∀ j, ν.ι j → ℕ) (j : ℕ) : LengthPreservingMonotoneMap (S.T (ι.mul ν) j) (S.T (ι.mul ν) j) := S.grV (ι.mul ν) j (fun a => d j a.2) fun _ => 1
variable {d : ∀ j, ν.ι j → ℕ}
theorem embed_blockGraded_eq_gradedTranslateSubmodule (j) (u : S.T (ι.mul ν) j) : S.e ((S.gV ι d j).f u) = gradedTranslateSubmodule (S.a j) (fun a : ι.ι j × ν.ι j => d j a.2) (fun _ => 1) (S.e u) :=
  S.e_gr (ι := ι.mul ν) (fun a => d j a.2) (fun _ => 1) u fun _ _ _ => rfl
theorem blockGraded_pi (j) (u : ν.ι j → S.T ι j) : (S.gV ι d j).f ((S.piV ι ν j).f u) = (S.piV ι ν j).f u := by
  refine S.ext' ((embed_blockGraded_eq_gradedTranslateSubmodule j _).trans ?_)
  rw [S.e_pi', gradedTranslateSubmodule_pi fun _ _ _ => rfl]
  exact congrArg Sub.pi (funext fun q => gradedTranslateSubmodule_const (d j q) _)
theorem exists_factor_graded_through_product (i : ∀ j, Function.Injective (d j)) (j) :
    ∃ f : LengthPreservingMonotoneMap (S.T (ι.mul ν) j) (MeanLengthFamily ν.ι (S.T ι) j), ∀ u, (S.piV ι ν j).f (f.f u) = (S.gV ι d j).f u := by
  let f : S.T (ι.mul ν) j → ν.ι j → S.T ι j := fun u q => S.e.symm (Sub.comap (inB (R j) (ι.ι j) q) (S.e ((S.gV ι d j).f u)))
  have e : ∀ u, (S.piV ι ν j).f (f u) = (S.gV ι d j).f u := fun u => by
    refine S.ext' ((S.e_pi' _).trans ?_)
    have := pi_comap_blockInclusion_gradedTranslateSubmodule (ι := ι.ι j) (α := S.a j) (i j) (S.e u)
    rw [← embed_blockGraded_eq_gradedTranslateSubmodule] at this
    exact (congrArg Sub.pi (funext fun q => S.e.apply_symm_apply _)).trans this
  have v : ∀ u, val (L := MeanLengthFamily ν.ι (S.T ι) j) (f u) = val u := fun u => ((S.piV ι ν j).hv _).symm.trans ((congrArg val (e u)).trans (LengthPreservingMonotoneMap.hv _ _))
  exact ⟨⟨⟨f, fun _ _ l q => S.e.symm.monotone (Sub.comap_mono _ (S.e.monotone ((S.gV ι d j).f.monotone l)))⟩, v,
    RkLat.eq_top_of_val ((mass_eq (S.piV ι ν j)).symm.trans (v ⊤).symm).le⟩, e⟩
theorem exists_pieces_iff_graded (x : S.X (ι.mul ν)) (d : ∀ j, ν.ι j → ℕ) (i : ∀ j, Function.Injective (d j)) :
    (∃ y, S.IsDirectSumOfPieces x y) ↔ S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 x = x := by
  change _ ↔ (um (S.U _) (S.U _) (S.gV ι d)).fil x = x
  constructor
  · rintro ⟨-, z, a, rfl, -⟩
    have s : (fun j => (S.gV ι d j).fil (S.ps z j)) = S.ps z := funext fun j => Fil.ext (funext fun c => blockGraded_pi j fun q => (z j q).step c)
    have m := (ultraproductMap_lim (S.U _) (S.U _) (S.gV ι d) (x := S.ps z) a).2
    rw [s] at m
    exact m
  · intro h
    obtain ⟨w, a, rfl⟩ := lim_surj (S.U _) b.le x
    choose f e using exists_factor_graded_through_product (S := S) (ι := ι) i
    choose z hz using fun j => (FamT.filEquiv _).surjective ((f j).fil (w j))
    have s : S.ps z = fun j => (S.gV ι d j).fil (w j) := funext fun j =>
      (congrArg (S.piV ι ν j).fil (hz j)).trans (Fil.ext (funext fun c => e j ((w j).step c)))
    have m := ultraproductMap_lim (S.U _) (S.U _) (S.gV ι d) a
    rw [← s] at m
    rw [h.symm.trans m.2]
    exact ⟨_, isDirectSum_lim_of_unifIntegrable m.1⟩
end UltrafilterModuleSystem

end JetModuleSystems
