import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.BorelFrames.Frame
import Gln.Functoriality.Statements.Assembly.LocalLanglands.TransposeInverse
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.GelfandKazhdanDual
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.X.A12.Tr
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AutomorphicRepresentationsGL (rec')
variable {ι : Type} [Fintype ι]

section
variable {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} {g : ι → G} {c : ι → ℂ} {ρ ρ' : Rp G}
variable (U g ρ) in
def ann : Submodule ℂ (ι → ℂ) :=
  ⨅ y ∈ {y : ρ.Y | ∀ u ∈ U, ρ.π u y = y}, LinearMap.ker (Fintype.linearCombination ℂ fun i => ρ.π (g i) y)

theorem mem_ann : c ∈ ann U g ρ ↔ ∀ y, (∀ u ∈ U, ρ.π u y = y) → ∑ i, c i • ρ.π (g i) y = 0 := by
  simp [ann, Fintype.linearCombination_apply]

theorem ann_iso (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : ann U g ρ = ann U g ρ' := by
  obtain ⟨e, h⟩ := h
  ext c
  simp only [mem_ann, e.surjective.forall, ← h, e.injective.eq_iff, ← e.map_smul, ← map_sum, e.map_eq_zero_iff]

theorem ann_comp (θ : G →* G) : ann U g ⟨ρ.Y, ρ.π.comp θ⟩ = ann (U.map θ) (θ ∘ g) ρ := by
  ext c; simp [mem_ann]

theorem mem_ann_quo {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P : Submodule ℂ (G → Y)} (inv : SymplecticTransfer.IsRightInvariantSpace P) (irr : AutomorphicRepresentationsGL.IrrFn P) [Nontrivial ρ.Y]
    (q : AutomorphicComparison.Quo P ρ) : c ∈ ann U g ρ ↔ ∀ f ∈ P, (∀ u ∈ U, ∀ a, f (a * u) = f a) → ∀ a, ∑ i, c i • f (a * g i) = 0 := by
  obtain ⟨T, inj, m, h⟩ := AutomorphicRepresentationsGL.Lc.quo_emb inv irr q
  have : LinearMap.range T = P := (irr.2 _ (by rintro _ ⟨y, rfl⟩; exact m y) (by rintro g _ ⟨y, rfl⟩; exact ⟨_, h g y⟩)).resolve_left
    fun e => LinearMap.ne_zero_of_injective inj (LinearMap.range_eq_bot.1 e)
  rw [mem_ann, ← this]
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff, ← inj.eq_iff]
  simp [h, funext_iff, SymplecticTransfer.rt]
end

variable {x : WeilDeligneTheory.Pt} {n : ℕ} {U : Subgroup (GLv (Fin n) x.v)} (hU : IsCompact (U : Set (GLv (Fin n) x.v)))

theorem ann_th (g : ι → GLv (Fin n) x.v) (ρ) : ann U g (AutomorphicRepresentationsGL.Red.th ρ) = ann (U.map SymplecticTransfer.starGLHom) (SymplecticTransfer.starGL ∘ g) ρ :=
  (ann_iso (ρ := AutomorphicRepresentationsGL.Red.th ρ) (ρ' := ⟨ρ.Y, ρ.π.comp SymplecticTransfer.starGLHom⟩) ⟨.refl ℂ ρ.Y, fun g y => LinearMap.congr_fun (AutomorphicRepresentationsGL.Red.th_pi ρ g) y⟩).trans
    (ann_comp SymplecticTransfer.starGLHom)

include hU in
theorem exists_flat (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) : ∃ H : (Fin β.r → ℂ) → GLv (Fin n) x.v → ℂ,
    (∀ a, Continuous (H · a)) ∧ (∀ z a, H z a * H (-z) a = 1) ∧ (∀ z, ∀ u ∈ U, ∀ a, H z (a * u) = H z a) ∧
    ∀ z w, ∀ f ∈ ParabolicInducedSpace β π w, SymplecticTransfer.FSmooth (fun a => H z a • f a) → (fun a => H z a • f a) ∈ ParabolicInducedSpace β π (z + w) := by
  let P : Subgroup (GLv (Fin n) x.v) := ⟨⟨⟨{p | ∃ l, β.HasLeviComponent l p}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩⟩, _, .one⟩, fun ⟨_, a⟩ => ⟨_, a.inv⟩⟩
  let χ (i) (p : GLv (Fin n) x.v) : ℝ := ‖(p.val.submatrix (fun a : β.B i => a.1) fun a : β.B i => a.1).det‖
  have e {l p} (h : β.HasLeviComponent l p) (i) : χ i p = ‖(l i).val.det‖ := congrArg (‖Matrix.det ·‖) (Matrix.ext (h.2 i))
  choose h pos right left using fun i => exists_height P hU (χ := χ i) (Units.continuous_val.matrix_submatrix _ _).matrix_det.norm
    (fun p ⟨l, a⟩ => e a i ▸ norm_pos_iff.2 (l i).det_ne_zero) fun p ⟨l, a⟩ q ⟨l', b⟩ => by
      rw [e a, e b, e (a.mul b), ← norm_mul, ← Matrix.det_mul]; rfl
  have ne (i a) : (h i a : ℂ) ≠ 0 := mod_cast (pos i a).ne'
  refine ⟨fun z a => ∏ i, (h i a : ℂ) ^ z i, fun a => continuous_finset_prod _ fun i _ => (continuous_apply i).const_cpow (.inl (ne i a)),
    fun z a => ?_, fun z u m a => by simp only [right _ _ u m], fun z w f hf s => AutomorphicComparison.mem_parabolicInducedSpace.2 ⟨s, fun l p a k => ?_⟩⟩
  · rw [← Finset.prod_mul_distrib]; simp [← Complex.cpow_add _ _ (ne _ a)]
  · simp only [(AutomorphicComparison.mem_parabolicInducedSpace.1 hf).2 l p a k, map_smul, smul_smul, ← Finset.prod_mul_distrib]
    refine congrArg (· • _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [left i a p ⟨l, k⟩, e k, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (pos i a).le, Pi.add_apply, add_assoc,
      Complex.cpow_add (z i) _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (l i).det_ne_zero))]
    ring

def fam {m : ℕ} (φ : Fin m → WeilDeligneTheory.Par x) (t : Fin m → ℝ) : WeilDeligneTheory.Par x := ∑ j, AutomorphicRepresentationsGL.Lc.twP (-(t j * Complex.I)) (φ j)

theorem unlinked {m : ℕ} {φ : Fin m → WeilDeligneTheory.Par x} (h : ∀ j, LocalLanglandsCorrespondence.SmP (φ j)) (t) : SymmetricPowerDeduction.Loc.Unlinked (fam φ t) := SolubleTowers.SmallParameters.unl fun a ha => by
  obtain ⟨j, -, k⟩ := Multiset.mem_sum.1 ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 k
  simpa [AutomorphicRepresentationsGL.Lc.tw1] using h j b hb

theorem exists_family (P : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems) {m : ℕ} {d : Fin m → ℕ} (pos : ∀ j, 0 < d j) (hn : ∑ j, d j = n) (σ : ∀ j, Rp (GLv (Fin (d j)) x.v))
    (good : ∀ j, (σ j).Good) (sm : ∀ j, LocalLanglandsCorrespondence.SmP (rec' x _ (σ j))) : ∃ ρ : (Fin m → ℝ) → Rp (GLv (Fin n) x.v),
    (∀ t, (ρ t).Good) ∧ (∀ t, rec' x _ (ρ t) = fam (fun j => rec' x _ (σ j)) t) ∧
    ∀ (ι : Type) [Fintype ι] (U : Subgroup (GLv (Fin n) x.v)) (g : ι → _), IsOpen (U : Set (GLv (Fin n) x.v)) → IsCompact (U : Set (GLv (Fin n) x.v)) →
      IsClosed {z : (Fin m → ℝ) × (ι → ℂ) | z.2 ∈ ann U g (ρ z.1)} := by
  subst hn
  let β := LocalCorrespondence.SegmentClassification.bl d pos
  obtain ⟨π, gπ, eπ⟩ : ∃ π : ∀ j, Rp (GLv (β.B j) x.v), (∀ j, (π j).Good) ∧ ∀ j, rec' x _ (π j) = rec' x _ (σ j) :=
    ⟨fun j => AutomorphicRepresentationsGL.reidx (LocalCorrespondence.SegmentClassification.blE d pos j) (σ j), fun j => AutomorphicRepresentationsGL.Lc.good_reidx _ (good j), fun j => AutomorphicRepresentationsGL.Lc.rec_reidx P _ (good j)⟩
  let z (t : Fin m → ℝ) (j : Fin β.r) : ℂ := -(t j * Complex.I)
  have cz : Continuous z := continuous_pi fun j : Fin m => by simp only [z]; fun_prop
  choose ρ gρ q using fun t => AutomorphicRepresentationsGL.Ld.ex_quo (z := z t) gπ
  have e (t) : ∑ j, rec' x _ ((π j).tw (z t j)) = fam (fun j => rec' x _ (σ j)) t :=
    Finset.sum_congr rfl fun j _ => by rw [AutomorphicRepresentationsGL.Lc.rec_tw LocalCoefficients.wlf P (gπ j), eπ]
  have zelevinsky (t) := AutomorphicRepresentationsGL.Lc.zelevinsky_irreducible_induced_and_rec_eq_sum LocalCoefficients.wlf P (fun j => AutomorphicRepresentationsGL.Lc.good_tw (gπ j) (z t j)) (e t ▸ unlinked sm t)
  simp only [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq, e] at zelevinsky
  refine ⟨ρ, gρ, fun t => (zelevinsky t).2 _ (gρ t) (q t), fun ι _ U g op cpt => ?_⟩
  obtain ⟨H, cont, inv, right, mem⟩ := exists_flat cpt β π
  have flat (z) {w f} (m : f ∈ ParabolicInducedSpace β π w) (k : ∀ u ∈ U, ∀ a, f (a * u) = f a) := mem z w f m <|
    isOpen_iff_forall_mem_open.2 fun b hb => ⟨_, by
      rintro _ ⟨u, hu, rfl⟩
      exact (funext fun a => by simp only [SymplecticTransfer.rt, ← mul_assoc, k u hu, right _ u hu]).trans hb, isOpenMap_mul_left b _ op, 1, U.one_mem, mul_one b⟩
  have key (t c) : c ∈ ann U g (ρ t) ↔ ∀ f ∈ ParabolicInducedSpace β π 0, (∀ u ∈ U, ∀ a, f (a * u) = f a) → ∀ a, ∑ i, c i • H (z t) (a * g i) • f (a * g i) = 0 := by
    have := (gρ t).2.1
    rw [mem_ann_quo (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (zelevinsky t).1 (q t)]
    refine ⟨fun h f m k => h _ (add_zero (z t) ▸ flat (z t) m k :) fun u hu a => by simp only [k u hu, right _ u hu], fun h f m k => ?_⟩
    simpa only [smul_smul (H _ _), inv, one_smul] using
      h _ (neg_add_cancel (z t) ▸ flat (-z t) m k :) fun u hu a => by simp only [k u hu, right _ u hu]
  simp only [key, Set.setOf_forall]
  refine isClosed_biInter fun f _ => isClosed_iInter fun _ => isClosed_iInter fun a => ?_
  simp only [← Module.forall_dual_apply_eq_zero_iff ℂ (V := PiTensorProduct ℂ _), Set.setOf_forall, map_sum, map_smul, smul_eq_mul]
  exact isClosed_iInter fun l => isClosed_eq (continuous_finset_sum _ fun i _ =>
    (continuous_apply i).snd'.mul (((cont _).comp cz).fst'.mul continuous_const)) continuous_const

end ArtinSoluble.X.A12.Tr
