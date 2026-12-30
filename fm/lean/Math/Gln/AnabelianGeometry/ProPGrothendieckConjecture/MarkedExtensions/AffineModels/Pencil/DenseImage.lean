import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Pencil.Coordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.ZariskiClosure

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceZariskiDensity IntermediateField
open scoped Matrix Classical
theorem isZariskiDenseSetOfMaps_of_open_image {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : SurfaceActionWeightCriterion.Ac Y) (oq : Z.HasOpenImage₂) (Γ : Set (Y.Q → Y.Q)) (hΓ : ∀ e, Z.pr e = 1 → ⇑(Z.κ e) ∈ Γ) : IsZariskiDenseSetOfMaps (p := p) Y.a Y.b Γ := by
  obtain ⟨n, hn⟩ := oq
  have con : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := (Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff.2 (by
    have := Z.con.1
    simp only [Function.comp_def, fun a b => (Z.inn a b).1]; fun_prop)
  obtain ⟨l, p1, p2, -, p4⟩ := exists_dual_basis_additive_characters Y
  set x : Ix Y.g → Y.Q := Sum.elim Y.a Y.b with hx
  have hk : ∀ e m, IsHom p ⊤ m → IsHom p ⊤ fun q => m (Z.κ e q) := fun e m hl =>
    ⟨((continuousOn_univ.1 hl.1).comp (con.comp (Continuous.prodMk_right e))).continuousOn, fun a _ b _ => by simp only [map_mul]; exact hl.2 _ trivial _ trivial⟩
  replace p2 : ∀ i k, l k (x i) = (1 : Matrix (Ix Y.g) (Ix Y.g) ℤ_[p]) i k := p2
  replace p4 : ∀ m : Y.Q → ℤ_[p], IsHom p ⊤ m → ∀ q, m q = ∑ k : Ix Y.g, l k q * m (x k) := p4
  let ρ : Z.pr.ker →* Matrix (Ix Y.g) (Ix Y.g) ℤ_[p] := ⟨⟨fun e => .of fun i k => l k (Z.κ e.1⁻¹ (x i)), Matrix.ext fun i j => by simp [p2]⟩,
    fun a b => Matrix.ext fun i j => by simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using p4 _ (hk b.1⁻¹ _ (p1 j)) (Z.κ a.1⁻¹ (x i))⟩
  have hρ : ∀ e i k, ρ e i k = l k (Z.κ e.1⁻¹ (x i)) := fun _ _ _ => rfl
  refine ⟨fun k => ⟨(surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).1, (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).2⟩, fun k i => (p2 i k).trans (by convert Matrix.one_apply), fun f hf B hB =>
    symplecticGroup_mem_Zc_of_Cg (MonoidHom.mrange ρ) ⟨n, fun C c1 c2 => ?_⟩ B hB f (by rintro _ ⟨e, rfl⟩; exact hf _ (hΓ e.1⁻¹ (inv_mem e.2 : e.1⁻¹ ∈ Z.pr.ker)))⟩
  have su : ∀ v : Ix Y.g → ℤ_[p], ∃ q, ∀ k, l k q = v k := fun v => by
    let S : AddSubgroup (Ix Y.g → ℤ_[p]) :=
      { carrier := Set.range fun q k => l k q
        zero_mem' := ⟨1, funext fun k => (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).1.map_one⟩
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, funext fun k => (p1 k).2 _ trivial _ trivial⟩
        neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, funext fun k => (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).1.map_inv a⟩ }
    have cl : IsClosed (S : Set (Ix Y.g → ℤ_[p])) := (isCompact_range (continuous_pi fun k => continuousOn_univ.1 (p1 k).1)).isClosed
    have : ∑ i, v i • (1 : Matrix (Ix Y.g) (Ix Y.g) ℤ_[p]) i ∈ S := sum_mem fun i _ =>
      PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => s • (1 : Matrix (Ix Y.g) (Ix Y.g) ℤ_[p]) i ∈ S) (v i) (cl.preimage (by fun_prop)) fun n => by
        rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (show _ ∈ S from ⟨x i, funext (p2 i)⟩) n
    exact this.imp fun q h k => (congrFun h k).trans (by simp [Matrix.one_apply, -Fintype.sum_sum_type])
  choose u hu using fun i => su (C i)
  have ev : ∀ (t : Y.ContinuousPadicHom) i, (t.1 (u i)).toAdd = (C *ᵥ fun k => (t.1 (x k)).toAdd) i := fun t i => (p4 _ (isHom_toAdd_character t) _).trans (Finset.sum_congr rfl fun k _ => by rw [hu])
  have dv : ∀ (t : Y.ContinuousPadicHom) i, (p : ℤ_[p]) ^ n ∣ (t.1 (u i / x i)).toAdd := fun t i => by
    rw [show (t.1 (u i / x i)).toAdd = ((C - 1) *ᵥ fun k => (t.1 (x k)).toAdd) i by rw [map_div, toAdd_div, ev, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl]
    exact Finset.dvd_sum (s := Finset.univ) fun k _ => (c2 i k).mul_right (t.1 (x k)).toAdd
  obtain ⟨e, e1, e3⟩ := hn (u ∘ .inl) (u ∘ .inr) (fun t t' => (Finset.sum_congr rfl fun i _ => by
    rw [← ev t, ← ev t, ← ev t', ← ev t']; rfl).trans (c1 (fun k => (t.1 (x k)).toAdd) fun k => (t'.1 (x k)).toAdd)) fun t i => ⟨dv t (.inl i), dv t (.inr i)⟩
  refine ⟨⟨e⁻¹, (inv_mem e1 : e⁻¹ ∈ Z.pr.ker)⟩, Matrix.ext fun i k => ?_⟩
  rw [hρ, inv_inv, ← hu]
  rcases i with i | i
  exacts [(e3 (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)) i).1, (e3 (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)) i).2]
theorem assembly_statement_holds : ProPGrothendieck.MarkedExtensions₂.M.PencilAndTower := by
  intro p _ g hp hg
  obtain ⟨X, c, -⟩ := SenTheoryCharts.me_holds₃ p
  obtain ⟨t, ht⟩ : ∃ t : X.Ω, Transcendental (SenTheoryCharts.Qb p) t := ⟨_, c.tr⟩
  obtain ⟨Y, Z, π, T, Φ, x, y, a1, ta, rg, oq, a2, a3, a4, a5⟩ := exists_pencil_coordinates p X hp t g ht hg
  refine ⟨X, t, Y, T, x, y, {x, y}, ht, a1, ta.1, by simp, a2, a3, a4, isZariskiDenseSetOfMaps_of_open_image Z oq _ fun e o => ?_⟩
  rw [ta.2.2.2.2.2, MonoidHom.comp_apply, SenTheoryCharts.res_eq_one_iff_fixes_Cs] at o
  refine ⟨.ofRingEquiv (f := (π e).toRingEquiv) fun z => (adjoin_simple_le_iff.2 (SenTheoryCharts.mem_Fx_iff_forall_apply_eq.1 (rg.le ⟨e, rfl⟩) t rfl) :
    _ ≤ (RingHom.eqLocusField (π e : X.Ω →+* X.Ω) (.id _)).toIntermediateField fun a : SenTheoryCharts.Qb p => SenTheoryCharts.mem_Fx_iff_forall_apply_eq.1 o _ ⟨a, rfl⟩) z.2, Φ e, Z.κ e, ⟨(ta.2.1 e).1, (ta.2.1 e).2.1, a5 e⟩, rfl⟩
end ProPGrothendieck.MarkedExtensions₂.M
