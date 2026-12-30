import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.ContinuousHomExt
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem B1_of : B1 := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB
  obtain ⟨hte, hal, hθ⟩ := hB
  have hteP : ∀ b, D.pr (te b) = b := fun b => (hte b).1
  have hv := norm_uniformizer_pos_and_lt_one D
  have hq1 : 1 ≤ q := by
    obtain ⟨f, -, rfl⟩ := D.uf.1.2.2.1
    exact Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  have hΦte : ∀ b, D.Φ (te b) = ((te b : R)) ^ q := by
    intro b
    let f : O → D.A := fun x => ⟨D.Φ (te x), (D.frb.2.2 (te x)).fst⟩
    let g : O → D.A := fun x => te (x ^ q)
    have hfg : f = g := by
      refine multiplicative_lift_unique D f g ?_ ?_ ?_
      · intro x; apply Subtype.ext; simp [f, map_pow]
      · intro x
        show te ((x ^ l) ^ q) = te (x ^ q) ^ l
        rw [← map_pow, ← pow_mul, ← pow_mul, mul_comm]
      · intro x
        show D.pr ⟨_, (D.frb.2.2 (te x)).fst⟩ = D.pr (te (x ^ q))
        rw [(D.frb.2.2 (te x)).snd, hteP, hteP]
    have := congrArg Subtype.val (congrFun hfg b)
    simp only [f, g, map_pow] at this
    rw [this]; simp
  have hΦc : ∀ y, ‖D.Φ y‖ ≤ ‖y‖ := by
    refine norm_map_le_of_continuous_ringHom D D.Φ D.frb.1 D.frb.2.1 (norm_map_le_of_preserves_ideal D D.Φ (fun a => (D.frb.2.2 a).fst) ?_)
    intro a ha
    rw [(D.frb.2.2 a).snd, SubmonoidClass.coe_pow, map_pow, norm_pow]
    calc ‖sh (D.pr a)‖ ^ q ≤ ‖(ϖ : ℂ_[l])‖ ^ q := pow_le_pow_left₀ (norm_nonneg _) ha q
      _ ≤ ‖(ϖ : ℂ_[l])‖ ^ 1 := pow_le_pow_of_le_one hv.1.le hv.2.le hq1
      _ = ‖(ϖ : ℂ_[l])‖ := pow_one _
  refine ⟨fun b => by simp [hΦte], hΦc, ?_⟩
  intro σ hσ
  obtain ⟨hcont, hfix, g, hg, hgA⟩ := D.act σ hσ
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hO : ∀ x : O, g x ∈ O := by
    intro x; rw [T.mem, hg, hσ.1]; exact (T.mem x).1 x.2
  let g' : O →+* O :=
    { toFun := fun x => ⟨g x, hO x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hg' : ∀ x : O, ((g' x : O) : B) = g x := fun x => rfl
  have hac : ∀ b, D.ac σ (te b) = te (g' b) := by
    intro b
    let f : O → D.A := fun x => ⟨D.ac σ (te x), (hgA (te x)).fst⟩
    let f2 : O → D.A := fun x => te (g' x)
    have hff : f = f2 := by
      refine multiplicative_lift_unique D f f2 ?_ ?_ ?_
      · intro x; apply Subtype.ext; simp [f, map_pow]
      · intro x; simp [f2, map_pow]
      · intro x
        apply Subtype.ext
        show ((D.pr ⟨_, (hgA (te x)).fst⟩ : O) : B) = ((D.pr (te (g' x)) : O) : B)
        rw [(hgA (te x)).snd, hteP, hteP, hg']
    exact congrArg Subtype.val (congrFun hff b)
  have hθc : Continuous θ := AddMonoidHomClass.continuous_of_bound θ 1 (fun y => by simpa using hθ y)
  have hσc : Continuous (σ : ℂ_[l] →+* ℂ_[l]) :=
    AddMonoidHomClass.continuous_of_bound (σ : ℂ_[l] →+* ℂ_[l]) 1 (fun z => by simp [hσ.1 z])
  have e1 : θ.comp (D.ac σ) = (σ : ℂ_[l] →+* ℂ_[l]).comp θ := by
    refine periodRing_continuous_ringHom_ext D te hteP _ _ (hθc.comp hcont) (hσc.comp hθc) ?_ ?_
    · intro c; simp [hfix, hal, hσ.2 _ c.2]
    · intro b
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
      rw [hac, (hte _).2, (hte b).2, hg']; exact hg b
  have e2 : D.Φ.comp (D.ac σ) = (D.ac σ).comp D.Φ := by
    refine periodRing_continuous_ringHom_ext D te hteP _ _ (D.frb.1.comp hcont) (hcont.comp D.frb.1) ?_ ?_
    · intro c; simp [hfix, D.frb.2.1]
    · intro b
      simp only [RingHom.comp_apply]
      rw [hac, hΦte, hΦte, map_pow, hac]
  have hacc : ∀ y, ‖D.ac σ y‖ ≤ ‖y‖ := by
    refine norm_map_le_of_continuous_ringHom D (D.ac σ) hcont hfix (norm_map_le_of_preserves_ideal D (D.ac σ) (fun a => (hgA a).fst) ?_)
    intro a ha
    rw [(hgA a).snd, hg, hσ.1]; exact ha
  refine ⟨⟨g', fun b => ⟨hg b, hac b⟩⟩, fun y => ⟨?_, hacc y, ?_⟩⟩
  · exact RingHom.congr_fun e1 y
  · exact RingHom.congr_fun e2 y

end PadicSections.G.HilbertFormsHodgeTate
