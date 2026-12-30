import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.PullbackImages
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.NormOne
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXAA
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem norm_lt_one_of_residue_eq_zero₆ (d : b.O) (hd : b.r d = 0) : ‖b.j d‖ < 1 := by
  refine lt_of_le_of_ne ((b.ok.2.2.1 _).1 d.2) fun h1 => ?_
  have hne : (d : Ω) ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hinv : ((d : Ω))⁻¹ ∈ b.O := by
    rw [b.ok.2.2.1, map_inv₀, norm_inv, h1, inv_one]
  have hu : IsUnit d := by
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : b.O) (Subtype.ext ?_)
    show (d : Ω) * ((d : Ω))⁻¹ = 1
    exact mul_inv_cancel₀ hne
  have := hu.map b.r
  rw [hd] at this
  exact not_isUnit_zero this
theorem exists_discPoint_eq_of_ov {N : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
    {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity N τ C) (j : Fin (r + 1)) (P : HPlace Ω F) (hP : N.PlaceReducesTo₂ P (X.w j)) :
    ∃ z, ‖b.j z‖ < 1 ∧ P = X.Q j z := by
  have hpole : N.red (X.w j).1 N.t ∉ (X.w j).2.1 := (X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩
  have hch : N.ch (X.w j) = N.t⁻¹ := if_neg hpole
  obtain ⟨-, hta, hunif, -⟩ := X.pl.2.2.2.2 j
  obtain ⟨c, hvP, hvw⟩ := hP (X.ta j) (by rw [hch]; exact hta)
  have hv0 : Val (X.w j).2 (N.red _ (X.ta j)) 0 := by
    show (X.w j).2.1.valuation (N.red _ (X.ta j) - algebraMap κ _ 0) < 1
    rw [map_zero, sub_zero]
    exact hunif.1
  have hrc : b.r c = 0 := place_value_unique₄ hvw hv0
  have hz : ‖b.j c‖ < 1 := norm_lt_one_of_residue_eq_zero₆ c hrc
  exact ⟨c, hz, ((X.pt j c hz).1 P).2 ⟨hP, hvP⟩⟩
end PXAA
def DivisorPullbackExists₃ : Prop := ∀ (Ω F E : Type) [Field Ω] [IsAlgClosed Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E] (p : F →ₐ[Ω] E),
  IsFunField Ω F → IsFunField Ω E → ∀ D : HDiv Ω F, ∃ D', ZarhinThetaJacobians.IsDivisorPullback₂ p D D'
def DivisorPushforwardExists : Prop := ∀ (Ω F E : Type) [Field Ω] [IsAlgClosed Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E] (q : F →ₐ[Ω] E),
  IsFunField Ω F → IsFunField Ω E → ∀ D' : HDiv Ω E, ∃ D'', ZarhinThetaJacobians.IsDivisorPushforward q D' D''
theorem pxswd_of (hpb : DivisorPullbackExists₃) (hph : DivisorPushforwardExists) : ReadingOnComparisonChart := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M k₁ r E _ _ p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ t h k' ρ f R _ P rr S X t' h'
    hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR hsame hXT hbad hsame' g1 g2 g4 g5
  subst hc₀
  obtain ⟨hLe, -, hV, ⟨pc, hpc⟩, jumpPattern_of_ne⟩ := hMod
  have hac : IsAlgClosed Ω := hA.ff.1
  have he : ∀ i₀, ∃ j, M'.V j = M.V i₀ := fun i₀ => hLe ⟨i₀, rfl⟩
  choose e he using he
  have heinj : Function.Injective e := fun a₁ a₂ hab => M.ff.2.2.1 (by rw [← he a₁, ← he a₂, hab])
  have h2ne : ∀ (L : Type) [Field L] [Algebra κ L], (2 : L) ≠ 0 := fun L _ _ => by
    have := (map_ne_zero (algebraMap κ L)).2 hS.1.1
    rwa [map_ofNat] at this
  have hns : ∀ (j : Fin M'.n) (i₀ : Fin M.n), M'.V j = M.V i₀ → ∀ (uu : PtL (b.r c₀) (M.Fb i₀)) (xx yy : F), M.LiftsAffineCoordinates _ i₀ uu xx yy →
      (LegendreAffineCurve (algebraMap κ (M'.Fb j) (b.r c₀))).Nonsingular (M'.red j xx) (M'.red j yy) := by
    intro j i₀ hj uu xx yy hLt
    obtain ⟨hx, hy, hns0, -⟩ := hLt
    have h1 := legendre_equation_red_of_same_part M M' i₀ j hj c₀ hx hy ((legendre_equation_iff _ _ _).1 hns0.1)
    exact legendre_nonsingular_of_equation₂ (h2ne _) (by simpa using hS.1.2.1)
      (by intro h1'; apply hS.1.2.2; exact (algebraMap κ (M'.Fb j)).injective (by rw [h1', map_one])) (by rw [sq]; exact h1)
  let w0 : PtL (b.r c₀) (M'.Fb (e i)) := WeierstrassCurve.Affine.Point.some _ _ (hns (e i) i (he i) _ x y hL)
  refine ⟨e, e i, w0 - ct (b.r c₀) c, fun ι i₀ => WeierstrassCurve.Affine.Point.some _ _ (hns (e i₀) i₀ (he i₀) _ _ _ (hL' ι i₀)), pc,
    fun k'' ρ'' f'' R'' _ P'' E'' rr' S'' X' hla'' => ?_⟩
  choose wf hwV hwOv hwpole using g1
  have hj' : ∀ j, ∃ j', X'.w j' = wf j := fun j => (X'.pl.2.2.2.1 (wf j)).1 (hwpole j)
  choose jf hjf using hj'
  have hwe : ∀ j, (wf j).1 = e (X.w j).1 := fun j => M'.ff.2.2.1 (by rw [he, hwV j])
  have hOvX : ∀ j z, ‖b.j z‖ < 1 → M.PlaceReducesTo₂ (X.Q j z) (X.w j) := fun j z hz => ((hsame _).1 _).1 ((((X.pt j z hz).1 _).1 rfl).1)
  have hOvX' : ∀ j' z, ‖b.j z‖ < 1 → M'.PlaceReducesTo₂ (X'.Q j' z) (X'.w j') := fun j' z hz => ((hsame' _).1 _).1 ((((X'.pt j' z hz).1 _).1 rfl).1)
  have hpoleX' : ∀ j', M'.red (X'.w j').1 t' ∉ (X'.w j').2.1 := fun j' => (X'.pl.2.2.2.1 (X'.w j')).2 ⟨j', rfl⟩
  have hpt' : ∀ j' (P₁ : HPlace Ω F), M'.PlaceReducesTo₂ P₁ (X'.w j') → ∃ z, ‖b.j z‖ < 1 ∧ P₁ = X'.Q j' z := fun j' P₁ hP₁ =>
    exists_discPoint_eq_of_ov X' j' P₁ (((hsame' _).1 _).2 hP₁)
  have hOvD : ∀ j₀ j, X'.w j = wf j₀ → ∀ z, ‖b.j z‖ < 1 → M.PlaceReducesTo₂ (X'.Q j z) (X.w j₀) := fun j₀ j hj z hz =>
    (hwOv j₀ _).2 (by rw [← hj]; exact hOvX' j z hz)
  refine ⟨{j' | ∃ j, X'.w j' = wf j}, fun s => ⟨jf s, ?_, fun Q => ?_⟩, fun j => ⟨jf j, ⟨j, hjf j⟩, ?_, fun z hz => ?_⟩, ?_, ?_, ?_⟩
  · rw [hjf]; exact hwV s
  · rw [hjf]; exact ((hsame (X.w s)).1 Q).trans ((hwOv s Q).trans ((hsame' (wf s)).1 Q).symm)
  · rw [hjf]; exact hwe j
  · obtain ⟨z', hz', e'⟩ := hpt' (jf j) (X.Q j z) (by rw [hjf]; exact (hwOv j _).1 (hOvX j z hz))
    exact ⟨z', hz', e'⟩
  · have hxn : ∀ (z : F) (j : Fin (rr' + 1)), (∀ P₁, M'.PlaceReducesTo₂ P₁ (X'.w j) → z ∈ P₁.1) → ∀ n < (0 : ℤ), S''.C.co (X'.ex z) j n = 0 :=
      fun z j hz => ((X'.xp.2.2 z).2.2.2 j).2.1.1 fun P₁ hP₁ => hz P₁ (((hsame' _).1 _).1 hP₁)
    have hDsc : ∀ j ∈ {j' | ∃ j, X'.w j' = wf j}, ∃ j₀, X'.w j = wf j₀ := fun j hj => hj
    refine ⟨hla'', rfl, he, he i, hV, hpc, jumpPattern_of_ne, fun j n hn => ⟨hxn x j (fun P₁ hP₁ => (g2 _ (hpoleX' j) P₁ hP₁).1) n hn,
      hxn y j (fun P₁ hP₁ => (g2 _ (hpoleX' j) P₁ hP₁).2.1) n hn⟩, fun ι i₀ j hji n hn => ?_, fun ι D => hpb Ω F (E ι) (p ι) M.ff.1 (hff ι) D,
      fun ι D' => hph Ω F (E ι) (q ι) M.ff.1 (hff ι) D', ?_, ?_, ?_, ?_⟩
    · have hV0 : M'.V (X'.w j).1 = M.V i₀ := by rw [hji]; exact he i₀
      exact ⟨hxn _ j (fun P₁ hP₁ => ((g2 _ (hpoleX' j) P₁ hP₁).2.2 ι i₀ hV0).1) n hn,
        hxn _ j (fun P₁ hP₁ => ((g2 _ (hpoleX' j) P₁ hP₁).2.2 ι i₀ hV0).2) n hn⟩
    · rintro j ⟨j₀, hj₀⟩
      exact ⟨(X.w j₀).1, by rw [hj₀, hwe]⟩
    · rintro i₀ j ⟨j₀, hj₀⟩ hji w hw
      have hOv := hOvD j₀ j hj₀ w hw
      have hi : (X.w j₀).1 = i₀ := heinj (by rw [← hwe, ← hj₀, hji])
      have key : ∀ w₀ : M.SpecialFibrePlace, M.PlaceReducesTo₂ (X'.Q j w) w₀ → w₀ ∉ T₀ → w₀.1 = i₀ → ∃ W, M.PlaceReducesTo₂ (X'.Q j w) ⟨i₀, W⟩ ∧ (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ := by
        rintro ⟨i₁, W⟩ h₁ h₂ h₃
        simp only at h₃
        subst h₃
        exact ⟨W, h₁, h₂⟩
      exact key _ hOv (hXT j₀) hi
    · rintro ι j ⟨j₀, hj₀⟩ w hw D' hD' Q' hQ'
      obtain ⟨P₂, hP₂, w'', hw''p, hOv''⟩ := g4 j₀ _ (hOvD j₀ j hj₀ w hw) ι D' hD' Q' hQ'
      obtain ⟨j'', hj''⟩ := (X'.pl.2.2.2.1 w'').1 hw''p
      obtain ⟨z'', hz'', hPz⟩ := hpt' j'' P₂ (by rw [hj'']; exact hOv'')
      exact ⟨j'', z'', hz'', by rw [← hP₂, hPz]⟩
    · rintro ι j ⟨j₀, hj₀⟩ w hw D' D₀ hD' hD₀ j''
      have h00 : ‖b.j 0‖ < 1 := by simp
      have key := g5 j₀ _ _ (hOvD j₀ j hj₀ w hw) (hOvD j₀ j hj₀ 0 h00) ι D' D₀ hD' hD₀ (X'.w j'') (hpoleX' j'')
      have hiff : ∀ Q' : HPlace Ω (E ι), (∃ w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X'.Q j'' w'').1) ↔
          (∃ P₂ : HPlace Ω F, P₂.1 = Q'.1.comap (q ι).toRingHom ∧ M'.PlaceReducesTo₂ P₂ (X'.w j'')) := fun Q' =>
        ⟨fun ⟨w'', hw'', he''⟩ => ⟨X'.Q j'' w'', he''.symm, hOvX' j'' w'' hw''⟩,
         fun ⟨P₂, hP₂, hOv₂⟩ => by
          obtain ⟨z, hz, hPz⟩ := hpt' j'' P₂ hOv₂
          exact ⟨z, hz, by rw [← hP₂, hPz]⟩⟩
      have e1 : ∀ D₁ : HDiv Ω (E ι), (D₁.sum fun Q' n => if ∃ w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X'.Q j'' w'').1 then n else 0) =
          (D₁.sum fun Q' n => if ∃ P₂ : HPlace Ω F, P₂.1 = Q'.1.comap (q ι).toRingHom ∧ M'.PlaceReducesTo₂ P₂ (X'.w j'') then n else 0) := fun D₁ =>
        Finsupp.sum_congr fun Q' _ => if_congr (hiff Q') rfl rfl
      rw [e1, e1]
      exact key
  · intro ι i₀
    refine ⟨by rw [show GaussModel.V {M' with t := t', ff := h'} (e i₀) = M.V i₀ from he i₀]; exact (hL' ι i₀).1,
      by rw [show GaussModel.V {M' with t := t', ff := h'} (e i₀) = M.V i₀ from he i₀]; exact (hL' ι i₀).2.1, ?_⟩
    unfold HasAffineCoordinates₂
    exact ⟨_, rfl⟩
  · refine ⟨(hV (e i)).1, (hV (e i)).2, ?_⟩
    rw [sub_add_cancel]
    unfold HasAffineCoordinates₂
    exact ⟨_, rfl⟩
end PadicSections.G.LocalCurveModels
