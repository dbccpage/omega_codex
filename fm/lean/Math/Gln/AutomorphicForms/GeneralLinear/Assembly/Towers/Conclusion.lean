import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main GeneralLinearForms.Main.Top GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.WeakTransferTowers

theorem towerFieldConclusionImplication_holds : TowerFieldConclusionImplication := by
  intro ev
  have rep := s_ExactTransfers_St_rep
  have q1 := numberFieldPlaces_residueCard_holds
  have tQ := ev.1
  have flQ : AllRanksTemperedAE ℚ := fun n f _ hf => hf.mono fun v ⟨a, ha⟩ => ⟨a, ha, (tQ f).2.2.2.1 v a ha⟩
  have wQ : WPr ℚ := Proofs₂.TemperedEverywhere_ends.wpr fun S => ⟨S, subset_rfl, ev.2.2.2.1.1 S⟩
  have aQ : InfinitesimalCharactersAdd ℚ := s_ExactTransfers_St_addS ℚ (s_AdditiveExponents_weakProductExponentsAdd ℚ)
  have t1 : WhittakerExponentBound.T1F ℚ := by
    intro _
    exact s_TemperedEverywhere_St_t1u ℚ fun v f δ c hn hb _ hc => by
      have := (q1 ℚ).2.1
      obtain ⟨u, a, ha, h⟩ := hb.exists
      obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (ha.1 ▸ f.pos : 0 < a.card)
      have h1 : (1 : ℝ) ≤ q u ^ δ := (tQ f).2.2.2.1 u a ha z hz ▸ h z hz
      have h2 : 0 ≤ δ := not_lt.1 fun e => (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [(q1 ℚ).1 u]) e).not_ge h1
      have h3 := (tQ f).2.2.2.2.1 v 1 c one_pos hn hc
      rw [one_mul] at h3
      exact h3.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith [(q1 ℚ).1 v]) h2))
  have hT : HalfIntegralAtInfinity ℚ := by
    intro f hf τ
    obtain ⟨g, -, -, h2, h3⟩ := rep ℚ f
    obtain ⟨l, hl⟩ := (h3 τ).1
    exact ⟨g, l, hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha, h2 v a ha⟩, hl, (tQ g).2.2.2.2.2 τ l hl⟩
  refine ⟨flQ, wQ, aQ, fun K _ _ i b wp ad => ?_⟩
  have fl := (unit_moduli_pass_along_extensions ℚ K).1 i flQ
  have ae : ∀ f : Form K, Eigen f → f.IsTemperedAtAlmostAllPlaces := fun f => fl _ f rfl
  have e := s_TemperedEverywhere_St_ev K wp (s_TemperedEverywhere_St_t1I ℚ K i t1) (s_GlobalArchimedeanVectors_temperedAtInfinityOfWeakInduction ℚ K i hT)
  have t : ∀ f : Form K, f.Tempered := fun f => e.2 f (fl _)
  have c2 := (s_ExactTransfers_St_c2 K wp ad e).2 fl
  have cor := s_TemperedCorollaries_St_Cor.1 K t c2
  have sc : SelbergConj K := fun τ f l hl hs => s_TemperedSphericalParameters_St_SphT K τ f l hl hs (Or.inr fun g _ => t g)
  have c16 := s_ExactTransfers_St_c16 ℚ K i
  refine ⟨⟨t, sc, fun f f' => ?_, cor,
    fun S r f a h => s_SelbergMembership_St_pol K S (cor.1 S) r f a fun i => ⟨h i, fun v hv => (t _).2.2.2.1 v _ (h i v hv)⟩⟩, fun r f => ?_, c16.1, c16.2 wQ aQ b⟩
  · obtain ⟨g, e, hE, h2, h3⟩ := rep K f
    obtain ⟨S, s1, s2, s3⟩ := c2 g f'
    exact ⟨S, e ▸ s1, (s3 (Or.inl (ae g hE))).1, fun v a a' h => s2 v a a' (h2 v a h), fun τ l l' h => (s3 (Or.inl (ae g hE))).2 τ l l' ((h3 τ).2 l h)⟩
  · choose g e' hE h2 _ using fun i => rep K (f i)
    obtain ⟨T, c, F, β, a1, a2, a3, a4, a5⟩ := s_SelbergMembership_St_all ℚ K t1 hT wp e i r g fun i => ae _ (hE i)
    simp only [e'] at a2
    exact ⟨T, c, F, β, a1, a2, a3, a4, fun v a h => a5 v a fun w hw => ⟨(h w hw).1, fun i => h2 i w _ ((h w hw).2 i)⟩⟩

end GeneralLinearForms.LanglandsGroupStatements
