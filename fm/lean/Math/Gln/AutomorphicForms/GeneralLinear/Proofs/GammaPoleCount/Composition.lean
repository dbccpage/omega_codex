import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.ProductWithDual

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_top
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.GammaPoleCount GeneralLinearForms.Proofs₂.PoleCountAdditivity

theorem box_singleton_eq_shift_orbit (s : ℝ) : bxF {(0, -(s : ℂ))} = shR (GammaPoleCount.orb (1, (0 : ℝ) * I)) (s - 1 / 2) := by
  rw [shiftParameter_orbit]
  simp [bxF, tR, GammaPoleCount.orb]
  congr 2 <;> ring_nf

theorem main : TwistsAndConjugates.ConjugateFormExists → WhittakerExponentBound.TemperedWeakProductHasNoShifts → ArchimedeanConverse.CofinalWeakProductsExist → GammaPoleCount.St_box → GammaPoleCount.RealParameterPoleCombinatorics → GammaPoleCount.ConverseForIsobaricSum → GammaPoleCount.St_main → GammaPoleCount.St_th → GammaPoleCount.RealParameterRealisedByLowRankForm → GammaPoleCount.St_top := by
  intro cj ns wp box cmb cv mn th rea F K _ _ _ _ _ _ _ _ _ _ _ A A' μ' Φ π P T η κ hE hF c hc τ₀ x hx
  by_contra hx4
  have p0 := hE.pp.p0
  have hr : Rea P := rea F K A A' μ' Φ π P T η κ hE
  obtain ⟨S₀, d, a, b, m, hPd, td, ed, m0, m1⟩ := prod cj ns (wp hE.f0.1 F) p0 c hc
  obtain ⟨pa, pd, pm, ev⟩ := id hPd
  have sl : ∀ f : Form F, Eigen f → ∀ τ, IsSymmetricInOpenHalfStrip (P f τ) := fun f hf τ => ⟨syP p0 f τ hf, (p0.re f τ hf).2.1⟩
  have slA : ∀ τ, IsSymmetricInOpenHalfStrip (lsm m P τ) := fun τ => ⟨sy_lsm_of_isTotallyReal p0 pm τ, fun z hz => by
    obtain ⟨w, hw, hz⟩ := Multiset.mem_bind.1 hz
    rw [m0 w hw, GammaFactorParameterSum.realShift_zero] at hz
    exact (sl _ (eig (pm w hw)) τ).2 z hz⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = -2 * x.2.re := ⟨_, rfl⟩
  have s1 : 1 / 2 ≤ s₀ := by linarith
  have s2 : s₀ < 1 := by linarith [(abs_lt.1 ((sl c (eig pa) τ₀).2 x hx)).1]
  have hy : -(x.1, -conj x.2) ∈ P d τ₀ := by
    rw [ed, ← (p0.re c τ₀ (eig pa)).2.2.2.1]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hx)
  obtain ⟨Y, Y1, Y2, Y3⟩ := cmb _ τ₀ (P c) (P d) (lsm m P) x _ s₀ (fun τ => ⟨sl c (eig pa) τ, sl d (eig pd) τ, slA τ, hE.ad τ S₀ c d a b m hPd⟩) hx hy
    (Prod.ext (by simp) (by apply Complex.ext <;> simp [hs₀]; ring)) (by simpa using s1)
  choose mt St t1 t2 t3 using fun τ => ext hr τ (Y τ) fun t ht => ⟨(Y1 τ t ht).1, (Y1 τ t ht).2.1⟩
  obtain ⟨θ, aθ, Sθ, g1, g2⟩ := one hr τ₀ 1 0
  obtain ⟨S, hS⟩ : ∃ S, S = S₀ ∪ Sθ ∪ Finset.univ.biUnion St := ⟨_, rfl⟩
  have sS : S₀ ⊆ S := fun v hv => by simp [hS, hv]
  have gθ : Gd P S (s₀ - 1 / 2, θ, aθ) := (g1 _ (abs_le.2 ⟨by linarith, by linarith⟩)).mono fun v hv => by simp [hS, hv]
  have gt : ∀ τ, ∀ w ∈ mt τ, Gd P S w := fun τ w hw => (t1 τ w hw).mono fun v hv => by
    rw [hS]; exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, hv⟩)
  obtain ⟨e, he⟩ : ∃ e, e = (s₀ - 1 / 2, θ, aθ) ::ₘ ∑ τ, mt τ := ⟨_, rfl⟩
  have ge : ∀ w ∈ e, Gd P S w := fun w hw => by
    rw [he, Multiset.mem_cons] at hw
    rcases hw with rfl | hw
    · exact gθ
    · obtain ⟨τ, -, hw⟩ := Multiset.mem_sum.1 hw
      exact gt τ w hw
  obtain ⟨U, hU⟩ : ∃ U : (F →+* ℂ) → ArchimedeanParameterMultiset, ∀ τ, U τ = if τ = τ₀ then {(0, -(s₀ : ℂ))} else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (F →+* ℂ) → ArchimedeanParameterMultiset, ∀ τ, V τ = (if τ = τ₀ then 0 else shR (P θ τ) (s₀ - 1 / 2)) + lsm (∑ τ' ∈ Finset.univ.erase τ, mt τ') P τ := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : (F →+* ℂ) → ArchimedeanParameterMultiset, ∀ τ, (Y τ).bind GammaPoleCount.orb = Z τ := ⟨_, fun _ => rfl⟩
  simp only [hZ] at Y2 Y3 t2
  have le : ∀ τ, lsm e P τ = bxF (U τ) + withUnitShift (Z τ) + V τ := fun τ => by
    have : lsm e P τ = shR (P θ τ) (s₀ - 1 / 2) + lsm (∑ τ, mt τ) P τ := by rw [he, lsm, Multiset.cons_bind]; rfl
    rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ τ), multisetParameterSum_add, t2, hU, hV]
    by_cases h : τ = τ₀
    · rw [if_pos h, if_pos h, h, g2, box_singleton_eq_shift_orbit]; abel
    · rw [if_neg h, if_neg h]
      have : bxF 0 = 0 := rfl
      rw [this]; abel
  have syU : ∀ τ, IsSignSymmetricList (U τ) := fun τ => by rw [hU]; split_ifs <;> simp [IsSignSymmetricList]
  have syZ : ∀ τ, IsSignSymmetricList (Z τ) := fun τ => hZ τ ▸ symmetric_bind _ _ fun t _ => symmetric_parameter_orbit t
  have syV : ∀ τ, IsSignSymmetricList (V τ) := fun τ => by
    rw [hV]
    refine symmetric_parameter_add ?_ (sy_lsm_of_isTotallyReal (S := S) p0 (fun w hw => ?_) τ)
    · split_ifs
      · simp [IsSignSymmetricList]
      · exact symmetric_realShift (syP p0 _ τ (eig gθ.1)) _
    · obtain ⟨τ, -, hw⟩ := Multiset.mem_sum.1 hw
      exact (gt τ w hw).1
  have cU : ∀ (p : (F →+* ℂ) → ArchimedeanParameterMultiset) z, ∑ τ, (tR (U τ) (p τ)).count z = (tR {(0, -(s₀ : ℂ))} (p τ₀)).count z := fun p z => by
    rw [Finset.sum_eq_single τ₀ (fun τ _ h => by simp [hU, h, tR]) (by simp), hU, if_pos rfl]
  have pmm : MembersHaveParameters (m + e) S := fun w hw => by
    rcases Multiset.mem_add.1 hw with h | h
    · exact fun v hv => pm w h v fun h' => hv (sS h')
    · exact (ge w h).1
  have n1 : (m.map fun x => x.2.1.n).sum = c.n * d.n := by
    have h := congrArg Multiset.card (hE.ad τ₀ S₀ c d a b m hPd)
    simp only [pR, Multiset.card_map, lsm, tR, Multiset.card_bind, Function.comp_def, shR, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      (p0.re c τ₀ (eig pa)).1, (p0.re d τ₀ (eig pd)).1] at h
    rw [← h]
    congr 1
    exact Multiset.map_congr rfl fun w hw => (p0.re _ τ₀ (eig (pm w hw))).1.symm
  obtain ⟨n, hn⟩ : ∃ n, n = ((m + e).map fun x => x.2.1.n).sum := ⟨_, rfl⟩
  have n2 : c.n * d.n + 1 ≤ n := by
    rw [hn, Multiset.map_add, Multiset.sum_add, n1, he, Multiset.map_cons, Multiset.sum_cons]
    have := θ.pos
    show _ ≤ _ + (θ.n + _)
    omega
  have n3 := Nat.mul_pos c.pos d.pos
  have key := cv F K A A' μ' Φ π P T η κ hE hF S (m + e) (fun τ => lsm m P τ + (withUnitShift (U τ) + bxF (Z τ) + V τ)) n pmm (by omega)
    (fun v hv => ⟨hn ▸ card_localParameters pmm v hv, fun z hz => ?_⟩)
    (fun τ => ⟨symmetric_parameter_add (slA τ).1 (symmetric_parameter_add (symmetric_parameter_add ((box.2.1 _).2 (syU τ)).1 ((box.2.1 _).2 (syZ τ)).2) (syV τ)), by
      simp only [multisetParameterSum_add, le, componentProjection_add, (box.2.1 _).1]⟩) (fun S₁ hS₁ hG φ β hφ tφ pφ => ?_) τ₀ s₀
  · have z1 : pc (lsm m P τ₀) s₀ = 0 := pc_eq_zero_of_half_le_re (by simpa using s1) fun z hz => by linarith [(abs_lt.1 ((slA τ₀).2 z hz)).1]
    have z2 : pc (bxF (U τ₀)) s₀ = 0 := poleCount_eq_zero_of_pos fun z hz => by
      rw [hU, if_pos rfl, box_singleton_eq_shift_orbit, shiftParameter_orbit] at hz
      simp [GammaPoleCount.orb] at hz
      rcases hz with rfl | rfl <;> norm_num <;> linarith
    have z3 : pc (V τ₀) s₀ = 0 := pc_eq_zero_of_half_le_re (by simpa using s1) fun z hz => by
      rw [hV, if_pos rfl, zero_add] at hz
      obtain ⟨w, hw, hz⟩ := Multiset.mem_bind.1 hz
      obtain ⟨τ, hτ, hw⟩ := Multiset.mem_sum.1 hw
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      have h1 := t3 τ (fun t ht => (Y1 τ t ht).2.2 (Finset.ne_of_mem_erase hτ)) w hw
      have h2 := (gt τ w hw).2.2.1 τ₀ u hu
      simp only [sub_re, ofReal_re]
      linarith
    have z4 : 1 ≤ (withUnitShift (U τ₀)).count (0, -(s₀ : ℂ)) := by
      rw [hU, if_pos rfl, withUnitShift, Multiset.count_add, Multiset.count_singleton_self]; omega
    simp only [multisetParameterSum_add, le, poleCount_add, Multiset.count_add, z1, z2, z3] at key
    omega
  · rw [localParameterMultiset_add] at hz
    rcases Multiset.mem_add.1 hz with h | h
    · rw [m1 v (fun h' => hv (sS h')) z h]
      have := one_le_pow₀ (n := 2) (q1 v)
      exact ⟨inv_le_one_of_one_le₀ this, this⟩
    · exact norm_mem_localParameters_bounds ge v hv z h
  · have s01 : ∀ v ∉ S₁, v ∉ S₀ := fun v hv h => hv (hS₁ (sS h))
    obtain ⟨X, X1, X2⟩ := mn F K A A' μ' Φ π P T η κ hE S₁ c d φ a b β hG (fun v hv => pa v (s01 v hv)) (fun v hv => pd v (s01 v hv)) pφ hc td (by omega)
    have o := o2_bind κ P β (P φ) e fun w hw => have g := (ge w hw).mono hS₁
      th F K A A' μ' Φ π P T η κ hE S₁ _ φ _ β w.1 hG g.1 pφ g.2.1 g.2.2.1 (by have := g.2.2.2.1; omega)
    have y3 := Y3 (P φ) X fun τ => ⟨sl φ (eig pφ) τ, (X1 τ).1, (X1 τ).2⟩
    refine o2_mono (o2_add X2 o) (fun v hv => ?_) fun s hs => ⟨?_, ?_⟩
    · simp only [ArchimedeanConverse.dbl, localParameterMultiset_add, ev v (s01 v hv), Multiset.map_add]; abel
    · have h := (y3 s).1 hs
      rw [← cU] at h
      simp only [le, tR_add, poleCount_add, (box.1 _ _ s).1, Finset.sum_add_distrib]
      omega
    · have h := (y3 (1 - s)).2 (by simp only [sub_re, one_re]; linarith)
      have b2 := fun Y p => (box.1 Y p (1 - s)).2
      rw [← cU] at h
      simp only [sub_sub_cancel] at h b2
      simp only [le, tR_add, dualParameter_add, poleCount_add, b2, Finset.sum_add_distrib]
      omega

end GeneralLinearForms.Proofs₂.GammaPoleCount_top
