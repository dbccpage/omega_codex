import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (SetSubgroupPairCondition ClassHasFormWithBound)
open ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames (HomClassModule QuotientIsFreeProP IsClassesKilling IsFormOfClassModP LatticeFormSet)
open AbsoluteGrothendieck.L0 (Qb)
theorem e1_of' (km : Z.TowerLayersStatement) (tl : GoodReductionTowerFrames.LayersOverTameLayer) (gf : GoodReductionTowerFrames.FramesStatement) (tw : GoodReductionTowerFrames.TowersOfRatios) (ef : GoodReductionTowerFrames.EF') (oe : GoodReductionTowerFrames.SectionZerosOverOnePoint) : E1' := by
  intro p hp X ζ z k _ ρ K N₁ N Λ L eL rc kk md le la vl
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨N₀, -, -, -, (fq : QuotientIsFreeProP p (N₀.subgroupOf ⊤)), (kd : IsClassesKilling (N₀.subgroupOf ⊤) Λ), (on : SetSubgroupPairCondition _ N₀ ⊤)⟩ := gf p X (ζ 1) (e1T X) z1 not_prime_dvd_index_tameLayer K N₁ ⊤ ⊤ le_rfl ⊥ Λ 1 1 kk le_rfl
    ⟨inferInstance, isClosed_univ, fun _ _ => trivial, 0, Fin.elim0, fun G _ _ _ α => ⟨1, ⟨.const 1, fun _ _ => rfl, Subsingleton.elim _ _⟩, fun t o => MonoidHom.ext fun d => o.2.1 trivial⟩⟩
    (fun E => ⟨by rintro rfl; exact ⟨zero_mem _, fun _ _ => rfl⟩, fun o => funext fun d => o.2 d trivial⟩) la (by rintro _ rfl; exact zero_mem Λ)
    ⟨⟨N, le, md, fun _ _ => rfl, continuous_id, fun d => (one_mul _).trans (mul_one _).symm, fun a => ⟨1, hp.out.not_dvd_one, rfl⟩⟩, rfl, fun a _ => by simp⟩ fun _ _ => trivial
  have : N₀.Normal := ⟨fun d m g => fq.1.conj_mem ⟨d, trivial⟩ m ⟨g, trivial⟩⟩
  obtain ⟨c, c1, tw⟩ := tw p
  obtain ⟨(sc : ∀ m ∈ _, GoodReductionTowerFrames.IsSectionOfDegree X ⊤ 1 m), W, s₀, 𝓃, pt, u₀, pn, ⟨m₁, i₁, e₁⟩, H⟩ := ef p X (ζ 1) (e1T X) z1 not_prime_dvd_index_tameLayer k ρ rc Λ (LatticeFormSet X (ζ 1) ⊤ Λ) L vl rfl eL
  have S := @forms_and_ratio_towers_one_system p _ X ζ Λ N₀ c c1 (tw p X (ζ 1) (e1T X) z1 not_prime_dvd_index_tameLayer k ρ rc ζ K N₁ Λ N₀ z rfl la le_top fq kd (mk_on on Set.inter_subset_left le_rfl le_top) rfl) _ kd (mk_on on (fun _ o => Z.mem_De_of_mem_In X o.1) le_rfl le_top) sc
  obtain ⟨b, G⟩ := exists_uniformizer_derivation_div_mem km tl z1 (e1T X) not_prime_dvd_index_tameLayer eL
  obtain ⟨⟨A, a, s, sA, u⟩, q⟩ := G W pt
  have lw : ∀ {s t}, IsParameterAt L W s → IsParameterAt L W t → W.valuation s ≤ W.valuation t ∧ W.valuation (X.D s) ≤ W.valuation (X.D t) := fun {s t} u u' => ⟨u'.2.2 s u.1 u.2.1, by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 fun o => by simpa [o] using (q t u').2.1)), ← map_div₀, W.valuation_le_one_iff]
    exact (q t u').2.2 s u.1 ((W.valuation_le_one_iff _).1 u.2.1.le)⟩
  simp only [map_div₀ W.valuation, (lw u₀ u).1.antisymm (lw u u₀).1, (lw u₀ u).2.antisymm (lw u u₀).2] at e₁ H
  simp only [← map_div₀] at e₁ H
  subst eL
  have v1 : ∀ {W : ValuationSubring X.T.KK} {s a}, IsSpecialFibrePoint₂ p X.v W → IsParameterAt (fx (Qb p) X.T.af ⊤) W s → W.valuation (a / X.D s) = 1 → X.v a = 1 := fun h u o => by simpa [((G _ h).2 _ u).2.1] using abv_eq_one_of_valuation_eq_one h o
  obtain ⟨n, f, F⟩ := e1_fin (z := ζ 1) fq kd b
  obtain ⟨m₀, i₀, m₀', i₀', j₀, -, j₀'⟩ := H W s pt u
  obtain ⟨n, r, r0, R⟩ := e1_rep (fun a : {a : LatticeFormSet X (ζ 1) ⊤ Λ × LatticeFormSet X (ζ 1) ⊤ Λ // W.valuation (a.1.1 / X.D s) = 1 ∧ X.v (X.D (a.2.1 / a.1.1)) = 1} => (f a.1.1, f a.1.2)) ⟨(⟨_, i₀⟩, ⟨_, i₀'⟩), j₀, v1 pt u j₀'⟩
  have r1 := fun i => v1 pt u (r i).2.1
  choose τ t lf T using fun i => S (r i).1.1.2 (r1 i)
  choose g g0 gt using fun i => (T i _ (r i).1.2.2).2
  refine ⟨N₀, ⟨W, A⟩, s, n, 𝓃, τ, fun i => (r i).1.1, g, t 0, m₁, c, c1, fq, kd, on, sA, pt, u, a, (q s u).2.1, fun W' s' pt' u' => ?_, fun i => ⟨gt i (g0 i ▸ (r i).2.2), lf i, (r i).2.1⟩,
    by rw [g0, r0]; exact j₀', pn, (sc _ i₁).1, e₁, ?_, exists_eigenvector_valuation_div_pow_eq_one km tl oe z1 pt u⟩
  · obtain ⟨m, i, m', i', j, l, l'⟩ := H W' s' pt' u'
    obtain ⟨x, o⟩ := R ⟨(⟨_, i⟩, ⟨_, i'⟩), j, v1 pt' u' l'⟩
    have o1 := F _ _ (congrArg Prod.fst o)
    have o2 := F _ _ (congrArg Prod.snd o)
    have m1 := v1 pt u j
    have m2 : X.v m' ≤ 1 := by simpa [(q s u).2.1] using pt.1 _ ((sc _ i').2 W s pt u)
    have y1 := r1 x
    have y2 := div_mem (sc _ (r x).1.2.2).1 (sc _ (r x).1.1.2).1
    refine ⟨x, ?_⟩
    simp only [g0] at o1 o2 ⊢
    generalize (r x).1.1.1 = μ at *
    generalize (r x).1.2.1 = μ' at *
    have : m ≠ 0 ∧ μ ≠ 0 := ⟨fun o => by simp [o] at m1, fun o => by simp [o] at y1⟩
    rw [map_div₀, map_div₀, e1_cl pt' o1 m1, e1_cl pt' (a := X.D (μ' / μ)) ?_ (v1 pt' u' l'), ← map_div₀ W'.valuation, ← map_div₀ W'.valuation]
    · exact ⟨l, l'⟩
    rw [← map_sub]
    refine (b _ (sub_mem y2 (div_mem (sc _ i').1 (sc _ i).1))).trans_lt ?_
    rw [show μ' / μ - m' / m = ((μ' - m') - m' / m * (μ - m)) / μ by field_simp [this.1, this.2]; ring, map_div₀, y1, div_one]
    exact (T1.H.val_sub_le_max tower_value_normalized _ _).trans_lt (max_lt o2 (by rw [map_mul, map_div₀, m1, div_one]; exact mul_lt_one_of_nonneg_of_lt_one_right m2 (X.v.nonneg _) o1))
  rintro _ (rfl | rfl | rfl)
  · exact (T 0 _ (r 0).1.1.2).1
  · exact (T 0 _ i₁).1
  rw [g0, mul_div_cancel₀ _ fun o => by simpa [o] using r1 0]
  exact (T 0 _ (r 0).1.2.2).1
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
