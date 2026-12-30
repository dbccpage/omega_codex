import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement
open Red (th good_dual₂)
theorem gk' (W : WeilGroupTheorems) (H : LocalLanglandsExistsPerField) : GK := fun x n ρ ρ' h e => by
  obtain ⟨r, R⟩ := H x
  obtain ⟨σ, g, d⟩ := Red.exists_dual h
  exact Red.dual_iso (Red.dual_iso d (R.inj _ (th ρ) _ (good_reidx _ (good_dual₂ h)) g
    ((Ld.r_th R W h).trans (R.dual _ _ _ h g d).symm))) e
theorem rankinSelbergLocalFactors_of_equalRank (G : GK) (L : RankinSelbergLFactorExists) (F1 : RankinSelbergFunctionalEquationLt) (F2 : LocalRankinSelbergEqualRankFE) : JPSSRankinSelbergLocalFactors := by
  intro x n m ρ ρ' ψ hn hm g g' gp w w'
  have e : ∀ {n m}, PsiJ (n := n) (m := m) ψ⁻¹ 0 = PsiJ ψ 0 := by
    intro n m; funext W W' s; simp [PsiJ]
  have t : ∀ {n} {ρ : Rp (GLv (Fin n) x.v)}, ρ.Good → (th ρ).Good ∧ IsDual ρ (th ρ) := fun g =>
    ⟨good_reidx _ (good_dual₂ g), G x _ _ _ g ⟨LinearEquiv.refl _ _, fun _ _ => by rw [Red.th_pi]; rfl⟩⟩
  have lt : ∀ {n m} {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)}, 0 < m → m < n → ρ.Good → ρ'.Good →
      Generic ρ ψ → Generic ρ' ψ → ∃ P Pd ε, LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε := fun {n m ρ ρ'} hm l g g' w w' => by
    obtain ⟨P, h⟩ := L x n m ρ ρ' ψ (hm.trans l) hm g g' gp w w'
    obtain ⟨Pd, h'⟩ := L x n m _ _ _ (hm.trans l) hm (t g).1 (t g').1 (Ld.goodPsi_inv gp) (Ld.gen_th w) (Ld.gen_th w')
    obtain ⟨ε, f⟩ := F1 x n m ρ _ ρ' _ ψ P Pd hm l g g' (t g).1 (t g').1 (t g).2 (t g').2 gp w w' h h'
    rcases h with h | h | ⟨h, -⟩ <;> try omega
    rcases h' with h' | h' | ⟨h', -⟩ <;> try omega
    exact ⟨P, Pd, ε, h.2, by simpa only [Ld.whittakerModel_transposeInverse, Set.exists_mem_image, e] using h'.2, f⟩
  rcases lt_trichotomy m n with l | rfl | l
  · exact let ⟨P, Pd, ε, h⟩ := lt hm l g g' w w'; ⟨P, Pd, ε, .inl ⟨l, h⟩⟩
  · obtain ⟨P, h⟩ := L x m m ρ ρ' ψ hm hm g g' gp w w'
    obtain ⟨Pd, h'⟩ := L x m m _ _ _ hm hm (t g).1 (t g').1 (Ld.goodPsi_inv gp) (Ld.gen_th w) (Ld.gen_th w')
    obtain ⟨ε, f⟩ := F2 x m ρ _ ρ' _ ψ P Pd hm g g' (t g).1 (t g').1 (t g).2 (t g').2 gp w w' h h'
    rcases h with h | h | ⟨_, h⟩ <;> try omega
    rcases h' with h' | h' | ⟨_, h'⟩ <;> try omega
    exact ⟨P, Pd, ε, .inr (.inr ⟨rfl, h, by simpa only [Ld.whittakerModel_transposeInverse, Set.exists_mem_image] using h', f⟩)⟩
  · exact let ⟨P, Pd, ε, h⟩ := lt hn l g' g w' w; ⟨P, Pd, ε, .inr (.inl ⟨l, h⟩)⟩
theorem Lt.small (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (B : T.LocalComponentsAdmissible) (M : BoundTowardsRamanujanFinitePlaces) (x : Pt) {n : ℕ} (hn : 0 < n)
    {π : Cusp x.k (Fin n)} (u : π.Unitary) : SymmetricPowerDeduction.Loc.Small (π.par x) := fun a ha => by
  obtain ⟨𝔣, s, o, q, b⟩ := M _ n π x.v hn u
  rw [Cusp.par, lang W P 𝔣 _ _ (by simpa using o) (B _ n π x.v).1.1 q, Multiset.mem_sum] at ha
  obtain ⟨i, -, ha⟩ := ha
  obtain ⟨c, hc⟩ := sq_tw W P (𝔣.δ i) (ne_B _ i) (s i)
  rw [hc, Multiset.mem_singleton] at ha
  have : (0 : ℝ) < 1 / ((n : ℝ) ^ 2 + 1) := by positivity
  rw [ha]; simp only [Complex.ofReal_re]; linarith [b i]
theorem weakLiftingIsStrong_of_localParameters (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (S : T.SatRes) (M : BoundTowardsRamanujanFinitePlaces) (A : CyclicBaseChangeLocalParameters) : WeakLiftingIsStrong := by
  intro k k' _ _ d s σ η C hd n m r π Pi hm hn u u' ⟨B0, w⟩
  obtain ⟨β, a, e, c, -⟩ := AutomorphicComparison.exists_blocks (n := n) (Finset.univ.val : Multiset (Fin r)) (fun _ => m)
    (fun _ => 0) (fun _ _ => hm) (by simp [hn, mul_comm])
  have sm : ∀ {α : Type} [AddCommMonoid α] (f : Fin r → α), ∑ j, f j = ∑ i, f (a i) := fun f => by
    rw [Finset.sum, e, AutomorphicComparison.sum_sing, Multiset.map_map]; rfl
  have l := fun j P hP => (B k' m (Pi j) (ptk k' P hP).v).1
  obtain ⟨B1, h1⟩ := GaloisRepresentationBasics.cof_ae (k := k) inferInstance (F _ _ π).unr
  obtain ⟨B2, h2⟩ := GaloisRepresentationBasics.cof_ae (k := k') inferInstance (eventually_all.2 fun j => (F _ _ (Pi j)).unr)
  obtain ⟨A1, A2, A3⟩ := A k k' d s σ η C hd n m β (fun j => Fintype.equivFinOfCardEq (c j)) π (fun i => Pi (a i))
    hm u (fun _ => u' _) ⟨B0 ∪ B1 ∪ B2, fun Q hQ o => by
      have l0 := (B k n π (ptk k Q hQ).v).1
      have s0 := h1 Q hQ (fun p hp => o p (by simp [hp])) hQ _ l0
      obtain ⟨z, z1, -, z3⟩ := Lt.hecke_ex W P (x := ptk k Q hQ) l0.1 s0
      choose y y1 _ y3 using fun j => Lt.hecke_ex W P (x := ptk k' Q hQ) (l j Q hQ).1
        (h2 Q hQ (fun p hp => o p (by simp [hp])) hQ j _ (l j Q hQ))
      refine ⟨_, _, z1, fun i => y1 (a i), ?_⟩
      rw [← z3, ← sm fun j => ms fun b => (SymplecticTransfer.qv (ptk k' Q hQ).v : ℂ) ^ (-y j b)]
      refine (S.1 (ptk k Q hQ) (ptk k' Q hQ) _ ⟨C.le, rfl⟩ ((P.cas _ _ _ l0.1).1 s0)).2.symm.trans ?_
      refine (congrArg sat (w Q hQ fun p hp => o p (by simp [hp]))).trans ?_
      simp only [← y3]
      exact map_sum (Multiset.mapAddMonoidHom _) _ _⟩
  refine ⟨fun Q hQ => ?_, fun φ => (A2 φ).trans (sm fun j => (Pi j).parameterAtEmbedding φ).symm,
    fun w' w h => (A3 w' w h).trans (sm fun j => (Pi j).parR w').symm⟩
  have g := fun i => good_reidx (Fintype.equivFinOfCardEq (c i)) (l (a i) Q hQ).1
  obtain ⟨ρ, gρ, q⟩ := Ld.ex_quo (z := 0) g
  have e2 := fun i => rec_reidx (x := ptk k' Q hQ) P (Fintype.equivFinOfCardEq (c i)) (l (a i) Q hQ).1
  rw [← A1 Q hQ ρ gρ q, (zelevinsky_irreducible_induced_and_rec_eq_sum (x := ptk k' Q hQ) W P g (unlinked_small fun b hb => ?_)).2 ρ gρ q, sm]
  · simp only [e2]; rfl
  · obtain ⟨i, -, hb⟩ := Multiset.mem_sum.1 hb
    exact Lt.small W P B M (ptk k' Q hQ) hm (u' _) b (e2 i ▸ hb)
end AutomorphicRepresentationsGL
