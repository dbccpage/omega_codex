import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.LFunctionsOfPairs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.CyclicPrimeBaseChange₂
open ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement
open ArtinGaloisProofs.b1_b91 (dg)
open ArtinGaloisProofs.l1b (E)

theorem pair {F : Type} [Field F] [NumberField F] {n m : ℕ} (n0 : 0 < n) (m0 : 0 < m) {π : AutomorphicRepresentationsGL.Cusp F (Fin n)}
    {τ : AutomorphicRepresentationsGL.Cusp F (Fin m)} (u : π.Unitary) (u' : τ.Unitary) {S : Finset (RankinSelbergTheory.Pl F)}
    {α : RankinSelbergTheory.Pl F → Fin n → ℂ} {β : RankinSelbergTheory.Pl F → Fin m → ℂ} (hα : RankinSelbergTheory.Sat π S α) (hβ : RankinSelbergTheory.Sat τ S β) :
    ∃ p G L : ℂ → ℂ, Differentiable ℂ p ∧ Differentiable ℂ G ∧ RankinSelbergTheory.IsPartialRankinSelbergL S α β L ∧ G 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → G s = p s * L s) ∧ (RankinSelbergTheory.Du π τ 0 → ∀ s, p s = s - 1) ∧ (¬ RankinSelbergTheory.Du π τ 0 → p 1 ≠ 0) := by
  obtain ⟨h1, h2⟩ := RankinSelbergTheory.Main.all.2.1 F n m π τ S α β n0 m0 u u' hα hβ
  by_cases h0 : RankinSelbergTheory.Du π τ 0
  · obtain ⟨f, L, hf, -, hL, hnz, hrel⟩ := h2 0 h0
    exact ⟨fun s => s - 1, f, L, differentiable_id.sub_const 1, hf, hL, hnz 1 (by simp),
      fun s hs => by simpa using hrel s hs, fun _ _ => rfl, fun z => (z h0).elim⟩
  by_cases h : ∃ t, RankinSelbergTheory.Du π τ t
  · obtain ⟨t, ht⟩ := h
    obtain ⟨f, L, hf, -, hL, hnz, hrel⟩ := h2 t ht
    refine ⟨fun s => s - 1 - (t : ℂ) * Complex.I, f, L,
      (differentiable_id.sub_const 1).sub_const _, hf, hL, hnz 1 (by simp), fun s hs => hrel s hs, fun z => (h0 z).elim,
      fun _ e => ?_⟩
    simp at e
    exact h0 (e ▸ ht)
  · push Not at h
    obtain ⟨L, hL, -, hLS, hnz⟩ := h1 h
    exact ⟨fun _ => 1, L, L, differentiable_const 1, hL, hLS, hnz 1 (by simp), fun s _ => (one_mul _).symm,
      fun z => (h0 z).elim, fun _ => one_ne_zero⟩

variable {K K' : Fld} {l : ℕ} [NumberField K] [NumberField K']

theorem isPrimitiveRoot_dg (he : l.Prime) (hc : CycExt l K K') (η : Gal K →* ℂˣ) (hη : ∀ g : Gal K, η g = 1 ↔ g.1 ∈ Gal K')
    (g : Gal K) : IsPrimitiveRoot (η g : ℂ) (dg K' l g.1) := by
  haveI : Fact l.Prime := ⟨he⟩
  unfold dg
  split_ifs with h
  · rw [(hη g).2 h, Units.val_one]; exact IsPrimitiveRoot.one
  · rw [← orderOf_eq_prime (x := (η g : ℂ)) (p := l)
      (by rw [← Units.val_pow_eq_pow_val, eta_pow he hc η hη, Units.val_one]) (fun e => h ((hη g).1 (Units.ext e)))]
    exact IsPrimitiveRoot.orderOf _

theorem self_twist (he : l.Prime) (hc : CycExt l K K') (η : Gal K →* ℂˣ) (hη : ∀ g : Gal K, η g = 1 ↔ g.1 ∈ Gal K')
    (f : RamanujanSelberg.Form K) (g : RamanujanSelberg.Form K')
    (hbc : letI := ArtinGalois.alg hc.1; SolubleTowers.IsWeakBaseChange f g)
    (htw : ∀ᶠ v in cofinite, ∃ x, Fr K' v x ∧ ∀ a, RamanujanSelberg.Sat v f.φ a → a.map (· * (η x : ℂ)) = a) : False := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨π, α, hu, hπ⟩ := sys f
  obtain ⟨π', α', hu', hπ'⟩ := sys g
  have good : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ x, Fr K' v x ∧ ∃ a, RamanujanSelberg.Sat v f.φ a ∧ a.map (· * (η x : ℂ)) = a ∧
      ∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v → RamanujanSelberg.Sat w g.φ (a.map (· ^ dg K' l x.1)) := by
    filter_upwards [htw, ev_down hc.1 hbc] with v ⟨x, hx, hi⟩ hb
    obtain ⟨w₀, e₀⟩ := over_ex hc.1 v
    obtain ⟨a, ha, -⟩ := hb w₀ e₀
    rw [e₀] at ha
    refine ⟨x, hx, a, ha, hi a ha, fun w hw => ?_⟩
    obtain ⟨b, hb1, hb2⟩ := hb w hw
    rw [hw] at hb1
    rwa [CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f hb1 ha, (hx.ov he hc w hw).2] at hb2
  let S : Finset (RamanujanSelberg.Pl K) := (eventually_cofinite.1 good).toFinset
  have hS : ∀ v ∉ S, ∃ x, Fr K' v x ∧ ∃ a, RamanujanSelberg.Sat v f.φ a ∧ a.map (· * (η x : ℂ)) = a ∧
      ∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v → RamanujanSelberg.Sat w g.φ (a.map (· ^ dg K' l x.1)) := fun v hv =>
    not_not.1 fun c => hv ((Set.Finite.mem_toFinset _).2 c)
  have sat : RankinSelbergTheory.Sat π S α := fun v hv => by
    obtain ⟨x, -, a, ha, -⟩ := hS v hv
    exact (hπ v a ha).1
  have sat' : RankinSelbergTheory.Sat π' (S.biUnion (Ovs hc)) α' := fun w hw => by
    obtain ⟨x, -, a, -, -, h⟩ := hS (w.under (𝓞 K)) fun h => hw (Finset.mem_biUnion.2 ⟨_, h, (mem_placesOver₃ hc _ _).2 rfl⟩)
    exact (hπ' w _ (h w rfl)).1
  obtain ⟨γ, hγ, eγ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual sat
  obtain ⟨γ', hγ', eγ'⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual sat'
  obtain ⟨p, G, L, hp, hG, hL, hG1, hrel, hdu, -⟩ := pair f.pos f.pos hu hu.dual sat hγ
  obtain ⟨p', G', L', hp', hG', hL', hG1', hrel', hdu', -⟩ := pair g.pos g.pos hu' hu'.dual sat' hγ'
  have ep := hdu ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
  have ep' := hdu' ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
  have key : ∀ s : ℂ, 1 < s.re → L' s = ∏ _i : Fin l, L s := fun s hs =>
    lFunction_eq_prod_of_local_factors hc (ι := Fin l) (fun _ => hL) hL' (fun v hv s => by
      obtain ⟨x, hx, a, ha, hi, hw⟩ := hS v hv
      rw [Finset.prod_congr rfl (g := fun _ => E a (a.map (·⁻¹)) ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ dg K' l x.1) fun w hw' => ?_]
      · rw [Finset.prod_const, ← pow_mul, mul_comm, hx.count he hc, eγ v hv, parameterMultiset_inv, (hπ v a ha).2]
        simp
      · have e := (mem_placesOver₃ hc v w).1 hw'
        have hw'' : w ∉ S.biUnion (Ovs hc) := fun h => by
          obtain ⟨v', h1, h2⟩ := Finset.mem_biUnion.1 h
          exact hv (e ▸ ((mem_placesOver₃ hc v' w).1 h2).symm ▸ h1)
        rw [eγ' w hw'', parameterMultiset_inv, (hπ' w _ (hw w e)).2, residueCard_cpow_above hc.1 w s, e, (hx.ov he hc w e).2, Multiset.map_map]
        rw [← E_inv (Nat.pos_of_ne_zero fun h0 => by
            have := hx.count he hc; rw [h0, mul_zero] at this; exact he.ne_zero this.symm)
          (isPrimitiveRoot_dg he hc η hη x) hi]
        simp only [Multiset.map_map, Function.comp_def, inv_pow]) s hs
  have id := ident (A := fun s => (s - 1) ^ (l - 1) * G' s) (B := fun s => G s ^ l)
    (((differentiable_id.sub_const 1).pow _).mul hG') (hG.pow _) fun s hs => by
      show (s - 1) ^ (l - 1) * G' s = G s ^ l
      rw [hrel' s hs, hrel s hs, ep', ep, key s hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        ← mul_assoc, pow_sub_one_mul he.ne_zero]
  have := congrFun id 1
  simp only [sub_self, zero_pow (Nat.sub_ne_zero_of_lt he.one_lt), zero_mul] at this
  exact hG1 (eq_zero_of_pow_eq_zero this.symm)

theorem chars (he : l.Prime) (hc : CycExt l K K') (ξ : RamanujanSelberg.Form K)
    (hξ : letI := ArtinGalois.alg hc.1; ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ c, RamanujanSelberg.Sat v ξ.φ {c} ∧
      ∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v → c ^ w.asIdeal.inertiaDeg (𝓞 K) = 1)
    (χ : Gal K → ℂ) (hχ : ∀ g, χ g = 1 ↔ g.1 ∈ Gal K') (hχl : ∀ g, χ g ^ l = 1)
    (ψ : Fin l → RamanujanSelberg.Form K) (hψ : ∀ᶠ v in cofinite, ∃ x, Fr K' v x ∧ ∀ k, RamanujanSelberg.Sat v (ψ k).φ {χ x ^ (k : ℕ)})
    (one : RamanujanSelberg.Form K') (hone : ∀ w, RamanujanSelberg.Sat w one.φ {1}) :
    ∃ k : Fin l, ∀ᶠ v in cofinite, ∀ a b, RamanujanSelberg.Sat v ξ.φ a → RamanujanSelberg.Sat v (ψ k).φ b → a = b := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨π, α, hu, hπ⟩ := sys ξ
  obtain ⟨π', α', hu', hπ'⟩ := sys one
  choose πk αk huk hπk using fun k => sys (ψ k)
  have good := hξ.and hψ
  let S : Finset (RamanujanSelberg.Pl K) := (eventually_cofinite.1 good).toFinset
  have hS : ∀ v ∉ S, (∃ c, RamanujanSelberg.Sat v ξ.φ {c} ∧ ∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v → c ^ w.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
      ∃ x, Fr K' v x ∧ ∀ k, RamanujanSelberg.Sat v (ψ k).φ {χ x ^ (k : ℕ)} := fun v hv =>
    not_not.1 fun c => hv ((Set.Finite.mem_toFinset _).2 c)
  have sat : RankinSelbergTheory.Sat π S α := fun v hv => by
    obtain ⟨⟨c, hc', -⟩, -⟩ := hS v hv
    exact (hπ v _ hc').1
  have satk : ∀ k, RankinSelbergTheory.Sat (πk k) S (αk k) := fun k v hv => by
    obtain ⟨-, x, -, h⟩ := hS v hv
    exact (hπk k v _ (h k)).1
  by_contra hne
  push Not at hne
  have ndu : ∀ k, ¬ RankinSelbergTheory.Du π (πk k).dual 0 := fun k h => by
    obtain ⟨v, ⟨a, b, ha, hb, ne⟩, hv⟩ := ((hne k).and_eventually
      (eventually_cofinite.2 (S.finite_toSet.subset fun v hv => not_not.1 hv) : ∀ᶠ v in cofinite, v ∉ S)).exists
    exact ne (by rw [← (hπ v a ha).2, ← (hπk k v b hb).2]; exact satake_multiset_eq h sat (satk k) v hv)
  choose γ hγ eγ using fun k => RankinSelbergTheory.HeckeEigenvalueBound.sat_dual (satk k)
  choose p G L hp hG hL hG1 hrel _hdu hp1 using fun k => pair ξ.pos (ψ k).pos hu (huk k).dual sat (hγ k)
  have sat' : RankinSelbergTheory.Sat π' (S.biUnion (Ovs hc)) α' := fun w _ => (hπ' w _ (hone w)).1
  obtain ⟨γ', hγ', eγ'⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual sat'
  obtain ⟨p', G', L', hp', hG', hL', hG1', hrel', hdu', -⟩ := pair one.pos one.pos hu' hu'.dual sat' hγ'
  have ep' := hdu' ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
  have key : ∀ s : ℂ, 1 < s.re → L' s = ∏ k, L k s := fun s hs =>
    lFunction_eq_prod_of_local_factors hc hL hL' (fun v hv s => by
      obtain ⟨⟨c, hc1, hc2⟩, x, hx, hk⟩ := hS v hv
      have hd : (if χ x = 1 then 1 else l) = dg K' l x.1 := by
        unfold dg; simp only [hχ]
      rw [Finset.prod_congr rfl (g := fun _ => E {1} {1} (((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ (if χ x = 1 then 1 else l))) fun w hw' => ?_]
      · obtain ⟨w₀, e₀⟩ := over_ex hc.1 v
        rw [Finset.prod_const, E_chars he (hχl x) _ (by rw [hd, ← (hx.ov he hc w₀ e₀).2]; exact hc2 w₀ e₀)
          (by rw [hd]; exact hx.count he hc)]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [eγ k v hv, parameterMultiset_inv, (hπ v _ hc1).2, (hπk k v _ (hk k)).2, Multiset.map_singleton]
      · have e := (mem_placesOver₃ hc v w).1 hw'
        have hw'' : w ∉ S.biUnion (Ovs hc) := fun h => by
          obtain ⟨v', h1, h2⟩ := Finset.mem_biUnion.1 h
          exact hv (e ▸ ((mem_placesOver₃ hc v' w).1 h2).symm ▸ h1)
        rw [eγ' w hw'', parameterMultiset_inv, (hπ' w _ (hone w)).2, residueCard_cpow_above hc.1 w s, e, (hx.ov he hc w e).2, Multiset.map_singleton,
          inv_one, hd]) s hs
  have id := ident (A := fun s => G' s * ∏ k, p k s) (B := fun s => (s - 1) * ∏ k, G k s)
    (hG'.mul (Differentiable.fun_finsetProd fun k _ => hp k)) ((differentiable_id.sub_const 1).mul (Differentiable.fun_finsetProd fun k _ => hG k))
    fun s hs => by
      show G' s * ∏ k, p k s = (s - 1) * ∏ k, G k s
      rw [hrel' s hs, ep', key s hs, Finset.prod_congr rfl fun k _ => hrel k s hs, Finset.prod_mul_distrib]
      ring
  have := congrFun id 1
  simp only [sub_self, zero_mul] at this
  exact mul_ne_zero hG1' (Finset.prod_ne_zero_iff.2 fun k _ => hp1 k (ndu k)) this

end ArtinGaloisProofs.CyclicPrimeBaseChange₂
