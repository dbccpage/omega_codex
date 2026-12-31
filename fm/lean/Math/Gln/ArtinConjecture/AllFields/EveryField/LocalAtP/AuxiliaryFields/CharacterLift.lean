import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.CharacterLifting.AnticyclotomicHomomorphisms
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.CharacterLifting.UnramifiedLift
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 600000 in
theorem exists_lift {D₁ : Setting p} {F : LimitField p} (h : D₁.IsExt F) (gal : IsGaloisExt D₁.F.toSubgroup F) (idx : F.toSubgroup.relIndex D₁.F = p)
    {M : ℕ} (big : 3 * D₁.N + D₁.a + 1 ≤ M) {χ : 𝔾 p → ZMod (p ^ M)} (hχ : Unr D₁ D₁.F M χ) (onto : ∃ g ∈ (D₁.extend h).Γ, χ g = 1)
    {γ γ₁ : 𝔾 p → ℤ_[p]} (hγ : Anti (D₁.extend h) D₁.F ∅ γ) (hγ₁ : Anti (D₁.extend h) D₁.F ∅ γ₁)
    (ne : ∃ g ∈ (D₁.extend h).Γ, γ g ≠ 0) (ne₁ : ∃ g ∈ (D₁.extend h).Γ, γ₁ g ≠ 0) :
    ∃ (S : (D₁.extend h).K.Lev) (γ' : 𝔾 p → ℤ_[p]), (D₁.extend h).IsLevel (D₁.extend h).all.set S ∧ IsLevel D₁.F S.set ∧ Anti (D₁.extend h) D₁.F S.set γ' ∧
      (∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ D₁.F, γ' g = 0) ∧ (∃ g ∈ (D₁.extend h).Γ, γ g ≠ 0 ∧ γ' g ≠ 0) ∧
      ∀ v ∈ S.primes, ¬ Wild v → γ₁ (frob v) ≠ 0 ∧ γ (frob v) ≠ 0 ∧ γ' (frob v) ≠ 0 ∧ 3 * D₁.N * ‖γ' (tau v)‖ ≤ ‖γ' (frob v)‖ := by
  have p1 := (Fact.out : p.Prime).one_lt
  have M2 : D₁.a + 2 ≤ M := by simp only [Const.N] at big; omega
  have le (g : (D₁.extend h).K.G) : g.1 ∈ D₁.k := CharacterLifting.K_le h g.2
  have lc : IsLocallyConstant fun g : (D₁.extend h).K.G => χ g := hχ.cont.comp_continuous (continuous_subtype_val.subtype_mk le)
  have r : ZMod (p ^ M) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) _
  obtain ⟨φ, hφ, φ1⟩ := onto
  have rφ : r (χ φ) ≠ 0 := by simp [φ1]
  have radd (g) (a : g ∈ D₁.k) (x) (b : x ∈ D₁.k) : r (χ (g * x)) = r (χ g) + r (χ x) := by rw [hχ.add g a x b, map_add]
  have runr (w : Place p) (g) (a : g ∈ D₁.k) (i : g ∈ w.I) : r (χ g) = 0 := by rw [hχ.unr w g a i, map_zero]
  obtain ⟨c, hc, z⟩ := CharacterLifting.exists_class h hγ ne
  obtain ⟨c₁, hc₁, z₁⟩ := CharacterLifting.exists_class h hγ₁ ne₁
  obtain ⟨T, hT, ψ, hψ, wild, eq⟩ := CharacterLifting.exists_lift (D₁.extend h).f1 (RankInduction₂.StableLevel.admitsPrimeExtension_set (D₁.extend h).all) (n := 3) (by have := D₁.B.seven_le; omega)
    ![c, c₁, fun g => r (χ g)] (Fin.cases hc <| Fin.cases hc₁ <| Fin.cases ⟨fun S => S.mem_homs_zmod.2 ⟨fun g x => radd _ (le g) _ (le x), (lc.comp r).continuous,
      fun w _ g => runr w _ (le g)⟩, ⟨φ, (D₁.extend h).Γ_le_K hφ⟩, hφ.2, rφ⟩ (·.elim0))
    (fun g x => hχ.add _ (le g) _ (le x)) lc (fun w g => hχ.unr w _ (le g)) fun w m g i => hχ.triv w m _ ⟨i, (le g).1⟩
  obtain ⟨S, l, ⟨st, hS⟩, cj⟩ := RankInduction₂.StableLevel.IsSupportedOnAllowedPlaces.sat (S := T) ((CharacterLifting.K_le h).trans D₁.k_le_F) (fun w m => (hT w m).imp_right And.left) (CharacterLifting.stable_all h gal)
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := CharacterLifting.exists_cores (k := D₁.k) (fun g m => st g m.1) (T.homs_mono l hψ) wild hχ.add (CharacterLifting.K_le h) eq
  obtain ⟨γ', anti, triv, e⟩ := CharacterLifting.exists_anti h st t1 t2 t3 t4 hχ t5
  have nd := CharacterLifting.not_dvd_index h idx
  generalize 2 * (D₁.extend h).K.G.relIndex D₁.k = n at nd e
  have low {g} (m : g ∈ D₁.k) (u : r (χ g) ≠ 0) : ¬ (p : ℤ_[p]) ^ (D₁.a + 2) ∣ γ' g := fun d => by
    rw [← ZMod.natCast_zmod_val (χ g), map_natCast, Ne, ZMod.natCast_eq_zero_iff] at u
    rw [← CharacterLifting.redPow_eq_zero, ← PadicInt.zmod_cast_comp_toZModPow _ _ M2, RingHom.comp_apply, e g m, ← ZMod.natCast_zmod_val (χ g), ← Nat.cast_mul,
      map_natCast, ZMod.natCast_eq_zero_iff] at d
    exact nd (((Fact.out : p.Prime).coprime_pow_of_not_dvd u).symm.dvd_of_dvd_mul_right d)
  refine ⟨S, γ', ⟨fun g m => st g (h.le m), hS⟩, ⟨⟨st, S.isLevel.finite⟩, S.isLevel.2⟩, anti, triv, ?_, fun v m t => ?_⟩
  · by_contra! H
    obtain ⟨g, hg, ne⟩ := ne
    have a := CharacterLifting.K_le h ((D₁.extend h).Γ_le_K hg)
    have b := CharacterLifting.K_le h ((D₁.extend h).Γ_le_K hφ)
    have n : γ' φ ≠ 0 := fun z => low b rφ (z ▸ dvd_zero _)
    have := H _ (mul_mem hg hφ) (by rwa [hγ.add _ a _ b, not_not.1 (mt (H φ hφ) n), add_zero])
    exact n (by rwa [anti.add _ a _ b, H g hg ne, zero_add] at this)
  rw [S.mem_primes] at m
  obtain ⟨w, hw, x, hx, k⟩ := cj _ m
  have good := ((hT w hw).resolve_left fun m => t (show v.place ∈ pPlaces p from k ▸ Place.smul_mem_pPlaces.2 m)).2.2
  have sp := ((hS _ m).resolve_left t).2.trans (D₁.extend h).Γ_le_K
  have van {γ} (a : Anti (D₁.extend h) D₁.F ∅ γ) := CharacterLifting.van_of_frob h sp hx k γ a.add a.cont.restrict a.anti (a.unr _ fun m => t (Or.resolve_right m id))
  have lo := low (le (frob v)) fun e => good 2 (CharacterLifting.van_of_frob h sp hx k (fun g => r (χ g)) radd (hχ.cont.comp r).continuous
    (fun g m => by simp only [hχ.anti g m, map_neg]) (runr _) e)
  refine ⟨fun e => good 1 fun g i => z₁ g (van hγ₁ e g i), fun e => good 0 fun g i => z g (van hγ e g i), fun z => lo (z ▸ dvd_zero _), ?_⟩
  have hi := e _ (le (tau v))
  rw [hχ.unr _ _ (le _) (isTau_tau t).1.1.1, mul_zero, CharacterLifting.redPow_eq_zero] at hi
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hi lo
  rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, not_lt] at lo
  refine (mul_le_mul (b := (p : ℝ) ^ ((3 * D₁.N : ℕ) : ℤ)) (by exact_mod_cast (Nat.lt_pow_self p1).le) hi (norm_nonneg _) (by positivity)).trans (le_trans ?_ lo)
  rw [← zpow_add₀ (by positivity)]
  exact zpow_le_zpow_right₀ (by exact_mod_cast p1.le) (by omega)

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
