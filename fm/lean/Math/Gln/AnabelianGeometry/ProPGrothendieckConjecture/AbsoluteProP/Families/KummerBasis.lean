import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField ProPGrothendieck.MarkedLine
theorem valuation_sub_eq_one_of_valuation_aeval_eq_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t : Ω} {B : Finset K} {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V)
    (c : (V.comap (algebraMap K⟮t⟯ Ω)).valuation (aeval (AdjoinSimple.gen K t) (pb B)) = 1) : ∀ b ∈ B, V.valuation (t - algebraMap K Ω b) = 1 := by
  have z : aeval (AdjoinSimple.gen K t) (pb B) ≠ 0 := fun z => by simp [z] at c
  have c : V.valuation (algebraMap K⟮t⟯ Ω _) = 1 := (HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ ((_root_.map_ne_zero _).2 z)).2 ((HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ z).1 c)
  rw [← aeval_algebraMap_apply, pb] at c
  simp only [map_prod, map_sub, aeval_X, aeval_C, AdjoinSimple.algebraMap_gen] at c
  have m := fun b => v.2 _ (isAlgebraic_algebraMap (R := K) (A := Ω) b)
  by_cases h : t ∈ V
  · exact (Finset.prod_eq_one_iff_of_le_one' fun b _ => (V.valuation_le_one_iff _).2 (sub_mem h (m b))).1 c
  exact (Finset.prod_eq_one_iff_of_one_le' fun b _ => (not_le.1 fun o => h (by simpa using add_mem ((V.valuation_le_one_iff _).1 o) (m b))).le).1 c
theorem linearFactorRootsInTower_of (_ : NormalClosedSubgroupCover) (fr : PuncturedLineFreeProP) : LinearFactorRootsInTower := by
  classical
  intro p _ K Ω _ _ _ _ _ t B p2 ne tr _ n ρ hρ
  obtain ⟨a, fa⟩ := fr p K Ω t B p2 ne tr ‹_›
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨ζ, z⟩ := (rootsOfUnity_holds p Ω).1
  obtain ⟨A, -, C⟩ := kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p K Ω K⟮t⟯ (AdjoinSimple.gen K t) ζ rfl (fun o => tr (isAlgebraic_iff.1 o :)) z
  have P : p ^ n ≠ 0 := NeZero.ne _
  have t0 : ∀ b, t - algebraMap K Ω b ≠ 0 := fun b o => tr (sub_eq_zero.1 o ▸ isAlgebraic_algebraMap b)
  have r0 : ∀ b, ρ b ≠ 0 := fun b o => t0 b (by rw [← hρ, o, zero_pow P])
  have f : ∀ b (s : Ge K⟮t⟯), s.1 (t - algebraMap K Ω b) = t - algebraMap K Ω b := fun b s => s.1.commutes (AdjoinSimple.gen K t - algebraMap K _ b)
  choose l l1 l2 l3 using fun b => A _ (t0 b) (f b)
  have l4 : ∀ (b : B) s, l b s = 1 → s.1 (ρ b) = ρ b := fun b s o => by simpa using (l2 b s 0).2 (by simp [o]) n _ (hρ b)
  have k : ∀ b, ρ b ∈ ProPTowerField p t (pb B) := by
    rintro b _ ⟨s, o, rfl⟩
    exact l4 b s (maxProPUnramifiedKernel_le_ker_of_inertia_trivial _ (l1 b) (fun V v c => l3 b V v (valuation_sub_eq_one_of_valuation_aeval_eq_one v (not_not.1 c) b b.2)) o)
  have w : ∀ b (u : Ge K⟮t⟯), (u.1 (ρ b) / ρ b) ^ p ^ n = 1 := fun b u => by rw [div_pow, ← map_pow, hρ, f, div_self (t0 _)]
  let κ : B → Ge K⟮t⟯ →* Ω := fun b => ⟨⟨fun u => u.1 (ρ b) / ρ b, by simp [r0]⟩, fun u v => by
    have := (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (.of_pow P.bot_lt (w b v ▸ isAlgebraic_one))
    rw [map_div₀, div_eq_iff (by simp [r0])] at this
    simp only [Subgroup.coe_mul, AlgEquiv.mul_apply, this]
    ring⟩
  let G : Submonoid (Ge K⟮t⟯ →* Ω) := ⟨⟨{h | IsLocallyConstant h ∧ (∀ u ∈ (PuncturedLineProPKernel p t (pb B)).subgroupOf _, h u = 1) ∧ ∀ u, h u ^ p ^ n = 1},
    fun x y => ⟨x.1.mul y.1, fun u o => by simp [x.2.1 u o, y.2.1 u o], fun u => by simp [mul_pow, x.2.2, y.2.2]⟩⟩, .const 1, fun _ _ => rfl, fun _ => one_pow _⟩
  have g : ∀ i : B → ZMod (p ^ n), ∏ b, κ b ^ (i b).val ∈ G := fun i => prod_mem fun b _ => G.pow_mem (x := κ b)
    ⟨((isLocallyConstant_algEquiv_apply₃ (ρ b)).comp_continuous continuous_subtype_val).comp (· / ρ b), fun u o => (div_eq_one_iff_eq (r0 b)).2 (k b _ o), w b⟩ _
  have cd := HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω (p ^ n)
  let E : G → Ge K⟮t⟯ →* rootsOfUnity (p ^ n) Ω := fun h => h.1.toHomUnits.codRestrict _ fun u => Units.ext (h.2.2.2 u)
  have e : Function.Injective fun h => E h ∘ a := fun h h' o => by
    have q : ∀ h, IsLocallyConstant (E h) ∧ (PuncturedLineProPKernel p t (pb B)).subgroupOf _ ≤ (E h).ker := fun h =>
      ⟨.desc _ (fun x => x.1.1) h.2.1 (Units.val_injective.comp Subtype.val_injective), fun u o => Subtype.ext (Units.ext (h.2.2.1 u o))⟩
    have := (fa _ (.of_card cd) _).unique ⟨(q h).1, (q h).2, o⟩ ⟨(q h').1, (q h').2, rfl⟩
    exact Subtype.ext (MonoidHom.ext fun u => congrArg (fun f => (f u).1.1) this)
  have j : Function.Injective fun i => (⟨_, g i⟩ : G) := fun i i' o => funext fun b => by
    obtain ⟨⟨V, v, y⟩, D⟩ := C _ (isAlgebraic_algebraMap b.1)
    obtain ⟨s, s1, s2⟩ := (D V v y).2.1 1
    have s2 := s2 n _ (hρ b)
    rw [((rootsOfUnity_holds p Ω).2 _ z).1] at s2
    have q : ∀ i : B → ZMod (p ^ n), (∏ b, κ b ^ (i b).val) s = ζ n ^ (i b).val := fun i => by
      rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single b (fun c _ d => ?_) (by simp)]
      · simp [κ, s2, r0]
      simp [κ, r0, l4 c s (l3 c V v ((HasValueAtPlace₄.sub y (hasValueAtPlace_algebraMap_const _)).one v (sub_ne_zero.2 (Subtype.val_injective.ne d.symm))) s s1)]
    exact ZMod.val_injective _ ((z n).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by rw [← q, ← q, Subtype.mk.inj o]))
  refine ⟨k, fun h h1 h2 h3 => ?_⟩
  obtain ⟨i, o⟩ := ((e.comp j).bijective_of_nat_card_le (by rw [Nat.card_fun, Nat.card_fun, cd, Nat.card_zmod])).2 (E ⟨h, h1, h2, h3⟩ ∘ a)
  have q : ∀ i : B → ZMod (p ^ n), (∀ u, h u = ∏ b, (u.1 (ρ b) / ρ b) ^ (i b).val) ↔ h = ∏ b, κ b ^ (i b).val := fun i => by simp [MonoidHom.ext_iff, κ]
  have o := (Subtype.mk.inj (e o)).symm
  exact ⟨i, (q i).2 o, fun i' o' => j (Subtype.ext (((q i').1 o').symm.trans o))⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
