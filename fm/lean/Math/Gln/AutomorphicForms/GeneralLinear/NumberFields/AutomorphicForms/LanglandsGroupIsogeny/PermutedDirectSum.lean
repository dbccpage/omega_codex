import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps

open Function Subgroup MulAction
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.FlatP

section
variable {G M ι : Type} [Group G] [CommGroup M] [MulAction G ι]

theorem prod_quot (φ : ι → M) (i : ι) (U : Subgroup G) (l : U ≤ stabilizer G i) [U.FiniteIndex] [Fintype (G ⧸ stabilizer G i)] :
    ∏ᶠ x : G ⧸ U, φ (x.out • i) = (∏ q, φ (ofQuotientStabilizer G i q)) ^ U.relIndex (stabilizer G i) := by
  have := Fintype.ofFinite (G ⧸ U)
  have := Fintype.ofFinite (stabilizer G i ⧸ U.subgroupOf (stabilizer G i))
  rw [finprod_eq_prod_of_fintype, Fintype.prod_equiv (quotientEquivProdOfLE l) _ (fun p => φ (ofQuotientStabilizer G i p.1)) fun x => by
    conv_rhs => rw [← x.out_eq]
    rfl, Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.prod_pow, Finset.card_univ, relIndex, index, Nat.card_eq_fintype_card]

theorem prod_orbits [Fintype ι] [Fintype (orbitRel.Quotient G ι)] [∀ i : ι, Fintype (G ⧸ stabilizer G i)] (φ : ι → M) :
    ∏ ω : orbitRel.Quotient G ι, ∏ q, φ (ofQuotientStabilizer G ω.out q) = ∏ i, φ i := by
  rw [← Fintype.prod_sigma' fun (ω : orbitRel.Quotient G ι) (q : G ⧸ stabilizer G ω.out) => φ (ofQuotientStabilizer G ω.out q)]
  refine Fintype.prod_equiv (selfEquivSigmaOrbitsQuotientStabilizer G ι).symm _ _ ?_
  rintro ⟨ω, ⟨g⟩⟩
  rfl

theorem exists_cyclic {U₀ U : Subgroup G} (l : U₀ ≤ U) (n : ∀ g ∈ U, Normalises g U₀) {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (d : U₀.relIndex U ∣ p * r) :
    ∃ u ∈ U, (zpowers u ⊔ U₀).relIndex U ∣ r := by
  by_cases h : p ∣ U₀.relIndex U
  · have : (U₀.subgroupOf U).Normal := ⟨fun x t g => (n g g.2 x).2 t⟩
    have : (U₀.subgroupOf U).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero (mul_ne_zero hp.ne_zero hr) d⟩
    have := Fact.mk hp
    obtain ⟨q, o⟩ := exists_prime_orderOf_dvd_card' (G := U ⧸ U₀.subgroupOf U) p h
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ q
    refine ⟨u, u.2, ?_⟩
    have e : (zpowers u.1 ⊔ U₀).subgroupOf U = (zpowers (QuotientGroup.mk' (U₀.subgroupOf U) u)).comap (QuotientGroup.mk' _) := by
      rw [← MonoidHom.map_zpowers, QuotientGroup.comap_map_mk', subgroupOf_sup (zpowers_le_of_mem u.2) l, sup_comm]
      congr 1
      exact (congrArg (comap U.subtype) (U.subtype.map_zpowers u).symm).trans (comap_map_eq_self_of_injective U.subtype_injective _)
    rw [relIndex, e, index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have c := (zpowers (QuotientGroup.mk' (U₀.subgroupOf U) u)).card_mul_index
    rw [Nat.card_zpowers, o] at c
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos (c ▸ d)
  · refine ⟨1, U.one_mem, ?_⟩
    rw [zpowers_one_eq_bot, bot_sup_eq]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm.dvd_of_dvd_mul_left d

theorem exists_two {U₀ U : Subgroup G} (l : U₀ ≤ U) (n : ∀ g ∈ U, Normalises g U₀) (d : U₀.relIndex U ∣ 6) :
    ∃ (u : Bool → G) (a : Bool → ℤ), (∀ b, u b ∈ U) ∧ ∑ b, a b * (zpowers (u b) ⊔ U₀).relIndex U = 1 := by
  obtain ⟨u, hu, a, e⟩ := exists_cyclic l n Nat.prime_two three_ne_zero d
  obtain ⟨v, hv, b, f⟩ := exists_cyclic l n Nat.prime_three two_ne_zero d
  refine ⟨fun t => cond t u v, fun t => cond t a (-b), by rintro (_ | _) <;> assumption, ?_⟩
  have e' : (3 : ℤ) = _ := congrArg Nat.cast e
  have f' : (2 : ℤ) = _ := congrArg Nat.cast f
  push_cast at e' f'
  simp only [Fintype.sum_bool, cond]
  linarith
end

variable {G : Cpt} {A : Subgroup G} [A.Normal]
theorem act_apply (g : G) (y : CircleCharacters A) (a : A) : act g y a = y (MulAut.conjNormal g⁻¹ a) := rfl
theorem act_act (g h : G) (y : CircleCharacters A) : act g (act h y) = act (g * h) y := by ext a; simp [act_apply]
theorem act_one (y : CircleCharacters A) : act 1 y = y := by ext a; simp [act_apply]
def actHom (g : G) : CircleCharacters A →* CircleCharacters A := ⟨⟨act g, rfl⟩, fun _ _ => rfl⟩
theorem act_prod {ι : Type} (g : G) (s : Finset ι) (c : ι → CircleCharacters A) : act g (∏ i ∈ s, c i) = ∏ i ∈ s, act g (c i) := map_prod (actHom g) c s
theorem act_zpow (g : G) (c : CircleCharacters A) (n : ℤ) : act g (c ^ n) = act g c ^ n := map_zpow (actHom g) c n

theorem pieces {ι : Type} [Fintype ι] [MulAction G ι] (X : ι → Subgroup (CircleCharacters A)) (eqv : ∀ (g : G) i, ∀ χ ∈ X i, act g χ ∈ X (g • i))
    (ind : ∀ c : ι → CircleCharacters A, (∀ i, c i ∈ X i) → ∏ i, c i = 1 → ∀ i, c i = 1)
    (six : ∀ i, ∃ U₀ : Subgroup G, IsOpen (U₀ : Set G) ∧ U₀ ≤ stabilizer G i ∧ (∀ g ∈ stabilizer G i, Normalises g U₀) ∧ U₀.relIndex (stabilizer G i) ∣ 6 ∧
      ∀ g ∈ U₀, ∀ χ ∈ X i, act g χ = χ)
    (real : ∀ i (H : Subgroup G), IsOpen (H : Set G) → ∀ χ ∈ X i, (∀ g ∈ H, act g χ = χ) → Realised H χ) :
    ∃ Y : Subgroup (CircleCharacters A), (∀ i, X i ≤ Y) ∧ Y ≤ ⨆ i, X i ∧ Stable Y ∧
      ∃ (n : ℕ) (U : Fin n → Subgroup G) (θ : Fin n → CircleCharacters A → CircleCharacters A), (∀ k, Piece Y (U k) (θ k)) ∧ ∀ y ∈ Y, ∏ k, trc (U k) (θ k) y = y := by
  let Y : Subgroup (CircleCharacters A) := ⟨⟨⟨{y | ∃ c : ι → CircleCharacters A, (∀ i, c i ∈ X i) ∧ ∏ i, c i = y}, by
    rintro _ _ ⟨c, a, rfl⟩ ⟨d, b, rfl⟩
    exact ⟨c * d, fun i => mul_mem (a i) (b i), Finset.prod_mul_distrib⟩⟩, 1, fun i => one_mem _, by simp⟩, by
    rintro _ ⟨c, a, rfl⟩
    exact ⟨c⁻¹, fun i => inv_mem (a i), Finset.prod_inv_distrib _⟩⟩
  have le (i) : X i ≤ Y := fun χ h => ⟨Pi.mulSingle i χ, fun j => by
    by_cases e : j = i
    · subst e; simpa
    · simp [e], by simp⟩
  have ex : ∀ y ∈ Y, ∃ c : ι → CircleCharacters A, (∀ i, c i ∈ X i) ∧ ∏ i, c i = y := fun _ h => h
  choose! θ mem prd using ex
  have uq (c : ι → CircleCharacters A) (h : ∀ i, c i ∈ X i) (i) : θ (∏ i, c i) i = c i :=
    div_eq_one.1 (ind (fun i => θ (∏ i, c i) i / c i) (fun i => div_mem (mem _ ⟨c, h, rfl⟩ i) (h i)) (by rw [Finset.prod_div_distrib, prd _ ⟨c, h, rfl⟩, div_self']) i)
  have mv (g : G) (y) (h : y ∈ Y) : act g y = ∏ i, act g (θ y (g⁻¹ • i)) := by
    conv_lhs => rw [← prd y h, act_prod]
    exact (Equiv.prod_comp (MulAction.toPerm g⁻¹) fun i => act g (θ y i)).symm
  have mm (g : G) (y) (h : y ∈ Y) (i) : act g (θ y (g⁻¹ • i)) ∈ X i := by simpa using eqv g _ _ (mem y h (g⁻¹ • i))
  have st : Stable Y := fun g y h => ⟨_, mm g y h, (mv g y h).symm⟩
  have eq (g : G) (y) (h : y ∈ Y) (i) : θ (act g y) i = act g (θ y (g⁻¹ • i)) := by rw [mv g y h, uq _ (mm g y h)]
  have mul (y) (h : y ∈ Y) (y') (h' : y' ∈ Y) (i) : θ (y * y') i = θ y i * θ y' i := by
    conv_lhs => rw [← prd y h, ← prd y' h', ← Finset.prod_mul_distrib]
    exact uq _ (fun i => mul_mem (mem y h i) (mem y' h' i)) i
  choose U₀ op l nm dv fx using six
  choose u a hu ha using fun i => exists_two (l i) (nm i) (dv i)
  have ls (i b) : zpowers (u i b) ⊔ U₀ i ≤ stabilizer G i := sup_le (zpowers_le_of_mem (hu i b)) (l i)
  have := Fintype.ofFinite (orbitRel.Quotient G ι)
  let e := (Fintype.equivFin (orbitRel.Quotient G ι × Bool)).symm
  have pc (i b) : Piece Y (zpowers (u i b) ⊔ U₀ i) fun y => θ y i ^ a i b := by
    refine ⟨U₀ i, u i b, op i, nm i _ (hu i b), rfl, fun y h => ?_⟩
    have m := zpow_mem (mem y h i) (a i b)
    refine ⟨le i m, fun y' h' => by simp only [mul y h y' h', mul_zpow], fun g t => ?_, fun g t => fx i g t _ m, fun H s _ f => real i H (isOpen_mono s (op i)) _ m f⟩
    simp only [eq g y h, act_zpow, mem_stabilizer_iff.1 (inv_mem (ls i b t))]
  refine ⟨Y, le, ?_, st, _, fun k => zpowers (u (e k).1.out (e k).2) ⊔ U₀ (e k).1.out, fun k y => θ y (e k).1.out ^ a (e k).1.out (e k).2, fun k => pc _ _, fun y h => ?_⟩
  · rintro _ ⟨c, m, rfl⟩
    exact prod_mem fun i _ => le_iSup X i (m i)
  have fi (H : Subgroup G) (o : IsOpen (H : Set G)) : H.FiniteIndex := have := H.quotient_finite_of_isOpen o; finiteIndex_of_finite_quotient
  have (i : ι) : Fintype (G ⧸ stabilizer G i) := have := fi _ (isOpen_mono (l i) (op i)); Fintype.ofFinite _
  rw [e.prod_comp fun p => trc (zpowers (u p.1.out p.2) ⊔ U₀ p.1.out) (fun y => θ y p.1.out ^ a p.1.out p.2) y, Fintype.prod_prod_type]
  conv_rhs => rw [← prd y h, ← prod_orbits (G := G)]
  refine Finset.prod_congr rfl fun ω _ => ?_
  dsimp only
  generalize ω.out = i
  have key (b : Bool) : trc (zpowers (u i b) ⊔ U₀ i) (fun y => θ y i ^ a i b) y =
      (∏ q, θ y (ofQuotientStabilizer G i q)) ^ (a i b * (zpowers (u i b) ⊔ U₀ i).relIndex (stabilizer G i)) := by
    have := fi (zpowers (u i b) ⊔ U₀ i) (isOpen_mono le_sup_right (op i))
    rw [zpow_mul, zpow_natCast, ← Finset.prod_zpow, ← prod_quot (fun j => θ y j ^ a i b) i _ (ls i b)]
    simp only [trc, eq _ y h, act_zpow, act_act, mul_inv_cancel, act_one, inv_inv]
  have ha := ha i
  simp only [key, Fintype.prod_bool, Fintype.sum_bool, ← zpow_add] at ha ⊢
  rw [ha, zpow_one]

end GeneralLinearForms.Unique.FlatP
