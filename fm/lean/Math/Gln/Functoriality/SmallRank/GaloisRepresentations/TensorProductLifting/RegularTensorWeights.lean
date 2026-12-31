import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mh2

theorem ex_l (K : Fld) [FiniteDimensional ℚ K] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ l : ℕ, l.Prime ∧ l ∉ B ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K := by
  obtain ⟨N, hNf, hKN, hN⟩ := CharactersWithLocalConditions.exists_normal K
  have := hNf
  obtain ⟨Q, hQ, hB', hD⟩ := TameTaylorWilesSystems.UnitaryFormTowers.split_place N B hB
  have := hQ
  obtain ⟨l, hl, hlQ⟩ := CharactersWithLocalConditions.exists_prime_under Q
  refine ⟨l, hl, fun m => hB' l m hlQ, fun P hP h => ?_⟩
  obtain ⟨g, rfl⟩ := same_bot hl hQ hP hlQ h
  intro x hx
  have h1 : g⁻¹ * x * g ∈ Dec Q := by
    have hx' : x • g • Q = g • Q := hx
    show (g⁻¹ * x * g) • Q = Q
    rw [mul_smul, mul_smul, hx', inv_smul_smul]
  have h2 := hN g _ (hD h1)
  exact Gal_anti hKN (by simpa [mul_assoc] using h2)

theorem ex_l2 (K : Fld) [FiniteDimensional ℚ K] (P₁ P₂ : Ideal Zb) (h₁ : P₁.IsMaximal) (h₂ : P₂.IsMaximal) :
    ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P₁ ∧ (l : Zb) ∉ P₂ ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K := by
  have := h₁
  have := h₂
  obtain ⟨p₁, a₁, b₁⟩ := CharactersWithLocalConditions.exists_prime_under P₁
  obtain ⟨p₂, a₂, b₂⟩ := CharactersWithLocalConditions.exists_prime_under P₂
  obtain ⟨l, hl, hB, hs⟩ := ex_l K {p₁, p₂} (by simp [a₁, a₂, Finset.mem_insert])
  have key : ∀ (p : ℕ) (Q : Ideal Zb), Q.IsMaximal → p.Prime → (p : Zb) ∈ Q → l ≠ p → (l : Zb) ∉ Q := by
    intro p Q hQ hp hpQ ne hlQ
    have cop : Nat.Coprime l p := (Nat.coprime_primes hl hp).2 ne
    obtain ⟨a, b, e⟩ : ∃ a b : ℤ, (l : ℤ) * a + (p : ℤ) * b = 1 :=
      ⟨l.gcdA p, l.gcdB p, by have := Nat.gcd_eq_gcd_ab l p; rw [cop] at this; push_cast at this; linarith⟩
    have e' : (l : Zb) * (a : Zb) + (p : Zb) * (b : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ Q.add_mem (Q.mul_mem_right _ hlQ) (Q.mul_mem_right _ hpQ)))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB
  exact ⟨l, hl, key p₁ P₁ h₁ a₁ b₁ hB.1, key p₂ P₂ h₂ a₂ b₂ hB.2, hs⟩

theorem strict_gap {n : ℕ} (f : Fin n → ℤ) (hf : StrictMono f) (d : ℕ) :
    ∀ i j : Fin n, j.val = i.val + d → f i + d ≤ f j := by
  induction d with
  | zero => intro i j h; have : i = j := Fin.ext (by omega); simp [this]
  | succ d ih =>
    intro i j h
    have hlt : j.val - 1 < n := by omega
    have h1 := ih i ⟨j.val - 1, hlt⟩ (by simp only; omega)
    have h2 : f ⟨j.val - 1, hlt⟩ < f j := hf (by show j.val - 1 < j.val; omega)
    push_cast; omega

theorem regularAlgebraic_of_injective {K : Fld} [NumberField K] {n k : ℕ} (hn : n = 2 * k + 1) (π : Cusp K (Fin n)) (x : Fin n → ℤ)
    (hx : Function.Injective x) (h : ∀ τ, π.inf τ = Finset.univ.val.map fun i => ((x i : ℤ) : ℂ)) : π.IsRegularAlgebraic := by
  let s : Finset ℤ := Finset.univ.map ⟨x, hx⟩
  have hc : s.card = n := by simp [s]
  let f := s.orderEmbOfFin hc
  have hfm : (Finset.univ.val.map fun i => f i) = Finset.univ.val.map x := by
    have h1 := congrArg Finset.val (Finset.map_orderEmbOfFin_univ s hc)
    rw [Finset.map_val] at h1
    exact h1.trans rfl
  refine ⟨fun _ i => -(f i) - ((k : ℤ) - i), fun τ => ⟨fun a b hab => ?_, ?_⟩⟩
  · have hg := strict_gap f f.strictMono (b.val - a.val) a b (by have : a.val ≤ b.val := hab; omega)
    have : a.val ≤ b.val := hab
    have e : ((b.val - a.val : ℕ) : ℤ) = (b.val : ℤ) - a.val := by omega
    rw [e] at hg
    dsimp only
    omega
  · rw [h τ]
    have : (Finset.univ.val.map fun i => ((x i : ℤ) : ℂ)) = (Finset.univ.val.map x).map fun z : ℤ => (z : ℂ) := by
      rw [Multiset.map_map]; rfl
    rw [this, ← hfm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [AutomorphicRepresentationsGL.rhoB, Function.comp]
    subst hn
    push_cast
    ring

theorem sumM_map_univ {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    multisetSumset (Finset.univ.val.map a) (Finset.univ.val.map b) = Finset.univ.val.map fun t : Fin (m * n) =>
      a (finProdFinEquiv.symm t).1 + b (finProdFinEquiv.symm t).2 := by
  have h1 : (Finset.univ.val.map fun t : Fin (m * n) => a (finProdFinEquiv.symm t).1 + b (finProdFinEquiv.symm t).2) =
      Finset.univ.val.map fun p : Fin m × Fin n => a p.1 + b p.2 := by
    rw [← Multiset.map_univ_val_equiv (finProdFinEquiv (m := m) (n := n)).symm, Multiset.map_map]
    rfl
  rw [h1, ← Finset.univ_product_univ, Finset.product_val]
  show _ = Multiset.map _ ((Finset.univ.val : Multiset (Fin m)).bind fun i =>
    (Finset.univ.val : Multiset (Fin n)).map (Prod.mk i))
  rw [multisetSumset, Multiset.map_bind, Multiset.bind_map]
  simp only [Multiset.map_map]
  rfl

theorem regularAlgebraic_of_sumM_apM {K : Fld} [NumberField K] {m m' u u' : ℕ} (hm : Odd m) (hm' : Odd m') (hu : 0 < u) (h : m * u ≤ u')
    (π : Cusp K (Fin (m * m'))) (hi : ∀ τ, π.inf τ = multisetSumset (apM m u) (apM m' u')) : π.IsRegularAlgebraic := by
  obtain ⟨k, hk⟩ := hm
  obtain ⟨k', hk'⟩ := hm'
  let e := (finProdFinEquiv (m := m) (n := m')).symm
  let x : Fin (m * m') → ℤ := fun t => (u : ℤ) * ((e t).1.val - k) + (u' : ℤ) * ((e t).2.val - k')
  refine regularAlgebraic_of_injective (k := 2 * k * k' + k + k') (by rw [hk, hk']; ring) π x ?_ fun τ => ?_
  · intro s t hst
    have i1 := (e s).1.isLt
    have i2 := (e t).1.isLt
    have j1 := (e s).2.isLt
    have j2 := (e t).2.isLt
    have hst' : (u : ℤ) * (((e s).1.val : ℤ) - (e t).1.val) = (u' : ℤ) * (((e t).2.val : ℤ) - (e s).2.val) := by
      simp only [x] at hst; linarith
    have hu' : (0 : ℤ) < u := by exact_mod_cast hu
    have hmu : (m : ℤ) * u ≤ u' := by exact_mod_cast h
    have b1 : ((e s).1.val : ℤ) - (e t).1.val < m := by omega
    have b2 : -(m : ℤ) < ((e s).1.val : ℤ) - (e t).1.val := by omega
    have hj : (e s).2 = (e t).2 := by
      by_contra ne
      have ne' : ((e t).2.val : ℤ) - (e s).2.val ≠ 0 := fun z => ne (Fin.ext (by omega))
      rcases lt_or_gt_of_ne ne' with c | c
      · have : ((e t).2.val : ℤ) - (e s).2.val ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ ((e t).2.val : ℤ) - (e s).2.val := by omega
        nlinarith
    have hi' : (e s).1 = (e t).1 := by
      rw [hj, sub_self, mul_zero] at hst'
      have := (mul_eq_zero.1 hst').resolve_left hu'.ne'
      exact Fin.ext (by omega)
    exact e.injective (Prod.ext hi' hj)
  · rw [hi τ, ← kb.univ_map_eq u (fun i => (u : ℂ) * (((i : ℕ) : ℂ) - ((m : ℂ) - 1) / 2)) fun i => rfl,
      ← kb.univ_map_eq u' (fun i => (u' : ℂ) * (((i : ℕ) : ℂ) - ((m' : ℂ) - 1) / 2)) fun i => rfl, sumM_map_univ]
    refine Multiset.map_congr rfl fun t _ => ?_
    have c1 : ((m : ℂ) - 1) / 2 = k := by rw [hk]; push_cast; ring
    have c2 : ((m' : ℂ) - 1) / 2 = k' := by rw [hk']; push_cast; ring
    simp only [x, e, c1, c2]
    push_cast
    ring

end mh2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mh2

theorem placeNorm_cast_ne_zero₂ {K : Fld} [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : (GaloisComparison.qq K P : ℂ) ≠ 0 := by
  have : 1 < GaloisComparison.qq K P := (WeilDeligneTheory.weil.phi (pt K P hP)).2.2.1
  exact_mod_cast (by omega)

theorem hp_map {K : Fld} [NumberField K] {n : ℕ} (π π' : Cusp K (Fin n)) (σ : ℂ ≃+* ℂ) (h e : ℤ) (P : Ideal Zb)
    (hP : P.IsMaximal) (H : hp π' h P hP = (hp π h P hP).map σ.toRingHom) :
    hp π' e P hP = (hp π e P hP).map σ.toRingHom := by
  have q0 := placeNorm_cast_ne_zero₂ (K := K) P hP
  have key : ∀ (S : Multiset ℂ) (c : ℂ), ((S.map fun α => X - C (c * α)).prod).map σ.toRingHom =
      ((S.map σ).map fun α => X - C (σ c * α)).prod := by
    intro S c
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun α _ => ?_)
    simp
  have hs : ∀ z : ℤ, σ ((GaloisComparison.qq K P : ℂ) ^ z) = (GaloisComparison.qq K P : ℂ) ^ z := fun z => by
    rw [map_zpow₀, map_natCast]
  have form : ∀ (S : Multiset ℂ) (c : ℂ), (S.map fun α => X - C (c * α)) = (S.map (c * ·)).map fun a => X - C a := by
    intro S c; rw [Multiset.map_map]; rfl
  simp only [hp] at H ⊢
  rw [key, hs] at H ⊢
  have R := congrArg Polynomial.roots H
  rw [form, form, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at R
  rw [Multiset.map_injective (mul_right_injective₀ (zpow_ne_zero h q0)) R]

theorem isAttachedIntegerExponent_trans_of_map {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ} {π π₂ : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ}
    (σ : ℂ ≃+* ℂ) {e : ℤ} {R : Rep n (Ol l)} (ha : IsAttachedIntegerExponent π ι e R)
    (h : ∀ P hP, Sph π P → Sph π₂ P ∧ hp π₂ e P hP = (hp π e P hP).map σ.toRingHom) :
    IsAttachedIntegerExponent π₂ (ι.trans σ) e R := by
  obtain ⟨hr, B, hB⟩ := ha
  refine ⟨hr, B, fun P hP off => ?_⟩
  obtain ⟨s, u, f⟩ := hB P hP off
  obtain ⟨s2, e2⟩ := h P hP s
  refine ⟨s2, u, fun φ hφ => ?_⟩
  rw [e2, ← f φ hφ, Polynomial.map_map]
  rfl

theorem isSupercuspidalAt_of_depthZeroType₂ {K : Fld} [NumberField K] {n : ℕ} (hLo : PolarisedDeformation.K.Lo) {π : Cusp K (Fin n)} {P : Ideal Zb} (hn : 0 < n)
    (fd : Fd K) (hu : π.Unitary) {e : ℕ} {ϑ : G → ℂˣ} (h : IsDepthZeroSupercuspidalType π P e ϑ) : IsSupercuspidalAt₂ π P :=
  (hLo n K π P hn fd hu).2.2.2.2.2.2.2.2.1 e ϑ h

theorem coprime_of_isDepthZeroSupercuspidalType {K K' : Fld} [NumberField K] [NumberField K'] {m m' e e' : ℕ} {P : Ideal Zb} {π : Cusp K (Fin m)}
    {π' : Cusp K' (Fin m')} {ϑ ϑ' : G → ℂˣ} (hne : m ≠ m') (ep : e.Prime) (ep' : e'.Prime)
    (hq : GaloisComparison.qq K P = GaloisComparison.qq K' P) (h : IsDepthZeroSupercuspidalType π P e ϑ) (h' : IsDepthZeroSupercuspidalType π' P e' ϑ') : e.Coprime e' :=
  (Nat.coprime_primes ep ep').2 fun z => hne (by subst z; rw [← h.2.2.1, ← h'.2.2.1, hq])

theorem conjugateAction_of_clozel (hGAL : GaloisRepresentationAtSplitPlace) (hCLZ : ClozelAlgebraicConjugates) (hAt : K.At) (hLo : K.Lo) (hLg : K.WeakTensorLocalConsequences) : M.TensorPropertyAutInvariant := by
  intro m m' u u' K _ π' P hm hm' hne rg' ap' spl ty' hu hmu
  obtain ⟨e', ϑ', e'p, -, -, ity'⟩ := ty'
  have sc' : IsSupercuspidalAt₂ π' P := isSupercuspidalAt_of_depthZeroType₂ hLo hm'.pos rg'.fd rg'.conjSelfDual₂.1 ity'
  obtain ⟨M, hMf, hM⟩ := (hCLZ m' K π' P rg' spl sc').2
  refine ⟨M, hMf, fun x y σ hσ rgx rgy apx apy tyx act ptx => ?_⟩
  obtain ⟨e, ϑ, ep, -, -, ityx⟩ := tyx
  obtain ⟨hP, -⟩ := id sc'
  obtain ⟨l, hl, hlP, -, hsplit⟩ := ex_l2 K P P hP hP
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have ell : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Spl K Q := fun Q hQ h g hg => hsplit Q hQ h hg.1
  have borelChartComplex : IsSupercuspidalAt₂ x P := isSupercuspidalAt_of_depthZeroType₂ hLo hm.pos rgx.fd rgx.conjSelfDual₂.1 ityx
  obtain ⟨r, hra, -, -⟩ := hGAL l m K ι x P rgx (.inr ell) spl borelChartComplex hlP
  obtain ⟨r', hra', -, -⟩ := hGAL l m' K ι π' P rg' (.inr ell) spl sc' hlP
  obtain ⟨A, ⟨csdA, wtA, infA⟩, sphA⟩ := ptx
  have attA := ((hAt l m K ι x (hf m) r hm.pos rgx.conjSelfDual₂.1 hra).2.1 m' π' (hf m') r' A hm'.pos hra').1 wtA
  have cop := coprime_of_isDepthZeroSupercuspidalType hne ep e'p rfl ityx ity'
  have cmm : m.Coprime m' := (Nat.coprime_primes hm hm').2 hne
  have tyA := (hLg m m' K x π' A P rgx.fd rgx.conjSelfDual₂.1 rg'.conjSelfDual₂.1 csdA.1 wtA).2.2.2 e ϑ e' ϑ' cop cmm ityx ity'
  have scA : IsSupercuspidalAt₂ A P := isSupercuspidalAt_of_depthZeroType₂ hLo (Nat.mul_pos hm.pos hm'.pos) rgx.fd csdA.1 tyA
  have rgA : Rg A :=
    { odd := rgx.odd.mul rg'.odd
      one := by have := rgx.one; have := rg'.one; nlinarith
      fd := rgx.fd
      conjSelfDual₂ := csdA
      ra := regularAlgebraic_of_sumM_apM rgx.odd rg'.odd hu hmu A fun τ => by rw [infA, apx, ap']
      gd := fun Q hQ => by
        rcases rgx.gd Q hQ with h | h
        · exact .inl h
        rcases rg'.gd Q hQ with h' | h'
        · exact .inl h'
        exact .inr (sphA Q h h') }
  obtain ⟨A', csdA', actA, infA'⟩ := (hCLZ (m * m') K A P rgA spl scA).1 σ
  have atty : IsAttachedIntegerExponent y (ι.trans σ) (hf m) r := isAttachedIntegerExponent_trans_of_map σ hra fun Q hQ s => ⟨(act Q hQ).1.1 s, (act Q hQ).2 s⟩
  have att' : IsAttachedIntegerExponent π' (ι.trans σ) (hf m') r' := isAttachedIntegerExponent_trans_of_map σ hra' fun Q hQ s => ⟨s, by
    ext i
    rw [Polynomial.coeff_map]
    exact (hσ _ (hM Q hQ s i)).symm⟩
  have attA' : IsAttachedIntegerExponent A' (ι.trans σ) (hf m + hf m') (tn r r') := isAttachedIntegerExponent_trans_of_map σ attA fun Q hQ s =>
    ⟨(actA Q hQ).1.1 s, hp_map A A' σ (hf (m * m')) _ Q hQ ((actA Q hQ).2 s)⟩
  have wt' := ((hAt l m K (ι.trans σ) y (hf m) r hm.pos rgy.conjSelfDual₂.1 atty).2.1 m' π' (hf m') r' A' hm'.pos att').2 attA'
  refine ⟨A', ⟨csdA', wt', fun φ => ?_⟩, fun Q sy s' => ?_⟩
  · rw [infA', infA, apx, ap', apy, ap']
  · obtain ⟨hQ, -⟩ := id sy
    exact (actA Q hQ).1.1 (sphA Q ((act Q hQ).1.2 sy) s')

end mh2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mh2

theorem pbc (hAt : K.At) (hBcEx : K.BaseChangeExistsAlongTower) (hUp : K.Up) (hLg : K.WeakTensorLocalConsequences) : M.Pbc := by
  intro l m m' _ K K' _ _ ι π π' π₁ π₁' e e' r r' fd tw hu hu' hu₁ hu₁' bc bc' ha ha' hirr
  obtain ⟨hKK, hm, -⟩ := id bc
  obtain ⟨-, hm', -⟩ := id bc'
  have ha₁ : IsAttachedIntegerExponent π₁ ι e r := ((hAt l m K ι π e r hm hu ha).1 K' π₁ hKK).1 bc
  have ha₁' : IsAttachedIntegerExponent π₁' ι e' r' := ((hAt l m' K ι π' e' r' hm' hu' ha').1 K' π₁' hKK).1 bc'
  have Uπ := hUp m K K' π π₁ fd tw hu hu₁ bc
  have Uπ' := hUp m' K K' π' π₁' fd tw hu' hu₁' bc'
  have first : ∀ A, PTa π π' A → ∃ A₁, PTa π₁ π₁' A₁ ∧ IsWeakBaseChangeOf A A₁ := by
    rintro A ⟨csdA, wtA, infA⟩
    have attA := ((hAt l m K ι π e r hm hu ha).2.1 m' π' e' r' A hm' ha').1 wtA
    obtain ⟨A₁, hA₁u, bcA⟩ := hBcEx l (m * m') K K' ι A (e + e') (tn r r') (Nat.mul_pos hm hm') tw csdA.1 attA hirr
    have attA₁ := ((hAt l (m * m') K ι A (e + e') (tn r r') (Nat.mul_pos hm hm') csdA.1 attA).1 K' A₁ hKK).1 bcA
    have wt₁ := ((hAt l m K' ι π₁ e r hm hu₁ ha₁).2.1 m' π₁' e' r' A₁ hm' ha₁').2 attA₁
    have U := hUp (m * m') K K' A A₁ fd tw csdA.1 hA₁u bcA
    refine ⟨A₁, ⟨U.2.1 csdA, wt₁, fun φ => ?_⟩, bcA⟩
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC K' Φ = φ := RingHom.ext hΦ
    rw [← e1, U.2.2.1 Φ, infA, Uπ.2.2.1 Φ, Uπ'.2.2.1 Φ]
  refine ⟨first, fun ⟨A, pta, sph⟩ hcond => ?_⟩
  obtain ⟨A₁, pta₁, bcA⟩ := first A pta
  refine ⟨A₁, pta₁, fun P s₁ s₁' => ?_⟩
  rcases hcond P s₁ s₁' with ⟨s, s'⟩ | t | t
  · exact ((hUp (m * m') K K' A A₁ fd tw pta.1.1 pta₁.1.1 bcA).2.2.2.2.2.2 P).2.1 (sph P s s')
  · exact (hLg m m' K' π₁ π₁' A₁ P Uπ.1 hu₁ hu₁' pta₁.1.1 pta₁.2.1).1 s₁ s₁' (.inl t)
  · exact (hLg m m' K' π₁ π₁' A₁ P Uπ.1 hu₁ hu₁' pta₁.1.1 pta₁.2.1).1 s₁ s₁' (.inr t)

theorem inertialType_congr_rel {l n : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)}
    {X Y : Multiset (G → ℂ)} (h : InT ι K P R X) (hr : Multiset.Rel (fun a b : G → ℂ => ∀ g ∈ Ine P ⊓ Gal K, a g = b g) X Y) :
    InT ι K P R Y := by
  obtain ⟨χ, Y0, hχ, hd⟩ := h
  rw [← hχ] at hr
  obtain ⟨χ', e1, e2⟩ := mh1.rel_fin _ χ _ hr
  refine ⟨χ', Y0, e1, fun g hg => ?_⟩
  rw [hd g hg]
  congr 1
  funext j
  exact e2 j g hg

theorem polE_of_pol_of_odd {l a : ℕ} [Fact l.Prime] {F L : Fld} {r : Rep a (Ql l)} (ho : Odd a) (p : Pol F L (eps l) r) :
    IsPolarisedOnTraces₂ (2 * ((a - 1) / 2)) F L (eps l) r := by
  obtain ⟨k, rfl⟩ := ho
  have : 2 * ((2 * k + 1 - 1) / 2) = 2 * k + 1 - 1 := by omega
  intro s hs hn g hg
  rw [this]
  exact p s hs hn g hg

theorem desc {l m m' e : ℕ} [Fact l.Prime] (hAt : K.At) (hUp : K.Up) (hLg : K.WeakTensorLocalConsequences) (hDe : K.DescentAlongOneStep) (hBaseChangeSupercuspidalSplit : K.BaseChangeSupercuspidalSplit)
    {K K' : Fld} [NumberField K] [NumberField K'] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin m)} {π' : Cusp K (Fin m')}
    {r : Rep m (Ol l)} {r' : Rep m' (Ol l)} {A₁ : Cusp K' (Fin (m * m'))} {P₀ : Ideal Zb}
    (he : hf m + hf m' = (e : ℤ)) (fd : Fd K) (hm : 0 < m) (hm' : 0 < m') (hu : π.Unitary) (hu' : π'.Unitary)
    (ha : IsAttachedIntegerExponent π ι (hf m) r) (ha' : IsAttachedIntegerExponent π' ι (hf m') r') (rg₁ : Rg A₁) (ha₁ : IsAttachedIntegerExponent A₁ ι (e : ℤ) (tn r r'))
    (rep : IsRep (Gal K) (tn r r')) (pol : IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen (tn r r')))
    (irr : Irr (loc K P₀) (gen (tn r r'))) (hloc : loc K P₀ ≤ Gal K') (spl : Spl K P₀) (sc : IsSupercuspidalAt₂ π P₀)
    (sc' : IsSupercuspidalAt₂ π' P₀) (sc₁ : IsSupercuspidalAt₂ A₁ P₀) (nl : (l : Zb) ∉ P₀) (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P)
    (gd : ∀ P : Ideal Zb, P.IsMaximal → ¬ Spl K P → Sph π P ∧ Sph π' P ∧ Sph A₁ P)
    {K₂ : Fld} (hT : FieldTower₃ K₂ K') : ∀ _ : NumberField K₂, FieldTower₃ K K₂ →
      ∃ A : Cusp K₂ (Fin (m * m')), Rg A ∧ IsAttachedIntegerExponent A ι (e : ℤ) (tn r r') := by
  induction hT using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ => ⟨A₁, rg₁, ha₁⟩
  | head hs hrest ih =>
    rename_i K₂ K₃
    intro _ tw₂
    obtain ⟨d, s⟩ := hs
    have : NumberField K₃ := PolarisedDeformation.hu.nf s.2.1
    have tw₃ : FieldTower₃ K K₃ := tw₂.tail ⟨d, s⟩
    obtain ⟨A₃, rg₃, ha₃⟩ := ih inferInstance tw₃
    have fd₂ : Fd K₂ := s.1
    have fd₃ : Fd K₃ := s.2.1
    have hloc₃ : loc K P₀ ≤ Gal K₃ := hloc.trans (Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ hrest))
    obtain ⟨π₃, hu₃, bc₃⟩ := hBaseChangeSupercuspidalSplit m K K₃ π P₀ hm fd tw₃ hu sc hloc₃
    obtain ⟨π₃', hu₃', bc₃'⟩ := hBaseChangeSupercuspidalSplit m' K K₃ π' P₀ hm' fd tw₃ hu' sc' hloc₃
    have ha₃π : IsAttachedIntegerExponent π₃ ι (hf m) r := ((hAt l m K ι π _ r hm hu ha).1 K₃ π₃ (PolarisedDeformation.hu.le_of_fieldTower₂ tw₃)).1 bc₃
    have ha₃π' : IsAttachedIntegerExponent π₃' ι (hf m') r' := ((hAt l m' K ι π' _ r' hm' hu' ha').1 K₃ π₃' (PolarisedDeformation.hu.le_of_fieldTower₂ tw₃)).1 bc₃'
    have wt₃ : IsWeakTensorProduct₃ π₃ π₃' A₃ := ((hAt l m K₃ ι π₃ _ r hm hu₃ ha₃π).2.1 m' π₃' _ r' A₃ hm' ha₃π').2 (he ▸ ha₃)
    have bcA : IsWeakBaseChangeOf A₃ A₁ :=
      ((hAt l (m * m') K₃ ι A₃ _ (tn r r') (Nat.mul_pos hm hm') rg₃.conjSelfDual₂.1 ha₃).1 K' A₁ (PolarisedDeformation.hu.le_of_fieldTower₂ hrest)).2 ha₁
    have U₃ := hUp m K K₃ π π₃ fd tw₃ hu hu₃ bc₃
    have U₃' := hUp m' K K₃ π' π₃' fd tw₃ hu' hu₃' bc₃'
    have gd₃ : ∀ P : Ideal Zb, P.IsMaximal → Spl K₂ P ∨ Sph A₃ P := fun P hP => by
      by_cases h : Spl K₂ P
      · exact .inl h
      have nK : ¬ Spl K P := fun z => h (ke.spl_of_tower tw₂ fd₂ z)
      obtain ⟨s1, s2, s3⟩ := gd P hP nK
      exact .inr ((hLg m m' K₃ π₃ π₃' A₃ P fd₃ hu₃ hu₃' rg₃.conjSelfDual₂.1 wt₃).2.2.1 K' A₁ hrest rg₁.conjSelfDual₂.1 bcA
        ((U₃.2.2.2.2.2.2 P).2.1 s1) ((U₃'.2.2.2.2.2.2 P).2.1 s2) s3)
    have sc₃ : IsSupercuspidalAt₂ A₃ P₀ :=
      ((hUp (m * m') K₃ K' A₃ A₁ fd₃ hrest rg₃.conjSelfDual₂.1 rg₁.conjSelfDual₂.1 bcA).2.2.2.2.2.2 P₀).2.2.2.2.2.1 sc₁
    obtain ⟨A₂, rg₂, -, ha₂⟩ := hDe l (m * m') d e K₂ K₃ ι A₃ (tn r r') P₀ s rg₃
      (.inr fun P hP hl => ke.spl_of_tower tw₂ fd₂ (ell P hP hl)) (PolarisedDeformation.hu.isRep_mono (Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ tw₂)) rep)
      (PolarisedDeformation.hu.isPolarisedOnTraces_mono fd fd₂ (PolarisedDeformation.hu.le_of_fieldTower₂ tw₂) pol) (PolarisedDeformation.hu.irr_mono hloc₃ irr) ha₃ (ke.spl_of_tower tw₂ fd₂ spl) sc₃ nl gd₃
    exact ⟨A₂, rg₂, ha₂⟩

end mh2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mh2

theorem tensor_lifting_descent (hGAL : GaloisRepresentationAtSplitPlace) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hLg : K.WeakTensorLocalConsequences) (hDe : K.DescentAlongOneStep) (hBaseChangeSupercuspidalSplit : K.BaseChangeSupercuspidalSplit)
    (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll) : M.Pde := by
  intro m m' u u' K K' _ _ π π' π₁ π₁' P hm hm' hne tw rg rg' ap ap' hu hmu hu₁ hu₁' bc bc' far hP
  have fd := rg.fd
  obtain ⟨hKK, -, -⟩ := id bc
  have Uπ := hUp m K K' π π₁ fd tw rg.conjSelfDual₂.1 hu₁ bc
  have Uπ' := hUp m' K K' π' π₁' fd tw rg'.conjSelfDual₂.1 hu₁' bc'
  have fd' : Fd K' := Uπ.1
  choose e ϑ hep _ _ ity using fun i => (hP i).2.2.1
  choose e' ϑ' hep' _ _ ity' using fun i => (hP i).2.2.2
  have sc : ∀ i, IsSupercuspidalAt₂ π (P i) := fun i => isSupercuspidalAt_of_depthZeroType₂ hLo hm.pos fd rg.conjSelfDual₂.1 (ity i)
  have sc' : ∀ i, IsSupercuspidalAt₂ π' (P i) := fun i => isSupercuspidalAt_of_depthZeroType₂ hLo hm'.pos fd rg'.conjSelfDual₂.1 (ity' i)
  have hmax : ∀ i, (P i).IsMaximal := fun i => by obtain ⟨h, -⟩ := sc i; exact h
  obtain ⟨l, hl, nl0, nl1, hsplit⟩ := ex_l2 K (P 0) (P 1) (hmax 0) (hmax 1)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have ell : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Spl K Q := fun Q hQ h g hg => hsplit Q hQ h hg.1
  obtain ⟨r, ha, ss, cmp⟩ := hGAL l m K ι π (P 0) rg (.inr ell) (hP 0).1 (sc 0) nl0
  obtain ⟨r', ha', ss', cmp'⟩ := hGAL l m' K ι π' (P 0) rg' (.inr ell) (hP 0).1 (sc' 0) nl0
  set E := (m - 1) / 2 + (m' - 1) / 2 with hE
  have he : hf m + hf m' = (E : ℤ) := by simp [hf, E]
  have pol : IsPolarisedOnTraces₂ (2 * E) (kp K) K (eps l) (gen (tn r r')) := by
    have := mt1.polarisation_tensor₂ (polE_of_pol_of_odd rg.odd cmp.1) (polE_of_pol_of_odd rg'.odd cmp'.1)
    rwa [show 2 * E = 2 * ((m - 1) / 2) + 2 * ((m' - 1) / 2) by omega]
  have rep : IsRep (Gal K) (tn r r') := kf.isRep_tensorRep_of_isRep ha.1 ha'.1
  have gt := hGt l m K ι π r (P 0) (P 1) rg ha (hP 1).1 (sc 1) nl1 far ss (hmax 0) nl0
  have gt' := hGt l m' K ι π' r' (P 0) (P 1) rg' ha' (hP 1).1 (sc' 1) nl1 far ss' (hmax 0) nl0
  have cmm : m.Coprime m' := (Nat.coprime_primes hm hm').2 hne
  have inTt : InT ι K (P 0) (tn r r') (charPowerOrbit (m * m') (GaloisComparison.qq K (P 0)) (ϑ 0 * ϑ' 0)) :=
    inertialType_congr_rel (mt1.inertialType_tensor (gt.1 _ (ity 0).2.2.2).1 (gt'.1 _ (ity' 0).2.2.2).1)
      (mt1.orb_rel (ity 0).1.2.2.1 (ity' 0).1.2.2.1 (ity 0).2.2.1 (ity' 0).2.2.1 cmm hm.pos hm'.pos)
  have core : ∀ A₁, PTa π₁ π₁' A₁ → (∀ P', Sph π P' → Sph π' P' → ¬ Spl K P' → Sph A₁ P') →
      ∃ A, PTa π π' A ∧ IsWeakBaseChangeOf A A₁ := by
    rintro A₁ ⟨csd₁, wt₁, inf₁⟩ hsph
    have ty₁ : ∀ i, IsDepthZeroSupercuspidalType π₁ (P i) (e i) (ϑ i) := fun i => by
      have le := (hP i).2.1
      refine ((Uπ.2.2.2.2.2.2 (P i)).2.2.2.2.2.2.2.1 _ _ (ity i)).1 ?_ ?_
      · unfold Tm; rw [mh1.inertia_inf_gal_eq_of_decomposition_le hKK le]; exact (ity i).1
      · rw [mh1.residueCard_eq_of_split₂ hKK (hmax i) le]; exact (ity i).2.2.1
    have ty₁' : ∀ i, IsDepthZeroSupercuspidalType π₁' (P i) (e' i) (ϑ' i) := fun i => by
      have le := (hP i).2.1
      refine ((Uπ'.2.2.2.2.2.2 (P i)).2.2.2.2.2.2.2.1 _ _ (ity' i)).1 ?_ ?_
      · unfold Tm; rw [mh1.inertia_inf_gal_eq_of_decomposition_le hKK le]; exact (ity' i).1
      · rw [mh1.residueCard_eq_of_split₂ hKK (hmax i) le]; exact (ity' i).2.2.1
    have tyA := (hLg m m' K' π₁ π₁' A₁ (P 0) fd' hu₁ hu₁' csd₁.1 wt₁).2.2.2 (e 0) (ϑ 0) (e' 0) (ϑ' 0)
      (coprime_of_isDepthZeroSupercuspidalType hne (hep 0) (hep' 0) rfl (ity 0) (ity' 0)) cmm (ty₁ 0) (ty₁' 0)
    have sc₁ : IsSupercuspidalAt₂ A₁ (P 0) := isSupercuspidalAt_of_depthZeroType₂ hLo (Nat.mul_pos hm.pos hm'.pos) fd' csd₁.1 tyA
    have le0 := (hP 0).2.1
    have qe0 := mh1.residueCard_eq_of_split₂ hKK (hmax 0) le0
    have irr : Irr (loc K (P 0)) (gen (tn r r')) := by
      refine (hTy l (m * m') (e 0 * e' 0) K ι (tn r r') (P 0) (ϑ 0 * ϑ' 0) inferInstance (hmax 0)
        (PolarisedDeformation.hu.isRep_mono inf_le_right rep) ?_ ?_ ?_ inTt).1
      · have t := tyA.1; unfold Tm at t ⊢; rw [mh1.inertia_inf_gal_eq_of_decomposition_le hKK le0] at t; exact t
      · rw [← qe0]; exact tyA.2.1
      · rw [← qe0]; exact tyA.2.2.1
    have at₁ : IsAttachedIntegerExponent π₁ ι (hf m) r := ((hAt l m K ι π _ r hm.pos rg.conjSelfDual₂.1 ha).1 K' π₁ hKK).1 bc
    have at₁' : IsAttachedIntegerExponent π₁' ι (hf m') r' := ((hAt l m' K ι π' _ r' hm'.pos rg'.conjSelfDual₂.1 ha').1 K' π₁' hKK).1 bc'
    have attA₁ : IsAttachedIntegerExponent A₁ ι (E : ℤ) (tn r r') :=
      he ▸ ((hAt l m K' ι π₁ _ r hm.pos hu₁ at₁).2.1 m' π₁' _ r' A₁ hm'.pos at₁').1 wt₁
    have rg₁ : Rg A₁ :=
      { odd := rg.odd.mul rg'.odd
        one := by have := rg.one; have := rg'.one; nlinarith
        fd := fd'
        conjSelfDual₂ := csd₁
        ra := regularAlgebraic_of_sumM_apM rg.odd rg'.odd hu hmu A₁ fun τ => by
          rw [inf₁, (Uπ.2.2.2.2.2.1 u).1 ap τ, (Uπ'.2.2.2.2.2.1 u').1 ap' τ]
        gd := fun Q hQ => by
          by_cases h : Spl K' Q
          · exact .inl h
          have nK : ¬ Spl K Q := fun z => h (ke.spl_of_tower tw fd' z)
          exact .inr (hsph Q ((rg.gd Q hQ).resolve_left nK) ((rg'.gd Q hQ).resolve_left nK) nK) }
    have gd : ∀ Q : Ideal Zb, Q.IsMaximal → ¬ Spl K Q → Sph π Q ∧ Sph π' Q ∧ Sph A₁ Q := fun Q hQ nK =>
      ⟨(rg.gd Q hQ).resolve_left nK, (rg'.gd Q hQ).resolve_left nK,
        hsph Q ((rg.gd Q hQ).resolve_left nK) ((rg'.gd Q hQ).resolve_left nK) nK⟩
    obtain ⟨A, rgA, attA⟩ := desc hAt hUp hLg hDe hBaseChangeSupercuspidalSplit he fd hm.pos hm'.pos rg.conjSelfDual₂.1 rg'.conjSelfDual₂.1 ha ha' rg₁ attA₁
      rep pol irr le0 (hP 0).1 (sc 0) (sc' 0) sc₁ nl0 ell gd tw inferInstance .refl
    have bcA : IsWeakBaseChangeOf A A₁ :=
      ((hAt l (m * m') K ι A _ (tn r r') (Nat.mul_pos hm.pos hm'.pos) rgA.conjSelfDual₂.1 attA).1 K' A₁ hKK).2 attA₁
    have wtA : IsWeakTensorProduct₃ π π' A := ((hAt l m K ι π _ r hm.pos rg.conjSelfDual₂.1 ha).2.1 m' π' _ r' A hm'.pos ha').2 (he ▸ attA)
    have UA := hUp (m * m') K K' A A₁ fd tw rgA.conjSelfDual₂.1 csd₁.1 bcA
    refine ⟨A, ⟨rgA.conjSelfDual₂, wtA, fun φ => ?_⟩, bcA⟩
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC K Φ = φ := RingHom.ext hΦ
    rw [← e1, ← UA.2.2.1 Φ, inf₁, Uπ.2.2.1 Φ, Uπ'.2.2.1 Φ]
  refine ⟨core, fun ⟨A₁, pta₁, sph₁⟩ => ?_⟩
  have sup : ∀ Q, Sph π Q → Sph π' Q → Sph A₁ Q := fun Q s s' =>
    sph₁ Q ((Uπ.2.2.2.2.2.2 Q).2.1 s) ((Uπ'.2.2.2.2.2.2 Q).2.1 s')
  obtain ⟨A, pta, bcA⟩ := core A₁ pta₁ fun Q s s' _ => sup Q s s'
  exact ⟨A, pta, fun Q s s' => (hLg m m' K π π' A Q fd rg.conjSelfDual₂.1 rg'.conjSelfDual₂.1 pta.1.1 pta.2.1).2.2.1 K' A₁ tw
    pta₁.1.1 bcA s s' (sup Q s s')⟩

end mh2
end PolarisedDeformation
end
end
