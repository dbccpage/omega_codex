import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalValue
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalPullback
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.MahlerDivisibility
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalOverconvergence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalVectorExistence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.IntegersPoint
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.IndicatorFunction
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.IndicatorValue
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

variable (S) in
def ValAt (𝔉 : Vec.Frame N F) (W : Vec.Pt K → ℤ → ℂ_[p]ˣ) (ε : ℕ → (NormalClosureIntegers K)ˣ) (j : ℕ) (c : (Z2 p)ˣ) : Prop :=
    ∀ A : ((Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) → Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K), IsVecA F S 𝔉 j A →
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 →
      ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ),
        (∀ σ, (N : ℤ) + D σ ≤ integerWeights y.1.χ σ) → ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K,
        algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∃ V : C.Rec.M p (Vec.Two N F),
          (∀ α β, V (pp F α β) = algebraMap (NormalClosureIntegers K) ℂ_[p] (ε j) * W y.1 (deg m D) * TensorOperatorValue F true (stdFn 𝔉 j a b m D) y.1 α β) ∧
          ∀ a', E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (A (gOf 𝔉 j Ω) a') y.2 = Vec.inc c.1 * 𝔈.pull (𝔉.change (-j)) V a'

def eqUnit (ε : ℕ → (NormalClosureIntegers K)ˣ) (j : ℕ) (c : (Z2 p)ˣ) : (NormalClosureIntegers K)ˣ :=
  (Units.map (algebraMap (Z2 p) (NormalClosureIntegers K)).toMonoidHom c * ε j)⁻¹



theorem val_polePairVec_monomial (hS : S.IsUniv) (𝔉 : Vec.Frame N F) {W : Vec.Pt K → ℤ → ℂ_[p]ˣ} {ε : ℕ → (NormalClosureIntegers K)ˣ} :
    ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c → ∃ r : ℕ,
    (∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
      (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∀ α β,
        (polePairVec F S 𝔉 j Ω α β).Over r r) ∧
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 →
      ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ),
        (∀ σ, (N : ℤ) + D σ ≤ integerWeights y.1.χ σ) → ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K,
        algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∀ α β,
        E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β) y.2 =
          W y.1 (deg m D) * TensorOperatorValue F true (stdFn 𝔉 j a b m D) y.1 α β := by
  filter_upwards [exists_isVecA F hS 𝔉, small F 𝔉] with j hX hsm c hc
  have hB : ∀ r : ℕ, (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K)).Over r r := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Vec.CoefficientExtension₂.over_smul _ (by simpa using Bdry.over_algebraMap (R := Iwasawa (NormalClosureIntegers K) G) (I := E.I (NormalClosureIntegers K)) (T := E.T (NormalClosureIntegers K)) (c := r) (m := r) 1)
  obtain ⟨c1, m1, ho⟩ := over_one F hX
  have hΓ0 := 𝔉.isUnit_change (-(j : ℤ))
  have hΓ : IsUnit (𝔉.change (-(j : ℤ)))⁻¹ := Matrix.isUnit_nonsing_inv_iff.2 hΓ0
  obtain ⟨⟨r, hr⟩, hpv⟩ := pull F (E := E) hΓ c1 m1
  refine ⟨r, fun a ha b hb m D Ω hΩ α β => hr _ (ho _ (hsm a ha b hb m D Ω hΩ)).1 (ho _ (hsm a ha b hb m D Ω hΩ)).2 _, ?_⟩
  filter_upwards [hc _ hX, S.of_near hpv, S.of_near (E.eventually_conv (C := ℂ_[p]) (isPoint_algebraMap_integers (K := K)) r)] with y hy hpv' hconv hη
  intro a ha b hb m D hpos Ω hΩ α β
  obtain ⟨V, hVpp, hVval⟩ := hy hη a ha b hb m D hpos Ω hΩ
  have hg := ho _ (hsm a ha b hb m D Ω hΩ)
  obtain ⟨v, hv, hvp⟩ := hpv' _ hg.1 hg.2
  have hpp : E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (polePairVec F S 𝔉 j Ω α β) y.2 = Vec.inc c.1 * V (pp F α β) := by
    have ev : v = Vec.inc c.1 • 𝔈.pull (𝔉.change (-(j : ℤ))) V := by
      ext a'
      rw [hv a', hVval a']
      rfl
    have h1 : 𝔉.change (-(j : ℤ)) * (𝔉.change (-(j : ℤ)))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hΓ0)
    have h2 : 𝔈.pull (𝔉.change (-(j : ℤ)))⁻¹ (𝔈.pull (𝔉.change (-(j : ℤ))) V) = V := by
      rw [← ContinuousLinearMap.mul_apply, ← 𝔈.pull_mul hΓ0 hΓ, h1, 𝔈.pull_one]
      rfl
    show E.val _ (familyPullback _ _ _) _ = _
    rw [hvp, ev, map_smul, h2]
    rfl
  have hX' : (polePairVec F S 𝔉 j Ω α β).Over r r := hr _ hg.1 hg.2 _
  have hm : E.val (algebraMap (NormalClosureIntegers K) ℂ_[p])
      (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β) y.2 =
      E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K)) y.2 *
        E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (polePairVec F S 𝔉 j Ω α β) y.2 := hconv.val_mul (hB r) hX'
  have hk (z : NormalClosureIntegers K) : E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) z) y.2 = algebraMap (NormalClosureIntegers K) ℂ_[p] z := by
    rw [IsScalarTower.algebraMap_apply (NormalClosureIntegers K) (Iwasawa (NormalClosureIntegers K) G) (E.𝔸 (NormalClosureIntegers K))]
    exact (hconv.val_algebraMap _).trans (ev_algebraMap _ _ _)
  rw [hm, hk, hpp, hVpp]
  have he : algebraMap (NormalClosureIntegers K) ℂ_[p] (eqUnit ε j c : NormalClosureIntegers K) * (Vec.inc c.1 * algebraMap (NormalClosureIntegers K) ℂ_[p] (ε j : NormalClosureIntegers K)) = 1 := by
    rw [show Vec.inc c.1 = algebraMap (NormalClosureIntegers K) ℂ_[p] (algebraMap (Z2 p) (NormalClosureIntegers K) c.1) from rfl, ← map_mul, ← map_mul]
    rw [show (eqUnit ε j c : NormalClosureIntegers K) * (algebraMap (Z2 p) (NormalClosureIntegers K) c.1 * (ε j : NormalClosureIntegers K)) = 1 by
      simpa [eqUnit] using Units.inv_mul (Units.map (algebraMap (Z2 p) (NormalClosureIntegers K)).toMonoidHom c * ε j), map_one]
  linear_combination (W y.1 (deg m D) * TensorOperatorValue F true (stdFn 𝔉 j a b m D) y.1 α β : ℂ_[p]) * he

theorem ident (hS : S.IsUniv) {x y : E.𝔸 (NormalClosureIntegers K)} (hx : x.IsOver) (hy : y.IsOver)
    (h : ∀ᶠ z in S.far 𝔈 ℂ_[p], z.1.η = 1 → (∀ σ, (N : ℤ) ≤ integerWeights z.1.χ σ) →
      E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) x z.2 = E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) y z.2) : x = y := by
  obtain ⟨δ, hδ⟩ := hS.exists_character_weights_eq (fun _ => (N : ℤ))
  obtain ⟨z, l⟩ := hS.exists_tendsto 𝔈
  have inj : Function.Injective (algebraMap (NormalClosureIntegers K) ℂ_[p]) := fun a b e =>
    Subtype.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective e)
  obtain ⟨c, m, ox⟩ := hx
  obtain ⟨c', m', oy⟩ := hy
  have ox' := ox.mono (le_max_left c c') le_rfl
  have oy' := oy.mono (le_max_right c c') le_rfl
  have e : ∀ᶠ w in S.far 𝔈 ℂ_[p], w.1.η = 1 → (∀ σ, (N : ℤ) ≤ integerWeights w.1.χ σ) →
      E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (x - y) w.2 = 0 := by
    filter_upwards [h, S.of_near (E.eventually_conv (C := ℂ_[p]) (isPoint_algebraMap_integers (K := K)) (max c c'))] with w hw o hη hN
    have hs : E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (x - y) w.2 =
        E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) x w.2 - E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) y w.2 := o.val_sub ox' oy'
    rw [hs, hw hη hN, sub_self]
  refine sub_eq_zero.1 (E.eq_zero (isPoint_algebraMap_integers (K := K)) z inj (Bdry.IsOver.sub ⟨c, m, ox⟩ ⟨c', m', oy⟩) δ fun ξ k => ?_)
  exact (tendsto_id.const_mul_atTop' two_pos).frequently ((eventually_inf_principal.1 ((l (δ * ξ)).eventually e)).mono
    fun n a => a (hδ ξ k _ _).1 rfl (fun σ => by rw [(hδ ξ k _ _).2])).frequently

set_option maxHeartbeats 800000 in
theorem measure_indicator_eq_unit_mul_polePairVec (hS : S.IsUniv) (𝔉 : Vec.Frame N F) {W : Vec.Pt K → ℤ → ℂ_[p]ˣ} {ε : ℕ → (NormalClosureIntegers K)ˣ}
    (hW0 : ∀ᶠ x in Vec.far 𝔈 K, (W x 0 : ℂ_[p]) = Vec.fac F (ArtinAllFields.EF.Op.triv N) x)
    (hV : ∀ᶠ j in atTop, ∃ c, ValAt F S 𝔉 W ε j c) : ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c →
    ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω = (𝔉.U j).indicator 1 → ∀ α β,
      PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β =
        algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β := by
  have one_mem : (1 : GL (Fin N) K) ∈ Vec.cpt K N :=
    ⟨fun r c => by by_cases h : r = c <;> simp [h], by simp⟩
  have hW0' : ∀ᶠ y in S.far 𝔈 ℂ_[p], (W y.1 0 : ℂ_[p]) = Vec.fac F (ArtinAllFields.EF.Op.triv N) y.1 :=
    (hW0.prod_inl (Edge.near ℂ_[p] E)).filter_mono (by unfold Vec.Site.far; exact inf_le_left)
  filter_upwards [𝔉.eventually_subgroup, val_polePairVec_monomial F hS 𝔉 (W := W) (ε := ε)] with j hj hvp c hc Ω hΩ α β
  obtain ⟨H, hH, o, cU, le, descentField1⟩ := hj
  have inv (z : (Z2 p)ˣ) (k k' : GL (Fin N) K) : (Vec.cen N F z * k, Vec.cen N F z⁻¹ * k') ∈ 𝔉.U j ↔ (k, k') ∈ 𝔉.U j := by
    have a := hH (Vec.cen N F z * k, Vec.cen N F z * k'⁻¹)
    have b := hH (k, k'⁻¹)
    simp only [mul_inv_rev, inv_inv, ← map_inv, OneVal.cen_comm] at a b
    rw [← a, ← b]
    have h3 := H.mul_mem_cancel_left (y := ((k, k'⁻¹) : Vec.GG K N)) (descentField1 z)
    exact h3
  obtain ⟨h₁, h₂⟩ := OneVal.main F (S := S) (s := true) (NormalClosureIntegers K) (ι := algebraMap (NormalClosureIntegers K) ℂ_[p]) ((ArtinAllFieldsProofs.AnalyticPairing.isPoint_algebraMap_integers (K := K))) (fun _ => rfl)
    o cU le inv
  obtain ⟨r, hr, hval⟩ := hvp c hc
  have hm0 (x : GL (Fin N) K) : monom (0 : Emb p K → Fin N → Fin N → ℕ) (0 : Emb p K → ℤ) x = 1 := by
    simp [monom, algHom_apply]
  have h1 : stdFn 𝔉 j 1 1 0 0 = (𝔉.U j).indicator 1 := by
    funext k; unfold stdFn; simp only [hm0]; rfl
  have hΩ' : algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j 1 1 0 0 := hΩ.trans h1.symm
  have hpm : (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) = fun k => (𝔉.U j).indicator 1 k := by
    funext k
    have e := congrFun hΩ k
    have inj : Function.Injective (algebraMap (NormalClosureIntegers K) ℂ_[p]) := fun a b h => Subtype.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective h)
    by_cases hk : k ∈ 𝔉.U j
    · simp only [Function.comp_apply, Set.indicator_of_mem hk, Pi.one_apply] at e ⊢
      rw [inj (e.trans (map_one _).symm), map_one]
    · simp only [Function.comp_apply, Set.indicator_of_notMem hk] at e ⊢
      rw [inj (e.trans (map_zero _).symm), map_zero]
  have hB : ∀ r : ℕ, (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K)).Over r r := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Vec.CoefficientExtension₂.over_smul _ (by simpa using Bdry.over_algebraMap (R := Iwasawa (NormalClosureIntegers K) G) (I := E.I (NormalClosureIntegers K)) (T := E.T (NormalClosureIntegers K)) (c := r) (m := r) 1)
  have hpe : PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β =
      mu F true S (NormalClosureIntegers K) (fun k => mu F (!true) S (NormalClosureIntegers K) (fun k' => (𝔉.U j).indicator 1 (k, k')) β) α := by
    simp only [PairMeasure, hpm]
  have ox : (PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β).IsOver := hpe ▸ h₁ α β
  have oy : (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β).IsOver :=
    ⟨r, r + r, (hB r).mul (hr 1 one_mem 1 one_mem 0 0 Ω hΩ' α β)⟩
  refine ident (N := N) (𝔈 := 𝔈) hS ox oy ?_
  filter_upwards [h₂, hval, hW0'] with y h2 hv hw hη hN
  rw [hv hη 1 one_mem 1 one_mem 0 0 (fun σ => by simpa using hN σ) Ω hΩ' α β, hpe, (h2 hη hN).2 α β]
  have hd : deg (0 : Emb p K → Fin N → Fin N → ℕ) (0 : Emb p K → ℤ) = 0 := by simp [deg]
  rw [hd, hw, h1]
  rfl

end ArtinAllFieldsProofs.AnalyticPairing
