import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

theorem coll_rel (Fr : Blk.Frame K) {k : Emb p K → ℤ} (δ : Kˣ →ₜ* C.Cˣ) (hδ : ∀ u, (δ u : C) = algebraMap (PadicAlgCl p) C (Blk.mono k u))
    (rig : ∀ σ ∈ cmType K t, 2 ≤ k σ) (mov : ∀ σ ∉ cmType K t, k σ ≤ 0) :
    ∃ l : cmType K t → C, l ≠ 0 ∧ ∑ σ, l σ • Fr.exp δ (σ : Emb p K) = 0 := by
  classical
  have hp : p ≠ 2 := RigidExponentials.odd
  have _ : CharZero C := Blk.Sen.char0 p C
  have codim : ∀ {V U : Type} [AddCommGroup V] [Module C V] [AddCommGroup U] [Module C U] [FiniteDimensional C V]
      (a : V →ₗ[C] U) (W : Submodule C V),
      Module.finrank C (LinearMap.range a) + Module.finrank C W ≤ Module.finrank C (W.map a) + Module.finrank C V := by
    intro V U _ _ _ _ _ a W
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    have e1 : LinearMap.range a = W.map a ⊔ W'.map a := by
      rw [← Submodule.map_sup, hW'.sup_eq_top, Submodule.map_top]
    have e2 := Submodule.finrank_add_eq_of_isCompl hW'
    have e3 := Submodule.finrank_add_le_finrank_add_finrank (W.map a) (W'.map a)
    have e4 := Submodule.finrank_map_le a W'
    rw [e1]; omega
  have G : ∀ j : Emb p K → ℕ, ∀ (χ δ₁ : Kˣ →ₜ* C.Cˣ) (h : Blk.Shift j χ δ₁),
      Module.finrank C (Blk.H δ₁) ≤ Module.finrank C (LinearMap.range (Fr.shift h)) + ∑ σ, j σ := by
    intro j
    induction j using Blk.Sen.nat_ind with
    | zero =>
      intro χ δ₁ h
      obtain rfl : χ = δ₁ := by simpa [Blk.Sen.xz] using Blk.Sen.shift_iff.1 h
      have : LinearMap.range (Fr.shift h) = ⊤ := LinearMap.range_eq_top.2 fun x => ⟨x, Fr.shift_self h x⟩
      rw [this, finrank_top]; simp
    | succ j i ih =>
      intro χ δ₁ h
      obtain ⟨χ', a, b⟩ := Blk.Sen.shift_split h
      have _ := Blk.BlockBundleRank.finite_H hp χ'
      have _ := Blk.BlockBundleRank.finite_H hp χ
      have _ := Blk.BlockBundleRank.finite_H hp δ₁
      have hc : Fr.shift h = Fr.shift a ∘ₗ Fr.shift b := LinearMap.ext fun x => (Fr.shift_shift a b h x).symm
      have e1 := ih χ' δ₁ a
      obtain ⟨e, he⟩ := Fr.exists_expStar hp b
      have e2 := LinearMap.finrank_range_add_finrank_ker e
      have e3 : Module.finrank C (LinearMap.range e) ≤ 1 :=
        (Submodule.finrank_le _).trans ((Submodule.finrank_quotient_le _).trans (Module.finrank_self C).le)
      rw [he] at e2
      have e4 := codim (Fr.shift a) (LinearMap.range (Fr.shift b))
      rw [hc, LinearMap.range_comp]
      have e5 : ∑ σ, (j + Pi.single i 1 : Emb p K → ℕ) σ = ∑ σ, j σ + 1 := by simp [Finset.sum_add_distrib]
      rw [e5]; omega
  have hδX : δ = Blk.BlockBundleRank.X C k := ContinuousMonoidHom.ext fun u => Units.ext (by rw [hδ, Blk.BlockBundleRank.X_val])
  have wk : ∀ σ, ArtinSoluble.L.wt (⇑δ) σ = ((k σ : ℤ) : C) := fun σ => by rw [hδX, Blk.BlockBundleRank.wt_X]
  obtain ⟨⟨σ₀, h₀⟩⟩ := RigidExponentials.rigid K t
  have hmov : ∃ σ₁ : Emb p K, σ₁ ∉ cmType K t := by
    by_contra hne
    push Not at hne
    have e := CohomologyPosition.BoundarySplittingRank.two_card K t
    rw [Finset.eq_univ_of_forall hne, Finset.card_univ, Blk.BlockBundleRank.card_emb] at e
    have := Module.finrank_pos (R := ℚ_[p]) (M := K)
    omega
  have offδ : Blk.Off δ := by
    refine ⟨fun m hm => Blk.BlockBundleRank.avoids0.2 fun e => ?_, fun m hm => Blk.BlockBundleRank.avoids2.2 fun e => ?_⟩
    · have w := congrArg (fun δ' : Kˣ →ₜ* C.Cˣ => ArtinSoluble.L.wt (⇑δ') σ₀) (hδX.symm.trans e)
      simp only [Blk.BlockBundleRank.wt_X, Int.cast_inj] at w
      have := rig σ₀ h₀; have := hm σ₀; omega
    · obtain ⟨σ₁, h₁⟩ := hmov
      have w := congrArg (fun δ' : Kˣ →ₜ* C.Cˣ => ArtinSoluble.L.wt (⇑δ') σ₁) (hδX.symm.trans e)
      simp only [Blk.BlockBundleRank.wt_X, Blk.BlockBundleRank.wt_mul', Blk.BlockBundleRank.wt_Abs, add_zero, Int.cast_inj] at w
      have := mov σ₁ h₁; have := hm σ₁; omega
  let k₀ : Emb p K → ℤ := fun σ => if σ ∈ cmType K t then 0 else k σ
  let δ₀ : Kˣ →ₜ* C.Cˣ := Blk.BlockBundleRank.X C k₀
  have noff : ¬ Blk.Off δ₀ := fun o => Blk.BlockBundleRank.avoids0.1 (o.1 k₀ fun σ => by
    simp only [k₀]; split_ifs with h
    · exact le_rfl
    · exact mov σ h) rfl
  have _ := Blk.BlockBundleRank.finite_H hp δ
  have _ := Blk.BlockBundleRank.finite_H hp δ₀
  have dδ : Module.finrank C (Blk.H δ) = Module.finrank ℚ_[p] K := by
    have e := Blk.rank_H hp δ; rw [if_pos offδ, add_zero] at e; exact Module.finrank_eq_of_rank_eq e
  have d0 : Module.finrank C (Blk.H δ₀) = Module.finrank ℚ_[p] K + 1 := by
    have e := Blk.rank_H hp δ₀; rw [if_neg noff] at e; exact Module.finrank_eq_of_rank_eq e
  let one : Emb p K → ℕ := fun σ => if σ ∈ cmType K t then 1 else 0
  let M' : Emb p K → ℕ := fun σ => if σ ∈ cmType K t then (k σ).toNat - 1 else 0
  have h' : Blk.Shift (one + M') δ δ₀ := by
    rw [Blk.BlockBundleRank.shift_iff, hδX, ← Blk.BlockBundleRank.X_add]
    congr 1; funext σ
    simp only [Pi.add_apply, one, M', k₀]
    split_ifs with h
    · have := rig σ h; omega
    · simp
  have ker : ∀ σ ∈ cmType K t, Fr.shift h' (Fr.exp δ σ) = 0 := fun σ hσ =>
    Blk.Sen.shift_exp_zero Fr hp h' (n := (k σ).toNat)
      (by rw [wk, ← Int.cast_natCast, Int.toNat_of_nonneg (by have := rig σ hσ; omega)])
      (by simp only [Pi.add_apply, one, M', if_pos hσ]; have := rig σ hσ; omega)
  obtain ⟨χ, a, b⟩ := Blk.Sen.shift_split h'
  have _ := Blk.BlockBundleRank.finite_H hp χ
  have wχ : ∀ σ ∈ cmType K t, ArtinSoluble.L.wt (⇑χ) σ = 1 := fun σ hσ => by
    rw [Blk.Sen.shift_wt a σ]
    simp only [δ₀, Blk.BlockBundleRank.wt_X, k₀, one, if_pos hσ]; simp
  have bsurj : Function.Surjective (Fr.shift b) := by
    refine (Fr.shift_bijective hp b ?_).2
    rw [isUnit_iff_ne_zero, Blk.wtPoly, Finset.prod_ne_zero_iff]
    intro σ _
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    by_cases hσ : σ ∈ cmType K t
    · rw [wχ σ hσ]; exact_mod_cast (by omega : 1 + i ≠ 0)
    · simp [M', hσ] at hi
  have hc : Fr.shift h' = Fr.shift a ∘ₗ Fr.shift b := LinearMap.ext fun x => (Fr.shift_shift a b h' x).symm
  have hr : LinearMap.range (Fr.shift h') = LinearMap.range (Fr.shift a) := by
    rw [hc, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 bsurj)]
  have gG := G one χ δ₀ a
  have sone : ∑ σ, one σ = (cmType K t).card := by simp [one]
  rw [sone] at gG
  have rn := LinearMap.finrank_range_add_finrank_ker (Fr.shift h')
  have notli : ¬ LinearIndependent C (fun σ : cmType K t => Fr.exp δ (σ : Emb p K)) := by
    intro li
    have e1 := finrank_span_eq_card li
    have e2 : Submodule.span C (Set.range fun σ : cmType K t => Fr.exp δ (σ : Emb p K)) ≤ LinearMap.ker (Fr.shift h') :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun σ => ker σ σ.2)
    have e3 := Submodule.finrank_mono e2
    rw [e1, Fintype.card_coe] at e3
    rw [hr] at rn
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 notli
  exact ⟨g, fun h => hi (by rw [h]; rfl), hg⟩

end ArtinAllFieldsProofs.CochainLinearForms
