import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.EtaForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Statement
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc Chars Function
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {N : ℕ} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Fr : Blk.Frame K}

namespace NewVectorScalars

theorem alt_perm {ι κ R : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (z : MultilinearMap R (fun j : ι × κ => M j.1) R)
    (alt : ∀ (x : ∀ j : ι × κ, M j.1) i k k', k ≠ k' → x (i, k) = x (i, k') → z x = 0) (x : ∀ i, κ → M i) (σ : Equiv.Perm κ) :
    (z fun j => x j.1 (σ j.2)) = σ.sign ^ Fintype.card ι • z fun j => x j.1 j.2 := by
  have up [DecidableEq κ] (x : ∀ i, κ → M i) (i v k m) :
      (fun j : ι × κ => update x i (update v k m) j.1 j.2) = update (fun j => update x i v j.1 j.2) (i, k) m := by
    ext ⟨a, b⟩
    obtain rfl | h := eq_or_ne a i
    · obtain rfl | h := eq_or_ne b k <;> simp [*]
    · simp [h]
  have one (x : ∀ i, κ → M i) (i v) : (z fun j => update x i (v ∘ σ) j.1 j.2) = σ.sign • z fun j => update x i v j.1 j.2 :=
    AlternatingMap.map_perm (R := R)
      { toFun v := z fun j => update x i v j.1 j.2
        map_update_add' v k a b := by simp only [up]; exact z.map_update_add ..
        map_update_smul' v k a b := by simp only [up]; exact z.map_update_smul ..
        map_eq_zero_of_eq' v k k' e n := alt _ i k k' n (by simpa) } v σ
  suffices ∀ S : Finset ι, (z fun j => S.piecewise (fun i => x i ∘ σ) x j.1 j.2) = σ.sign ^ S.card • z fun j => x j.1 j.2 by simpa using this .univ
  refine fun S => S.induction_on (by simp) fun i S n ih => ?_
  rw [Finset.piecewise_insert, one, update_eq_self_iff.2 (by simp [n]), ih, smul_smul, Finset.card_insert_of_notMem n]
  exact congrArg (· • _) (pow_succ' _ _).symm

theorem exists_unit {R : Type} [CommRing R] [IsLocalRing R] (a b : R) : ∃ u : Rˣ, ∀ L X, L = a * X → X = b * L → L = u * X := by
  obtain h | h := IsLocalRing.isUnit_or_isUnit_one_sub_self (a * b)
  · exact ⟨(isUnit_of_mul_isUnit_left h).unit, fun _ _ e _ => e⟩
  · refine ⟨1, fun L X e f => ?_⟩
    simp [f, show L = 0 from h.mul_right_eq_zero.1 (by linear_combination e + a * f)]

theorem exists_unitFn {R : Type} [CommRing R] [Algebra ℂ_[p] R] {η : Fin N → Kˣ →* Rˣ} (h : SmoothChars η) : ∃ Φ, BerkovichSpaces.IsUnitFn η Φ := by
  have this (k) : ∀ᶠ g : GL (Fin N) K in 𝓝 1, ∃ u, η k u = η k 1 ∧ u.1 = g k k :=
    (Units.continuous_val.matrix_elem k k).tendsto' 1 _ (by simp)
      ((⟨Units.isEmbedding_val₀, by rw [show Set.range (Units.val : Kˣ → K) = {0}ᶜ from Set.ext fun _ => isUnit_iff_ne_zero]; exact isOpen_ne⟩ :
        IsOpenEmbedding (Units.val : Kˣ → K)).isOpenMap.image_mem_nhds ((h k).eventually_eq 1))
  obtain ⟨c, hc⟩ := hasBasis_cong.mem_iff.1 (eventually_all.2 this)
  refine ⟨ind K N c, isCc_ind, PS.CongruenceSubgroupOfDepth K N c, fun b d up => ⟨fun m => ?_, fun m => by rw [ind_apply, if_neg m]⟩⟩
  rw [ind_apply, if_pos m, one_smul]
  refine Finset.prod_eq_one fun k _ => ?_
  obtain ⟨u, a, e⟩ := hc m k
  rw [← Units.ext (e.trans (up.2 k)), a, map_one, Units.val_one]

variable (F) in
theorem half_eq : F.a = half K := by rw [half, F.finrank_eq]; omega

variable (F) in
theorem cmType_eq (t) : cmType K t = Finset.univ.map ⟨fun i => F.emb (t, i), F.emb.injective.comp (Prod.mk_right_injective t)⟩ := by
  ext σ
  obtain ⟨⟨s, i⟩, rfl⟩ := F.emb.surjective σ
  simp [cmType, eq_comm (a := s)]

variable (F) in
theorem exists_perm (t) : ∃ σ : Equiv.Perm (Fin F.a), ∀ j, F.emb (t, j) = (cmType K t).toList.getD (σ j) K.val := by
  have this (j) : ∃ i : Fin F.a, F.emb (t, j) = (cmType K t).toList.getD i K.val := by
    obtain ⟨i, h, e⟩ := List.getElem_of_mem (show F.emb (t, j) ∈ (cmType K t).toList by simp [cmType])
    exact ⟨⟨i, h.trans_eq (by simp [cmType_eq F])⟩, e.symm.trans (List.getD_eq_getElem _ _ h).symm⟩
  choose σ h using this
  exact ⟨.ofBijective σ (Injective.bijective_of_finite fun a b e => by simpa [e, ← h b, -List.getD_eq_getElem?_getD] using h a), h⟩

variable {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R]

theorem on_line {𝒱 : Weight N} (h : BerkovichSpaces.HasMultivector F 𝒱 Fr) {Λ : Line K N} {η : Fin N → Kˣ →* Rˣ} {ω} (sph : Λ.IsSph η ω) (gen : Generic η)
    {m} (hm : IsGreatest (Set.range 𝒱.wt) m) (β : Fin N → Kˣ →ₜ* Rˣ) {a} (ha : F.a = a)
    (hβ : ∀ k u, (β k u : R) = (algHom (fun _ => m) u : ℂ_[p]) • (η k u : R)) :
    ∃ z : BerkovichSpaces.Transfer a (EndValuedBanachSpace F 𝒱) β, BerkovichSpaces.Interpolates (fun χ => {α | Λ.Has χ α}) (fun χ => {ℓ | Λ.IsForm χ ω ⇑ℓ}) z ∧ ∃ n > 0, ∀ t, ∃ u : Rˣ,
      ∀ χ, BerkovichSpaces.Clear a β χ → BerkovichSpaces.Good n 𝒱.low χ → ∀ ℓ : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R, Λ.IsForm χ ω ℓ → ℓ (Λ.t F 𝒱 t χ) =
        u * (∏ σ ∈ cmType K t, 𝒱.fact (integerWeights χ σ) : ℕ) * z χ ℓ fun j => Fr.exp _ ((cmType K t).toList.getD j.2 K.val) := by
  subst ha
  obtain ⟨y, E⟩ := sph.exists_edge gen
  obtain ⟨c, z, I, n, n0, crit⟩ := h R η sph.smooth gen m hm β hβ
  have (χ) (ℓ : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R) (hℓ : Λ.IsForm χ ω ℓ) := exists_isEtaForm E hℓ
  choose! Z hZ using this
  have eta {χ ℓ} (hℓ) : Z χ ℓ ∈ BerkovichSpaces.etaForms F 𝒱 η χ := IsEtaForm.isEta (hZ χ ℓ hℓ) E hℓ
  refine ⟨fun χ ℓ => z χ (Z χ ℓ), ⟨fun χ cl ℓ hℓ => I.alt χ cl _ (eta hℓ), fun χ cl U hU mem => ?_⟩, n, n0, fun t => ?_⟩
  · obtain ⟨g, g1, g2, H⟩ := I.hol χ cl U hU mem
    refine ⟨g, g1, g2, fun s hs => ?_⟩
    obtain ⟨n, r, t, hol, H⟩ := H s hs
    let e := (Fintype.equivFin (Fin n × (y true c).support × (y false c).support)).symm
    refine ⟨_, (fun i => r i.1 * (y true c i.2.1 * y false c i.2.2)) ∘ e,
      (fun i ψ => Λ.proj ψ (move ψ true i.2.1.1 (move ψ false i.2.2.1 (t i.1 ψ)))) ∘ e, fun k => ?_,
      fun ψ mem => ⟨fun k => has_proj Λ (move_mem (move_mem ⟨c, (H ψ mem).1 _⟩ _ _) _ _), fun ℓ hℓ => ?_⟩⟩
    · obtain ⟨c₁, l₁⟩ := (level_move F 𝒱 c false (e k).2.2.1).exists
      obtain ⟨c₂, l₂⟩ := (level_move F 𝒱 c₁ true (e k).2.1.1).exists
      exact approx_proj Λ hU (approx_move hU (approx_move hU (hol _) _ _) _ _) fun ψ mem => l₂ _ _ (l₁ _ _ ((H ψ mem).1 _))
    · rw [(H ψ mem).2 _ (eta hℓ), ← e.symm.sum_comp]
      simp only [comp, e.apply_symm_apply, Fintype.sum_prod_type, hZ ψ ℓ hℓ ((H ψ mem).1 _) ((H ψ mem).1 _) true, both_eq, Bool.not_true,
        ← Finset.sum_coe_sort (Finsupp.support _), Finset.mul_sum, mul_assoc]
  · obtain ⟨Φ, a, cc, ra⟩ := exists_unit_ratio F 𝒱 sph E
    obtain ⟨Ψ, un⟩ := exists_unitFn sph.smooth
    obtain ⟨b, rb⟩ := exists_ratio F 𝒱 y sph un.toIsCc
    obtain ⟨ζ, -, hζ⟩ := crit t Φ cc
    obtain ⟨ξ, k, hξ⟩ := crit t Ψ un.toIsCc
    obtain ⟨ξ, rfl⟩ := k un
    obtain ⟨u, hu⟩ := exists_unit (a⁻¹.1 * ζ) (ξ⁻¹.1 * b)
    obtain ⟨σ, hσ⟩ := exists_perm F t
    refine ⟨σ.sign ^ N • u, fun χ cl good ℓ hℓ => ?_⟩
    have pos : F.PosOn t 𝒱 χ := ⟨good.isAlg, fun _ => good.pos _⟩
    have sg := alt_perm (R := R) (κ := Fin F.a) fun k => Blk.H (Blk.twist (β k) (.id _) χ)
    specialize sg (z χ (Z χ ℓ)) (I.alt χ cl _ (eta hℓ))
      (fun _ (j : Fin F.a) => Fr.exp _ ((cmType K t).toList.getD j K.val)) σ
    simp only [← hσ, Fintype.card_fin] at sg
    rw [Units.val_smul, mul_assoc, smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← sg, cmType_eq F, Finset.prod_map]
    apply hu <;> rw [mul_assoc, Units.eq_inv_mul_iff_mul_eq, ← mul_assoc]
    exacts [(ra pos hℓ (hZ _ _ hℓ)).symm.trans (hζ χ good _ (eta hℓ)), (hξ χ good _ (eta hℓ)).symm.trans (rb pos hℓ (hZ _ _ hℓ))]

end NewVectorScalars

theorem lands {W : Basic} {𝒱 : Weight W.N} (h𝒱 : 𝒱.IsBasic W) (h : BerkovichSpaces.HasMultivector F 𝒱 Fr) : Lands F 𝒱 Fr := by
  intro R _ _ _ _ _ _ _ _ _ Λ η ω sph gen
  have top : IsGreatest (Set.range 𝒱.wt) W.top := by
    refine ⟨⟨Fin.rev ⟨2 * W.b, Nat.lt_succ_self _⟩, ?_⟩, Set.forall_mem_range.2 fun i => ?_⟩ <;> rw [h𝒱, Basic.wt, Basic.top]
    · rw [Fin.rev_rev]; push_cast; ring
    · have := Nat.mul_le_mul_right W.κ (Nat.le_of_lt_succ (show i.rev.1 < 2 * W.b + 1 from i.rev.2))
      zify at this; push_cast; linarith
  obtain ⟨z, I, n, n0, crit⟩ := NewVectorScalars.on_line h sph gen top (fun i => η i * (∏ σ : Emb p K, Blk.emb R σ) ^ W.top) (NewVectorScalars.half_eq F) fun k u => by
    let e : (Kˣ →ₜ* Rˣ) →* R := ⟨⟨fun χ => χ u, rfl⟩, fun _ _ => rfl⟩
    show e (η k * (∏ σ : Emb p K, Blk.emb R σ) ^ W.top) = (_ : ℂ_[p]) • e (η k)
    simp only [algHom_apply, zpow_natCast, Finset.prod_pow, Algebra.smul_def, map_mul, map_pow, map_prod, mul_comm (e _)]
    congr! 3 with σ
    exact IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] R _
  choose lam crit using crit
  refine ⟨n, n0, lam, z, fun χ good => ⟨fun ℓ hℓ => ⟨I.alt χ good ℓ hℓ, fun t high wild => ?_⟩, I.hol χ good⟩⟩
  choose w lt hw using high
  obtain ⟨alg, e⟩ := isAlg_of_wt (χ := χ) (k := fun σ => w σ) fun σ => mod_cast hw σ
  have := crit t χ good ⟨alg, fun σ => by have := lt σ; simp only [h𝒱.low, e]; omega, wild⟩ ℓ hℓ
  simp only [h𝒱.fact] at this
  exact this

end ArtinSoluble.L.Multivectors
