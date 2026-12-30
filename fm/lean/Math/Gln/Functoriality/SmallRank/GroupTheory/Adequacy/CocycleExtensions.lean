import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
section

open scoped Matrix

noncomputable section
namespace AutomorphyLifting.Q.CocycleExtensionStep

variable {K : Type} [Field K] {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module K W]

def VanishCoh (ρ : G →* (W →ₗ[K] W)) : Prop :=
  ∀ c : G → W, (∀ g h, c (g * h) = c g + ρ g (c h)) → ∃ w, ∀ g, c g = ρ g w - w

def quotRep (ρ : G →* (W →ₗ[K] W)) (S : Submodule K W) (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S) :
    G →* ((W ⧸ S) →ₗ[K] (W ⧸ S)) where
  toFun g := S.mapQ S (ρ g) (fun v hv => hS g v hv)
  map_one' := by
    apply LinearMap.ext; intro v
    induction v using Submodule.Quotient.induction_on with
    | H x => simp
  map_mul' g h := by
    apply LinearMap.ext; intro v
    induction v using Submodule.Quotient.induction_on with
    | H x => simp

theorem quotRep_mk (ρ : G →* (W →ₗ[K] W)) (S : Submodule K W) (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S)
    (g : G) (x : W) : quotRep ρ S hS g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  rfl

def subRep (ρ : G →* (W →ₗ[K] W)) (S : Submodule K W) (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S) :
    G →* (S →ₗ[K] S) where
  toFun g := (ρ g).restrict (hS g)
  map_one' := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    simp

theorem subRep_val (ρ : G →* (W →ₗ[K] W)) (S : Submodule K W) (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S)
    (g : G) (x : S) : (subRep ρ S hS g x : W) = ρ g x := rfl

theorem vanish_of_sub (ρ : G →* (W →ₗ[K] W)) (S : Submodule K W) (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S)
    (hq : VanishCoh (quotRep ρ S hS)) (hs : VanishCoh (subRep ρ S hS)) : VanishCoh ρ := by
  intro c hc
  obtain ⟨wq, hw⟩ := hq (fun g => Submodule.Quotient.mk (c g)) (fun g h => by
    rw [hc, Submodule.Quotient.mk_add, quotRep_mk])
  induction wq using Submodule.Quotient.induction_on with
  | H w =>
    have hmem : ∀ g, c g - (ρ g w - w) ∈ S := fun g => by
      have := hw g
      rw [quotRep_mk, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq] at this
      exact this
    obtain ⟨w', hw'⟩ := hs (fun g => ⟨c g - (ρ g w - w), hmem g⟩) (fun g h => by
      apply Subtype.ext
      simp only [Submodule.coe_add, subRep_val, hc, map_mul, Module.End.mul_apply, map_sub]
      abel)
    refine ⟨w + w', fun g => ?_⟩
    have h1 := congrArg Subtype.val (hw' g)
    simp only [Submodule.coe_sub, subRep_val] at h1
    rw [map_add, ← sub_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]
    abel

variable {m : ℕ}

def matRep (b : Module.Basis (Fin m) K W) (ρ : G →* (W →ₗ[K] W)) : G →* GL (Fin m) K :=
  MonoidHom.toHomUnits
    { toFun := fun g => LinearMap.toMatrixAlgEquiv b (ρ g)
      map_one' := by simp
      map_mul' := fun g h => by simp }

theorem matRep_val (b : Module.Basis (Fin m) K W) (ρ : G →* (W →ₗ[K] W)) (g : G) :
    (matRep b ρ g).val = LinearMap.toMatrixAlgEquiv b (ρ g) := rfl

theorem matRep_mulVec (b : Module.Basis (Fin m) K W) (ρ : G →* (W →ₗ[K] W)) (g : G) (w : W) :
    (matRep b ρ g).val *ᵥ b.equivFun w = b.equivFun (ρ g w) := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr b b (ρ g) w

theorem rho_of_ker (b : Module.Basis (Fin m) K W) (ρ : G →* (W →ₗ[K] W)) {k : G}
    (hk : matRep b ρ k = 1) : ρ k = 1 := by
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [← matRep_val, hk, map_one]
  rfl

theorem cocycle_eq_zero_of_no_additive_character (b : Module.Basis (Fin m) K W) (ρ : G →* (W →ₗ[K] W)) (c : G → W)
    (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) (N : Subgroup G) (hN : ∀ k ∈ N, ρ k = 1)
    (hχ : ∀ χ : G → K, (∀ g ∈ N, ∀ h ∈ N, χ (g * h) = χ g + χ h) → ∀ g ∈ N, χ g = 0) :
    ∀ k ∈ N, c k = 0 := by
  intro k hk
  apply b.equivFun.injective
  ext i
  have := hχ (fun g => b.equivFun (c g) i) (fun g hg h _ => by
    simp only [hc, hN g hg, Module.End.one_apply, map_add, Pi.add_apply]) k hk
  simpa using this

theorem vanish_of_mat (b : Module.Basis (Fin m) K W) (ρ : G →* (W →ₗ[K] W))
    (hker : ∀ c : G → W, (∀ g h, c (g * h) = c g + ρ g (c h)) →
      ∀ k, matRep b ρ k = 1 → c k = 0)
    (hB : ∀ c' : GL (Fin m) K → Fin m → K, IsCoc ((matRep b ρ).range : Set (GL (Fin m) K)) c' →
      IsCob ((matRep b ρ).range : Set (GL (Fin m) K)) c') : VanishCoh ρ := by
  classical
  intro c hc
  have hk := hker c hc
  have hwell : ∀ g g', matRep b ρ g = matRep b ρ g' → c g = c g' := fun g g' e => by
    have h1 : matRep b ρ (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
    have h2 := hc g (g⁻¹ * g')
    rw [hk _ h1, map_zero, add_zero, mul_inv_cancel_left] at h2
    exact h2.symm
  let c' : GL (Fin m) K → Fin m → K := fun x =>
    if h : ∃ g, matRep b ρ g = x then b.equivFun (c h.choose) else 0
  have hc' : ∀ g, c' (matRep b ρ g) = b.equivFun (c g) := fun g => by
    have h : ∃ g', matRep b ρ g' = matRep b ρ g := ⟨g, rfl⟩
    simp only [c', dif_pos h]
    rw [hwell _ _ h.choose_spec]
  obtain ⟨v, hv⟩ := hB c' (by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    rw [← map_mul, hc' (g * h), hc g h, map_add, hc' g, hc' h, matRep_mulVec])
  refine ⟨b.equivFun.symm v, fun g => b.equivFun.injective ?_⟩
  have h1 := hv _ ⟨g, rfl⟩
  rw [hc'] at h1
  rw [h1, map_sub, ← matRep_mulVec, LinearEquiv.apply_symm_apply]

theorem irr_range (b : Module.Basis (Fin m) K W) (ρ : G →* (W →ₗ[K] W))
    (hs : ∀ S : Submodule K W, (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (V : Submodule K (Fin m → K))
    (hV : ∀ x ∈ ((matRep b ρ).range : Set (GL (Fin m) K)), ∀ v ∈ V, x.val *ᵥ v ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  have hinv : ∀ g, ∀ v ∈ V.comap b.equivFun.toLinearMap,
      ρ g v ∈ V.comap b.equivFun.toLinearMap := fun g v hv => by
    have := hV _ ⟨g, rfl⟩ _ hv
    simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, matRep_mulVec] using this
  have hmem : ∀ x, x ∈ V ↔ b.equivFun.symm x ∈ V.comap b.equivFun.toLinearMap := fun x => by
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rcases hs _ hinv with h | h
  · left
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have := (hmem x).1 hx
    rw [h, Submodule.mem_bot] at this
    exact (LinearEquiv.map_eq_zero_iff _).1 this
  · right
    refine (Submodule.eq_top_iff').2 fun x => (hmem x).2 ?_
    rw [h]; exact Submodule.mem_top

end AutomorphyLifting.Q.CocycleExtensionStep
end
end
section

open scoped Matrix

noncomputable section
namespace AutomorphyLifting.Q.CocycleExtensionStep

variable {K : Type} [Field K] {G : Type} [Group G]

theorem vanish_induct [Finite G] {d : ℕ}
    (hχ : ∀ N : Subgroup G, N.Normal → ∀ χ : G → K,
      (∀ g ∈ N, ∀ h ∈ N, χ (g * h) = χ g + χ h) → ∀ g ∈ N, χ g = 0)
    (hB : ∀ m, 0 < m → m ≤ d → ∀ H' : Subgroup (GL (Fin m) K), Finite H' →
      (∀ V : Submodule K (Fin m → K),
        (∀ g ∈ (H' : Set (GL (Fin m) K)), ∀ v ∈ V, g.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
      ∀ c : GL (Fin m) K → Fin m → K, IsCoc (H' : Set (GL (Fin m) K)) c →
        IsCob (H' : Set (GL (Fin m) K)) c)
    (e : ℕ) : ∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = e → e ≤ d → ∀ ρ : G →* (W →ₗ[K] W), VanishCoh ρ := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro W _ _ _ hW hd ρ
    by_cases hs : ∀ S : Submodule K W, (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤
    · rcases Nat.eq_zero_or_pos e with h0 | hpos
      · have : Subsingleton W := Module.finrank_zero_iff.1 (hW.trans h0)
        exact fun c _ => ⟨0, fun g => Subsingleton.elim _ _⟩
      · let b : Module.Basis (Fin e) K W := Module.finBasisOfFinrankEq K W hW
        refine vanish_of_mat b ρ (fun c hc k hk => ?_)
          (hB e hpos hd _ (Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _))
            (irr_range b ρ hs))
        exact cocycle_eq_zero_of_no_additive_character b ρ c hc (matRep b ρ).ker
          (fun k hk => rho_of_ker b ρ (MonoidHom.mem_ker.1 hk)) (hχ _ inferInstance) k
          (MonoidHom.mem_ker.2 hk)
    · push_neg at hs
      obtain ⟨S, hS, h0, h1⟩ := hs
      have hadd := Submodule.finrank_quotient_add_finrank S
      have hpos : 0 < Module.finrank K S :=
        Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)
      have hlt : Module.finrank K S < Module.finrank K W := Submodule.finrank_lt h1
      exact vanish_of_sub ρ S hS (ih _ (by omega) _ rfl (by omega) _)
        (ih _ (by omega) _ rfl (by omega) _)

end AutomorphyLifting.Q.CocycleExtensionStep
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace CocycleExtensionStep

section Helpers
variable {n : ℕ} {K : Type} [Field K]

theorem chi_of_norm {H : Subgroup (GL (Fin n) K)}
    (hA : ∀ D : Subgroup (GL (Fin n) K), D ≤ H →
      NormalisesSet (H : Set (GL (Fin n) K)) (D : Set (GL (Fin n) K)) → ∀ χ : GL (Fin n) K → K,
      (∀ g ∈ D, ∀ h ∈ D, χ (g * h) = χ g + χ h) → ∀ g ∈ D, χ g = 0)
    (N : Subgroup H) (hN : N.Normal) (χ : H → K)
    (hχ : ∀ g ∈ N, ∀ h ∈ N, χ (g * h) = χ g + χ h) : ∀ g ∈ N, χ g = 0 := by
  classical
  intro g hg
  let χ' : GL (Fin n) K → K := fun x => if h : x ∈ H then χ ⟨x, h⟩ else 0
  have he : ∀ z : H, χ' z.1 = χ z := fun z => dif_pos z.2
  rw [← he]
  refine hA (N.map H.subtype) (Subgroup.map_subtype_le N) ?_ χ' ?_ g.1 ⟨g, hg, rfl⟩
  · rintro x hx _ ⟨y, hy, rfl⟩
    exact ⟨⟨x, hx⟩ * y * (⟨x, hx⟩ : H)⁻¹, hN.conj_mem y hy _, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show χ' (x.1 * y.1) = χ' x.1 + χ' y.1
    rw [← Subgroup.coe_mul, he, he, he]
    exact hχ x hx y hy

def conjRep (H : Subgroup (GL (Fin n) K)) : H →* (Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) where
  toFun g :=
    { toFun := fun X => g.1.val * X * (g.1)⁻¹.val
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_smul' := fun a X => by simp }
  map_one' := by
    apply LinearMap.ext; intro X
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro X
    simp [mul_assoc]

theorem conjRep_apply (H : Subgroup (GL (Fin n) K)) (g : H) (X : Matrix (Fin n) (Fin n) K) :
    conjRep H g X = g.1.val * X * (g.1)⁻¹.val := rfl

end Helpers
end CocycleExtensionStep

theorem propDev_of (hA : NormalSubgroupAdditiveCharactersVanish) (hB : StandardModuleFirstCohomologyVanishes) : SmallRepH1Vanishing := by
  intro n d hn
  obtain ⟨CA, hCA⟩ := hA n hn
  have hB' : ∀ m : ℕ, ∃ C : ℕ, 0 < m → ∀ (l : ℕ) [Fact l.Prime]
      (H : Subgroup (GL (Fin m) (kl l))), C < l → Finite H → ActsIrreducibly₂ H →
      ∀ c : GL (Fin m) (kl l) → Fin m → kl l, IsCoc (H : Set (GL (Fin m) (kl l))) c →
        IsCob (H : Set (GL (Fin m) (kl l))) c := fun m => by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact ⟨0, fun h' => absurd h' (by omega)⟩
    · obtain ⟨C, hC⟩ := hB m h
      exact ⟨C, fun _ => hC⟩
  choose CB hCB using hB'
  refine ⟨max CA ((Finset.range (d + 1)).sup CB), ?_⟩
  intro l _ H hl hfin hirr W _ _ _ hW ρ c hc
  have : Finite H := hfin
  have hlA : CA < l := lt_of_le_of_lt (le_max_left _ _) hl
  have hlB : ∀ m, m ≤ d → CB m < l := fun m hm => lt_of_le_of_lt
    ((Finset.le_sup (f := CB) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)) hl
  exact CocycleExtensionStep.vanish_induct (K := kl l) (G := H) (d := d)
    (CocycleExtensionStep.chi_of_norm fun D h1 h2 χ h3 => hCA l H D hlA hfin hirr h1 h2 χ h3)
    (fun m hm hmd H' hf hi c' hc' => hCB m hm l H' (hlB m hmd) hf hi c' hc')
    _ W rfl hW ρ c hc

theorem CocycleExtensionStep.coboundary_of_cocycle {n l : ℕ} [Fact l.Prime] (H : Subgroup (GL (Fin n) (kl l)))
    (hD : ∀ (W : Type) [AddCommGroup W] [Module (kl l) W] [FiniteDimensional (kl l) W],
      Module.finrank (kl l) W ≤ n ^ 2 → ∀ (ρ : H →* (W →ₗ[kl l] W)) (c : H → W),
      (∀ g h, c (g * h) = c g + ρ g (c h)) → ∃ w, ∀ g, c g = ρ g w - w)
    (c : GL (Fin n) (kl l) → Matrix (Fin n) (Fin n) (kl l))
    (h : TameTaylorWilesSystems.Ad.Coc (MonoidHom.id _) H c) : TameTaylorWilesSystems.Ad.Cob (MonoidHom.id _) H c := by
  let S : Submodule (kl l) (Matrix (Fin n) (Fin n) (kl l)) := Submodule.span (kl l) {1}
  have hS : ∀ g, ∀ v ∈ S, CocycleExtensionStep.conjRep H g v ∈ S := fun g v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    rw [CocycleExtensionStep.conjRep_apply]
    simp
  obtain ⟨w, hw⟩ := hD (Matrix (Fin n) (Fin n) (kl l) ⧸ S)
    ((Submodule.finrank_quotient_le S).trans (by simp [Module.finrank_matrix, sq]))
    (CocycleExtensionStep.quotRep (CocycleExtensionStep.conjRep H) S hS) (fun g => Submodule.Quotient.mk (c g.1))
    (fun g g' => by
      obtain ⟨a, ha⟩ := h g.1 g.2 g'.1 g'.2
      rw [CocycleExtensionStep.quotRep_mk, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq,
        CocycleExtensionStep.conjRep_apply]
      refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
      rw [Subgroup.coe_mul, ha]
      simp)
  induction w using Submodule.Quotient.induction_on with
  | H X =>
    refine ⟨X, fun g hg => ?_⟩
    have h1 := hw ⟨g, hg⟩
    rw [CocycleExtensionStep.quotRep_mk, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq,
      CocycleExtensionStep.conjRep_apply] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    refine ⟨a, ?_⟩
    rw [ha]
    simp

theorem guralnickHerzigTaylorThorneAdequacy_of (hA : NormalSubgroupAdditiveCharactersVanish) (hSp : PrimeToEllElementsSpan) (devissage_on_support_dimension : SmallRepH1Vanishing) : GuralnickHerzigTaylorThorneAdequacy := by
  intro n hn
  obtain ⟨CA, hCA⟩ := hA n hn
  obtain ⟨CS, hCS⟩ := hSp n hn
  obtain ⟨CD, hCD⟩ := devissage_on_support_dimension n (n ^ 2) hn
  refine ⟨max CA (max CS CD), ?_⟩
  intro l _ H hl hfin hirr
  have : Finite H := hfin
  have h1 : CA < l := lt_of_le_of_lt (le_max_left _ _) hl
  have h2 : CS < l := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hl
  have h3 : CD < l := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hl
  refine TameTaylorWilesSystems.Ad.as_of H (fun c h => hCA l H H h1 hfin hirr le_rfl ?_ c h) (fun c h => ?_)
    (hCS l H h2 hfin hirr)
  · exact fun g hg x hx => H.mul_mem (H.mul_mem hg hx) (H.inv_mem hg)
  · exact CocycleExtensionStep.coboundary_of_cocycle H (fun W _ _ _ hW ρ c' hc' => hCD l H h3 hfin hirr W hW ρ c' hc') c h

end AutomorphyLifting.Q

end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ClosureDimensionTranslation

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type}
  [Field K]

theorem limit_matrix_pi_mul (π : (∀ j, k j) →+* K) (g h : ∀ j, GL ι (k j)) :
    limitMatrix₃ π (g * h) = limitMatrix₃ π g * limitMatrix₃ π h := by
  ext i i'
  have e : (fun j => ((g * h) j).val i i') =
      ∑ l, (fun j => (g j).val i l) * (fun j => (h j).val l i') := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  simp only [limitMatrix₃, Matrix.of_apply, Matrix.mul_apply]
  rw [e, map_sum]
  simp only [map_mul]

theorem limit_matrix_pi_one (π : (∀ j, k j) →+* K) : limitMatrix₃ π (1 : ∀ j, GL ι (k j)) = 1 := by
  ext i i'
  by_cases h : i = i'
  · subst h
    have e : (fun j => ((1 : ∀ j, GL ι (k j)) j).val i i) = 1 := by
      funext j
      simp
    simp only [limitMatrix₃, Matrix.of_apply, e, map_one, Matrix.one_apply_eq]
  · have e : (fun j => ((1 : ∀ j, GL ι (k j)) j).val i i') = 0 := by
      funext j
      simp [h]
    simp only [limitMatrix₃, Matrix.of_apply, e, map_zero, Matrix.one_apply_ne h]

def seqLimitGL (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) : GL ι K :=
  ⟨limitMatrix₃ π g, limitMatrix₃ π g⁻¹, by rw [← limit_matrix_pi_mul, mul_inv_cancel, limit_matrix_pi_one],
    by rw [← limit_matrix_pi_mul, inv_mul_cancel, limit_matrix_pi_one]⟩

theorem seqLimitGL_mul (π : (∀ j, k j) →+* K) (g h : ∀ j, GL ι (k j)) :
    seqLimitGL π (g * h) = seqLimitGL π g * seqLimitGL π h := Units.ext (limit_matrix_pi_mul π g h)

theorem seqLimitGL_one (π : (∀ j, k j) →+* K) : seqLimitGL π (1 : ∀ j, GL ι (k j)) = 1 :=
  Units.ext (limit_matrix_pi_one π)

theorem seqLimitGL_inv (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) :
    seqLimitGL π g⁻¹ = (seqLimitGL π g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← seqLimitGL_mul, inv_mul_cancel, seqLimitGL_one]

theorem coord_seqLimitGL (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) :
    (fun ij : ι × ι => (seqLimitGL π g).val ij.1 ij.2) =
      LarsenPinkRootElements.LarsenPinkInequality₂.lv π (fun j ij => (g j).val ij.1 ij.2) := rfl

theorem coord_inj {F : Type} [Field F] {x y : GL ι F}
    (h : (fun ij : ι × ι => x.val ij.1 ij.2) = fun ij => y.val ij.1 ij.2) : x = y :=
  Units.ext (by ext i i'; exact congrFun h (i, i'))

variable {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

theorem seqLimitGL_mem_upGrp_iff (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) (g : ∀ j, GL ι (k j)) :
    seqLimitGL π g ∈ upGrp U π S ↔ ∀ᶠ j in (U : Filter ℕ), g j ∈ S j := by
  rw [upGrp, Set.mem_ofPred_eq, coord_seqLimitGL, LarsenPinkRootElements.LarsenPinkInequality₂.mem_st h]
  refine eventually_congr (Eventually.of_forall fun j => ⟨?_, fun hg => ⟨g j, hg, rfl⟩⟩)
  rintro ⟨x, hx, e⟩
  rwa [← coord_inj e]

theorem exists_lim (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) {x : GL ι K}
    (hx : x ∈ upGrp U π S) : ∃ g : ∀ j, GL ι (k j), (∀ᶠ j in (U : Filter ℕ), g j ∈ S j) ∧
      x = seqLimitGL π g := by
  obtain ⟨a, ha, e⟩ := hx
  have hy : ∀ j, ∃ y : GL ι (k j), a j ∈ coordS (S j) →
      y ∈ S j ∧ (fun ij : ι × ι => y.val ij.1 ij.2) = a j := by
    intro j
    by_cases h1 : a j ∈ coordS (S j)
    · obtain ⟨y, hy, e⟩ := h1
      exact ⟨y, fun _ => ⟨hy, e⟩⟩
    · exact ⟨1, fun h2 => (h1 h2).elim⟩
  choose g hg using hy
  refine ⟨g, ha.mono fun j hj => (hg j hj).1, coord_inj ?_⟩
  rw [e, coord_seqLimitGL]
  exact (LarsenPinkRootElements.LarsenPinkInequality₂.ultralimitVec_eq_iff h _ _).2 (ha.mono fun j hj => ((hg j hj).2).symm)
end

theorem ev_all (U : Ultrafilter ℕ) {F : ℕ → Type} (d : ∀ j, F j) (R : ∀ j, F j → Prop)
    (h : ∀ g : ∀ j, F j, ∀ᶠ j in (U : Filter ℕ), R j (g j)) :
    ∀ᶠ j in (U : Filter ℕ), ∀ x, R j x := by
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  have hx : ∀ j, ∃ x : F j, (¬ ∀ x, R j x) → ¬ R j x := by
    intro j
    by_cases h1 : ∀ x, R j x
    · exact ⟨d j, fun h2 => (h2 h1).elim⟩
    · push Not at h1
      obtain ⟨x, hx⟩ := h1
      exact ⟨x, fun _ => hx⟩
  choose g hg using hx
  obtain ⟨j, h1, h2⟩ := (hc.and (h g)).exists
  exact hg j h1 h2

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem exists_finite_equations_of_closed_subgroup (N : Subgroup (GL ι K)) (hc : zClosure (N : Set (GL ι K)) = N) :
    ∃ T : Finset (MvPolynomial (ι × ι) K), ∀ h : GL ι K,
      h ∈ N ↔ ∀ P ∈ T, eval (fun ij : ι × ι => h.val ij.1 ij.2) P = 0 := by
  let I : Ideal (MvPolynomial (ι × ι) K) :=
    { carrier := {P | ∀ s ∈ (N : Set (GL ι K)), evalAt s.val P = 0}
      add_mem' := fun {a b} ha hb s hs => by
        have h1 := ha s hs
        have h2 := hb s hs
        simp only [evalAt] at h1 h2 ⊢
        rw [map_add, h1, h2, add_zero]
      zero_mem' := fun s _ => by simp [evalAt]
      smul_mem' := fun c x hx s hs => by
        have h1 := hx s hs
        simp only [evalAt] at h1 ⊢
        rw [smul_eq_mul, map_mul, h1, mul_zero] }
  obtain ⟨T, hT⟩ := (inferInstance : IsNoetherianRing (MvPolynomial (ι × ι) K)).noetherian I
  refine ⟨T, fun h => ⟨fun hh P hP => ?_, fun hh => ?_⟩⟩
  · have hI : P ∈ I := by
      rw [← hT]
      exact Submodule.subset_span hP
    exact hI h hh
  · have hle : I ≤ RingHom.ker (eval (fun ij : ι × ι => h.val ij.1 ij.2)) := by
      rw [← hT]
      exact Submodule.span_le.2 fun P hP => RingHom.mem_ker.2 (hh P hP)
    have hm : h ∈ zClosure (N : Set (GL ι K)) := fun P hP => hle hP
    rw [hc] at hm
    exact hm

def IsConjStableSubgroupSet (H : Subgroup (GL ι K)) (A : Set (GL ι K)) : Prop :=
  1 ∈ A ∧ (∀ p : GL ι K × GL ι K, p.1 ∈ A → p.2 ∈ A → p.1 * p.2 ∈ A) ∧
    (∀ x : GL ι K, x ∈ A → x⁻¹ ∈ A) ∧
    ∀ p : GL ι K × GL ι K, p.1 ∈ H → p.2 ∈ A → p.1 * p.2 * p.1⁻¹ ∈ A

theorem exists_sub (H : Subgroup (GL ι K)) (A : Set (GL ι K)) :
    ∃ D : Subgroup (GL ι K), D ≤ H ∧ NormalisesSet (H : Set (GL ι K)) (D : Set (GL ι K)) ∧
      (IsConjStableSubgroupSet H A → ∀ x, x ∈ D ↔ x ∈ H ∧ x ∈ A) := by
  by_cases h : IsConjStableSubgroupSet H A
  · obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨{ carrier := {x | x ∈ H ∧ x ∈ A}
              mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, h2 (a, b) ha.2 hb.2⟩
              one_mem' := ⟨H.one_mem, h1⟩
              inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, h3 a ha.2⟩ }, fun x hx => hx.1,
      fun g hg x hx => ⟨H.mul_mem (H.mul_mem hg hx.1) (H.inv_mem hg), h4 (g, x) hg hx.2⟩,
      fun _ x => Iff.rfl⟩
  · refine ⟨⊥, bot_le, fun g _ x hx => ?_, fun h' => (h h').elim⟩
    have hx1 : x = 1 := hx
    subst hx1
    simp
end

end ClosureDimensionTranslation

theorem propX3 : PropX3 := by
  intro ι _ _ k _ K _ _ U π G N hUP hc hN
  have hu := hUP.up
  obtain ⟨T, hT⟩ := ClosureDimensionTranslation.exists_finite_equations_of_closed_subgroup N hc
  obtain ⟨z, hz⟩ := LarsenPinkRootElements.LarsenPinkInequality₂.zeros_int hu T
  obtain ⟨A, hA⟩ : ∃ A : ∀ j, Set (GL ι (k j)), ∀ g : ∀ j, GL ι (k j),
      ClosureDimensionTranslation.seqLimitGL π g ∈ N ↔ ∀ᶠ j in (U : Filter ℕ), g j ∈ A j :=
    ⟨fun j => {x | (fun ij : ι × ι => x.val ij.1 ij.2) ∈ z j}, fun g => by
      rw [hT]
      exact hz _⟩
  have hone : ∀ᶠ j in (U : Filter ℕ), (1 : GL ι (k j)) ∈ A j :=
    (hA 1).1 (by rw [ClosureDimensionTranslation.seqLimitGL_one]; exact N.one_mem)
  have hmul : ∀ᶠ j in (U : Filter ℕ), ∀ p : GL ι (k j) × GL ι (k j),
      p.1 ∈ A j → p.2 ∈ A j → p.1 * p.2 ∈ A j := by
    refine ClosureDimensionTranslation.ev_all U (F := fun j => GL ι (k j) × GL ι (k j)) (fun _ => (1, 1)) _ fun p => ?_
    rw [Ultrafilter.eventually_imp]
    intro h1
    rw [Ultrafilter.eventually_imp]
    intro h2
    have h3 := N.mul_mem ((hA (fun j => (p j).1)).2 h1) ((hA (fun j => (p j).2)).2 h2)
    rw [← ClosureDimensionTranslation.seqLimitGL_mul] at h3
    exact (hA _).1 h3
  have hinv : ∀ᶠ j in (U : Filter ℕ), ∀ x : GL ι (k j), x ∈ A j → x⁻¹ ∈ A j := by
    refine ClosureDimensionTranslation.ev_all U (F := fun j => GL ι (k j)) (fun _ => 1) _ fun g => ?_
    rw [Ultrafilter.eventually_imp]
    intro h1
    have h3 := N.inv_mem ((hA g).2 h1)
    rw [← ClosureDimensionTranslation.seqLimitGL_inv] at h3
    exact (hA _).1 h3
  have hcj : ∀ᶠ j in (U : Filter ℕ), ∀ p : GL ι (k j) × GL ι (k j),
      p.1 ∈ G j → p.2 ∈ A j → p.1 * p.2 * p.1⁻¹ ∈ A j := by
    refine ClosureDimensionTranslation.ev_all U (F := fun j => GL ι (k j) × GL ι (k j)) (fun _ => (1, 1)) _ fun p => ?_
    rw [Ultrafilter.eventually_imp]
    intro h1
    rw [Ultrafilter.eventually_imp]
    intro h2
    have h3 := hN _ ((ClosureDimensionTranslation.seqLimitGL_mem_upGrp_iff hu (fun j => (G j : Set (GL ι (k j)))) (fun j => (p j).1)).2 h1)
      _ ((hA (fun j => (p j).2)).2 h2)
    rw [← ClosureDimensionTranslation.seqLimitGL_inv, ← ClosureDimensionTranslation.seqLimitGL_mul, ← ClosureDimensionTranslation.seqLimitGL_mul] at h3
    exact (hA _).1 h3
  have hgood : ∀ᶠ j in (U : Filter ℕ), ClosureDimensionTranslation.IsConjStableSubgroupSet (G j) (A j) := by
    filter_upwards [hone, hmul, hinv, hcj] with j h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  choose D hD1 hD2 hD3 using fun j => ClosureDimensionTranslation.exists_sub (G j) (A j)
  refine ⟨D, fun j => ⟨hD1 j, hD2 j⟩, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨g, hg, rfl⟩ := ClosureDimensionTranslation.exists_lim hu _ hx
    have hb : ∀ᶠ j in (U : Filter ℕ), g j ∈ G j ∧ g j ∈ A j := by
      filter_upwards [hg, hgood] with j h1 h2
      exact (hD3 j h2 _).1 h1
    exact ⟨(ClosureDimensionTranslation.seqLimitGL_mem_upGrp_iff hu _ g).2 (hb.mono fun j h => h.1), (hA g).2 (hb.mono fun j h => h.2)⟩
  · rintro ⟨hx, hxN⟩
    obtain ⟨g, hg, rfl⟩ := ClosureDimensionTranslation.exists_lim hu _ hx
    refine (ClosureDimensionTranslation.seqLimitGL_mem_upGrp_iff hu _ g).2 ?_
    filter_upwards [hg, (hA g).1 hxN, hgood] with j h1 h2 h3
    exact (hD3 j h3 _).2 ⟨h1, h2⟩

end AutomorphyLifting.Q

end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q
namespace MatrixCoordinateLift
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]
  {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

def matrixOfCoordinates₂ {F : Type} (w : ι × ι → F) : Matrix ι ι F := Matrix.of fun i j => w (i, j)
def coordsOfMatrix {F : Type} (g : Matrix ι ι F) : ι × ι → F := fun ij => g ij.1 ij.2

theorem matrixOfCoordinates₂_coordsOfMatrix {F : Type} (g : Matrix ι ι F) : matrixOfCoordinates₂ (coordsOfMatrix g) = g := rfl

theorem coordsOfMatrix_inj {F : Type} : Function.Injective (coordsOfMatrix : Matrix ι ι F → _) :=
  Function.LeftInverse.injective matrixOfCoordinates₂_coordsOfMatrix

def limMat (π : (∀ j, k j) →+* K) (a : ∀ j, Matrix ι ι (k j)) : Matrix ι ι K :=
  Matrix.of fun i i' => π fun j => a j i i'

theorem limMat_mul (a b : ∀ j, Matrix ι ι (k j)) :
    limMat π (fun n => a n * b n) = limMat π a * limMat π b := by
  ext i j
  simp only [limMat, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  congr 1
  funext n
  simp

def sandwichPolyMap (γ : Matrix ι ι K) : ι × ι → MvPolynomial ((ι × ι) ⊕ (ι × ι)) K :=
  coordsOfMatrix (matrixOfCoordinates₂ (fun s => X (Sum.inl s)) * γ.map C * matrixOfCoordinates₂ fun s => X (Sum.inr s))

theorem pmap_sandwichPolyMap (γ : Matrix ι ι K) (w : (ι × ι) ⊕ (ι × ι) → K) :
    LarsenPinkRootElements.pmap (sandwichPolyMap γ) w = coordsOfMatrix (matrixOfCoordinates₂ (w ∘ Sum.inl) * γ * matrixOfCoordinates₂ (w ∘ Sum.inr)) := by
  funext s
  simp [LarsenPinkRootElements.pmap, sandwichPolyMap, coordsOfMatrix, matrixOfCoordinates₂, Matrix.mul_apply]

theorem admissible_sandwichPolyMap (G : ∀ j, Subgroup (GL ι (k j))) (a : ∀ j, GL ι (k j)) (ha : ∀ j, a j ∈ G j) :
    LarsenPinkRootElements.LarsenPinkInequality₂.Adm π (coordsG G) (sandwichPolyMap (limMat π fun n => (a n).val))
      fun n w => coordsOfMatrix (matrixOfCoordinates₂ (w ∘ Sum.inl) * (a n).val * matrixOfCoordinates₂ (w ∘ Sum.inr)) where
  lim b := by
    rw [pmap_sandwichPolyMap]
    change coordsOfMatrix (limMat π (fun n => matrixOfCoordinates₂ (b n ∘ Sum.inl)) * limMat π (fun n => (a n).val) *
      limMat π fun n => matrixOfCoordinates₂ (b n ∘ Sum.inr)) = _
    rw [← limMat_mul, ← limMat_mul]
    rfl
  maps n w := by
    rintro ⟨⟨x, hx, e1⟩, y, hy, e2⟩
    refine ⟨x * a n * y, mul_mem (mul_mem hx (ha n)) hy, ?_⟩
    rw [← e1, ← e2]
    rfl
  inj n w := by
    rintro ⟨⟨x, hx, e1⟩, -⟩ v - e e'
    have e4 := coordsOfMatrix_inj e
    have e6 : matrixOfCoordinates₂ (w ∘ Sum.inl) = x.val := by rw [← e1]; rfl
    have e7 : matrixOfCoordinates₂ (v ∘ Sum.inl) = x.val := by rw [← e', e6]
    rw [e6, e7, mul_assoc, mul_assoc] at e4
    have e8 : matrixOfCoordinates₂ (w ∘ Sum.inr) = matrixOfCoordinates₂ (v ∘ Sum.inr) :=
      (Units.mul_right_inj (a n)).1 ((Units.mul_right_inj x).1 e4)
    have e5 : w ∘ Sum.inr = v ∘ Sum.inr := congrArg coordsOfMatrix e8
    rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr v, e', e5]

theorem exists_limMat_eq_of_mem_upGrp (hU : LarsenPinkRootElements.IsUltraproduct U π) (G : ∀ j, Subgroup (GL ι (k j))) (g : GL ι K)
    (hg : g ∈ upGrp U π fun j => (G j : Set (GL ι (k j)))) :
    ∃ a : ∀ j, GL ι (k j), (∀ j, a j ∈ G j) ∧ limMat π (fun n => (a n).val) = g.val := by
  obtain ⟨b, hb, e⟩ := hg
  have : ∀ n, ∃ x : GL ι (k n), x ∈ G n ∧ (b n ∈ coordS (G n : Set (GL ι (k n))) →
      coordsOfMatrix x.val = b n) := by
    intro n
    by_cases hc : b n ∈ coordS (G n : Set (GL ι (k n)))
    · obtain ⟨x, hx, ex⟩ := hc
      exact ⟨x, hx, fun _ => ex⟩
    · exact ⟨1, one_mem _, fun x => (hc x).elim⟩
  choose a ha ea using this
  refine ⟨a, ha, ?_⟩
  have e1 : LarsenPinkRootElements.LarsenPinkInequality₂.lv π (fun n => coordsOfMatrix (a n).val) = LarsenPinkRootElements.LarsenPinkInequality₂.lv π b :=
    (LarsenPinkRootElements.LarsenPinkInequality₂.ultralimitVec_eq_iff hU _ _).2 (hb.mono fun n x => ea n x)
  have e2 := e1.trans e.symm
  ext i j
  exact congrFun e2 (i, j)

theorem coord_subset (X : ∀ j, Set (GL ι (k j))) (g : GL ι K) :
    coordS (upGrp U π X * {g} * upGrp U π X) ⊆
      LarsenPinkRootElements.pmap (sandwichPolyMap g.val) '' LarsenPinkRootElements.productSet (stGrp U π X) (stGrp U π X) := by
  rintro _ ⟨_, ⟨_, ⟨x, hx, _, rfl, rfl⟩, y, hy, rfl⟩, rfl⟩
  refine ⟨Sum.elim (coordsOfMatrix x.val) (coordsOfMatrix y.val), ⟨hx, hy⟩, ?_⟩
  rw [pmap_sandwichPolyMap]
  rfl

end MatrixCoordinateLift

open MatrixCoordinateLift in
theorem propX1 : PropX1 := by
  intro ι _ _ k _ K _ _ U π G hU ρ η ε a X hρ hη hε l1 l2 HB HC hXG hi hd hnd hnL g hg
  by_contra hc
  have hG : LarsenPinkRootElements.Geo K := LarsenPinkRootElements.geoT K
  have hN := hU.big
  have hup := hU.up
  have hf : ∀ n, (coordsG G n).Finite := fun n => by
    have := hU.fin n
    exact (Set.toFinite (G n : Set (GL ι (k n)))).image _
  obtain ⟨b, hb, eb⟩ := exists_limMat_eq_of_mem_upGrp hup G g hg
  have ad := admissible_sandwichPolyMap (π := π) G b hb
  rw [eb] at ad
  have hi' : LarsenPinkRootElements.Irr (LarsenPinkRootElements.LarsenPinkInequality₂.st U π fun j => coordS (X j)) := hi
  have hd' : LarsenPinkRootElements.DimLt (LarsenPinkRootElements.LarsenPinkInequality₂.st U π fun j => coordS (X j)) (a + 1) := hd
  have hYG : ∀ n, coordS (X n) ⊆ coordsG G n := fun n => Set.image_mono (hXG n)
  have p1 := hG.prod.1 _ _ hd' hd'
  have p2 := hG.prod.2 hi' hi'
  have hφ : ¬ LarsenPinkRootElements.DimLt (LarsenPinkRootElements.pmap (sandwichPolyMap g.val) '' LarsenPinkRootElements.productSet (LarsenPinkRootElements.LarsenPinkInequality₂.st U π fun j => coordS (X j))
      (LarsenPinkRootElements.LarsenPinkInequality₂.st U π fun j => coordS (X j))) (a + 1) :=
    fun x => hc (hG.mono (coord_subset X g) le_rfl x)
  rw [← LarsenPinkRootElements.LarsenPinkInequality₂.internalSet_productSet hup] at p1 p2 hφ
  obtain ⟨j, hj, h0, h1⟩ := LarsenPinkRootElements.LarsenPinkInequality₂.exact_dim hG (p2.1.image _) ((hG.image (sandwichPolyMap g.val)).1 _ p1)
  have haj : a < j := by
    by_contra hlt
    exact hφ (hG.mono le_rfl (by omega) h1)
  obtain ⟨i, hij⟩ : ∃ i, a + a = i + j := ⟨a + a - j, by omega⟩
  have hr : (a : ℝ) + a = i + j := by exact_mod_cast hij
  rw [hij] at p1
  have H0 : ∀ d : ℕ, LarsenPinkRootElements.LarsenPinkInequality₂.Bd U π (subgroupCardSeq G) (coordsG G) (d + 1) (0 + d * ρ) := fun d => by
    have := HB d
    rwa [show ρ * (d : ℝ) = 0 + d * ρ by ring] at this
  apply hnL
  apply LarsenPinkRootElements.LarsenPinkInequality₂.UltrafilterExponentLe.sq hN
  simp only [← LarsenPinkRootElements.LarsenPinkInequality₂.ncard_productSet]
  refine LarsenPinkRootElements.LarsenPinkInequality₂.step hG hup hN hf ad _ (fun n w hw => ⟨hYG n hw.1, hYG n hw.2⟩) p2 p1 h0 h1 (HC j haj)
    (HB i) (LarsenPinkRootElements.LarsenPinkInequality₂.pair hG hup hN hf hρ.le H0 (i + j)) ?_ ?_
  · have : ρ * ((a : ℝ) + a) = ρ * (i + j) := by rw [hr]
    nlinarith
  · push_cast
    rw [← hr]
    nlinarith

end AutomorphyLifting.Q

end
end
