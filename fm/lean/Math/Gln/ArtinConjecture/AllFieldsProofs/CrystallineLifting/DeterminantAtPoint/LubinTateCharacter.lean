import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeterminantAtPoint.UnramifiedCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.ArtinMapComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFieldsProofs.DeterminantAtPoint
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk PadicHodge
variable {p : ℕ} [Fact p.Prime] (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]

theorem isHodgeTateLocal_of_crystalline {H : Subgroup (Γ p)} {n : ℕ} {ρ : LRep p n} (h : Crys H ρ) : IsHodgeTateLocal H ρ :=
  (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ h)

theorem eq_of_hasHodgeTateWeights_singleton {H : Subgroup (Γ p)} {ρ : LRep p 1} {γ : Γ p} {a b : ℤ} (h : HasHT H ρ γ {a}) (k : HasHT H ρ γ {b}) : a = b :=
  Multiset.singleton_inj.1 (Multiset.ext.2 fun i => (h i).trans (k i).symm)

open Classical in
theorem exists_lt (δ₀ : Γ p) : ∃ (θ : (baseK 𝒦).H →ₜ* (Qp p)ˣ) (x : Qp p),
    (baseK 𝒦).IsCrysChar θ (fun γ => if ∀ a : 𝒦, (γ⁻¹ * δ₀) (a : Qp p) = a then 1 else 0) x ∧
    ∀ (w : weil 𝒦) (m : ℕ), deg w.1 = ((ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 * m : ℕ) : ℤ) →
      (θ (weilToGalois w) : Qp p) = (δ₀ ((recip w : 𝒦) : Qp p))⁻¹ * x ^ m := by
  let X := ClassFieldTheory₃.model 𝒦
  obtain ⟨π, ψ, f, u, ch, hψ, hq, hfr, hsg⟩ := LocalCoefficients.Gal.lt_char X.emb
  have c' := ch.gal δ₀
  have hl : ((p : CharactersWithLocalConditions.Zb) ∈ X.x.P) := (X.emb.1 _).2 (by
    push_cast
    rw [map_natCast]
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap']; exact Padic.norm_p_lt_one)
  have mem : ∀ g : (baseK 𝒦).H, g.1 ∈ PadicHodge.localGaloisComap IsAlgClosed.lift.toRingHom X.x.k X.x.P := fun g => by rw [X.eq]; exact g.2
  let φ : (baseK 𝒦).H →* (Qp p)ˣ := MonoidHom.mk' (fun g => (Units.mk0 _ (c'.ne (mem g)))⁻¹) fun a b => by
    refine inv_injective ?_
    rw [inv_inv, mul_inv, inv_inv, inv_inv]
    exact Units.ext (c'.mul _ (mem a) _ (mem b))
  let θ := ArtinAllFields.SL.Loc.Ch.mkChar φ (by
    simp only [φ, MonoidHom.mk'_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact (c'.cont.comp_continuous continuous_subtype_val mem).inv₀ fun g => c'.ne (mem g))
  have θv : ∀ g, (θ g : Qp p) = (δ₀ (X.e (ψ g.1)))⁻¹ := fun g => rfl
  have dW : ∀ (s : Γ p), s ∈ 𝒦.fixingSubgroup → ∀ n : ℕ, PadicHodge.Deg s 0 n → ∃ v : X.x.W, v.1 = PadicHodge.res IsAlgClosed.lift.toRingHom s ∧
      (f : ℤ) * WeilDeligneTheory.deg X.x.k X.x.P v.1 = -(n : ℤ) := fun s hs n d => by
    obtain ⟨m, e⟩ := LocalCoefficients.Gal.deg_W hl X.emb.1 (by rw [X.eq]; exact hs) d
    refine ⟨⟨_, m⟩, rfl, ?_⟩
    have p0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [hq, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ p0, ← zpow_natCast] at e
    have inj : Function.Injective fun i : ℤ => (p : Qp p) ^ i := fun a b h => by
      have := congrArg norm h
      simp only [norm_zpow] at this
      rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap', Padic.norm_p, inv_zpow', inv_zpow'] at this
      have := zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt).ne' this
      omega
    have := inj e
    push_cast at this ⊢
    omega
  obtain ⟨v, -, hd⟩ := dW _ (baseK 𝒦).frob.2 _ (baseK 𝒦).deg_frob
  have fpos := (baseK 𝒦).f_pos
  have f0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hd; omega
    · exact h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, WeilDeligneTheory.deg X.x.k X.x.P v.1 = -(k : ℤ) :=
    ⟨(-WeilDeligneTheory.deg X.x.k X.x.P v.1).toNat, by rw [Int.toNat_of_nonneg (by nlinarith)]; omega⟩
  have fk : ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 = f * k := by
    rw [hk] at hd; push_cast at hd; exact_mod_cast (by linarith : ((baseK 𝒦).f : ℤ) = (f : ℤ) * k)
  let c := δ₀ (X.e π)
  have root : EichlerShimuraIwahori.HasFrobeniusMatrix (baseK 𝒦).H ((baseK 𝒦).charRep θ) (baseK 𝒦).f (Matrix.scalar (Fin 1) (c ^ k)) := by
    refine ArtinAllFields.SL.Loc.Ch.filteredModule_diagonal (d := fun g _ => (θ g : Qp p)) (x := fun _ => c ^ k) (y := fun _ => LocalCoefficients.Gal.dT δ₀ u.1)
      (fun g => ?_) (fun _ => u.isUnit.map _) (fun _ g => ?_) fun _ => ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i; fin_cases j; simp [ArtinAllFields.SL.Loc.Ch.charRep_apply]
    · rw [θv, LocalCoefficients.Gal.tmap_dT_comm, show algClosureTensorMap (σB g.1) u.1 = _ from hsg g.1 (mem g), LocalCoefficients.Gal.dT_smul_eq_semilinear, inv_smul_smul₀ (c'.ne (mem g))]
    · have := LocalCoefficients.Gal.fr_per hfr 0 k
      simp only [zero_add, ← fk, LocalCoefficients.Gal.fr, pow_zero, AlgHom.one_apply] at this
      rw [← AlgHom.coe_pow, show (algClosureTensorMap φB ^ (baseK 𝒦).f) (LocalCoefficients.Gal.dT δ₀ u.1) = _ from LocalCoefficients.Gal.fr_dT_comm δ₀ _ u.1]
      erw [this]
      rw [LocalCoefficients.Gal.dT_smul_eq_semilinear, map_pow]
  have crys : Crys (baseK 𝒦).H ((baseK 𝒦).charRep θ) := ⟨ArtinAllFields.SL.Loc.Ch.isRepL_charRep θ, root.imp fun _ => And.left⟩
  have hw : ∀ γ, ∃ a : ℤ, (baseK 𝒦).weight θ γ = a := fun γ => by
    obtain ⟨a, -, -, h⟩ := ArtinAllFields.SL.Loc.Ch.exists_weight crys γ
    exact ⟨a, ArtinAllFields.SL.Loc.Base.weight_eq h⟩
  choose a ha using hw
  have cc : (baseK 𝒦).IsCrysChar θ a (c ^ k) := ⟨root, ha⟩
  have ea : a = fun γ => if ∀ a : 𝒦, (γ⁻¹ * δ₀) (a : Qp p) = a then 1 else 0 := by
    funext γ
    have h1 := cc.inv.hasHodgeTateWeights_charRep_of_isCrysChar γ
    have h2 := PeriodModule.OpenSubgroupDecompositionGroup.htC X.emb ch (PeriodModule.OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia hψ) δ₀ γ (ρ := (baseK 𝒦).charRep θ⁻¹)
      (by rw [X.eq]; exact isHodgeTateLocal_of_crystalline cc.inv.crys) fun g hg => by
        have := ArtinAllFields.SL.Loc.Ch.charRep_apply (F := baseK 𝒦) θ⁻¹ ⟨g, X.eq.le hg⟩
        rw [this]
        exact (Units.val_inv_eq_inv_val _).trans ((congrArg Inv.inv (θv _)).trans (inv_inv _))
    rw [X.eq] at h2
    have := eq_of_hasHodgeTateWeights_singleton h1 h2
    have q : (∀ a : X.x.K, (γ⁻¹ * δ₀) (X.e a) = X.e a) ↔ ∀ a : 𝒦, (γ⁻¹ * δ₀) (a : Qp p) = a :=
      X.E.surjective.forall (p := fun a : 𝒦 => (γ⁻¹ * δ₀) (a : Qp p) = a) |>.symm
    rw [Pi.neg_apply] at this
    by_cases h : ∀ a : 𝒦, (γ⁻¹ * δ₀) (a : Qp p) = a
    · rw [if_pos (q.2 h)] at this; rw [if_pos h]; omega
    · rw [if_neg (mt q.1 h)] at this; rw [if_neg h]; omega
  refine ⟨θ, c ^ k, ea ▸ cc, fun w m hm => ?_⟩
  obtain ⟨v', hv, hd'⟩ := dW _ (weilToGalois w).2 _ ((deg_iff _ (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 * m)).2 ((exists_weil_iff _ _).1 ⟨w.1, rfl, hm⟩))
  obtain ⟨v₁, hv₁, he⟩ := X.artin_eq_iff.1 (WeilDegreesDigits.spec w).1
  obtain rfl : v₁ = v' := Subtype.ext (hv₁.trans hv.symm)
  have dv : WeilDeligneTheory.deg X.x.k X.x.P v₁.1 = -((k * m : ℕ) : ℤ) := by
    refine mul_left_cancel₀ (a := (f : ℤ)) (by omega) ?_
    rw [hd', fk]; push_cast; ring
  rw [θv, hψ _ v₁ hv, dv, map_mul, map_mul, mul_inv, ← he, zpow_neg, zpow_natCast, map_inv₀, map_inv₀, inv_inv, map_pow, map_pow, pow_mul]

end ArtinAllFieldsProofs.DeterminantAtPoint
