import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.OnePlace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Reciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaussSum
noncomputable section
namespace ArtinSoluble.L.Fam.Scal
open Filter Topology Ultra
open Loc (integerWeights)
open scoped Nat
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_ball {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {δ : ℕ → Chars G ℂ_[p]} {δ₀ : Chars G ℂ_[p]}
    (h : ∀ g, Tendsto (fun i => (δ i g : ℂ_[p])) atTop (𝓝 (δ₀ g))) : ∃ r < 1, ∀ i, δ i ∈ Chars.ball ℂ_[p] .univ r := by
  obtain ⟨s, d⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  have : ∀ g ∈ s, ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i, ‖(δ i g : ℂ_[p]) - 1‖ ≤ r := fun g _ => by
    obtain ⟨a, m, k⟩ := ((h g).sub_const 1).norm.isCompact_insert_range.exists_isGreatest (Set.insert_nonempty _ _)
    have : a < 1 := by obtain rfl | ⟨i, rfl⟩ := m <;> exact Chars.norm_sub_one_lt (p := p) _ _
    exact (eventually_ge_nhds this).mono fun r l i => (k (.inr ⟨i, rfl⟩)).trans l
  obtain ⟨r, r1, r0, k⟩ := ((eventually_ge_nhds one_pos).and (s.eventually_all.2 this)).exists_lt
  exact ⟨r, r1, fun i => (Chars.ball_of_dense r0 r1 d).le fun g m => k g m i⟩

theorem eq_one_of_sq {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (odd : p ≠ 2) (δ : Chars G ℂ_[p]) {g} (h : g * g = 1) : δ g = 1 := by
  refine Units.ext ((mul_self_eq_one_iff.1 (by rw [← Units.val_mul, ← map_mul, h, map_one, Units.val_one])).resolve_right fun e =>
    (Chars.norm_sub_one_lt (p := p) δ g).ne ?_)
  rw [e, show (-1 - 1 : ℂ_[p]) = -algebraMap ℚ_[p] _ (2 : ℕ) by rw [map_natCast]; norm_num, norm_neg, norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes hp.out Nat.prime_two).2 odd

theorem root_near {x : ℂ_[p]} {n : ℕ} (h : x ^ p ^ n = 1) : ‖x - 1‖ < 1 := ArtinSoluble.C.GaussSum.norm_sub_one_lt Z.norm_p_lt_one h

theorem half_fac {a : ℂ_[p]ˣ} (f : IsOfFinOrder a) : ∀ᶠ j in atTop, a ^ (j ! / 2) = 1 := (eventually_ge_atTop _).mono fun _ h =>
  orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_div_of_mul_dvd (Nat.dvd_factorial (mul_pos two_pos f.orderOf_pos) h))

theorem half_fac_all {a : ℕ → ℂ_[p]ˣ} {b} (f : ∀ i, IsOfFinOrder (a i)) (g : IsOfFinOrder b) (h : Tendsto a atTop (𝓝 b)) :
    ∀ᶠ j in atTop, ∀ i, a i ^ (j ! / 2) = 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((mul_inv_cancel b ▸ h.mul_const b⁻¹).eventually Hecke.eventually_root)
  filter_upwards [half_fac g, (Set.finite_Iio N).eventually_all.2 fun i _ => half_fac (f i)] with j x y i
  exact (lt_or_ge i N).elim (y i) fun l => by rwa [mul_inv_eq_one.1 (hN i l ((f i).mul g.inv))]

variable (B : Base p) [IsIso B] {W : Basic} {V : Values B W} {L : LimitField p} [B.Over L.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel L.toSubgroup S)] {ν ϰ χ : Ch L} {χ' : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ}

theorem comp_mul (g) (χ ψ : Ch L) : B.comp g (χ * ψ) = B.comp g χ * B.comp g ψ := ContinuousMonoidHom.ext fun u => by
  simp only [B.comp_apply, ContinuousMonoidHom.mul_apply]
theorem comp_fin (g) (h : IsOfFinOrder χ) : IsOfFinOrder (B.comp g χ) := (MonoidHom.mk' _ (comp_mul B (L := L) g)).isOfFinOrder h
theorem tw_apply (δ : Chars (Cl L.toSubgroup S) ℂ_[p]) (g) : tw ν δ g = ν g * δ (toCl _ S g) := rfl
theorem tw_one (δ : Chars (Cl L.toSubgroup S) ℂ_[p]) (g) : tw 1 δ g = δ (toCl _ S g) := one_mul _
theorem tw_eq (δ : Chars (Cl L.toSubgroup S) ℂ_[p]) : tw ν δ = ν * tw 1 δ := by rw [tw, tw, one_mul]
theorem tw_mul (θ δ : Chars (Cl L.toSubgroup S) ℂ_[p]) : tw ν (θ * δ) = tw 1 θ * tw ν δ := ContinuousMonoidHom.ext fun g => by
  rw [ContinuousMonoidHom.mul_apply, tw_one, tw_apply, tw_apply, mul_left_comm]; rfl

def al : Ch L →* ℂ_[p]ˣ := .mk' (fun χ => ∏ v : B.PrimesAboveP L, B.comp v.emb χ (Values.pUnit _)) fun _ _ => by
  simp only [comp_mul, ContinuousMonoidHom.mul_apply, Finset.prod_mul_distrib]
theorem auxMap_apply_formula : al B χ = ∏ v : B.PrimesAboveP L, B.comp v.emb χ (Values.pUnit _) := rfl

theorem al_eq_one_of_unramifiedOutside (h : Z.UnrOut (pPlaces p) χ) : al B χ = 1 := Hecke.prod_mem_closed B χ (V := ⊥) isClosed_singleton h

theorem al_tw_theta_eq_one (z : Roots p ℂ_[p]) (n) : al B (tw 1 ((edge B L S).θ z n)) = 1 := al_eq_one_of_unramifiedOutside B fun w h g m => by
  simp [tw_one, Edge.θ_apply, Base.HasEll.ellOn_apply, B.ell_unr h m]

theorem scal_eq (t n) : V.scal t ϰ n χ =
    (∏ v : B.PrimesAboveP L, u0 V t (B.comp v.emb ϰ) n (B.comp v.emb χ)) * ((al B ϰ * al B χ ^ W.N) ^ (n / 2)).1 := by
  simp only [auxMap_apply_formula, ← Finset.prod_pow, ← Finset.prod_mul_distrib, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [u0, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, ← Units.val_pow_eq_pow_val, div_mul_cancel₀ _ (Units.ne_zero _)]

theorem loc_artin_mem_inertia (g) {u : (B.fld L g)ˣ} (h : ‖u.1‖ = 1) : (B.loc L g (art _ u)).1 ∈ (B.place g).I :=
  B.dec_mem_I.2 (hasDeg_artinMap (by rw [h, one_pow, pow_zero]))

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : L.toSubgroup →ₜ* G) [B.HasEll π] (g : 𝔾 p)

theorem ell_comp (u : (B.fld L g)ˣ) (h : ‖u.1‖ = 1) : ((B.edge π).ℓ (B.comp g π u)).toAdd = (B.sign g : ℤ) * Vec.logNorm u.1 := by
  have := ((ClassFieldTheory₃.Model.val_eq (cyclotomicCharacter_artinMap u)).2 0).1 (by rw [ClassFieldTheory₃.norm_norm, h, one_pow, pow_zero])
  rw [B.edge_ℓ, B.comp_apply, Base.HasEll.ellOn_apply, toAdd_ofAdd, B.ell_inertia (loc_artin_mem_inertia B g h), B.coe_loc, B.eps_dec, cyclotomicCharacter_artinMap, this]
  simp [Units.smul_def, Vec.logNorm]

def site : Vec.Site (B.fld L g) (B.edge π) where
  π := B.comp g π
  mem u h := by
    rw [B.edge_D, B.comp_apply]
    exact Subgroup.mem_iSup_of_mem (B.place g) (Subgroup.mem_iSup_of_mem (B.place_mem g) ⟨_, loc_artin_mem_inertia B g h, rfl⟩)
  ker u h := by rw [← toAdd_eq_zero, ell_comp B π g u h]; simp
end

variable {B}

def glob (v : B.PrimesAboveP L) (σ : Emb p v.K) : 𝔾 p := B.dec₀ (ArtinSoluble.C.Rec.ClassFieldTheory₂.embeddingOfGalois_surjective σ).choose * v.emb
theorem glob_spec (v : B.PrimesAboveP L) (σ : Emb p v.K) : ∃ s : PadicAbsoluteGaloisGroup₂ p, s.toAlgHom.comp v.K.val = σ ∧ glob v σ = B.dec₀ s * v.emb :=
  ⟨_, (ArtinSoluble.C.Rec.ClassFieldTheory₂.embeddingOfGalois_surjective σ).choose_spec, rfl⟩

theorem glob_mem {v : B.PrimesAboveP L} {σ : Emb p v.K} {t} : toAbsoluteGalois p (glob v σ) ∈ type B t ↔ side σ = t := by
  obtain ⟨s, rfl, e⟩ := glob_spec v σ
  rw [e, B.side_eq v.emb_mem]
  exact Eq.congr_left (by simp [Base.side, B.mem_E₀])

theorem isAlg (h : IsLift B χ χ' k) (g : 𝔾 p) : Loc.IsAlg (B.comp g χ) ∧
    ∀ s : PadicAbsoluteGaloisGroup₂ p, integerWeights (B.comp g χ) (s.toAlgHom.comp (B.fld L g).val) = k (toAbsoluteGalois p (B.dec₀ s * g)) := by
  have e := fun s => (congrArg (Function.invFun (Int.cast : ℤ → ℂ_[p])) (h.wt_comp g s)).trans (Function.leftInverse_invFun Int.cast_injective _)
  exact ⟨ArtinSoluble.C.Rec.ClassFieldTheory₂.embeddingOfGalois_surjective.forall.2 fun s => (h.wt_comp g s).trans (congrArg _ (e s).symm), e⟩

theorem wts_comp_eq_of_isLift (h : IsLift B χ χ' k) (v : B.PrimesAboveP L) : integerWeights (B.comp v.emb χ) = fun σ => k (toAbsoluteGalois p (glob v σ)) := funext fun σ => by
  obtain ⟨s, rfl, e⟩ := glob_spec v σ
  rw [e, (isAlg h _).2]

variable (S) in
theorem far_good (h : V.IsNormalisedByLocalModel) (hϰ : IsFix ϰ) (hν : IsFix ν) : (edge B L S).Far fun n δ => ∀ (v : B.PrimesAboveP L) (z : Roots p ℂ_[p]) χ' k,
    IsLift B (tw ν ((edge B L S).θ z n * δ)) χ' k → ∃ η : ℤ_[p], (z = V.z → η = (B.sign v.emb : ℤ)) ∧
      Good V (B.comp v.emb ϰ) n η (B.comp v.emb (tw ν ((edge B L S).θ z n * δ))) := by
  refine (Edge.far_iff _).2 (eventually_all.2 fun v => ?_)
  obtain ⟨𝔈, ex, g⟩ := eventually_good h (comp_fin B v.emb hϰ.fin)
  have pro : ∀ u : v.Kˣ, ‖u.1‖ = 1 → ‖(B.comp v.emb ν u : ℂ_[p]) - 1‖ < 1 := fun u m => hν.inertia.elim fun e h =>
    root_near (show (B.comp v.emb ν u : ℂ_[p]) ^ p ^ e = 1 from congrArg Units.val (h _ _ (loc_artin_mem_inertia B v.emb m)))
  have := (site B (toCl L.toSubgroup S) v.emb).far_of (C := ℂ_[p]) (Units.map (Int.castRingHom ℤ_[p]).toMonoidHom (B.sign v.emb))
    (fun u h => (ell_comp B _ _ u h).trans (by simp)) (((far_mul (comp_fin B v.emb hν.fin) pro g).prod_inl _).filter_mono inf_le_left)
  filter_upwards [(Edge.far_iff _).1 this] with x g z χ' k l
  obtain ⟨η, e1, e⟩ : ∃ η : ℤ_[p]ˣ, (z = V.z → η = 1) ∧
      ∀ x : ℚ_[p], (z.e (.ofAdd x) : ℂ_[p]) = algebraMap ℂ_[p] ℂ_[p] (Vec.ex 𝔈 (((η : ℤ_[p]) : ℚ_[p]) * x)) := by
    by_cases q : z = V.z
    · exact ⟨1, by simp [q, ex]⟩
    · exact (Vec.exists_unit_roots 𝔈 z).imp fun _ h => ⟨(absurd · q), h⟩
  obtain ⟨_, i⟩ := exists_isLift B hν.fin.inv
  replace l := i.mul l
  rw [tw_eq, inv_mul_cancel_left] at l
  rw [tw_eq, comp_mul]
  exact ⟨_, fun q => by simp [e1 q], g z η e _ (isAlg l _).1 fun u _ => congrArg Units.val (tw_one _ _).symm⟩

variable (B L) in
theorem sum_sign : ∑ v : B.PrimesAboveP L, (B.sign v.emb * Module.finrank ℚ_[p] v.K : ℤ) = 0 := by
  classical
  obtain ⟨e, he⟩ := B.exists_embEquiv L
  have := Fintype.ofEquiv _ e
  have mul : ∀ a b, B.sign (a * b) = B.sign a * B.sign b := fun a b => by
    have : a * b ∈ B.LimitFieldOfE ↔ (a ∈ B.LimitFieldOfE ↔ b ∈ B.LimitFieldOfE) := Subgroup.mul_mem_iff_of_index_two B.index_EL_eq_two
    by_cases x : a ∈ B.LimitFieldOfE <;> by_cases y : b ∈ B.LimitFieldOfE <;> simp [Base.sign, this, x, y]
  have one : ∀ a ∈ B.LimitFieldOfE, B.sign a = 1 := fun a h => if_pos h
  have out : ∀ g : 𝔾 p, B.sign (g : 𝔾 p ⧸ L.toSubgroup).out = B.sign g := fun g => by
    obtain ⟨a, q⟩ := QuotientGroup.mk_out_eq_mul L.toSubgroup g
    rw [q, mul, one a (Base.Over.le_E a.2), mul_one]
  have c : B.sign (complexConjugation p) = -1 := if_neg fun h : toAbsoluteGalois p _ ∈ B.E => B.imaginary (by simpa [complexConjugation] using h)
  have z : ∑ q : 𝔾 p ⧸ L.toSubgroup, (B.sign q.out : ℤ) = 0 := by
    rw [← CharZero.neg_eq_self_iff, ← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (MulAction.toPerm (complexConjugation p)) _ _ (QuotientGroup.mk_surjective.forall.2 fun g => by simp [out, mul, c])
  rw [← z, ← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ((Finset.sum_eq_card_nsmul (b := (B.sign v.emb : ℤ)) fun σ _ => ?_).trans (by simp [mul_comm])).symm
  obtain ⟨s, rfl, -⟩ := glob_spec v σ
  rw [he, out, mul, ← B.dec_one, one _ B.auxElement_mem_limitFieldOfE, one_mul]

end ArtinSoluble.L.Fam.Scal
