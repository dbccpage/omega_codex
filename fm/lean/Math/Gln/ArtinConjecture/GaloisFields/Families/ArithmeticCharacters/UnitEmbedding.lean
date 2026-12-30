import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.Statement
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.FiniteOrderExponents
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalArithmeticCharacter
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

theorem norm_sum_pow_sub {p : ℕ} [Fact p.Prime] {z : Ql p} (hz : ‖z‖ ≤ 1) (q : ℕ) :
    ‖(∑ i ∈ Finset.range q, z ^ i) - q‖ ≤ ‖z - 1‖ := by
  have e : (∑ i ∈ Finset.range q, z ^ i) - q = ∑ i ∈ Finset.range q, (z ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz

theorem norm_prime_ge {p : ℕ} [hp : Fact p.Prime] {q : ℕ} (hq : q.Prime) : ‖(p : Ql p)‖ ≤ ‖(q : Ql p)‖ := by
  have h : ∀ n : ℕ, ‖(n : Ql p)‖ = ‖(n : ℚ_[p])‖ := fun n => by
    rw [← map_natCast (algebraMap ℚ_[p] (Ql p)) n, norm_algebraMap']
  rw [h, h]
  by_cases e : q = p
  · subst e; rfl
  · rw [(Padic.norm_natCast_eq_one_iff (p := p)).2 ((Nat.coprime_primes hp.out hq).2 (Ne.symm e)), Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)

theorem eq_one_of_pow {p : ℕ} [Fact p.Prime] (m : ℕ) : m ≠ 0 → ∀ z : Ql p, ‖z - 1‖ < ‖(p : Ql p)‖ → ‖z‖ ≤ 1 →
    z ^ m = 1 → z = 1 := by
  induction m using induction_on_primes with
  | zero => exact fun h => absurd rfl h
  | one => intro _ z _ _ h; simpa using h
  | prime_mul q k hq ih =>
    intro hm z hz hz1 h
    refine ih (right_ne_zero_of_mul hm) z hz hz1 ?_
    set w := z ^ k
    have hw1 : ‖w‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz1
    have hw : ‖w - 1‖ < ‖(p : Ql p)‖ := by
      refine lt_of_le_of_lt ?_ hz
      rw [← geom_sum_mul, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz1
    have hw' : (∑ i ∈ Finset.range q, w ^ i) * (w - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, mul_comm, h, sub_self]
    rcases mul_eq_zero.1 hw' with hs | hs
    · exfalso
      have h2 := norm_sum_pow_sub hw1 q
      rw [hs, zero_sub, norm_neg] at h2
      linarith [norm_prime_ge (p := p) hq]
    · exact sub_eq_zero.1 hs

variable {v : RamanujanSelberg.Pl D.F} (σ : Emb (D := D) v)

def phi : (v.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ :=
  Units.map (σ.1.comp (v.adicCompletionIntegers D.F).subtype).toMonoidHom

theorem phi_apply (x : (v.adicCompletionIntegers D.F)ˣ) :
    (phi σ x : Ql B.p) = σ.1 (x : v.adicCompletion D.F) := rfl

theorem continuous_phi : Continuous fun x => (phi σ x : Ql B.p) :=
  σ.2.comp (continuous_subtype_val.comp Units.continuous_val)

theorem norm_p_lt : ‖(B.p : Ql B.p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt)

theorem norm_eq_one {z : Ql B.p} (hz : ‖z - 1‖ < ‖(B.p : Ql B.p)‖) : ‖z‖ = 1 := by
  have h := lt_trans hz norm_p_lt
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at this
  exact this

def U : Subgroup (v.adicCompletionIntegers D.F)ˣ where
  carrier := {x | ‖(phi σ x : Ql B.p) - 1‖ < ‖(B.p : Ql B.p)‖}
  one_mem' := by simp [B.fp.out.ne_zero]
  mul_mem' {a b} ha hb := by
    show ‖_‖ < _
    rw [map_mul, Units.val_mul]
    have e : (phi σ a : Ql B.p) * phi σ b - 1 = (phi σ a : Ql B.p) * ((phi σ b : Ql B.p) - 1) + ((phi σ a : Ql B.p) - 1) := by
      ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ha)
    rwa [norm_mul, norm_eq_one ha, one_mul]
  inv_mem' {a} ha := by
    show ‖_‖ < _
    rw [map_inv, Units.val_inv_eq_inv_val]
    have h0 : (phi σ a : Ql B.p) ≠ 0 := (phi σ a).ne_zero
    have e : (phi σ a : Ql B.p)⁻¹ - 1 = -((phi σ a : Ql B.p) - 1) / (phi σ a : Ql B.p) := by
      field_simp; ring
    rw [e, norm_div, norm_eq_one ha, div_one, norm_neg]
    exact ha

theorem isOpen_U : IsOpen (U σ : Set (v.adicCompletionIntegers D.F)ˣ) :=
  isOpen_lt ((continuous_phi σ).sub continuous_const).norm continuous_const

theorem exists_chi : ∃ χ : (v.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ, IsOfFinOrder χ ∧
    (Continuous fun x => (χ x : Ql B.p)) ∧ ∀ x, IsOfFinOrder x → χ x = phi σ x := by
  have : CompactSpace (v.adicCompletionIntegers D.F) :=
    isCompact_iff_compactSpace.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact v)
  have : Finite ((v.adicCompletionIntegers D.F)ˣ ⧸ U σ) := Subgroup.quotient_finite_of_isOpen _ (isOpen_U σ)
  have : DiscreteTopology ((v.adicCompletionIntegers D.F)ˣ ⧸ U σ) := QuotientGroup.discreteTopology (isOpen_U σ)
  let T := CommGroup.torsion (v.adicCompletionIntegers D.F)ˣ
  let f : T →* (v.adicCompletionIntegers D.F)ˣ ⧸ U σ := (QuotientGroup.mk' (U σ)).comp T.subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun t ht => ?_
    have ht' : (t : (v.adicCompletionIntegers D.F)ˣ) ∈ U σ := (QuotientGroup.eq_one_iff _).1 ht
    have ht2 : IsOfFinOrder (t : (v.adicCompletionIntegers D.F)ˣ) := (CommGroup.mem_torsion _).1 t.2
    obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 ht2
    have h1 : phi σ t = 1 := Units.ext (eq_one_of_pow m hm.ne' _ ht' (norm_eq_one ht').le
      (by rw [← Units.val_pow_eq_pow_val, ← map_pow, hm1, map_one, Units.val_one]))
    have h3 : ((t : (v.adicCompletionIntegers D.F)ˣ) : v.adicCompletion D.F) = 1 :=
      σ.1.injective ((congrArg Units.val h1).trans (map_one σ.1).symm)
    exact Subtype.ext (Units.ext (Subtype.ext h3))
  let e := MonoidHom.ofInjective hf
  have : NeZero (Monoid.exponent ((v.adicCompletionIntegers D.F)ˣ ⧸ U σ)) := ⟨fun h => (Nat.card_pos (α := (v.adicCompletionIntegers D.F)ˣ ⧸ U σ)).ne'
    (zero_dvd_iff.1 (h ▸ Group.exponent_dvd_nat_card))⟩
  let θ : f.range →* (Ql B.p)ˣ := ((phi σ).comp T.subtype).comp e.symm.toMonoidHom
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective (G := (v.adicCompletionIntegers D.F)ˣ ⧸ U σ) (M := Ql B.p) f.range θ
  refine ⟨ψ.comp (QuotientGroup.mk' (U σ)), ?_, ?_, fun x hx => ?_⟩
  · refine isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card ((v.adicCompletionIntegers D.F)ˣ ⧸ U σ), Nat.card_pos, MonoidHom.ext fun x => ?_⟩
    simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]
  · exact (continuous_of_discreteTopology (f := fun y => (ψ y : Ql B.p))).comp QuotientGroup.continuous_mk
  · have h1 : ψ (f ⟨x, hx⟩) = θ (e ⟨x, hx⟩) := DFunLike.congr_fun hψ (e ⟨x, hx⟩)
    have h2 : θ (e ⟨x, hx⟩) = phi σ x := congrArg ((phi σ).comp T.subtype) (e.symm_apply_apply ⟨x, hx⟩)
    exact h1.trans h2

theorem eq_of_res {v v0 : RamanujanSelberg.Pl D.F} (σ : Emb (D := D) v) (h : Ind σ.res v0) : v = v0 := by
  refine HeightOneSpectrum.ext (v.isMaximal.eq_of_le v0.isPrime.ne_top fun x hx => (h x).2 ?_)
  have hv : Valued.v (algebraMap D.F (v.adicCompletion D.F) (x : D.F)) < 1 := by
    refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (x : D.F)).trans_lt ?_
    exact (HeightOneSpectrum.valuation_of_algebraMap v x).trans_lt ((v.intValuation_lt_one_iff_mem x).2 hx)
  have ht := (σ.2.tendsto 0).comp (Valued.tendsto_zero_pow_of_v_lt_one hv)
  rw [map_zero] at ht
  have ht' : Tendsto (fun n : ℕ => ‖σ.res (x : D.F)‖ ^ n) atTop (𝓝 0) := by
    simpa [Function.comp_def, Emb.res, map_pow, norm_pow] using ht.norm
  have := tendsto_pow_atTop_nhds_zero_iff.1 ht'
  rwa [abs_norm] at this

theorem exists_mu {τ0 : D.F →+* Ql B.p} (v0 : D.P) (hI : Ind τ0 v0.1) :
    ∃ μ : WeightGroup D →* (Ql B.p)ˣ, ∀ n : ℕ, ∃ χ : Arith D, χ.μ = μ ^ n ∧ ∀ τ, χ.m τ = if τ = τ0 then n else 0 := by
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.IsobaricFromComparison.exists_emb hI
  obtain ⟨χ0, hfin, hc, htor⟩ := exists_chi σ
  let g : (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) →* (Ql B.p)ˣ :=
    (χ0 / phi σ).comp (Pi.evalMonoidHom (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v0)
  have hg : CommGroup.torsion (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) ≤ g.ker := fun x hx => by
    show χ0 (x v0) / phi σ (x v0) = 1
    have hx2 : IsOfFinOrder x := (CommGroup.mem_torsion _).1 hx
    have hx3 : IsOfFinOrder (x v0) :=
      (Pi.evalMonoidHom (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v0).isOfFinOrder hx2
    rw [htor _ hx3, div_self']
  let μ : WeightGroup D →* (Ql B.p)ˣ := QuotientGroup.lift _ g hg
  have hμ : Continuous fun x => (μ x : Ql B.p) := by
    rw [QuotientGroup.isQuotientMap_mk _ |>.continuous_iff]
    have : ((fun x => (μ x : Ql B.p)) ∘ QuotientGroup.mk) = fun x => (χ0 (x v0) : Ql B.p) / (phi σ (x v0) : Ql B.p) := by
      funext x; simp [μ, g]
    rw [this]
    exact (hc.comp (continuous_apply v0)).div₀ ((continuous_phi σ).comp (continuous_apply v0)) fun x => Units.ne_zero _
  refine ⟨μ, fun n => ⟨{
    μ := μ ^ n, δ := 1, cμ := ?_, cδ := continuous_const, fδ := IsOfFinOrder.one,
    χ := Pi.mulSingle (M := fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ) v0 (χ0 ^ n),
    fχ := ?_, m := fun τ => if τ = τ0 then n else 0, m0 := ?_, eq := ?_ }, rfl, fun τ => rfl⟩⟩
  · simpa [Pi.pow_def] using hμ.pow n
  · intro v
    by_cases hv : v = v0
    · subst hv; rw [Pi.mulSingle_eq_same]; exact hfin.pow
    · rw [Pi.mulSingle_eq_of_ne hv]; exact IsOfFinOrder.one
  · intro τ h; exact if_neg fun e : τ = τ0 => h v0.1 v0.2 (e ▸ hI)
  · intro v x
    simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    by_cases hv : v = v0
    · subst hv
      rw [Pi.mulSingle_eq_same, finprod_eq_single _ σ fun σ' hne => by
        rw [if_neg fun e => hne (ArtinGaloisProofs.IsobaricFromComparison.res_inj (e.trans hσ.symm))]; simp]
      simp [μ, g, atv, hσ, phi_apply, div_eq_mul_inv, inv_pow, mul_pow]
    · rw [Pi.mulSingle_eq_of_ne hv, finprod_eq_one_of_forall_eq_one fun σ' => by
        rw [if_neg fun e : σ'.res = τ0 => hv (Subtype.ext (eq_of_res σ' (e ▸ hI)))]; simp]
      simp [μ, g, atv, Pi.mulSingle_eq_of_ne (Ne.symm hv)]

end ArtinGaloisProofs.LocalArithmeticCharacter
