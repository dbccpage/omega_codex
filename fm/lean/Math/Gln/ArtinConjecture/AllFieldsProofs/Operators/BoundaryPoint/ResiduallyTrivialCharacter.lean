import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open IsLocalRing

namespace ArtinAllFieldsProofs.ResiduallyTrivialBoundaryPoint

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem eq_one_of_pow {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (hp : (p : Λ) ∈ maximalIdeal Λ) {x : Λ}
    (hx : x - 1 ∈ maximalIdeal Λ) {m : ℕ} (hm : p.Coprime m) (h : x ^ m = 1) : x = 1 := by
  have hmu : IsUnit (m : Λ) := by
    by_contra hc
    have hm' : (m : Λ) ∈ maximalIdeal Λ := hc
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hm
    have h1 : (1 : Λ) ∈ maximalIdeal Λ := by
      have e := congrArg (Int.cast : ℤ → Λ) hab
      push_cast at e
      rw [← e]
      exact add_mem (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hm')
    exact (maximalIdeal.isMaximal Λ).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hxi : ∀ i : ℕ, x ^ i - 1 ∈ maximalIdeal Λ := by
    intro i
    have e : Ideal.Quotient.mk (maximalIdeal Λ) x = Ideal.Quotient.mk (maximalIdeal Λ) 1 := Ideal.Quotient.eq.2 hx
    refine Ideal.Quotient.eq.1 ?_
    rw [map_pow, e, map_one, one_pow]
  have hs : IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
    have hd : (∑ i ∈ Finset.range m, x ^ i) - m ∈ maximalIdeal Λ := by
      have e : (∑ i ∈ Finset.range m, x ^ i) - m = ∑ i ∈ Finset.range m, (x ^ i - 1) := by
        simp [Finset.sum_sub_distrib]
      rw [e]
      exact Ideal.sum_mem _ fun i _ => hxi i
    refine (IsLocalRing.notMem_maximalIdeal).1 fun hc => ?_
    have : (m : Λ) ∈ maximalIdeal Λ := by
      have e : (m : Λ) = (∑ i ∈ Finset.range m, x ^ i) - ((∑ i ∈ Finset.range m, x ^ i) - m) := by ring
      rw [e]; exact sub_mem hc hd
    exact (IsLocalRing.notMem_maximalIdeal).2 hmu this
  have e : (∑ i ∈ Finset.range m, x ^ i) * (x - 1) = 0 := by rw [geom_sum_mul, h, sub_self]
  exact sub_eq_zero.1 ((hs.mul_right_eq_zero).1 e)

theorem isAdicComplete_of_pow_eq_bot {A : Type} [CommRing A] {J : Ideal A} {e : ℕ} (h : J ^ e = ⊥) :
    IsAdicComplete J A where
  haus' x hx := by
    have := hx e
    rwa [h, Submodule.bot_smul, SModEq.bot, ] at this
  prec' f hf := by
    refine ⟨f e, fun n => ?_⟩
    rcases le_total n e with hn | hn
    · exact hf hn
    · have k := hf hn
      rw [h, Submodule.bot_smul, SModEq.bot] at k
      rw [k]

end ArtinAllFieldsProofs.ResiduallyTrivialBoundaryPoint

namespace ArtinAllFieldsProofs.ResiduallyTrivialBoundaryPoint
open ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (ArtinSoluble.L.Op.Witt p) Λ] [CommRing A] [Algebra Λ A]
  {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]

theorem exists_bd (χ : Lˣ →* Λˣ) (one : ∀ u : Lˣ, ‖u.val‖ = 1 → (χ u).val - 1 ∈ maximalIdeal Λ) (nil : IsNilpotent (p : A))
    (ker : ∀ u : Lˣ, ‖u.val‖ = 1 → ArtinSoluble.L.Vec.logNorm u.val = 0 → IsNilpotent (algebraMap Λ A (χ u) - 1))
    (unit : ∃ u : Lˣ, ‖u.val‖ = 1 ∧ IsUnit (algebraMap Λ A (χ u) - 1)) :
    ∃ 𝔟 : ArtinAllFields.EF.Op.Bd Λ A L, ∀ u : Lˣ, ‖u.val‖ = 1 → 𝔟.char u = algebraMap Λ A (χ u) := by
  have _ultra := ArtinSoluble.L.Vec.CoefficientExtension₂.ultra L
  obtain ⟨G, _, _, _, E, S, hS⟩ := ArtinSoluble.L.Vec.exists_isUniv L
  obtain ⟨s, hs⟩ := hS.exists_sec
  have hp : (p : Λ) ∈ maximalIdeal Λ := ArtinSoluble.PComplete.mem_maximalIdeal p Λ
  let χG : G →* Λˣ := χ.comp s.toMonoidHom
  have norm_s : ∀ g, ‖((s g : Lˣ) : L)‖ = 1 := by
    intro g
    obtain ⟨u, hu, rfl⟩ := hS.surj g
    rw [hs u hu]
    exact ArtinSoluble.L.Pow.norm_of_sub_one hu
  have hχG : ∀ g, ((χG g : Λˣ) : Λ) - 1 ∈ maximalIdeal Λ := fun g => one _ (norm_s g)
  have cont : ArtinSoluble.Iwasawa.AdicCont (maximalIdeal Λ) χG := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem hp hχG
  have key : ∀ u : Lˣ, ‖(u : L)‖ = 1 → ((χG (S.π u) : Λˣ) : Λ) = χ u := by
    intro u hu
    obtain ⟨m, hm, v, hv⟩ := ArtinSoluble.L.Vec.CoefficientExtension₂.teich p hu
    have hv1 : ‖(((v : Lˣ)) : L) - 1‖ < 1 := v.2
    have hπ : S.π (u / v) = 1 := ArtinSoluble.L.Vec.CoefficientExtension₂.eq_one p hm (by rw [← map_pow, hv, map_one])
    have e1 : S.π u = S.π v := by rw [map_div, div_eq_one] at hπ; exact hπ
    have hw : ‖(((u / v : Lˣ)) : L)‖ = 1 := by
      rw [Units.val_div_eq_div_val, norm_div, hu, ArtinSoluble.L.Pow.norm_of_sub_one hv1, div_one]
    have hχw : ((χ (u / v) : Λˣ) : Λ) = 1 :=
      eq_one_of_pow hp (one _ hw) hm (by rw [← Units.val_pow_eq_pow_val, ← map_pow, hv, map_one, Units.val_one])
    have e2 : χG (S.π u) = χ v := by
      show χ (s (S.π u)) = χ v
      rw [e1, hs _ hv1]
    rw [e2]
    have e3 : u = (u / v) * v := (div_mul_cancel u (v : Lˣ)).symm
    conv_rhs => rw [e3, map_mul, Units.val_mul, hχw, one_mul]
  have nilp : ∀ d : G, E.ℓ d = 1 → IsNilpotent (algebraMap Λ A (χG d) - 1) := by
    intro d hℓ
    obtain ⟨u, hu, rfl⟩ := hS.surj d
    have hu1 := ArtinSoluble.L.Pow.norm_of_sub_one hu
    have hlog : ArtinSoluble.L.Vec.logNorm (u : L) = 0 := by rw [← hS.ℓ_π u hu1, hℓ]; rfl
    rw [key u hu1]
    exact ker u hu1 hlog
  let φ₀ : ArtinSoluble.Iwasawa (ArtinSoluble.L.Op.Witt p) G →+* Λ :=
    ArtinSoluble.Iwasawa.eval (algebraMap (ArtinSoluble.L.Op.Witt p) Λ) (maximalIdeal Λ) χG cont
  have φ₀_of : ∀ g, φ₀ (ArtinSoluble.Iwasawa.of _ g) = χG g := fun g => ArtinSoluble.Iwasawa.eval_of _ _ _ _ g
  have φ₀_alg : ∀ w, φ₀ (algebraMap (ArtinSoluble.L.Op.Witt p) _ w) = algebraMap (ArtinSoluble.L.Op.Witt p) Λ w :=
    fun w => ArtinSoluble.Iwasawa.eval_algebraMap _ _ _ _ w
  let f : ArtinSoluble.Iwasawa (ArtinSoluble.L.Op.Witt p) G →+* A := (algebraMap Λ A).comp φ₀
  have fT : f (E.T (ArtinSoluble.L.Op.Witt p)) = algebraMap Λ A (χG E.γ) - 1 := by
    simp only [f, RingHom.comp_apply, ArtinSoluble.L.Edge.T, map_sub, map_one, φ₀_of]
  let J : Ideal A := (E.I (ArtinSoluble.L.Op.Witt p)).map f
  have hJ : J ≤ nilradical A := by
    simp only [J, ArtinSoluble.L.Edge.I, Ideal.map_sup]
    refine sup_le ?_ ?_
    · rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [ArtinAllFields.EF.Op.WittRing.max_eq, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [Ideal.mem_comap, mem_nilradical]
      simp only [f, RingHom.comp_apply, φ₀_alg, map_mul, map_natCast]
      exact Commute.isNilpotent_mul_right (Commute.all _ _) nil
    · rw [ArtinSoluble.Iwasawa.augIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨d, ⟨-, hℓ⟩, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, mem_nilradical]
      simp only [f, RingHom.comp_apply, map_sub, map_one, φ₀_of]
      exact nilp d hℓ
  have hJfg : J.FG := ((E.I (ArtinSoluble.L.Op.Witt p)).fg_of_isNoetherianRing).map f
  obtain ⟨e, he⟩ : IsNilpotent J := (hJfg.isNilpotent_iff_le_nilradical).2 hJ
  have : IsAdicComplete J A := isAdicComplete_of_pow_eq_bot (he.trans Ideal.zero_eq_bot)
  have hT : IsUnit (f (E.T (ArtinSoluble.L.Op.Witt p))) := by
    rw [fT]
    obtain ⟨u₀, hu₀, hunit⟩ := unit
    let 𝔞 : Ideal Λ := Ideal.span (insert (((χG E.γ : Λˣ) : Λ) - 1)
      ((fun d => ((χG d : Λˣ) : Λ) - 1) '' {d | d ∈ E.D ∧ E.ℓ d = 1}))
    let ψ : G →* (Λ ⧸ 𝔞)ˣ := (Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom).comp χG
    have hker : ∀ g, g ∈ ψ.ker ↔ ((χG g : Λˣ) : Λ) - 1 ∈ 𝔞 := by
      intro g
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Ideal.Quotient.eq]
      simp [ψ]
    have krull : ∀ x : Λ, (∀ n : ℕ, x ∈ 𝔞 ⊔ maximalIdeal Λ ^ n) → x ∈ 𝔞 := by
      intro x hx
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal Λ) (Λ ⧸ 𝔞)) _ fun n => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hx n)
      rw [SModEq.sub_mem, sub_zero, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
      have : Ideal.Quotient.mk 𝔞 b = b • (1 : Λ ⧸ 𝔞) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [this]
      exact Submodule.smul_mem_smul hb Submodule.mem_top
    have closed : IsClosed (ψ.ker : Set G) := by
      have e : (ψ.ker : Set G) = ⋂ n : ℕ, {g | ((χG g : Λˣ) : Λ) - 1 ∈ 𝔞 ⊔ maximalIdeal Λ ^ n} := by
        ext g
        simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, hker]
        exact ⟨fun h n => Ideal.mem_sup_left h, krull _⟩
      rw [e]
      refine isClosed_iInter fun n => ?_
      let H : Subgroup G := ((Units.map (Ideal.Quotient.mk (𝔞 ⊔ maximalIdeal Λ ^ n)).toMonoidHom).comp χG).ker
      have hH : (H : Set G) = {g | ((χG g : Λˣ) : Λ) - 1 ∈ 𝔞 ⊔ maximalIdeal Λ ^ n} := by
        ext g
        simp only [SetLike.mem_coe, Set.mem_ofPred_eq, H]
        rw [MonoidHom.mem_ker, Units.ext_iff, ← Ideal.Quotient.eq]
        simp
      obtain ⟨V, hV⟩ := cont n
      have hle : V.toSubgroup ≤ H := fun g hg => by
        have : g ∈ (H : Set G) := by rw [hH]; exact Ideal.mem_sup_right (hV g hg)
        exact this
      rw [← hH]
      exact Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono hle V.isOpen)
    have hγ : E.γ ∈ ψ.ker := (hker _).2 (Ideal.subset_span (Set.mem_insert _ _))
    have h0 : ∀ x ∈ E.D, E.ℓ x = 1 → x ∈ ψ.ker := fun x hx hℓ =>
      (hker _).2 (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨x, ⟨hx, hℓ⟩, rfl⟩))
    have hg : S.π u₀ ∈ ψ.ker :=
      E.mem_of_norm_le E.γ_mem (S.mem u₀ hu₀) (E.norm_le _ (S.mem u₀ hu₀)) closed hγ h0
    rw [hker, key u₀ hu₀] at hg
    have hA : algebraMap Λ A ((χ u₀ : Λˣ) : Λ) - 1 ∈
        Ideal.span {algebraMap Λ A ((χG E.γ : Λˣ) : Λ) - 1} ⊔ nilradical A := by
      have hm := Ideal.mem_map_of_mem (algebraMap Λ A) hg
      rw [map_sub, map_one] at hm
      refine (?_ : 𝔞.map (algebraMap Λ A) ≤ _) hm
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with rfl | ⟨d, ⟨-, hℓ⟩, rfl⟩
      · refine Ideal.mem_sup_left (Ideal.subset_span ?_)
        simp
      · refine Ideal.mem_sup_right ?_
        show algebraMap Λ A (((χG d : Λˣ) : Λ) - 1) ∈ nilradical A
        rw [mem_nilradical, map_sub, map_one]
        exact nilp d hℓ
    by_contra ht
    obtain ⟨𝔐, h𝔐, ht𝔐⟩ := exists_max_ideal_of_mem_nonunits (show _ ∈ nonunits A from ht)
    have hle : Ideal.span {algebraMap Λ A ((χG E.γ : Λˣ) : Λ) - 1} ⊔ nilradical A ≤ 𝔐 :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 ht𝔐) (nilradical_le_prime 𝔐)
    exact h𝔐.ne_top (Ideal.eq_top_of_isUnit_mem _ (hle hA) hunit)
  let φ : E.𝔸 (ArtinSoluble.L.Op.Witt p) →+* A := ArtinSoluble.L.Bdry.lift J f le_rfl hT
  have φ_alg : ∀ x, φ (algebraMap _ _ x) = f x := fun x => ArtinSoluble.L.Bdry.lift_algebraMap J f le_rfl hT x
  refine ⟨⟨G, ArtinSoluble.L.Op.Witt p, E, S, φ, φ₀, fun x => φ_alg x, fun w => by simp [φ₀_alg], ?_, ⟨e, ?_⟩⟩, ?_⟩
  · simp only [ArtinSoluble.L.Edge.T, map_sub, map_one, φ₀_of]
    exact hχG _
  · intro x hx
    rw [RingHom.mem_ker]
    have hmapI : (E.𝕀 (ArtinSoluble.L.Op.Witt p)).map φ = J := by
      simp only [ArtinSoluble.L.Edge.𝕀, ArtinSoluble.L.Bdry.ideal, Ideal.map_map, J]
      congr 1
      exact RingHom.ext φ_alg
    have hmap : (E.𝕀 (ArtinSoluble.L.Op.Witt p) ^ e).map φ = ⊥ := by
      rw [Ideal.map_pow, hmapI, he, Ideal.zero_eq_bot]
    have hx' := Ideal.mem_map_of_mem φ hx
    rwa [hmap, Ideal.mem_bot] at hx'
  · intro u hu
    show φ ((E.univ (ArtinSoluble.L.Op.Witt p) (S.π u) : E.𝔸 _)) = _
    rw [ArtinSoluble.L.Edge.coe_univ, φ_alg]
    simp only [f, RingHom.comp_apply, φ₀_of, key u hu]

end ArtinAllFieldsProofs.ResiduallyTrivialBoundaryPoint
