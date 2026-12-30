import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace LocalLiftingRing.A
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {H : Subgroup G} {ρb : Rep n (kl l)}

theorem map_max {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) {r : R.R} (hr : r ∈ maximalIdeal R.R) :
    f r ∈ maximalIdeal A.R := by
  obtain ⟨o, ho⟩ := A.res (f r)
  by_cases h : ‖(o : Ql l)‖ < 1
  · simpa using add_mem ho (A.lam o h)
  · have h1 : r - algebraMap _ _ o ∉ maximalIdeal R.R := fun h1 =>
      (by simpa using sub_mem hr h1 : algebraMap _ R.R o ∈ maximalIdeal R.R) ((unit_iff.2 h).map _)
    exact absurd (by simpa using (notMem_maximalIdeal.1 h1).map f) ho

section
variable {B : Type} [CommRing B] [Algebra (OE E) B] {𝔟 : Ideal B} {N : ℕ}
theorem nil_unit [Nontrivial B] (hN : 𝔟 ^ N = ⊥)
    (lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B o ∈ 𝔟)
    (res : ∀ r : B, ∃ o : OE E, r - algebraMap _ B o ∈ 𝔟) (b : B) : b ∈ nonunits B ↔ b ∈ 𝔟 := by
  have nil : ∀ c ∈ 𝔟, IsNilpotent c := fun c hc => ⟨N, by simpa [hN] using Ideal.pow_mem_pow hc N⟩
  refine ⟨fun h => ?_, fun h hu => (nil b h).not_isUnit hu⟩
  obtain ⟨o, ho⟩ := res b
  by_cases h1 : ‖(o : Ql l)‖ < 1
  · simpa using add_mem ho (lam o h1)
  · have := (nil _ ho).isUnit_add_right_of_commute ((unit_iff.2 h1).map (algebraMap _ B))
      (Commute.all _ _)
    exact absurd (by simpa using this) h
theorem compl_nil (hN : 𝔟 ^ N = ⊥) : IsAdicComplete 𝔟 B :=
  have : IsHausdorff 𝔟 B := haus_of fun x hx => by simpa [hN] using hx N
  have : IsPrecomplete 𝔟 B := prec_of fun f hf => ⟨f N, fun M => ⟨max M N, le_max_left _ _, by
    have := hf N _ (le_max_right M N)
    rw [hN, Ideal.mem_bot, sub_eq_zero] at this
    simp [this]⟩⟩
  ⟨⟩
theorem nil_local [Nontrivial B] (hN : 𝔟 ^ N = ⊥)
    (lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B o ∈ 𝔟)
    (res : ∀ r : B, ∃ o : OE E, r - algebraMap _ B o ∈ 𝔟) : IsLocalRing B :=
  .of_nonunits_add fun a b ha hb => by
    rw [nil_unit hN lam res] at *
    exact add_mem ha hb
def artinianCompleteLocal [Nontrivial B] [IsNoetherianRing B] (hN : 𝔟 ^ N = ⊥)
    (lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B o ∈ 𝔟)
    (res : ∀ r : B, ∃ o : OE E, r - algebraMap _ B o ∈ 𝔟) : CompleteNoetherianLocalAlgebra E :=
  have := nil_local hN lam res
  have e : maximalIdeal B = 𝔟 := Ideal.ext (nil_unit hN lam res)
  { R := B, complete := e ▸ compl_nil hN, lam := e ▸ lam, res := e ▸ res }
theorem artinianCompleteLocal_max [Nontrivial B] [IsNoetherianRing B] (hN : 𝔟 ^ N = ⊥)
    (lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B o ∈ 𝔟)
    (res : ∀ r : B, ∃ o : OE E, r - algebraMap _ B o ∈ 𝔟) :
    maximalIdeal (artinianCompleteLocal hN lam res).R = 𝔟 := Ideal.ext (nil_unit hN lam res)

theorem sm_of_cont_of_pow_eq_bot {σ : Rep n B} (hN : 𝔟 ^ N = ⊥) (h : Cont H 𝔟 σ) : Sm H σ := by
  obtain ⟨U, hU, h1⟩ := h N
  obtain ⟨K, fd, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  refine ⟨K, fd, fun g hg hg' => Units.ext (sub_eq_zero.1 ?_)⟩
  ext i j
  simpa [hN] using h1 g (hK hg') hg i j
theorem continuous_rep_of_smooth {σ : Rep n B} (h : Sm H σ) : Cont H 𝔟 σ := fun _ => by
  obtain ⟨K, fd, hK⟩ := h
  exact ⟨Gal K, (isOpen_Gal K).mem_nhds (Gal K).one_mem, fun g hg hg' i j => by simp [hK g hg' hg]⟩
theorem finite_image_of_sm_of_isHom {Q : Type} [Group Q] {f : G → Q} (h : Sm H f) (hf : IsHom H f) :
    (f '' H).Finite := by
  classical
  obtain ⟨K, fd, hK⟩ := h
  have : Finite (G ⧸ Gal K) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal K)
  refine (Set.finite_range fun q : G ⧸ Gal K =>
    if h : ∃ g ∈ H, (g : G ⧸ Gal K) = q then f h.choose else 1).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have h : ∃ g' ∈ H, (g' : G ⧸ Gal K) = (g : G ⧸ Gal K) := ⟨g, hg, rfl⟩
  refine ⟨g, (dif_pos h).trans ?_⟩
  have h1 := H.mul_mem (H.inv_mem h.choose_spec.1) hg
  have h2 := hf _ h.choose_spec.1 _ h1
  rw [hK _ h1 (QuotientGroup.eq.1 h.choose_spec.2), mul_one, mul_inv_cancel_left] at h2
  exact h2.symm

theorem lift_push {C : Type} [CommRing C] [Algebra (OE E) C] {𝔠 : Ideal C} {σ : Rep n B}
    (h : IsLift E H ρb 𝔟 σ) (f : B →ₐ[OE E] C) (hf : 𝔟 ≤ 𝔠.comap f) :
    IsLift E H ρb 𝔠 (push (f : B →+* C) σ) := by
  refine ⟨IsHom.push _ h.hom, fun M => ?_, fun g hg i j => ?_⟩
  · obtain ⟨U, hU, h1⟩ := h.cont M
    refine ⟨U, hU, fun g hg hg' i j => ?_⟩
    have := Ideal.le_comap_pow _ _ (Ideal.pow_right_mono hf M (h1 g hg hg' i j))
    simpa [push_val, Matrix.one_apply, apply_ite f] using this
  · obtain ⟨o, h1, h2⟩ := h.red g hg i j
    exact ⟨o, by simpa [push_val] using hf h1, h2⟩

theorem universal_property_nilpotent_ideal (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (hU : IsUniv E H ρb R ρ) {σ : Rep n B} (hN : 𝔟 ^ N = ⊥)
    (lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B o ∈ 𝔟) (h : IsLift E H ρb 𝔟 σ) :
    ∃ f : R.R →ₐ[OE E] B, (∀ r ∈ maximalIdeal R.R, f r ∈ 𝔟) ∧
      (∀ g ∈ H, push (f : R.R →+* B) ρ g = σ g) ∧
      ∀ r, f r ∈ Algebra.adjoin (OE E) {e : B | ∃ g ∈ H, ∃ i j, e = (σ g).val i j} := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨⟨⟨⟨⟨fun _ => 0, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩, fun _ _ => zero_mem _, fun g _ => ?_,
      fun _ => zero_mem _⟩ <;> intros <;> exact Subsingleton.elim _ _
  have hs := sm_of_cont_of_pow_eq_bot hN h.cont
  set S := {e : B | ∃ g ∈ H, ∃ i j, e = (σ g).val i j} with hS
  have hfin : S.Finite := by
    refine (((finite_image_of_sm_of_isHom hs h.hom).prod (Set.finite_univ (α := Fin n × Fin n))).image
      fun p => p.1.val p.2.1 p.2.2).subset ?_
    rintro _ ⟨g, hg, i, j, rfl⟩
    exact ⟨(σ g, i, j), ⟨⟨g, hg, rfl⟩, trivial⟩, rfl⟩
  let B' := Algebra.adjoin (OE E) S
  have : Algebra.FiniteType (OE E) B' := ⟨(Subalgebra.fg_top _).2 ⟨hfin.toFinset, by simp [B']⟩⟩
  have := noethO fd
  have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing (OE E) B'
  have hN' : (𝔟.comap B'.val) ^ N = ⊥ := eq_bot_iff.2 fun b hb => by
    have := Ideal.le_comap_pow _ _ hb
    rw [hN] at this
    exact Subtype.ext this
  have lam' : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B' o ∈ 𝔟.comap B'.val := lam
  have res' : ∀ r : B', ∃ o : OE E, r - algebraMap _ B' o ∈ 𝔟.comap B'.val := by
    rintro ⟨r, hr⟩
    change ∃ o : OE E, r - algebraMap _ B o ∈ 𝔟
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, hg, i, j, rfl⟩ := hx
      exact (h.red g hg i j).imp fun _ h => h.1
    | algebraMap o => exact ⟨o, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by convert add_mem ha hb using 1; rw [map_add]; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by
        convert add_mem (𝔟.mul_mem_right y ha) (𝔟.mul_mem_left (algebraMap _ _ a) hb) using 1
        rw [map_mul]; ring⟩
  obtain ⟨σ', hσ'⟩ := corestrict (f := (B'.val : B' →+* B)) Subtype.val_injective h.hom
    fun g hg i j => ⟨⟨_, Algebra.subset_adjoin ⟨g, hg, i, j, rfl⟩⟩, rfl⟩
  have hom := IsHom.of_push Subtype.val_injective h.hom hσ'
  obtain ⟨f, hf, -⟩ := hU.2 (artinianCompleteLocal hN' lam' res') σ' ⟨hom, continuous_rep_of_smooth (by
      obtain ⟨K, fd, hK⟩ := hs
      exact ⟨K, fd, fun g hg hg' => map_inj (f := (B'.val : B' →+* B)) Subtype.val_injective
        ((hσ' g hg).trans ((hK g hg hg').trans (map_one _).symm))⟩), fun g hg i j => by
      rw [artinianCompleteLocal_max]
      have := h.red g hg i j
      rw [← hσ' g hg] at this
      exact this⟩
  refine ⟨B'.val.comp f, fun r hr => ?_, fun g hg => ?_, fun r => (f r).2⟩
  · have := map_max f hr
    rwa [artinianCompleteLocal_max] at this
  · exact (congrArg (Matrix.GeneralLinearGroup.map (B'.val : B' →+* B)) (hf g hg)).trans (hσ' g hg)
end

theorem map_mk_pow {A : Type} [CommRing A] (I : Ideal A) (N : ℕ) :
    I.map (Ideal.Quotient.mk (I ^ N)) ^ N = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]

theorem univ_gen (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
    (hU : IsUniv E H ρb R ρ) (r : R.R) (N : ℕ) :
    ∃ a ∈ Algebra.adjoin (OE E) {e : R.R | ∃ g ∈ H, ∃ i j, e = (ρ g).val i j},
      r - a ∈ maximalIdeal R.R ^ N := by
  rcases N with _ | N
  · exact ⟨0, zero_mem _, by simp⟩
  let π := Ideal.Quotient.mkₐ (OE E) (maximalIdeal R.R ^ (N + 1))
  have : Nontrivial (R.R ⧸ maximalIdeal R.R ^ (N + 1)) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (Ideal.pow_le_self N.succ_ne_zero))
  have hN := map_mk_pow (maximalIdeal R.R) (N + 1)
  have lam := fun o ho => Ideal.mem_map_of_mem
    (Ideal.Quotient.mk (maximalIdeal R.R ^ (N + 1))) (R.lam o ho)
  have hl := lift_push hU.1 π Ideal.le_comap_map
  obtain ⟨f, -, h1, h2⟩ := universal_property_nilpotent_ideal fd hU hN lam hl
  have res : ∀ r : R.R ⧸ maximalIdeal R.R ^ (N + 1), ∃ o : OE E, r - algebraMap _ _ o ∈
      (maximalIdeal R.R).map (Ideal.Quotient.mk _) := fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (R.res r).imp fun o ho => Ideal.mem_map_of_mem _ ho
  have e : f = π := (hU.2 (artinianCompleteLocal hN lam res) _ (by rw [artinianCompleteLocal_max]; exact hl)).unique h1
    fun _ _ => rfl
  have h3 : π r ∈ (Algebra.adjoin (OE E) {e : R.R | ∃ g ∈ H, ∃ i j, e = (ρ g).val i j}).map π := by
    rw [AlgHom.map_adjoin, ← e]
    refine Algebra.adjoin_mono ?_ (h2 r)
    rintro _ ⟨g, hg, i, j, rfl⟩
    exact ⟨_, ⟨g, hg, i, j, rfl⟩, by rw [e]; rfl⟩
  obtain ⟨a, ha, h4⟩ := h3
  exact ⟨a, ha, Ideal.Quotient.eq.1 h4.symm⟩

theorem nil_uniq (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
    (hU : IsUniv E H ρb R ρ) {B : Type} [CommRing B] [Algebra (OE E) B] {𝔟 : Ideal B}
    [IsHausdorff 𝔟 B] {f f' : R.R →ₐ[OE E] B} (hf : ∀ r ∈ maximalIdeal R.R, f r ∈ 𝔟)
    (hf' : ∀ r ∈ maximalIdeal R.R, f' r ∈ 𝔟)
    (h : ∀ g ∈ H, push (f : R.R →+* B) ρ g = push (f' : R.R →+* B) ρ g) : f = f' :=
  AlgHom.ext fun r => haus_eq (I := 𝔟) fun N => by
    obtain ⟨a, ha, h1⟩ := univ_gen fd hU r N
    have h2 : f a = f' a := by
      refine (Algebra.adjoin_le (S := AlgHom.equalizer f f') ?_ ha :)
      rintro _ ⟨g, hg, i, j, rfl⟩
      exact congrArg (fun u : GL (Fin n) B => u.val i j) (h g hg)
    have h3 := Ideal.le_comap_pow f N (Ideal.pow_right_mono (J := 𝔟.comap f) hf N h1)
    have h4 := Ideal.le_comap_pow f' N (Ideal.pow_right_mono (J := 𝔟.comap f') hf' N h1)
    simpa [h2] using sub_mem (Ideal.mem_comap.1 h3) (Ideal.mem_comap.1 h4)

theorem GL_haus {A : Type} [CommRing A] (I : Ideal A) [IsHausdorff I A] {u v : GL (Fin n) A}
    (h : ∀ N, Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ N)) u =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ N)) v) : u = v := by
  ext i j
  exact haus_eq (I := I) fun N =>
    Ideal.Quotient.eq.1 (congrArg (fun u : GL (Fin n) _ => u.val i j) (h N))

theorem _root_.LocalLiftingRing.extendedUniversalProperty_holds : T.ExtendedUniversalProperty := fun l n _ E H ρb R ρ fd _ hU => by
  refine ⟨univ_gen fd hU, fun A _ _ 𝔞 σ hc lam hl => ?_⟩
  choose f h1 h2 _ using fun N => universal_property_nilpotent_ideal fd hU (map_mk_pow 𝔞 N)
    (fun o ho => Ideal.mem_map_of_mem (Ideal.Quotient.mk (𝔞 ^ N)) (lam o ho))
    (lift_push hl (Ideal.Quotient.mkₐ (OE E) (𝔞 ^ N)) Ideal.le_comap_map)
  have hf : ∀ {m N : ℕ} (hle : m ≤ N),
      (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right hle)).comp (f N) = f m := by
    intro m N hle
    have := compl_nil (map_mk_pow 𝔞 m)
    refine nil_uniq fd hU (𝔟 := 𝔞.map (Ideal.Quotient.mk (𝔞 ^ m))) (fun r hr => ?_) (h1 m)
      fun g hg => ?_
    · obtain ⟨a, ha, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
        (h1 N r hr)
      rw [AlgHom.comp_apply, ← e]
      exact Ideal.mem_map_of_mem _ ha
    · have := congrArg (Matrix.GeneralLinearGroup.map
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := 𝔞) hle))) (h2 N g hg)
      exact Eq.trans this (h2 m g hg).symm
  have hF := IsAdicComplete.mk_liftAlgHom 𝔞 f hf
  refine ⟨IsAdicComplete.liftAlgHom 𝔞 f hf, fun r hr => ?_, fun g hg => GL_haus 𝔞 fun N => ?_⟩
  · have := h1 1 r hr
    rw [← pow_one (Ideal.map _ _), map_mk_pow, ← hF, Ideal.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem, pow_one] at this
    exact this
  · refine Eq.trans ?_ (h2 N g hg)
    ext i j
    exact hF N _

end LocalLiftingRing.A
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace LocalLiftingRing.A
section
variable {σ O : Type} [Finite σ] [CommRing O]

noncomputable def xx (σ O : Type) [CommRing O] : Ideal (MvPowerSeries σ O) :=
  (MvPolynomial.idealOfVars σ O).map (algebraMap (MvPolynomial σ O) _)

theorem mem_variableIdeal_pow_iff_truncTotal {g : MvPowerSeries σ O} {N : ℕ} :
    g ∈ xx σ O ^ N ↔ truncTotal N g ∈ MvPolynomial.idealOfVars σ O ^ N := by
  rw [xx, ← Ideal.map_pow, ← Ideal.Quotient.eq_zero_iff_mem (a := truncTotal N g)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (Ideal.map_le_iff_le_comap.2 fun p hp => ?_ :
      _ ≤ RingHom.ker (truncTotalAlgHom σ O N)) h
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  · let e := toAdicCompletionAlgEquiv σ O
    have h1 : e g ∈ (MvPolynomial.idealOfVars σ O ^ N • ⊤ : Submodule (MvPolynomial σ O) _) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg σ O)]
      rw [Ideal.Quotient.eq_zero_iff_mem] at h
      exact (Submodule.Quotient.mk_eq_zero _).2 (by simpa using h)
    have h2 := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) h1
    rw [Submodule.map_smul''] at h2
    have h3 := Submodule.smul_mono (le_refl (MvPolynomial.idealOfVars σ O ^ N)) le_top h2
    rw [Ideal.smul_top_eq_map] at h3
    simpa using h3
theorem mem_xx' {g : MvPowerSeries σ O} {N : ℕ} :
    g ∈ xx σ O ^ N ↔ ∀ d : σ →₀ ℕ, d.degree < N → coeff d g = 0 := by
  rw [mem_variableIdeal_pow_iff_truncTotal, MvPolynomial.mem_pow_idealOfVars_iff']
  exact forall₂_congr fun d hd => by rw [coeff_truncTotal _ hd]
theorem tail (g : MvPowerSeries σ O) (N : ℕ) :
    g - algebraMap (MvPolynomial σ O) _ (truncTotal N g) ∈ xx σ O ^ N :=
  mem_xx'.2 fun d hd => by
    rw [map_sub, sub_eq_zero, ← coeff_truncTotal _ hd]
    exact (MvPolynomial.coeff_coe _ _).symm

omit [Finite σ] in
theorem alg_eq (p : MvPolynomial σ O) :
    algebraMap (MvPolynomial σ O) (MvPowerSeries σ O) p = (p : MvPowerSeries σ O) := rfl

variable [IsLocalRing O]
omit [Finite σ] in
theorem mem_max {g : MvPowerSeries σ O} :
    g ∈ maximalIdeal (MvPowerSeries σ O) ↔ constantCoeff g ∈ maximalIdeal O := by
  simp [isUnit_iff_constantCoeff]
theorem sub_constantCoeff_mem_variableIdeal (g : MvPowerSeries σ O) : g - C (constantCoeff g) ∈ xx σ O := by
  rw [← pow_one (xx σ O), mem_xx']
  intro d hd
  obtain rfl : d = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hd
  simp
theorem variableIdeal_le_maximalIdeal : xx σ O ≤ maximalIdeal (MvPowerSeries σ O) := fun g hg => by
  rw [← pow_one (xx σ O), mem_xx'] at hg
  have := hg 0 (by simp)
  rw [mem_max, ← coeff_zero_eq_constantCoeff_apply, this]
  exact zero_mem _
theorem coeff_mem {g : MvPowerSeries σ O} {N : ℕ} (h : g ∈ maximalIdeal _ ^ (N + N))
    {d : σ →₀ ℕ} (hd : d.degree < N) : coeff d g ∈ maximalIdeal O ^ N := by
  have h1 : maximalIdeal (MvPowerSeries σ O) ≤ xx σ O ⊔ (maximalIdeal O).map C := fun g hg =>
    Submodule.mem_sup.2 ⟨_, sub_constantCoeff_mem_variableIdeal g, _, Ideal.mem_map_of_mem _ (mem_max.1 hg), by simp⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_right_mono h1 _ h))
  rw [map_add, mem_xx'.1 ha d hd, zero_add, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map]
  rw [← Ideal.map_pow] at hb
  have : b ∈ RingHom.ker (map (σ := σ) (Ideal.Quotient.mk (maximalIdeal O ^ N))) :=
    (Ideal.map_le_iff_le_comap.2 fun p hp => by
      rw [Ideal.mem_comap, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 hp,
        map_zero]) hb
  rw [RingHom.mem_ker.1 this, map_zero]
theorem mem_of_coeff {g : MvPowerSeries σ O} {N : ℕ}
    (h : ∀ d : σ →₀ ℕ, d.degree < N → coeff d g ∈ maximalIdeal O ^ N) :
    g ∈ maximalIdeal _ ^ N := by
  have h1 : truncTotal N g ∈ (maximalIdeal O ^ N).map MvPolynomial.C :=
    MvPolynomial.mem_map_C_iff.2 fun d => by
      rw [coeff_truncTotal_eq_ite]
      split_ifs with hd
      exacts [h d hd, zero_mem _]
  have h2 := Ideal.mem_map_of_mem (algebraMap (MvPolynomial σ O) (MvPowerSeries σ O)) h1
  rw [Ideal.map_map, Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono (J := maximalIdeal (MvPowerSeries σ O))
    (Ideal.map_le_iff_le_comap.2 fun o ho => mem_max.2 (by
      simpa [alg_eq] using ho)) N h2
  simpa using add_mem (Ideal.pow_right_mono variableIdeal_le_maximalIdeal N (tail g N)) h3
theorem ps_prec [IsPrecomplete (maximalIdeal O) O] :
    IsPrecomplete (maximalIdeal (MvPowerSeries σ O)) (MvPowerSeries σ O) := prec_of fun f hf => by
  have key : ∀ (d : σ →₀ ℕ) m n, m + d.degree + 1 + (m + d.degree + 1) ≤ n →
      coeff d (f (m + d.degree + 1 + (m + d.degree + 1))) - coeff d (f n) ∈ maximalIdeal O ^ m :=
    fun d m n h => by
      rw [← map_sub]
      exact Ideal.pow_le_pow_right (by omega) (coeff_mem (hf _ _ h) (by omega))
  choose L hL using fun d : σ →₀ ℕ => prec_ex (I := maximalIdeal O)
    (fun m => coeff d (f (m + d.degree + 1 + (m + d.degree + 1)))) fun m n h => key d m _ (by omega)
  refine ⟨L, fun N => ⟨4 * N, by omega, mem_of_coeff fun d hd => ?_⟩⟩
  have := sub_mem (hL d N) (key d N (4 * N) (by omega))
  convert this using 1
  change coeff d (f (4 * N)) - L d = _
  ring
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Finite σ]

noncomputable def mvPowerSeriesCompleteLocal (fd : FiniteDimensional ℚ_[l] E) (σ : Type) [Finite σ] : CompleteNoetherianLocalAlgebra E :=
  have := noethO fd
  have := complO' fd
  have := ps_prec (σ := σ) (O := OE E)
  { R := MvPowerSeries σ (OE E)
    complete := ⟨⟩
    lam := fun o ho => mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using mem_lam.2 ho)
    res := fun r => ⟨constantCoeff r, variableIdeal_le_maximalIdeal (sub_constantCoeff_mem_variableIdeal r)⟩ }

theorem ps_UP (fd : FiniteDimensional ℚ_[l] E) (σ : Type) [Finite σ] :
    ∃ (S : CompleteNoetherianLocalAlgebra E) (x : σ → S.R), (∀ i, x i ∈ maximalIdeal S.R) ∧ ∀ A : CompleteNoetherianLocalAlgebra E,
      (∀ f f' : S.R →ₐ[OE E] A.R, (∀ i, f (x i) = f' (x i)) → f = f') ∧
      ∀ a : σ → A.R, (∀ i, a i ∈ maximalIdeal A.R) → ∃ f : S.R →ₐ[OE E] A.R, ∀ i, f (x i) = a i := by
  refine ⟨mvPowerSeriesCompleteLocal fd σ, X, fun i => mem_max.2 (by simp), fun A => ⟨fun f f' h => ?_, fun a ha => ?_⟩⟩
  · refine AlgHom.ext fun (r : MvPowerSeries σ (OE E)) => haus_eq (I := maximalIdeal A.R) fun N => ?_
    have h1 := Ideal.pow_right_mono variableIdeal_le_maximalIdeal N (tail r N)
    let ι := IsScalarTower.toAlgHom (OE E) (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E))
    have h2 : AlgHom.comp f ι = AlgHom.comp f' ι := MvPolynomial.algHom_ext fun i => by
      have : ι (MvPolynomial.X i) = X i := MvPolynomial.coe_X i
      exact (congrArg f this).trans ((h i).trans (congrArg f' this).symm)
    have h3 := Ideal.le_comap_pow f N
      (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f) (fun _ => map_max f) N h1)
    have h4 := Ideal.le_comap_pow f' N
      (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f') (fun _ => map_max f') N h1)
    have h5 := sub_mem (Ideal.mem_comap.1 h3) (Ideal.mem_comap.1 h4)
    have h6 : f (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) =
      f' (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) :=
      AlgHom.congr_fun h2 _
    erw [map_sub f, map_sub f', h6] at h5
    simpa using h5
  · have := A.complete
    have hle : ∀ N, MvPolynomial.idealOfVars σ (OE E) ^ N ≤
        (maximalIdeal A.R ^ N).comap (MvPolynomial.aeval (R := OE E) a) := fun N =>
      le_trans (Ideal.pow_right_mono
        (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using ha i)) N)
        (Ideal.le_comap_pow _ N)
    let F : ∀ N, MvPowerSeries σ (OE E) →ₐ[OE E] A.R ⧸ maximalIdeal A.R ^ N := fun N =>
      (Ideal.quotientMapₐ _ _ (hle N)).comp ((truncTotalAlgHom σ (OE E) N).restrictScalars _)
    have hF : ∀ {m N : ℕ} (h : m ≤ N),
        (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (F N) = F m :=
      fun {m N} h => AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
        have := hle m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)
        simpa using this)
    refine ⟨IsAdicComplete.liftAlgHom _ F hF, fun i => haus_eq (I := maximalIdeal A.R) fun N => ?_⟩
    refine Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftAlgHom _ F hF N (X i)).trans ?_)
    have := (truncTotalAlgHom σ (OE E) N).commutes (MvPolynomial.X i)
    rw [alg_eq, MvPolynomial.coe_X] at this
    change Ideal.quotientMapₐ _ _ (hle N) (truncTotalAlgHom σ (OE E) N (X i)) = _
    rw [this]
    exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X a i)

end LocalLiftingRing.A
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Matrix.GeneralLinearGroup

namespace LocalLiftingRing.A
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {H : Subgroup G} {ρb : Rep n (kl l)}

theorem alg_mem (A : CompleteNoetherianLocalAlgebra E) {o : OE E} : algebraMap _ A.R o ∈ maximalIdeal A.R ↔ ‖(o : Ql l)‖ < 1 :=
  ⟨fun h => by_contra fun h1 => h ((unit_iff.2 h1).map _), A.lam o⟩
theorem exists_residue_ringHom_extending_rs (A : CompleteNoetherianLocalAlgebra E) : ∃ r : A.R →+* kl l, (∀ o, r (algebraMap _ _ o) = rs E o) ∧
    ∀ a ∈ maximalIdeal A.R, r a = 0 := by
  have h : Function.Surjective ((residue A.R).comp (algebraMap (OE E) A.R)) := fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    obtain ⟨o, ho⟩ := A.res a
    exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  refine ⟨(RingHom.liftOfSurjective _ h ⟨rs E, fun o ho => residue_eq_zero_iff_norm_lt_one₃.2 ((alg_mem A).1
    ((residue_eq_zero_iff _).1 ho))⟩).comp (residue _), fun o => ?_, fun a ha => ?_⟩
  · rw [RingHom.comp_apply, ← RingHom.comp_apply (residue A.R), RingHom.liftOfSurjective_comp_apply]
  · rw [RingHom.comp_apply, (residue_eq_zero_iff _).2 ha, map_zero]
noncomputable def rr (A : CompleteNoetherianLocalAlgebra E) : A.R →+* kl l := (exists_residue_ringHom_extending_rs A).choose
theorem residueMap_algebraMap₃ (A : CompleteNoetherianLocalAlgebra E) (o : OE E) : rr A (algebraMap _ _ o) = rs E o := (exists_residue_ringHom_extending_rs A).choose_spec.1 o
theorem ker_residueMap (A : CompleteNoetherianLocalAlgebra E) : RingHom.ker (rr A) = maximalIdeal A.R :=
  ((maximalIdeal.isMaximal _).eq_of_le (RingHom.ker_ne_top _) (exists_residue_ringHom_extending_rs A).choose_spec.2).symm
theorem residueMap_eq_iff_sub_mem_maximalIdeal (A : CompleteNoetherianLocalAlgebra E) {a : A.R} {o : OE E} : rr A a = rs E o ↔
    a - algebraMap _ _ o ∈ maximalIdeal A.R := by
  rw [← ker_residueMap, RingHom.mem_ker, map_sub, residueMap_algebraMap₃, sub_eq_zero]
theorem residueMap_algHom₂ {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) (r : R.R) : rr A (f r) = rr R r := by
  obtain ⟨o, ho⟩ := R.res r
  rw [(residueMap_eq_iff_sub_mem_maximalIdeal R).2 ho, residueMap_eq_iff_sub_mem_maximalIdeal]
  simpa using map_max f ho
theorem red_iff (A : CompleteNoetherianLocalAlgebra E) (u : GL (Fin n) A.R) (v : GL (Fin n) (kl l)) :
    (∀ i j, ∃ o : OE E, u.val i j - algebraMap _ _ o ∈ maximalIdeal A.R ∧ rs E o = v.val i j) ↔
      map (rr A) u = v := by
  refine ⟨fun h => ?_, fun h i j => ?_⟩
  · ext i j
    obtain ⟨o, h1, h2⟩ := h i j
    exact ((residueMap_eq_iff_sub_mem_maximalIdeal A).2 h1).trans h2
  · obtain ⟨o, ho⟩ := A.res (u.val i j)
    exact ⟨o, ho, h ▸ ((residueMap_eq_iff_sub_mem_maximalIdeal A).2 ho).symm⟩
theorem GL_lift (A : CompleteNoetherianLocalAlgebra E) (m : Matrix (Fin n) (Fin n) A.R) (v : GL (Fin n) (kl l))
    (h : ∀ i j, rr A (m i j) = v.val i j) : ∃ u : GL (Fin n) A.R, u.val = m := by
  have h1 : (rr A).mapMatrix m = v.val := by ext i j; exact h i j
  have h2 : IsUnit m.det := by
    rw [← notMem_maximalIdeal, ← ker_residueMap, RingHom.mem_ker, RingHom.map_det, h1]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 v.isUnit).ne_zero
  exact (Matrix.isUnit_iff_isUnit_det _).2 h2

noncomputable def quotientCompleteLocal (S : CompleteNoetherianLocalAlgebra E) (J : Ideal S.R) (hJ : J ≤ maximalIdeal S.R) : CompleteNoetherianLocalAlgebra E :=
  have : Nontrivial (S.R ⧸ J) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hJ)
  have : IsLocalRing (S.R ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have e : (maximalIdeal S.R).map (Ideal.Quotient.mk J) = maximalIdeal (S.R ⧸ J) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have := S.complete
  have : IsPrecomplete (maximalIdeal (S.R ⧸ J)) (S.R ⧸ J) :=
    e ▸ prec_surj _ Ideal.Quotient.mk_surjective
  { R := S.R ⧸ J
    complete := ⟨⟩
    lam := fun o ho => e ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk J) (S.lam o ho)
    res := fun r => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact (S.res r).imp fun o ho => e ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk J) ho }
theorem quot_max (S : CompleteNoetherianLocalAlgebra E) (J : Ideal S.R) (hJ : J ≤ maximalIdeal S.R) :
    maximalIdeal (quotientCompleteLocal S J hJ).R = (maximalIdeal S.R).map (Ideal.Quotient.mk J) :=
  (map_maximalIdeal_of_surjective (S := (quotientCompleteLocal S J hJ).R) _ Ideal.Quotient.mk_surjective).symm

section
variable {B C : Type} [CommRing B] [CommRing C]
def Cong (I : Ideal B) (u v : GL (Fin n) B) : Prop := ∀ i j, u.val i j - v.val i j ∈ I
theorem cong_iff (φ : B →+* C) {u v : GL (Fin n) B} :
    Cong (RingHom.ker φ) u v ↔ map φ u = map φ v := by
  simp only [Cong, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact ⟨fun h => by ext i j; exact h i j,
    fun h i j => congrArg (fun u : GL (Fin n) C => u.val i j) h⟩
theorem cong_mk {I : Ideal B} {u v : GL (Fin n) B} :
    Cong I u v ↔ map (Ideal.Quotient.mk I) u = map (Ideal.Quotient.mk I) v := by
  rw [← cong_iff, Ideal.mk_ker]
theorem Cong.mono {I J : Ideal B} {u v : GL (Fin n) B} (h : Cong I u v) (e : I ≤ J) : Cong J u v :=
  fun i j => e (h i j)
theorem Cong.symm {I : Ideal B} {u v : GL (Fin n) B} (h : Cong I u v) : Cong I v u :=
  cong_mk.2 (cong_mk.1 h).symm
theorem Cong.trans {I : Ideal B} {u v w : GL (Fin n) B} (h : Cong I u v) (h' : Cong I v w) :
    Cong I u w := cong_mk.2 ((cong_mk.1 h).trans (cong_mk.1 h'))
theorem Cong.mul {I : Ideal B} {u v u' v' : GL (Fin n) B} (h : Cong I u v) (h' : Cong I u' v') :
    Cong I (u * u') (v * v') := cong_mk.2 (by rw [map_mul, map_mul, cong_mk.1 h, cong_mk.1 h'])

omit [Fact l.Prime] in
theorem cong_pow_prime_pow_one {𝔟 : Ideal B} (hl : (l : B) ∈ 𝔟) {u : GL (Fin n) B} (h : Cong 𝔟 u 1) (k : ℕ) :
    Cong (𝔟 ^ (k + 1)) (u ^ l ^ k) 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ l, pow_mul]
    set v := u ^ l ^ k
    have h1 : (Ideal.Quotient.mk 𝔟).mapMatrix v.val = 1 :=
      congrArg Units.val ((cong_mk.1 (ih.mono (Ideal.pow_le_self k.succ_ne_zero))).trans (map_one _))
    have h2 : (Ideal.Quotient.mk 𝔟).mapMatrix (∑ i ∈ Finset.range l, v.val ^ i) = 0 := by
      simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul (B ⧸ 𝔟), ← map_natCast (Ideal.Quotient.mk 𝔟),
        Ideal.Quotient.eq_zero_iff_mem.2 hl, zero_smul]
    intro i j
    rw [← Matrix.sub_apply, Units.val_pow_eq_pow_val, Units.val_one, ← mul_geom_sum,
      Matrix.mul_apply, pow_succ]
    exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_mul (ih i a)
      (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun h2 a) j))
omit [Fact l.Prime] in
theorem lpow' {𝔟 : Ideal B} (hl : (l : B) ∈ 𝔟) {u : GL (Fin n) B} (h : Cong 𝔟 u 1) (φ : B →+* C)
    {k : ℕ} (hk : 𝔟 ^ k ≤ RingHom.ker φ) : ∃ a : ℕ, map φ u ^ l ^ a = 1 :=
  ⟨k, by
    rw [← map_pow, ← map_one (map (n := Fin n) φ), ← cong_iff]
    exact (cong_pow_prime_pow_one hl h k).mono ((Ideal.pow_le_pow_right k.le_succ).trans hk)⟩
end

theorem l_mem (A : CompleteNoetherianLocalAlgebra E) : (l : A.R) ∈ maximalIdeal A.R := by simpa using A.lam l norm_natCast_coefficientRing_lt_one

theorem GL_lim (A : CompleteNoetherianLocalAlgebra E) (t : ℕ → GL (Fin n) A.R)
    (h : ∀ N, Cong (maximalIdeal A.R ^ (N + 1)) (t N) (t (N + 1))) :
    ∃ u, ∀ N, Cong (maximalIdeal A.R ^ (N + 1)) u (t N) := by
  have := A.complete
  choose m hm using fun i j => prec_ex (I := maximalIdeal A.R) (fun N => (t N).val i j)
    (cauchy_of fun N => Ideal.pow_le_pow_right N.le_succ (h N i j))
  have h1 : ∀ N i j, m i j - (t N).val i j ∈ maximalIdeal A.R ^ (N + 1) := fun N i j => by
    simpa using neg_mem (add_mem (h N i j) (hm i j (N + 1)))
  obtain ⟨u, hu⟩ := GL_lift A (Matrix.of m) (map (rr A) (t 0)) fun i j => by
    have := h1 0 i j
    rw [zero_add, pow_one, ← ker_residueMap, RingHom.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  exact ⟨u, fun N i j => hu ▸ h1 N i j⟩

theorem least (S : CompleteNoetherianLocalAlgebra E) (N : ℕ) (P : Ideal S.R → Prop) (h0 : P (maximalIdeal S.R))
    (hP : ∀ J J', maximalIdeal S.R ^ (N + 1) ≤ J → maximalIdeal S.R ^ (N + 1) ≤ J' → P J → P J' →
      P (J ⊓ J')) : ∃ J, (maximalIdeal S.R ^ (N + 1) ≤ J ∧ P J) ∧
      ∀ J', maximalIdeal S.R ^ (N + 1) ≤ J' → P J' → J ≤ J' := by
  have hle : maximalIdeal S.R ^ (N + 1) ≤ maximalIdeal S.R := Ideal.pow_le_self N.succ_ne_zero
  have : IsArtinianRing (quotientCompleteLocal S _ hle).R := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2
    ⟨N + 1, by rw [quot_max]; exact map_mk_pow _ _⟩
  have hA : IsArtinianRing (S.R ⧸ maximalIdeal S.R ^ (N + 1)) := this
  have cm : ∀ J, maximalIdeal S.R ^ (N + 1) ≤ J →
      (J.map (Ideal.Quotient.mk (maximalIdeal S.R ^ (N + 1)))).comap (Ideal.Quotient.mk _) = J :=
    fun J h => by rw [Ideal.comap_map_mk]; exact h
  obtain ⟨J, hJ, hm⟩ := (wellFounded_lt (α := Ideal (S.R ⧸ maximalIdeal S.R ^ (N + 1)))).has_min
    {J | P (J.comap (Ideal.Quotient.mk _))} ⟨_, by rw [Set.mem_ofPred_eq, cm _ hle]; exact h0⟩
  have h1 : maximalIdeal S.R ^ (N + 1) ≤ J.comap (Ideal.Quotient.mk _) := fun x hx => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact zero_mem _
  refine ⟨_, ⟨h1, hJ⟩, fun J' h2 h3 => ?_⟩
  have h4 := cm _ (le_inf h1 h2)
  have h5 := eq_of_le_of_not_lt (Ideal.map_le_iff_le_comap.2 inf_le_left)
    (hm _ (by rw [Set.mem_ofPred_eq, h4]; exact hP _ _ h1 h2 hJ h3))
  rw [← h5, h4]
  exact inf_le_right

end LocalLiftingRing.A
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Matrix.GeneralLinearGroup

namespace LocalLiftingRing.A
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

structure Dat (E : Cf l) (n : ℕ) where
  H : Subgroup G
  ρb : Rep n (kl l)
  K : Fld
  Γ : Finset G
  S : CompleteNoetherianLocalAlgebra E
  M : Rep n S.R
  sub : ∀ γ ∈ Γ, γ ∈ H
  ker : ∀ g ∈ H, g ∈ Gal K → ρb g = 1
  gen : ∀ (Q : Type) [Group Q] (f : G → Q), IsHom H f → Sm H f →
    (∀ g ∈ H, g ∈ Gal K → ∃ a : ℕ, f g ^ l ^ a = 1) → ∀ g ∈ H, f g ∈ Subgroup.closure (f '' Γ)

namespace Dat
variable (D : Dat E n) {B C : Type} [CommRing B] [CommRing C]

structure Tr (φ : D.S.R →+* B) (τ : Rep n B) : Prop where
  hom : IsHom D.H τ
  sm : Sm D.H τ
  pw : ∀ g ∈ D.H, g ∈ Gal D.K → ∃ a : ℕ, τ g ^ l ^ a = 1
  val : ∀ γ ∈ D.Γ, map φ (D.M γ) = τ γ

theorem pair {φ : D.S.R →+* B} {τ : Rep n B} {φ' : D.S.R →+* C} {τ' : Rep n C} (h : D.Tr φ τ)
    (h' : D.Tr φ' τ') : ∀ g ∈ D.H, ∃ m, map φ m = τ g ∧ map φ' m = τ' g := by
  intro g hg
  have h1 := D.gen _ (fun g => (τ g, τ' g)) (fun a ha b hb => by
    simp [h.hom a ha b hb, h'.hom a ha b hb]) (by
      obtain ⟨N, fd, hN⟩ := h.sm
      obtain ⟨N', fd', hN'⟩ := h'.sm
      exact ⟨N ⊔ N', inferInstance, fun g hg hg' => Prod.ext (hN g hg (Gal_anti le_sup_left hg'))
        (hN' g hg (Gal_anti le_sup_right hg'))⟩) (fun g hg hg' => by
      obtain ⟨a, ha⟩ := h.pw g hg hg'
      obtain ⟨b, hb⟩ := h'.pw g hg hg'
      refine ⟨a + b, Prod.ext ?_ ?_⟩
      · simp [pow_add, pow_mul, ha]
      · simp [add_comm a, pow_add, pow_mul, hb]) g hg
  have h2 : Subgroup.closure ((fun g => (τ g, τ' g)) '' D.Γ) ≤ ((map φ).prod (map φ')).range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨D.M γ, Prod.ext (h.val γ hγ) (h'.val γ hγ)⟩
  obtain ⟨m, hm⟩ := h2 h1
  exact ⟨m, congrArg Prod.fst hm, congrArg Prod.snd hm⟩

structure Gd (J : Ideal D.S.R) (t : Rep n D.S.R) : Prop where
  le : J ≤ maximalIdeal D.S.R
  hom : ∀ a ∈ D.H, ∀ b ∈ D.H, Cong J (t (a * b)) (t a * t b)
  sm : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ D.H, g ∈ Gal N → Cong J (t g) 1
  red : ∀ g ∈ D.H, map (rr D.S) (t g) = D.ρb g
  val : ∀ γ ∈ D.Γ, Cong J (D.M γ) (t γ)

variable {D} {J J' : Ideal D.S.R} {t t' : Rep n D.S.R}
theorem Gd.mono (h : D.Gd J t) (e : J ≤ J') (e' : J' ≤ maximalIdeal D.S.R) : D.Gd J' t :=
  ⟨e', fun a ha b hb => (h.hom a ha b hb).mono e,
    h.sm.imp fun _ h => ⟨h.1, fun g hg hg' => (h.2 g hg hg').mono e⟩, h.red,
    fun γ hγ => (h.val γ hγ).mono e⟩
theorem Gd.congr (h : D.Gd J t) (e : ∀ g ∈ D.H, Cong J (t' g) (t g)) : D.Gd J t' :=
  ⟨h.le, fun a ha b hb => ((e _ (D.H.mul_mem ha hb)).trans (h.hom a ha b hb)).trans
    ((e a ha).mul (e b hb)).symm,
    h.sm.imp fun _ h => ⟨h.1, fun g hg hg' => (e g hg).trans (h.2 g hg hg')⟩,
    fun g hg => ((cong_iff _).1 ((e g hg).mono (ker_residueMap D.S ▸ h.le))).trans (h.red g hg),
    fun γ hγ => (h.val γ hγ).trans (e γ (D.sub γ hγ)).symm⟩
theorem Gd.tr (h : D.Gd J t) {N : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ J) :
    D.Tr (Ideal.Quotient.mk J) (push (Ideal.Quotient.mk J) t) := by
  refine ⟨fun a ha b hb => (cong_mk.1 (h.hom a ha b hb)).trans (map_mul _ _ _),
    h.sm.imp fun _ h => ⟨h.1, fun g hg hg' => (cong_mk.1 (h.2 g hg hg')).trans (map_one _)⟩,
    fun g hg hg' => lpow' (l_mem D.S) ?_ _ (by rwa [Ideal.mk_ker]), fun γ hγ => cong_mk.1 (h.val γ hγ)⟩
  rw [← ker_residueMap, cong_iff, h.red g hg, D.ker g hg hg', map_one]
theorem Gd.pair (h : D.Gd J t) (h' : D.Gd J' t') {N N' : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ J)
    (hN' : maximalIdeal D.S.R ^ N' ≤ J') : ∀ g ∈ D.H, ∃ m, Cong J m (t g) ∧ Cong J' m (t' g) :=
  fun g hg => (D.pair (h.tr hN) (h'.tr hN') g hg).imp fun _ h => ⟨cong_mk.2 h.1, cong_mk.2 h.2⟩
theorem Gd.inf (h : D.Gd J t) (h' : D.Gd J' t') {N N' : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ J)
    (hN' : maximalIdeal D.S.R ^ N' ≤ J') : ∃ m, D.Gd (J ⊓ J') m := by
  choose! m h1 h2 using h.pair h' hN hN'
  have a := h.congr h1
  have b := h'.congr h2
  obtain ⟨K, fd, hK⟩ := a.sm
  obtain ⟨K', fd', hK'⟩ := b.sm
  exact ⟨m, inf_le_left.trans h.le, fun x hx y hy i j => ⟨a.hom x hx y hy i j, b.hom x hx y hy i j⟩,
    ⟨K ⊔ K', inferInstance, fun g hg hg' i j => ⟨hK g hg (Gal_anti le_sup_left hg') i j,
      hK' g hg (Gal_anti le_sup_right hg') i j⟩⟩, a.red, fun x hx i j => ⟨a.val x hx i j, b.val x hx i j⟩⟩

theorem exists_gd_cong_of_lift (A : CompleteNoetherianLocalAlgebra E) {σ : Rep n A.R} (h : IsLift E D.H D.ρb (maximalIdeal A.R) σ)
    (φ : D.S.R →ₐ[OE E] A.R) (hφ : ∀ γ ∈ D.Γ, map (φ : D.S.R →+* A.R) (D.M γ) = σ γ) (N : ℕ) :
    ∃ t, D.Gd ((maximalIdeal A.R ^ (N + 1)).comap φ) t ∧
      ∀ g ∈ D.H, Cong (maximalIdeal A.R ^ (N + 1)) (map (φ : D.S.R →+* A.R) (t g)) (σ g) := by
  let π := Ideal.Quotient.mk (maximalIdeal A.R ^ (N + 1))
  have hl := lift_push h (Ideal.Quotient.mkₐ (OE E) (maximalIdeal A.R ^ (N + 1))) Ideal.le_comap_map
  have hr : ∀ g ∈ D.H, map (rr A) (σ g) = D.ρb g := fun g hg => (red_iff A _ _).1 (h.red g hg)
  have h1 : D.Tr (π.comp φ) (push π σ) := ⟨hl.hom, sm_of_cont_of_pow_eq_bot (map_mk_pow _ _) hl.cont,
    fun g hg hg' => lpow' (l_mem A) (by
      rw [← ker_residueMap, cong_iff, hr g hg, D.ker g hg hg', map_one]) _ Ideal.mk_ker.ge,
    fun γ hγ => congrArg (map π) (hφ γ hγ)⟩
  choose! t ht _ using D.pair h1 h1
  have e : (maximalIdeal A.R ^ (N + 1)).comap φ = RingHom.ker (π.comp φ) := by
    ext x; simp [π, Ideal.Quotient.eq_zero_iff_mem]
  have hle := Ideal.pow_le_self (I := maximalIdeal A.R) N.succ_ne_zero
  have h2 : ∀ g ∈ D.H, Cong _ (map (φ : D.S.R →+* A.R) (t g)) (σ g) := fun g hg => cong_mk.2 (ht g hg)
  refine ⟨t, ⟨fun x hx => ?_, fun a ha b hb => ?_, h1.sm.imp fun K hK => ⟨hK.1, fun g hg hg' => ?_⟩,
    fun g hg => ?_, fun γ hγ => ?_⟩, h2⟩
  · rw [← ker_residueMap, RingHom.mem_ker, ← residueMap_algHom₂ φ, ← RingHom.mem_ker, ker_residueMap]
    exact hle hx
  · rw [e, cong_iff, map_mul, ht a ha, ht b hb, ht _ (D.H.mul_mem ha hb), h1.hom a ha b hb]
  · rw [e, cong_iff, map_one, ht g hg, hK.2 g hg hg']
  · rw [← hr g hg, ← (cong_iff _).1 ((h2 g hg).mono (ker_residueMap A ▸ hle))]
    ext i j
    exact (residueMap_algHom₂ φ _).symm
  · rw [e, cong_iff, ht γ (D.sub γ hγ), h1.val γ hγ]

theorem tower (h0 : ∃ t, D.Gd (maximalIdeal D.S.R) t) : ∃ (I : Ideal D.S.R) (t : ℕ → Rep n D.S.R),
    (∀ N, D.Gd (I ⊔ maximalIdeal D.S.R ^ (N + 1)) (t N)) ∧
    ∀ N J t, maximalIdeal D.S.R ^ (N + 1) ≤ J → D.Gd J t → I ≤ J := by
  choose J hJ hm using fun N => least D.S N (fun J => ∃ t, D.Gd J t) h0
    fun J J' h h' ⟨t, ht⟩ ⟨t', ht'⟩ => ht.inf ht' h h'
  choose t ht using fun N => (hJ N).2
  have hp : ∀ N, maximalIdeal D.S.R ^ (N + 1) ≤ maximalIdeal D.S.R := fun N =>
    Ideal.pow_le_self N.succ_ne_zero
  have anti : Antitone J := antitone_nat_of_succ_le fun N => hm _ _
    ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans (hJ N).1) ⟨_, ht N⟩
  have step : ∀ N (x : J N), ∃ y : J (N + 1), x.1 - y.1 ∈ maximalIdeal D.S.R ^ (N + 1) := by
    intro N x
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hm N (J (N + 1) ⊔ _) le_sup_right
      ⟨_, (ht (N + 1)).mono le_sup_left (sup_le (ht _).le (hp N))⟩ x.2)
    exact ⟨⟨y, hy⟩, by simpa [← e] using hz⟩
  choose nx hnx using step
  refine ⟨⨅ N, J N, t, fun N => ?_, fun N J' t' h h' => (iInf_le _ N).trans (hm N _ h ⟨_, h'⟩)⟩
  refine (ht N).mono (fun x hx => ?_) (sup_le ((iInf_le _ N).trans (ht N).le) (hp N))
  let s : ∀ k, J (N + k) := fun k => Nat.rec ⟨x, hx⟩ (fun k y => nx (N + k) y) k
  have hs : ∀ k, (s k).1 - (s (k + 1)).1 ∈ maximalIdeal D.S.R ^ (N + k + 1) := fun k => hnx _ _
  have := D.S.complete
  obtain ⟨y, hy⟩ := prec_ex (I := maximalIdeal D.S.R) (fun k => (s k).1)
    (cauchy_of fun k => Ideal.pow_le_pow_right (by omega) (hs k))
  have h1 : ∀ k, x - (s k).1 ∈ maximalIdeal D.S.R ^ (N + 1) := fun k => by
    induction k with
    | zero => exact (sub_self x).symm ▸ zero_mem _
    | succ k ih => simpa using add_mem ih (Ideal.pow_le_pow_right (by omega) (hs k))
  refine Submodule.mem_sup.2 ⟨y, (Submodule.mem_iInf _).2 fun k => ?_, x - y, ?_, by simp⟩
  · simpa using sub_mem (anti (by omega : k ≤ N + (k + 1)) (s (k + 1)).2) ((hJ k).1 (hy (k + 1)))
  · simpa using add_mem (h1 (N + 1)) (hy (N + 1))

end Dat
end LocalLiftingRing.A
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Matrix.GeneralLinearGroup

namespace LocalLiftingRing.A
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem cong_haus (A : CompleteNoetherianLocalAlgebra E) {u v : GL (Fin n) A.R}
    (h : ∀ N, Cong (maximalIdeal A.R ^ (N + 1)) u v) : u = v :=
  GL_haus (maximalIdeal A.R) fun N => cong_mk.1 ((h N).mono (Ideal.pow_le_pow_right N.le_succ))
theorem Cong.map {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) {u v : GL (Fin n) R.R} {N : ℕ}
    (h : Cong (maximalIdeal R.R ^ N) u v) :
    Cong (maximalIdeal A.R ^ N) (map (f : R.R →+* A.R) u) (map (f : R.R →+* A.R) v) := fun i j => by
  have := Ideal.le_comap_pow f N
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f) (fun _ => map_max f) N (h i j))
  rw [Ideal.mem_comap, map_sub] at this
  exact this

theorem Dat.univ (D : Dat E n) (h0 : ∃ t, D.Gd (maximalIdeal D.S.R) t)
    (hu : ∀ (A : CompleteNoetherianLocalAlgebra E) (f f' : D.S.R →ₐ[OE E] A.R),
      (∀ γ ∈ D.Γ, map (f : D.S.R →+* A.R) (D.M γ) = map (f' : D.S.R →+* A.R) (D.M γ)) → f = f')
    (he : ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep n A.R), (∀ g ∈ D.H, map (rr A) (σ g) = D.ρb g) →
      ∃ f : D.S.R →ₐ[OE E] A.R, ∀ γ ∈ D.Γ, map (f : D.S.R →+* A.R) (D.M γ) = σ γ) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), IsUniv E D.H D.ρb R ρ := by
  obtain ⟨I, t, ht, hI⟩ := Dat.tower h0
  have hle : I ≤ maximalIdeal D.S.R := le_sup_left.trans (ht 0).le
  let R := quotientCompleteLocal D.S I hle
  let π : D.S.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) I
  have key : ∀ N {u v : GL (Fin n) D.S.R}, Cong (I ⊔ maximalIdeal D.S.R ^ N) u v →
      Cong (maximalIdeal R.R ^ N) (map (π : D.S.R →+* R.R) u) (map (π : D.S.R →+* R.R) v) :=
    fun N u v h i j => by
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (h i j)
      rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow, ← quot_max D.S I hle,
        map_sub] at this
      exact this
  have hlim : ∀ g ∈ D.H, ∃ u, ∀ N, Cong (maximalIdeal R.R ^ (N + 1)) u
      (map (π : D.S.R →+* R.R) (t N g)) := fun g hg => GL_lim R _ fun N => by
    obtain ⟨m, h1, h2⟩ := (ht N).pair (ht (N + 1)) le_sup_right le_sup_right g hg
    exact key _ (h1.symm.trans (h2.mono (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ _)) _)))
  choose! ρ hρ using hlim
  have hval : ∀ γ ∈ D.Γ, ρ γ = map (π : D.S.R →+* R.R) (D.M γ) := fun γ hγ => cong_haus R fun N =>
    (hρ γ (D.sub γ hγ) N).trans (key _ ((ht N).val γ hγ)).symm
  refine ⟨R, ρ, ⟨fun a ha b hb => cong_haus R fun N => ?_, fun N => ?_, fun g hg => ?_⟩,
    fun A σ hσ => ?_⟩
  · have := key _ ((ht N).hom a ha b hb)
    rw [map_mul] at this
    exact ((hρ _ (D.H.mul_mem ha hb) N).trans this).trans ((hρ a ha N).mul (hρ b hb N)).symm
  · obtain ⟨K, fd, hK⟩ := (ht N).sm
    refine ⟨Gal K, (isOpen_Gal K).mem_nhds (Gal K).one_mem, fun g hg hg' => ?_⟩
    have := key _ (hK g hg' hg)
    rw [map_one] at this
    exact ((hρ g hg' N).trans this).mono (Ideal.pow_le_pow_right N.le_succ)
  · rw [red_iff, ← (ht 0).red g hg, (cong_iff _).1 ((hρ g hg 0).mono (by simp [ker_residueMap]))]
    ext i j
    exact residueMap_algHom₂ π _
  obtain ⟨φ, hφ⟩ := he A σ fun g hg => (red_iff A _ _).1 (hσ.red g hg)
  choose s hs hs' using Dat.exists_gd_cong_of_lift A hσ φ hφ
  have hp : ∀ N, maximalIdeal D.S.R ^ (N + 1) ≤ (maximalIdeal A.R ^ (N + 1)).comap φ := fun N =>
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap φ) (fun _ => map_max φ) _).trans
      (Ideal.le_comap_pow φ _)
  have hI' := fun N => hI N _ _ (hp N) (hs N)
  let f : R.R →ₐ[OE E] A.R := Ideal.Quotient.liftₐ I φ fun a ha =>
    haus_eq (I := maximalIdeal A.R) fun N => by
      simpa using Ideal.pow_le_pow_right N.le_succ (Ideal.mem_comap.1 (hI' N ha))
  have hf : ∀ g ∈ D.H, push (f : R.R →+* A.R) ρ g = σ g := fun g hg => cong_haus A fun N => by
    obtain ⟨m, h1, h2⟩ := (ht N).pair (hs N) le_sup_right (hp N) g hg
    have h3 := (h1.mono (sup_le (hI' N) (hp N))).symm.trans h2
    refine (((hρ g hg N).map f).trans fun i j => ?_).trans (hs' N g hg)
    have := Ideal.mem_comap.1 (h3 i j)
    rw [map_sub] at this
    exact this
  refine ⟨f, hf, fun f' hf' => Ideal.Quotient.algHom_ext _ (hu A _ _ fun γ hγ => ?_)⟩
  have := (hf' γ (D.sub γ hγ)).trans (hf γ (D.sub γ hγ)).symm
  simp only [push, hval γ hγ] at this
  exact this

theorem _root_.LocalLiftingRing.univEx : T.UnivEx := fun l n _ E H ρb fd hG ⟨h1, ⟨K, fK, hK⟩, h3⟩ => by
  obtain ⟨Γ, hΓ, hgen⟩ := hG.2 K fK
  obtain ⟨S, x, hx, hS⟩ := ps_UP fd (Γ × Fin n × Fin n)
  choose! o ho using h3
  choose! t₀ ht₀ using fun g (hg : g ∈ H) => GL_lift S (Matrix.of fun i j => algebraMap _ _ (o g i j))
    (ρb g) fun i j => (residueMap_algebraMap₃ S _).trans (ho g hg i j)
  have hr : ∀ (γ : Γ) i j, rr S (algebraMap _ _ (o γ i j) + x (γ, i, j)) = (ρb γ).val i j :=
    fun γ i j => ((residueMap_eq_iff_sub_mem_maximalIdeal S).2 (by simpa using hx _)).trans (ho γ (hΓ γ γ.2) i j)
  choose! M hM using fun γ (hγ : γ ∈ Γ) => GL_lift S
    (Matrix.of fun i j => algebraMap _ _ (o γ i j) + x (⟨γ, hγ⟩, i, j)) (ρb γ) (hr ⟨γ, hγ⟩)
  have e₀ : ∀ g ∈ H, map (rr S) (t₀ g) = ρb g := fun g hg => by
    ext i j
    exact (congrArg (fun m => rr S (m i j)) (ht₀ g hg)).trans ((residueMap_algebraMap₃ S _).trans (ho g hg i j))
  have eM : ∀ (A : CompleteNoetherianLocalAlgebra E) (f : S.R →ₐ[OE E] A.R) (γ : Γ) i j, (map (f : S.R →+* A.R) (M γ)).val i j =
      algebraMap _ _ (o γ i j) + f (x (γ, i, j)) := fun A f γ i j =>
    (congrArg (fun m => f (m i j)) (hM γ γ.2)).trans (by simp)
  refine Dat.univ ⟨H, ρb, K, Γ, S, M, hΓ, hK, hgen⟩ ⟨t₀, le_rfl, fun a ha b hb => ?_,
    ⟨K, fK, fun g hg hg' => ?_⟩, e₀, fun γ hγ => ?_⟩ (fun A f f' h => (hS A).1 _ _ ?_)
    fun A σ hσ => ?_
  · rw [← ker_residueMap, cong_iff, map_mul, e₀ a ha, e₀ b hb, e₀ _ (H.mul_mem ha hb), h1 a ha b hb]
  · rw [← ker_residueMap, cong_iff, map_one, e₀ g hg, hK g hg hg']
  · rw [← ker_residueMap, cong_iff, e₀ γ (hΓ γ hγ)]
    ext i j
    exact (congrArg (fun m => rr S (m i j)) (hM γ hγ)).trans (hr ⟨γ, hγ⟩ i j)
  · rintro ⟨γ, i, j⟩
    have := eM A f γ i j
    rw [h γ γ.2, eM A f' γ i j] at this
    exact (add_left_cancel this).symm
  · obtain ⟨f, hf⟩ := (hS A).2 (fun p => (σ p.1).val p.2.1 p.2.2 - algebraMap _ _ (o p.1 p.2.1 p.2.2))
      fun p => (residueMap_eq_iff_sub_mem_maximalIdeal A).1 ((congrArg (fun u : GL _ _ => u.val p.2.1 p.2.2)
        (hσ _ (hΓ _ p.1.2))).trans (ho _ (hΓ _ p.1.2) _ _).symm)
    refine ⟨f, fun γ hγ => ?_⟩
    ext i j
    rw [eM A f ⟨γ, hγ⟩, hf]
    simp

theorem mem_span_prime_pow_iff_norm_le {x : Ol l} {N : ℕ} :
    x ∈ Ideal.span {(l : Ol l)} ^ N ↔ ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ N := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h0 : (l : Ql l) ^ N ≠ 0 := pow_ne_zero _ l_ne
  refine ⟨?_, fun h => ⟨⟨x / l ^ N, mem_padicClosureIntegers_iff_norm_le_one₂.2 ?_⟩, Subtype.ext ?_⟩⟩
  · rintro ⟨c, rfl⟩
    simpa using mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) N) (mem_padicClosureIntegers_iff_norm_le_one₂.1 c.2)
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
  · simp [mul_div_cancel₀ _ h0]

theorem cont_of_rep {H : Subgroup G} {σ : Rep n (Ol l)} (h : IsRep H σ) :
    Cont H (Ideal.span {(l : Ol l)}) σ := fun N => by
  have h1 : ∀ᶠ g in nhdsWithin (1 : G) H, ∀ i j,
      ‖(gen σ g).val i j - (gen σ 1).val i j‖ < ‖(l : Ql l)‖ ^ N :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (continuousWithinAt_pi.1
        (continuousWithinAt_pi.1 (h.2 1 H.one_mem) i) j) _ (pow_pos (norm_pos_iff.2 l_ne) N)
  refine ⟨_, eventually_nhdsWithin_iff.1 h1, fun g hg hg' i j => mem_span_prime_pow_iff_norm_le.2 ?_⟩
  rw [← Units.val_one, ← IsHom.one h.1]
  exact (hg hg' i j).le

theorem _root_.LocalLiftingRing.defFld : T.DefFld := fun l n _ H σ hG hσ => by
  have hc := cont_of_rep hσ
  let π := fun N => Ideal.Quotient.mk (Ideal.span {(l : Ol l)} ^ N)
  have hs : ∀ N, Sm H (push (π N) σ) := fun N => by
    obtain ⟨U, hU, h1⟩ := hc N
    obtain ⟨K, fd, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
    exact ⟨K, fd, fun g hg hg' => (cong_mk.1 (show Cong _ (σ g) 1 from h1 g (hK hg') hg)).trans (map_one _)⟩
  obtain ⟨K, fK, hK⟩ := hs 1
  obtain ⟨Γ, hΓ, hgen⟩ := hG.2 K fK
  let S : Set (Ql l) := Set.range fun p : Γ × Fin n × Fin n => (gen σ p.1).val p.2.1 p.2.2
  let E := IntermediateField.adjoin ℚ_[l] S
  have : Finite S := Set.finite_range _
  have fd : FiniteDimensional ℚ_[l] E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E, fd, fun g hg i j => ?_⟩
  have hcl : IsClosed (E : Set (Ql l)) :=
    @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ E.toSubalgebra.toSubmodule fd
  let L := (map (n := Fin n) (algebraMap E (Ql l))).range.comap (map (algebraMap (Ol l) (Ql l)))
  have hL : ∀ γ ∈ Γ, σ γ ∈ L := fun γ hγ => by
    let m : Matrix (Fin n) (Fin n) E := fun i j =>
      ⟨(gen σ γ).val i j, IntermediateField.subset_adjoin _ _ ⟨(⟨γ, hγ⟩, i, j), rfl⟩⟩
    have hm : (algebraMap E (Ql l)).mapMatrix m = (gen σ γ).val := rfl
    refine ⟨mkOfDetNeZero m fun h => ?_, Units.ext hm⟩
    refine ((Matrix.isUnit_iff_isUnit_det _).1 (gen σ γ).isUnit).ne_zero ?_
    rw [← hm, ← RingHom.map_det, h, map_zero]
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (norm_l (l := l))
  have h1 := hgen _ _ (IsHom.push (π N) hσ.1) (hs N) (fun g hg hg' => lpow'
    (Ideal.mem_span_singleton_self _) (by
      rw [← pow_one (Ideal.span _), cong_mk, map_one]; exact hK g hg hg') _ Ideal.mk_ker.ge) g hg
  have h2 : Subgroup.closure (push (π N) σ '' Γ) ≤ L.map (map (π N)) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨σ γ, hL γ hγ, rfl⟩
  obtain ⟨u, ⟨v, hv⟩, hu⟩ := h2 h1
  refine ⟨v.val i j, (v.val i j).2, ?_⟩
  have h3 : ((v.val i j : E) : Ql l) = u.val i j :=
    congrArg (fun u : GL (Fin n) (Ql l) => u.val i j) hv
  rw [h3, dist_comm, dist_eq_norm]
  exact (mem_span_prime_pow_iff_norm_le.1 (cong_mk.2 hu i j)).trans_lt hN

end LocalLiftingRing.A
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace LocalLiftingRing.A
theorem prec_fin {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)
    [IsPrecomplete I R] [Module.Finite R M] : IsPrecomplete I M := by
  refine AdicCompletion.of_surjective_iff.1 fun y => ?_
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M y
  induction t using TensorProduct.inductionOn with
  | tmul r m =>
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I R r
    exact ⟨r • m, by
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
      exact (algebraMap_smul (AdicCompletion I R) r _).symm⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
theorem fin_of {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (a : R)
    [IsPrecomplete (Ideal.span {a}) R] [h : IsHausdorff (Ideal.span {algebraMap R B a}) B]
    (T : Submodule R B) (hT : T.FG) (hb : ∀ b, ∃ t ∈ T, b - t ∈ Ideal.span {algebraMap R B a}) :
    Module.Finite R B := by
  have e : (Ideal.span {a}).map (algebraMap R B) = Ideal.span {algebraMap R B a} := by
    rw [Ideal.map_span, Set.image_singleton]
  have : IsHausdorff (Ideal.span {a}) B := IsHausdorff.map_algebraMap_iff.1 (e ▸ h)
  have : Module.Finite R T := Module.Finite.iff_fg.2 hT
  have := prec_fin (M := T) (Ideal.span {a})
  refine .of_surjective T.subtype (surjective_of_mkQ_comp_surjective (I := Ideal.span {a}) fun b => ?_)
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  obtain ⟨t, ht, h1⟩ := hb b
  refine ⟨⟨t, ht⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
  rw [Ideal.smul_top_eq_map, e]
  exact h1

theorem ht_one {B : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B] {p q : Ideal B}
    [p.IsPrime] [q.IsPrime] (hp : p.height ≤ 1) (h0 : q ≠ ⊥) (h : q ≤ p) : q = p := by
  by_contra hne
  have h1 := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne h hne)
  have h2 := Ideal.height_strict_mono_of_isPrime_of_isPrime (bot_lt_iff_ne_bot.2 h0)
  exact absurd (Order.lt_one_iff.1 (h1.trans_le hp) ▸ h2) not_lt_bot
theorem one_prime {B : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B] {s : B}
    (h0 : s ≠ 0) (hs : s ∈ maximalIdeal B) (h : ∀ p : Ideal B, p.IsPrime → p ≠ ⊥ → s ∈ p)
    (p : Ideal B) [p.IsPrime] (hp : p ≠ ⊥) : p = maximalIdeal B := by
  have hf := (Ideal.span {s}).finite_minimalPrimes_of_isNoetherianRing B
  have key : ∀ x ∈ maximalIdeal B, x ≠ 0 → ∃ q ∈ (Ideal.span {s}).minimalPrimes, x ∈ q := by
    intro x hx hx0
    obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem _).2 hx)
    have := hq.isPrime
    have hxq : x ∈ q := hq.le (Ideal.mem_span_singleton_self x)
    obtain ⟨q', hq', hle⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2
      (h q this fun e => hx0 (by simpa [e] using hxq)))
    have := hq'.isPrime
    refine ⟨q', hq', ht_one (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq)
      (fun e => h0 ?_) hle ▸ hxq⟩
    simpa [e] using hq'.le (Ideal.mem_span_singleton_self s)
  obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime (s := hf.toFinset) (f := id) ⊥ ⊥
    (fun i hi _ _ => (hf.mem_toFinset.1 hi).isPrime) (I := maximalIdeal B)).1 fun x hx => by
      by_cases hx0 : x = 0
      · obtain ⟨q, hq, -⟩ := key s hs h0
        exact Set.mem_biUnion (by simpa using hq) (hx0 ▸ q.zero_mem)
      · obtain ⟨q, hq, h1⟩ := key x hx hx0
        exact Set.mem_biUnion (by simpa using hq) h1
  exact ht_one ((Ideal.height_mono hle).trans
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ (hf.mem_toFinset.1 hq))) hp
    (le_maximalIdeal Ideal.IsPrime.ne_top')

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem fg_pow (A : CompleteNoetherianLocalAlgebra E) (k : ℕ) :
    ∃ T : Submodule (OE E) A.R, T.FG ∧ ∀ b, ∃ t ∈ T, b - t ∈ maximalIdeal A.R ^ k := by
  induction k with
  | zero => exact ⟨⊥, Submodule.fg_bot, fun b => ⟨0, by simp⟩⟩
  | succ k ih =>
    obtain ⟨T, hT, h⟩ := ih
    obtain ⟨s, hs⟩ := (maximalIdeal A.R ^ k).fg_of_isNoetherianRing
    refine ⟨T ⊔ Submodule.span _ s, hT.sup ⟨s, rfl⟩, fun b => ?_⟩
    obtain ⟨t, ht, h1⟩ := h b
    have : ∀ c ∈ Ideal.span (s : Set A.R), ∃ u ∈ Submodule.span (OE E) (s : Set A.R),
        c - u ∈ maximalIdeal A.R ^ (k + 1) := fun c hc => by
      induction hc using Submodule.span_induction with
      | mem x hx => exact ⟨x, Submodule.subset_span hx, by simp⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu, hx⟩ := hx
        obtain ⟨v, hv, hy⟩ := hy
        exact ⟨u + v, add_mem hu hv, by convert add_mem hx hy using 1; ring⟩
      | smul a x hx' hx =>
        obtain ⟨u, hu, hx⟩ := hx
        obtain ⟨o, ho⟩ := A.res a
        refine ⟨o • u, Submodule.smul_mem _ _ hu, ?_⟩
        have h2 := Ideal.mul_mem_mul (show x ∈ maximalIdeal A.R ^ k from hs ▸ hx') ho
        rw [← pow_succ] at h2
        convert add_mem h2 (Ideal.mul_mem_left _ (algebraMap _ _ o) hx) using 1
        rw [Algebra.smul_def o, smul_eq_mul]; ring
    obtain ⟨u, hu, h2⟩ := this _ (hs ▸ h1)
    exact ⟨t + u, Submodule.add_mem_sup ht hu, by rwa [← sub_sub]⟩

theorem dens_a (fd : FiniteDimensional ℚ_[l] E) (R : CompleteNoetherianLocalAlgebra E) (𝔮 : Ideal R.R) (hq : 𝔮.IsPrime)
    (hl : (l : R.R) ∉ 𝔮) (r : R.R) (hr : r ∉ 𝔮) :
    ∃ x : R.R →ₐ[OE E] Ql l, 𝔮 ≤ RingHom.ker x ∧ x r ≠ 0 := by
  obtain ⟨P, ⟨hP, h1, h2⟩, hm⟩ := set_has_maximal_iff_noetherian.2 R.noeth
    {P : Ideal R.R | P.IsPrime ∧ 𝔮 ≤ P ∧ l * r ∉ P}
    ⟨𝔮, hq, le_rfl, fun h => (hq.mem_or_mem h).elim hl hr⟩
  let B := quotientCompleteLocal R P (le_maximalIdeal hP.ne_top)
  let π : R.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) P
  have hπ : ∀ a, π a = 0 ↔ a ∈ P := fun a => Ideal.Quotient.eq_zero_iff_mem
  have : IsDomain B.R := Ideal.Quotient.isDomain P
  have h3 : π (l * r) ≠ 0 := fun h => h2 ((hπ _).1 h)
  have h4 : (l : B.R) ≠ 0 := fun h => h3 (by simp [h])
  have h5 := one_prime h3 (map_max π (Ideal.mul_mem_right _ _ (l_mem R))) fun p hp h0 => by
    by_contra h
    have hle : P ≤ p.comap π := fun a ha => by simp [(hπ a).2 ha]
    refine hm (p.comap π) ⟨hp.comap π, h1.trans hle, h⟩ (lt_of_le_of_ne hle fun e => h0 ?_)
    refine eq_bot_iff.2 fun b hb => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (hπ b).2 (e ▸ hb)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal B.R)
    (J := Ideal.span {(l : B.R)}) (by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun p ⟨h, hp⟩ => (h5 p fun e => h4 ?_).ge
      simpa [e] using h (Ideal.mem_span_singleton_self _)) (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨T, hT, h6⟩ := fg_pow B k
  have := complO fd (a := l) (by simpa using l_ne) norm_natCast_coefficientRing_lt_one
  have : IsHausdorff (Ideal.span {algebraMap (OE E) B.R l}) B.R := .of_isLocalRing _ _ (by
    rw [Ne, Ideal.span_singleton_eq_top]; exact B.lam l norm_natCast_coefficientRing_lt_one)
  have : Module.Finite (OE E) B.R := fin_of (l : OE E) T hT fun b =>
    (h6 b).imp fun t h => ⟨h.1, by simpa using hk h.2⟩
  have : FaithfulSMul (OE E) B.R := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((injective_iff_map_eq_zero _).2 fun o ho => by_contra fun h0 => by
      have h0' : (o : Ql l) ≠ 0 := fun e => h0 (Subtype.ext e)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0') (norm_l (l := l))
      have := map_dvd (algebraMap _ B.R) (dvd_of_norm (b := l ^ N) h0' (by simpa using hN.le))
      rw [ho, zero_dvd_iff, map_pow, map_natCast] at this
      exact h4 (pow_eq_zero_iff' |>.1 this).1)
  let j : B.R →ₐ[OE E] Ql l := IsAlgClosed.lift
  have hj : Function.Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine Ideal.eq_bot_of_comap_eq_bot (R := OE E) (eq_bot_iff.2 fun o ho => ?_)
    exact Subtype.ext ((j.commutes o).symm.trans ho)
  refine ⟨j.comp π, fun a ha => by simp [(hπ a).2 (h1 ha)], fun h => h3 ?_⟩
  rw [map_mul, show π r = 0 from hj (h.trans (map_zero j).symm), mul_zero]

end LocalLiftingRing.A
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace LocalLiftingRing.A
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem exists_isIntegral_prime_pow_mul (R : CompleteNoetherianLocalAlgebra E) (c : Ql l ⊗[OE E] R.R) :
    ∃ k : ℕ, IsIntegral R.R ((l : Ql l ⊗[OE E] R.R) ^ k * c) := by
  have hl : IsIntegral R.R (l : Ql l ⊗[OE E] R.R) := by
    simpa using isIntegral_algebraMap (A := Ql l ⊗[OE E] R.R) (x := (l : R.R))
  induction c using TensorProduct.inductionOn with
  | tmul a r =>
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(l : Ql l) ^ k * a‖ ≤ 1 := by
      by_cases ha : a = 0
      · exact ⟨0, by simp [ha]⟩
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 ha)) (norm_l (l := l))
      exact ⟨k, by
        rw [norm_mul, norm_pow]
        exact ((le_div_iff₀ (norm_pos_iff.2 ha)).1 (by simpa using hk.le))⟩
    have h1 := ((integral_of_norm (E := E) hk).map
      (Algebra.TensorProduct.includeLeft (S := OE E) (R := OE E) (B := R.R))).tower_top (A := R.R)
    refine ⟨k, ?_⟩
    have h2 := h1.mul (isIntegral_algebraMap (x := r))
    rw [map_mul, map_pow, map_natCast, mul_assoc] at h2
    exact (show (a ⊗ₜ 1) * (1 ⊗ₜ r) = a ⊗ₜ[OE E] r by simp) ▸ h2
  | add a b ha hb =>
    obtain ⟨i, ha⟩ := ha
    obtain ⟨j, hb⟩ := hb
    have := ((hl.pow j).mul ha).add ((hl.pow i).mul hb)
    exact ⟨i + j, by rwa [← mul_assoc, ← mul_assoc, mul_comm (_ ^ j), ← mul_add, ← pow_add] at this⟩

theorem _root_.LocalLiftingRing.dens : T.Dens := fun l _ E R fd => by
  refine ⟨dens_a fd R, fun 𝔭 hp c hc => ?_⟩
  let C := Ql l ⊗[OE E] R.R
  have hu : IsUnit (l : C) := by simpa using (IsUnit.mk0 _ (l_ne (l := l))).map (algebraMap _ C)
  obtain ⟨k, hk⟩ := exists_isIntegral_prime_pow_mul R c
  have h1 := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := R.R) (I := 𝔭)
    (J := 𝔭 ⊔ Ideal.span {c}) le_sup_left ⟨Ideal.mul_mem_left _ _
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)),
      fun h => hc ((Ideal.unit_mul_mem_iff_mem _ (hu.pow k)).1 h)⟩ hk
  obtain ⟨r, hr, hr'⟩ := SetLike.exists_of_lt h1
  obtain ⟨x₀, h2, h3⟩ := dens_a fd R _ (hp.comap (algebraMap R.R C))
    (fun h => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using h) hu)) r hr'
  let C' := integralClosure R.R C
  have : IsLocalization (Submonoid.powers (l : C')) C := by
    refine ⟨?_, fun z => ?_, fun h => ⟨1, by rw [Subtype.ext h]⟩⟩
    · rintro ⟨_, i, rfl⟩
      simpa using hu.pow i
    · obtain ⟨i, hi⟩ := exists_isIntegral_prime_pow_mul R z
      exact ⟨⟨⟨_, hi⟩, ⟨_, i, rfl⟩⟩, by simp [mul_comm]⟩
  have := RingHom.ker_isPrime x₀
  obtain ⟨Q', h4, hQ', h5⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker x₀)
    (𝔭.comap (algebraMap C' C)) h2
  have hd : Disjoint (Submonoid.powers (l : C') : Set C') Q' := Set.disjoint_left.2 (by
    rintro _ ⟨i, rfl⟩ h
    have : (l : R.R) ∈ RingHom.ker x₀ := h5 ▸ (by simpa using hQ'.mem_of_pow_mem i h)
    exact l_ne (by simpa using this))
  let Q := Q'.map (algebraMap C' C)
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ C Q' hQ' hd
  have h6 : ∀ a, algebraMap R.R C a ∈ Q ↔ x₀ a = 0 := fun a => by
    rw [← RingHom.mem_ker, ← h5, ← IsLocalization.under_map_of_isPrime_disjoint _ C hQ' hd]
    rfl
  have h7 : 𝔭 ≤ Q := fun z hz => by
    obtain ⟨i, hi⟩ := exists_isIntegral_prime_pow_mul R z
    exact (Ideal.unit_mul_mem_iff_mem _ (hu.pow i)).1
      (Ideal.mem_map_of_mem (algebraMap C' C) (h4 (x := ⟨_, hi⟩) (𝔭.mul_mem_left _ hz)))
  have : Algebra.IsIntegral (Ql l) (C ⧸ Q) := ⟨fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction z using TensorProduct.induction_on with
    | zero => simpa using isIntegral_zero
    | add a b ha hb => simpa using ha.add hb
    | tmul a s =>
      obtain ⟨p, hp, h⟩ := integral_of_norm (E := E) (pt_le R x₀ s)
      let ι : R.R →ₐ[OE E] C ⧸ Q :=
        (Ideal.Quotient.mkₐ (OE E) Q).comp Algebra.TensorProduct.includeRight
      have h8 : IsIntegral (OE E) (ι s) := ⟨p, hp, by
        rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply] at h ⊢
        exact Ideal.Quotient.eq_zero_iff_mem.2 ((h6 _).2 h)⟩
      exact (show (a ⊗ₜ 1) * (1 ⊗ₜ s) = a ⊗ₜ[OE E] s by simp) ▸
        (isIntegral_algebraMap (x := a)).mul (h8.tower_top (A := Ql l))⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId (Ql l) (C ⧸ Q))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ψ : C →ₐ[Ql l] Ql l := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ Q)
  have hψ : ∀ z, ψ z = 0 ↔ z ∈ Q := fun z => by simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have hb : bar ((ψ.restrictScalars (OE E)).comp Algebra.TensorProduct.includeRight) = ψ :=
    Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a => by simp [bar]; rfl)
  refine ⟨(ψ.restrictScalars (OE E)).comp Algebra.TensorProduct.includeRight, ?_⟩
  rw [hb]
  refine ⟨fun z hz => (hψ z).2 (h7 hz), fun h => h3 ((h6 r).1 ?_)⟩
  exact sup_le h7 ((Ideal.span_singleton_le_iff_mem _).2 ((hψ c).1 h)) hr

theorem _root_.LocalLiftingRing.bC : T.CompleteLocalAlgebraBaseChange := fun l _ E E' h R fd' => by
  have fd : FiniteDimensional ℚ_[l] E :=
    .of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
  let : Algebra (OE E) (OE E') :=
    (Subring.inclusion (S := OE E) (T := OE E') fun o ho => ⟨h ho.1, ho.2⟩).toAlgebra
  have : IsScalarTower (OE E) (OE E') (Ql l) := .of_algebraMap_eq fun _ => rfl
  have := complO fd (a := l) (by simpa using l_ne) norm_natCast_coefficientRing_lt_one
  have := complO fd' (a := algebraMap (OE E) (OE E') l) (by simpa using l_ne) (by simpa using norm_l)
  obtain ⟨s, hs⟩ := net fd' (norm_pos_iff.2 (l_ne (l := l)))
  have : Module.Finite (OE E) (OE E') := fin_of (l : OE E) (Submodule.span _ s) ⟨s, rfl⟩ fun b =>
    (hs b).imp fun t h => ⟨Submodule.subset_span h.1, Ideal.mem_span_singleton.2
      (dvd_of_norm (by simpa using l_ne) (by simpa using h.2.le))⟩
  let T := OE E' ⊗[OE E] R.R
  have : Module.Finite R.R T :=
    .equiv (Algebra.TensorProduct.commRight (OE E) R.R (OE E')).toLinearEquiv
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing R.R T
  have : Nontrivial T := by
    let : Algebra (OE E) (kl l) := (rs E).toAlgebra
    exact (Algebra.TensorProduct.productMap (R := OE E) (S := kl l) ⟨rs E', fun _ => rfl⟩
      ⟨rr R, residueMap_algebraMap₃ R⟩).domain_nontrivial
  let J := (maximalIdeal R.R).map (algebraMap R.R T)
  let M := (maximalIdeal (OE E')).map (algebraMap _ T) ⊔ J
  have res : ∀ t : T, ∃ o : OE E', t - algebraMap _ _ o ∈ M := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by convert add_mem ha hb using 1; rw [map_add]; ring⟩
    | tmul a r =>
      obtain ⟨o, ho⟩ := R.res r
      refine ⟨o • a, Ideal.mem_sup_right ?_⟩
      convert J.mul_mem_left (a ⊗ₜ 1) (Ideal.mem_map_of_mem _ ho) using 1
      change _ - (o • a) ⊗ₜ 1 = (a ⊗ₜ 1) * (1 ⊗ₜ _)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub,
        TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  have rad : M ≤ J.radical := sup_le (Ideal.map_le_iff_le_comap.2 fun o ho => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (l_ne (l := l))) (mem_lam.1 ho)
    obtain ⟨c, hc⟩ := dvd_of_norm (a := (l : OE E')) (b := o ^ N) (by simpa using l_ne)
      (by simpa using hN.le)
    refine ⟨N, ?_⟩
    rw [← map_pow, hc, map_mul, map_natCast, ← map_natCast (algebraMap R.R T)]
    exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ (l_mem R))) Ideal.le_radical
  have key : ∀ N : Ideal T, N.IsMaximal → N = M := fun N hN => by
    have h1 : J ≤ N := Ideal.map_le_iff_le_comap.2 (eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R.R) N)).ge
    have h2 : M ≤ N := rad.trans (hN.isPrime.radical_le_iff.2 h1)
    refine le_antisymm (fun t ht => ?_) h2
    obtain ⟨o, ho⟩ := res t
    have h3 : o ∈ maximalIdeal (OE E') := fun hu => hN.ne_top
      (N.eq_top_of_isUnit_mem (by simpa using N.sub_mem ht (h2 ho)) (hu.map (algebraMap _ T)))
    simpa using M.add_mem ho (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h3))
  obtain ⟨N, hN⟩ := Ideal.exists_maximal T
  have : IsLocalRing T := .of_unique_max_ideal ⟨N, hN, fun N' h' => (key _ h').trans (key _ hN).symm⟩
  have e : maximalIdeal T = M := key _ (maximalIdeal.isMaximal T)
  have := R.complete
  have : IsPrecomplete J T := IsPrecomplete.map_algebraMap_iff.2 (prec_fin _)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (Ideal.fg_of_isNoetherianRing _)
  have : IsPrecomplete (maximalIdeal T) T :=
    e ▸ prec_cof k ((Ideal.pow_le_pow_right k.le_succ).trans hk) le_sup_right
  refine ⟨{ R := T, complete := ⟨⟩, res := e ▸ res, lam := fun o ho => e ▸
      Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mem_lam.2 ho)) }, algebraMap R.R T, fun o => ?_,
    fun r hr => e.ge <| Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr), fun t => ?_, fun x =>
      ⟨Algebra.TensorProduct.lift (Algebra.ofId _ _) x fun _ _ => Commute.all _ _, fun r => ?_⟩⟩
  · exact (IsScalarTower.algebraMap_apply _ _ _ o).symm.trans
      (IsScalarTower.algebraMap_apply (OE E) (OE E') T o)
  · change T at t
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | tmul a r =>
      have : a ⊗ₜ[OE E] r = a • algebraMap R.R T r := by
        change _ = a • (1 ⊗ₜ r)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · exact (Algebra.TensorProduct.lift_tmul _ _ _ 1 r).trans (by simp)

end LocalLiftingRing.A
end
