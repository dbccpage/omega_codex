import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Fibre
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Operators
import Gln.ArtinConjecture.AllFields.CharacterSpaces.TerminalLink
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
open Sheet (IsDer rat)

def derKer {z : R →+* R'} {D} (h : IsDer z D) : Ideal R where
  carrier := {a | z a = 0 ∧ D a = 0}
  zero_mem' := ⟨z.map_zero, h.zero⟩
  add_mem' a b := by simp [h.add, a.1, a.2, b.1, b.2]
  smul_mem' _ _ a := by simp [h.mul, a.1, a.2]

theorem mem_sup_span {W : Ideal R} {a b : R} : b ∈ W ⊔ Ideal.span {a} ↔ ∃ c, ∃ w ∈ W, c * a + w = b := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]

theorem reg_of_minor [IsLocalRing R] {W : Ideal R} [IsRegularLocalRing (R ⧸ W)] {D D'} (h : IsDer (residue R) D) (h' : IsDer (residue R) D')
    (k : W ≤ derKer h) (k' : W ≤ derKer h') {L L' a b : R} (m : L ∈ maximalIdeal R) (m' : L' ∈ maximalIdeal R)
    (ha : a ∈ W ⊔ Ideal.span {L} ⊔ Ideal.span {L'}) (hb : b ∈ W ⊔ Ideal.span {L} ⊔ Ideal.span {L'}) (ne : D a * D' b - D' a * D b ≠ 0) :
    Reg W L ∧ Reg (W ⊔ Ideal.span {L}) L' := by
  have r := (residue_eq_zero_iff _).2 m
  have r' := (residue_eq_zero_iff _).2 m'
  have one {a} (ha : a ∈ W ⊔ Ideal.span {L}) : ∃ c, D a = c * D L ∧ D' a = c * D' L := by
    obtain ⟨c, w, hw, rfl⟩ := mem_sup_span.1 ha
    exact ⟨residue R c, by simp only [h.add, h.mul, h'.add, h'.mul, (k hw).2, (k' hw).2, r, zero_mul, add_zero, and_self]⟩
  have det : D L * D' L' - D' L * D L' ≠ 0 := fun e => ne <| by
    obtain ⟨c, w, hw, rfl⟩ := mem_sup_span.1 ha
    obtain ⟨c', w', hw', rfl⟩ := mem_sup_span.1 hb
    obtain ⟨s, e₁, e₂⟩ := one hw
    obtain ⟨s', e₃, e₄⟩ := one hw'
    simp only [h.add, h.mul, h'.add, h'.mul, e₁, e₂, e₃, e₄, r']
    linear_combination (s * residue R c' - residue R c * s') * e
  have sq {D} (h : IsDer (residue R) D) : maximalIdeal R ^ 2 ≤ derKer h := by
    rw [pow_two, Ideal.mul_le]; intro a ha b hb
    rw [← residue_eq_zero_iff] at ha hb
    exact ⟨by rw [map_mul, ha, zero_mul], by rw [h.mul, ha, hb]; ring⟩
  have nm : L ∉ maximalIdeal R ^ 2 ⊔ W := fun e => det (by rw [(sup_le (sq h) k e).2, (sup_le (sq h') k' e).2]; ring)
  have mx := map_maximalIdeal_of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have := ArtinAllFields.RegularLocalRings.Indep.quotient (x := fun _ : Unit => Ideal.Quotient.mk W L) ⟨fun _ => mx.le (Ideal.mem_map_of_mem _ m), fun c e _ u => nm <| by
    rwa [Fintype.sum_unique, Ideal.unit_mul_mem_iff_mem _ u, ← mx, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup] at e⟩
  have p₁ : W.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 (ArtinAllFields.RegularLocalRings.isDomain ..)
  have p₂ : (Ideal.span (Set.range fun _ : Unit => Ideal.Quotient.mk W L)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 (ArtinAllFields.RegularLocalRings.isDomain ..)
  have p₃ := p₂.comap (Ideal.Quotient.mk W)
  rw [Set.range_const, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_quotientMk] at p₃
  refine ⟨fun y e => (p₁.mem_or_mem e).resolve_left fun e => nm (Ideal.mem_sup_right e), fun y e => (p₃.mem_or_mem e).resolve_left fun e => det ?_⟩
  obtain ⟨s, e₁, e₂⟩ := one e
  rw [e₁, e₂]; ring

theorem sub_mem_of_int [IsCNL R] [h : PComplete p R] {K : Ideal R} {μ ν : Iwasawa R S.LevelClassGroup} (k : ∀ f, S.IsFn f → S.int μ f - S.int ν f ∈ K) :
    μ - ν ∈ K.map (algebraMap R _) := by
  classical
  rw [← Ideal.mk_ker (I := K), ← ker_mapCoeff _ (IsNoetherian.noetherian _), RingHom.sub_mem_ker_iff]
  refine Iwasawa.ext fun U => ?_
  ext g
  let c : S.LevelClassGroup ⧸ U.toSubgroup → ℤ := fun a => if a = g then 1 else 0
  have ct : Continuous fun a : S.LevelClassGroup => (c a : ℤ_[p]) := (continuous_of_discreteTopology (f := fun a => (c a : ℤ_[p]))).comp continuous_quot_mk
  have e (μ : Iwasawa R S.LevelClassGroup) : measureIntegral μ (fun a => (c a : ℤ_[p])) = (Iwasawa.proj U μ).coeff g := by
    have := h.1
    refine sub_eq_zero.1 (AdicCompletionLimits.mem_of_forall (J := ⊥) (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : R)})) fun n => Ideal.mem_sup_right ?_)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    convert pow_dvd_moment_sub_sum μ ct n U c (fun _ => by simp) using 2
    simp only [c, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, Finsupp.sum_ite_self_eq']
  rw [coeff_proj_mapCoeff, coeff_proj_mapCoeff, Ideal.Quotient.eq, ← e, ← e, ← int_comp, ← int_comp]
  exact k _ ⟨⟨_, ct⟩, rfl⟩

theorem exists_ev (χ : T.LevelClassGroup →ₜ* Γ) : ∃ y : Pt (Iwasawa O Γ) T.LevelClassGroup (Iwasawa O Γ), IsLocalHom y ∧ y.comp (algebraMap _ _) = .id _ ∧
    ((Pt.univ O Γ).germ T.LevelClassGroup).map y = (Pt.univ O Γ).pull (.coprod (.id _) χ) := by
  obtain ⟨y, l, e⟩ : ∃ y : Pt (Iwasawa O Γ) T.LevelClassGroup (Iwasawa O Γ), IsLocalHom y ∧
      ((Pt.univ O Γ).germ T.LevelClassGroup).map y = (Pt.univ O Γ).pull (.coprod (.id _) χ) := by
    refine ⟨(push O (.coprod (.id _) χ)).toRingHom.comp (prodEquiv O Γ T.LevelClassGroup).symm.toAlgHom.toRingHom,
      ⟨fun a u => (MulEquiv.isUnit_map (prodEquiv O Γ T.LevelClassGroup).symm).1 ((isLocalHom_push (A := O) (.coprod (.id _) χ)).1 _ u)⟩, RingHom.ext fun μ => ?_⟩
    rw [Pt.map_apply, Pt.germ_apply, Pt.univ, mapCoeff_id]
    exact congrArg (push O _) (AlgEquiv.symm_apply_apply _ _)
  refine ⟨y, l, ?_, e⟩
  have := congr(Pt.pull $e (.inl _ _))
  rw [Pt.map_pull, Pt.pull_pull, show (ContinuousMonoidHom.coprod (.id _) χ).comp (.inl _ _) = .id _ by ext; simp, Pt.pull_id] at this
  exact congr(Pt.map $(Pt.germ_fst (Δ := T.LevelClassGroup) (Pt.univ O Γ)) y).symm.trans this

theorem integ_tail (δ : S.Tor N →ₜ* Γ) (le : S ≤ T) (χ : T.LevelClassGroup →ₜ* Γ) {f : T.LevelClassGroup → ℤ_[p]} (hf : Continuous f) :
    integ (Pa.tail δ le 0) (fun g => padicIntHom p O (f g) • of O (χ g)) = measureIntegral (∏ i, shift ((δ.comp (S.glob i)).comp (lower le) * χ) (Pa.katz T)) f := by
  obtain ⟨y, _, a, e⟩ := exists_ev (O := O) χ
  have k := (isLetter_padicIntHom_comp (Λ := Iwasawa O Γ) hf).integ_taylor y (Pa.tail δ le 0)
  have c (g) : (y.chr g).1 = of O (χ g) := by
    have := congr($e (of O (1, g)))
    rw [Pt.map_apply, Pt.germ_of] at this
    simpa [Pt.univ, Pt.coe_chr, Pt.pull_apply] using this
  have s (φ : T.LevelClassGroup →ₜ* Γ) (μ) : y.taylor (shift φ μ) = shift (φ * χ) μ := by
    rw [shift, Pt.taylor_taylor, ← Pt.germ_pull_prod, ← Pt.map_pull, e, Pt.pull_pull]; rfl
  rw [integral_padicIntHom_comp _ hf, a, mapCoeff_id] at k
  convert k.symm using 2
  · funext g; rw [c, Algebra.smul_def, map_padicIntHom₂, mul_comm]; rfl
  · simp only [Patched.tail, map_prod, s, zero_le, Finset.filter_true]

def Reduces (x : Pt O (S.Tor (N + 1)) R) (K : Ideal R) (μ : Iwasawa R S.LevelClassGroup) : Prop :=
  ∃ c : (Iwasawa R S.LevelClassGroup)ˣ, μ - c * ∏ i : Fin N, (rat x i.castSucc (Fin.last N)).taylor S.zeta ∈ K.map (algebraMap R _)

theorem lower_self (g : S.LevelClassGroup) : lower (le_refl S) g = g := by rw [← S.toCl_out g, Fld.Lev.Sd.lower_toCl]

theorem reduces (H : Pa.Imports) (hS : S.Ample) [IsCNL R] [PComplete p R] {δ : S.Tor (N + 1) →ₜ* Γ} {x : Pt O Γ R} {K : Ideal R} {μ} (c : Oˣ)
    (h : ∀ f, S.IsFn f → S.int μ f - x ((c : O) • integ (Pa.tail (δ.comp (S.trunc N)) le_rfl 0) (divBy O (δ.comp (S.glob (Fin.last N))) f)) ∈ K) :
    Reduces (x.pull δ) K μ := by
  obtain ⟨u, hu⟩ : Associated (∏ i : Fin N, (rat (x.pull δ) i.castSucc (Fin.last N)).taylor S.zeta) (x (algebraMap O _ c) • mapCoeff _ x
      (∏ i, shift (((δ.comp (S.trunc N)).comp (S.glob i)).comp (lower le_rfl) * (δ.comp (S.glob (Fin.last N)))⁻¹) (Pa.katz S))) := by
    rw [Algebra.smul_def, associated_isUnit_mul_right_iff (((c.isUnit.map _).map _).map _), map_prod]
    refine Associated.prod _ _ _ fun i _ => .trans (.of_eq ?_) (((H.ample_zeta hS).symm.map _).map _)
    have : ((δ.comp (S.trunc N)).comp (S.glob i)).comp (lower le_rfl) * (δ.comp (S.glob (Fin.last N)))⁻¹ =
        δ.comp (S.glob i.castSucc / S.glob (Fin.last N)) := ContinuousMonoidHom.ext fun g => by
      change δ (S.trunc N (S.emb i (S.sec (lower le_rfl g)))) * (δ (S.emb (Fin.last N) (S.sec g)))⁻¹ = δ ((S.glob i.castSucc / S.glob (Fin.last N)) g)
      rw [lower_self, trunc_emb, Sheet.glob_div, map_mul, map_inv]
    rw [this, shift, ← Pt.map_apply _ (mapCoeff _ x), ← Pt.taylor_map, Pt.taylor_mapCoeff, rat, Pt.pull_pull]; rfl
  refine ⟨u, sub_mem_of_int fun f hf => ?_⟩
  convert h f hf using 2
  rw [mul_comm, hu, Fld.Lev.int, moment_smul_left _ hf.continuous, ← map_moment _ hf.continuous, ← integ_tail _ _ _ hf.continuous, Algebra.smul_def, map_mul]
  rfl

theorem Reduces.mono {x : Pt O (S.Tor (N + 1)) R} {K K' μ} (h : Reduces x K μ) (le : K ≤ K') : Reduces x K' μ :=
  h.imp fun _ k => Ideal.map_mono le k

variable [IsCNL R] [IsCNL R'] [PComplete p R] {δ : S.Tor (n + 2) →ₜ* Γ} {y : Pt O Γ R} {y₀ : Pt O (S.Tor (n + 1)) R'} {ι : R' →+* R} {W : Ideal R}

theorem exists_der (o : IsOverStalk δ y y₀ ι) (hp : (p : R) ∈ maximalIdeal R) (ne : W ≤ maximalIdeal R)
    (hW : W = (maximalIdeal R').map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ) ⊔ (tors O Γ).map y) {ξ} (hξ : ξ ∈ S.homs ℤ_[p]) {i} (hi : i < Fin.last _) :
    ∃ (D : _) (h : IsDer (residue R) D), W ≤ derKer h ∧ D (rat (y.pull δ) i (Fin.last _) S.zeta) = residue R (rat (y.pull δ) i (Fin.last _) (S.zetaMul ξ)) ∧
      D (rat (y.pull δ) i (Fin.last _) S.zeta') = residue R (rat (y.pull δ) i (Fin.last _) (S.zetaMul (F.dε * ξ))) := by
  have := Sheet.IsCoord.charP_residue hp
  obtain ⟨ρ, hρ⟩ := o.par
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hξ
  obtain ⟨η, hη⟩ : ∃ η : Γ →* Multiplicative ℤ_[p], ∀ t, η (δ t) = (f (S.art (t (Fin.last _))))⁻¹ :=
    ⟨f⁻¹.comp (S.art.toMonoidHom.comp ((Pi.evalMonoidHom _ (Fin.last _)).comp ρ.toMonoidHom)), fun t => congr((f (S.art ($(hρ t) _)))⁻¹)⟩
  obtain ⟨D, ⟨h, e⟩, -⟩ := IsDer.extend (z := residue R) o.stalk.etale (Sheet.isDer_tan (y.map (residue R)) η)
  have key (ν) : D (rat (y.pull δ) i (Fin.last _) ν) = S.int (((rat (y.pull δ) i (Fin.last _)).map (residue R)).taylor ν) ξ := by
    rw [rat, Pt.pull_pull]
    refine (e _).trans ((Sheet.tan_pull _ η (δ.comp (S.glob i / S.glob (Fin.last _))) ν).trans (congrArg (measureIntegral _) (funext fun g => ?_)))
    change (η (δ ((S.glob i / S.glob (Fin.last (n + 1))) g))).toAdd = ξ (S.out g)
    rw [hη, hf, toCl_out, Sheet.glob_div]; simp [Sheet.emb_apply, hi.ne', (Fld.Lev.Ample.hypU o.full).artin_section]
  refine ⟨D, h, ?_, (key _).trans (apply_zetaMul (isFn_of_mem hξ) _).symm, (key _).trans ?_⟩
  · have z (g) (k : η g = 1) : D (y (of O g - 1)) = 0 := by rw [e, Sheet.tan_of, k]; simp
    simp only [hW, sup_le_iff, Ideal.map_le_iff_le_comap] at ne ⊢
    refine ⟨⟨fun a ha => ⟨(residue_eq_zero_iff _).2 (ne.1.1 ha), ?_⟩, Ideal.span_le.2 ?_⟩, Ideal.span_le.2 ?_⟩
    · refine congrFun ((IsDer.extend (z := (residue R).comp ι) o.stalk₀.etale (D := 0) ⟨by simp, by simp⟩).unique (y₁ := D ∘ ι) (y₂ := 0)
        ⟨⟨by simp [h.add], by simp [h.mul]⟩, fun μ => ?_⟩ ⟨⟨by simp, by simp⟩, fun _ => rfl⟩) a
      refine (congr(D ($o.comm μ)).trans (e (push O (δ.comp (S.trunc _)) μ))).trans ?_
      rw [Sheet.tan, ← Pt.pull_apply, Pt.taylor_pull]
      refine (moment_push (Sheet.continuous_hom η) _ _).trans ?_
      rw [show (fun g => (η g).toAdd) ∘ δ.comp (S.trunc _) = (0 : ℤ_[p]) • 1 from funext fun t => by simp [hη, Fld.Lev.Sd.trunc_apply],
        moment_smul_right _ (f := 1) continuous_const, map_zero, zero_mul]; rfl
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨(residue_eq_zero_iff _).2 (ne.1.2 (of_sub_one_mem_augIdeal ⟨a, ha, rfl⟩)), ?_⟩
      simpa [Pt.pull_apply] using z (δ (S.emb (Fin.last _) a)) (by simp [hη, Sheet.emb_apply, show S.art a = 1 from ha])
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨(residue_eq_zero_iff _).2 (ne.2 (of_sub_one_mem_augIdeal ha)), z a (η.isOfFinOrder ha).eq_one'⟩
  · exact (moment_moment_taylor₂ _ isFn_dε.continuous (isFn_of_mem hξ).continuous _).trans (apply_zetaMul (isFn_dε.mul (isFn_of_mem hξ)) _).symm

theorem simple [FFinite p R] [FFinite p R'] (o : IsOverStalk δ y y₀ ι) (seed : S.IsSeedPt (y.pull δ).centre)
    (hW : W = (maximalIdeal R').map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ) ⊔ (tors O Γ).map y) {μ} (red : Reduces (y.pull δ) W μ) :
    S.int μ 1 ∈ maximalIdeal R ∧ S.int μ F.dε ∈ maximalIdeal R ∧ (∃ a ∈ S.U, IsUnit (S.der μ (S.kummerClass a))) ∧
      Reg W (S.int μ 1) ∧ Reg (W ⊔ Ideal.span {S.int μ 1}) (S.int μ F.dε) := by
  have := regular_fibre o hW
  have le : W ≤ maximalIdeal R := le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 inferInstance)
  have hp : (p : R) ∈ maximalIdeal R := map_natCast (y.pull δ) p ▸ seed.eis_le p_mem_eis
  have hU := Fld.Lev.Ample.hypU o.full
  obtain ⟨i, hi, link, uq⟩ := seed.seed (Fin.last _) n.succ_pos
  obtain ⟨c, hc⟩ : ∃ c : (Iwasawa R S.LevelClassGroup)ˣ, ∀ {K}, W ≤ K → μ - c * (rat (y.pull δ) i (Fin.last _)).taylor S.zeta ∈ K.map (algebraMap R _) := by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
    obtain ⟨c, e⟩ := red
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc] at e
    have u : IsUnit (∏ j ∈ Finset.univ.erase i, (rat (y.pull δ) j.castSucc (Fin.last _)).taylor S.zeta) := IsUnit.prod_iff.2 fun j hj => by
      rw [Iwasawa.isUnit_iff, Pt.aug_taylor]
      exact not_not.1 fun m => Finset.ne_of_mem_erase hj (Fin.castSucc_injective _ (uq _ j.castSucc_lt_last m))
    exact ⟨(c.isUnit.mul u).unit, fun l => Ideal.map_mono l e⟩
  rw [int_one]
  obtain ⟨m, m'⟩ := (Sheet.pair_mem_iff (hc le)).2 ⟨link.zeta_mem, link.zeta'_mem⟩
  refine ⟨m, m', ?_, ?_⟩
  · obtain ⟨a, -, ha, t⟩ := Sheet.exists_isT hU seed (Fin.last _)
    refine ⟨a, ha, not_not.1 fun k => t i hi link.zeta_mem (Sheet.mem_ratios.2 ?_)⟩
    have e := Sheet.der_congr (hc le) hp link.zeta_mem (BaseChange₃.isKummer_kummerClass_of_hypU hU ha).1
    rwa [Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal _).2 k), eq_comm, ((c.isUnit.map _).map _).mul_right_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at e
  obtain ⟨η, hη, η', hη', mi⟩ := link.exists_minor
  obtain ⟨D, h, k, e₁, e₂⟩ := exists_der o hp le hW hη hi
  obtain ⟨D', h', k', e₃, e₄⟩ := exists_der o hp le hW hη' hi
  obtain ⟨a, b⟩ := (Sheet.pair_mem_iff (hc (le_sup_of_le_left le_sup_left))).1
    ⟨Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩
  refine reg_of_minor h h' k k' m m' a b ?_
  rw [Sheet.mem_ratios, ← residue_eq_zero_iff] at mi
  simpa only [e₁, e₂, e₃, e₄, map_sub, map_mul] using mi

end ArtinAllFields.CyclicPatchedModules.Sd
