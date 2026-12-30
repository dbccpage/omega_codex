import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.PowerSeriesExpansion
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteAlgebraDilation
open IsLocalRing MvPowerSeries ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000

theorem dim_le {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) fun P Q h => ?_
  have := P.2
  exact Ideal.IsIntegral.comap_lt_comap (I := P.asIdeal) (J := Q.asIdeal) h

theorem exists_poly {σ R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Finite σ] (h : MvPowerSeries σ R) (k : ℕ) :
    ∃ q ∈ Algebra.adjoin R (Set.range fun i => (X i : MvPowerSeries σ R)), h - q ∈ maximalIdeal _ ^ k := by
  induction k generalizing h with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := expands_zero h
    have main : ∀ g ∈ Ideal.span (Set.range fun i : σ => X i - C (0 : R)),
        ∃ q ∈ Algebra.adjoin R (Set.range fun i => (X i : MvPowerSeries σ R)), g - q ∈ maximalIdeal _ ^ (k + 1) := fun g hg => by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        exact ⟨X i, Algebra.subset_adjoin ⟨i, rfl⟩, by simp⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨x, hx, ex⟩ := ha
        obtain ⟨y, hy, ey⟩ := hb
        exact ⟨x + y, add_mem hx hy, by convert add_mem ex ey using 1; ring⟩
      | smul c g hg' hg =>
        obtain ⟨x, hx, ex⟩ := hg
        obtain ⟨y, hy, ey⟩ := ih c
        refine ⟨y * x, mul_mem hy hx, ?_⟩
        have hgm : g ∈ maximalIdeal (MvPowerSeries σ R) := (Ideal.span_le.2 (by
          rintro _ ⟨i, rfl⟩; simpa using X_mem_max (R := R) i)) hg'
        convert add_mem ((maximalIdeal _ ^ (k + 1)).mul_mem_left y ex)
          (show (c - y) * g ∈ maximalIdeal _ ^ (k + 1) from pow_succ (maximalIdeal (MvPowerSeries σ R)) k ▸ Ideal.mul_mem_mul ey hgm) using 1
        rw [smul_eq_mul]; ring
    obtain ⟨q, hq, e⟩ := main _ hr
    exact ⟨q + algebraMap R _ r, add_mem hq (Subalgebra.algebraMap_mem _ r), by
      convert e using 1; rw [← c_eq_algebraMap]; ring⟩

variable {p : ℕ} [Fact p.Prime]

def inc {E E' : PField p} (le : E ≤ E') : IntegerSubring₂ E →+* IntegerSubring₂ E' :=
  Subring.inclusion fun _ h => ⟨le h.1, h.2⟩

theorem sub {E E' : PField p} [FiniteDimensional ℚ_[p] E] (le : E ≤ E') (B : Dom E') (D : Set B)
    (hD : ∀ d ∈ D, d ∈ maximalIdeal B) (ϖ : IntegerSubring₂ E) (hϖ : ¬ IsUnit ϖ)
    (rad : maximalIdeal B ≤ (Ideal.span (insert (algebraMap (IntegerSubring₂ E') B (inc le ϖ)) D)).radical) :
    ∃ (Z : Dom E) (i : Z →+* B), Function.Injective i ∧
      (∀ a, i (algebraMap _ Z a) = algebraMap _ B (inc le a)) ∧ IsLocalHom i ∧ D ⊆ Set.range i ∧
      (∀ (a : Z) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c : Z | i c ∈ D}, a - q ∈ maximalIdeal Z ^ k) ∧
      (∀ {T : Type} [TopologicalSpace T] (f : T → Z), IsCont B (fun t => i (f t)) → IsCont Z f) ∧
      ringKrullDim B ≤ ringKrullDim Z := by
  classical
  have := B.fd
  let _ : Algebra (IntegerSubring₂ E) B := ((algebraMap (IntegerSubring₂ E') B).comp (inc le)).toAlgebra
  let ϖB : B := algebraMap (IntegerSubring₂ E) B ϖ
  have locI : ∀ a : IntegerSubring₂ E, ¬ IsUnit a → algebraMap (IntegerSubring₂ E) B a ∈ maximalIdeal B := fun a ha hu =>
    IntegerSubring₂.not_isUnit.2 (show ‖(inc le a).1‖ < 1 from (IntegerSubring₂.not_isUnit.1 ha : ‖a.1‖ < 1)) (isUnit_of_map_unit (algebraMap (IntegerSubring₂ E') B) _ hu)
  have ev : ∀ s : Finset D, ∃ f : MvPowerSeries s (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] B, ∀ d, f (X d) = d.1.1 := fun s =>
    CA.exists_eval (maximalIdeal B) (fun d : s => d.1.1) fun d => hD _ d.1.2
  choose F hF using ev
  have hC : ∀ s r, F s (C r) = algebraMap (IntegerSubring₂ E) B r := fun s r => (F s).commutes r
  have loc : ∀ s, IsLocalHom (F s).toRingHom := fun s => ⟨fun h hu => MvPowerSeries.isUnit_iff_constantCoeff.2 (by
    by_contra hn
    obtain ⟨r, hr⟩ := expands_zero h
    have e : r = constantCoeff h := by
      have := (Ideal.span_le (I := RingHom.ker constantCoeff)).2 (by rintro _ ⟨i, rfl⟩; simp) hr
      exact (sub_eq_zero.1 (by simpa using this)).symm
    subst e
    have h1 : F s (h - C (constantCoeff h)) ∈ maximalIdeal B :=
      (Ideal.span_le (I := (maximalIdeal B).comap (F s))).2 (by rintro _ ⟨i, rfl⟩; simpa [hF] using hD _ i.1.2) hr
    rw [map_sub, hC] at h1
    exact (by simpa using add_mem h1 (locI _ hn) : F s h ∈ maximalIdeal B) hu)⟩
  obtain ⟨D₀, hD₀, e₀⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (IsNoetherian.noetherian (Ideal.span (insert ϖB D)))
  let s₀ : Finset D := D₀.subtype (· ∈ D)
  have fin : ∀ s : Finset D, s₀ ⊆ s → (F s).toRingHom.Finite := fun s hs => by
    let _ := (F s).toRingHom.toAlgebra
    have := loc s
    have : IsLocalHom (algebraMap (MvPowerSeries s (IntegerSubring₂ E)) B) := loc s
    have : CA.IsCNL (MvPowerSeries s (IntegerSubring₂ E)) := { isAdicComplete := CA.isAdicComplete_mvPowerSeries _ }
    refine DomainFamilyAlgebra.finite_of_le (rad.trans (Ideal.radical_mono ?_))
    change Ideal.span (insert ϖB D) ≤ _
    rw [show Ideal.span (insert ϖB D) = Ideal.span ↑D₀ from e₀, Ideal.span_le]
    intro x hx
    rcases hD₀ hx with rfl | hxD
    · have h1 := Ideal.mem_map_of_mem (algebraMap (MvPowerSeries s (IntegerSubring₂ E)) B) (C_mem_max (σ := s) hϖ)
      exact (show algebraMap (MvPowerSeries s (IntegerSubring₂ E)) B (C ϖ) = ϖB from hC s ϖ) ▸ h1
    · have hm : (⟨x, hxD⟩ : D) ∈ s := hs (Finset.mem_subtype.2 hx)
      have h1 := Ideal.mem_map_of_mem (algebraMap (MvPowerSeries s (IntegerSubring₂ E)) B) (X_mem_max (R := IntegerSubring₂ E) ⟨_, hm⟩)
      exact (show algebraMap (MvPowerSeries s (IntegerSubring₂ E)) B (X ⟨_, hm⟩) = x from hF s ⟨_, hm⟩) ▸ h1
  have jb : ∀ s, s₀ ⊆ s → ∀ h, F s₀ h ∈ (F s).range := fun s hs h => by
    obtain ⟨η, hη⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal (MvPowerSeries s (IntegerSubring₂ E)))
      (fun d : s₀ => (X ⟨d.1, hs d.2⟩ : MvPowerSeries s (IntegerSubring₂ E))) (fun d => X_mem_max _)
    refine ⟨η h, RingHom.congr_fun (ps_unique (maximalIdeal B) expands_zero ((F s).toRingHom.comp η.toRingHom) (F s₀).toRingHom
      (fun r => ((F s).comp η).commutes r |>.trans (hC s₀ r).symm) (fun d => by simp [hη, hF]) fun d => ?_) h⟩
    simpa [hη, hF] using hD _ d.1.2
  let _ := (F s₀).toRingHom.toAlgebra
  have : Module.Finite (MvPowerSeries s₀ (IntegerSubring₂ E)) B := fin s₀ subset_rfl
  obtain ⟨M, ⟨s₁, rfl⟩, max⟩ := set_has_maximal_iff_noetherian.2 (inferInstanceAs (IsNoetherian (MvPowerSeries s₀ (IntegerSubring₂ E)) B))
    (Set.range fun s : Finset D => (Algebra.adjoin (MvPowerSeries s₀ (IntegerSubring₂ E)) ((fun d : D => (d.1 : B)) '' ↑s)).toSubmodule) ⟨_, ∅, rfl⟩
  let S := s₀ ∪ s₁
  have DS : D ⊆ Set.range (F S) := fun d hd => by
    have le1 : ∀ x ∈ Algebra.adjoin (MvPowerSeries s₀ (IntegerSubring₂ E)) ((fun d : D => (d.1 : B)) '' ↑s₁), x ∈ (F S).range := fun x hx => by
      induction hx using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨e, he, rfl⟩ := hy
        exact ⟨X ⟨e, Finset.mem_union_right _ he⟩, hF _ _⟩
      | algebraMap h => exact jb S Finset.subset_union_left h
      | add a c _ _ ha hc => exact add_mem ha hc
      | mul a c _ _ ha hc => exact mul_mem ha hc
    refine le1 d (by_contra fun hn => max _ ⟨insert ⟨d, hd⟩ s₁, rfl⟩ ?_)
    refine lt_of_le_not_ge (fun x hx => Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))) hx) fun hle => hn ?_
    exact hle (Algebra.subset_adjoin ⟨⟨d, hd⟩, Finset.mem_insert_self _ _, rfl⟩)
  let Q := RingHom.ker (F S).toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  let i : (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) →+* B := RingHom.kerLift (F S).toRingHom
  have inj : Function.Injective i := RingHom.kerLift_injective _
  have surj := Ideal.Quotient.mk_surjective (I := Q)
  have hi : ∀ h, i (Ideal.Quotient.mk Q h) = F S h := fun h => rfl
  have : CA.IsCNL (MvPowerSeries S (IntegerSubring₂ E)) := { isAdicComplete := CA.isAdicComplete_mvPowerSeries _ }
  have := CA.isCNL_of_surjective_of_nontrivial _ surj
  have := IsLocalHom.of_surjective _ surj
  have : CharZero (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) := charZero_of_inj_zero fun n hn =>
    Nat.cast_eq_zero.1 (show (n : B) = 0 by simpa using congrArg i hn)
  have : IsLocalHom (constantCoeff (σ := S) (R := IntegerSubring₂ E)) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
  have := Finite.of_injective _ (ResidueField.map (constantCoeff (σ := S) (R := IntegerSubring₂ E))).injective
  have : IsLocalHom (Ideal.Quotient.mk Q) := IsLocalHom.of_surjective _ surj
  have := DomainFamilyAlgebra.finite_res (Ideal.Quotient.mk Q) (.of_surjective _ surj)
  have hiC : ∀ a, i (algebraMap (IntegerSubring₂ E) (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) a) = algebraMap (IntegerSubring₂ E) B a := fun a => (F S).commutes a
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q)) := ⟨fun a ha => by
    by_contra hn
    exact (locI a hn) (hiC a ▸ ha.map i)⟩
  let Z : Dom E := ⟨MvPowerSeries S (IntegerSubring₂ E) ⧸ Q⟩
  have iloc : IsLocalHom i := ⟨fun x hx => by
    obtain ⟨h, rfl⟩ := surj x
    have := loc S
    exact (isUnit_of_map_unit (F S).toRingHom h hx).map _⟩
  let _ : Algebra (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) B := i.toAlgebra
  have : Module.Finite (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) B := by
    have h1 : (i.comp (Ideal.Quotient.mk Q)).Finite := fin S Finset.subset_union_left
    exact h1.of_comp_finite
  refine ⟨Z, i, inj, hiC, iloc, fun d hd => (DS hd).elim fun h e => ⟨Ideal.Quotient.mk Q h, e⟩, fun a k => ?_, fun f hf => ?_, dim_le⟩
  · obtain ⟨h, rfl⟩ := surj a
    obtain ⟨q, hq, e⟩ := exists_poly h k
    refine ⟨Ideal.Quotient.mk Q q, ?_, ?_⟩
    · have h1 : Ideal.Quotient.mkₐ (IntegerSubring₂ E) Q q ∈ (Algebra.adjoin (IntegerSubring₂ E) (Set.range fun d : S => (X d : MvPowerSeries S (IntegerSubring₂ E)))).map (Ideal.Quotient.mkₐ (IntegerSubring₂ E) Q) :=
        Subalgebra.mem_map.2 ⟨q, hq, rfl⟩
      rw [AlgHom.map_adjoin] at h1
      refine Algebra.adjoin_mono ?_ h1
      rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      exact (show F S (X d) ∈ D by rw [hF]; exact d.1.2)
    · rw [← map_sub]
      exact (Ideal.map_le_iff_le_comap.1 ((Ideal.map_pow _ _ k).trans_le (Ideal.pow_right_mono (map_maximalIdeal_le _) k))) e
  · refine isCont_self_iff.2 fun n t => ?_
    obtain ⟨m, hm⟩ := IsCont.artinRees (maximalIdeal (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q)) (N := (⊤ : Submodule (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) B))
      Module.Finite.fg_top (LinearMap.range (Algebra.linearMap (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) B)) n
    obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal B)
      (CA.radical_map_maximalIdeal (f := i) (RingHom.finite_algebraMap.2 ‹_›).to_isIntegral).ge (IsNoetherian.noetherian _)
    refine (isCont_self_iff.1 hf (c * m) t).mono fun t' h' => ?_
    change f t' - f t ∈ _
    have h2 : i (f t' - f t) ∈ maximalIdeal (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) ^ m • (⊤ : Submodule (MvPowerSeries S (IntegerSubring₂ E) ⧸ Q) B) := by
      rw [Ideal.smul_top_eq_map, Ideal.map_pow]
      rw [map_sub]
      exact (pow_mul (maximalIdeal B) c m ▸ Ideal.pow_right_mono hc m) h'
    have h3 := hm _ h2 ⟨f t' - f t, rfl⟩
    rw [← Submodule.map_top, ← Submodule.map_smul'', Submodule.mem_map] at h3
    obtain ⟨y, hy, e⟩ := h3
    rw [smul_eq_mul, Ideal.mul_top] at hy
    exact inj e ▸ hy
end ArtinAllFieldsProofs.FiniteAlgebraDilation
