import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Smooth
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.LeadingPart
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Measure
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
open ArtinSoluble CA Gal IsLocalRing Function Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {O A A' R R₀ Γ : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing A'] [CommRing R] [CommRing R₀] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {Th : Theory E O}

theorem exists_image [IsCNL A] [Nontrivial R] (g : A →+* R) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (s : A →+* C) (i : C →+* R), Surjective s ∧ Injective i ∧ i.comp s = g :=
  ⟨g.range, _, isCNL_of_surjective_of_nontrivial _ g.rangeRestrict_surjective, _, g.range.subtype, g.rangeRestrict_surjective, Subtype.val_injective, rfl⟩

theorem exists_through {i : R →+* R₀} (inj : Injective i) (f : A →+* R₀) (h : ∀ a, ∃ r, i r = f a) : ∃ g, i.comp g = f := by
  choose g e using h
  exact ⟨.mk' ⟨⟨g, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩ fun _ _ => inj (by simp [e]), RingHom.ext e⟩

theorem perfect_iwasawa [IsLocalRing A] [PComplete p A] [PerfectField (ResidueField A)] : PerfectField (ResidueField (Iwasawa A Γ)) :=
  .of_ringEquiv (.ofBijective (ResidueField.map (algebraMap A _)) ⟨RingHom.injective _, residue_surjective.forall.2 fun x =>
    ⟨residue _ (aug _ _ x), by
      rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact fun h => by simpa using h.map (aug A Γ)⟩⟩)

section
variable [IsNoetherianRing A] [FFinite p A] [PComplete p A] [IsCNL R] {K : Type} [Field K] [CharP K p]
include p

theorem existsUnique_iwasawa_point_lift {r : R →+* K} (sr : Surjective r) (a : A →+* R) (χ : Γ →* R) (z : Pt A Γ K) (ha : ∀ c, z (algebraMap _ _ c) = r (a c))
    (hχ : ∀ g, z (of A g) = r (χ g)) : ∃! y : Pt A Γ R, ((∀ c, y (algebraMap _ _ c) = a c) ∧ ∀ g, y (of A g) = χ g) ∧ r.comp y = z := by
  let _ := a.toAlgebra
  have e : algebraMap A R = a := rfl
  refine (existsUnique_congr fun y => and_congr_left' ?_).1 (Stalk.lift (PEtale.iwasawa (p := p) A Γ) sr (MonoidAlgebra.lift A R Γ χ).toRingHom z
    (MonoidAlgebra.ringHom_ext (by simp [Algebra.smul_def, ha, e]) (by simp [hχ])))
  refine ⟨fun h => ⟨fun c => ?_, fun g => ?_⟩, fun h => MonoidAlgebra.ringHom_ext (by simp [Algebra.smul_def, h, e]) (by simp [h])⟩
  · simpa [Algebra.smul_def, e] using RingHom.congr_fun h (.single 1 c)
  · simpa using RingHom.congr_fun h (.single g 1)

theorem exists_iwasawa_point_joint_lift [IsNoetherianRing A'] [FFinite p A'] [PComplete p A'] {q : R →+* R₀} (su : Surjective q) {r : R₀ →+* K} (sr : Surjective r)
    (s : A' →+* A) (a : A →+* R) (x : Pt A' Γ R) (y₀ : Pt A Γ R₀) (hs : ∀ c, x (algebraMap _ _ c) = a (s c)) (ha : ∀ c, y₀ (algebraMap _ _ c) = q (a c))
    (hx : ∀ μ, y₀ (mapCoeff Γ s μ) = q (x μ)) : ∃ y : Pt A Γ R, y.comp (algebraMap _ _) = a ∧ y.comp (mapCoeff Γ s) = x ∧ q.comp y = y₀ := by
  have := r.domain_nontrivial
  have := isCNL_of_surjective_of_nontrivial q su
  have ho (g) : y₀ (of A g) = q (x (of A' g)) := by rw [← hx, mapCoeff_of]
  obtain ⟨y, ⟨⟨e₁, e₂⟩, e₃⟩, -⟩ := existsUnique_iwasawa_point_lift (r := r.comp q) (sr.comp su) a (x.toMonoidHom.comp (of A')) (r.comp y₀) (by simp [ha]) (by simp [ho])
  exact ⟨y, RingHom.ext e₁, (existsUnique_iwasawa_point_lift (r := r.comp q) (sr.comp su) (a.comp s) (x.toMonoidHom.comp (of A')) ((r.comp q).comp x) (by simp [hs]) fun _ => rfl).unique
    ⟨by simp [e₁, e₂], by rw [← RingHom.comp_assoc, e₃]; exact RingHom.ext fun _ => congrArg r (hx _)⟩ ⟨⟨hs, fun _ => rfl⟩, rfl⟩,
    (existsUnique_iwasawa_point_lift sr (q.comp a) (y₀.toMonoidHom.comp (of A)) (r.comp y₀) (by simp [ha]) fun _ => rfl).unique ⟨by simp [e₁, e₂, ho], e₃⟩ ⟨⟨ha, fun _ => rfl⟩, rfl⟩⟩

end

theorem exists_rep [IsCNL A] {P : GPt F n A} (h : IsFlagged S A P) (hp : (p : A) ∈ nonunits A) : ∃ ρ : MatRep F.G (Fin (n + 1)) A, ρ.IsRep A S.set ∧ ∀ g, ρ g = P.mat g :=
  ⟨⟨⟨P.mat, by simp [GPt.mat, h.one]⟩, fun _ _ => by simp [GPt.mat, h.mul, toMat_orderMul]⟩,
    ⟨hp, fun i l => (IsCont.const _).mul (h.cont_y i l), fun g m => show P.mat g = 1 by simp [GPt.mat, h.unr g m]⟩, fun _ => rfl⟩

theorem exists_xi [IsCNL A] [IsCNL R] {P : GPt F n A} {f : A →+* R} {y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R} (h : IsFlagged S A P)
    (hp : (p : A) ∈ nonunits A) (ab : ∀ (C : Type) [CommRing C] [IsLocalRing C] (q : R →+* C) [IsLocalHom q], (P.map (q.comp f)).Above (y.fst.map q))
    (large : S.Large) (chain : S.IsChain (S.ratios y.fst.centre)) (I : Th.ComplexesTheorems)
    {𝔰} {θ : S.BoundedMeasures 𝔰} (xi : Th.GeneratesXiIdeal θ S) (hy : Th.IsPointOfSheet y.fst) (le : y.fst.centre ≤ 𝔰) (y₀ : Pt O _ A) [IsLocalHom y₀]
    (e : y.map (residue R) = (y₀.map f).map (residue R)) (t : ∀ c, IsOfFinOrder c → (y.snd.chr c : R) = 1) (χ : S.LevelClassGroup →* Aˣ)
    (one : ∀ c, (χ c : A) - 1 ∈ maximalIdeal A) (hχ : ∀ c, y.snd.chr c = f (χ c)) :
    ∃ M : MatRep F.G (Fin (n + 1)) A, (∀ g, M g = (χ (S.toCl g) : A) • P.mat g) ∧ Ideal.span {θ.val S y} = (M.selmerDetIdeal A S.set (S.set \ E.P)).map f := by
  obtain ⟨ρ, rep, hρ⟩ := exists_rep h hp
  obtain ⟨M, rep, hM⟩ : ∃ M : MatRep F.G (Fin (n + 1)) A, M.IsRep A S.set ∧ ∀ g, M g = (χ (S.toCl g) : A) • P.mat g :=
    ⟨_, rep.twist_cl (χ := χ) (isCont_char_iff.2 fun n => (AdicCont.of_sub_one_mem (J := maximalIdeal A) hp one n).elim
      fun U m => Filter.mem_of_superset U.mem_nhds_one m), fun g => by rw [← hρ]; rfl⟩
  suffices k : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q],
      (Ideal.span {θ.val S y}).map q = ((M.selmerDetIdeal A S.set (S.set \ E.P)).map f).map q by
    refine ⟨M, hM, le_antisymm ?_ ?_⟩ <;> refine AdicCompletionLimits.ideal_le_of_artinian_localHom fun C _ _ _ q _ z => ?_ <;> simpa only [← Ideal.map_eq_bot_iff_le_ker, k C q] using z
  intro C _ _ _ q _
  let _ := (q.comp f).toAlgebra
  rw [← y.fst.centre_map q] at chain
  have o := I.on_map large hy (g := q) (.of_complete (by rw [Pt.centre_map]; exact hy.near.seed))
  have le' := (y.fst.centre_map_le q).trans le
  rw [Ideal.map_map, Ideal.map_span, Set.image_singleton, ← θ.val_map S y q (hy.near.over le) (o.near.over le')]
  refine (xi A (y.map q) _ o le' chain ⟨y₀, ‹_›, fun μ => ?_⟩ ((Pt.augIdeal_le_ker _).2 fun c m => Units.ext ((congrArg q (t c m)).trans q.map_one))
    (h.map (.id A) le_rfl (q.comp f) fun _ => rfl) (ab C q) (M.map (q.comp f)) fun g => ?_).trans (rep.selmerDetIdeal_base C (.xi F.le S.isLevel))
  · have := (mem_max q).2 (Ideal.Quotient.eq.1 (RingHom.congr_fun e μ)); rwa [map_sub] at this
  · change _ = q (y.snd.chr _) • _
    rw [hχ, GPt.mat_map]; ext; simp [hM]

theorem exists_val [IsCNL R] [PComplete p R] {x : Pt O (S.Tor (n + 1)) R} {𝔰} (θ : S.BoundedMeasures 𝔰) (ov : S.Over 𝔰 (x.pull (S.trunc n))) (u : S.LevelClassGroup →* Rˣ)
    (one : ∀ c, (u c : R) - 1 ∈ maximalIdeal R) (s : R) (hu : ∀ g, u (S.toCl g) = 1 + s * padicIntHom p R (F.dε g)) :
    ∃ y : Pt O (S.Tor n × S.LevelClassGroup) R, y.fst = x.pull (S.trunc n) ∧ θ.val S y = aug R _ (θ.L x) + s * S.int (θ.L x) F.dε ∧
      (∀ c, (y.snd.chr c : R) = x.chr (S.glob (.last n) c)⁻¹ * (u c : R)) ∧
      y.map (residue R) = (x.pull ((S.trunc n).coprod (S.glob (.last n))⁻¹)).map (residue R) := by
  have sm : Pt.Small p u := ⟨maximalIdeal R, inferInstance, PComplete.mem_maximalIdeal p R, one⟩
  have self : S.toTor S n le_rfl = .id _ := ContinuousMonoidHom.ext fun t => funext fun i =>
    DFunLike.congr_fun (S.hom_ext (f := (S.mapH S le_rfl).toMonoidHom) (f' := .id _) fun w m a h => S.levelNormHom_loc S le_rfl m h.2) (t i)
  have fst : (((x.germ S.LevelClassGroup).pull (S.divTw S n)).map (Pt.ofChr (.id R) u)).fst = x.pull (S.trunc n) := by
    rw [Pt.fst, Pt.map_pull, ← Pt.fst, Fld.Lev.BoundedMeasures.fst_germ_divTw, self, Pt.pull_id]
    exact RingHom.ext fun _ => by rw [Pt.map_apply, Pt.map_apply, Pt.ofChr_algebraMap, RingHom.id_apply]
  refine ⟨_, fst, ?_, fun c => ?_, ?_⟩
  · rw [θ.val_map S _ _ (Fld.Lev.BoundedMeasures.over_germ_divTw (by rwa [self, Pt.pull_id])) (fst ▸ ov),
      ofChr_eq_sum_moment (u := ![1, F.dε ∘ S.out]) (s := ![1, s]) _ (Fin.forall_fin_two.2 ⟨continuous_const, Fld.Lev.IsFn.continuous (S := S) (f := F.dε) (by apply Fld.Lev.isFn_dε)⟩) sm
        fun c => by simpa [S.toCl_out] using hu (S.out c)]
    simp [Fld.Lev.int, Fld.Lev.BoundedMeasures.L]
  · rw [Pt.chr_pull, Pt.coe_chr_map, Pt.chr_pull, Pt.coe_chr, Pt.germ_of, map_mul, Pt.ofChr_of _ sm, Pt.ofChr_algebraMap, Fld.Lev.BoundedMeasures.divTw_eq]
    simp
  · have := pt_local (Pt.ofChr (.id R) u) (.id R) (Pt.ofChr_algebraMap _) fun c => by rw [Pt.ofChr_of _ sm]; exact one c
    have e : (residue R).comp (Pt.ofChr (.id R) u) = (residue R).comp (aug R S.LevelClassGroup).toRingHom := RingHom.ext fun μ => Ideal.Quotient.eq.2 (by
      simpa using (mem_max (Pt.ofChr (.id R) u) (a := μ - algebraMap _ _ (aug _ _ μ))).2 fun h => by simpa using h.map (aug R S.LevelClassGroup))
    rw [Pt.map_map, e, ← Pt.map_map, ← Pt.map_pull, Pt.germ_aug, Pt.pull_pull, Fld.Lev.divTw, self]; rfl

variable {j : Fin (n + 1)} (σ : Spot Th S j)

abbrev low : Pt O (S.Tor (j + 1)) σ.Λ := (σ.δ.pull (head S (j + 1) _)).map σ.π

scoped instance π_local : IsLocalHom σ.π := .of_surjective _ σ.onto
scoped instance completeB : PComplete p σ.B := .of_mem (maximalIdeal _) (by simpa using σ.eis_le Fld.Lev.p_mem_eis)
scoped instance completeΛ : PComplete p σ.Λ := .of_mem (maximalIdeal _) (by simpa using (mem_max σ.π).2 (PComplete.mem_maximalIdeal p _))
scoped instance charΛ : CharP (ResidueField σ.Λ) p := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p _)
scoped instance closedΛ : IsAlgClosed (ResidueField σ.Λ) := .of_ringEquiv _ _ (.ofBijective (ResidueField.map σ.π)
  ⟨RingHom.injective _, (residue_surjective.comp σ.onto).forall.2 fun x => ⟨residue _ x, rfl⟩⟩)

theorem on_low (I : Th.ComplexesTheorems) : Th.IsPointOfSheet (low σ) :=
  have h := Sh.near_low σ.eis_le σ.sp1
  (I.on_map_iff σ.large h (.of_complete (by rw [Pt.centre_map]; exact h.seed))).2 (σ.ker ▸ le_sup_left.trans le_sup_left)

theorem chain_low : S.IsChain (S.ratios (low σ).centre) := fun a c e => by
  rw [Pt.centre_map, Sh.ratios_head _ (by omega)]
  exact (σ.sp1.link _ _ e (Fin.ne_of_val_ne c.2.ne)).zeta_mem

theorem exists_const (I : Th.ComplexesTheorems) : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (i : C →+* σ.Λ) (x : Pt O (S.Tor (j + 1)) C),
    Th.IsPointOfSheet x ∧ Surjective ((residue _).comp i) ∧ x.map i = low σ ∧ (∀ a c, (p : σ.Λ) ∣ σ.eis.der a (i c)) ∧
    ∀ (R : Type) [CommRing R] [IsCNL R] (i' : R →+* σ.Λ) (x : Pt O (S.Tor (j + 1)) R), Surjective ((residue _).comp i') →
      x.map i' = low σ → ∀ c, ∃ r, i' r = i c := by
  have := FFinite.of_completeNoetherianLocal p O
  obtain ⟨W, _, e, ρ, st, c⟩ := exists_isStalk p ((residue _).comp (low σ))
  have := st.cnl
  obtain ⟨g, ⟨ge, rfl⟩, un⟩ := Stalk.lift st.etale residue_surjective (low σ) ρ c
  obtain ⟨C, _, _, s, i, su, inj, rfl⟩ := exists_image g
  have sr : Surjective ((residue _).comp i) := .of_comp (g := s) st.surj
  have := IsLocalHom.of_surjective _ sr
  have := isLocalHom_of_comp i (residue _)
  refine ⟨C, _, ‹_›, i, s.comp e, ?_, sr, ge, fun a => su.forall.2 fun w => ?_, fun R _ _ i' x sr hx => su.forall.2 fun w => ?_⟩
  · have o : Th.IsPointOfSheet (Pt.map (s.comp e) i) := by convert on_low σ I; exact ge
    have nr : S.Near (s.comp e) := .of_complete (Pt.centre_map (s.comp e) i ▸ o.near.seed)
    exact ⟨nr, bot_unique (((I.on_map_iff σ.large nr o.near).1 o).trans ((RingHom.injective_iff_ker_eq_bot i).1 inj).le)⟩
  · obtain ⟨Q, _, q, hq⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : σ.Λ →+* Q), ∀ x, q x = 0 ↔ (p : σ.Λ) ∣ x := ⟨_, _, _, Ideal.Quotient.eq_zero_iff_dvd _⟩
    have p0 : (p : Q) = 0 := by simpa using hq p
    have : PComplete p Q := .of_isNilpotent (by simp [p0])
    have hd : (fun x => q (σ.eis.der a x)) ∈ Der q ∅ := ⟨by simp, by simp, nofun⟩
    have := complete_of_nilpotent ⟨2, TrivSqZeroExt.kerIdeal_sq Q Q⟩
    have k : (low σ).map (GaloisCoincidences.dual hd) = (low σ).map ((algebraMap Q _).comp q) := by
      refine Pt.ext_of_sub_mem (p := p) (TrivSqZeroExt.kerIdeal Q Q) p0 (fun μ => (RingHom.sub_mem_ker_iff _).2 (GaloisCoincidences.fst_dual hd _))
        (MonoidHom.pi_ext fun l h => Units.ext ((GaloisCoincidences.dual_eq hd).2 ((hq _).2 ?_)))
      have := σ.der_eq a (l.castLE (by omega)) h _ (S.toCl_out _).symm
      rwa [if_neg (by exact not_le.2 l.2), add_zero, ← Sh.head_emb, ← Pt.chr_pull] at this
    exact (hq _).1 (congrFun ((Sheet.IsDer.extend (z := q.comp (i.comp s)) st.etale (D := 0) ⟨by simp, by simp⟩).unique
      (y₁ := fun w => q (σ.eis.der a (i (s w)))) (y₂ := 0)
      ⟨⟨by simp, by simp⟩, fun μ => (GaloisCoincidences.dual_eq hd).1 (by rw [← ge] at k; exact RingHom.congr_fun k μ)⟩ ⟨⟨by simp, by simp⟩, fun _ => rfl⟩) w)
  · obtain ⟨g, ⟨rfl, r⟩, -⟩ := Stalk.lift st.etale sr x _ (c.trans (by rw [← hx]; rfl))
    exact ⟨g w, RingHom.congr_fun (un (i'.comp g) ⟨hx, r⟩) w⟩

end ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
