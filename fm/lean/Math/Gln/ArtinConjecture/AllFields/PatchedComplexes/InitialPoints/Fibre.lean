import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.RankStep
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.TorusStalk
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InitialPoints
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}

theorem flat_par {δ : S.Tor N →ₜ* Γ} : IsPar δ → (push O δ).toRingHom.Flat := fun ⟨ρ, h⟩ => LocalRingTheory.flat_push (p := p) δ ρ.toMonoidHom h

theorem regular_quot [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing R'] {f : R →+* R'} [IsLocalHom f] (fl : f.Flat) (W : Ideal R)
    [IsRegularLocalRing (R' ⧸ W.map f)] : IsRegularLocalRing (R ⧸ W) := by
  let q := Ideal.quotientMap (W.map f) f Ideal.le_comap_map
  have := q.domain_nontrivial
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := W))
  have l := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := W.map f))
  let _ := q.toAlgebra
  have : Module.Flat (R ⧸ W) (R' ⧸ W.map f) := Stalk.flat_quotient fl W
  have : IsLocalHom (algebraMap (R ⧸ W) (R' ⧸ W.map f)) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun a u => ((l.1 (f a) u).of_map f).map _⟩
  exact ArtinAllFields.RegularLocalRings.of_flat (B := R' ⧸ W.map f) ..

variable [IsCNL R] [IsCNL R'] [FFinite p R] [FFinite p R'] {ι : R' →+* R}

theorem regular_tower {G Δ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]
    [IsMulTorsionFree Δ] {δ : Γ →* R} {δ₀ : G →* R'} {i : G →ₜ* Γ} (h : LocalRingTheory.Tower p δ δ₀ ι i.toMonoidHom) [IsLocalHom ι] {c : Γ →ₜ* G × Δ}
    (su : Function.Surjective c) (ci : c.comp i = .inl _ _) (one : ∀ g, c g = 1 → δ g - 1 ∈ maximalIdeal R) :
    IsRegularLocalRing (R ⧸ (maximalIdeal R').map ι ⊔ .span ((δ · - 1) '' {g | c g = 1})) := by
  have := Sheet.IsCoord.charP_residue h.p_mem
  obtain ⟨K, _, _, _, x, l⟩ : ∃ (K : Type) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (x : R →+* K), IsLocalHom x :=
    ⟨AlgebraicClosure (IsLocalRing.ResidueField R), inferInstance, inferInstance, inferInstance, (algebraMap _ _).comp (residue R), inferInstance⟩
  obtain ⟨f, s, f1, f2⟩ := h.up.exists_isStalk x
  obtain ⟨g, t, g1, g2⟩ := h.down.exists_isStalk (x.comp ι)
  have := Stalk.wittVector_isCompleteNoetherianLocal p K
  have := s.cnl
  have := t.cnl
  have : PComplete p (WittVector p K) := .of_mem (maximalIdeal _) (WittVector.irreducible p).1
  have := (Stalk.cover s.etale s.surj (by convert l; exact RingHom.ext f1)).loc
  have := (Stalk.cover t.etale t.surj (by rw [show RingHom.comp _ g = x.comp ι from RingHom.ext g1]; infer_instance)).reg
  have e : f.comp ι = (push _ i).toRingHom.comp g := by
    refine h.down.ext (maximalIdeal _) (Ideal.le_radical (PComplete.mem_maximalIdeal p _)) (fun t => ?_) fun a u => ?_
    · simp only [RingHom.comp_apply, h.comm, f2, g2]
      simp
    · refine ((u.map (aug _ Γ)).map WittVector.constantCoeff).ne_zero ?_
      rw [map_sub, map_sub, sub_eq_zero]
      exact (f1 _).trans ((g1 a).symm.trans (congrArg _ (aug_push i _).symm))
  obtain ⟨C, _, _, q, sq, kq⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsRegularLocalRing C) (q : _ →+* C), Function.Surjective q ∧
    RingHom.ker q = (maximalIdeal R').map g := ⟨_, _, this, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have : PComplete p C := .of_mem ⊥ (by
    simpa using kq.ge (Ideal.mem_map_of_mem g (show (p : R') ∈ maximalIdeal R' from fun u => h.p_mem (map_natCast ι p ▸ u.map ι))))
  obtain ⟨ψ, sψ, kψ, eψ⟩ : ∃ ψ : Iwasawa (WittVector p K) Γ →+* Iwasawa (Iwasawa (WittVector p K) G) Δ, Function.Surjective ψ ∧
      RingHom.ker ψ = augIdeal _ {g | c g = 1} ∧ algebraMap _ _ = ψ.comp (push _ i).toRingHom :=
    ⟨(prodEquiv _ G Δ).toAlgHom.toRingHom.comp (push _ c).toRingHom, (prodEquiv _ G Δ).surjective.comp (push_surjective su),
      (RingHom.ker_comp_of_injective _ (prodEquiv _ G Δ).injective).trans (ker_push c),
      RingHom.ext fun a => by rw [← prodEquiv_push_inl, ← ci, ← push_push]; rfl⟩
  have k : RingHom.ker ((mapCoeff Δ q).comp ψ) = ((maximalIdeal R').map ι ⊔ .span ((δ · - 1) '' {g | c g = 1})).map f := by
    rw [← RingHom.comap_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), eψ, ← Ideal.map_map, Ideal.comap_map_of_surjective' _ sψ, kq, kψ,
      Ideal.map_sup, Ideal.map_map, Ideal.map_map, e, Ideal.map_span, Set.image_image]
    refine congr(_ ⊔ Ideal.span $(Set.image_congr fun a ha => ?_))
    have : x (δ a - 1) = 0 := not_not.1 fun u => one a ha ((Ne.isUnit u).of_map x)
    rw [map_sub, sub_eq_zero] at this
    simp only [map_sub, f2, this, map_one, one_mul]
  have : IsRegularLocalRing (Iwasawa C Δ) := ArtinAllFields.RegularLocalRings.iwasawa (p := p) ..
  have := IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := (mapCoeff Δ q).comp ψ) ((mapCoeff_surjective sq).comp sψ)).symm
  rw [k] at this
  exact regular_quot s.flat _

theorem tors_mem {R : Type} [CommRing R] [IsLocalRing R] (hp : (p : R) ∈ maximalIdeal R) (δ : Γ →* R) {g} (h : IsOfFinOrder g) : δ g - 1 ∈ maximalIdeal R := by
  obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one h
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ (LocalRingTheory.root_mem (k := k) Fact.out hp (by rw [← map_pow, e, map_one]))

theorem exists_free {G U : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup U] [TopologicalSpace U] [CompactSpace U]
    (i : G →ₜ* Γ) (j : U →ₜ* Γ) (r : Γ →* G) (ρ : Γ →* U) (ri : ∀ t, r (i t) = t) (rj : ∀ a, r (j a) = 1) (ρj : ∀ a, ρ (j a) = a) :
    ∃ (m : ℕ) (c : Γ →ₜ* G × Multiplicative (Fin m → ℤ_[p])), Function.Surjective c ∧ c.comp i = .inl _ _ ∧ (∀ a, c (j a) = 1) ∧
      (∀ g, IsOfFinOrder g → c (g / i (r g)) = 1) ∧ ∀ g, c g = 1 → IsOfFinOrder (g / j (ρ g)) := by
  let K := (i.coprod j).toMonoidHom.range
  have : IsClosed (K : Set Γ) := (isCompact_range (i.coprod j).continuous).isClosed
  obtain ⟨m, q, su, z, k⟩ : ∃ (m : ℕ) (q : Γ →* Multiplicative (Fin m → ℤ_[p])), Function.Surjective q ∧ (∀ t a, q (i t * j a) = 1) ∧
      ∀ g, q g = 1 → ∃ k : ℕ, 0 < k ∧ ∃ t : G × U, i t.1 * j t.2 = g ^ k := by
    obtain ⟨m, q, -, su, k, -⟩ := Sheet.exists_basis (p := p) (Γ ⧸ K)
    exact ⟨m, q.comp (QuotientGroup.mk' K), su.comp (QuotientGroup.mk'_surjective K),
      fun t a => (congrArg q ((QuotientGroup.eq_one_iff (N := K) _).2 ⟨(t, a), rfl⟩)).trans q.map_one,
      fun g e => (k _ e).exists_pow_eq_one.imp fun n h => ⟨h.1, (QuotientGroup.eq_one_iff (N := K) (g ^ n)).1 h.2⟩⟩
  have qi (t) : q (i t) = 1 := by simpa using z t 1
  obtain ⟨c, hc⟩ : ∃ c : Γ →ₜ* G × Multiplicative (Fin m → ℤ_[p]), ∀ g, c g = (r g, q g) := ⟨⟨r.prod q, IsFiniteZpModule.continuous (p := p) _⟩, fun _ => rfl⟩
  refine ⟨m, c, fun ⟨t, d⟩ => ?_, ContinuousMonoidHom.ext (by simp [hc, ri, qi]), fun a => by simpa [hc, rj] using z 1 a,
    fun g h => by simp [hc, ri, qi, (q.isOfFinOrder h).eq_one'], fun g h => ?_⟩
  · obtain ⟨g, rfl⟩ := su d
    exact ⟨i (t / r g) * g, by simp [hc, ri, qi]⟩
  · rw [hc, Prod.mk_eq_one] at h
    obtain ⟨n, pos, ⟨t, a⟩, e⟩ := k g h.2
    obtain rfl : t = 1 := by simpa [ri, rj, h.1] using congrArg r e
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, pos, by rw [div_pow, ← map_pow, ← map_pow, ← e]; simp [ρj]⟩

theorem regular_fibre [PComplete p R] {δ : S.Tor (n + 2) →ₜ* Γ} {y : Pt O Γ R} {y₀ : Pt O _ R'}
    (o : IsOverStalk δ y y₀ ι) {W} (hW : W = (maximalIdeal R').map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ) ⊔ (tors O Γ).map y) :
    IsRegularLocalRing (R ⧸ W) := by
  have v := o.stalkOverLowerTorus_of_isOverStalk
  have := o.loc
  obtain ⟨r, ri, rj⟩ := v.exists_init
  obtain ⟨ρ₀, e⟩ := LocalRingTheory.exists_retraction (Fld.Lev.Ample.hypU o.full)
  obtain ⟨ρ, -, ρj⟩ := v.extend ρ₀
  have := IsFiniteZpModule.subgroup S.U (isClosed_singleton.preimage S.art.continuous)
  obtain ⟨m, c, su, ci, cj, ct, k⟩ := exists_free (p := p) (δ.comp (S.trunc _)) ((δ.comp (S.emb (Fin.last _))).comp ⟨S.U.subtype, continuous_subtype_val⟩)
    r ρ ri (fun a => rj a) fun a => (ρj a).trans (e a)
  have mul {I : Ideal R} {a b} (h : LocalRingTheory.ch y (a / b) - 1 ∈ I) (k : LocalRingTheory.ch y b - 1 ∈ I) : LocalRingTheory.ch y a - 1 ∈ I := by
    have := add_mem (I.mul_mem_right (LocalRingTheory.ch y b) h) k
    rwa [sub_one_mul, sub_add_sub_cancel, ← map_mul, div_mul_cancel] at this
  have := regular_tower v.tower su ci fun g h => mul (tors_mem v.tower.p_mem _ (k g h)) (v.le (LocalRingTheory.sub_one_mem_augmentationIdeal _ (ρ g)))
  rw [LocalRingTheory.map_IU_last_eq_AI, tors, Pt.map_augIdeal] at hW
  rwa [show _ ⊔ _ = W from ?_] at this
  subst hW
  refine le_antisymm (sup_le (le_sup_of_le_left le_sup_left) (Ideal.span_le.2 ?_))
    (sup_le (sup_le_sup_left (LocalRingTheory.AI_le_iff_sub_one_mem.2 fun a => Ideal.subset_span (by exact ⟨_, cj a, rfl⟩)) _) (Ideal.span_le.2 ?_)) <;> rintro _ ⟨g, h, rfl⟩
  · exact mul (Ideal.mem_sup_right (Ideal.subset_span ⟨_, k g h, rfl⟩)) (Ideal.mem_sup_left (Ideal.mem_sup_right (LocalRingTheory.sub_one_mem_augmentationIdeal _ (ρ g))))
  · refine mul (Ideal.mem_sup_right (Ideal.subset_span ⟨_, ct g h, rfl⟩)) (Ideal.mem_sup_left ?_)
    have := Ideal.mem_map_of_mem ι (tors_mem (fun u => v.tower.p_mem (map_natCast ι p ▸ u.map ι)) (LocalRingTheory.ch y₀) (r.isOfFinOrder h))
    rwa [map_sub, map_one, v.tower.comm] at this

end ArtinAllFields.CyclicPatchedModules.Sd
