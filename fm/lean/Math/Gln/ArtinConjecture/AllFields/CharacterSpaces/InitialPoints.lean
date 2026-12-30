import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
import Gln.ArtinConjecture.AllFields.CharacterSpaces.EtaleCoordinates
noncomputable section
namespace ArtinAllFields.Sheet
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev Sheet
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']

variable (O) in
theorem etale_coef : PEtale p (Int.castRingHom O) := by
  have := IsCoord.charP_residue (PComplete.mem_maximalIdeal p O)
  have e (a : O) : (p : O) ∣ a ↔ residue O a = 0 := by rw [residue_eq_zero_iff, IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hp : p.Prime := Fact.out
  refine .of_perfect (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero)) (fun a => ?_) fun a => ?_
  · rw [e, e, map_pow]; exact fun h => IsNilpotent.eq_zero ⟨p, h⟩
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (residue O a) hp.pos
    obtain ⟨b, rfl⟩ := residue_surjective b
    exact ⟨b, by rw [e, map_sub, map_pow, hb, sub_self]⟩

theorem isCoord_series {ι : Type} [Finite ι] (c : ι → O) : IsCoord p fun i => (.C (c i) + .X i : MvPowerSeries ι O) := by
  have := isFFinite_coef O
  have := Stalk.etale_series (etale_coef O) c
  rw [RingHom.eq_intCast' (RingHom.comp _ _)] at this
  exact ⟨this⟩

theorem IsDer.descend {A B : Type} [CommRing A] [CommRing B] {z : B →+* R} {q : A →+* B} {D} (h : IsDer (z.comp q) D) (su : Function.Surjective q)
    {s : Set A} (hs : RingHom.ker q = .span s) (k : ∀ a ∈ s, D a = 0) : ∃ D', IsDer z D' ∧ ∀ a, D' (q a) = D a := by
  have k : ∀ a ∈ Ideal.span s, D a = 0 := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a h => exact k a h
    | zero => exact h.zero
    | add a b _ _ ha hb => simp [h.add, ha, hb]
    | smul c a m ha => simp [h.mul, ha, RingHom.mem_ker.1 (hs.ge m)]
  have e (a) : D (Function.surjInv su (q a)) = D a := by
    rw [← sub_eq_zero, ← h.sub]; exact k _ (hs.le ((RingHom.sub_mem_ker_iff q).2 (Function.surjInv_eq su _)))
  exact ⟨fun b => D (Function.surjInv su b), ⟨su.forall₂.2 fun a b => by rw [← map_add, e, e, e, h.add],
    su.forall₂.2 fun a b => by rw [← map_mul, e, e, e, h.mul]; rfl⟩, e⟩

section
variable {Γ Δ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]

variable (Γ) in
theorem exists_basis : ∃ (n : ℕ) (q : Γ →* Multiplicative (Fin n → ℤ_[p])) (a : Fin n → Γ), Function.Surjective q ∧ (∀ g, q g = 1 → IsOfFinOrder g) ∧
    (∀ k, q (a k) = .ofAdd (Pi.single k 1)) ∧ ∀ M : Subgroup Γ, IsClosed (M : Set Γ) → (∀ g, IsOfFinOrder g → g ∈ M) → (∀ k, a k ∈ M) → ∀ g, g ∈ M := by
  obtain ⟨n, q, s, e, t⟩ := IsFiniteZpModule.exists_torus Γ
  refine ⟨n, q, fun k => s (.ofAdd (Pi.single k 1)), fun x => ⟨_, e x⟩, fun g => (t g).2, fun k => e _, fun M c h k g => ?_⟩
  simpa using M.mul_mem (h (g / s (q g)) (by simp [t, e])) (IsFiniteZpModule.apply_mem s M c k (q g))

theorem exists_coord_tors {ι : Type} [Finite ι] (π : Γ →* Multiplicative (ι → ℤ_[p])) (su : Function.Surjective π) (k : ∀ g, π g = 1 → IsOfFinOrder g)
    {x : Pt O Γ R} (hx : PEtale p x) : ∃ u : ι → R ⧸ (tors O Γ).map x, IsCoord p u := by
  classical
  let φ : Γ →ₜ* _ := ⟨π, IsFiniteZpModule.continuous π⟩
  have e : RingHom.ker (push O φ).toRingHom = tors O Γ := (ker_push φ).trans (congrArg _ (Set.ext fun g => ⟨k g, fun h => (π.isOfFinOrder h).eq_one'⟩))
  have key {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {x : A →+* R} (hx : PEtale p x) (f : A →+* B) (su : Function.Surjective f) (e : B ≃+* C)
      {u : ι → C} (h : IsCoord p u) : ∃ u : ι → R ⧸ (RingHom.ker f).map x, IsCoord p u :=
    ⟨_, (h.comp (f := ((RingHom.quotientKerEquivOfSurjective su).trans e).symm.toRingHom) (.of_bijective (RingEquiv.bijective _))).comp (hx.quotient _)⟩
  exact e ▸ key hx (push O φ).toRingHom (push_surjective (φ := φ) su) (coords O (.refl _)).toRingEquiv (isCoord_series 0)

def tan (z : Pt O Γ R) (η : Γ →* Multiplicative ℤ_[p]) (μ : Iwasawa O Γ) : R := measureIntegral (z.taylor μ) fun g => (η g).toAdd

theorem continuous_hom (η : Γ →* Multiplicative ℤ_[p]) : Continuous fun g => (η g).toAdd := continuous_toAdd.comp (IsFiniteZpModule.continuous η)

variable [PComplete p R] (z : Pt O Γ R) (η : Γ →* Multiplicative ℤ_[p])

theorem isDer_tan : IsDer z (tan z η) := by
  have c := continuous_hom η
  refine ⟨fun a b => by simp only [tan, map_add, moment_add_left _ _ c], fun a b => ?_⟩
  have := dvd_moment_mul_sub_sum (z.taylor a) (z.taylor b) (u := ![1, fun g => (η g).toAdd]) (v := ![fun g => (η g).toAdd, 1]) (c := 0) c
    (Fin.forall_fin_two.2 ⟨continuous_const, c⟩) (Fin.forall_fin_two.2 ⟨c, continuous_const⟩) (by simp [add_comm])
  simp only [map_zero, zero_dvd_iff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, measureIntegral_one, Pt.aug_taylor] at this
  simp only [tan, map_mul]
  linear_combination this

theorem tan_of (g : Γ) : tan z η (of O g - 1) = z.chr g * padicIntHom p R (η g).toAdd := by
  rw [(isDer_tan z η).sub, (isDer_tan z η).one, sub_zero, tan, Pt.taylor_of, ← Algebra.smul_def, moment_smul_left _ (continuous_hom η), measureIntegral_of (continuous_hom η)]

theorem tan_pull (φ : Δ →ₜ* Γ) (ν) : tan z η (((Pt.univ O Γ).pull φ).zp ν) = measureIntegral ((z.pull φ).zp.taylor ν) fun g => (η (φ g)).toAdd := by
  change measureIntegral ((z.taylor.pull φ).zp ν) _ = _
  rw [Pt.taylor_pull, Pt.padicIntPoint_map, taylor_padicIntPoint]
  exact moment_push (continuous_hom η) φ _
end

variable (S) in
structure IsUBasis {s : ℕ} (a : Fin s → S.H) : Prop where
  mem : ∀ k, a k ∈ S.U
  dual : ∀ k, ∃ η : S.H →* Multiplicative ℤ_[p], ∀ l, (η (a l)).toAdd = if l = k then 1 else 0
  gen : ∀ M : Subgroup S.H, IsClosed (M : Set S.H) → (∀ g, IsOfFinOrder g → g ∈ M) → (∀ k, a k ∈ M) → S.U ≤ M
  rank : ∃ π : S.H →* Multiplicative (Fin s ⊕ Fin (Module.finrank ℤ_[p] (S.homs ℤ_[p])) → ℤ_[p]), Function.Surjective π ∧ ∀ g, π g = 1 → IsOfFinOrder g

variable (S) in
theorem exists_rank_cl : ∃ π : S.LevelClassGroup →* Multiplicative (Fin (Module.finrank ℤ_[p] (S.homs ℤ_[p])) → ℤ_[p]),
    Function.Surjective π ∧ ∀ g, π g = 1 → IsOfFinOrder g := by
  obtain ⟨r, q, c, su, t, d, gen⟩ := exists_basis S.LevelClassGroup
  let L : S.homs ℤ_[p] →ₗ[ℤ_[p]] Fin r → ℤ_[p] := ⟨⟨fun η k => η.1 (S.out (c k)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  suffices h : Function.Bijective L by
    rw [(LinearEquiv.ofBijective L h).finrank_eq, Module.finrank_fin_fun]; exact ⟨q, su, t⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun η h => ?_, fun v => ?_⟩
  · obtain ⟨f, hf⟩ := S.mem_homs_iff.1 η.2
    refine Subtype.ext (funext fun g => (hf g).trans (gen f.ker (isClosed_singleton.preimage (continuous_hom f) (t := {0}))
      (fun g h => (f.isOfFinOrder h).eq_one') (fun k => ?_) _))
    have := (hf _).symm.trans (congrFun h k)
    rwa [toCl_out] at this
  · refine ⟨⟨fun g => v ⬝ᵥ (q (S.toCl g)).toAdd, S.mem_homs_iff.2 ⟨.mk' (fun c => .ofAdd (v ⬝ᵥ (q c).toAdd)) (by simp), fun _ => rfl⟩⟩, funext fun k => ?_⟩
    change v ⬝ᵥ _ = _
    rw [toCl_out, d]; simp

theorem exists_uBasis (hU : S.HasSplitArtinAndInjectiveUnits) : ∃ (s : ℕ) (a : Fin s → S.H), IsUBasis S a := by
  obtain ⟨s, q, a, su, t, d, gen⟩ := exists_basis S.U
  obtain ⟨q', su', t'⟩ := exists_rank_cl S
  obtain ⟨r, hr⟩ : ∃ r : S.H →* S.U, ∀ h, r h = h / S.sec (S.art h) :=
    ⟨(MonoidHom.id S.H / (S.sec.comp S.art).toMonoidHom).codRestrict S.U fun h =>
      show S.art (h / S.sec (S.art h)) = 1 by rw [map_div, hU.artin_section, div_self'], fun _ => rfl⟩
  have z (u : S.U) : S.art u = 1 := u.2
  have r₁ (u : S.U) : r u = u := Subtype.ext (by rw [hr, z, map_one, div_one])
  have r₂ (c) : r (S.sec c) = 1 := Subtype.ext (by rw [hr, hU.artin_section, div_self']; rfl)
  refine ⟨s, fun k => a k, fun k => (a k).2, fun k => ⟨(IsFiniteZpModule.coord k).toMonoidHom.comp (q.comp r), fun l => ?_⟩,
    fun M c h k u hu => gen (M.comap S.U.subtype) (c.preimage continuous_subtype_val) (fun g hg => h _ (S.U.subtype.isOfFinOrder hg)) k ⟨u, hu⟩,
    .mk' (fun h => .ofAdd (Sum.elim (q (r h)).toAdd (q' (S.art h)).toAdd)) fun g h => ?_, fun v => ?_, fun g hg => ?_⟩
  · change (q (r (a l))).toAdd k = _
    rw [r₁, d]; simp [Pi.single_apply, eq_comm]
  · simp only [map_mul, toAdd_mul, Sum.elim_add_add, ofAdd_add]
  · obtain ⟨u, hu⟩ := su (.ofAdd (v.toAdd ∘ .inl))
    obtain ⟨c, hc⟩ := su' (.ofAdd (v.toAdd ∘ .inr))
    refine ⟨u * S.sec c, ?_⟩
    rw [MonoidHom.mk'_apply, map_mul r, map_mul S.art, r₁, r₂, z, hU.artin_section, one_mul, mul_one, hu, hc]
    exact Sum.elim_comp_inl_inr _
  · have := (S.U.subtype.isOfFinOrder (t (r g) (funext fun k => congrFun hg (.inl k)))).mul
      (S.sec.toMonoidHom.isOfFinOrder (t' (S.art g) (funext fun k => congrFun hg (.inr k))))
    change IsOfFinOrder ((r g : S.H) * S.sec (S.art g)) at this
    rwa [hr, div_mul_cancel] at this

theorem emb_apply (i j : Fin N) (a : S.H) : S.emb i a j = if j = i then a else 1 := Pi.mulSingle_apply ..

namespace IsUBasis
variable {s : ℕ} {a : Fin s → S.H} (b : IsUBasis S a)
include b

theorem map_globalCharacterIdeal_sup_torsion (x : Pt O (S.Tor N) R) (i) :
    (S.GlobalCharacterIdeal O i ⊔ tors O _).map x = (tors O _).map x ⊔ .span (.range fun k => (x.chr (S.emb i (a k)) : R) - 1) := by
  rw [Ideal.map_sup]
  refine le_antisymm (sup_le ?_ le_sup_left) (sup_le le_sup_right (Ideal.span_le.2 (Set.range_subset_iff.2 fun k => map_globalCharacterIdeal_le_iff.1 le_sup_left _ (b.mem k))))
  have : S.GlobalCharacterIdeal O i ≤ augIdeal O (↑(CommGroup.torsion (S.Tor N)) ∪ .range fun k => S.emb i (a k)) := by
    rw [← augIdeal_topologicalClosure]
    refine Ideal.span_mono (Set.image_mono (Set.image_subset_iff.2 (b.gen (Subgroup.comap (S.emb i).toMonoidHom (Subgroup.topologicalClosure _))
      ?_ (fun g h => ?_) fun k => ?_)))
    · exact (Subgroup.isClosed_topologicalClosure _).preimage (S.emb i).continuous
    · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl ((S.emb i).toMonoidHom.isOfFinOrder h)))
    · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr ⟨k, rfl⟩))
  refine (Ideal.map_mono this).trans ?_
  rw [tors, Pt.map_augIdeal, Pt.map_augIdeal, Set.image_union, Ideal.span_union, ← Set.range_comp]; rfl

theorem exists_indep (hU : S.HasSplitArtinAndInjectiveUnits) {K : Type} [Field K] [CharP K p] {z : Pt O (S.Tor (n + 1)) K} {𝔰} (h : S.IsSeedPt 𝔰) (hz : ∀ μ, z μ = 0 → μ ∈ 𝔰) :
    ∃ e : Fin (n + 1) × Fin s ⊕ Fin n ⊕ Fin n → S.𝔸 O (n + 1), (∀ i, e i ∈ (⨆ i, S.GlobalCharacterIdeal O i) ⊔ S.linkIdeal 𝔰) ∧
      ∀ c : _ → K, (∀ η, ∑ i, c i * tan z η (e i) = 0) → ∀ i, c i = 0 := by
  choose par lt link _ using fun j : Fin n => h.seed j.succ j.succ_pos
  have m (j) := map_linkIdeal_le (x := Pt.univ O (S.Tor (n + 1))).1 (Ideal.map_id _).le _ _ (lt j) (link j).zeta_mem
  refine ⟨Sum.elim (fun k => of O (S.emb k.1 (a k.2)) - 1) (Sum.elim (fun j => rat (Pt.univ O _) (par j) j.succ S.zeta)
    fun j => rat (Pt.univ O _) (par j) j.succ S.zeta'), ?_, fun c hc => ?_⟩
  · rintro (k | j | j)
    · exact Ideal.mem_sup_left (Ideal.mem_iSup_of_mem k.1 (of_sub_one_mem_augIdeal ⟨_, b.mem _, rfl⟩))
    · exact Ideal.mem_sup_right (m j).1
    · exact Ideal.mem_sup_right (m j).2
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, tan_of, rat, tan_pull, ← Finset.sum_add_distrib] at hc
  have links (j) : c (.inr (.inl j)) = 0 ∧ c (.inr (.inr j)) = 0 := by
    induction j using WellFoundedGT.induction with | ind j ih => ?_
    have key (ξ) (hξ : ξ ∈ S.homs ℤ_[p]) :
        c (.inr (.inl j)) * rat z (par j) j.succ (S.zetaMul ξ) + c (.inr (.inr j)) * rat z (par j) j.succ (S.zetaMul (F.dε * ξ)) = 0 := by
      obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hξ
      obtain ⟨η, hη⟩ : ∃ η : S.Tor (n + 1) →* Multiplicative ℤ_[p], ∀ i g, η (S.emb i g) = if j.succ = i then (f (S.art g))⁻¹ else 1 :=
        ⟨f⁻¹.comp (S.art.toMonoidHom.comp (Pi.evalMonoidHom _ j.succ)), fun i g => by
          change (f (S.art (S.emb i g j.succ)))⁻¹ = _
          rw [emb_apply]; split_ifs <;> simp only [map_one, inv_one]⟩
      have e := hc η
      have z₁ (k) : S.art (a k) = 1 := b.mem k
      have z₂ (μ : Iwasawa K S.LevelClassGroup) : measureIntegral μ (fun _ => (0 : ℤ_[p])) = 0 := by
        have := moment_smul_right μ (f := 1) continuous_const (0 : ℤ_[p])
        rwa [zero_smul, map_zero, zero_mul] at this
      simp only [glob_div, map_mul, map_inv, hη, z₁, map_one, inv_one, ite_self, toAdd_one, map_zero, mul_zero, Finset.sum_const_zero, zero_add, hU.artin_section] at e
      rw [Fintype.sum_eq_single j] at e
      · have o : (fun g => (f g).toAdd) = ξ ∘ S.out := funext fun g => by rw [Function.comp_apply, hf, toCl_out]
        simp only [if_neg (lt j).ne', if_true, one_mul, inv_inv, o] at e
        rw [zeta', zetaMul, Fld.Lev.int, moment_moment_taylor₂ _ isFn_dε.continuous (isFn_of_mem hξ).continuous] at e
        rw [apply_zetaMul (isFn_of_mem hξ), apply_zetaMul (isFn_dε.mul (isFn_of_mem hξ))]
        exact e
      · intro l ne
        obtain h | h := ne.lt_or_gt
        · have h := Fin.succ_lt_succ_iff.2 h
          simp only [if_neg h.ne', if_neg ((lt l).trans h).ne', inv_one, mul_one, toAdd_one, z₂, mul_zero, add_zero]
        · simp only [ih l h, zero_mul, add_zero]
    obtain ⟨ξ, h₁, ξ', h₂, ne⟩ := (link j).exists_minor
    replace ne : rat z (par j) j.succ _ ≠ 0 := fun e => ne (hz _ e)
    rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_mul] at ne
    have two {x y a b a' b' : K} (ne : a * b' - a' * b ≠ 0) (e : x * a + y * b = 0) (e' : x * a' + y * b' = 0) : x = 0 ∧ y = 0 :=
      ⟨mul_right_cancel₀ ne (by linear_combination b' * e - b * e'), mul_right_cancel₀ ne (by linear_combination a * e' - a' * e)⟩
    exact two ne (key ξ h₁) (key ξ' h₂)
  rintro (k | j | j)
  · obtain ⟨η, hη⟩ := b.dual k.2
    have e := hc (η.comp (Pi.evalMonoidHom _ k.1))
    have d (l : Fin (n + 1) × Fin s) : padicIntHom p K (η.comp (Pi.evalMonoidHom _ k.1) (S.emb l.1 (a l.2))).toAdd = if l = k then 1 else 0 := by
      change padicIntHom p K (η (S.emb l.1 (a l.2) k.1)).toAdd = _
      rw [emb_apply]
      by_cases h : k.1 = l.1
      · simp [h, hη, Prod.ext_iff]
      · simp [h, Ne.symm h, Prod.ext_iff]
    simp only [links, zero_mul, add_zero, Finset.sum_const_zero, d] at e
    simpa using e
  · exact (links j).1
  · exact (links j).2

theorem exists_coord (hU : S.HasSplitArtinAndInjectiveUnits) [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} (h : S.IsChart x) {κ : Type} [Fintype κ] {f : κ → R}
    (hf : ∀ i, f i ∈ maximalIdeal R) (card : Fintype.card κ = (n + 1) * s + 2 * n)
    (le : ((⨆ i, S.GlobalCharacterIdeal O i) ⊔ S.linkIdeal x.centre).map x ≤ (tors O _).map x ⊔ .span (.range f)) :
    ∃ (m : ℕ) (y : Fin m → R ⧸ (tors O _).map x), m + 2 * n = (n + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p]) ∧
      IsCoord p (Sum.elim (Ideal.Quotient.mk _ ∘ f) y) := by
  have rk := b.rank
  generalize Module.finrank ℤ_[p] (S.homs ℤ_[p]) = r at rk
  obtain ⟨π, su, t⟩ := rk
  have co := exists_coord_tors (ι := Fin (n + 1) × (Fin s ⊕ Fin r)) (.mk' (fun g : S.Tor (n + 1) => .ofAdd fun i => (π (g i.1)).toAdd i.2)
      fun g g' => funext fun i => congrFun (map_mul π _ _) i.2)
    (fun v => ⟨fun i => Function.surjInv su (.ofAdd fun k => v.toAdd (i, k)), funext fun i => congrFun (Function.surjInv_eq su _) i.2⟩)
    (fun g e => .pi fun i => t _ (funext fun k => congrFun e (i, k))) h.etale
  have ne := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.map_le_iff_le_comap.2 (tors_le h.near.seed))
  have gen : (tors O _).map x = _ := Ideal.map_span _ _
  generalize (tors O (S.Tor (n + 1))).map x = T at *
  obtain ⟨u, hu⟩ := co
  have := h.noetherian
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have su := Ideal.Quotient.mk_surjective (I := T)
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have := (h.near.map_finite (.of_surjective _ su)).pComplete
  have := IsCoord.charP_residue (PComplete.mem_maximalIdeal p (R ⧸ T))
  let z : Pt O _ _ := ((residue (R ⧸ T)).comp (Ideal.Quotient.mk T)).comp x
  obtain ⟨e, mem, ind⟩ := b.exists_indep hU (z := z) h.near.seed fun μ e u => (u.map ((residue (R ⧸ T)).comp (Ideal.Quotient.mk T))).ne_zero e
  obtain ⟨m, y, hm, hy⟩ := hu.exists_extend (f := Ideal.Quotient.mk T ∘ f) (e := fun i => Ideal.Quotient.mk T (x (e i)))
    (fun i => map_nonunit _ _ (hf i))
    (fun i => by rw [Set.range_comp, ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup, sup_comm]; exact le (Ideal.mem_map_of_mem x (mem i)))
    (by simp [card, two_mul]) fun c hc => ind c fun η => by
      obtain ⟨D, ⟨hD, e₁⟩, -⟩ := (isDer_tan z η).extend h.etale
      obtain ⟨D', hD', e₂⟩ := hD.descend su (T.mk_ker.trans gen) (by
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        rw [e₁, tan_of, (η.isOfFinOrder hg).eq_one', toAdd_one, map_zero, mul_zero])
      simpa only [e₂, e₁] using hc D' hD'
  refine ⟨m, y, ?_, hy⟩
  simp only [card, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, mul_add] at hm
  omega

end IsUBasis
end ArtinAllFields.Sheet
