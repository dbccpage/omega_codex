import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ExtensionClassTransfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
section
open Module
open scoped Classical
noncomputable section
namespace TotallyRealModularity.H.qc.HyperplanePencil
section pencil
variable {K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]

lemma card_off [Fintype V] (v : V →ₗ[K] K) (S : Submodule K V) (h : ¬ S ≤ LinearMap.ker v) :
    Nat.card K * (Finset.univ.filter fun x : V => x ∈ S ∧ v x ≠ 0).card = (Nat.card K - 1) * Nat.card S := by
  let f : S →ₗ[K] K := v.comp S.subtype
  have hf : f ≠ 0 := fun e => h fun x hx => by
    have := congrArg (fun u : S →ₗ[K] K => u ⟨x, hx⟩) e
    simpa [f] using this
  have sj := LinearMap.surjective hf
  have c1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have c2 : Nat.card (S ⧸ LinearMap.ker f) = Nat.card K := Nat.card_congr (f.quotKerEquivOfSurjective sj).toEquiv
  have c3 : Nat.card (LinearMap.ker f) = (Finset.univ.filter fun x : V => x ∈ S ∧ v x = 0).card := by
    rw [← Nat.card_eq_fintype_card (α := ↥(Finset.univ.filter fun x : V => x ∈ S ∧ v x = 0)) |>.trans (Fintype.card_coe _)]
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.1.2, LinearMap.mem_ker.1 x.2⟩⟩,
      fun x => ⟨⟨x.1, (Finset.mem_filter.1 x.2).2.1⟩, LinearMap.mem_ker.2 (Finset.mem_filter.1 x.2).2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have c4 : Nat.card S = (Finset.univ.filter fun x : V => x ∈ S ∧ v x ≠ 0).card + (Finset.univ.filter fun x : V => x ∈ S ∧ v x = 0).card := by
    have : (Finset.univ.filter fun x : V => x ∈ S).card = Nat.card S := by
      rw [Nat.card_eq_fintype_card]; exact (Fintype.card_of_subtype _ (by simp)).symm
    rw [← this, ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun x : V => x ∈ S) (fun x => v x ≠ 0), Finset.filter_filter, Finset.filter_filter]
    simp only [not_not, add_comm]
  rw [c2, c3] at c1
  generalize (Finset.univ.filter fun x : V => x ∈ S ∧ v x ≠ 0).card = a at *
  generalize (Finset.univ.filter fun x : V => x ∈ S ∧ v x = 0).card = b at *
  generalize Nat.card S = s at *
  have q1 : 1 ≤ Nat.card K := Nat.card_pos
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le q1
  rw [hq, Nat.add_sub_cancel_left]
  rw [hq] at c1
  subst c4
  nlinarith

theorem pencil [Module.Finite K V] (v : V →ₗ[K] K) (W : K → Submodule K V) (hd : ∀ t, finrank K V ≤ finrank K (W t) + 1)
    (hn : ∀ t, ¬ W t ≤ LinearMap.ker v) (hi : ∀ t s, t ≠ s → W t ⊓ W s ≤ LinearMap.ker v) (x : V) (hx : v x ≠ 0) :
    ∃ t, x ∈ W t := by
  have : Finite V := Module.finite_of_finite K
  have := Fintype.ofFinite V
  have := Fintype.ofFinite K
  let A : Submodule K V → Finset V := fun S => Finset.univ.filter fun x : V => x ∈ S ∧ v x ≠ 0
  have hT : ¬ (⊤ : Submodule K V) ≤ LinearMap.ker v := fun h => hx (h Submodule.mem_top)
  have d : Set.PairwiseDisjoint (↑(Finset.univ : Finset K)) fun t => A (W t) := fun t _ s _ n =>
    Finset.disjoint_left.2 fun y a b => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at a b
      exact a.2 (hi t s n ⟨a.1, b.1⟩)
  have sub : (Finset.univ.biUnion fun t => A (W t)) ⊆ A ⊤ := fun y hy => by
    obtain ⟨t, -, h⟩ := Finset.mem_biUnion.1 hy
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨Submodule.mem_top, h.2⟩
  have q1 : 1 < Nat.card K := Finite.one_lt_card
  have n1 : 1 ≤ finrank K V := by
    by_contra c
    have : Subsingleton V := (Module.finrank_zero_iff (R := K)).1 (by omega)
    exact hx (by rw [Subsingleton.elim x 0, map_zero])
  have cT := card_off v ⊤ hT
  have ct := fun t => card_off v (W t) (hn t)
  have cV : Nat.card (⊤ : Submodule K V) = Nat.card K ^ finrank K V := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, Module.natCard_eq_pow_finrank (K := K) (V := V)]
  have cW : ∀ t, Nat.card K ^ (finrank K V - 1) ≤ Nat.card (W t) := fun t => by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := W t)]
    exact Nat.pow_le_pow_right (n := Nat.card K) (by omega) (by have := hd t; omega)
  have le : (A ⊤).card ≤ (Finset.univ.biUnion fun t => A (W t)).card := by
    rw [Finset.card_biUnion d]
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < Nat.card K)
    change Nat.card K * (Finset.univ.filter fun x : V => x ∈ (⊤ : Submodule K V) ∧ v x ≠ 0).card ≤ _
    rw [cT, cV, Finset.mul_sum]
    have : ∀ t ∈ (Finset.univ : Finset K), (Nat.card K - 1) * Nat.card K ^ (finrank K V - 1) ≤ Nat.card K * (A (W t)).card :=
      fun t _ => (ct t).symm ▸ Nat.mul_le_mul_left _ (cW t)
    refine le_trans ?_ (Finset.sum_le_sum this)
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le n1
    rw [hm, Nat.add_sub_cancel_left, add_comm, pow_succ]
    apply le_of_eq; ring
  have e := Finset.eq_of_subset_of_card_le sub le
  have : x ∈ A ⊤ := by simp [A, hx]
  rw [← e] at this
  obtain ⟨t, -, h⟩ := Finset.mem_biUnion.1 this
  exact ⟨t, (Finset.mem_filter.1 h).2.1⟩
end pencil
section rank
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
lemma rank_bd (e : V) (n : ℕ) (h : ∀ f : Fin (n + 1) → V, ∃ (a : Fin (n + 1) → K) (b : K), a ≠ 0 ∧ ∑ i, a i • f i = b • e) :
    Module.Finite K V ∧ finrank K V ≤ n + finrank K (K ∙ e) := by
  let S := K ∙ e
  have hQ : Module.rank K (V ⧸ S) ≤ n := rank_le fun s hs => by
    by_contra c
    have c' : n + 1 ≤ s.card := by omega
    let u : Fin (n + 1) → V ⧸ S := fun i => (s.equivFin.symm (Fin.castLE (by omega) i) : V ⧸ S)
    have iu : LinearIndependent K u := hs.comp _ (s.equivFin.symm.injective.comp (Fin.castLE_injective _))
    obtain ⟨f, hf⟩ : ∃ f : Fin (n + 1) → V, ∀ i, Submodule.Quotient.mk (f i) = u i :=
      ⟨fun i => (Submodule.mkQ_surjective S (u i)).choose, fun i => (Submodule.mkQ_surjective S (u i)).choose_spec⟩
    obtain ⟨a, b, a0, e'⟩ := h f
    refine a0 (funext (Fintype.linearIndependent_iff.1 iu a ?_))
    have := congrArg (Submodule.mkQ S) e'
    simp only [map_sum, map_smul, Submodule.mkQ_apply, hf] at this
    rw [this, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact S.smul_mem _ (Submodule.mem_span_singleton_self e)
  have fQ : Module.Finite K (V ⧸ S) := Module.rank_lt_aleph0_iff.1 (hQ.trans_lt (Cardinal.natCast_lt_aleph0))
  have fS : Module.Finite K S := inferInstance
  have fV : Module.Finite K V := Module.Finite.of_submodule_quotient S
  refine ⟨fV, ?_⟩
  have := Submodule.finrank_quotient_add_finrank S
  have e3 : finrank K S = finrank K (K ∙ e) := rfl
  have h2 : finrank K (V ⧸ S) ≤ n := by
    have := Module.finrank_eq_rank K (V ⧸ S)
    exact_mod_cast this ▸ hQ
  omega
end rank
section lat
lemma fin_pts {K X : Type} [Field K] {n : ℕ} (f : Fin n → X → K) :
    ∃ T : Finset X, ∀ a : Fin n → K, (∀ x ∈ T, ∑ i, a i * f i x = 0) → ∀ x, ∑ i, a i * f i x = 0 := by
  let ev : X → Module.Dual K (Fin n → K) := fun x => ∑ i, f i x • LinearMap.proj i
  have he : ∀ x a, ev x a = ∑ i, a i * f i x := fun x a => by simp [ev, LinearMap.sum_apply, mul_comm]
  have fg : (Submodule.span K (Set.range ev)).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, e⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1 fg
  refine ⟨s.attach.image fun y => (hs y.2).choose, fun a ha x => ?_⟩
  have : ev x ∈ Submodule.span K (s : Set (Module.Dual K (Fin n → K))) := e ▸ Submodule.subset_span ⟨x, rfl⟩
  rw [← he]
  refine Submodule.span_induction (p := fun y _ => y a = 0) (fun y hy => ?_) (by simp) (fun y z _ _ a b => by simp [a, b])
    (fun c y _ a => by simp [a]) this
  rw [← (hs hy).choose_spec, he]
  exact ha _ (Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
theorem lat_red {O k X : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field k] (r : O →+* k) (sj : Function.Surjective r)
    (ϖ : O) (h0 : r ϖ = 0) (hr : ∀ o, r o = 0 → ϖ ∣ o) (n0 : ϖ ≠ 0) (L : Submodule O (X → O)) (sat : ∀ u, ϖ • u ∈ L → u ∈ L)
    (T : Finset X) (inj : ∀ u ∈ L, (∀ x ∈ T, u x = 0) → u = 0) {n : ℕ} (f : Fin n → X → O) (hf : ∀ i, f i ∈ L)
    (ind : LinearIndependent O f) : ∃ b : Fin n → X → O, (∀ i, b i ∈ L) ∧ LinearIndependent k fun i x => r (b i x) := by
  let ρ : L →ₗ[O] (T → O) := { toFun := fun u x => u.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have ij : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun u e => Subtype.ext (inj u.1 u.2 fun x hx =>
    congrFun e ⟨x, hx⟩)
  have : Module.Finite O L := Module.Finite.of_injective ρ ij
  have : Module.Free O L := inferInstance
  let B := Module.finBasis O L
  have hn : n ≤ finrank O L := by
    have i' : LinearIndependent O fun i => (⟨f i, hf i⟩ : L) := LinearIndependent.of_comp L.subtype ind
    simpa using i'.fintype_card_le_finrank
  let e : Fin n → Fin (finrank O L) := Fin.castLE hn
  refine ⟨fun i => (B (e i)).1, fun i => (B (e i)).2, Fintype.linearIndependent_iff.2 fun g hg i => ?_⟩
  choose a ha using fun i => sj (g i)
  let w : L := ∑ j, a j • B (e j)
  have hw : ∀ x, r (w.1 x) = 0 := fun x => by
    have := congrFun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp [w, ha, this]
  choose y hy using fun x => hr _ (hw x)
  have hyL : y ∈ L := sat y (by
    have : ϖ • y = w.1 := funext fun x => by simp [hy x]
    exact this ▸ w.2)
  have e2 : ϖ • (⟨y, hyL⟩ : L) = w := Subtype.ext (funext fun x => by simp [hy x])
  have e3 := congrArg (fun u => B.repr u (e i)) e2
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, w, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, Module.Basis.repr_self] at e3
  have e4 : ∑ j, a j * (Finsupp.single (e j) (1 : O)) (e i) = a i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ n
      have : e j ≠ e i := (Fin.castLE_injective hn).ne n
      simp [Finsupp.single_apply, this]
    · simp
  rw [← ha i, ← e4, ← e3, map_mul, h0, zero_mul]
lemma fac {F A B : Type} [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B] (g : A →ₗ[F] A) (R : A →ₗ[F] B)
    (le : ∀ a, g a = 0 → R a = 0) : ∃ s : A →ₗ[F] B, ∀ a, s (g a) = R a := by
  have l1 : LinearMap.ker g ≤ LinearMap.ker R := fun a h => le a h
  have ig : LinearMap.ker ((LinearMap.ker g).liftQ g le_rfl) = ⊥ := Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨t, ht⟩ := LinearMap.exists_leftInverse_of_injective _ ig
  refine ⟨((LinearMap.ker g).liftQ R l1).comp t, fun a => ?_⟩
  have e : g a = (LinearMap.ker g).liftQ g le_rfl (Submodule.Quotient.mk a) := by simp
  have e2 := LinearMap.congr_fun ht (Submodule.Quotient.mk a)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at e2
  rw [LinearMap.comp_apply, e, e2]; simp
lemma exists_factor_of_ker_le₂ {A B : Type} [AddCommGroup A] [AddCommGroup B] (p : ℕ) [Fact p.Prime] (hA : ∀ x : A, p • x = 0) (hB : ∀ x : B, p • x = 0)
    (g : A →+ A) (R : A →+ B) (le : ∀ a, g a = 0 → R a = 0) : ∃ s : A →+ B, ∀ a, s (g a) = R a := by
  letI := AddCommGroup.zmodModule hA
  letI := AddCommGroup.zmodModule hB
  obtain ⟨t, ht⟩ := fac (g.toZModLinearMap p) (R.toZModLinearMap p) le
  exact ⟨t.toAddMonoidHom, ht⟩
lemma split {O k : Type} [CommRing O] [IsDomain O] [Field k] (r : O →+* k) (p : ℕ) [Fact p.Prime] [CharP k p] (π ϖ : O) (π0 : π ≠ 0)
    (h0 : r ϖ = 0) (hl : π * ϖ ∣ (p : O)) :
    ∃ s : O →+ k, (∀ x, π * ϖ ∣ x → s x = 0) ∧ ∀ y, s (π * y) = r y := by
  let I := Ideal.span {π * ϖ}
  have mkz : ∀ x, Ideal.Quotient.mk I x = 0 ↔ π * ϖ ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hA : ∀ x : O ⧸ I, p • x = 0 := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk I), ← map_mul, mkz]
    exact hl.mul_right a
  have hk : ∀ x : k, p • x = 0 := fun x => by simp [nsmul_eq_mul, CharP.cast_eq_zero]
  let r' : (O ⧸ I) →+* k := Ideal.Quotient.lift I r fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [h0]
  obtain ⟨t, ht⟩ := exists_factor_of_ker_le₂ p hA hk (AddMonoidHom.mulLeft (Ideal.Quotient.mk I π)) r'.toAddMonoidHom fun a ha => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    have e : Ideal.Quotient.mk I (π * y) = 0 := by simpa using ha
    obtain ⟨b, hb⟩ := (mkz _).1 e
    have : y = ϖ * b := mul_left_cancel₀ π0 (by rw [hb, mul_assoc])
    simp [r', this, h0]
  refine ⟨t.comp (Ideal.Quotient.mk I).toAddMonoidHom, fun x hx => ?_, fun y => ?_⟩
  · change t (Ideal.Quotient.mk I x) = 0
    rw [(mkz x).2 hx, map_zero]
  · change t (Ideal.Quotient.mk I (π * y)) = r y
    have := ht (Ideal.Quotient.mk I y)
    rw [AddMonoidHom.coe_mulLeft, ← map_mul] at this
    rw [this]
    simp [r']
end lat
end TotallyRealModularity.H.qc.HyperplanePencil
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar)
open EllipticTateModule (ez zO)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleCupProduct
open HyperplanePencil
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

lemma eps_int (g : G) : ∃ n : ℕ, (l : OE E) ∣ integralCyclotomicChar E g - n ∧ ek l g = (n : kl l) := by
  obtain ⟨d, e⟩ : (l : ℤ_[l]) ∣ (ez l g : ℤ_[l]) - ((PadicInt.toZMod (ez l g : ℤ_[l])).val : ℕ) := by
    have := PadicInt.toZMod_spec (ez l g : ℤ_[l])
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ZMod.cast_eq_val] at this
    exact_mod_cast this
  refine ⟨(PadicInt.toZMod (ez l g : ℤ_[l])).val, ⟨OrdinaryLocalFamily.padicIntInclusion₂ E d, ?_⟩, rfl⟩
  have := congrArg (OrdinaryLocalFamily.padicIntInclusion₂ E) e
  simp only [map_sub, map_natCast, map_mul] at this
  exact this

theorem cup_of {D : Subgroup G} {π ϖ : OE E} (π0 : π ≠ 0) (h0 : rs E ϖ = 0) (hl' : π * ϖ ∣ (l : OE E)) {c ψ η : G → OE E}
    (cc : Coc D (fun g => integralCyclotomicChar E g * ψ g) c) (hψ : ∀ g ∈ D, π * ϖ ∣ ψ g - 1 - π * η g)
    (lc : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ D ⊓ Gal N, π * ϖ ∣ c h) :
    CupProductIsCoboundary D (fun g => rs E (η g)) (fun g => rs E (c g)) := by
  obtain ⟨s, s0, s1⟩ := split (rs E) l π ϖ π0 h0 hl'
  have key : ∀ g ∈ D, ∀ h ∈ D, s (c (g * h)) = s (c g) + ek l g * s (c h) + ek l g * rs E (η g) * rs E (c h) := fun g hg h hh => by
    obtain ⟨n, ⟨y, hy⟩, e⟩ := eps_int (E := E) g
    obtain ⟨x, hx⟩ := hψ g hg
    obtain ⟨z, hz⟩ := hl'
    have d1 : π * ϖ ∣ integralCyclotomicChar E g * ψ g * c h - ((n : OE E) * c h + (n : OE E) * (π * (η g * c h))) :=
      ⟨z * y * ψ g * c h + n * x * c h, by
        linear_combination (ψ g * c h) * hy + (y * ψ g * c h) * hz + ((n : OE E) * c h) * hx⟩
    have e1 : ∀ a : OE E, s (n * a) = (n : kl l) * s a := fun a => by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    have e2 : s (integralCyclotomicChar E g * ψ g * c h) = s ((n : OE E) * c h + (n : OE E) * (π * (η g * c h))) := by
      rw [← sub_eq_zero, ← map_sub]; exact s0 _ d1
    rw [cc g hg h hh, map_add, e2, map_add, e1, e1, s1, map_mul, e]
    ring
  obtain ⟨N, fN, hN⟩ := lc
  have hπ : ∀ h ∈ D ⊓ Gal N, rs E (c h) = 0 ∧ s (c h) = 0 := fun h hh => by
    obtain ⟨y, hy⟩ := hN h hh
    exact ⟨by rw [hy]; simp [h0], s0 _ (hN h hh)⟩
  refine ⟨fun g => s (c g), ⟨N, fN, fun g hg h hh => ?_⟩, key⟩
  dsimp only
  rw [key g hg h hh.1, (hπ h hh).1, (hπ h hh).2]; simp

lemma cup_lin {D : Subgroup G} {η₁ η₂ η c : G → kl l} (a b : kl l) (h₁ : CupProductIsCoboundary D η₁ c) (h₂ : CupProductIsCoboundary D η₂ c)
    (e : ∀ g ∈ D, η g = a * η₁ g + b * η₂ g) : CupProductIsCoboundary D η c := by
  obtain ⟨x, ⟨N, fN, hN⟩, hx⟩ := h₁
  obtain ⟨y, ⟨M, fM, hM⟩, hy⟩ := h₂
  refine ⟨fun g => a * x g + b * y g, ⟨N ⊔ M, fd_sup fN fM, fun g hg h hh => ?_⟩, fun g hg h hh => ?_⟩
  · dsimp only
    rw [hN g hg h ⟨hh.1, Gal_sup_le_left hh.2⟩, hM g hg h ⟨hh.1, Gal_sup_le_right hh.2⟩]
  · simp only [hx g hg h hh, hy g hg h hh, e g hg]; ring
lemma cup_congr {D : Subgroup G} {η c c' : G → kl l} (h : CupProductIsCoboundary D η c) (e : ∀ g ∈ D, c g = c' g) : CupProductIsCoboundary D η c' := by
  obtain ⟨x, a, hx⟩ := h
  exact ⟨x, a, fun g hg h hh => by rw [hx g hg h hh, e h hh]⟩
def kE (E : Cf l) : Subfield (kl l) where
  carrier := Set.range (rs E)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    by_cases h : rs E a = 0
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨u, rfl⟩ := unit_iff.2 fun n => h (residue_eq_zero_iff_norm_lt_one₃.2 n)
      exact ⟨(u⁻¹ : (OE E)ˣ), eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])⟩
lemma mem_coeffResidueField {x : kl l} : x ∈ kE E ↔ ∃ o, rs E o = x := Iff.rfl
def rk (E : Cf l) : OE E →+* kE E := (rs E).codRestrict (kE E) fun o => ⟨o, rfl⟩
@[simp] lemma rk_val (o : OE E) : (rk E o : kl l) = rs E o := rfl
lemma rk_surj : Function.Surjective (rk E) := fun x => by
  obtain ⟨o, e⟩ := x.2
  exact ⟨o, Subtype.ext e⟩
lemma finite_kE_of_finiteDimensional (fd : FiniteDimensional ℚ_[l] E) : Finite (kE E) := by
  obtain ⟨T, hT⟩ := net fd one_pos
  refine Set.Finite.to_subtype (Set.Finite.subset (T.finite_toSet.image (rs E)) ?_)
  rintro _ ⟨o, rfl⟩
  obtain ⟨t, ht, h⟩ := hT o
  exact ⟨t, ht, by rw [eq_comm, ← sub_eq_zero, ← map_sub]; exact residue_eq_zero_iff_norm_lt_one₃.2 (by simpa using h)⟩
def CyclotomicCocycleSubmodule (k : Subfield (kl l)) (D : Subgroup G) : Submodule k (G → k) where
  carrier := {w | (∀ g, g ∉ D → w g = 0) ∧ Coc D (ek l) (fun g => (w g : kl l)) ∧ IsOpenSubgroupInvariant D fun g => (w g : kl l)}
  add_mem' := by
    rintro a b ⟨a1, a2, N, fN, hN⟩ ⟨b1, b2, M, fM, hM⟩
    refine ⟨fun g hg => by simp [a1 g hg, b1 g hg], fun g hg h hh => ?_, N ⊔ M, fd_sup fN fM, fun g hg h hh => ?_⟩
    · have := a2 g hg h hh
      have := b2 g hg h hh
      simp only [Pi.add_apply, Subfield.coe_add] at *
      linear_combination a2 g hg h hh + b2 g hg h hh
    · have := hN g hg h ⟨hh.1, Gal_sup_le_left hh.2⟩
      have := hM g hg h ⟨hh.1, Gal_sup_le_right hh.2⟩
      simp only [Pi.add_apply, Subfield.coe_add] at *
      rw [hN g hg h ⟨hh.1, Gal_sup_le_left hh.2⟩, hM g hg h ⟨hh.1, Gal_sup_le_right hh.2⟩]
  zero_mem' := ⟨fun _ _ => rfl, fun g _ h _ => by simp, ⊥, inferInstance, fun g _ h _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨a1, a2, N, fN, hN⟩
    refine ⟨fun g hg => by simp [a1 g hg], fun g hg h hh => ?_, N, fN, fun g hg h hh => ?_⟩
    · have := a2 g hg h hh
      simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul] at *
      linear_combination (c : kl l) * this
    · have := hN g hg h hh
      simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul] at *
      rw [this]
end TotallyRealModularity.H.qc.CocycleCupProduct
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleLattice
open HyperplanePencil CocycleCupProduct
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

def Lat (D : Subgroup G) {m : ℕ} (f : Fin m → G → OE E) : Submodule (OE E) (G → OE E) where
  carrier := {u | (∀ g, g ∉ D → u g = 0) ∧ ∃ a : Fin m → E, ∀ g ∈ D, (u g : Ql l) = ∑ i, (a i : Ql l) * f i g}
  add_mem' := by
    rintro u u' ⟨h, a, ha⟩ ⟨h', a', ha'⟩
    refine ⟨fun g hg => by simp [h g hg, h' g hg], a + a', fun g hg => ?_⟩
    simp [ha g hg, ha' g hg, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => rfl, 0, fun g _ => by simp⟩
  smul_mem' := by
    rintro c u ⟨h, a, ha⟩
    refine ⟨fun g hg => by simp [h g hg], fun i => ⟨c, c.2.1⟩ * a i, fun g hg => ?_⟩
    simp [ha g hg, Finset.mul_sum, mul_assoc]

def Lam (D : Subgroup G) {m : ℕ} (f : Fin m → G → OE E) : Submodule (kE E) (G → kE E) where
  carrier := {w | ∃ u ∈ Lat D f, ∀ g, w g = rk E (u g)}
  add_mem' := by
    rintro a b ⟨u, hu, ea⟩ ⟨v, hv, eb⟩
    exact ⟨u + v, Submodule.add_mem _ hu hv, fun g => by simp [ea g, eb g]⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun _ => by simp⟩
  smul_mem' := by
    rintro c w ⟨u, hu, e⟩
    obtain ⟨o, rfl⟩ := rk_surj c
    exact ⟨o • u, Submodule.smul_mem _ _ hu, fun g => by simp [e g]⟩
theorem coeffIntegers_isPrincipalIdealRing (fd : FiniteDimensional ℚ_[l] E) : IsPrincipalIdealRing (OE E) := by
  have := noethO fd
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  have nf : ¬ IsField (OE E) := fun h => by
    obtain ⟨y, hy⟩ := h.mul_inv_cancel (a := ϖ) fun e => h0 (by simp [e])
    exact unit_iff.1 (IsUnit.of_mul_eq_one _ hy) h1
  have e : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))
  have t := (IsDiscreteValuationRing.TFAE (OE E) nf).out 1 5
  have p : (maximalIdeal (OE E)).IsPrincipal := ⟨⟨ϖ, e⟩⟩
  have d : IsDiscreteValuationRing (OE E) := t.2 p
  exact d.toIsPrincipalIdealRing

theorem lam_rank (fd : FiniteDimensional ℚ_[l] E) (D : Subgroup G) {m : ℕ} (f : Fin m → G → OE E)
    (ind : ∀ a : Fin m → E, (∀ g ∈ D, ∑ i, (a i : Ql l) * (f i g : Ql l) = 0) → a = 0) :
    ∃ b : Fin m → G → kE E, (∀ i, b i ∈ Lam D f) ∧ LinearIndependent (kE E) b := by
  have := coeffIntegers_isPrincipalIdealRing fd
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  let f' : Fin m → G → OE E := fun i g => if g ∈ D then f i g else 0
  have hf' : ∀ i, f' i ∈ Lat D f := fun i => ⟨fun g hg => by simp [f', hg], Pi.single i 1, fun g hg => by
    rw [Finset.sum_eq_single i (fun j _ n => by simp [Pi.single_apply, n]) (by simp)]
    simp [f', hg]⟩
  have sat : ∀ u, ϖ • u ∈ Lat D f → u ∈ Lat D f := fun u ⟨h, a, ha⟩ => by
    refine ⟨fun g hg => ?_, fun i => (⟨ϖ, ϖ.2.1⟩ : E)⁻¹ * a i, fun g hg => ?_⟩
    · have := h g hg
      simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at this
      exact this.resolve_left fun e => h0 (by simp [e])
    · have := ha g hg
      simp only [Pi.smul_apply, smul_eq_mul, Subring.coe_mul] at this
      simp only [IntermediateField.coe_mul, IntermediateField.coe_inv, mul_assoc, ← Finset.mul_sum, ← this]
      field_simp
  obtain ⟨T, hT⟩ := fin_pts (K := E) (X := D) (fun i x => ⟨f i x, (f i x).2.1⟩)
  have inj : ∀ u ∈ Lat D f, (∀ x ∈ T.image Subtype.val, u x = 0) → u = 0 := fun u ⟨h, a, ha⟩ e => funext fun g => by
    by_cases hg : g ∈ D
    · have : ∀ x ∈ T, ∑ i, a i * (⟨f i x, (f i x).2.1⟩ : E) = 0 := fun x hx => Subtype.ext (by
        have := ha x x.2
        rw [e _ (Finset.mem_image_of_mem _ hx)] at this
        simpa using this.symm)
      have e2 := congrArg (fun y : E => (y : Ql l)) (hT a this ⟨g, hg⟩)
      refine Subtype.ext ?_
      rw [ha g hg]
      simpa using e2
    · exact h g hg
  have li : LinearIndependent (OE E) f' := Fintype.linearIndependent_iff.2 fun o e i => by
    have := ind (fun i => ⟨o i, (o i).2.1⟩) fun g hg => by
      have := congrArg (fun u : G → OE E => ((u g : OE E) : Ql l)) e
      simpa [f', hg] using this
    exact Subtype.ext (congrArg (fun a : Fin m → E => ((a i : E) : Ql l)) this)
  obtain ⟨b, b1, b2⟩ := lat_red (rk E) rk_surj ϖ (Subtype.ext (residue_eq_zero_iff_norm_lt_one₃.2 h1))
    (fun o e => h2 o (residue_eq_zero_iff_norm_lt_one₃.1 (congrArg Subtype.val e))) (fun e => h0 (by simp [e])) (Lat D f) sat _ inj f' hf' li
  exact ⟨_, fun i => ⟨b i, b1 i, fun _ => rfl⟩, b2⟩

section red
variable {D : Subgroup G} {ψ : G → (OE E)ˣ} {m : ℕ} {f : Fin m → G → OE E}
lemma residue_cyclotomic_eq_residualCyclotomic (g : G) : rs E (integralCyclotomicChar E g) = ek l g := by
  obtain ⟨n, ⟨y, hy⟩, e⟩ := eps_int (E := E) g
  have := congrArg (rs E) hy
  simp only [map_sub, map_natCast, map_mul, CharP.cast_eq_zero, zero_mul, sub_eq_zero] at this
  rw [this, e]
lemma cyclotomic_ne_zero₂ (g : G) : integralCyclotomicChar E g ≠ 0 := fun e => r.unit_coe_ne_zero (r.eu l g)
  (show eps l g = 0 from congrArg Subtype.val e)
lemma cont_dvd {c : G → OE E} (h1 : ψ 1 = 1) (cc : Coc D (fun g => integralCyclotomicChar E g * ψ g) c)
    (ct : ContinuousOn (fun g => (c g : Ql l)) D) {x : OE E} (x0 : x ≠ 0) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ D ⊓ Gal N, x ∣ c h := by
  have c1 : c 1 = 0 := by
    have := cc 1 D.one_mem 1 D.one_mem
    rw [mul_one] at this
    have e := left_eq_add.1 this
    exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero (cyclotomic_ne_zero₂ 1) (by simp [h1]))
  have x0' : (x : Ql l) ≠ 0 := fun e => x0 (Subtype.ext e)
  have t := ct 1 D.one_mem
  rw [ContinuousWithinAt, c1] at t
  have ev := (Metric.tendsto_nhds.1 t) _ (norm_pos_iff.2 x0')
  have nr : r.EventuallyNearOne D fun h => ‖(c h : Ql l)‖ < ‖(x : Ql l)‖ := (eventually_nhdsWithin_iff.1 ev).mono fun g a b => by
    simpa [dist_eq_norm] using a b
  obtain ⟨N, fN, hN⟩ := r.nr_iff.1 nr
  exact ⟨N, fN, fun h hh => dvd_of_norm x0' (hN h hh).le⟩
lemma Coc_of_mem_Lat (hf : ∀ i, Coc D (fun g => integralCyclotomicChar E g * ψ g) (f i)) {u : G → OE E} (hu : u ∈ Lat D f) :
    Coc D (fun g => integralCyclotomicChar E g * ψ g) u := fun g hg h hh => by
  obtain ⟨-, a, ha⟩ := hu
  refine Subtype.ext ?_
  simp only [Subring.coe_add, Subring.coe_mul]
  rw [ha _ (mul_mem hg hh), ha g hg, ha h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf i g hg h hh]
  simp only [Subring.coe_add, Subring.coe_mul]; ring
lemma lat_cont (hf : ∀ i, ContinuousOn (fun g => (f i g : Ql l)) D) {u : G → OE E} (hu : u ∈ Lat D f) :
    ContinuousOn (fun g => (u g : Ql l)) D := by
  obtain ⟨-, a, ha⟩ := hu
  exact (continuousOn_finset_sum _ fun i _ => continuousOn_const.mul (hf i)).congr ha
lemma red_mem (h1 : ψ 1 = 1) (hψ : ∀ g ∈ D, rs E (ψ g : OE E) = 1) {ϖ : OE E} (ϖ0 : ϖ ≠ 0) (hϖ : rs E ϖ = 0) {c : G → OE E}
    (cc : Coc D (fun g => integralCyclotomicChar E g * ψ g) c) (ct : ContinuousOn (fun g => (c g : Ql l)) D) (sp : ∀ g, g ∉ D → c g = 0) :
    (fun g => rk E (c g)) ∈ CyclotomicCocycleSubmodule (kE E) D := by
  have co : Coc D (ek l) fun g => ((rk E (c g) : kE E) : kl l) := fun g hg h hh => by
    simp only [rk_val]
    rw [cc g hg h hh, map_add, map_mul, map_mul, residue_cyclotomic_eq_residualCyclotomic, hψ g hg, mul_one]
  obtain ⟨N, fN, hN⟩ := cont_dvd h1 cc ct ϖ0
  refine ⟨fun g hg => by simp [sp g hg], co, N, fN, fun g hg h hh => ?_⟩
  obtain ⟨y, hy⟩ := hN h hh
  have : rs E (c h) = 0 := by rw [hy, map_mul, hϖ, zero_mul]
  refine (co g hg h hh.1).trans ?_
  simp [this]
end red
end TotallyRealModularity.H.qc.CocycleLattice
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleHyperplaneCover
open HyperplanePencil CocycleCupProduct CocycleLattice
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {D : Subgroup G}

lemma eps_mul (g h : G) : integralCyclotomicChar E (g * h) = integralCyclotomicChar E g * integralCyclotomicChar E h :=
  Subtype.ext (congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (r.cyclotomicUnit_mul g h))
def eC (E : Cf l) (D : Subgroup G) (g : G) : OE E := if g ∈ D then integralCyclotomicChar E g - 1 else 0
lemma rk_eC_mem_Zc (E : Cf l) (D : Subgroup G) : (fun g => rk E (eC E D g)) ∈ CyclotomicCocycleSubmodule (kE E) D := by
  have : ((1 : G → (OE E)ˣ) 1) = 1 := rfl
  refine red_mem (ψ := 1) this (fun _ _ => by simp) (ϖ := (l : OE E)) (fun e => l_ne (by simpa using congrArg Subtype.val e))
    (by simp) (fun g hg h hh => ?_) ?_ (fun g hg => by simp [eC, hg])
  · simp only [eC, hg, hh, mul_mem hg hh, if_true, eps_mul, Pi.one_apply, Units.val_one]; ring
  · refine (((GaloisComparison.eps_cont l).continuousOn).sub (continuousOn_const (c := (1 : Ql l)))).congr fun g hg => ?_
    have : g ∈ D := hg
    simp only [eC, this, if_true]; rfl
lemma cocycle_coe_of_mem {k : Subfield (kl l)} {w : G → kE E} (h : w ∈ CyclotomicCocycleSubmodule (kE E) D) (s : kE E ≤ k) : IsLocallyConstantCyclotomicCocycle k D fun g => (w g : kl l) :=
  ⟨h.2.1, h.2.2, fun g _ => s (w g).2⟩
set_option maxHeartbeats 1000000 in
theorem z_rank (fd : FiniteDimensional ℚ_[l] E) (d : ℕ) (hd : ∀ (n : ℕ) (c : Fin n → G → kl l), d + 1 + (if ∀ g ∈ D, ek l g = 1 then 1 else 0) < n →
    (∀ i, IsLocallyConstantCyclotomicCocycle ⊤ D (c i)) → ∃ (a : Fin n → kl l) (b : kl l), a ≠ 0 ∧ ∀ g ∈ D, ∑ i, a i * c i g = (ek l g - 1) * b) :
    Module.Finite (kE E) (CyclotomicCocycleSubmodule (kE E) D) ∧ finrank (kE E) (CyclotomicCocycleSubmodule (kE E) D) ≤ d + 2 := by
  let K := kE E
  let e : CyclotomicCocycleSubmodule K D := ⟨_, rk_eC_mem_Zc E D⟩
  have ee : ∀ g, ((e.1 g : K) : kl l) = if g ∈ D then ek l g - 1 else 0 := fun g => by
    by_cases h : g ∈ D <;> simp [e, eC, h, residue_cyclotomic_eq_residualCyclotomic]
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K (kl l))
    (LinearMap.ker_eq_bot.2 (algebraMap K (kl l)).injective)
  have p1 : ∀ x : K, p (x : kl l) = x := fun x => LinearMap.congr_fun hp x
  have hx : ∀ (x : K) (y : kl l), x * p y = p ((x : kl l) * y) := fun x y => by
    rw [← smul_eq_mul, ← map_smul]; rfl
  have key : ∀ n, d + 1 + (if ∀ g ∈ D, ek l g = 1 then 1 else 0) < n + 1 → ∀ f : Fin (n + 1) → CyclotomicCocycleSubmodule K D,
      ∃ (a : Fin (n + 1) → K) (b : K), a ≠ 0 ∧ ∑ i, a i • f i = b • e := fun n hn f => by
    obtain ⟨a, b, a0, h⟩ := hd (n + 1) (fun i g => ((f i).1 g : kl l)) hn fun i => cocycle_coe_of_mem (f i).2 le_top
    obtain ⟨j, hj⟩ := Function.ne_iff.1 a0
    refine ⟨fun i => p (a i / a j), p (b / a j), fun e0 => ?_, Subtype.ext (funext fun g => ?_)⟩
    · have := congrFun e0 j
      rw [div_self hj] at this
      have o := p1 1
      simp only [Pi.zero_apply] at this
      exact one_ne_zero ((OneMemClass.coe_one K ▸ o).symm.trans this)
    · simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hg : g ∈ D
      · have e1 : ∑ i, ((f i).1 g : kl l) * (a i / a j) = ((e.1 g : K) : kl l) * (b / a j) := by
          rw [ee, if_pos hg, ← mul_div_assoc, ← h g hg, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        have e3 := congrArg p e1
        rw [map_sum, ← hx] at e3
        rw [mul_comm (p (b / a j)), ← e3]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, hx]
      · have e0 : e.1 g = 0 := Subtype.ext (by rw [ee, if_neg hg]; rfl)
        rw [e0, mul_zero]
        exact Finset.sum_eq_zero fun i _ => by rw [(f i).2.1 g hg, mul_zero]
  by_cases hδ : ∀ g ∈ D, ek l g = 1
  · obtain ⟨a, b⟩ := rank_bd e (d + 2) (key _ (by rw [if_pos hδ]; omega))
    refine ⟨a, ?_⟩
    have e0 : e = 0 := Subtype.ext (funext fun g => Subtype.ext (by
      rw [ee]
      by_cases hg : g ∈ D
      · simp [hg, hδ g hg]
      · simp [hg]))
    rw [e0] at b
    have z : finrank K (K ∙ (0 : CyclotomicCocycleSubmodule K D)) = 0 := by rw [Submodule.span_zero_singleton]; simp
    change finrank K (CyclotomicCocycleSubmodule K D) ≤ d + 2
    omega
  · obtain ⟨a, b⟩ := rank_bd e (d + 1) (key _ (by rw [if_neg hδ]; omega))
    refine ⟨a, b.trans ?_⟩
    have : finrank K (K ∙ e) ≤ 1 := by
      by_cases e0 : e = 0
      · rw [e0, Submodule.span_zero_singleton]; simp
      · rw [finrank_span_singleton e0]
    omega
structure IsCocycleValuation (D : Subgroup G) (v : (G → kl l) → kl l) : Prop where
  lin : ∀ c c' (a b : kl l), IsLocallyConstantCyclotomicCocycle ⊤ D c → IsLocallyConstantCyclotomicCocycle ⊤ D c' → v (fun g => a * c g + c' g + (ek l g - 1) * b) = a * v c + v c'
  con : ∀ c c', (∀ g ∈ D, c g = c' g) → v c = v c'
  val : ∀ k c, IsLocallyConstantCyclotomicCocycle k D c → v c ∈ k
lemma cocycle_zero₂ : IsLocallyConstantCyclotomicCocycle (⊤ : Subfield (kl l)) D fun _ => 0 := ⟨fun g _ h _ => by simp, ⟨⊥, inferInstance, fun _ _ _ _ => rfl⟩, fun _ _ => trivial⟩
lemma IsCocycleValuation.zero {v : (G → kl l) → kl l} (h : IsCocycleValuation D v) : v (fun _ => 0) = 0 := by
  have := h.lin _ _ 1 0 cocycle_zero₂ cocycle_zero₂
  simp only [one_mul, add_zero, mul_zero] at this
  exact left_eq_add.1 this
def vL {v : (G → kl l) → kl l} (h : IsCocycleValuation D v) : CyclotomicCocycleSubmodule (kE E) D →ₗ[kE E] kE E where
  toFun w := ⟨v fun g => (w.1 g : kl l), h.val _ _ (cocycle_coe_of_mem w.2 le_rfl)⟩
  map_add' a b := Subtype.ext (by
    have := h.lin _ _ 1 0 (cocycle_coe_of_mem a.2 le_top) (cocycle_coe_of_mem b.2 le_top)
    simp only [one_mul, mul_zero, add_zero] at this
    exact this)
  map_smul' c a := Subtype.ext (by
    have := h.lin _ _ c 0 (cocycle_coe_of_mem a.2 le_top) cocycle_zero₂
    simp only [add_zero, mul_zero] at this
    rw [h.zero, add_zero] at this
    exact this)
@[simp] lemma coe_vL_eq_apply {v : (G → kl l) → kl l} (h : IsCocycleValuation D v) (w : CyclotomicCocycleSubmodule (kE E) D) : (vL h w : kl l) = v fun g => (w.1 g : kl l) := rfl
def cut (E : Cf l) (D : Subgroup G) (c : G → kl l) (g : G) : kE E := if h : g ∈ D ∧ c g ∈ kE E then ⟨c g, h.2⟩ else 0
lemma cut_val {c : G → kl l} {k : Subfield (kl l)} (hk : k ≤ kE E) (hc : IsLocallyConstantCyclotomicCocycle k D c) {g : G} (hg : g ∈ D) : (cut E D c g : kl l) = c g := by
  simp [cut, hg, hk (hc.2.2 g hg)]
lemma cut_mem {c : G → kl l} {k : Subfield (kl l)} (hk : k ≤ kE E) (hc : IsLocallyConstantCyclotomicCocycle k D c) : cut E D c ∈ CyclotomicCocycleSubmodule (kE E) D := by
  obtain ⟨N, fN, hN⟩ := hc.2.1
  have v := fun {g} (hg : g ∈ D) => cut_val (E := E) hk hc hg
  refine ⟨fun g hg => by simp [cut, hg], fun g hg h hh => ?_, N, fN, fun g hg h hh => ?_⟩
  · change (cut E D c (g * h) : kl l) = (cut E D c g : kl l) + ek l g * (cut E D c h : kl l)
    rw [v (mul_mem hg hh), v hg, v hh]; exact hc.1 g hg h hh
  · change (cut E D c (g * h) : kl l) = (cut E D c g : kl l)
    rw [v (mul_mem hg hh.1), v hg]; exact hN g hg h hh

theorem cover [Finite (kE E)] {v : (G → kl l) → kl l} (h : IsCocycleValuation D v) {d : ℕ} [Module.Finite (kE E) (CyclotomicCocycleSubmodule (kE E) D)]
    (hr : finrank (kE E) (CyclotomicCocycleSubmodule (kE E) D) ≤ d + 2) (cu : ∃ c, IsLocallyConstantCyclotomicCocycle ⊥ D c ∧ v c ≠ 0) {ηu η₀ : G → kl l}
    (hu : ∀ c, IsLocallyConstantCyclotomicCocycle ⊤ D c → CupProductIsCoboundary D ηu c → v c = 0) {c₀ : G → kl l} (z0 : IsLocallyConstantCyclotomicCocycle ⊥ D c₀) (v0 : v c₀ = 0) (n0 : ¬ CupProductIsCoboundary D η₀ c₀)
    (Wi : Submodule (kE E) (G → kE E)) (W : kE E → Submodule (kE E) (G → kE E)) (hWi : Wi ≤ CyclotomicCocycleSubmodule (kE E) D)
    (hW : ∀ t, W t ≤ CyclotomicCocycleSubmodule (kE E) D) (ri : ∃ b : Fin (d + 1) → G → kE E, (∀ i, b i ∈ Wi) ∧ LinearIndependent (kE E) b)
    (rW : ∀ t, ∃ b : Fin (d + 1) → G → kE E, (∀ i, b i ∈ W t) ∧ LinearIndependent (kE E) b)
    (ci : ∀ w ∈ Wi, CupProductIsCoboundary D ηu fun g => (w g : kl l))
    (ct : ∀ t, ∀ w ∈ W t, CupProductIsCoboundary D (fun g => η₀ g + (t : kl l) * ηu g) fun g => (w g : kl l))
    {x : G → kE E} (hx : x ∈ CyclotomicCocycleSubmodule (kE E) D) : x ∈ Wi ∨ ∃ t, x ∈ W t := by
  let K := kE E
  let Z := CyclotomicCocycleSubmodule K D
  let f : Z →ₗ[K] K := vL h
  have hr' : finrank K Z ≤ d + 2 := hr
  have up : ∀ S : Submodule K (G → K), S ≤ Z → (∃ b : Fin (d + 1) → G → K, (∀ i, b i ∈ S) ∧ LinearIndependent K b) →
      d + 1 ≤ finrank K (S.comap Z.subtype) := fun S le ⟨b, hb, li⟩ => by
    let u : Fin (d + 1) → S.comap Z.subtype := fun i => ⟨⟨b i, le (hb i)⟩, hb i⟩
    have lu : LinearIndependent K u := LinearIndependent.of_comp ((S.comap Z.subtype).subtype)
      (LinearIndependent.of_comp Z.subtype li)
    have : Module.Finite K (S.comap Z.subtype) := FiniteDimensional.finiteDimensional_submodule (K := K) (V := Z) _
    simpa using lu.fintype_card_le_finrank
  obtain ⟨c₁, z1, v1⟩ := cu
  have bl : ⊥ ≤ kE E := bot_le
  have cv : ∀ {c}, IsLocallyConstantCyclotomicCocycle ⊥ D c → ∀ m, v (fun g => ((⟨cut E D c, m⟩ : Z).1 g : kl l)) = v c := fun z m =>
    h.con _ _ fun g hg => cut_val bl z hg
  have f0 : f ≠ 0 := fun e => v1 (by
    have e2 := congrArg (fun u : Z →ₗ[K] K => ((u ⟨cut E D c₁, cut_mem bl z1⟩ : K) : kl l)) e
    have e3 : v (fun g => ((⟨cut E D c₁, cut_mem bl z1⟩ : Z).1 g : kl l)) = 0 := e2
    rwa [cv z1] at e3)
  have rk1 : finrank K (LinearMap.ker f) + 1 = finrank K Z := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective f0), finrank_top, finrank_self] at this
    omega
  have eqW : ∀ S : Submodule K (G → K), S ≤ Z → (∃ b : Fin (d + 1) → G → K, (∀ i, b i ∈ S) ∧ LinearIndependent K b) →
      S.comap Z.subtype ≤ LinearMap.ker f → S.comap Z.subtype = LinearMap.ker f := fun S le b l2 =>
    Submodule.eq_of_le_of_finrank_le l2 (by have := up S le b; omega)
  have ei : Wi.comap Z.subtype = LinearMap.ker f := eqW _ hWi ri fun w hw => LinearMap.mem_ker.2 (Subtype.ext
    (hu _ (cocycle_coe_of_mem w.2 le_top) (ci _ hw)))
  let c₀' : Z := ⟨cut E D c₀, cut_mem bl z0⟩
  have k0 : c₀' ∈ LinearMap.ker f := LinearMap.mem_ker.2 (Subtype.ext ((cv z0 _).trans v0))
  by_cases hvx : f ⟨x, hx⟩ = 0
  · left
    have : (⟨x, hx⟩ : Z) ∈ Wi.comap Z.subtype := ei ▸ LinearMap.mem_ker.2 hvx
    exact this
  right
  obtain ⟨t, ht⟩ := pencil f (fun t => (W t).comap Z.subtype) (fun t => by have := up _ (hW t) (rW t); omega)
    (fun t le => n0 (by
      have e := eqW _ (hW t) (rW t) le
      have m1 : c₀' ∈ (W t).comap Z.subtype := e ▸ k0
      have m2 : c₀' ∈ Wi.comap Z.subtype := ei ▸ k0
      exact cup_congr (cup_lin 1 (-(t : kl l)) (ct t _ m1) (ci _ m2) fun g _ => by ring) fun g hg => cut_val bl z0 hg))
    (fun t s n w hw => LinearMap.mem_ker.2 (Subtype.ext (hu _ (cocycle_coe_of_mem w.2 le_top) (by
      have d0 : (t : kl l) - s ≠ 0 := sub_ne_zero.2 fun e => n (Subtype.ext e)
      exact cup_lin ((t : kl l) - s)⁻¹ (-((t : kl l) - s)⁻¹) (ct t _ hw.1) (ct s _ hw.2) fun g _ => by
        field_simp; ring)))) ⟨x, hx⟩ hvx
  exact ⟨t, ht⟩
end TotallyRealModularity.H.qc.CocycleHyperplaneCover
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module Filter
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle IsAdditiveCharacterModL)
open LocalLiftingRing.B (Mx EntrywiseNormLe)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleLiftClasses
open HyperplanePencil CocycleCupProduct CocycleLattice CocycleHyperplaneCover
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

lemma nS {a b : Ql l} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
lemma norm_sub_le_of_norm_le₃ {a b : Ql l} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]; exact nS ha (by rwa [norm_neg])
lemma nM {a b : Ql l} {c : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ c) : ‖a * b‖ ≤ c := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
lemma nN (n : ℕ) : ‖(n : Ql l)‖ ≤ 1 := by simpa using r.nle (n : Ol l)
lemma nZ (n : ℤ) : ‖(n : Ql l)‖ ≤ 1 := by simpa using r.nle (n : Ol l)
lemma intCast_eq_zero_of_norm_lt_one {n : ℤ} (h : ‖(n : Ql l)‖ < 1) : (n : ZMod l) = 0 := by
  have e : residue (Ol l) (n : Ol l) = 0 := res_iff.2 (by simpa using h)
  rw [map_intCast, CharP.intCast_eq_zero_iff (kl l) l] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n l).2 e
lemma pw {y : Ql l} (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖(1 + y) ^ n - 1 - n * y‖ ≤ ‖y‖ ^ 2 ∧ ‖(1 + y) ^ n‖ ≤ 1 := by
  have h1 : ‖1 + y‖ ≤ 1 := nS (by simp) hy
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, by rw [pow_succ]; exact nM ih.2 h1⟩
    have : (1 + y) ^ (n + 1) - 1 - ((n + 1 : ℕ) : Ql l) * y = (1 + y) * ((1 + y) ^ n - 1 - n * y) + n * y ^ 2 := by
      push_cast; ring
    rw [this]
    exact nS (nM h1 ih.1) (nM (nN n) (by rw [norm_pow]))
lemma pw1 {y : Ql l} {c : ℝ} (hy : ‖y‖ ≤ 1) (hc : ‖y‖ ≤ c) (n : ℕ) : ‖(1 + y) ^ n - 1‖ ≤ c := by
  have h := (pw hy n).1
  have e : (1 + y) ^ n - 1 = ((1 + y) ^ n - 1 - n * y) + n * y := by ring
  rw [e]
  refine nS (h.trans ?_) (nM (nN n) hc)
  rw [sq]; exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans hc
def sc (c : Ql l) : Mx l 1 := Matrix.of fun _ _ => c
lemma scalar_pow_apply_zero_zero (c : Ql l) (n : ℕ) : (sc c ^ n) 0 0 = c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]; rfl
lemma mul_apply_zero_zero_rank_one (A B : Mx l 1) : (A * B) 0 0 = A 0 0 * B 0 0 := by rw [Matrix.mul_apply, Fin.sum_univ_one]

lemma raw {F : Fld} {P : Ideal Zb} (fF : FiniteDimensional ℚ F) (hP : P.IsMaximal) {φ : G} (hφ : IsFrob F P φ) {c : ℝ} (u : Ol l → Ql l)
    (hu : ∀ s, ‖u s‖ ≤ 1) (cl : ‖(l : Ql l)‖ ≤ c) (c1 : c < 1) (h : ∀ s, ‖u s - 1‖ ≤ c) :
    ∃ X : Ol l → G → Ql l, (∀ s, ∀ a ∈ loc F P, ∀ b ∈ loc F P, X s (a * b) = X s a * X s b) ∧ (∀ s, X s φ = u s) ∧
      (∀ s, ∀ σ ∈ Ine P ⊓ Gal F, X s σ = 1) ∧ ∀ ε > 0, ∃ (d : G → ℕ) (N : Fld), FiniteDimensional ℚ N ∧
        (∀ g ∈ loc F P, ∀ s, ‖X s g - u s ^ d g‖ ≤ ε) ∧ ∀ g ∈ loc F P, g ∈ Gal N → d g = 0 := by
  have a1 : ∀ s, EntrywiseNormLe 1 (sc (u s)) := fun s i j => hu s
  have a2 : ∀ s, EntrywiseNormLe c (sc (u s) ^ 1 - 1) := fun s i j => by
    have e : i = 0 := Subsingleton.elim _ _
    have e' : j = 0 := Subsingleton.elim _ _
    subst e e'
    rw [pow_one, Matrix.sub_apply, Matrix.one_apply_eq]
    exact h s
  obtain ⟨W, w1, w2, w3, w4⟩ := LocalLiftingRing.B.unrFam (n := 1) fF hP hφ (fun s => sc (u s)) a1 one_pos cl c1 a2
  refine ⟨fun s g => W s g 0 0, fun s a ha b hb => ?_, fun s => ?_, fun s σ hσ => ?_, fun ε he => ?_⟩
  · simp only []; rw [w1 s a ha b hb, mul_apply_zero_zero_rank_one]
  · simp only []; rw [w2 s]; rfl
  · simp only []; rw [w3 s σ hσ]; simp
  · obtain ⟨d, N, fN, h1, h2⟩ := w4 ε he
    refine ⟨d, N, fN, fun g hg s => ?_, h2⟩
    have := h1 g hg s 0 0
    rwa [Matrix.sub_apply, scalar_pow_apply_zero_zero] at this
lemma hz {p : Ql l} {q : ℝ} (q0 : 0 < q) (q1 : q < 1) (hp : ‖p‖ = q) {e : ℤ} (h : ‖(e : Ql l) * p‖ ≤ q ^ 2) : (e : ZMod l) = 0 := by
  refine intCast_eq_zero_of_norm_lt_one (lt_of_le_of_lt ?_ q1)
  rw [norm_mul, hp, sq] at h
  exact le_of_mul_le_mul_right h q0
lemma natCast_mul_eq_add_of_multiplicative {D : Subgroup G} {A : G → Ql l} {T : G → ℕ} {p : Ql l} {q : ℝ} (q0 : 0 < q) (q1 : q < 1) (hp : ‖p‖ = q)
    (hA : ∀ g ∈ D, ‖A g - 1 - T g * p‖ ≤ q ^ 2) (m : ∀ a ∈ D, ∀ b ∈ D, A (a * b) = A a * A b) {g h : G} (hg : g ∈ D) (hh : h ∈ D) :
    (T (g * h) : ZMod l) = T g + T h := by
  have pn : ‖p‖ ≤ 1 := hp.le.trans q1.le
  have b1 : ∀ n : ℕ, ‖1 + (n : Ql l) * p‖ ≤ 1 := fun n => nS (by simp) (nM (nN n) pn)
  have e : (((T (g * h) : ℤ) - T g - T h : ℤ) : Ql l) * p = (T g : Ql l) * T h * p ^ 2 + (A g - 1 - T g * p) * (1 + T h * p) +
      (A h - 1 - T h * p) * (1 + T g * p) + (A g - 1 - T g * p) * (A h - 1 - T h * p) - (A (g * h) - 1 - T (g * h) * p) := by
    push_cast; linear_combination m g hg h hh
  have x := hA g hg
  have y := hA h hh
  have t1 : ‖(T g : Ql l) * T h * p ^ 2‖ ≤ q ^ 2 := nM (nM (nN _) (nN _)) (by rw [norm_pow, hp])
  have t2 : ‖(A g - 1 - T g * p) * (A h - 1 - T h * p)‖ ≤ q ^ 2 := by
    rw [mul_comm]; refine nM ?_ x
    exact y.trans (pow_le_one₀ q0.le q1.le)
  have := hz (l := l) q0 q1 hp (e := (T (g * h) : ℤ) - T g - T h) (by
    rw [e]
    exact norm_sub_le_of_norm_le₃ (nS (nS (nS t1 (by rw [mul_comm]; exact nM (b1 _) x)) (by rw [mul_comm]; exact nM (b1 _) y)) t2) (hA _ (mul_mem hg hh)))
  push_cast at this
  linear_combination this
lemma cl_E (fd : FiniteDimensional ℚ_[l] E) : IsClosed (E : Set (Ql l)) :=
  @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ E.toSubalgebra.toSubmodule fd
def sO (s : OE E) : Ol l := ⟨s, mem_padicClosureIntegers_iff_norm_le_one₂.2 (nle s)⟩
end TotallyRealModularity.H.qc.CocycleLiftClasses
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module Filter
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle IsAdditiveCharacterModL)
open LocalLiftingRing.B (Mx EntrywiseNormLe)
noncomputable section
namespace TotallyRealModularity.H.qc.UnramifiedCharacterExistence₂
open HyperplanePencil CocycleCupProduct CocycleLattice CocycleHyperplaneCover CocycleLiftClasses
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}
def uu (p : OE E) (s : Ol l) : Ql l := 1 + (p : Ql l) * (s : Ql l)
structure UnramifiedCharacterFamily₂ (F : Fld) (P : Ideal Zb) (p : OE E) (q : ℝ) (X : Ol l → G → Ql l) : Prop where
  q0 : 0 < q
  q1 : q < 1
  hq : ‖(p : Ql l)‖ = q
  xm : ∀ s, ∀ a ∈ loc F P, ∀ b ∈ loc F P, X s (a * b) = X s a * X s b
  xi : ∀ s, ∀ σ ∈ Ine P ⊓ Gal F, X s σ = 1
  ap : ∀ ε > 0, ∃ (d : G → ℕ) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g ∈ loc F P, ∀ s, ‖X s g - uu p s ^ d g‖ ≤ ε) ∧
    ∀ g ∈ loc F P, g ∈ Gal N → d g = 0
variable {F : Fld} {P : Ideal Zb} {p : OE E} {q : ℝ} {X : Ol l → G → Ql l}
lemma us (x : UnramifiedCharacterFamily₂ F P p q X) (s : Ol l) : ‖(p : Ql l) * (s : Ql l)‖ ≤ q := by
  rw [norm_mul, x.hq]; exact mul_le_of_le_one_right x.q0.le (r.nle s)
lemma us1 (x : UnramifiedCharacterFamily₂ F P p q X) (s : Ol l) : ‖(p : Ql l) * (s : Ql l)‖ ≤ 1 := (us x s).trans x.q1.le
lemma hXs (x : UnramifiedCharacterFamily₂ F P p q X) {T : G → ℕ} (h1 : ∀ g ∈ loc F P, ∀ s, ‖X s g - uu p s ^ T g‖ ≤ q ^ 2) (s : Ol l) {g : G} (hg : g ∈ loc F P) :
    ‖X s g - 1 - T g * ((p : Ql l) * (s : Ql l))‖ ≤ q ^ 2 := by
  have e : X s g - 1 - T g * ((p : Ql l) * (s : Ql l)) = (X s g - uu p s ^ T g) + (uu p s ^ T g - 1 - T g * ((p : Ql l) * (s : Ql l))) := by ring
  rw [e]
  exact nS (h1 g hg s) ((pw (us1 x s) _).1.trans (pow_le_pow_left₀ (norm_nonneg _) (us x s) 2))
lemma add_ex (x : UnramifiedCharacterFamily₂ F P p q X) {φ : G} (hφ : φ ∈ loc F P) (xφ : X 1 φ = uu p 1) {T : G → ℕ} {N : Fld} (fN : FiniteDimensional ℚ N)
    (h1 : ∀ g ∈ loc F P, ∀ s, ‖X s g - uu p s ^ T g‖ ≤ q ^ 2) (h2 : ∀ g ∈ loc F P, g ∈ Gal N → T g = 0) :
    IsAdditiveCharacterModL (loc F P) (fun g => (T g : ZMod l)) ∧ (∀ g ∈ Ine P ⊓ Gal F, (T g : ZMod l) = 0) ∧ ∃ g ∈ loc F P, (T g : ZMod l) ≠ 0 := by
  have hX1 : ∀ g ∈ loc F P, ‖X 1 g - 1 - T g * (p : Ql l)‖ ≤ q ^ 2 := fun g hg => by simpa using hXs x h1 1 hg
  have add : ∀ g ∈ loc F P, ∀ h ∈ loc F P, (T (g * h) : ZMod l) = T g + T h := fun g hg h hh =>
    natCast_mul_eq_add_of_multiplicative x.q0 x.q1 x.hq hX1 (x.xm 1) hg hh
  have i0 : ∀ g ∈ Ine P ⊓ Gal F, (T g : ZMod l) = 0 := fun g hg => by
    have := hX1 g ⟨Ine_le_Dec P hg.1, hg.2⟩
    rw [x.xi 1 g hg, sub_self, zero_sub, norm_neg] at this
    simpa using hz (l := l) (e := (T g : ℤ)) x.q0 x.q1 x.hq (by simpa using this)
  have φ1 : (T φ : ZMod l) = 1 := by
    have := hX1 φ hφ
    rw [xφ] at this
    have e := hz (l := l) (e := 1 - (T φ : ℤ)) x.q0 x.q1 x.hq (by
      convert this using 2
      simp only [uu]; push_cast; ring)
    push_cast at e
    linear_combination -e
  refine ⟨⟨add, N, fN, fun g hg h hh => ?_⟩, i0, ⟨φ, hφ, by simp [φ1]⟩⟩
  dsimp only
  rw [add g hg h hh.1, h2 h hh.1 hh.2]; simp
lemma uE (s : OE E) : uu p (sO s) ∈ E := add_mem (one_mem _) (mul_mem p.2.1 s.2.1)
lemma unit_X (fd : FiniteDimensional ℚ_[l] E) (x : UnramifiedCharacterFamily₂ F P p q X) (s : OE E) {g : G} (hg : g ∈ loc F P) :
    ∃ v : (OE E)ˣ, ((v : OE E) : Ql l) = X (sO s) g := by
  have n1 : ‖X (sO s) g - 1‖ ≤ q := by
    obtain ⟨d, M, -, m1, -⟩ := x.ap q x.q0
    have e : X (sO s) g - 1 = (X (sO s) g - uu p (sO s) ^ d g) + (uu p (sO s) ^ d g - 1) := by ring
    rw [e]
    exact nS (m1 g hg _) (pw1 (us1 x _) (us x _) _)
  have mE : X (sO s) g ∈ E := (cl_E fd).closure_subset_iff.2 subset_rfl (Metric.mem_closure_iff.2 fun ε he => by
    obtain ⟨d, M, -, m1, -⟩ := x.ap (ε / 2) (by positivity)
    refine ⟨uu p (sO s) ^ d g, pow_mem (uE s) (d g), ?_⟩
    rw [dist_eq_norm]
    exact (m1 g hg _).trans_lt (by linarith))
  have nl : ‖X (sO s) g‖ ≤ 1 := by
    have e : X (sO s) g = (X (sO s) g - 1) + 1 := by ring
    rw [e]; exact nS (n1.trans x.q1.le) (by simp)
  have un : IsUnit (⟨X (sO s) g, mem_coefficientRing_iff.2 ⟨mE, nl⟩⟩ : OE E) := unit_iff.2 fun c => by
    have e : (1 : Ql l) = X (sO s) g - (X (sO s) g - 1) := by ring
    have := norm_sub_le_of_norm_le₃ (c := max ‖X (sO s) g‖ q) (le_max_left _ _) (n1.trans (le_max_right _ _))
    rw [← e, norm_one] at this
    exact absurd (this.trans_lt (max_lt c x.q1)) (lt_irrefl _)
  exact ⟨un.unit, rfl⟩
lemma exists_unramified_character_congr (fd : FiniteDimensional ℚ_[l] E) (x : UnramifiedCharacterFamily₂ F P p q X) (pl : ‖(l : Ql l)‖ ≤ q ^ 2) {T : G → ℕ}
    (h1 : ∀ g ∈ loc F P, ∀ s, ‖X s g - uu p s ^ T g‖ ≤ q ^ 2) (s : OE E) :
    ∃ χ : G → (OE E)ˣ, IsHom (loc F P) χ ∧ χ 1 = 1 ∧ ContinuousOn (fun g => ((χ g : OE E) : Ql l)) (loc F P) ∧
      (∀ g ∈ Ine P ⊓ Gal F, χ g = 1) ∧ ∀ g ∈ loc F P, p * p ∣ (χ g : OE E) - 1 - p * s * (((T g : ZMod l)).val : OE E) := by
  have D1 := (loc F P).one_mem
  have Ii : (1 : G) ∈ Ine P ⊓ Gal F := one_mem _
  have ex : ∀ g, ∃ v : (OE E)ˣ, g ∈ loc F P → ((v : OE E) : Ql l) = X (sO s) g := fun g => by
    by_cases hg : g ∈ loc F P
    · obtain ⟨v, e⟩ := unit_X fd x s hg
      exact ⟨v, fun _ => e⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose χ hχ using ex
  have hs : ∀ g ∈ loc F P, ‖X (sO s) g‖ ≤ 1 := fun g hg => hχ g hg ▸ nle _
  refine ⟨χ, fun a ha b hb => Units.ext (Subtype.ext ?_), Units.ext (Subtype.ext ?_), ?_, fun g hg => Units.ext (Subtype.ext ?_), fun g hg => ?_⟩
  · simp only [Units.val_mul, Subring.coe_mul]
    rw [hχ _ (mul_mem ha hb), hχ a ha, hχ b hb, x.xm _ a ha b hb]
  · rw [hχ 1 D1, x.xi _ 1 Ii]; rfl
  · refine r.cont_of fun g hg n => r.nr_iff.2 ?_
    obtain ⟨d, M, fM, m1, m2⟩ := x.ap (‖(l : Ql l)‖ ^ n) (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 hl.out.ne_zero)) n)
    refine ⟨M, fM, fun h hh => ?_⟩
    rw [hχ _ (mul_mem hg hh.1), hχ g hg, x.xm _ g hg h hh.1]
    have := m1 h hh.1 (sO s)
    rw [m2 h hh.1 hh.2, pow_zero] at this
    have e : X (sO s) g * X (sO s) h - X (sO s) g = X (sO s) g * (X (sO s) h - 1) := by ring
    rw [e]; exact nM (hs g hg) this
  · rw [hχ g ⟨Ine_le_Dec P hg.1, hg.2⟩, x.xi _ g hg]; rfl
  · have p0 : (p : Ql l) ≠ 0 := norm_pos_iff.1 (x.hq ▸ x.q0)
    refine dvd_of_norm (by simpa using p0) ?_
    have e := hXs x h1 (sO s) hg
    have e2 : ((T g : ℕ) : Ql l) - (((T g : ZMod l).val : ℕ) : Ql l) = l * ((T g / l : ℕ) : Ql l) := by
      rw [ZMod.val_natCast]
      have := congrArg (fun n : ℕ => (n : Ql l)) (Nat.div_add_mod (T g) l)
      simp only [Nat.cast_add, Nat.cast_mul] at this
      linear_combination -this
    have e3 : ‖(l : Ql l) * ((T g / l : ℕ) : Ql l) * ((p : Ql l) * (s : Ql l))‖ ≤ q ^ 2 := by
      rw [mul_comm (l : Ql l), mul_assoc]
      exact nM (nN _) (by rw [mul_comm]; exact nM (us1 x (sO s)) pl)
    have e4 : (((χ g : OE E) - 1 - p * s * (((T g : ZMod l)).val : OE E) : OE E) : Ql l) =
        (X (sO s) g - 1 - T g * ((p : Ql l) * (s : Ql l))) + l * ((T g / l : ℕ) : Ql l) * ((p : Ql l) * (s : Ql l)) := by
      rw [← e2]
      push_cast
      rw [hχ g hg]; ring
    rw [e4, Subring.coe_mul, norm_mul, x.hq, ← sq]
    exact nS e e3
theorem unr_ex (fd : FiniteDimensional ℚ_[l] E) (t : At l F P) (p : OE E) (p0 : (p : Ql l) ≠ 0)
    (p1 : ‖(p : Ql l)‖ < 1) (pl : ‖(l : Ql l)‖ ≤ ‖(p : Ql l)‖ ^ 2) :
    ∃ ηu : G → ZMod l, IsAdditiveCharacterModL (loc F P) ηu ∧ (∀ g ∈ Ine P ⊓ Gal F, ηu g = 0) ∧ (∃ g ∈ loc F P, ηu g ≠ 0) ∧
      ∀ s : OE E, ∃ χ : G → (OE E)ˣ, IsHom (loc F P) χ ∧ χ 1 = 1 ∧ ContinuousOn (fun g => ((χ g : OE E) : Ql l)) (loc F P) ∧
        (∀ g ∈ Ine P ⊓ Gal F, χ g = 1) ∧ ∀ g ∈ loc F P, p * p ∣ (χ g : OE E) - 1 - p * s * ((ηu g).val : OE E) := by
  obtain ⟨fF, hP, lP⟩ := t
  have hF : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := fF }
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hφD := LocalLiftingRing.B.frob_loc fF hP hφ
  have q0 : 0 < ‖(p : Ql l)‖ := norm_pos_iff.2 p0
  have cl : ‖(l : Ql l)‖ ≤ ‖(p : Ql l)‖ := pl.trans (by nlinarith)
  have u0 : ∀ s : Ol l, ‖(p : Ql l) * (s : Ql l)‖ ≤ ‖(p : Ql l)‖ := fun s => by
    rw [norm_mul]; exact mul_le_of_le_one_right q0.le (r.nle s)
  obtain ⟨X, xm, xφ, xi, ap⟩ := raw fF hP hφ (uu p) (fun s => nS (by simp) ((u0 s).trans p1.le)) cl p1
    (fun s => by simpa [uu] using u0 s)
  have x : UnramifiedCharacterFamily₂ F P p _ X := ⟨q0, p1, rfl, xm, xi, ap⟩
  obtain ⟨T, N, fN, h1, h2⟩ := ap (‖(p : Ql l)‖ ^ 2) (by positivity)
  obtain ⟨a, b, c⟩ := add_ex x hφD (xφ 1) fN h1 h2
  exact ⟨fun g => (T g : ZMod l), a, b, c, exists_unramified_character_congr fd x pl h1⟩
end TotallyRealModularity.H.qc.UnramifiedCharacterExistence₂
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module Filter
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle IsAdditiveCharacterModL)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleLiftCharacters
open HyperplanePencil CocycleCupProduct CocycleLattice CocycleHyperplaneCover CocycleLiftClasses UnramifiedCharacterExistence₂
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

lemma pw0 {R : Type} [CommRing R] (p : R) (n : ℕ) : ∃ r, (1 + p) ^ n = 1 + n * p + p ^ 2 * r := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, e⟩ := ih
    exact ⟨r * (1 + p) + n, by rw [pow_succ, e]; push_cast; ring⟩
section pi
variable {z : OE E} (hz : z ^ l = 1) (h1 : z ≠ 1)
include hz
lemma norm_sub_one_lt_one : ‖((z - 1 : OE E) : Ql l)‖ < 1 := by
  refine residue_eq_zero_iff_norm_lt_one₃.1 ?_
  have : (rs E z - 1) ^ l = 0 := by rw [sub_pow_char, ← map_pow, hz, map_one, one_pow, sub_self]
  rw [map_sub, map_one]
  exact pow_eq_zero_iff hl.out.ne_zero |>.1 this
include h1
lemma p_sq (l2 : l ≠ 2) : (z - 1) * (z - 1) ∣ (l : OE E) := by
  obtain ⟨p, hp⟩ : ∃ p, p = z - 1 := ⟨_, rfl⟩
  have hzp : z = 1 + p := by rw [hp]; ring
  rw [← hp]
  have p0 : p ≠ 0 := fun e => h1 (by rw [hzp, e, add_zero])
  have s0 : ∑ i ∈ Finset.range l, z ^ i = 0 := by
    have := geom_sum_mul z l
    rw [hz, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  choose r hr using fun i => pw0 p i
  obtain ⟨h, hh⟩ : ∃ h, l = 2 * h + 1 := by
    rcases hl.out.eq_two_or_odd' with e | e
    · exact absurd e l2
    · exact e
  have sum : ((∑ i ∈ Finset.range l, i : ℕ) : OE E) = l * h := by
    have := Finset.sum_range_id_mul_two l
    have e : ∑ i ∈ Finset.range l, i = l * h := by
      rw [hh] at this ⊢
      simp only [Nat.add_sub_cancel] at this
      nlinarith [this]
    rw [e]; push_cast; ring
  have t : (l : OE E) * (1 + h * p) = -(p ^ 2 * ∑ i ∈ Finset.range l, r i) := by
    have e : ∑ i ∈ Finset.range l, z ^ i = l + ((∑ i ∈ Finset.range l, i : ℕ) : OE E) * p + p ^ 2 * ∑ i ∈ Finset.range l, r i := by
      calc ∑ i ∈ Finset.range l, z ^ i = ∑ i ∈ Finset.range l, (1 + (i : OE E) * p + p ^ 2 * r i) :=
            Finset.sum_congr rfl fun i _ => by rw [hzp]; exact hr i
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            simp
    rw [s0, sum] at e
    linear_combination -e
  have un : IsUnit (1 + h * p : OE E) := by
    refine unit_iff.2 fun c => ?_
    have pn : ‖(p : Ql l)‖ < 1 := hp ▸ norm_sub_one_lt_one hz
    have hn : ‖((h * p : OE E) : Ql l)‖ < 1 := by
      push_cast
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (nN h)) pn
    have := norm_add_lt_of_lt_of_lt₂ c (show ‖-((h * p : OE E) : Ql l)‖ < 1 by rwa [norm_neg])
    simp at this
  obtain ⟨u, hu⟩ := un
  refine ⟨-(∑ i ∈ Finset.range l, r i) * (u⁻¹ : (OE E)ˣ), ?_⟩
  have := congrArg (· * ((u⁻¹ : (OE E)ˣ) : OE E)) t
  simp only [← hu, mul_assoc, Units.mul_inv, mul_one] at this
  rw [this]; ring
end pi
section zc
variable {D : Subgroup G} {z : (OE E)ˣ}
def zc (z : (OE E)ˣ) (a : G → ZMod l) (g : G) : (OE E)ˣ := z ^ (a g).val
lemma pow_val_add_of_pow_eq_one₆ (hz : z ^ l = 1) (x y : ZMod l) : z ^ (x + y).val = z ^ x.val * z ^ y.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add]
lemma Fz_zc_of_isAdditiveCharacterModL (hz : z ^ l = 1) {a : G → ZMod l} (h : IsAdditiveCharacterModL D a) : IsOpenKernelHom D (zc z a) := by
  obtain ⟨ad, N, fN, hN⟩ := h
  have a1 : a 1 = 0 := by
    have := ad 1 D.one_mem 1 D.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  refine ⟨fun g hg h hh => ?_, N, fN, fun g hg => ?_⟩
  · simp only [zc]; rw [ad g hg h hh, pow_val_add_of_pow_eq_one₆ hz]
  · have := hN 1 D.one_mem g hg
    rw [one_mul, a1] at this
    simp [zc, this]
lemma add_c {a : G → ZMod l} (h : IsAdditiveCharacterModL D a) (c : ZMod l) : IsAdditiveCharacterModL D fun g => c * a g := by
  obtain ⟨ad, N, fN, hN⟩ := h
  exact ⟨fun g hg h hh => by dsimp only; rw [ad g hg h hh, mul_add], N, fN, fun g hg h hh => by dsimp only; rw [hN g hg h hh]⟩
lemma fz_cont' {μ : G → (OE E)ˣ} (h : IsOpenKernelHom D μ) : ContinuousOn (fun g => ((μ g : OE E) : Ql l)) D :=
  r.cont_of fun g hg n => (r.fz_nr h).mono fun x hx e => by rw [h.1 g hg x hx, e]; simp
end zc
structure Chr (F : Fld) (P : Ideal Zb) (p : OE E) (ψ τ : G → (OE E)ˣ) (η : G → OE E) : Prop where
  hom : IsHom (loc F P) ψ
  one : ψ 1 = 1
  cont : ContinuousOn (fun g => ((ψ g : OE E) : Ql l)) (loc F P)
  fin : ∀ g ∈ Ine P ⊓ Gal F, ψ g ^ l = 1
  res : ∀ g ∈ loc F P, p * p ∣ (ψ g : OE E) - 1 - p * η g
  fz : IsOpenKernelHom (loc F P) τ
  sq : ∀ g ∈ Ine P ⊓ Gal F, τ g * τ g = ψ g
  rt : ∀ g ∈ loc F P, rs E (τ g : OE E) = 1
variable {F : Fld} {P : Ideal Zb}
lemma characterDeformation_of_unramified {p : OE E} {χ : G → (OE E)ˣ} {η : G → OE E} (a : IsHom (loc F P) χ) (b : χ 1 = 1)
    (c : ContinuousOn (fun g => ((χ g : OE E) : Ql l)) (loc F P)) (d : ∀ g ∈ Ine P ⊓ Gal F, χ g = 1)
    (e : ∀ g ∈ loc F P, p * p ∣ (χ g : OE E) - 1 - p * 1 * η g) : Chr F P p χ 1 η :=
  ⟨a, b, c, fun g hg => by rw [d g hg, one_pow], fun g hg => by simpa using e g hg, ⟨fun _ _ _ _ => (mul_one _).symm, ⊥, inferInstance, fun _ _ => rfl⟩,
    fun g hg => by rw [d g hg]; simp, fun _ _ => by simp⟩
lemma characterDeformation_mul_rootOfUnity {z : (OE E)ˣ} (hz : z ^ l = 1) (l2 : l ≠ 2) {a : G → ZMod l} (ha : IsAdditiveCharacterModL (loc F P) a) {χ : G → (OE E)ˣ} {p s : OE E} {w : G → ℕ}
    (hp : p = z - 1) (h1 : IsHom (loc F P) χ) (h2 : χ 1 = 1) (h3 : ContinuousOn (fun g => ((χ g : OE E) : Ql l)) (loc F P))
    (h4 : ∀ g ∈ Ine P ⊓ Gal F, χ g = 1) (h5 : ∀ g ∈ loc F P, p * p ∣ (χ g : OE E) - 1 - p * s * (w g : OE E)) :
    Chr F P p (fun g => zc z a g * χ g) (zc z fun g => ((l + 1) / 2 : ℕ) * a g) (fun g => ((a g).val : OE E) + s * (w g : OE E)) := by
  have f := Fz_zc_of_isAdditiveCharacterModL hz ha
  obtain ⟨N, -, hN⟩ := f.2
  have z1 : zc z a 1 = 1 := by
    obtain ⟨N, -, hN⟩ := f.2
    exact hN 1 (one_mem _)
  have hz' : (z : OE E) ^ l = 1 := by rw [← Units.val_pow_eq_pow_val, hz]; rfl
  have zp : (z : OE E) = 1 + p := by rw [hp]; ring
  have rz : rs E (z : OE E) = 1 := by
    have := residue_eq_zero_iff_norm_lt_one₃.2 (norm_sub_one_lt_one hz')
    rwa [map_sub, map_one, sub_eq_zero] at this
  have zl : ∀ g, zc z a g ^ l = 1 := fun g => by rw [zc, ← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have two : (((l + 1) / 2 : ℕ) : ZMod l) + ((l + 1) / 2 : ℕ) = 1 := by
    obtain ⟨h, hh⟩ : ∃ h, l = 2 * h + 1 := by
      rcases hl.out.eq_two_or_odd' with e | e
      · exact absurd e l2
      · exact e
    have e : (l + 1) / 2 = h + 1 := by omega
    have c : ((2 * h + 1 : ℕ) : ZMod l) = 0 := by rw [← hh]; exact ZMod.natCast_self l
    rw [e]
    push_cast at c ⊢
    linear_combination c
  refine ⟨fun g hg h hh => ?_, ?_, ?_, fun g hg => ?_, fun g hg => ?_, Fz_zc_of_isAdditiveCharacterModL hz (add_c ha _), fun g hg => ?_, fun g hg => ?_⟩
  · rw [f.1 g hg h hh, h1 g hg h hh, mul_mul_mul_comm]
  · simp only [z1, h2, mul_one]
  · exact ((fz_cont' f).mul h3).congr fun g _ => by simp
  · simp only [h4 g hg, mul_one, zl]
  · obtain ⟨y, hy⟩ := h5 g hg
    obtain ⟨x, hx⟩ := pw0 p (a g).val
    refine ⟨x * χ g + y + (a g).val * s * w g + p * (a g).val * y, ?_⟩
    have e : ((zc z a g * χ g : (OE E)ˣ) : OE E) = (1 + p) ^ (a g).val * χ g := by
      rw [Units.val_mul, zc, Units.val_pow_eq_pow_val, zp]
    rw [e, hx]
    linear_combination (1 + p * (a g).val) * hy
  · rw [h4 g hg, mul_one]
    simp only [zc]
    rw [← pow_val_add_of_pow_eq_one₆ hz, ← add_mul, two, one_mul]
  · simp only [zc, Units.val_pow_eq_pow_val, map_pow, rz, one_pow]
end TotallyRealModularity.H.qc.CocycleLiftCharacters
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module Filter
open PolarisedDeformation (integralCyclotomicChar eta)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle IsAdditiveCharacterModL BlochKatoExponential KummerLocalCohomologyValuation)
open EllipticTateModule (IsOpenKernelHom ez zO)
noncomputable section
namespace TotallyRealModularity.H.qc.PotCrystallineCocycleLift
open HyperplanePencil CocycleCupProduct CocycleLattice CocycleHyperplaneCover CocycleLiftClasses UnramifiedCharacterExistence₂ CocycleLiftCharacters
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb}

lemma eps_pow (g : G) (n : ℕ) : eps l (g ^ n) = eps l g ^ n := by
  induction n with
  | zero => simpa using LocalLiftingRing.B.eps_one
  | succ n ih => rw [pow_succ, LocalLiftingRing.B.eps_mul, ih, pow_succ]
lemma eps_ne (t : At l F P) {ψ : G → (OE E)ˣ} (hψ : IsHom (loc F P) ψ) (fin : ∀ g ∈ Ine P ⊓ Gal F, ψ g ^ l = 1) :
    ∃ g ∈ loc F P, eps l g * ((ψ g : OE E) : Ql l) ≠ 1 := by
  obtain ⟨fF, hP, lP⟩ := t
  have hu : IsUnit (1 + (l : ℤ_[l])) := by
    have := (isUnit_or_isUnit_one_sub_self (-(l : ℤ_[l]))).resolve_left (fun h => PadicInt.p_nonunit (p := l) ((IsUnit.neg_iff _).1 h))
    simpa using this
  obtain ⟨g, hg, e⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP hu.unit
  have : Finite (G ⧸ Gal F) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal F)
  have : (Gal F).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, n0, -, hn⟩ := (Gal F).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  have mI : g ^ n ∈ Ine P ⊓ Gal F := ⟨pow_mem hg n, hn⟩
  refine ⟨g ^ n, ⟨Ine_le_Dec P mI.1, hn⟩, fun c => ?_⟩
  have e1 : eps l g = 1 + (l : Ql l) := by
    change algebraMap ℚ_[l] (Ql l) (((ez l g : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) = _
    rw [e]; simp
  have e2 : eps l g ^ (n * l) = 1 := by
    have := congrArg (· ^ l) c
    simp only [mul_pow, one_pow] at this
    have f := congrArg (fun u : (OE E)ˣ => ((u : OE E) : Ql l)) (fin _ mI)
    simp only [Units.val_pow_eq_pow_val, Subring.coe_pow, Units.val_one, Subring.coe_one] at f
    rw [f, mul_one, eps_pow, ← pow_mul] at this
    exact this
  rw [e1] at e2
  have e3 : (((1 + l) ^ (n * l) : ℕ) : Ql l) = ((1 : ℕ) : Ql l) := by push_cast; exact e2
  have := Nat.cast_injective e3
  have c2 := Nat.one_lt_pow (Nat.mul_ne_zero n0.ne' hl.out.ne_zero) (by have := hl.out.pos; omega : 1 < 1 + l)
  omega
def IsPotCrystallineExtension (F : Fld) (P : Ideal Zb) (ψ : G → (OE E)ˣ) (u : G → OE E) : Prop :=
  ∀ σ : Rep 2 (Ol l), IsRep (loc F P) σ → (∀ g ∈ loc F P, (gen σ g).val =
    !![1, (u g : Ql l) * (eps l g * ((ψ g : OE E) : Ql l))⁻¹; 0, (eps l g * ((ψ g : OE E) : Ql l))⁻¹]) →
    PadicHodge.D.IsPotentiallyCrystalline₂ F P σ ∧ PadicHodge.D.dR 2 l F P σ (eta l 2)
structure CocycleLiftData₂ (F : Fld) (P : Ideal Zb) (ψ : G → (OE E)ˣ) (u : G → OE E) : Prop where
  isCocycle₃ : Coc (loc F P) (fun g => integralCyclotomicChar E g * ψ g) u
  cont : ContinuousOn (fun g => (u g : Ql l)) (loc F P)
  bk : IsPotCrystallineExtension F P ψ u
theorem lam_ex (BK : BlochKatoExponential) (t : At l F P) (fd : FiniteDimensional ℚ_[l] E) (La : LocalLiftingRing.Large E F P) {p ϖ : OE E} (p0 : p ≠ 0) (ϖ0 : ϖ ≠ 0)
    (h0 : rs E ϖ = 0) (h2 : p * ϖ ∣ (l : OE E)) (h3 : ϖ ∣ p) {ψ τ : G → (OE E)ˣ} {η : G → OE E} (c : Chr F P p ψ τ η) :
    ∃ W : Submodule (kE E) (G → kE E), W ≤ CyclotomicCocycleSubmodule (kE E) (loc F P) ∧
      (∃ b : Fin (PerfectRingCohomology.deg l F P + 1) → G → kE E, (∀ i, b i ∈ W) ∧ LinearIndependent (kE E) b) ∧
      (∀ w ∈ W, CupProductIsCoboundary (loc F P) (fun g => rs E (η g)) fun g => (w g : kl l)) ∧
      ∀ w ∈ W, ∃ u : G → OE E, CocycleLiftData₂ F P ψ u ∧ ∀ g, w g = rk E (u g) := by
  obtain ⟨C, hC, hi, hp⟩ := BK l F P E ψ t fd La c.hom c.cont ⟨l, hl.out.pos, c.fin⟩
  have e1 : ∀ g, (((integralCyclotomicChar E g * ψ g - 1 : OE E)) : Ql l) = eps l g * ((ψ g : OE E) : Ql l) - 1 := fun g => rfl
  let f : Fin (PerfectRingCohomology.deg l F P + 1) → G → OE E := Fin.cons (fun g => integralCyclotomicChar E g * ψ g - 1) C
  have fc : ∀ i, Coc (loc F P) (fun g => integralCyclotomicChar E g * ψ g) (f i) := fun i => by
    refine Fin.cases (fun g hg h hh => ?_) (fun j => (hC j).2) i
    simp only [f, Fin.cons_zero]
    rw [eps_mul, c.hom g hg h hh, Units.val_mul]; ring
  have ft : ∀ i, ContinuousOn (fun g => (f i g : Ql l)) (loc F P) := fun i => by
    refine Fin.cases ?_ (fun j => (hC j).1) i
    simp only [f, Fin.cons_zero, e1]
    exact ((GaloisComparison.eps_cont l).continuousOn.mul c.cont).sub continuousOn_const
  have ind : ∀ a : Fin (PerfectRingCohomology.deg l F P + 1) → E, (∀ g ∈ loc F P, ∑ i, (a i : Ql l) * (f i g : Ql l) = 0) → a = 0 := fun a h => by
    have s : ∀ g ∈ loc F P, ∑ i, (a (Fin.succ i) : Ql l) * (C i g : Ql l) = (eps l g * ((ψ g : OE E) : Ql l) - 1) * -(a 0 : Ql l) := fun g hg => by
      have := h g hg
      rw [Fin.sum_univ_succ] at this
      simp only [f, Fin.cons_zero, Fin.cons_succ, e1] at this
      linear_combination this
    have z := hi _ _ s
    obtain ⟨g, hg, ne⟩ := eps_ne t c.hom c.fin
    have a0 : (a 0 : Ql l) = 0 := by
      have := s g hg
      rw [Finset.sum_eq_zero (fun i _ => by rw [congrFun z i]; simp)] at this
      exact neg_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 ne))
    refine funext fun i => Subtype.ext ?_
    refine Fin.cases a0 (fun j => ?_) i
    exact congrFun z j
  obtain ⟨b, b1, b2⟩ := lam_rank fd (loc F P) f ind
  have r1 : ∀ g ∈ loc F P, rs E (ψ g : OE E) = 1 := fun g hg => by
    obtain ⟨y, hy⟩ := c.res g hg
    have p1 : rs E p = 0 := by obtain ⟨x, hx⟩ := h3; rw [hx, map_mul, h0, zero_mul]
    have := congrArg (rs E) hy
    simp only [map_sub, map_mul, p1, zero_mul, map_one, sub_zero] at this
    exact sub_eq_zero.1 this
  have lat : ∀ u ∈ CocycleLattice.Lat (loc F P) f, Coc (loc F P) (fun g => integralCyclotomicChar E g * ψ g) u ∧ ContinuousOn (fun g => (u g : Ql l)) (loc F P) :=
    fun u hu => ⟨Coc_of_mem_Lat fc hu, lat_cont ft hu⟩
  refine ⟨Lam (loc F P) f, ?_, ⟨b, b1, b2⟩, ?_, ?_⟩
  · rintro w ⟨u, hu, e⟩
    have := red_mem c.one r1 ϖ0 h0 (lat u hu).1 (lat u hu).2 hu.1
    rwa [show w = fun g => rk E (u g) from funext e]
  · rintro w ⟨u, hu, e⟩
    have : (fun g => (w g : kl l)) = fun g => rs E (u g) := funext fun g => by rw [e g]; rfl
    rw [this]
    refine cup_of p0 h0 h2 (lat u hu).1 (fun g hg => (mul_dvd_mul_left p h3).trans (c.res g hg)) ?_
    exact cont_dvd c.one (lat u hu).1 (lat u hu).2 (mul_ne_zero p0 ϖ0)
  · rintro w ⟨u, hu, e⟩
    refine ⟨u, ⟨(lat u hu).1, (lat u hu).2, fun σ r hσ => ?_⟩, e⟩
    obtain ⟨-, a, ha⟩ := hu
    refine hp (fun i => (a (Fin.succ i) : Ql l)) (a 0) σ r fun g hg => ?_
    rw [hσ g hg, ha g hg, Fin.sum_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ, e1]
    rw [add_comm, mul_comm ((a 0 : E) : Ql l)]
theorem core (BK : BlochKatoExponential) (KH : KummerLocalCohomologyValuation) (l2 : l ≠ 2) (t : At l F P) (fd : FiniteDimensional ℚ_[l] E) (La : LocalLiftingRing.Large E F P)
    {z : (OE E)ˣ} (hz : z ^ l = 1) (h1 : (z : OE E) ≠ 1) {x : G → kE E} (hx : x ∈ CyclotomicCocycleSubmodule (kE E) (loc F P)) :
    ∃ (ψ τ : G → (OE E)ˣ) (u : G → OE E) (p : OE E) (η : G → OE E), rs E p = 0 ∧ Chr F P p ψ τ η ∧ CocycleLiftData₂ F P ψ u ∧ ∀ g, x g = rk E (u g) := by
  have := finite_kE_of_finiteDimensional fd
  obtain ⟨v, cu, lin, con, val, dim, un, η₀, a₀, c₀, z0, v0, n0⟩ := KH l F P l2 t
  have h : IsCocycleValuation (loc F P) v := ⟨lin, con, val⟩
  obtain ⟨mf, hr⟩ := z_rank fd _ dim
  obtain ⟨p, hp⟩ : ∃ p, p = (z : OE E) - 1 := ⟨_, rfl⟩
  have hz' : (z : OE E) ^ l = 1 := by rw [← Units.val_pow_eq_pow_val, hz]; rfl
  have p0 : p ≠ 0 := by rw [hp]; exact sub_ne_zero.2 h1
  have p1 : ‖(p : Ql l)‖ < 1 := hp ▸ norm_sub_one_lt_one hz'
  have sq : p * p ∣ (l : OE E) := hp ▸ p_sq hz' h1 l2
  have pl : ‖(l : Ql l)‖ ≤ ‖(p : Ql l)‖ ^ 2 := by
    have := norm_of_dvd sq
    simpa [pow_two] using this
  obtain ⟨ηu, au, iu, nu, chs⟩ := unr_ex fd t p (fun e => p0 (Subtype.ext e)) p1 pl
  obtain ⟨ϖ, w0, w1, w2⟩ := unif fd
  have ϖ0 : ϖ ≠ 0 := fun e => w0 (by simp [e])
  have h3 := w2 p p1
  have h0 : rs E ϖ = 0 := residue_eq_zero_iff_norm_lt_one₃.2 w1
  have h2 : p * ϖ ∣ (l : OE E) := (mul_dvd_mul_left p h3).trans sq
  obtain ⟨χ₁, b1, b2, b3, b4, b5⟩ := chs 1
  obtain ⟨Wi, i1, i2, i3, i4⟩ := lam_ex BK t fd La p0 ϖ0 h0 h2 h3 (characterDeformation_of_unramified (η := fun g => ((ηu g).val : OE E)) b1 b2 b3 b4 b5)
  have ex : ∀ tt : kE E, ∃ W : Submodule (kE E) (G → kE E), W ≤ CyclotomicCocycleSubmodule (kE E) (loc F P) ∧
      (∃ b : Fin (PerfectRingCohomology.deg l F P + 1) → G → kE E, (∀ i, b i ∈ W) ∧ LinearIndependent (kE E) b) ∧
      (∀ w ∈ W, CupProductIsCoboundary (loc F P) (fun g => ((η₀ g).val : kl l) + (tt : kl l) * ((ηu g).val : kl l)) fun g => (w g : kl l)) ∧
      ∀ w ∈ W, ∃ (ψ τ : G → (OE E)ˣ) (u : G → OE E) (η : G → OE E), Chr F P p ψ τ η ∧ CocycleLiftData₂ F P ψ u ∧ ∀ g, w g = rk E (u g) := fun tt => by
    obtain ⟨s, rfl⟩ := rk_surj tt
    obtain ⟨χ, d1, d2, d3, d4, d5⟩ := chs s
    have c1 := characterDeformation_mul_rootOfUnity (w := fun g => (ηu g).val) hz l2 a₀ hp d1 d2 d3 d4 d5
    obtain ⟨W, j1, j2, j3, j4⟩ := lam_ex BK t fd La p0 ϖ0 h0 h2 h3 c1
    refine ⟨W, j1, j2, fun w hw => ?_, fun w hw => ?_⟩
    · have := j3 w hw
      simpa only [map_add, map_mul, map_natCast, rk_val] using this
    · obtain ⟨u, e1, e2⟩ := j4 w hw
      exact ⟨_, _, u, _, c1, e1, e2⟩
  choose W k1 k2 k3 k4 using ex
  rcases cover h hr cu (ηu := fun g => ((ηu g).val : kl l)) (η₀ := fun g => ((η₀ g).val : kl l)) (un ηu au iu nu) z0 v0 n0 Wi W i1 k1 i2 k2
      (fun w hw => by simpa only [map_natCast] using i3 w hw) k3 hx with m | ⟨tt, m⟩
  · obtain ⟨u, e1, e2⟩ := i4 x m
    exact ⟨_, _, u, p, _, residue_eq_zero_iff_norm_lt_one₃.2 p1, characterDeformation_of_unramified (η := fun g => ((ηu g).val : OE E)) b1 b2 b3 b4 b5, e1, e2⟩
  · obtain ⟨ψ, τ, u, η, e0, e1, e2⟩ := k4 tt x m
    exact ⟨ψ, τ, u, p, η, residue_eq_zero_iff_norm_lt_one₃.2 p1, e0, e1, e2⟩
end TotallyRealModularity.H.qc.PotCrystallineCocycleLift
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module Filter
open PolarisedDeformation (integralCyclotomicChar eta)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle IsAdditiveCharacterModL BlochKatoExponential KummerLocalCohomologyValuation)
open EllipticTateModule (IsOpenKernelHom ez zO)
open TotallyRealModularity.H.r (sg val_triangularRep val_generic_triangularRep eu eo)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleLiftRepresentation
open HyperplanePencil CocycleCupProduct CocycleLattice CocycleHyperplaneCover CocycleLiftClasses UnramifiedCharacterExistence₂ CocycleLiftCharacters PotCrystallineCocycleLift
variable {l : ℕ} [hl : Fact l.Prime] {F : Fld} {P : Ideal Zb}

lemma isRep_sg_of_isHom_of_continuousOn {D : Subgroup G} {μ ψ : G → (Ol l)ˣ} {c : G → Ol l} (hc : ∀ a ∈ D, ∀ b ∈ D, c (a * b) = c a + eo l a * ψ a * c b)
    (cc : ContinuousOn (fun g => (c g : Ql l)) D) (hμ : IsHom D μ) (cμ : ContinuousOn (fun g => ((μ g : Ol l) : Ql l)) D)
    (hψ : IsHom D ψ) (cψ : ContinuousOn (fun g => ((ψ g : Ol l) : Ql l)) D) : IsRep D (sg μ ψ c) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · have e : ((eu l (a * b) * ψ (a * b))⁻¹ : (Ol l)ˣ) = (eu l a * ψ a)⁻¹ * (eu l b * ψ b)⁻¹ := by
      rw [r.cyclotomicUnit_mul, hψ a ha b hb, ← _root_.mul_inv, mul_mul_mul_comm]
    have i : eo l a * ψ a * ((eu l a * ψ a)⁻¹ : (Ol l)ˣ) = 1 := (eu l a * ψ a).mul_inv
    rw [Units.val_mul, val_triangularRep, val_triangularRep, val_triangularRep, e, hμ a ha b hb, hc a ha b hb, Matrix.mul_fin_two, Units.val_mul,
      Units.val_mul]
    generalize (((eu l a * ψ a)⁻¹ : (Ol l)ˣ) : Ol l) = x at *
    generalize (((eu l b * ψ b)⁻¹ : (Ol l)ˣ) : Ol l) = y at *
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination ((μ a : Ol l) * μ b * c b * y) * i
    · ring
  · have i : ContinuousOn (fun g => (eps l g * (ψ g : Ol l))⁻¹) D :=
      ((GaloisComparison.eps_cont l).continuousOn.mul cψ).inv₀ fun g _ => mul_ne_zero (r.unit_coe_ne_zero (eu l g)) (r.unit_coe_ne_zero _)
    simp only [val_generic_triangularRep]
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    exacts [cμ, (cμ.mul cc).mul i, continuousOn_const, cμ.mul i]

theorem asm (l2 : l ≠ 2) (t : At l F P) {μ ψ : G → (Ol l)ˣ} {c : G → Ol l} (hc : ∀ a ∈ loc F P, ∀ b ∈ loc F P, c (a * b) = c a + eo l a * ψ a * c b)
    (cc : ContinuousOn (fun g => (c g : Ql l)) (loc F P)) (hμ : IsOpenKernelHom (loc F P) μ) (hψ : IsHom (loc F P) ψ)
    (cψ : ContinuousOn (fun g => ((ψ g : Ol l) : Ql l)) (loc F P))
    (bk : IsRep (loc F P) (sg 1 ψ c) → PadicHodge.D.IsPotentiallyCrystalline₂ F P (sg 1 ψ c) ∧ PadicHodge.D.dR 2 l F P (sg 1 ψ c) (eta l 2)) {w : G → (Ol l)ˣ}
    (hd : ∀ g ∈ Ine P ⊓ Gal F, (w g : Ol l) * μ g ^ 2 = ψ g) {ρb : Rep 2 (kl l)} (W : GL (Fin 2) (kl l))
    (hW : ∀ g ∈ loc F P, ρb g = W * red (sg μ ψ c) g * W⁻¹) : ∃ σ, Q.IsTeichmullerDetLocalLift w F P ρb σ := by
  obtain ⟨X, rfl⟩ := r.lift_GL W
  have r0 : IsRep (loc F P) (sg 1 ψ c) := isRep_sg_of_isHom_of_continuousOn hc cc (fun _ _ _ _ => by simp) (by simpa using continuousOn_const) hψ cψ
  have r1 := isRep_sg_of_isHom_of_continuousOn hc cc hμ.1 (r.fz_cont hμ) hψ cψ
  have r' := isRep_conjRep₂ r1 X
  obtain ⟨⟨k', le', fk, cr⟩, dr⟩ := bk r0
  obtain ⟨N, fN, hN⟩ := hμ.2
  have fF := t.1
  have f2 : FiniteDimensional ℚ (k' ⊔ N : Fld) := fd_sup fk fN
  have t' : At l k' P := ⟨fk, t.2⟩
  have t2 : At l (k' ⊔ N) P := ⟨f2, t.2⟩
  have le2 : F ≤ k' ⊔ N := le'.trans le_sup_left
  have l2F : loc (k' ⊔ N) P ≤ loc F P := loc_mono le2
  have l2k : loc (k' ⊔ N) P ≤ loc k' P := loc_mono le_sup_left
  have e1 : ∀ g ∈ loc (k' ⊔ N) P, sg μ ψ c g = sg 1 ψ c g := fun g hg => by
    have : μ g = 1 := hN g ⟨l2F hg, Gal_sup_le_right hg.2⟩
    simp only [sg, this, Pi.one_apply]
  have is : Iso (loc (k' ⊔ N) P) (gen (sg 1 ψ c)) (gen (cj X (sg μ ψ c))) :=
    ⟨Matrix.GeneralLinearGroup.map (algebraMap _ _) X, fun g hg => by simp [gen, cj, e1 g hg]⟩
  have L := PadicHodge.laws'
  have r2 := r'.mono l2F
  have c2 := (L.res 2 l k' (k' ⊔ N) P _ _ t' t2 l2k (r0.mono (loc_mono le')) r2 is).1 cr
  have d2 := (L.res 2 l F (k' ⊔ N) P _ _ t t2 l2F r0 r2 is).2 _ dr
  refine ⟨cj X (sg μ ψ c), ⟨r', fun g hg => ?_⟩, fun g hg => ?_, fun _ => ⟨⟨_, le2, f2, c2⟩,
    L.desc 2 l _ _ P _ _ t t2 le2 r' (fun _ _ _ _ _ => rfl) c2 d2⟩, fun n => (n t.2.2).elim⟩
  · rw [hW g hg]; simp [red, cj]
  · have hg' : g ∈ loc F P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    have : gen (cj X (sg μ ψ c)) g = Matrix.GeneralLinearGroup.map (algebraMap _ _) X * gen (sg μ ψ c) g *
      (Matrix.GeneralLinearGroup.map (algebraMap _ _) X)⁻¹ := by simp [gen, cj]
    rw [this, Units.val_mul, Units.val_mul, Matrix.det_units_conj, val_generic_triangularRep, Matrix.det_fin_two_of, ← hd g hg]
    have a1 : eps l g ≠ 0 := r.unit_coe_ne_zero (eu l g)
    have a2 := r.unit_coe_ne_zero (μ g)
    have a3 := r.unit_coe_ne_zero (w g)
    change eps l g * ((w g : Ol l) : Ql l) * _ = 1
    push_cast; field_simp; ring
end TotallyRealModularity.H.qc.CocycleLiftRepresentation
end
end
