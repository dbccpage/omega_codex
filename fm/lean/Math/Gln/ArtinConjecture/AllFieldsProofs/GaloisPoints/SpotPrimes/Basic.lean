import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.SpecialFibre
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel

noncomputable section
namespace ArtinAllFieldsProofs.SpotPrimesBasic
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.BaseChange₃ IsLocalRing Filter Topology

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem isDeep_smul {g : 𝔾 p} {w : Place p} (hg : g ∈ F.G) (h : w.IsDeep F.G) : (g • w).IsDeep F.G := by
  refine ⟨Place.isMoving_smul.2 h.1, fun x hx => ?_⟩
  have hx' : g⁻¹ * x * g ∈ w.D ⊓ F.G :=
    Subgroup.mem_inf.2 ⟨Place.mem_D_smul.1 hx.1, mul_mem (mul_mem (inv_mem hg) hx.2) hg⟩
  have := mem_epsKer.1 (h.2 hx')
  rw [mem_epsKer]
  simpa [mul_comm, mul_left_comm] using this

theorem deep_prime {w : Place p} (h : w.IsDeep F.G) : Deep (F.prime w) := by
  unfold Deep
  rw [← F.mover_smul]
  exact isDeep_smul (F.mover_mem w) h

theorem prime_place_eq (w : Place p) : (F.prime w).place.prime F.G = w.prime F.G :=
  Place.prime_eq_of_mem ⟨F.mover w, F.mover_mem w, F.mover_smul w⟩

theorem rich_of_fresh {𝒬 : Set (Place p)} (h : 𝒬 ∈ fresh F) :
    IsFrobeniusDense {w : F.Prime | w.place.prime F.G ⊆ 𝒬} := by
  intro S U t
  obtain ⟨q, hq, hP, g, hgU, e⟩ := exists_fresh S h t.isOpen t.meets
  have hm := F.mover_mem q.w
  have hw : (F.prime q.w).place ∉ S := by
    rw [← F.mover_smul, S.smul_mem_iff hm]; exact hq.notMem
  refine ⟨F.prime q.w, by simpa [prime_place_eq] using hP,
    ⟨fun a => hw (S.mem_primes.1 a), deep_prime hq.deep.deep, ?_⟩, ?_⟩
  · intro x hx
    rw [← F.mover_smul] at hx
    simpa [mul_assoc] using mul_mem (mul_mem hm (hq.one (Place.mem_D_smul.1 hx))) (inv_mem hm)
  · have h1 : (F.prime q.w).place.IsFrob F.G (F.mover q.w * q.φ * (F.mover q.w)⁻¹) := by
      simpa only [F.mover_smul] using hq.deep.isFrob.smul hm
    have h2 := h1.isFrob_iff.1 (isFrob_frob (F.prime q.w))
    let g' : F.G := ⟨F.mover q.w, hm⟩ * g * ⟨F.mover q.w, hm⟩⁻¹
    have h3 : g'⁻¹ * frob (F.prime q.w) ∈ inertiaOff F.G S.set :=
      ⟨_, hw, by simpa [g', e, mul_assoc] using h2.1⟩
    have h4 := t.level g' (t.conj g hgU ⟨F.mover q.w, hm⟩) _ h3
    rwa [mul_inv_cancel_left] at h4

theorem later_of_eventually (hS : S.IsDeep) {Φ : F.Lev → Prop} (h : ∀ᶠ T in big F, Φ T) :
    HoldsAtLargerLevel S fun T _ => T.IsDeep ∧ ∀ V, T ≤ V → V.IsDeep → Φ V := by
  intro 𝒬 h𝒬
  obtain ⟨T, le, hT, new, H⟩ := (rich_of_fresh h𝒬).exists_level hS h
  refine ⟨T, le, fun w a c => ?_, hT, H⟩
  have a' : F.prime w ∈ T.primes := by rw [T.mem_primes, ← F.mover_smul, T.smul_mem_iff (F.mover_mem w)]; exact a
  have c' : F.prime w ∉ S.primes := by rw [S.mem_primes, ← F.mover_smul, S.smul_mem_iff (F.mover_mem w)]; exact c
  have := new _ a' c'
  exact this (prime_place_eq w ▸ Place.mem_prime_self F.G w)

theorem full (h : Ok n b S) : S.Full := by
  refine ⟨⟨E.v, Place.mem_prime_self _ _, h.base.f1 _ E.v_mem⟩,
    ⟨complexConjugation p • E.v, ⟨Place.smul_mem_pPlaces.2 E.v_mem, ?_⟩,
      h.base.f1 _ (Place.smul_mem_pPlaces.2 E.v_mem)⟩, h.l1⟩
  rintro ⟨g, hg, e⟩
  refine E.complex 1 ?_
  have hD : (complexConjugation p)⁻¹ * g ∈ E.v.D := by rw [Place.mem_D, mul_smul, e, inv_smul_smul]
  simpa using mul_mem hg (inv_mem (E.split hD))

section
variable {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker) {v : F.Prime}
include h0

theorem δ_eq_χ (v i g) : z.pt.δ v i g = z.pt.χ i g := (GaloisCoincidences.specialFibreEquations_pt h0).δ v i g

theorem apart_of_indep (h : z.pt.Indep v) : z.pt.Apart v := by
  intro I I' _ H
  classical
  have key := h (fun i => (if i ∈ I then 1 else 0) - (if i ∈ I' then 1 else 0)) fun g hg eg => by
    have hne (i) : z.pt.δ v i g ≠ 0 := by rw [δ_eq_χ h0]; exact (GaloisCoincidences.specialFibreEquations_pt h0).ne i g
    have hp (s : Finset (Fin (n + 1))) :
        ∏ i, z.pt.δ v i g ^ (if i ∈ s then (1 : ℤ) else 0) = ∏ i ∈ s, z.pt.δ v i g := by
      simp [Finset.prod_ite_mem]
    simp only [zpow_sub₀ (hne _), Finset.prod_div_distrib, hp, H g hg eg]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => hne i)
  ext i
  have := congrFun key i
  by_cases a : i ∈ I <;> by_cases c : i ∈ I' <;> simp_all

theorem p_eq_zero : (p : z.k) = 0 := by
  simpa using h0 p_mem_I0

omit h0 in
theorem χ_sub_one_mem (i g) : (upt n b S).χ i g - 1 ∈ maximalIdeal (Y n b S) := by
  simpa [GPt.coord, Frame.o, GPt.χ] using (isLocPt_universalPoint n b S).mem (.y g i i)

omit h0 in
theorem prod_sub_one_mem (I : Finset (Fin (n + 1))) (g) :
    ∏ i ∈ I, (upt n b S).χ i g - 1 ∈ maximalIdeal (Y n b S) := by
  rw [← Ideal.Quotient.eq, map_prod, map_one]
  exact Finset.prod_eq_one fun i _ => by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]; exact χ_sub_one_mem i g

theorem eq_of_pow_eq {N : ℕ} (hN : N ≠ 0) {A B : Y n b S} (hA : A - 1 ∈ maximalIdeal _)
    (hB : B - 1 ∈ maximalIdeal _) (e : z.f A ^ N = z.f B ^ N) : z.f A = z.f B := by
  have hp : Nat.Prime p := Fact.out
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero hp).2 (p_eq_zero h0)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
  have e' : (z.f A ^ m - z.f B ^ m) ^ p ^ a = 0 := by
    rw [sub_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm m, e, sub_self]
  have e'' : z.f A ^ m - z.f B ^ m = 0 := pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 e'
  rw [← geom_sum₂_mul, mul_eq_zero, sub_eq_zero] at e''
  refine e''.resolve_left fun zero => ?_
  have u : IsUnit (∑ i ∈ Finset.range m, A ^ i * B ^ (m - 1 - i)) := by
    by_contra nu
    have hA' : Ideal.Quotient.mk (maximalIdeal (Y n b S)) A = 1 := (Ideal.Quotient.eq (y := 1)).2 hA
    have hB' : Ideal.Quotient.mk (maximalIdeal (Y n b S)) B = 1 := (Ideal.Quotient.eq (y := 1)).2 hB
    have hm0 : Ideal.Quotient.mk (maximalIdeal (Y n b S)) (m : Y n b S) = 0 := by
      have := Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal _).2 nu)
      simpa [hA', hB'] using this
    have hp0 : Ideal.Quotient.mk (maximalIdeal (Y n b S)) (p : Y n b S) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal _).2 (isLocPt_universalPoint n b S).p_mem)
    obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_nat_coprime.2
      (show Nat.Coprime (Int.natAbs (p : ℤ)) (Int.natAbs (m : ℤ)) by simpa using (hp.coprime_iff_not_dvd).2 hm)
    have := congrArg (fun r : ℤ => Ideal.Quotient.mk (maximalIdeal (Y n b S)) (r : Y n b S)) hxy
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, map_natCast] at this hm0 hp0
    simp [hm0, hp0] at this
  exact (u.map z.f).ne_zero (by simpa using zero)

omit h0 in
theorem isOpen_ne (I I' : Finset (Fin (n + 1))) :
    IsOpen {g : F.G | ∏ i ∈ I, z.pt.χ i g ≠ ∏ i ∈ I', z.pt.χ i g} := by
  refine isOpen_iff_mem_nhds.2 fun g hg => ?_
  let f : F.G → Y n b S := fun g => ∏ i ∈ I, (upt n b S).χ i g - ∏ i ∈ I', (upt n b S).χ i g
  have zf (g) : z.f (f g) = ∏ i ∈ I, z.pt.χ i g - ∏ i ∈ I', z.pt.χ i g := by
    simp [f, Point.pt]
  have hf : f g ∉ z.ker := by simpa [Point.mem_ker, zf, sub_eq_zero] using hg
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Ideal.Quotient.mk z.ker (f g) ∉ ((maximalIdeal (Y n b S)).map (Ideal.Quotient.mk z.ker)) ^ m := by
    by_contra H
    push Not at H
    have : Nontrivial (Y n b S ⧸ z.ker) := Ideal.Quotient.nontrivial_iff.2 (inferInstance : z.ker.IsPrime).ne_top
    have : IsLocalRing (Y n b S ⧸ z.ker) := .of_surjective' (Ideal.Quotient.mk z.ker) Ideal.Quotient.mk_surjective
    refine hf (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    have top : (maximalIdeal (Y n b S)).map (Ideal.Quotient.mk z.ker) ≠ ⊤ := fun e => by
      have := congrArg (Ideal.comap (Ideal.Quotient.mk z.ker)) e
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.comap_top, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.2 (le_maximalIdeal (inferInstance : z.ker.IsPrime).ne_top)] at this
      exact (maximalIdeal.isMaximal _).ne_top this
    exact (Ideal.mem_bot).1 (Ideal.iInf_pow_eq_bot_of_isLocalRing _ top ▸ Ideal.mem_iInf.2 H)
  have ev : ∀ i, ∀ᶠ g' in 𝓝 g, (upt n b S).χ i g' - (upt n b S).χ i g ∈ maximalIdeal (Y n b S) ^ m := fun i =>
    isCont_self_iff.1 ((isLocPt_universalPoint n b S).cont_y i i) m g
  filter_upwards [eventually_all.2 ev] with g' h' eq
  have hz : f g' ∈ z.ker := by simpa [Point.mem_ker, zf, sub_eq_zero] using eq
  refine hm ?_
  rw [← Ideal.map_pow]
  have hd : f g' - f g ∈ maximalIdeal (Y n b S) ^ m := by
    rw [← Ideal.Quotient.eq]
    simp [f, fun i => Ideal.Quotient.eq.2 (h' i)]
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk z.ker) ((Ideal.neg_mem_iff _).2 hd)
  simpa [Ideal.Quotient.eq_zero_iff_mem.2 hz] using this

theorem exists_spared (h : z.pt.Apart v) : ∃ 𝒬 ∈ fresh F, ∀ T : F.Lev, (∀ w ∈ T, w ∉ S → w ∈ 𝒬) → z.IsApartAtNewDeepPrimes T := by
  classical
  have Z := GaloisCoincidences.specialFibreEquations_pt h0
  refine ⟨{u | u.IsDeep F.G ∧ z.pt.Apart (F.prime u)}, GenerateSets.basic ?_, fun T hT w hw => ?_⟩
  swap
  · rw [Finset.mem_sdiff, T.mem_primes, S.mem_primes] at hw
    obtain ⟨d, a⟩ := hT _ hw.1 hw.2
    exact ⟨d, by simpa using a⟩
  let Γ : Subgroup F.G := F.ε.ker
  have hΓ : IsClosed (Γ : Set F.G) := by
    have : Continuous F.ε := (eps p).continuous.comp continuous_subtype_val
    exact isClosed_eq this continuous_const
  have : CompactSpace F.G := F.K.compactSpace
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓ.isCompact
  let Good (J : Finset (Fin (n + 1)) × Finset (Fin (n + 1))) : Set F.G :=
    if J.1.card = J.2.card ∧ J.1 ≠ J.2 then {g | ∏ i ∈ J.1, z.pt.χ i g ≠ ∏ i ∈ J.2, z.pt.χ i g} else Set.univ
  have hopen (J) : IsOpen (Good J) := by
    unfold Good; split_ifs
    exacts [isOpen_ne _ _, isOpen_univ]
  have hdense (J) : Dense ((↑) ⁻¹' Good J : Set Γ) := by
    unfold Good; split_ifs with hJ
    swap
    · simp
    refine dense_iff_inter_open.2 fun V hV ⟨g₀, hg₀⟩ => ?_
    by_contra H
    let A (I : Finset (Fin (n + 1))) : Γ →* z.k :=
      { toFun g := ∏ i ∈ I, z.pt.χ i g.1
        map_one' := by simp [Z.one]
        map_mul' g g' := by simp [Z.mul, Finset.prod_mul_distrib] }
    let r : Γ →* z.kˣ := (A J.1).toHomUnits / (A J.2).toHomUnits
    have hr (g : Γ) : r g = 1 ↔ A J.1 g = A J.2 g := by
      simp [r, div_eq_one, Units.ext_iff]
    have on : ∀ g ∈ V, r g = 1 := fun g hg => (hr g).2 (by_contra fun ne => H ⟨g, hg, ne⟩)
    have op : IsOpen (r.ker : Set Γ) := by
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
        ((hV.preimage (continuous_const_mul g₀)).mem_nhds (by simpa using hg₀)) fun x hx => ?_)
      simpa [on _ hg₀] using on _ hx
    have := r.ker.quotient_finite_of_isOpen op
    have fi : r.ker.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    refine hJ.2 (h _ _ hJ.1 fun g hg eg => ?_)
    simp only [Z.δ]
    have e := congrArg Units.val (MonoidHom.mem_ker.1 (r.ker.pow_index_mem (⟨g, eg⟩ : Γ)))
    have e2 : A J.1 ⟨g, eg⟩ ^ r.ker.index = A J.2 ⟨g, eg⟩ ^ r.ker.index := by
      rw [← map_pow, ← map_pow, ← hr]
      exact Units.ext e
    have := eq_of_pow_eq h0 fi (prod_sub_one_mem J.1 g) (prod_sub_one_mem J.2 g)
      (by simpa [A, Point.pt] using e2)
    simpa [Point.pt] using this
  let G₀ : Set F.G := ⋂ J, Good J
  have hG₀ : IsOpen G₀ := isOpen_iInter_of_finite hopen
  have dG₀ : Dense ((↑) ⁻¹' G₀ : Set Γ) := by
    have aux : ∀ s : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1))),
        Dense (⋂ J ∈ s, ((↑) ⁻¹' Good J : Set Γ)) := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert J s _ ih =>
        rw [Finset.set_biInter_insert]
        exact (hdense J).inter_of_isOpen_left ih ((hopen J).preimage continuous_subtype_val)
    simpa [G₀, Set.preimage_iInter] using aux Finset.univ
  have hGc : IsClosed ((↑) '' G₀ᶜ : Set (𝔾 p)) :=
    F.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hG₀.isClosed_compl
  refine ⟨((↑) '' G₀ᶜ)ᶜ, ∅, hGc.isOpen_compl, fun x ⟨xG, xε⟩ => ?_, by simp, fun w dw sw φ hφ fr g hg _ => ?_⟩
  · refine mem_closure_iff.2 fun W hW xW => ?_
    obtain ⟨y, yW, yG⟩ := dG₀.inter_open_nonempty ((fun y : Γ => ((y : F.G) : 𝔾 p)) ⁻¹' W)
      (hW.preimage (by fun_prop)) ⟨⟨⟨x, xG⟩, mem_epsKer.1 xε⟩, xW⟩
    refine ⟨_, yW, ?_, mem_epsKer.2 y.2⟩
    rintro ⟨y', hy', e⟩
    exact hy' (Subtype.ext e ▸ yG)
  · refine ⟨isDeep_smul hg dw, ?_⟩
    rw [F.prime_smul hg]
    intro I I' card H
    by_contra ne
    let c : F.G := ⟨φ, fr.mem⟩
    let m : F.G := ⟨F.mover w, F.mover_mem w⟩
    have hc : c ∈ G₀ := by_contra fun a => hφ ⟨c, a, rfl⟩
    have hgood := Set.mem_iInter.1 hc (I, I')
    simp only [Good, card, ne, ne_eq, not_false_iff, and_self, if_true, Set.mem_ofPred_eq] at hgood
    have hd : m * c * m⁻¹ ∈ Dec (F.prime w) := by
      rw [Dec, Subgroup.mem_subgroupOf, ← F.mover_smul]
      exact Place.conj_mem_D_smul.2 fr.mem_D
    have he : F.ε (m * c * m⁻¹) = 1 := by
      have : F.ε c = 1 := mem_epsKer.1 (dw.2 ⟨fr.mem_D, fr.mem⟩)
      simp [this]
    refine hgood ?_
    simpa [Z.δ, Z.mul, mul_right_comm _ (z.pt.χ _ c), Z.inv] using H _ hd he

theorem spots_prime (i l) : (z.characterRatioPrimes i l).IsPrime ∧ (p : S.Λ) ∈ z.characterRatioPrimes i l := by
  have : z.specialFibrePrime.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  refine ⟨Ideal.comap_isPrime _ _, ?_⟩
  show (p : S.Λ) ∈ Ideal.comap _ _
  rw [Ideal.mem_comap, map_natCast, Y0.p_eq]
  exact zero_mem _

end
end ArtinAllFieldsProofs.SpotPrimesBasic
