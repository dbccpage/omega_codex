import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Subgroup
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DistinctLeadingPrimes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
namespace ArtinSoluble.C.FreeAux
open Aux Aux.AuxiliaryPrimeExistence₃ DiscreteCohomology Dual Filter
variable {p : ℕ} [hp : Fact p.Prime] {K : LimitField p} {n : ℕ} {Q : Set (Place p)}

theorem coboundary (h2 : p ≠ 2) {h} (hh : h ∈ Z1 (mu K n) ⊤) (h0 : ∀ g : K.toSubgroup, eps p g = 1 → h g = 0)
    {d : K.toSubgroup} (dvd : (eps p d : ℤ_[p]) - 1 ∣ p ^ n) {a} (ha : h d = epsMod p n d * a - a) :
    ∃ m, ∀ g : K.toSubgroup, h g = epsMod p n g * m - m := by
  have one (m) (g : K.toSubgroup) : epsMod p m g = 1 ↔ (p : ℤ_[p]) ^ m ∣ eps p g - 1 := by
    rw [← toZModPow_eq_zero, map_sub, map_one, sub_eq_zero, epsMod_apply]
  have anti {k m} (hk : k ≤ m) {g : K.toSubgroup} (e : epsMod p m g = 1) : epsMod p k g = 1 :=
    (one _ _).2 ((pow_dvd_pow _ hk).trans ((one _ _).1 e))
  obtain ⟨e, he⟩ := ((isClosed_discrete {x | x ≠ 0}).preimage (locConst hh.1).continuous).isCompact.elim_directed_cover
    (fun m => {g : K.toSubgroup | epsMod p m g ≠ 1}) (fun m => locConst_epsMod m {1}ᶜ)
    (fun g hg => Set.mem_iUnion.2 (not_forall.1 fun e => hg (h0 g (Units.ext
      (PadicInt.ext_of_toZModPow.1 fun m => (e m).trans (map_one _).symm)))))
    (Monotone.directed_le fun k m hk g hg e => hg (anti hk e))
  obtain ⟨j, hj, val⟩ : ∃ j : ZMod (p ^ n) →+ ZMod (p ^ (n + e)), Function.Injective j ∧ ∀ m : ℤ, j m = m * p ^ e := by
    have k (m : ℤ) : zmultiplesHom _ ((p : ZMod (p ^ (n + e))) ^ e) m = 0 ↔ (m : ZMod (p ^ n)) = 0 := by
      rw [show zmultiplesHom _ ((p : ZMod (p ^ (n + e))) ^ e) m = ((m * p ^ e : ℤ) : ZMod (p ^ (n + e))) by simp,
        ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_pow, pow_add]
      exact mul_dvd_mul_iff_right (by simp [hp.out.ne_zero])
    exact ⟨ZMod.lift _ ⟨_, (k _).2 (by rw [Int.cast_natCast, ZMod.natCast_self])⟩,
      (ZMod.lift_injective _).2 fun m => (k m).1, by simp⟩
  have lin (g x) : j (epsMod p n g * x) = epsMod p (n + e) g * j x := by
    rw [epsMod_apply, epsMod_apply, ← pmul_zmod, ← pmul_zmod, map_pmul (.zmod _) (.zmod _)]
  obtain ⟨m, hm⟩ : ∃ m, ∀ g : K.toSubgroup, j (h g) = epsMod p (n + e) g * m - m :=
    coboundary_of_vanish h2 ((epsMod p (n + e)).comp K.toSubgroup.subtype)
      (fun a b => by rw [mu_cocycle hh, map_add, lin]; rfl)
      fun g hg => (map_eq_zero_iff j hj).2 (by_contra fun hc => he hc (anti (Nat.le_add_left e n) hg))
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective m
  have z : ((p ^ n * m : ℤ) : ZMod (p ^ (n + e))) = 0 := by
    obtain ⟨c, hc⟩ := map_dvd (PadicInt.toZModPow (n + e)) dvd
    have h1 := hm d
    have h3 : p ^ n • j a = 0 := by rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
    rw [ha, map_sub, lin, epsMod_apply] at h1
    simp only [map_pow, map_natCast, map_sub, map_one, nsmul_eq_mul] at hc h3
    push_cast at h3 ⊢
    linear_combination (m - j a) * hc - c * h1 + h3
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_add, mul_dvd_mul_iff_left (by simp [hp.out.ne_zero])] at z
  obtain ⟨m, rfl⟩ := z
  exact ⟨m, fun g => hj (by rw [hm, map_sub, lin, val]; push_cast; ring)⟩

theorem extend (h2 : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hQ : IsPrimeSet K Q) (dj : Disjoint (pPlaces p) Q)
    (kills : Kills K (pPlaces p) Q 1) {v v₀ : Place p} (hv : v ∈ pPlaces p) (h₀ : v₀ ∈ pPlaces p \ v.prime K) :
    ∀ᶠ n in atTop, ∀ f : ↥(v.D ⊓ K) →ₜ* Multiplicative (ZMod (p ^ n)), ∃ F : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n)),
      (∀ (g : K.toSubgroup) (hg : ↑g ∈ v.D), F g = f ⟨g, hg, g.2⟩) ∧
      (∀ w ∈ pPlaces p \ v.prime K, v₀ ∉ w.prime K → ∀ g : K.toSubgroup, ↑g ∈ w.D → F g = 1) ∧
      ∀ w ∉ pPlaces p ∪ Q, ∀ g : K.toSubgroup, ↑g ∈ w.I → F g = 1 := by
  have hP := isLevel_pPlaces K.toSubgroup
  have hV := v.isPrimeSet_prime K.toSubgroup
  obtain ⟨k, u, hu⟩ := (hP.toIsPrimeSet.diff hV.stable).exists_reps
  have h1 : IsReps K (v.prime K) fun _ : Unit => v :=
    ⟨fun _ => Place.mem_prime_self _ _, fun w hw => ⟨(), hw⟩, fun _ _ _ _ _ => rfl⟩
  have reps := reps_sum h1 hu hV.stable Set.disjoint_sdiff_right
  rw [Set.union_diff_cancel (by rintro _ ⟨g, -, rfl⟩; simpa using hv)] at reps
  obtain ⟨j₀, hj⟩ := hu.surj _ h₀
  obtain ⟨d, hd, ne⟩ := exists_eps K (hu.mem j₀).1
  obtain ⟨N, hN⟩ := IsDiscreteValuationRing.associated_pow_irreducible (sub_ne_zero.2 (ne 1 one_ne_zero)) PadicInt.irreducible_p
  filter_upwards [eventually_ge_atTop N] with n hn f
  obtain ⟨F, hF, e⟩ := extend_mod (n := n) hK hP hQ dj reps (Sum.elim (fun _ => .univ) fun j => {_g | v₀ ∉ (u j).prime K})
    (Sum.rec (fun _ => f) fun _ => 1) fun h hh hB ho i => by
      have hl : h ∈ Z1 (mu K n) (u j₀).D := Z1_anti le_top hh.1
      obtain ⟨a, ha⟩ := mem_B1_of_pair AuxiliaryPrimeExistence₃.isDual.flip hl fun y hy => by
        rw [pair_flip AuxiliaryPrimeExistence₃.isPairing hy hl, neg_eq_zero]; exact ho (.inr j₀) y hy fun _ e => (e hj).elim
      obtain ⟨m, hm⟩ := coboundary h2 hh.1 (by simpa only [one_smul] using kills n h hh hB) (d := d)
        (by simpa only [pow_one] using hN.dvd.trans (pow_dvd_pow _ hn)) (a := a) (by rw [ha d hd, mu_apply])
      exact pair_eq_zero_right AuxiliaryPrimeExistence₃.isPairing (coc_mem_Z1_triv _) ⟨m, fun g _ => by rw [mu_apply]; exact hm g⟩
  let F' : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n)) := ⟨.mk' (fun g => .ofAdd (F g)) fun a b => hF.1.2 a b trivial trivial,
    ((locConst hF.1.1).comp Multiplicative.ofAdd).continuous⟩
  refine ⟨F', fun g hg => e (.inl ()) g hg trivial, fun w hw out g hg => ?_, hF.2⟩
  obtain ⟨j, hj⟩ := hu.surj w hw
  rw [Place.prime_eq_of_mem hj] at out
  obtain ⟨x, hx, rfl⟩ := hj
  lift x to K.toSubgroup using hx
  have : F' (x⁻¹ * g * x) = 1 := e (.inr j) (x⁻¹ * g * x) (Place.mem_D_smul.1 hg) out
  simpa using this

theorem eventually_char {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {a : G} (h : a ≠ 1) :
    ∀ᶠ n in atTop, ∃ χ : G →ₜ* Multiplicative (ZMod (p ^ n)), χ a ≠ 1 := by
  obtain ⟨⟨U, _⟩, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := a)) h.symm
  obtain ⟨N, hN⟩ := (IsFiniteZpModule.isPGroup U).exists_card_eq
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ U.toSubgroup) ℂ (a := a)
    fun e => hU ((QuotientGroup.eq_one_iff _).1 e) rfl
  filter_upwards [eventually_ge_atTop N] with n hn
  have e : rootsOfUnity (p ^ n) ℂ ≃* Multiplicative (ZMod (p ^ n)) :=
    mulEquivOfCyclicCardEq (by rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity]; simp)
  let χ := e.toMonoidHom.comp (ψ.codRestrict (rootsOfUnity (p ^ n) ℂ) fun x => orderOf_dvd_iff_pow_eq_one.1
    ((orderOf_map_dvd ψ x).trans ((orderOf_dvd_natCard x).trans (hN ▸ pow_dvd_pow p hn))))
  exact ⟨⟨χ.comp (QuotientGroup.mk' _), (continuous_of_discreteTopology (f := χ)).comp continuous_quot_mk⟩,
    fun k => hψ (congrArg Subtype.val (e.map_eq_one_iff.1 k))⟩

end ArtinSoluble.C.FreeAux

namespace ArtinSoluble.C.Zeta.Flip
open Z PadicHodge Mix
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {star : Bool} {ι : Type} [Fintype ι]

theorem IsFlip.exists_unmixed (h : IsFlip t star) : t.k ≤ B.E ∧ ∃ g, ∀ a ∈ t.k, a • B.inducedPlace g ∉ t.mixed := by
  obtain ⟨-, F, τ, -, ⟨c, hc, ind⟩, rfl⟩ := h
  suffices ∃ g, ∀ a ∈ F.k, a • B.inducedPlace g ∉ placesOf B.ι (F.type τ)ᶜ by
    cases star
    exacts [⟨F.le_E, this.imp fun g h a ha k => h a ha k.2⟩, ⟨F.le_E, this.imp fun g h a ha k => h a ha k.1⟩]
  obtain ⟨w, hw, ne⟩ := F.second
  have hv := F.v_mem
  simp only [Base.P, B.placesOf_eq, Set.image_singleton, Set.mem_singleton_iff] at hw hv ind ⊢
  obtain ⟨g, hg, rfl⟩ := hw
  have key {x y a} (hx : x ∈ B.E) (ha : a ∈ F.k) (e : B.inducedPlace y = a • B.inducedPlace x) : y ∈ B.E := by
    rw [← inv_inv a, ← B.inducedPlace_mul] at e
    obtain ⟨s, rfl⟩ := (B.inducedPlace_eq_iff _ _).1 e
    exact mul_mem (mul_mem hx (inv_mem (F.le_E ha))) (B.split _ (B.char_inducedPlace _) ((B.mem_D_inducedPlace _).2 ⟨s, rfl⟩))
  refine ⟨g, fun a ha ⟨x, n, e⟩ => ?_⟩
  have hx := key (hg.2 rfl) ha e
  refine n (.inl ⟨iff_of_true hx rfl, fun k => ne (a⁻¹ * ((τ⁻¹ * x)⁻¹ * c))
    (mul_mem (inv_mem ha) (mul_mem (inv_mem k) hc)) ?_⟩)
  rw [mul_smul, mul_smul, ind, ← B.inducedPlace_mul, mul_inv_cancel_left, e, inv_smul_smul]

theorem exists_ret {𝒜} (rich : Aux.Rich K 𝒜) (h : IsFlip t star) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) {g : ι → GQ} (mem : ∀ i, B.inducedPlace (g i) ∈ t.mixed)
    (inj : ∀ i j, B.inducedPlace (g j) ∈ primeOf (fixedGrp K) (B.inducedPlace (g i)) → i = j) {L : ι → Leg p} (hL : ∀ i, (L i).IsAt t star (fixedGrp K) (g i)) :
    ∃ T₀, (∃ Q, Aux.IsAux K (pPlaces p) 𝒜 Q ∧ T₀ = pPlaces p ∪ Q) ∧ IsLevel K T₀ ∧ (∀ w ∈ T₀ \ pPlaces p, w.IsDeep K) ∧ ∀ T, IsLevel K T → T₀ ⊆ T → ∀ inc : ∀ i, (L i).𝒢 →ₜ* Cl K.toSubgroup T,
      (∀ i s, inc i ((L i).A.gal s) = toCl _ T ⟨B.dec (g i) s, ((hL i).field s).1 s.2⟩) → ∃ ret : ∀ i, C(Cl K.toSubgroup T, (L i).𝒢),
        (∀ i a x, ret i (inc i a * x) = a * ret i x) ∧ ∀ i j a x, i ≠ j → ret i (inc j a * x) = ret i x := by
  obtain ⟨le, g₀, un⟩ := h.exists_unmixed
  have tc : TotallyComplex K.toSubgroup := fun x k => B.imaginary (by
    have : toAbsoluteGalois p x * Qb.conj * (toAbsoluteGalois p x)⁻¹ ∈ B.E.toSubgroup := by simpa [complexConjugation] using le (hK _ k)
    simpa using (Subgroup.normal_of_index_eq_two B.index).mem_comm this)
  have hP := isLevel_pPlaces K.toSubgroup
  obtain ⟨Q, hQ, deep, kills⟩ := open Aux Aux.AuxiliaryPrimeExistence₃ in exists_kills hP rich
  refine ⟨_, ⟨Q, hQ, rfl⟩, hP.union hQ.primeSet, fun w hw => deep w (hw.1.resolve_left hw.2), fun T hT sub inc hinc => ?_⟩
  have := System.zpFinite hT
  have out (i) : B.place (g i) ∉ (B.place g₀).prime K := fun ⟨x, hx, e⟩ =>
    un _ (hK x hx) ((Place.toGQ_smul_eq_of_smul_ofQ_eq e).symm ▸ mem i)
  replace out (i) : B.place g₀ ∉ (B.place (g i)).prime K := fun ⟨x, hx, e⟩ => out i ⟨x⁻¹, inv_mem hx, by rw [← e, inv_smul_smul]⟩
  suffices ∀ i, ∃ r : C(Cl K.toSubgroup T, (L i).𝒢), (∀ a x, r (inc i a * x) = a * r x) ∧ ∀ j a x, i ≠ j → r (inc j a * x) = r x by
    choose r h1 h2 using this
    exact ⟨r, h1, h2⟩
  intro i
  let N := (Subgroup.closure {x | ∃ j a, i ≠ j ∧ inc j a = x}).topologicalClosure
  have : IsClosed (N : Set (Cl K.toSubgroup T)) := Subgroup.isClosed_topologicalClosure _
  let π : Cl K.toSubgroup T →ₜ* _ ⧸ N := ⟨QuotientGroup.mk' N, continuous_quot_mk⟩
  have hπ {x} : π x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
  suffices Function.Injective (π.comp (inc i)) by
    obtain ⟨_, r, -, hr, -⟩ := Iwasawa.exists_slices _ this
    refine ⟨r.comp π, fun a x => hr a (π x), fun j a x n => congrArg r (?_ : π (_ * _) = π x)⟩
    rw [map_mul, hπ.2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨j, a, n, rfl⟩)), one_mul]
  refine (injective_iff_map_eq_one _).2 fun a ha => by_contra fun ne => ?_
  obtain ⟨n, ⟨χ, hχ⟩, ext⟩ := ((FreeAux.eventually_char ne).and
    (FreeAux.extend B.odd tc hQ.primeSet hQ.disjoint kills (B.place_mem (g i)) ⟨B.place_mem g₀, out i⟩)).exists
  let d : (L i).K.fixingSubgroup →* ↥((B.place (g i)).D ⊓ K) :=
    ((B.dec (g i)).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun s => ⟨B.dec_mem_D _ _, ((hL i).field s).1 s.2⟩
  obtain ⟨e, he⟩ : ∃ e : ↥((B.place (g i)).D ⊓ K) →ₜ* (L i).K.fixingSubgroup, ∀ s, e (d s) = s := by
    let e := MulEquiv.ofBijective d ⟨fun _ _ k => Subtype.ext (B.dec_injective _ (congrArg Subtype.val k)), fun ⟨x, h1, h2⟩ => by
      obtain ⟨s, rfl⟩ := B.exists_dec _ h1
      exact ⟨⟨s, ((hL i).field s).2 h2⟩, rfl⟩⟩
    have : CompactSpace (L i).K.fixingSubgroup := isCompact_iff_compactSpace.1 (L i).K.fixingSubgroup_isClosed.isCompact
    exact ⟨⟨e.symm, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
      (((B.dec (g i)).continuous.comp continuous_subtype_val).subtype_mk _)⟩, e.symm_apply_apply⟩
  obtain ⟨F, h1, h2, h3⟩ := ext (χ.comp ((L i).A.gal.comp e))
  obtain ⟨Φ, hΦ⟩ := Cl.exists_lift (S := T) (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, n,
    fun b => show b ^ _ = 1 by simpa using pow_card_eq_one (x := b)⟩) F fun w hw => h3 w fun k => hw (sub k)
  have ker : N ≤ Φ.toMonoidHom.ker := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
    rintro _ ⟨j, b, ij, rfl⟩
    obtain ⟨s, rfl⟩ := (L j).A.gal_surj b
    rw [hinc]
    refine (hΦ _).trans (h2 _ ⟨B.place_mem _, fun ⟨x, hx, e⟩ => ij (inj i j ⟨_, ?_, Place.toGQ_smul_eq_of_smul_ofQ_eq e⟩)⟩
      (out j) _ (B.dec_mem_D _ _))
    simpa using mul_mem (fixed (ofAbsGaloisRat p (toAbsoluteGalois p x) * x⁻¹) (by simp)) hx)) (isClosed_singleton.preimage Φ.continuous)
  obtain ⟨s, rfl⟩ := (L i).A.gal_surj a
  have k : Φ (inc i _) = 1 := ker (hπ.1 ha)
  rw [hinc, hΦ, h1 _ (B.dec_mem_D _ _)] at k
  exact hχ (by rw [← he s]; exact k)

end ArtinSoluble.C.Zeta.Flip
