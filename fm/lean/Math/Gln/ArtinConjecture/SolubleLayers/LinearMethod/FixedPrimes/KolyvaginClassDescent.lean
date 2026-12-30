import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginClassDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.DimensionCount
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Corestriction
namespace ArtinSoluble.L.Fix
open Lines Matrix
variable {p : ℕ} [Fact p.Prime] {K K' : LimitField p} {S Z : Set (Place p)} {A R ι ν : Type} [CommRing A] [CA.IsCNL A]
  [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] {W : MatRep K.toSubgroup ν R}

theorem IsKolyvaginClasses.cores (hK : K' ≤ K) {f : ℕ} [NeZero f] (π : K.toSubgroup →* Multiplicative (ZMod f))
    (hπ : ∀ g, π g = 1 ↔ (g : 𝔾 p) ∈ K') (hS : IsLevel K S) (hZ : IsPrimeSet K Z) (hu : UnramOutside K K' Z)
    (hW : W.IsRep A (S ∪ Z)) (hW' : (W.res (L := K'.toSubgroup) hK).IsRep A S)
    {g₀ : K.toSubgroup} (h₀ : (g₀ : 𝔾 p) ∈ K') {c : R} (hc : W g₀ = c • 1) (hc1 : IsUnit (c - 1))
    {Q : ι → Marked p} (hQ : IsNew K (S ∪ Z) Q) (hin : ∀ i, π (inK K (Q i).φ) = .ofAdd 1)
    {ℓ : ι → ν → R} (hℓ : ∀ i, ℓ i ᵥ* W (inK K (Q i).φ) = ℓ i) {Θ : R} {κ' : ι → K'.toSubgroup → ν → R}
    (h : IsKolyvaginClasses A (W.res (L := K'.toSubgroup) hK) S (fun i => up f (Q i)) ℓ Θ κ')
    (gen : ∃ γ, π γ = .ofAdd 1 := by exact ⟨_, ‹_›⟩) :
    ∃ κ, IsKolyvaginClasses A W (S ∪ Z) Q ℓ (f * Θ) κ ∧ ∀ i, ℓ i ⬝ᵥ κ i (inK K (Q i).φ) = ℓ i ⬝ᵥ κ' i (inK K' ((Q i).φ ^ f)) := by
  let j : K'.toSubgroup →* K.toSubgroup := Subgroup.inclusion hK
  have ker (g) (e : π g = 1) : ∃ x, j x = g := ⟨⟨g, (hπ g).1 e⟩, rfl⟩
  obtain ⟨T, -⟩ := TransversalCocycle.exists_pow ker gen.choose_spec (Subgroup.inclusion_injective hK)
  have co {K : Subgroup (𝔾 p)} {g} (m : g ∈ K) : (inK K g).1 = g := by rw [inK, dif_pos m]
  have pr : primes K' (fun i => up f (Q i)) = primes K Q := Set.iUnion_congr fun i => by
    refine Set.Subset.antisymm (fun _ ⟨g, m, e⟩ => ⟨g, hK m, e⟩) ?_
    rintro _ ⟨g, m, rfl⟩
    refine ⟨_, (hπ (⟨g, m⟩ * inK K (Q i).φ ^ (-(π ⟨g, m⟩).toAdd).val)).1 (Multiplicative.toAdd.injective (by simp [hin])), ?_⟩
    rw [Subgroup.coe_mul, mul_smul, Subgroup.coe_pow, co (hQ.deep i).isFrob.1]
    exact congrArg _ (Place.mem_D.1 (pow_mem (hQ.deep i).isFrob.mem_D _))
  have val (i k) : ℓ k ⬝ᵥ T.cor W.lin (κ' i) (inK K (Q k).τ) = f * ℓ k ⬝ᵥ κ' i (inK K' (Q k).τ) ∧
      ℓ k ⬝ᵥ T.cor W.lin (κ' i) (inK K (Q k).φ) = ℓ k ⬝ᵥ κ' i (inK K' ((Q k).φ ^ f)) := by
    have d := hQ.deep k
    have e : j (inK K' (Q k).τ) = inK K (Q k).τ :=
      Subtype.ext ((co (hu _ (fun m => hQ.not_mem k (.inr m)) d.isTau.1)).trans (co d.isTau.1.2).symm)
    have m := (hπ (inK K (Q k).φ ^ f)).1 (Multiplicative.toAdd.injective (by simp))
    rw [← e]
    refine T.cor_inert (ρ := W.lin) (h.mem i).mul ker (hin k) (.mk' (ℓ k ⬝ᵥ ·) (dotProduct_add _)) ((hπ _).2 (inK K' (Q k).τ).2)
      (Subtype.ext ?_) ?_ (fun x => ?_) fun x => (dotProduct_mulVec _ _ x).trans (congrArg (· ⬝ᵥ x) (hℓ k))
    · rw [Subgroup.coe_pow, co d.isFrob.1] at m ⊢; exact co m
    · rw [e]; refine Subtype.ext ?_
      simp only [Subgroup.coe_mul, co d.isFrob.1, co (K := K.toSubgroup) d.isTau.1.2]
      exact d.deep.commute ⟨d.isFrob.mem_D, d.isFrob.1⟩ ⟨Place.I_le_D _ d.isTau.1.1, d.isTau.1.2⟩
    · change ℓ k ⬝ᵥ W _ *ᵥ x = ℓ k ⬝ᵥ x
      rw [e, hW.unr _ ⟨_, hQ.not_mem k, (co d.isTau.1.2).symm ▸ d.isTau.1.1⟩, one_mulVec]
  have lc : IsLocallyConstant π := IsLocallyConstant.iff_isOpen_fiber_apply.2 fun g => by
    convert K'.isOpen.preimage (f := fun x : K.toSubgroup => (x / g).1) (by fun_prop)
    exact Set.ext fun x => Iff.trans (by simp [div_eq_one]) (hπ (x / g))
  refine ⟨fun i => T.cor W.lin (κ' i), ⟨fun i => ⟨T.cor_mul (h.mem i).mul, ?_, ?_⟩, fun i k => ?_, fun z hz => ?_⟩, fun i => (val i i).2⟩
  · refine IsCont.sum _ fun a _ => ((h.mem i).cont.comp (f := T.t a) ?_).map ((W.lin _).restrictScalars A)
    have : Continuous fun g => j (T.t a g) := by
      simp only [T.eq]; exact (continuous_const.mul continuous_id).mul (lc.comp fun c => (T.s (a * c))⁻¹).continuous
    exact continuous_induced_rng.2 this.subtype_val
  · rintro g ⟨w, n, m⟩
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(h.mem i).unr, map_zero]
    refine ⟨(T.s a).1 • w, fun k => n ?_, (?_ : (j (T.t a g)).1 ∈ _)⟩
    · have := (Bundle.level hS Q).stable _ (inv_mem (T.s a).2) _ (pr ▸ k)
      rw [inv_smul_smul] at this; exact this.imp_left .inl
    · rw [T.eq, (hπ g).2 (hu w (fun k => n (.inl (.inr k))) ⟨m, g.2⟩), mul_one]
      simpa [Place.mem_I_smul, mul_assoc] using m
  · exact (val i k).1.trans ((congrArg (f * · : R → R) (h.s i k)).trans (by simp))
  obtain ⟨x, hx⟩ := h.strict (z ∘ j) ⟨⟨fun a b => hz.1.mul (j a) (j b), hz.1.cont.comp (continuous_inclusion hK), fun g ⟨w, n, m⟩ => by
    rw [pr] at n
    by_cases k : w ∈ Z
    · obtain ⟨x, e⟩ := hz.2 w (.inr k)
      exact (e (j g) (w.I_le_D m)).trans (sub_eq_zero.2 ((congrArg (· *ᵥ x) (hW'.unr g ⟨w, fun k => n (.inl k), m⟩)).trans (one_mulVec x)))
    · exact hz.1.unr _ ⟨w, fun e => n (e.imp_left (·.resolve_right k)), m⟩⟩, fun w m => (hz.2 w (.inl m)).imp fun x e g => e (j g)⟩
  have a := add_mem (T.cor_res (ρ := W.lin) (z := cobd W.lin x) (hW.cobd x).mul) 
    (nsmul_mem (LinearMap.mem_range_self _ x) (Fintype.card (Multiplicative (ZMod f))))
  rw [sub_add_cancel, show cobd W.lin x ∘ j = _ from hx] at a
  have e (k) : sf K'.toSubgroup (fun i => up f (Q i)) ℓ (z ∘ j) (.inl k) = sf K.toSubgroup Q ℓ z (.inl k) :=
    congrArg (ℓ k ⬝ᵥ z ·) (Subtype.ext ((co (hu _ (fun m => hQ.not_mem k (.inr m)) (hQ.deep k).isTau.1)).trans (co (hQ.deep k).isTau.1.2).symm))
  simp only [map_sub, map_sum, map_smul, e] at a
  convert sub_mem a (Submodule.smul_mem _ Θ (T.cor_res hz.1.mul)) using 1
  rw [Fintype.card_multiplicative, ZMod.card]; module

open QPlace FrobeniusInertiaGalois₂ in
theorem wild_rel {v : QPlace} {φ ψ g : GQ} {d : ℕ} (hφ : v.IsFrob φ) (hψ : (φ ^ d)⁻¹ * ψ ∈ v.I) (hg : g ∈ v.I) {U : Subgroup GQ}
    (hU : IsOpen (U : Set GQ)) : ∃ c : ℕ, ((g ^ v.char ^ d)⁻¹ * (ψ⁻¹ * g * ψ)) ^ v.char ^ c ∈ U := by
  obtain ⟨N, hN, rfl⟩ := GQ.exists_field hU
  obtain ⟨e, he, H⟩ := wild v.isMaximal v.char_prime v.char_mem N
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : ArtinSoluble.Qb) (cop_pos v.char_prime he)
  have z0 := root_ne v.char_prime (cop_pos v.char_prime he) hz
  have D : ψ ∈ v.D := (mul_mem_cancel_left (inv_mem (pow_mem hφ.mem_D d))).1 (v.I_le_D hψ)
  refine H z hz _ (v.I.mul_mem (inv_mem (pow_mem hg _)) (by simpa using conj_mem_I (inv_mem D) hg)) ?_
  have root {ζ : ArtinSoluble.Qb} (h : ζ ^ e = 1) : ψ⁻¹ ζ = ζ ^ v.char ^ d := by
    have r (n : ℕ) : (ζ ^ n) ^ e = 1 := by rw [pow_right_comm, h, one_pow]
    have (n : ℕ) : (φ ^ n)⁻¹ ζ = ζ ^ v.char ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, _root_.mul_inv_rev, AlgEquiv.mul_apply, ih, hφ.inv_apply_root he (r _), pow_succ, pow_mul]
    rw [← apply_root_of_mem_I (inv_mem hψ) he (r _), ← this, ← AlgEquiv.mul_apply]; congr 1; group
  have e2 : g (ψ z) = g z / z * ψ z := by
    rw [← div_mul_cancel₀ (ψ z) z0, map_mul, apply_root_of_mem_I hg he (ratio_pow v.char_prime hz)]; field_simp
  refine (AlgEquiv.symm_apply_eq _).2 (?_ : ψ⁻¹ (g (ψ z)) = _)
  rw [pow_apply_of_mem_I hg he hz, e2, map_mul, root (ratio_pow v.char_prime hz)]
  exact congrArg _ (ψ.symm_apply_apply z)

theorem exists_tame_rel {z : Place p} (hz : z.IsFixed) (hp : z ∉ pPlaces p) {φ : K.toSubgroup} (hφ : z.IsFrob K φ)
    (hW : W.IsRep A S) (hI : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ z.I → W g = 1) {h} (hh : h ∈ W.cocycles A S)
    {τ : K.toSubgroup} (hτ : (τ : 𝔾 p) ∈ z.I) : ∃ n : ℕ, h τ = n • W φ *ᵥ h τ := by
  obtain ⟨v, ch, -, -, bij, fr⟩ := hz.exists_qPlace
  obtain ⟨φ₀, h₀, deg⟩ := hφ.2
  let J := z.I.subgroupOf K.toSubgroup
  have add {a} (m : a ∈ J) (b) : h (a * b) = h a + h b := (hh.mul a b).trans (congrArg _ ((congrArg (· *ᵥ h b) (hI a m)).trans (one_mulVec _)))
  have pow {a} (m : a ∈ J) (n : ℕ) : h (a ^ n) = n • h a := by
    induction n with
    | zero => simpa using IsContCocycle.one hh
    | succ n ih => rw [pow_succ', add m, ih, succ_nsmul']
  have cj : φ⁻¹ * τ * φ ∈ J := by simpa [J, Subgroup.mem_subgroupOf] using Place.conj_mem_I (inv_mem hφ.mem_D) hτ
  obtain ⟨x, hx⟩ : ∃ x, x = (τ ^ v.char ^ z.resDeg K)⁻¹ * (φ⁻¹ * τ * φ) := ⟨_, rfl⟩
  have xJ : x ∈ J := hx ▸ J.mul_mem (J.inv_mem (J.pow_mem hτ _)) cj
  have x0 : h x = 0 := by
    obtain ⟨N, fg, -, c⟩ := hh.cont
    refine IsCont.krull fg fun n => ?_
    obtain ⟨O, hO, op, one⟩ := eventually_nhds_iff.1 (c n 1)
    have cl := (((z.isClosed_I.preimage continuous_subtype_val).sdiff op).isCompact.image (f := fun g : K.toSubgroup => toAbsoluteGalois p g) (by fun_prop)).isClosed
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cl.isOpen_compl fun ⟨g, m, e⟩ =>
      m.2 (by rwa [show g = 1 from Subtype.ext (bij.injOn m.1 z.I.one_mem (e.trans (map_one _).symm))])
    obtain ⟨k, hk⟩ := wild_rel (ψ := toAbsoluteGalois p φ) (d := z.resDeg K) (fr _ h₀) (by simpa using bij.mapsTo deg) (bij.mapsTo hτ) (U := U.toSubgroup) U.isOpen
    have := hO (x ^ v.char ^ k) (by_contra fun n => hU hk ⟨_, ⟨J.pow_mem xJ _, n⟩, by simp [hx]⟩)
    obtain ⟨a, b, e⟩ := ((Nat.coprime_primes v.char_prime (Fact.out : p.Prime)).2 fun e => hp (ch.trans (congrArg _ e))).pow_left k |>.cast (R := A)
    have u := (IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_right fun u => hW.p_mem (isUnit_of_mul_isUnit_right u)
    rwa [IsContCocycle.one hh, sub_zero, pow xJ, ← Nat.cast_smul_eq_nsmul A, Submodule.smul_mem_iff_of_isUnit _ (isUnit_of_mul_isUnit_right u)] at this
  refine ⟨v.char ^ z.resDeg K, ?_⟩
  have := IsContCocycle.conj hh φ (x := φ⁻¹ * τ * φ) fun y => (congrArg (· *ᵥ y) (hI (φ⁻¹ * τ * φ) cj)).trans (one_mulVec _)
  rwa [show φ * (φ⁻¹ * τ * φ) * φ⁻¹ = τ by group, ← mul_eq_of_eq_inv_mul hx, add (J.pow_mem hτ _), x0, add_zero, pow hτ, map_nsmul] at this

end ArtinSoluble.L.Fix
