import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.GaloisLifts.TamePlaces.TameInertia₂
open ArtinSoluble IsLocalRing Topology
variable {p : ℕ} [hp : Fact p.Prime] {w : Place p}

theorem kummer_pow_mem {v : QPlace} (ne : v.char ≠ p) {g : GQ} (hg : g ∈ v.I) (h : ArtinSoluble.Qb.kummer p v.char g = 0) {U : Subgroup GQ} (hU : IsOpen (U : Set GQ)) :
    ∃ m, ¬ p ∣ m ∧ g ^ m ∈ U := by
  obtain ⟨N, hN, rfl⟩ := GQ.exists_field hU
  obtain ⟨e, he, H⟩ := FrobeniusInertiaGalois₂.wild v.isMaximal v.char_prime v.char_mem N
  have pos := FrobeniusInertiaGalois₂.cop_pos v.char_prime he
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : ArtinSoluble.Qb) pos
  obtain ⟨n, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p hp.1.ne_one
  have r := ArtinSoluble.Qb.root_pow (p := p) v.char n
  have k := QPlace.apply_root_of_mem_I hg he.coprime_mul_right (show (z ^ m / ArtinSoluble.Qb.root p v.char n) ^ p ^ n = 1 by
    rw [div_pow, ← pow_mul', hz, r, div_self (Nat.cast_ne_zero.2 v.char_prime.ne_zero)])
  rw [map_div₀, ArtinSoluble.Qb.kummer_spec, h, map_zero, ZMod.val_zero, pow_zero, one_mul, div_left_inj' (FrobeniusInertiaGalois₂.root_ne v.char_prime (pow_pos hp.1.pos n) r), map_pow] at k
  obtain ⟨b, hb⟩ := H z hz _ (v.I.pow_mem hg m) ((QPlace.pow_apply_of_mem_I hg he hz m).trans (by
    rw [div_pow, k, div_self (pow_ne_zero _ (FrobeniusInertiaGalois₂.root_ne v.char_prime pos hz)), one_mul]))
  exact ⟨m * v.char ^ b, hp.1.not_dvd_mul nd fun d => ne (Nat.prime_eq_prime_of_dvd_pow hp.1 v.char_prime d).symm, by rw [pow_mul]; exact hb⟩

theorem pow_mem_of_tame (hw : w ∉ pPlaces p) {x : 𝔾 p} (hx : x ∈ w.I) (h : w.tame x = 0) {V : Set (𝔾 p)} (hV : V ∈ 𝓝 1) : ∃ m, ¬ p ∣ m ∧ x ^ m ∈ V := by
  by_cases f : w.IsFixed; swap
  · exact ⟨1, hp.1.not_dvd_one, by rw [Cheb.eq_one_of_tame f hx h, one_pow]; exact mem_of_mem_nhds hV⟩
  obtain ⟨v, ch, ⟨a, ha, e⟩, -, bij, -⟩ := f.exists_qPlace
  have cl := ((w.isClosed_I.sdiff (isOpen_interior (s := V))).isCompact.image (map_continuous (toAbsoluteGalois p))).isClosed
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cl.isOpen_compl fun ⟨g, m, e⟩ => m.2 (by
    rwa [bij.injOn m.1 w.I.one_mem (e.trans (map_one _).symm), mem_interior_iff_mem_nhds])
  refine (kummer_pow_mem (fun e => hw (ch.trans (congrArg _ e))) (bij.mapsTo hx) ?_ (U := U.toSubgroup) U.isOpen).imp
    fun m k => ⟨k.1, by_contra fun n => hU k.2 ⟨x ^ m, ⟨w.I.pow_mem hx m, fun i => n (interior_subset i)⟩, map_pow _ _ _⟩⟩
  have m : ofAbsGaloisRat p (toAbsoluteGalois p x) ∈ (Place.ofQ p v).I := (Place.I_ofSeq _).ge (Cheb.mem_limSub (.of_forall fun _ => bij.mapsTo hx))
  subst e
  rw [bij.injOn hx (Place.conj_mem_I_smul.2 m) (by simp [ha]), Place.tame_smul, Place.tame_conj _ _ (Cheb.eps_I (by simpa using hw) m), Units.mul_right_eq_zero] at h
  exact (tendsto_nhds_unique tendsto_const_nhds (tendsto_ultralimit _)).trans ((Place.tame_ofSeq (fun _ => v) fun _ => toAbsoluteGalois p x).symm.trans h)

theorem norm_nat (f : w.IsFixed) (K : Subgroup (𝔾 p)) : ∃ q : ℕ, w.norm K = (q + 1 : ℕ) := by
  obtain ⟨v, ch, -⟩ := f.exists_qPlace
  refine (Nat.exists_eq_add_one.2 (pow_pos v.char_prime.pos (w.resDeg K))).imp fun q e => ?_
  have k : ∀ᶠ m in NatHyperfilter, Quot.out w.char m = v.char := Quotient.exact ((Quot.out_eq w.char).trans ch)
  rw [← e, Nat.cast_pow]
  exact congrArg (· ^ w.resDeg K) (tendsto_nhds_unique_of_eventuallyEq (tendsto_ultralimit _) tendsto_const_nhds (k.mono fun _ => congrArg (Nat.cast : ℕ → ℤ_[p])))

variable {E : ImagQuad p} {F : Fld E} {O ι : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Fintype ι] [DecidableEq ι] {r : MatRep F.G ι O}
  {S : Set (Place p)} (hr : r.IsRep O S)
include hr

theorem near (j : ℕ) (g : F.G) : ∀ᶠ x in 𝓝 g.1, ∀ y : F.G, y.1 = x → ∀ i k, r y i k - r g i k ∈ maximalIdeal O ^ j := by
  rw [← Filter.eventually_comap, ← nhds_induced]
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ?_
  obtain ⟨N, -, -, h⟩ := hr.cont i k
  rw [← ringJacobson_eq_maximalIdeal]
  exact (h j g).mono fun _ m => (Ideal.mul_le_inf m).1

variable (one : ∀ g, (residue O).mapMatrix (r g) = 1) (hw : w ∉ pPlaces p)
include one hw

theorem eq_of_tame {x y : F.G} (hx : ↑x ∈ w.I) (hy : ↑y ∈ w.I) (e : w.tame x = w.tame y) : r x = r y := by
  obtain ⟨g, rfl⟩ := mul_left_surjective x y
  suffices r g - 1 = 0 by rw [map_mul, sub_eq_zero.1 this, mul_one]
  ext i k
  refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top).le (Ideal.mem_iInf.2 fun j => ?_)
  obtain ⟨m, nd, h⟩ := pow_mem_of_tame (x := g) hw ((mul_mem_cancel_left hx).1 hy) (by simpa [w.tame_mul] using e) (near hr j 1)
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.1).2 (by rw [← map_natCast (residue O), residue_eq_zero_iff]; exact hr.p_mem)
  obtain ⟨u, hu⟩ : IsUnit (∑ l ∈ .range m, r g ^ l) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
    simp only [map_sum, map_pow, one, one_pow, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ResidueField O)]
    simp [CharP.cast_eq_zero_iff _ p, nd]
  rw [← u.inv_mul_cancel_left (r g - 1), hu, geom_sum_mul, Matrix.mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_left _ _ (by simpa using h (g ^ m) rfl l k)

theorem exists_pow {τ g : F.G} (hτ : w.IsTau F.G τ) (hg : ↑g ∈ w.I) (j : ℕ) : ∃ m : ℕ, ∀ i k, (r τ ^ m) i k - r g i k ∈ maximalIdeal O ^ j := by
  obtain ⟨a, ha⟩ := hτ.2 g ⟨hg, g.2⟩
  obtain ⟨x, m, e⟩ := Cheb.exists_tame_eq_mul w (Cheb.eps_I hw hτ.1.1) (Subgroup.zpowers τ.1).isClosed_topologicalClosure
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) a
  have hx := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hτ.1) (w.isClosed_I.inter F.K.isClosed) m
  obtain ⟨_, h, k, rfl⟩ := mem_closure_iff_nhds.1 ((closure_range_zpow_eq_pow τ.1).le m) _ (near hr j ⟨x, hx.2⟩)
  refine ⟨k, ?_⟩
  rw [eq_of_tame hr one hw (y := ⟨x, hx.2⟩) hg hx.1 (by rw [ha, e, mul_comm]), ← map_pow]
  exact h _ rfl

theorem frob_rel {φ g : F.G} (hφ : w.IsFrob F.G φ) (hg : ↑g ∈ w.I) {q : ℕ} (hq : w.norm F.G = q) : r φ⁻¹ * r g = r g ^ q * r φ⁻¹ := by
  have m := w.I.pow_mem hg q
  conv_lhs => rw [eq_of_tame hr one hw (y := φ * g ^ q * φ⁻¹) hg (Place.conj_mem_I hφ.mem_D m) (by
    push_cast; rw [w.tame_conj _ (Cheb.eps_I hw m), Cheb.tame_pow _ (Cheb.eps_I hw hg), ← mul_assoc, ← hq, hφ.eps_mul_norm hw, one_mul])]
  rw [← map_mul, mul_assoc, inv_mul_cancel_left, map_mul, map_pow]

end ArtinAllFields.GaloisLifts.TamePlaces.TameInertia₂
