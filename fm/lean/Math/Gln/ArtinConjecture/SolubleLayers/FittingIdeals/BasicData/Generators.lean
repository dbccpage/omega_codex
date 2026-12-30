import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Axis
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {g h x φ : 𝔾 p} {w : Place p} {S : Set (Place p)}

namespace Aux
omit [Fact p.Prime] in
theorem exists_core (H U : Subgroup (𝔾 p)) (hU : IsOpen (U : Set (𝔾 p))) :
    ∃ L : LimitField p, (∀ x, x ∈ L ↔ ∀ g ∈ H, g * x * g⁻¹ ∈ U) ∧ L.toSubgroup ≤ U ∧
      ∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L := by
  obtain ⟨O, hO, hn⟩ := LimitField.exists_normal_le (⟨U, hU⟩ : LimitField p)
  let C : Subgroup (𝔾 p) := ⨅ g ∈ H, U.comap (MulAut.conj g).toMonoidHom
  have hC : ∀ x, x ∈ C ↔ ∀ g ∈ H, g * x * g⁻¹ ∈ U := fun x => by simp [C, Subgroup.mem_iInf]
  refine ⟨⟨C, Subgroup.isOpen_mono (H₁ := O) (fun x hx => (hC x).2 fun g _ => hO (hn.conj_mem x hx g)) O.isOpen⟩,
    hC, fun x hx => by simpa using (hC x).1 hx 1 (one_mem _), fun g hg x hx => (hC _).2 fun k hk => ?_⟩
  simpa [mul_assoc] using (hC x).1 hx (k * g) (mul_mem hk hg)

omit [Fact p.Prime] in
theorem eq_one_of_forall_mem {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {a : G}
    (h : ∀ O : OpenSubgroup G, a ∈ O) : a = 1 := by
  by_contra hne
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := a)) (Ne.symm hne)
  exact hO (h O.toOpenSubgroup) rfl

theorem mem_of_sq_mem {G : Type} [Group G] (H : Subgroup G) {a : G} {n : ℕ} (hn : Odd n) (h : a ^ n ∈ H)
    (h2 : a * a ∈ H) : a ∈ H := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, pow_two] at h
  exact (H.mul_mem_cancel_left (pow_mem h2 k)).1 h
end Aux

theorem conj_mem_N (hg : g ∈ D.F) (hx : x ∈ D.N) : g * x * g⁻¹ ∈ D.N :=
  conj_mem_proPKer (fun _ => ⟨fun h => by simpa [mul_assoc] using D.conj_mem_Kω (inv_mem hg) h, D.conj_mem_Kω hg⟩) hx

theorem N_le_of_isGalPExt {U U' : Subgroup (𝔾 p)} (hN : D.N ≤ U) (h : IsGalPExt p U U') : D.N ≤ U' := by
  obtain ⟨V, hV, hVU⟩ := exists_isGalPExt_subset (p := p) (H := D.Kω.toSubgroup) D.Kω.isOpen
    (Subgroup.isOpen_mono h.le h.isOpen) hN
  obtain ⟨L, hL, hle, hn⟩ := Aux.exists_core D.Kω (U' ⊓ D.Kω) (h.isOpen.inter D.Kω.isOpen)
  obtain ⟨a, ha⟩ := hV.pow_mem
  obtain ⟨b, hb⟩ := h.pow_mem
  refine le_trans (IsGalPExt.proPKer_le ⟨L.isOpen, hle.trans inf_le_right, hn, a + b, fun x hx => ?_⟩)
    (hle.trans inf_le_left)
  refine (hL _).2 fun g hg => ?_
  have : g * x * g⁻¹ ∈ D.Kω.toSubgroup := mul_mem (mul_mem hg hx) (inv_mem hg)
  rw [← conj_pow]
  refine ⟨?_, pow_mem this _⟩
  rw [pow_add, pow_mul]
  exact hb _ (hVU (ha _ this))

theorem map_N_of_pow {M : Type} [Monoid M] {U : LimitField p} (hN : D.N ≤ U) (f : U.toSubgroup →* M)
    (ho : IsOpen (f.ker : Set U.toSubgroup)) {n : ℕ} (hn : ∀ g, f g ^ p ^ n = 1) {x : U.toSubgroup}
    (hx : (x : 𝔾 p) ∈ D.N) : f x = 1 := by
  have : IsGalPExt p U.toSubgroup (f.ker.map U.toSubgroup.subtype) := by
    refine ⟨U.isOpen.isOpenMap_subtype_val _ ho, Subgroup.map_subtype_le _, ?_, n,
      fun h hh => ⟨⟨h, hh⟩ ^ p ^ n, (map_pow f _ _).trans (hn _), rfl⟩⟩
    rintro h hh _ ⟨u, hu, rfl⟩
    exact ⟨_, f.normal_ker.conj_mem u hu ⟨h, hh⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := D.N_le_of_isGalPExt hN this hx
  exact (Subtype.ext e : y = x) ▸ hy

theorem map_N_of_le {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {U : LimitField p}
    (hN : D.N ≤ U) (f : U.toSubgroup →ₜ* G) {x : U.toSubgroup} (hx : (x : 𝔾 p) ∈ D.N) : f x = 1 := by
  refine Aux.eq_one_of_forall_mem fun O => ?_
  have hP : IsPGroup p (G ⧸ O.toSubgroup) := by
    intro a
    induction a using QuotientGroup.induction_on with | H a =>
    exact (IsFiniteZpModule.pow_mem O a).imp fun n h => (QuotientGroup.eq_one_iff (a ^ p ^ n)).2 h
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  refine (QuotientGroup.eq_one_iff (N := O.toSubgroup) _).1
    (D.map_N_of_pow hN ((QuotientGroup.mk' O.toSubgroup).comp f.toMonoidHom) ?_ (n := n)
      (fun g => hn ▸ pow_card_eq_one') hx)
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  exact O.isOpen.preimage f.continuous

theorem map_N {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (f : D.GK →ₜ* G) {x : D.GK}
    (hx : (x : 𝔾 p) ∈ D.N) : f x = 1 := D.map_N_of_le D.N_le_K f hx

theorem map_σ {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (f : D.GK →ₜ* G) : f D.σK = 1 := by
  refine Aux.eq_one_of_forall_mem fun O => ?_
  obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem O (f D.σK)
  refine Aux.mem_of_sq_mem O.toSubgroup D.p_odd.pow hn ?_
  rw [← map_mul, D.map_N f (x := D.σK * D.σK) D.σ_sq]
  exact one_mem _

theorem eps_N (hx : x ∈ D.N) : eps p x = 1 := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  have key : ∀ a : ℤ_[p], PadicInt.toZModPow n a = 1 ↔ a - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ n} := fun a => by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  let e : D.GK →* ℤ_[p] := (Units.coeHom _).comp ((eps p).toMonoidHom.comp (Subgroup.subtype _))
  have he : Continuous e := Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)
  rw [Units.val_one, map_one]
  refine D.map_N_of_pow D.N_le_K ((PadicInt.toZModPow n).toMonoidHom.comp e) ?_ (n := n) (fun g => ?_)
    (x := ⟨x, D.N_le_K hx⟩) hx
  · have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    convert (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p]) (zpow_pos hp (-n : ℤ)).ne').preimage he using 1
    ext g
    rw [Set.mem_preimage, mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← key]
    rfl
  · show PadicInt.toZModPow n (e g) ^ p ^ n = 1
    have : (p : ℤ_[p]) ∣ e g - 1 := (PadicInt.norm_lt_one_iff_dvd _).1
      (TorusCoord.toZMod_eq_iff.1 ((D.eps_K g g.2).trans (map_one _).symm))
    rw [← map_pow, key, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ n.le_succ).trans (by simpa using dvd_sub_pow_of_dvd_sub this n)

@[simp] theorem eps_σ : eps p D.σ = 1 :=
  Units.ext (TorusCoord.sqrt_unique D.p_ne_two (D.eps_K _ D.σ_mem_K) (by simp) (by
    rw [pow_two, ← Units.val_mul, ← map_mul, D.eps_N D.σ_sq]; simp))

theorem ξ_N (hx : x ∈ D.N) (j) : D.ξ j x = 1 := D.map_N_of_le D.N_le_K1 (D.ξHom j) (x := ⟨x, D.N_le_K1 hx⟩) hx

theorem sqrtEps_spec : (∀ g, D.sqrtEps g ^ 2 = eps p g) ∧ (∀ g, PadicInt.toZMod (D.sqrtEps g : ℤ_[p]) = 1) ∧
    Continuous fun g => (D.sqrtEps g : ℤ_[p]) :=
  Classical.epsilon_spec (TorusCoord.exists_sqrt_hom D.p_ne_two ((eps p).toMonoidHom.comp D.K.toSubgroup.subtype)
    ((eps p).continuous.comp continuous_subtype_val) fun g => D.eps_K g g.2)

theorem sqrtEps_eq_iff {g h : D.GK} : D.sqrtEps g = D.sqrtEps h ↔ eps p g = eps p h := by
  obtain ⟨a, b, -⟩ := D.sqrtEps_spec
  rw [← a, ← a]
  exact ⟨fun h => by rw [h], fun h => Units.ext (TorusCoord.sqrt_unique D.p_ne_two (b _) (b _) (congrArg Units.val h))⟩

theorem sqrtEps_eq_one {g : D.GK} (h : eps p g = 1) : D.sqrtEps g = 1 := by
  simpa using (D.sqrtEps_eq_iff (g := g) (h := 1)).2 (by simpa using h)

theorem exists_generators (hS : IsPrimeSet D.K S) : ∃ s : Finset (𝔾 p), (∀ g ∈ s, g ∈ D.K) ∧
    ∀ H : Subgroup (𝔾 p), IsClosed (H : Set (𝔾 p)) → (∀ g ∈ s, g ∈ H) → D.N ≤ H → UnramOutside D.K H S → D.K ≤ H := by
  classical
  obtain ⟨s, hs, hgen⟩ := ArtinSoluble.exists_generators (K := D.Kω) (hS.mono D.Kω_le_K)
  refine ⟨insert D.σ s, (Finset.forall_mem_insert _ _ _).2 ⟨D.σ_mem_K, fun g hg => D.Kω_le_K (hs g hg)⟩,
    fun H hH hsH hN hu => ?_⟩
  rw [Finset.forall_mem_insert] at hsH
  refine le_trans (le_sInf ?_) (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, hH⟩).ge
  rintro O ⟨hO, (hHO : H ≤ O)⟩
  obtain ⟨L, hL, hle, hn⟩ := Aux.exists_core D.Kω (O ⊓ D.Kω) (hO.inter D.Kω.isOpen)
  have h1 : D.Kω.toSubgroup ≤ O := by
    rw [← hgen L (isGalPExt_of_proPKer_le L.isOpen (hle.trans inf_le_right) hn fun x hx => (hL x).2 fun g hg =>
      le_inf (hN.trans hHO) D.N_le_Kω (D.conj_mem_N (D.K_le_F (D.Kω_le_K hg)) hx))]
    · exact sup_le ((Subgroup.closure_le _).2 fun g hg => hHO (hsH.2 g hg)) (hle.trans inf_le_left)
    · refine fun w hw x hx => (hL x).2 fun g hg => ?_
      have := D.conj_mem_Kω (D.K_le_F (D.Kω_le_K hg)) hx.2
      exact ⟨hHO (hu (g • w) (by rwa [hS.stable.smul_mem_iff (D.Kω_le_K hg)])
        ⟨Place.conj_mem_I_smul.2 hx.1, D.Kω_le_K this⟩), this⟩
  intro g hg
  rcases Int.units_eq_one_or (D.ω g) with h | h
  · exact h1 (D.mem_Kω.2 ⟨hg, h⟩)
  · exact (O.mul_mem_cancel_left (hHO hsH.1)).1 (h1 (D.mem_Kω.2 ⟨mul_mem D.σ_mem_K hg, by simp [h]⟩))

end ArtinSoluble.R.Setting
