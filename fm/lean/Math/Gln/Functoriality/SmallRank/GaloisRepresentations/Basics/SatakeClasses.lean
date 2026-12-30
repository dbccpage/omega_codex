import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
open NumberField Matrix Filter IsDedekindDomain
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.GaloisRepresentationBasics
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime] {x : Pt}
lemma wd_spec {r : Rep n (Ql l)} (h : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r) :
    IsAttachedWeilDeligne x.k x.P (fun g => (r g).val) (wd x.k x.P fun g => (r g).val) :=
  Classical.epsilon_spec (groth l n x _ h (fun a ha b hb => by simp [hr.1 a ha b hb]) (by simp [hr.1.one]) hr.2).1
lemma map_eq {ι : Ql l ≃+* ℂ} {A B : Mat n (Ql l)} (h : A.map ι.toRingHom = B.map ι.toRingHom) : A = B :=
  Matrix.map_injective ι.injective h
lemma of_unr' (ι : Ql l ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n) (h : Unr (l := locOf x) (V.map ι.toRingHom).par) :
    V.N = 0 ∧ ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → V.ρ g = 1 :=
  ⟨map_eq (ι := ι) ((of_unr _ h).1.trans (Matrix.map_zero _ (map_zero _)).symm), fun g hg => map_eq (ι := ι)
    (((of_unr _ h).2 g hg).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)⟩
lemma eq_N0 {E : Type} [Field E] [CharZero E] {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V)
    (h : V.N = 0) (w : x.W) : r w = V.ρ w := by
  obtain ⟨c, hc⟩ := a.w w
  simpa [h] using hc
lemma wd_frob (ι : Ql l ≃+* ℂ) {r : Rep n (Ql l)} (h : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r)
    (u : Unr (wdPar x ι fun g => (r g).val)) : Unram x.k x.P r ∧ ∀ φ, IsFrob x.k x.P φ →
    (r φ⁻¹).val.charpoly.map ι.toRingHom = polyOf (sat (wdPar x ι fun g => (r g).val)) := by
  have a := (wd_spec h hr).awd
  obtain ⟨u1, u2⟩ := of_unr' ι _ u
  refine ⟨fun g hg => Units.ext ((eq_N0 a u1 ⟨g, (weil.le x).1 hg⟩).trans (u2 _ hg)), fun φ hφ => ?_⟩
  have m : φ⁻¹ ∈ x.W := inv_mem (mem_weilGroup_of_isFrob hφ)
  have e := (unr_of _ (of_unr _ u).1 (of_unr _ u).2).2
  rw [eq_N0 a u1 ⟨_, m⟩, rho_eq _ u2, ← charpoly_map]
  rw [show deg x.k x.P ((⟨_, m⟩ : x.W) : G) = -1 by
    have := x.fd; have := x.max
    rw [deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ], neg_neg, zpow_one]
  exact e
lemma ae_cof {k : Fld} [NumberField k] {p : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) :
    ∀ᶠ v in cofinite, p (ptV k v).P := by
  obtain ⟨B, h⟩ := h
  obtain ⟨S, hS⟩ := exists_places k (B.filter Nat.Prime) (by simp)
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
  refine h _ (ptV k v).max fun p a b c => hv ((hS v).2 ⟨p, by simp [a, b], ?_⟩)
  exact (ptV k v).ov ▸ (nat_mem_under k _ p).2 c
lemma cof_ae {k : Fld} (fd : FiniteDimensional ℚ k) {q : HeightOneSpectrum (𝓞 k) → Prop}
    (h : ∀ᶠ v in cofinite, q v) :
    ForAlmostAllPrimes₂ fun P => ∀ hP, q (ptP k fd P hP).v := by
  have := nf k
  choose p p1 p2 using fun v => @exists_prime_under (ptV k v).P (ptV k v).max
  refine ⟨(Set.Finite.toFinset h).image p, fun P _ o hP => by_contra fun c => ?_⟩
  refine o _ (Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset h).2 c)) (p1 _) ?_
  have := (nat_mem_under k _ _).2 (p2 (ptP k fd P hP).v)
  exact (nat_mem_under k _ _).1 ((ptV k (ptP k fd P hP).v).ov.le this)
lemma ae_ram (N : Fld) (fd : FiniteDimensional ℚ N) : ForAlmostAllPrimes₂ fun P => Ine P ≤ Gal N := by
  obtain ⟨m, m0, h⟩ := ram_finite N
  refine ⟨m.primeFactors, fun P hP o => h P fun c => ?_⟩
  obtain ⟨p, a, d⟩ := exists_prime_mem m0 c
  exact o p a (Nat.prime_of_mem_primeFactors a) d
variable (W : WeilGroupTheorems) (B : Bas) (G' : GlobP0)
include G' in
lemma recs : IsRecs rec' := Classical.epsilon_spec G'.loc.ht
include G' in
lemma rec_iso {ρ ρ' : Rp (GLv (Fin n) x.v)} (h : ρ.Good) (e : IsIsomorphicRep ρ ρ') : rec' x _ ρ = rec' x _ ρ' :=
  ((recs G').1 x).iso _ _ (Equiv.refl _) ρ ρ' h (e.imp fun e he g y => he g y)
include B G'
lemma par_eq {π : Cusp x.k (Fin n)} {ρ} (h : π.IsLoc x.v ρ) : π.par x = rec' x _ ρ :=
  (rec_iso G' h.1 ((B.locF _ n π x.v).2.2.1 ρ h)).symm
theorem parOps : T.ParOps := fun n x π => by
  obtain ⟨a1, -, -, a4, a5, -, a7, -⟩ := B.locF _ n π x.v
  have R := (recs G').1 x
  have tw : ∀ t : ℝ, rec' x _ ((π.loc x.v).tw t) = SymmetricPowerDeduction.Loc.shift t (π.par x) := fun t =>
    ((B.recX x).1 _ _ t a1.1).2.trans (tensor_normCharacter_eq_shift _ t)
  refine ⟨?_, fun χ => ?_, fun t => (par_eq B G' (a5 t)).trans (tw t), ?_, (R.dim _ _ a1.1).trans (Fintype.card_fin n),
    G'.loc.cas x _ _ a1.1, fun y s σ π' e hσ c => ?_⟩
  · let ρ : Rp (GLv (Fin n) x.v) := ⟨(π.loc x.v).Y,
      { toFun := fun g => (π.loc x.v).π (SymplecticTransfer.starGL g)
        map_one' := by rw [show SymplecticTransfer.starGL (1 : GLv (Fin n) x.v) = 1 from Units.ext (by
          simp only [SymplecticTransfer.starGL, inv_one, Units.val_one, transpose_one]
          exact submatrix_one_equiv Fin.revPerm), map_one]
        map_mul' := fun g h => by
          rw [← map_mul]; congr 1; refine Units.ext ?_
          simp only [SymplecticTransfer.starGL, _root_.mul_inv_rev, Units.val_mul, transpose_mul]
          exact (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).symm }⟩
    have h := a7 ρ ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
    rw [par_eq B G' h]
    exact R.dual _ _ _ a1.1 h.1 (G'.loc.gk x n _ ρ a1.1 ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩)
  · rw [par_eq B G' (a4 χ)]
    exact R.tw _ _ _ a1.1 (((B.abs _).2 χ).2 x.v).1
  · rw [← tw]; push_cast; rfl
  · obtain ⟨f, f1, f2, f3⟩ := B.locConj _ _ σ n π π' x.v y.v c fun a => by
      rw [← x.ov, ← y.ov, e]; exact under_tr σ hσ a
    rw [par_eq B G' f3]
    exact (recs G').2 x y s f e f1.continuous (fun a => ⟨σ a, hσ a, f2 a⟩)
      (fun b => ⟨σ.symm b, by rw [← hσ]; simp⟩) _ _ (B.locF _ n π' y.v).1.1
lemma twistedParam_eq_shift_param (π : FC n) (P hP) : π.normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (π.par P hP) :=
  (parOps B G' n (π.pt P hP) π.π).2.2.2.1
lemma sat_eq (π : FC n) {P} (hP) : π.sat P = (sat (π.par P hP)).map
    (· * (GaloisComparison.qq π.k P : ℂ) ^ (((n : ℂ) - 1) / 2)) := by
  rw [FC.sat, dif_pos hP, twistedParam_eq_shift_param B G', sat_shift]
  congr! 3
  push_cast; ring
lemma ae_unr (π : FC n) : ForAlmostAllPrimes₂ fun P => ∀ hP, (π.loc P hP).Sph ∧ Unr (π.par P hP) := by
  refine ae_mono (cof_ae π.fd (q := fun v => ∀ ρ, π.π.IsLoc v ρ → ρ.Sph) (G'.flath _ n π.π).unr)
    fun P _ h hP => ?_
  have := h hP _ (B.locF _ n π.π _).1
  exact ⟨this, (parOps B G' n (π.pt P hP) π.π).2.2.2.2.2.1.1 this⟩
theorem satGal : T.SatGal := by
  have key : ∀ (n : ℕ) (π : FC n), ForAlmostAllPrimes₂ fun P => ∀ hP, (π.loc P hP).Sph ∧ Unr (π.normalizedTwistParameter P hP) ∧
      (π.sat P).card = n ∧ ∀ α ∈ π.sat P, α ≠ 0 := fun n π => ae_mono (ae_unr B G' π) fun P _ h hP => by
    have u : Unr (π.normalizedTwistParameter P hP) := twistedParam_eq_shift_param B G' π P hP ▸ (unr_shift _).2 (h hP).2
    refine ⟨(h hP).1, u, ?_, by rw [FC.sat, dif_pos hP]; exact sat_ne u⟩
    rw [sat_eq B G' π hP, Multiset.card_map, sat_card (h hP).2]
    exact (parOps B G' n (π.pt P hP) π.π).2.2.2.2.1
  refine ⟨key, fun n l _ π ι R hR h => ae_mono (ae_and (ae_and h (key n π)) (ae_l (l := l))) fun P hP h => ?_⟩
  have := wd_frob (x := π.pt P hP) ι h.2 ⟨hR.1.mono inf_le_right, hR.2.mono fun _ h => h.2⟩
    (h.1.1 hP ▸ (h.1.2 hP).2.1)
  rwa [h.1.1 hP, ← show π.sat P = _ from dif_pos hP] at this
omit B G' in
lemma qq_cpow_ne_zero (π : FC n) {P : Ideal Zb} (hP : P.IsMaximal) (z : ℂ) : (GaloisComparison.qq π.k P : ℂ) ^ z ≠ 0 :=
  fun e => q_ne weil (π.pt P hP) ((Complex.cpow_eq_zero_iff _ _).1 e).1
theorem satSMO : T.SatSMO := fun n k fd π π' h => by
  have := nf k
  refine G'.smo k n π π' ?_
  filter_upwards [ae_cof (k := k) (ae_and h (ae_and (ae_unr B G' ⟨k, fd, π⟩) (ae_unr B G' ⟨k, fd, π'⟩)))] with v h
  have hP := (ptV k v).max
  have e := h.1
  rw [sat_eq B G' _ hP, sat_eq B G' _ hP] at e
  have e := unr_ext (h.2.1 hP).2 (h.2.2 hP).2
    (Multiset.map_injective (mul_left_injective₀ (qq_cpow_ne_zero ⟨k, fd, π⟩ hP _)) e)
  have := ((recs G').1 _).inj _ _ _ (B.locF _ n π _).1.1 (B.locF _ n π' _).1.1 e
  exact (HeightOneSpectrum.ext (ptV k v).ov : (ptP k fd _ hP).v = v) ▸ this
omit G' in
include W in
lemma tw_sat {ψ : Par x} (u : Unr ψ) {χ : Gal x.k →* ℂˣ} {η : Hecke x.k} (cχ : Continuous χ) (hη : IsArt χ η)
    (hN : ∀ g : Gal x.k, (g : G) ∈ Ine x.P → χ g = 1) {φ : Gal x.k} (hφ : IsFrob x.k x.P φ) :
    Unr (tenP ψ (parameterOfQuasicharacter x (η.loc x.v))) ∧ sat (tenP ψ (parameterOfQuasicharacter x (η.loc x.v))) = (sat ψ).map (· * (χ φ⁻¹ : ℂ)) := by
  obtain ⟨c1, c2⟩ := ((B.abs _).2 η).2 x.v
  refine unramified_tensor_char u ((W.rc.ch1 _ _).2 ⟨_, c1, rfl⟩) (χ φ⁻¹).ne_zero fun g hg => ?_
  have g2 : g ∈ Gal x.k := ((weil.le _).2 hg).2
  have h3 : ∀ b, IsLocalIdeleAtFinitePlace x.v b (localIdeleEmbedding₂ x.v b) := fun b =>
    ⟨rfl, ev_update_self x.v 1 b.val, fun w hw => ev_update_ne hw 1 b.val⟩
  have h4 := (W.hecke.spec x.k ℂˣ χ cχ).2.2.2 x.v x.P x.max x.ov ⟨g, hg⟩ ⟨g, g2⟩ _ rfl (h3 _)
  have h5 : η.loc x.v (weilReciprocityMap x ⟨g, hg⟩) = χ ⟨g, g2⟩ := (c2 _).trans ((hη _).trans h4)
  rw [chQ, subgroupExtendByZero_of_mem₂ _ hg, h5]
  have := x.fd; have := x.max
  have h1 := frob_dec hφ hg
  generalize deg x.k x.P g = d at h1 ⊢
  have h2 := hN ((φ ^ d)⁻¹ * ⟨g, g2⟩) (by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]; exact mem_inertia_of_mem_localInertiaGroup h1)
  rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at h2
  rw [← h2, map_inv, Units.val_inv_eq_inv_val, _root_.inv_zpow', neg_neg, Units.val_zpow_eq_zpow_val]
include W in
theorem satOps : T.SatOps := fun n k fd π => by
  let _ : NumberField k := { to_finiteDimensional := fd }
  have U' : ∀ π : Cusp k (Fin n), ForAlmostAllPrimes₂ fun P => ∀ hP, (π.loc (ptP k fd P hP).v).Sph ∧
      Unr (Cusp.par (ptP k fd P hP) π) := fun π => ae_unr B G' ⟨k, fd, π⟩
  have U := U' π
  have O := fun P hP => parOps B G' n (ptP k fd P hP) π
  have S : ∀ (π : Cusp k (Fin n)) P hP, FC.sat ⟨k, fd, π⟩ P = (sat (Cusp.par (ptP k fd P hP) π)).map
      (· * (GaloisComparison.qq k P : ℂ) ^ (((n : ℂ) - 1) / 2)) := fun π P hP => sat_eq B G' ⟨k, fd, π⟩ (P := P) hP
  refine ⟨ae_mono U fun P hP u => ?_, fun t => ae_all fun P hP => ?_, fun s σ hσ => ?_,
    fun χ η N fN hN hη => ae_mono (ae_and U (ae_ram N fN)) fun P hP u φ hφ => ?_,
    fun σ π' h => ae_mono U fun P hP u => ?_, fun π' => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩⟩
  · rw [S _ P hP, S _ P hP, (O P hP).1, (unr_dual (u hP).2).2,
      Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun α hα => ?_
    have hn : 0 < n := by
      rw [← (O P hP).2.2.2.2.1, ← sat_card (u hP).2]; exact Multiset.card_pos_iff_exists_mem.2 ⟨α, hα⟩
    have q := qq_cpow_ne_zero ⟨k, fd, π⟩ hP (((n : ℂ) - 1) / 2)
    have : (GaloisComparison.qq k P : ℂ) ^ (n - 1) = (GaloisComparison.qq k P : ℂ) ^ (((n : ℂ) - 1) / 2) * (GaloisComparison.qq k P : ℂ) ^ (((n : ℂ) - 1) / 2) := by
      rw [← Complex.cpow_add _ _ (show (GaloisComparison.qq k P : ℂ) ≠ 0 from q_ne weil (ptP k fd P hP)), ← Complex.cpow_natCast, Nat.cast_pred hn]; simp
    simp only [Function.comp, this] at q ⊢
    field_simp
  · rw [S _ P hP, S _ P hP, (O P hP).2.2.1 t, sat_shift,
      Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ => mul_right_comm _ _ _
  · have c : IsConj σ (π.cj σ) π := by
      have := ((B.conj _ _ σ n).2 π).exists
      rw [Cusp.cj, dif_pos this]; exact this.choose_spec
    refine ae_mono (U' (π.cj σ)) fun P hP u => ?_
    have hQ := smul_max hP s
    have e := (parOps B G' n (ptP k fd P hP) (π.cj σ)).2.2.2.2.2.2 (ptP k fd _ hQ) s σ π rfl hσ c
    rw [S _ P hP, S _ _ hQ, e,
      (unr_tr (x := ptP k fd P hP) (y := ptP k fd _ hQ) rfl (Tr.of σ hσ) (u hP).2).2]
    simp only [(Tr.of σ hσ).qq]
  · have cχ : Continuous χ := continuous_of_continuousAt_one χ (continuousAt_const.congr (f := fun _ => 1) (by
      filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
      exact (hN g hg).symm))
    have := tw_sat W B (x := ptP k fd P hP) (u.1 hP).2 cχ hη (fun g hg => hN g (u.2 hg)) hφ
    rw [S _ P hP, S _ P hP, (O P hP).2.1 η]
    refine (congrArg _ this.2).trans ?_
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ => mul_right_comm _ _ _
  · rw [FC.sat, FC.sat, dif_pos hP, dif_pos hP]
    exact ((B.recX (ptP k fd P hP)).2.2.2 n _ _ σ (B.locF _ n π _).1.1 (u hP).1 (h _)).2.2
  all_goals
    have key : ∀ P hP, Unr (Cusp.par (ptP k fd P hP) π) →
        Unr (resP (ptP k fd P hP) (π'.pt P hP) 1 (Cusp.par (ptP k fd P hP) π)) ∧
        (sat (resP (ptP k fd P hP) (π'.pt P hP) 1 (Cusp.par (ptP k fd P hP) π))).map
          (· * (GaloisComparison.qq π'.k P : ℂ) ^ (((n : ℂ) - 1) / 2)) =
        (FC.sat ⟨k, fd, π⟩ P).map (· ^ relativeResidueDegree₂ k π'.k P) := fun P hP u => by
      have := unr_res (x := ptP k fd P hP) (y := π'.pt P hP) ⟨h.1, rfl⟩ u
      refine ⟨this.1, ?_⟩
      rw [this.2, S _ P hP, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun α _ => ?_
      have := π'.fd
      obtain ⟨f, -, hq⟩ := exists_residueCard_eq_pow₃ h.1 P
      simp only [Function.comp, mul_pow, relativeResidueDegree_eq_of_pow hq, hq]
      rw [show relativeResidueDegree₂ (ptP k fd P hP).k (π'.pt P hP).k (ptP k fd P hP).P = f from relativeResidueDegree_eq_of_pow (k := k) (P := P) hq, Nat.cast_pow,
        ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  · have h2 : ForAlmostAllPrimes₂ fun P => ∀ hP, π'.par P hP = resP (ptP k fd P hP) (π'.pt P hP) 1 (Cusp.par (ptP k fd P hP) π) :=
      h.2.imp fun _ h P _ o hP => h P hP o
    refine ae_mono (ae_and U h2) fun P hP u => ?_
    rw [sat_eq B G' π' hP, u.2 hP, (key P hP (u.1 hP).2).2]
  · obtain ⟨C, hC⟩ := ae_and (ae_and U (ae_unr B G' π')) h.2
    refine ⟨C, fun P hP o => ?_⟩
    obtain ⟨⟨u, u'⟩, e⟩ := hC P hP o
    have := key P hP (u hP).2
    rw [sat_eq B G' π' hP, ← this.2] at e
    exact unr_ext (u' hP).2 this.1 (Multiset.map_injective (mul_left_injective₀ (qq_cpow_ne_zero π' hP _)) e)
end AutomorphicRepresentationsGL.GaloisRepresentationBasics
