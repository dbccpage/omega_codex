import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.GrunwaldWangLayers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LocalCohomology.UnramifiedComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction.TwistAux
open ArtinSoluble ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {H : LimitField p} {S : Set (Place p)} {A : Type} [AddCommGroup A] {u : 𝔾 p → A}
  (unr : ∀ w ∉ S, w.IsFixed → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u (a * j) = u a + u j - u 1)
  (unrL : ∀ w ∉ S, w.IsFixed → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u (j * a) = u j + u a - u 1)

include unr unrL in
theorem u_conj {w₁ w₂ : Place p} (h₁ : w₁ ∉ S) (f₁ : w₁.IsFixed) (h₂ : w₂ ∉ S) (f₂ : w₂.IsFixed) {h j : 𝔾 p}
    (hh : h ∈ H.toSubgroup) (hj : j ∈ w₁.I ⊓ H.toSubgroup) (hj' : h * j * h⁻¹ ∈ w₂.I ⊓ H.toSubgroup) :
    u (h * j * h⁻¹) = u j := by
  have e1 := unr w₁ h₁ f₁ h hh j hj
  have e2 := unrL w₂ h₂ f₂ h hh _ hj'
  rw [show h * j * h⁻¹ * h = h * j by group, e1] at e2
  calc u (h * j * h⁻¹) = (u (h * j * h⁻¹) + u h - u 1) - u h + u 1 := by abel
    _ = (u h + u j - u 1) - u h + u 1 := by rw [← e2]
    _ = u j := by abel

include unr in
theorem chi_mul {w : Place p} (hw : w ∉ S) (fw : w.IsFixed) {j j' : 𝔾 p} (hj : j ∈ w.I ⊓ H.toSubgroup)
    (hj' : j' ∈ w.I ⊓ H.toSubgroup) : u (j * j') - u 1 = (u j - u 1) + (u j' - u 1) := by
  rw [unr w hw fw j hj.2 j' hj']; abel

include unr in
theorem chi_pow {w : Place p} (hw : w ∉ S) (fw : w.IsFixed) {j : 𝔾 p} (hj : j ∈ w.I ⊓ H.toSubgroup) (n : ℕ) :
    u (j ^ n) - u 1 = n • (u j - u 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, chi_mul unr hw fw (Subgroup.pow_mem _ hj n) hj, ih, succ_nsmul]

include unr unrL in
theorem loc_ext (tor : ∀ t : A, p • t = 0) {K₁ : Subgroup (𝔾 p)} (oK₁ : IsOpen (K₁ : Set (𝔾 p)))
    (uK : ∀ a ∈ H, ∀ k ∈ K₁, u (a * k) = u a) (w : Place p) :
    ∃ (e : 𝔾 p → A) (U : OpenNormalSubgroup (𝔾 p)),
      (∀ x ∈ w.D ⊓ H.toSubgroup, ∀ y ∈ w.D ⊓ H.toSubgroup, e (x * y) = e x + e y) ∧
      (∀ x ∈ w.D ⊓ H.toSubgroup, x ∈ U.toSubgroup → e x = 0) ∧
      (w ∉ S → w.IsFixed → ∀ j ∈ w.I ⊓ H.toSubgroup, e j = u j - u 1) := by
  classical
  by_cases hw : w ∉ S ∧ w.IsFixed
  swap
  · obtain ⟨U, -⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := 𝔾 p) isOpen_univ
      (Set.mem_univ 1)
    exact ⟨0, U, fun _ _ _ _ => by simp, fun _ _ _ => rfl, fun a b => absurd ⟨a, b⟩ hw⟩
  obtain ⟨hw, fw⟩ := hw
  set G := w.D ⊓ H.toSubgroup with hG
  set N := w.I ⊓ H.toSubgroup with hN
  have NG : ∀ j ∈ N, j ∈ G := fun j hj => ⟨w.I_le_D hj.1, hj.2⟩
  have χK : ∀ j ∈ K₁, u j = u 1 := fun j hj => by simpa using uK 1 H.one_mem j hj
  have χconj : ∀ d ∈ G, ∀ j ∈ N, d * j * d⁻¹ ∈ N ∧ u (d * j * d⁻¹) = u j := by
    intro d hd j hj
    have m : d * j * d⁻¹ ∈ N := by
      refine ⟨?_, H.toSubgroup.mul_mem (H.toSubgroup.mul_mem hd.2 hj.2) (H.toSubgroup.inv_mem hd.2)⟩
      have hdw : d • w = w := MulAction.mem_stabilizer_iff.1 hd.1
      have e : d⁻¹ * (d * j * d⁻¹) * d = j := by group
      have := (Place.mem_I_smul (w := w) (g := d) (x := d * j * d⁻¹)).2 (by rw [e]; exact hj.1)
      rwa [hdw] at this
    exact ⟨m, u_conj unr unrL hw fw hw fw hd.2 hj m⟩
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob H w
  have φG : φ ∈ G := ⟨hφ.mem_D, hφ.mem⟩
  obtain ⟨f, fI, fφ⟩ := Place.exists_unramChar H w
  obtain ⟨U₀, hU₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oK₁ K₁.one_mem
  haveI : U₀.toSubgroup.Normal := U₀.isNormal'
  have : Finite (𝔾 p ⧸ U₀.toSubgroup) := U₀.toSubgroup.quotient_finite_of_isOpen U₀.isOpen'
  have i0 : U₀.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨a, m', pm', em⟩ := Nat.exists_eq_pow_mul_and_not_dvd i0 p hp.out.ne_one
  have φm : φ ^ (p ^ a * m') ∈ U₀.toSubgroup := em ▸ U₀.toSubgroup.pow_index_mem φ
  obtain ⟨U, hUU₀, hUW⟩ : ∃ U : OpenNormalSubgroup (𝔾 p), ((U : Set (𝔾 p)) ⊆ U₀) ∧
      ∀ x : ↥(w.D ⊓ H.toSubgroup), (x : 𝔾 p) ∈ U.toSubgroup →
        f x ∈ (Ideal.span {(p : ℤ_[p]) ^ a}).toAddSubgroup.toSubgroup := by
    have o : IsOpen (Ideal.span {(p : ℤ_[p]) ^ a} : Set ℤ_[p]) := by
      convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-a : ℤ))
        (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
      ext x; rw [SetLike.mem_coe, ← PadicInt.norm_le_pow_iff_mem_span_pow, mem_closedBall_zero_iff]
    obtain ⟨t, ht, et⟩ := isOpen_induced_iff.1 (o.preimage (continuous_toAdd.comp f.continuous))
    have t1 : (1 : 𝔾 p) ∈ t := by
      have := (Set.ext_iff.1 et 1).2 (by simp)
      exact this
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (ht.inter U₀.isOpen')
      ⟨t1, U₀.one_mem⟩
    exact ⟨U, fun x hx => (hU hx).2, fun x hx => (Set.ext_iff.1 et x).1 (hU hx).1⟩
  have key : ∀ (d : ℤ) (ν v : 𝔾 p), ν ∈ N → v ∈ G → v ∈ U.toSubgroup → φ ^ d = ν * v → u ν = u 1 := by
    intro d ν v hν hvG hvU e
    have hd : ((p : ℤ) ^ a) ∣ d := by
      have h1 : f ⟨φ, φG⟩ ^ d = f ⟨ν, NG ν hν⟩ * f ⟨v, hvG⟩ := by
        rw [← map_zpow, ← map_mul]; congr 1; exact Subtype.ext (by simpa using e)
      rw [fφ _ hφ, fI _ hν.1, one_mul] at h1
      have h2 := hUW ⟨v, hvG⟩ hvU
      rw [← h1] at h2
      have h3 : ((d : ℤ_[p])) ∈ Ideal.span {(p : ℤ_[p]) ^ a} := by
        simpa [toAdd_zpow, zsmul_one] using h2
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_intCast] at h3
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd d (p ^ a)).1 h3
    obtain ⟨d₂, rfl⟩ := hd
    have hνm : ν ^ m' ∈ U₀.toSubgroup := by
      rw [← QuotientGroup.eq_one_iff]
      have e' : ν = φ ^ ((p : ℤ) ^ a * d₂) * v⁻¹ := by rw [e]; group
      have hv1 : ((v : 𝔾 p) : 𝔾 p ⧸ U₀.toSubgroup) = 1 := (QuotientGroup.eq_one_iff v).2 (hUU₀ hvU)
      have e2 : ((p : ℤ) ^ a * d₂ * (m' : ℤ)) = ((p ^ a * m' : ℕ) : ℤ) * d₂ := by push_cast; ring
      rw [e', QuotientGroup.mk_pow, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hv1, inv_one, mul_one,
        ← QuotientGroup.mk_pow, ← zpow_natCast, ← zpow_mul, e2, zpow_mul, zpow_natCast, QuotientGroup.mk_zpow,
        (QuotientGroup.eq_one_iff _).2 φm, one_zpow]
    have h0 : u (ν ^ m') = u 1 := χK _ (hU₀ hνm)
    have hpow := chi_pow unr hw fw hν m'
    rw [h0, sub_self] at hpow
    have c1 := addOrderOf_dvd_of_nsmul_eq_zero (tor (u ν - u 1))
    have c2 := addOrderOf_dvd_of_nsmul_eq_zero hpow.symm
    have cop : Nat.Coprime p m' := (Nat.Prime.coprime_iff_not_dvd hp.out).2 pm'
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left c1 cop) c2
    have h1 : 1 • (u ν - u 1) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 (by rw [this])
    rw [one_nsmul] at h1
    exact sub_eq_zero.1 h1
  have dec : ∀ g ∈ G, ∃ (n : ℤ) (ν v : 𝔾 p), ν ∈ N ∧ v ∈ G ∧ v ∈ U.toSubgroup ∧ g = φ ^ n * ν * v := by
    intro g hg
    obtain ⟨n, ν, v, hν, hvH, hvU, eg⟩ := DiscreteCohomology.frob_decomp (K := ⊤) (H := G) (L := H) (w := w)
      (φ := ⟨φ, Subgroup.mem_top φ⟩) (by rw [top_inf_eq]) hφ U ⟨g, Subgroup.mem_top g⟩ hg
    refine ⟨n, ν, v, ⟨hν.2, hν.1.2⟩, hvH, hvU, ?_⟩
    have := congrArg Subtype.val eg
    simpa using this
  choose! n ν v hν hvG hvU eg using dec
  have wd : ∀ g ∈ G, ∀ (n' : ℤ) (ν' v' : 𝔾 p), ν' ∈ N → v' ∈ G → v' ∈ U.toSubgroup →
      g = φ ^ n' * ν' * v' → u (ν g) - u 1 = u ν' - u 1 := by
    intro g hg n' ν' v' hν' hv'G hv'U e'
    have e0 := eg g hg
    have hνg := hν g hg
    have hvg := hvG g hg
    have hvgU := hvU g hg
    have k := key (-n' + n g) (ν' * (ν g)⁻¹) (ν g * v' * (v g)⁻¹ * (ν g)⁻¹)
      (N.mul_mem hν' (N.inv_mem hνg))
      (G.mul_mem (G.mul_mem (G.mul_mem (NG _ hνg) hv'G) (G.inv_mem hvg)) (G.inv_mem (NG _ hνg)))
      (by
        have := U.isNormal'.conj_mem (v' * (v g)⁻¹) (U.toSubgroup.mul_mem hv'U (U.toSubgroup.inv_mem hvgU)) (ν g)
        simpa [mul_assoc] using this)
      (by
        have eq : φ ^ n g * ν g * v g = φ ^ n' * ν' * v' := e0.symm.trans e'
        have h' : φ ^ n g = φ ^ n' * ν' * v' * (v g)⁻¹ * (ν g)⁻¹ := by rw [← eq]; group
        rw [zpow_add, h']; group)
    have := chi_mul unr hw fw (N.mul_mem hν' (N.inv_mem hνg)) hνg
    rw [show ν' * (ν g)⁻¹ * ν g = ν' by group, k, sub_self, zero_add] at this
    exact this.symm
  refine ⟨fun g => u (ν g) - u 1, U, ?_, ?_, ?_⟩
  · intro x hx y hy
    have ex := eg x hx
    have ey := eg y hy
    have dG : φ ^ (-(n y)) ∈ G := G.zpow_mem φG _
    obtain ⟨c1, c2⟩ := χconj _ dG (ν x) (hν x hx)
    have vU : (ν y)⁻¹ * (φ ^ (-(n y)) * v x * (φ ^ (-(n y)))⁻¹) * ν y * v y ∈ U.toSubgroup := by
      refine U.toSubgroup.mul_mem ?_ (hvU y hy)
      have i1 := U.isNormal'.conj_mem _ (hvU x hx) (φ ^ (-(n y)))
      have i2 := U.isNormal'.conj_mem _ i1 (ν y)⁻¹
      simpa using i2
    have vG : (ν y)⁻¹ * (φ ^ (-(n y)) * v x * (φ ^ (-(n y)))⁻¹) * ν y * v y ∈ G :=
      G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem (NG _ (hν y hy)))
        (G.mul_mem (G.mul_mem dG (hvG x hx)) (G.inv_mem dG))) (NG _ (hν y hy))) (hvG y hy)
    have w1 := wd (x * y) (G.mul_mem hx hy) (n x + n y) (φ ^ (-(n y)) * ν x * (φ ^ (-(n y)))⁻¹ * ν y)
      ((ν y)⁻¹ * (φ ^ (-(n y)) * v x * (φ ^ (-(n y)))⁻¹) * ν y * v y)
      (N.mul_mem c1 (hν y hy)) vG vU (by rw [zpow_add]; (conv_lhs => rw [ex, ey]); group)
    show u (ν (x * y)) - u 1 = (u (ν x) - u 1) + (u (ν y) - u 1)
    rw [w1, chi_mul unr hw fw c1 (hν y hy), c2]
  · intro x hx hxU
    have := wd x hx 0 1 x N.one_mem hx hxU (by simp)
    show u (ν x) - u 1 = 0
    rw [this, sub_self]
  · intro _ _ j hj
    have := wd j (NG j hj) 0 j 1 hj G.one_mem U.toSubgroup.one_mem (by simp)
    exact this
end

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction.TwistAux
