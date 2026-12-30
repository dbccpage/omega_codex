import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.SmallExtensions
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Mathlib.Algebra.DualNumber
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}

theorem conj_ex (h : CM F L) : ∃ c ∈ Gal F, c ∉ Gal L ∧ c * c = 1 := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  refine ⟨c, mem_Gal.2 fun x hx => φ.injective ?_, h.cx c ⟨φ, hc⟩, ?_⟩
  · have := h.tr.1; have := nf F; have := h.tr.2
    rw [hc]
    exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1
      (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap F Qb)))) ⟨x, hx⟩
  · ext x; apply φ.injective; simp [hc]
theorem nml (h : CM F L) {s g : G} (hs : s ∈ Gal F) (hg : g ∈ Gal L) : s * g * s⁻¹ ∈ Gal L := by
  by_cases e : s ∈ Gal L
  · exact mul_mem (mul_mem e hg) (inv_mem e)
  · exact h.two _ (mul_mem hs (Gal_anti h.le hg)) _ (inv_mem hs)
      (fun e' => e ((mul_mem_cancel_right hg).1 e')) (fun e' => e (inv_mem_iff.1 e'))

open Classical in
noncomputable def ext {Γ : Type} [Group Γ] (L : Fld) (c : G) (j : Γ) (t : G → Γ) (g : G) : Γ :=
  if g ∈ Gal L then t g else t (g * c) * j
theorem ext_hom {Γ : Type} [Group Γ] (h : CM F L) {c : G} (hc : c ∈ Gal F) (hc' : c ∉ Gal L)
    (cc : c * c = 1) {j : Γ} (jj : j * j = 1) {t : G → Γ} (ht : IsHom (Gal L) t)
    (hj : ∀ g ∈ Gal L, j * t g * j⁻¹ = t (c * g * c⁻¹)) : IsHom (Gal F) (ext L c j t) := by
  intro g hg g' hg'
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left cc
  have ji : j⁻¹ = j := inv_eq_of_mul_eq_one_left jj
  by_cases e : g ∈ Gal L <;> by_cases e' : g' ∈ Gal L
  · simp [ext, e, e', mul_mem e e', ht g e g' e']
  · simp [ext, e, e', mul_mem_cancel_left e, mul_assoc, ht g e _ (h.two _ hg' _ hc e' hc')]
  · have : g * g' * c = g * c * (c * g' * c⁻¹) := by
      rw [ci]; simp only [← mul_assoc]; rw [mul_assoc g c, cc, mul_one]
    simp only [ext, e, e', mul_mem_cancel_right e', if_true, if_false]
    rw [this, ht _ (h.two _ hg _ hc e hc') _ (nml h hc e'), ← hj _ e']; group
  · have : g * g' = g * c * (c * (g' * c) * c⁻¹) := by
      simp only [← mul_assoc]; rw [mul_assoc g c, cc, mul_one, mul_inv_cancel_right]
    have h2 := h.two _ hg' _ hc e' hc'
    simp only [ext, e, e', h.two _ hg _ hg' e e', if_true, if_false]
    rw [this, ht _ (h.two _ hg _ hc e hc') _ (nml h hc h2), ← hj _ h2, ji]; group
theorem smooth_of_smooth_pair {H : Subgroup G} {Q Q' Q'' : Type} [_root_.One Q] [_root_.One Q'] [_root_.One Q''] {f : G → Q} {f' : G → Q'}
    {f'' : G → Q''} {H' H'' : Subgroup G} (h : Sm H f) (h' : Sm H' f')
    (e : ∀ g ∈ H'', (g ∈ H → f g = 1) → (g ∈ H' → f' g = 1) → f'' g = 1) : Sm H'' f'' := by
  obtain ⟨N, fN, hN⟩ := h
  obtain ⟨N', fN', hN'⟩ := h'
  exact ⟨N ⊔ N', inferInstance, fun g hg h2 => e g hg (fun x => hN g x (Gal_anti le_sup_left h2))
    fun x => hN' g x (Gal_anti le_sup_right h2)⟩
open Classical in
theorem smooth_indicator_gal (h : CM F L) : Sm ⊤ fun g => if g ∈ Gal L then (1 : ℕ) else 0 :=
  ⟨L, h.fd, fun _ _ hg => if_pos hg⟩
theorem smooth_gal_of_smooth_gal_cm (h : CM F L) {Q Q' : Type} [_root_.One Q] [_root_.One Q'] {f : G → Q} {f' : G → Q'} (hf : Sm (Gal L) f)
    (e : ∀ g ∈ Gal L, f g = 1 → f' g = 1) : Sm (Gal F) f' :=
  smooth_of_smooth_pair hf (smooth_indicator_gal h) fun g _ h1 h2 => by
    have : g ∈ Gal L := by by_contra h3; simpa [h3] using h2 trivial
    exact e g this (h1 this)

noncomputable def eU (E : Cf l) : G →* (OE E)ˣ := MonoidHom.toHomUnits
  ⟨⟨integralCyclotomicChar E, Subtype.ext B.eps_one⟩, fun g h => Subtype.ext (B.eps_mul g h)⟩
noncomputable def chi (E : Cf l) (a : ℕ) (A : Type) [CommRing A] [Algebra (OE E) A] : G →* Aˣ :=
  (Units.map (algebraMap (OE E) A).toMonoidHom).comp ((powMonoidHom (a / 2)).comp (eU E))
section
variable {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B]
theorem chi_val (g : G) : (chi E a A g).val = algebraMap _ _ (integralCyclotomicChar E g) ^ (a / 2) := map_pow (algebraMap _ A) _ _
theorem chi_sq (h : Odd a) (g : G) :
    (chi E a A g).val * (chi E a A g).val = algebraMap _ _ (integralCyclotomicChar E g) ^ (a - 1) := by
  rw [chi_val, ← pow_add]; congr 1; obtain ⟨n, rfl⟩ := h; omega
theorem chi_eq_one_of_mem_inertia {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) :
    chi E a A g = 1 := Units.ext (by
  rw [chi_val, show integralCyclotomicChar E g = 1 from Subtype.ext (B.cyclotomicChar_eq_one_of_mem_inertia hP hl hg)]; simp)
theorem smooth_chi {N : ℕ} (h : (l : A) ^ N = 0) : Sm ⊤ (chi E a A) := by
  have h0 : (l : Ql l) ^ N ≠ 0 := pow_ne_zero _ l_ne
  have := (B.eps_cont (l := l)).continuousAt.preimage_mem_nhds
    (Metric.closedBall_mem_nhds (eps l 1) (norm_pos_iff.2 h0))
  obtain ⟨K, fd, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 this
  refine ⟨K, fd, fun g _ hg => Units.ext ?_⟩
  have h1 := hK hg
  rw [Set.mem_preimage, mem_closedBall_iff_norm, B.eps_one] at h1
  obtain ⟨c, hc⟩ := dvd_of_norm (a := (l : OE E) ^ N) (b := integralCyclotomicChar E g - 1) (by simpa using h0)
    (by simpa [integralCyclotomicChar] using h1)
  rw [chi_val, sub_eq_iff_eq_add.1 hc]; simp [h]
abbrev sc : Aˣ →* GL (Fin a) A := Matrix.GeneralLinearGroup.scalar (Fin a)
theorem sc_mul (x : Aˣ) (g : GL (Fin a) A) : (sc x * g).val = x.val • g.val := by
  simp [sc, Matrix.GeneralLinearGroup.scalar, Matrix.smul_eq_diagonal_mul]
theorem sc_comm (x : Aˣ) (g : GL (Fin a) A) : g * sc x = sc x * g := Units.ext (by
  rw [sc_mul]; simp [sc, Matrix.GeneralLinearGroup.scalar, Matrix.smul_eq_mul_diagonal])
noncomputable def tw (ψ : G →* Aˣ) (r : Rep a A) : Rep a A := fun g => sc (ψ g) * r g
theorem tw_val (ψ : G →* Aˣ) (r : Rep a A) (g) : (tw ψ r g).val = (ψ g).val • (r g).val := sc_mul _ _
theorem tw_tw (ψ : G →* Aˣ) (r : Rep a A) : tw ψ (tw ψ⁻¹ r) = r := by ext1 g; simp [tw]
theorem tw_tw' (ψ : G →* Aˣ) (r : Rep a A) : tw ψ⁻¹ (tw ψ r) = r := by ext1 g; simp [tw]
theorem tw_hom (ψ : G →* Aˣ) {r : Rep a A} {H} (h : IsHom H r) : IsHom H (tw ψ r) := fun x hx y hy => by
  simp only [tw, h x hx y hy, map_mul, mul_assoc]
  rw [← mul_assoc (r x), sc_comm, mul_assoc]
theorem smooth_twist {ψ : G →* Aˣ} (h' : Sm ⊤ ψ) {r : Rep a A} {H} (h : Sm H r) : Sm H (tw ψ r) :=
  smooth_of_smooth_pair h h' fun g hg h1 h2 => by simp [tw, h1 hg, h2 trivial]
theorem smooth_inv_character {ψ : G →* Aˣ} (h' : Sm ⊤ ψ) : Sm ⊤ (ψ⁻¹ : G →* Aˣ) :=
  smooth_of_smooth_pair h' h' fun g hg h1 _ => by simp [h1 hg]
theorem gm_tw (f : A →ₐ[OE E] B) (r : Rep a A) (g) :
    gm (f : A →+* B) (tw (chi E a A) r g) = tw (chi E a B) (push (f : A →+* B) r) g := by
  ext i j
  change f ((tw (chi E a A) r g).val i j) = _
  simp [tw_val, chi_val, push_val]
theorem pol_iff (h : Odd a) (r : Rep a A) : Pol F L (fun g => algebraMap _ A (integralCyclotomicChar E g)) r ↔
    ∀ s ∈ Gal F, s ∉ Gal L → ∀ g ∈ Gal L,
      (tw (chi E a A) r (s * g * s⁻¹)).val.trace = (tw (chi E a A) r g⁻¹).val.trace := by
  refine forall₅_congr fun s _ _ g _ => ?_
  have : chi E a A (s * g * s⁻¹) = chi E a A g := by simp
  rw [tw_val, tw_val, this, map_inv, Matrix.trace_smul, Matrix.trace_smul, ← chi_sq h, smul_eq_mul,
    smul_eq_mul, Units.eq_inv_mul_iff_mul_eq, mul_assoc]
end

noncomputable def fac (D : Ad E F L ρb) {R : Type} [CommRing R] (f : R →+* kl l)
    (h : ∀ x, f x ∈ D.ι.range) : R →+* D.k :=
  (RingEquiv.ofBijective D.ι.rangeRestrict ⟨fun _ _ e => D.ι.injective (congrArg Subtype.val e),
    D.ι.rangeRestrict_surjective⟩).symm.toRingHom.comp (f.codRestrict _ h)
theorem ι_fac (D : Ad E F L ρb) {R : Type} [CommRing R] (f : R →+* kl l) (h x) :
    D.ι (fac D f h x) = f x :=
  congrArg Subtype.val ((RingEquiv.ofBijective D.ι.rangeRestrict ⟨fun _ _ e => D.ι.injective
    (congrArg Subtype.val e), D.ι.rangeRestrict_surjective⟩).apply_symm_apply (f.codRestrict _ h x))
noncomputable instance (D : Ad E F L ρb) : Algebra (OE E) D.k :=
  (fac D (rs E) fun x => D.rng ▸ ⟨x, rfl⟩).toAlgebra
theorem ι_alg (D : Ad E F L ρb) (o : OE E) : D.ι (algebraMap _ _ o) = rs E o := ι_fac _ _ _ _
theorem alg_surj (D : Ad E F L ρb) : Function.Surjective (algebraMap (OE E) D.k) := fun x => by
  obtain ⟨o, ho⟩ : D.ι x ∈ (rs E).range := D.rng ▸ ⟨x, rfl⟩
  exact ⟨o, D.ι.injective (by rw [ι_alg, ho])⟩
noncomputable def res (D : Ad E F L ρb) (A : CompleteNoetherianLocalAlgebra E) : A.R →ₐ[OE E] D.k :=
  ⟨fac D (rr A) fun x => by
    obtain ⟨o, ho⟩ := A.res x
    exact D.rng ▸ ⟨o, ((residueMap_eq_iff_sub_mem_maximalIdeal A).2 ho).symm⟩,
   fun o => D.ι.injective (by rw [ι_alg, ← residueMap_algebraMap₃ A]; exact ι_fac _ _ _ _)⟩
variable (D : Ad E F L ρb)
theorem ι_res (A : CompleteNoetherianLocalAlgebra E) (x) : D.ι (res D A x) = rr A x := ι_fac _ _ _ _
theorem res_zero {A : CompleteNoetherianLocalAlgebra E} {x} : res D A x = 0 ↔ x ∈ maximalIdeal A.R := by
  rw [← ker_residueMap, RingHom.mem_ker, ← ι_res D, map_eq_zero D.ι]
theorem res_map {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (x) : res D B (f x) = res D A x :=
  D.ι.injective (by rw [ι_res, ι_res, residueMap_algHom₂])
theorem res_surj (A : CompleteNoetherianLocalAlgebra E) : Function.Surjective (res D A) := fun x =>
  let ⟨o, ho⟩ := alg_surj D x; ⟨algebraMap _ _ o, by rw [AlgHom.commutes, ho]⟩
noncomputable abbrev rg (A : CompleteNoetherianLocalAlgebra E) : GL (Fin a) A.R →* GL (Fin a) D.k := gm (res D A : A.R →+* D.k)
theorem rg_eq_iff (A : CompleteNoetherianLocalAlgebra E) (u : GL (Fin a) A.R) (v) : rg D A u = v ↔ gm (rr A) u = gm D.ι v := by
  rw [← (map_inj D.ι.injective).eq_iff]
  have : gm (rr A) u = gm D.ι (rg D A u) := by ext i j; exact (ι_res D A _).symm
  rw [this]
theorem one_iff {A : CompleteNoetherianLocalAlgebra E} {u : GL (Fin a) A.R} : One A u ↔ rg D A u = 1 := by
  rw [← map_one (rg D A), ← cong_iff]
  exact forall₂_congr fun i j => (res_zero D).symm
theorem rg_gm_algHom {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (u : GL (Fin a) A.R) :
    rg D B (gm (f : A.R →+* B.R) u) = rg D A u := by ext i j; exact res_map D f _
theorem GL_surj {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (hf : Function.Surjective f) :
    Function.Surjective (gm (a := a) (f : A.R →+* B.R)) := fun v => by
  choose m hm using fun i j => hf (v.val i j)
  obtain ⟨u, hu⟩ := GL_lift A (Matrix.of m) (gm (rr B) v) fun i j => by
    rw [Matrix.of_apply, ← residueMap_algHom₂ f, hm]; rfl
  exact ⟨u, by ext i j; change f (u.val i j) = _; rw [hu]; exact hm i j⟩
theorem lift_red {A : CompleteNoetherianLocalAlgebra E} {H} (hH : H ≤ Gal L) {r : Rep a A.R}
    (h : IsLift E H ρb (maximalIdeal A.R) r) {g} (hg : g ∈ H) : rg D A (r g) = D.ρ g :=
  (rg_eq_iff D A _ _).2 (((red_iff A _ _).1 (h.red g hg)).trans (D.ρ_eq g (hH hg)).symm)
theorem lift_of {A : CompleteNoetherianLocalAlgebra E} {H} (hH : H ≤ Gal L) {r : Rep a A.R} (h1 : IsHom H r) (h2 : Sm H r)
    (h3 : ∀ g ∈ H, rg D A (r g) = D.ρ g) : IsLift E H ρb (maximalIdeal A.R) r :=
  ⟨h1, continuous_rep_of_smooth h2, fun g hg => (red_iff A _ _).2
    (((rg_eq_iff D A _ _).1 (h3 g hg)).trans (D.ρ_eq g (hH hg)))⟩
end PolarisedDeformation.df4
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} (D : Ad E F L ρb)

theorem smooth_conj₂ {H : Subgroup G} {Q : Type} [_root_.One Q] {f : G → Q} (h : Sm H f) (c : G)
    (hc : ∀ g ∈ H, c * g * c⁻¹ ∈ H) : Sm H fun g => f (c * g * c⁻¹) := by
  obtain ⟨N, fN, hN⟩ := h
  refine ⟨N.map (c⁻¹ : G).toAlgHom, (N.equivMap _).toLinearEquiv.finiteDimensional,
    fun g hg h2 => hN _ (hc g hg) (mem_Gal.2 fun x hx => ?_)⟩
  have : g (c⁻¹ x) = c⁻¹ x := mem_Gal.1 h2 _ ⟨x, hx, rfl⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

theorem lam_k (o : OE E) (h : ‖(o : Ql l)‖ < 1) : algebraMap _ D.k o = 0 :=
  D.ι.injective (by rw [ι_alg, map_zero, residue_eq_zero_iff_norm_lt_one₃.2 h])
noncomputable def ResidueFieldObject : CompleteNoetherianLocalAlgebra E := artinianCompleteLocal (B := D.k) (𝔟 := ⊥) (N := 1) (pow_one _) (lam_k D)
  fun r => let ⟨o, ho⟩ := alg_surj D r; ⟨o, by simp [ho]⟩
theorem maximalIdeal_Kc_pow_one_eq_bot : maximalIdeal (ResidueFieldObject D).R ^ 1 = ⊥ := (pow_one _).trans (artinianCompleteLocal_max _ _ _)
theorem res_K (x : D.k) : res D (ResidueFieldObject D) x = x := by
  obtain ⟨o, rfl⟩ := alg_surj D x
  exact (res D (ResidueFieldObject D)).commutes o
theorem rg_residueFieldObject (u : GL (Fin a) D.k) : rg D (ResidueFieldObject D) u = u := by ext i j; exact res_K D _
theorem ρ_hom (hR : Res F L T E ρb) : IsHom (Gal L) D.ρ := IsHom.of_push D.ι.injective hR.ovr.1 D.ρ_eq
theorem ρ_one {g} (hg : g ∈ Gal L) (h : ρb g = 1) : D.ρ g = 1 :=
  map_inj D.ι.injective ((D.ρ_eq g hg).trans (h.trans (map_one _).symm))
theorem smooth_rho₃ (hR : Res F L T E ρb) : Sm (Gal L) D.ρ :=
  smooth_of_smooth_pair hR.ovr.2.1 hR.ovr.2.1 fun _ hg h _ => ρ_one D hg (h hg)
theorem K_lift (hR : Res F L T E ρb) {H} (hH : H ≤ Gal L) :
    IsLift E H ρb (maximalIdeal (ResidueFieldObject D).R) (A := (ResidueFieldObject D).R) D.ρ :=
  lift_of D hH (fun x hx y hy => ρ_hom D hR x (hH hx) y (hH hy))
    (smooth_of_smooth_pair (smooth_rho₃ D hR) (smooth_rho₃ D hR) fun _ hg h _ => h (hH hg)) fun _ _ => rg_residueFieldObject D _
theorem e_eq (g : G) : D.e g = algebraMap _ _ (integralCyclotomicChar E g) := D.ι.injective (by rw [D.e_eq, ι_alg])
theorem K_pol (hR : Res F L T E ρb) : Pol F L (fun g => algebraMap _ D.k (integralCyclotomicChar E g)) D.ρ :=
  fun s hs hs' g hg => D.ι.injective (by
    have := hR.pol s hs hs' g hg
    rw [← D.ρ_eq _ (nml hR.cm hs hg), ← D.ρ_eq _ (inv_mem hg)] at this
    rw [map_mul, map_pow, ι_alg, AddMonoidHom.map_trace D.ι, AddMonoidHom.map_trace D.ι]
    exact this)
theorem irr_gal_of_res (hR : Res F L T E ρb) : Irr (Gal L) ρb := fun V h => hR.irr V fun g hg => h g hg.1
theorem schur_k (hS : PolarisedDeformation.D.Schur) (hR : Res F L T E ρb) (X : Matrix (Fin a) (Fin a) D.k)
    (h : ∀ g ∈ Gal L ⊓ Gal (cyc l), D.ad g X = X) : ∃ c : D.k, X = c • 1 := by
  obtain ⟨c, hc⟩ := (hS l a E _ ρb (ResidueFieldObject D) D.ρ hR.fd hR.odd.pos hR.irr (K_lift D hR inf_le_left)).1 X
    fun g hg => by
      have := h g hg
      rw [D.inn g hg.1, Units.mul_inv_eq_iff_eq_mul] at this
      exact this.symm
  exact ⟨c, hc.trans (Matrix.smul_one_eq_diagonal c).symm⟩
theorem l_pow {A : CompleteNoetherianLocalAlgebra E} {N} (hN : maximalIdeal A.R ^ N = ⊥) : (l : A.R) ^ N = 0 := by
  simpa [hN] using Ideal.pow_mem_pow (l_mem A) N
theorem rg_twist_chi (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R) {g} (h : rg D A (r g) = D.ρ g) :
    rg D A (tw (chi E a _) r g) = tw (chi E a _) D.ρ g := by
  rw [gm_tw, tw, tw, ← h]; rfl
theorem twist_cj_apply {A : Type} [CommRing A] (ψ : G →* Aˣ) (β : GL (Fin a) A) (r : Rep a A) (g) :
    tw ψ (cj β r) g = β * tw ψ r g * β⁻¹ := by
  simp only [tw, cj, ← mul_assoc, sc_comm]

theorem symm_of {A : Type} [CommRing A] (ha : Odd a) (X : GL (Fin a) A) (μ : A)
    (h : (X * θ X).val = Matrix.scalar _ μ) : X * θ X = 1 := by
  have h1 : X.val = μ • X.valᵀ := by
    rw [Matrix.smul_eq_diagonal_mul, ← θ_inv, Units.eq_mul_inv_iff_mul_eq]; exact h
  have h2 : X.val = (μ * μ) • X.val := by
    have := congrArg Matrix.transpose h1
    rw [Matrix.transpose_smul, Matrix.transpose_transpose] at this
    rw [mul_smul, ← this, ← h1]
  have h3 : μ * μ = 1 := by
    have := congrArg (fun Y => (Y * X⁻¹.val) ⟨0, ha.pos⟩ ⟨0, ha.pos⟩) h2
    simpa [-Matrix.coe_units_inv] using this.symm
  have h4 : μ ^ a = 1 := by
    have := congrArg Matrix.det h1
    rw [Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin] at this
    exact ((Matrix.isUnits_det_units X).mul_eq_right.1 this.symm)
  obtain ⟨n, rfl⟩ := ha
  rw [pow_succ, pow_mul, sq, h3, one_pow, one_mul] at h4
  exact Units.ext (by rw [h, h4, map_one]; rfl)

theorem key (hS : PolarisedDeformation.D.Schur) (hR : Res F L T E ρb) {c : G} (hc : c ∈ Gal F) (hc' : c ∉ Gal L)
    (cc : c * c = 1) (X : GL (Fin a) D.k) (hX : ∀ g ∈ Gal L,
      X * θ (tw (chi E a _) D.ρ g) * X⁻¹ = tw (chi E a _) D.ρ (c * g * c⁻¹))
    (A : CompleteNoetherianLocalAlgebra E) {N} (hN : maximalIdeal A.R ^ N = ⊥) {r : Rep a A.R}
    (hr : IsLift E (Gal L) ρb (maximalIdeal A.R) r)
    (hp : Pol F L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r) : ∃ Y, rg D A Y = X ∧ Y * θ Y = 1 ∧
      ∀ g ∈ Gal L, Y * θ (tw (chi E a _) r g) * Y⁻¹ = tw (chi E a _) r (c * g * c⁻¹) := by
  obtain ⟨Y, hY⟩ : ∃ Y, rg D A Y = X := GL_surj (B := ResidueFieldObject D) (res D A) (res_surj D A) X
  have c2 : ∀ g, c * (c * g * c⁻¹) * c⁻¹ = g := fun g => by
    rw [inv_eq_of_mul_eq_one_left cc, ← mul_assoc, ← mul_assoc, cc, one_mul, mul_assoc, cc, mul_one]
  set t := tw (chi E a _) r with ht
  have th : IsHom (Gal L) t := tw_hom _ hr.hom
  have cs := smooth_chi (E := E) (a := a) (l_pow hN)
  let t' : Rep a A.R := fun g => Y * θ (t (c * g * c⁻¹)) * Y⁻¹
  have n := fun g => nml hR.cm (g := g) hc
  have hl : IsLift E (Gal L) ρb (maximalIdeal A.R) (tw (chi E a _)⁻¹ t') := by
    refine lift_of D le_rfl (tw_hom _ fun x hx y hy => ?_) (smooth_twist (smooth_inv_character cs) ?_) fun g hg => ?_
    · simp only [t']
      rw [show c * (x * y) * c⁻¹ = c * x * c⁻¹ * (c * y * c⁻¹) by group, th _ (n x hx) _ (n y hy),
        map_mul]; group
    · have := smooth_conj₂ (smooth_twist cs (sm_of_cont_of_pow_eq_bot hN hr.cont)) c n
      exact smooth_of_smooth_pair this this fun g hg h _ => by simp [t', ht, h hg]
    · have e1 : rg D A (t' g) = tw (chi E a _) D.ρ g := by
        simp only [t', map_mul, map_inv, hY]
        rw [show rg D A (θ _) = θ (rg D A _) from rfl, rg_twist_chi D A r (lift_red D le_rfl hr (n g hg)),
          hX _ (n g hg), c2]
      have e2 := gm_tw (res D A) (tw (chi E a _)⁻¹ t') g
      rw [tw_tw] at e2
      exact mul_left_cancel (e2.symm.trans e1)
  have S := hS l a E _ ρb A r hR.fd hR.odd.pos (irr_gal_of_res hR) hr
  obtain ⟨β, hβ, h2⟩ := S.2.2 _ hl fun g hg => by
    have := (pol_iff hR.odd r).1 hp c hc hc' _ (inv_mem hg)
    rw [inv_inv, show c * g⁻¹ * c⁻¹ = (c * g * c⁻¹)⁻¹ by group, ← ht, LocalLiftingRing.IsHom.inv th (n g hg)] at this
    conv_rhs => rw [← tw_tw' (chi E a _) r]
    rw [tw_val, tw_val, Matrix.trace_smul, Matrix.trace_smul, ← ht, ← this]
    simp only [t', Units.val_mul]
    rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul, θ_val, Matrix.trace_transpose]
  have h3 : ∀ g ∈ Gal L, β⁻¹ * Y * θ (t g) * (β⁻¹ * Y)⁻¹ = t (c * g * c⁻¹) := fun g hg => by
    have e : t' (c * g * c⁻¹) = β * t (c * g * c⁻¹) * β⁻¹ := by
      rw [← twist_cj_apply, ← tw_tw (chi E a _) t', tw, h2 _ (n g hg)]; rfl
    simp only [t', c2] at e
    rw [← mul_left_inj β⁻¹, ← mul_right_inj β, ← mul_assoc β (t _), ← e]; group
  refine ⟨β⁻¹ * Y, by rw [map_mul, map_inv, (one_iff D).1 hβ, hY, inv_one, one_mul], ?_, h3⟩
  generalize β⁻¹ * Y = Z at h3
  obtain ⟨μ, hμ⟩ := S.1 (Z * θ Z).val fun g hg => by
    have e := h3 _ (n g hg)
    rw [c2, ← h3 g hg, map_mul, map_mul, θθ, map_inv] at e
    have e2 : Z * θ Z * t g = t g * (Z * θ Z) := by
      conv_rhs => rw [← e]
      group
    rw [ht, tw, ← mul_assoc, sc_comm, mul_assoc (sc _), mul_assoc (sc _), mul_right_inj] at e2
    exact congrArg Units.val e2
  exact symm_of hR.odd Z μ hμ

structure Bar where
  σ : G → GLSemidirectTwo a D.k
  ad : ∀ g ∈ Gal F, ∀ X, D.ad g X = SemidirectAdjointAction (σ g) X
  out : ∀ g ∈ Gal F, g ∉ Gal L → (σ g).b = true
  ext : ∀ (A : CompleteNoetherianLocalAlgebra E) (N : ℕ) (r : Rep a A.R), maximalIdeal A.R ^ N = ⊥ →
    IsLift E (Gal L) ρb (maximalIdeal A.R) r → Pol F L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
    ∃ s : G → GLSemidirectTwo a A.R, IsHom (Gal F) s ∧ Sm (Gal F) s ∧
      (∀ g ∈ Gal L, s g = inc (tw (chi E a _) r g)) ∧
      ∀ g ∈ Gal F, GLSemidirectTwo.map (res D A : A.R →+* D.k) (s g) = σ g

theorem bar_ex (hS : PolarisedDeformation.D.Schur) (hR : Res F L T E ρb) (hA : IsHom (Gal F) D.ad) : Nonempty (Bar D) := by
  obtain ⟨c, hc, hc', cc⟩ := conj_ex hR.cm
  obtain ⟨X, h1, h2⟩ := D.out c hc hc'
  have hX : ∀ g ∈ Gal L, X * θ (tw (chi E a _) D.ρ g) * X⁻¹ = tw (chi E a _) D.ρ (c * g * c⁻¹) := by
    intro g hg
    rw [mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq]
    refine Units.ext ?_
    have : chi E a D.k (c * g * c⁻¹) = chi E a D.k g := by simp
    rw [Units.val_mul, Units.val_mul, θ_inv, tw_val, tw_val, this, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, chi_sq hR.odd, ← e_eq, h1 g hg]
  have hL : ∀ g ∈ Gal L, ∀ Z, D.ad g Z = SemidirectAdjointAction (inc (tw (chi E a _) D.ρ g)) Z := fun g hg Z => by
    rw [D.inn g hg]
    change _ = (tw _ _ g).val * Z * (sc _ * D.ρ g)⁻¹.val
    rw [← sc_comm, mul_inv_rev, ← map_inv, sc_mul, tw_val, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul]
  refine ⟨⟨ext L c ⟨X, true⟩ fun g => inc (tw (chi E a _) D.ρ g), fun g hg Z => ?_,
    fun g _ hg => by simp only [ext, hg, if_false]; rfl, fun A N r hN hr hp => ?_⟩⟩
  · by_cases e : g ∈ Gal L
    · simp only [ext, e, if_true, hL g e]
    · have e' := hR.cm.two _ hg _ hc e hc'
      simp only [ext, e, if_false, AG_mul_apply, ← hL _ e']
      conv_lhs => rw [← mul_one g, ← cc, ← mul_assoc, hA _ (mul_mem hg hc) _ hc]
      rw [LinearEquiv.mul_apply, h2]
      simp [SemidirectAdjointAction, sg]
  · obtain ⟨Y, y1, y2, y3⟩ := key D hS hR hc hc' cc X hX A hN hr hp
    refine ⟨ext L c ⟨Y, true⟩ fun g => inc (tw (chi E a _) r g), ext_hom hR.cm hc hc' cc
      (GLSemidirectTwo.ext y2 rfl) (fun x hx y hy => by rw [tw_hom _ hr.hom x hx y hy, map_mul])
      fun g hg => by rw [jconj, y3 g hg], ?_, fun g hg => by simp only [ext, hg, if_true],
      fun g hg => ?_⟩
    · exact smooth_gal_of_smooth_gal_cm hR.cm (smooth_twist (smooth_chi (a := a) (E := E) (l_pow hN)) (sm_of_cont_of_pow_eq_bot hN hr.cont))
        fun g hg h => by simp only [ext, hg, if_true, h, map_one]
    · by_cases e : g ∈ Gal L
      · simp only [ext, e, if_true, map_inc, rg_twist_chi D A r (lift_red D le_rfl hr e)]
      · simp only [ext, e, if_false, map_mul, map_inc,
          rg_twist_chi D A r (lift_red D le_rfl hr (hR.cm.two _ hg _ hc e hc')), ← y1]
        rfl
end PolarisedDeformation.df4
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} {D : Ad E F L ρb}

theorem Bar.base (B : Bar D) (hR : Res F L T E ρb) : IsHom (Gal F) B.σ ∧ Sm (Gal F) B.σ ∧
    ∀ g ∈ Gal L, B.σ g = inc (tw (chi E a _) D.ρ g) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := B.ext (ResidueFieldObject D) 1 D.ρ (maximalIdeal_Kc_pow_one_eq_bot D) (K_lift D hR le_rfl) (K_pol D hR)
  have : ∀ g ∈ Gal F, B.σ g = s g := fun g hg => (h4 g hg).symm.trans (GLSemidirectTwo.ext (rg_residueFieldObject D _) rfl)
  exact ⟨fun x hx y hy => by rw [this _ (mul_mem hx hy), this x hx, this y hy]; exact h1 x hx y hy,
    smooth_of_smooth_pair h2 h2 fun g hg h _ => (this g hg).trans (h hg),
    fun g hg => (this g (Gal_anti hR.cm.le hg)).trans (h3 g hg)⟩
theorem ρ_unr (hR : Res F L T E ρb) {P : Ideal Zb} (hP : P.IsMaximal) (ho : GreenbergWilesCohomology.Out F T P) {g}
    (hg : g ∈ Ine P ⊓ Gal L) : D.ρ g = 1 := ρ_one D hg.2 (hR.unr P hP ho (fun i => i.elim0) g hg)

theorem exists_globalLift_of_hom (B : Bar D) (hR : Res F L T E ρb) (A : CompleteNoetherianLocalAlgebra E) {N} (hN : maximalIdeal A.R ^ N = ⊥)
    {s : G → GLSemidirectTwo a A.R} (h1 : IsHom (Gal F) s) (h2 : Sm (Gal F) s)
    (h3 : ∀ g ∈ Gal F, GLSemidirectTwo.map (res D A : A.R →+* D.k) (s g) = B.σ g)
    (h4 : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g ∈ Ine P ⊓ Gal F, s g = 1) :
    ∃ r, PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r ∧ ∀ g ∈ Gal L, s g = inc (tw (chi E a _) r g) := by
  have le := Gal_anti hR.cm.le
  have hb : ∀ g ∈ Gal L, s g = inc (s g).g := fun g hg => eq_inc
    ((congrArg GLSemidirectTwo.b (h3 g (le hg))).trans (congrArg GLSemidirectTwo.b ((B.base hR).2.2 g hg)))
  have hh : IsHom (Gal L) fun g => (s g).g := fun x hx y hy => inc_inj (by
    rw [map_mul, ← hb x hx, ← hb y hy, ← hb _ (mul_mem hx hy), h1 x (le hx) y (le hy)])
  refine ⟨tw (chi E a _)⁻¹ fun g => (s g).g, ⟨lift_of D le_rfl (tw_hom _ hh)
    (smooth_twist (smooth_inv_character (smooth_chi (l_pow hN))) (smooth_of_smooth_pair h2 h2 fun g hg h _ => congrArg GLSemidirectTwo.g (h (le hg))))
    fun g hg => ?_, (pol_iff hR.odd _).2 fun c hc hc' g hg => ?_, fun P hP ho _ g hg => ?_,
    fun i => i.elim0⟩, fun g hg => by rw [tw_tw]; exact hb g hg⟩
  · have e2 := gm_tw (res D A) (tw (chi E a _)⁻¹ fun g => (s g).g) g
    rw [tw_tw] at e2
    exact mul_left_cancel (e2.symm.trans
      (congrArg GLSemidirectTwo.g ((h3 g (le hg)).trans ((B.base hR).2.2 g hg))))
  · have e : s c = ⟨(s c).g, true⟩ := GLSemidirectTwo.ext rfl ((congrArg GLSemidirectTwo.b (h3 c hc)).trans (B.out c hc hc'))
    rw [tw_tw, LocalLiftingRing.IsHom.inv hh hg, h1 _ (mul_mem hc (le hg)) _ (inv_mem hc), h1 _ hc _ (le hg),
      LocalLiftingRing.IsHom.inv h1 hc, e, hb g hg, jconj]
    change ((s c).g * θ (s g).g * (s c).g⁻¹).val.trace = ((s g).g⁻¹).val.trace
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.inv_mul, one_mul, θ_val,
      Matrix.trace_transpose]
  · simp only [tw, MonoidHom.inv_apply, chi_eq_one_of_mem_inertia hP (hR.ell P hP ho) hg.1, h4 P hP ho g ⟨hg.1, le hg.2⟩,
      inv_one, map_one, one_mul]; rfl

theorem res_uniq {A : CompleteNoetherianLocalAlgebra E} (φ : A.R →ₐ[OE E] D.k) (x) : res D A x = φ x :=
  (res_map D (B := ResidueFieldObject D) φ x).symm.trans (res_K D _)
theorem fin_k (fd : FiniteDimensional ℚ_[l] E) : Finite D.k :=
  have := (oEx l E fd).1
  Finite.of_injective (fun x : D.k => (⟨D.ι x, D.rng ▸ ⟨x, rfl⟩⟩ : (rs E).range)) fun _ _ e =>
    D.ι.injective (congrArg Subtype.val e)
open TrivSqZeroExt
variable (D) [Finite D.k]
instance : Finite (DualNumber D.k) := inferInstanceAs (Finite (D.k × D.k))
omit [Finite D.k] in
theorem ker_sq : RingHom.ker (fstHom (OE E) D.k D.k) ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [RingHom.mem_ker, fstHom_apply] at hx hy
  exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])
noncomputable def DualNumberObject : CompleteNoetherianLocalAlgebra E := artinianCompleteLocal (B := DualNumber D.k) (ker_sq D)
  (fun o h => (AlgHom.commutes _ o).trans (lam_k D o h))
  fun r => let ⟨o, ho⟩ := alg_surj D r.fst; ⟨o, by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, ho, fstHom_apply, sub_self]⟩
theorem maximalIdeal_DE_sq_eq_bot : maximalIdeal (DualNumberObject D).R ^ 2 = ⊥ :=
  (congrArg (· ^ 2) (artinianCompleteLocal_max _ _ _)).trans (ker_sq D)
theorem res_dualNumberObject (x : DualNumber D.k) : res D (DualNumberObject D) x = x.fst :=
  res_uniq (A := DualNumberObject D) (fstHom (OE E) D.k D.k) x
noncomputable def S0 : SquareZeroExtension₄ Unit (DualNumberObject D).R D.k where
  ρ := res D (DualNumberObject D)
  κ := (inrHom D.k D.k).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : Unit => D.k) ())
  mul x t := by
    have : ∀ (x : DualNumber D.k) (y : D.k), x * inr y = inr (x.fst * y) := fun x y =>
      TrivSqZeroExt.ext (by simp) (by simp [mul_comm])
    exact (this x (t ())).trans (congrArg (fun z => (inr (z * t ()) : DualNumber D.k)) (res_dualNumberObject D x).symm)
  zero t := res_dualNumberObject D _
theorem S0_inj : Function.Injective (S0 D).κ := fun _ _ e => funext fun _ => inr_injective e
theorem S0_ker (x) : (S0 D).ρ x = 0 ↔ x ∈ Set.range (S0 D).κ :=
  ⟨fun h => ⟨fun _ => snd x, TrivSqZeroExt.ext ((res_dualNumberObject D x).symm.trans h).symm rfl⟩,
    fun ⟨t, e⟩ => e ▸ (S0 D).zero t⟩
noncomputable def il : D.k →ₐ[OE E] (DualNumberObject D).R := inlAlgHom (OE E) D.k D.k
theorem gm_rho_gm_il (u : GL (Fin a) D.k) : gm (S0 D).ρ (gm (il D : D.k →+* (DualNumberObject D).R) u) = u := by
  ext i j; exact res_dualNumberObject D _
noncomputable def I0 (X : Matrix (Fin a) (Fin a) D.k) : GL (Fin a) (DualNumberObject D).R := (S0 D).I fun _ => X
theorem I0_add (X Y) : I0 D (X + Y) = I0 D X * I0 D Y := (S0 D).I_add (fun _ => X) fun _ => Y
theorem I0_zero : I0 D 0 = 1 := (S0 D).I_zero
theorem I0_neg (X) : I0 D (-X) = (I0 D X)⁻¹ := (S0 D).I_neg fun _ => X
theorem I0_inj : Function.Injective (I0 D) := fun _ _ e => congrFun ((S0 D).I_inj (S0_inj D) e) ()
theorem I0_one (X) : One (DualNumberObject D) (I0 D X) := (one_iff D).2 ((S0 D).I_ρ _)
theorem I0_ex {u} (h : One (DualNumberObject D) u) : ∃ X, u = I0 D X :=
  let ⟨v, hv⟩ := ((S0 D).ker_I _ (S0_ker D) u).1 ((one_iff D).1 h); ⟨v (), hv.symm⟩
noncomputable def ρ0 : Rep a (DualNumberObject D).R := push (il D : D.k →+* (DualNumberObject D).R) D.ρ
theorem ρ0_conj {g} (hg : g ∈ Gal L) (X) : ρ0 D g * I0 D X = I0 D (D.ad g X) * ρ0 D g := by
  rw [← mul_inv_eq_iff_eq_mul, I0, SquareZeroExtension₄.conj_I, D.inn g hg, ρ0, push, gm_rho_gm_il]; rfl
variable {D}
noncomputable def Bar.σ0 (B : Bar D) (g : G) : GLSemidirectTwo a (DualNumberObject D).R := GLSemidirectTwo.map (il D : D.k →+* (DualNumberObject D).R) (B.σ g)
theorem Bar.ρ_σ0 (B : Bar D) (g) : GLSemidirectTwo.map (S0 D).ρ (B.σ0 g) = B.σ g := GLSemidirectTwo.ext (gm_rho_gm_il D _) rfl
theorem Bar.σ0_conj (B : Bar D) {g} (hg : g ∈ Gal F) (X) :
    B.σ0 g * inc (I0 D X) = inc (I0 D (D.ad g X)) * B.σ0 g := by
  rw [← mul_inv_eq_iff_eq_mul, B.ad g hg, ← B.ρ_σ0]; exact (S0 D).conj_kernelInclusion _ _
theorem Bar.σ0_L (B : Bar D) (hR : Res F L T E ρb) {g} (hg : g ∈ Gal L) (r : Rep a (DualNumberObject D).R) (X) :
    inc (tw (chi E a _) r g) = inc (I0 D X) * B.σ0 g ↔ r g = I0 D X * ρ0 D g := by
  rw [Bar.σ0, (B.base hR).2.2 g hg, map_inc, gm_tw, ← map_mul, tw, tw, ← mul_assoc, sc_comm, mul_assoc]
  exact ⟨fun e => mul_left_cancel (inc_inj e), fun e => by rw [e]; rfl⟩
def RepresentsFramedLift (z : (Gal F → Matrix (Fin a) (Fin a) D.k) × (T → Matrix (Fin a) (Fin a) D.k))
    (r : Rep a (DualNumberObject D).R) (γ : T → GL (Fin a) (DualNumberObject D).R) : Prop :=
  (∀ g : Gal F, g.1 ∈ Gal L → r g = I0 D (z.1 g) * ρ0 D g) ∧ ∀ P, γ P = I0 D (z.2 P)
theorem loc_iff {g} (hg : g ∈ Gal L) {r : Rep a (DualNumberObject D).R} {X Y} (h : r g = I0 D X * ρ0 D g) :
    cj (I0 D Y) r g = ρ0 D g ↔ X = D.ad g Y - Y := by
  rw [cj, h, mul_inv_eq_iff_eq_mul, ρ0_conj D hg, ← mul_assoc, mul_left_inj, ← I0_add,
    (I0_inj D).eq_iff, eq_sub_iff_add_eq']

theorem ofZ (B : Bar D) (hR : Res F L T E ρb) {z} (hz : z ∈ GreenbergWilesCohomology.FramedCocycles F D.ad T ∅ fun _ => 0) :
    ∃ r γ, PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) (DualNumberObject D) r ∧ RepresentsFramedLift z r γ ∧
      ∀ P : T, ∀ g ∈ loc L P.1, cj (γ P) r g = ρ0 D g := by
  classical
  obtain ⟨⟨h1, N, fN, h2⟩, h3, h4, -⟩ := hz
  obtain ⟨b1, b2, b3⟩ := B.base hR
  let c : G → Matrix (Fin a) (Fin a) D.k := fun g => if h : g ∈ Gal F then z.1 ⟨g, h⟩ else 0
  have hc : ∀ g (h : g ∈ Gal F), c g = z.1 ⟨g, h⟩ := fun g h => dif_pos h
  obtain ⟨r, hr, e⟩ := exists_globalLift_of_hom B hR (DualNumberObject D) (maximalIdeal_DE_sq_eq_bot D) (s := fun g => inc (I0 D (c g)) * B.σ0 g)
    (fun x hx y hy => by
      have : c (x * y) = c x + D.ad x (c y) := by
        rw [hc x hx, hc y hy, hc _ (mul_mem hx hy)]; exact h1 ⟨x, hx⟩ ⟨y, hy⟩
      beta_reduce
      rw [this, I0_add, map_mul, mul_assoc (inc (I0 D (c x))), mul_assoc (inc (I0 D (c x))),
        ← mul_assoc (B.σ0 x), B.σ0_conj hx, mul_assoc, Bar.σ0, b1 x hx y hy, map_mul]; rfl)
    (smooth_of_smooth_pair (f := fun g => I0 D (c g)) (H := Gal F)
      ⟨N, fN, fun g hg h => by beta_reduce; rw [hc g hg, h2 _ h, I0_zero]⟩ b2 fun g hg h h' => by
        rw [h hg, Bar.σ0, h' hg, map_one, map_one, one_mul])
    (fun g hg => by
      rw [map_mul, map_inc, (one_iff D).1 (I0_one D _), map_one, one_mul]; exact B.ρ_σ0 g)
    fun P hP ho g hg => by
      have hL := hR.cm.unr P hP hg
      rw [hc g hg.2, h4 P hP ho (fun _ h => absurd h (Finset.notMem_empty _)) _ hg.1, I0_zero, Bar.σ0,
        b3 g hL, tw, ρ_unr hR hP ho ⟨hg.1, hL⟩, chi_eq_one_of_mem_inertia hP (hR.ell P hP ho) hg.1]
      simp only [map_one, mul_one]
  have e' : ∀ g : Gal F, g.1 ∈ Gal L → r g = I0 D (z.1 g) * ρ0 D g := fun g hg => by
    rw [← B.σ0_L hR hg, ← e g hg, hc g g.2]
  exact ⟨r, fun P => I0 D (z.2 P), hr, ⟨e', fun _ => rfl⟩, fun P g hg =>
    (loc_iff hg.2 (e' ⟨g, Gal_anti hR.cm.le hg.2⟩ hg.2)).2 (h3 P _ hg.1)⟩
end PolarisedDeformation.df4
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} {D : Ad E F L ρb}

theorem proj_eq {k : Type} [Field k] {σ e p : Matrix (Fin a) (Fin a) k} {α : k} (hp : Proj σ α p)
    (h1 : e * e = e) (h2 : σ * e = e * σ) (h3 : (σ - α • 1) * e = 0)
    (h4 : IsUnit ((σ - α • 1) * (1 - e) + e)) : e = p := by
  have h5 : p * e = e := by
    ext i j
    have : σ * e = α • e := by simpa [sub_mul, sub_eq_zero] using h3
    exact congrFun (hp.2.2.2 (fun i => e i j) (funext fun i => congrFun (congrFun this i) j)) i
  refine h4.mul_right_cancel ?_
  have h6 : e * (σ - α • 1) = 0 := by rw [← h3]; simp [sub_mul, mul_sub, h2]
  have h7 : p * (σ - α • 1) = 0 := by simp [mul_sub, hp.2.2.1]
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, h6, h7, h1, h5]

section
variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]
def FramedCocycleSubspace (F : Fld) (ad : G → M ≃ₗ[k] M) (T Q : Finset (Ideal Zb)) (e : Ideal Zb → M) :
    Submodule k ((Gal F → M) × (T → M)) where
  carrier := GreenbergWilesCohomology.FramedCocycles F ad T Q e
  zero_mem' := ⟨⟨by simp, ⊥, inferInstance, by simp⟩, by simp, by simp, fun _ _ _ _ => ⟨0, by simp⟩⟩
  add_mem' := fun ⟨⟨h1, N, fN, h2⟩, h3, h4, h5⟩ ⟨⟨h1', N', fN', h2'⟩, h3', h4', h5'⟩ =>
    ⟨⟨fun g h => by simp only [Prod.fst_add, Pi.add_apply, h1, h1', map_add]; abel,
      N ⊔ N', inferInstance, fun g hg => by
        simp [h2 g (Gal_anti le_sup_left hg), h2' g (Gal_anti le_sup_right hg)]⟩,
      fun P g hg => by simp [h3 P g hg, h3' P g hg]; abel,
      fun P a b c g hg => by simp [h4 P a b c g hg, h4' P a b c g hg],
      fun P hP g hg => by
        obtain ⟨t, ht⟩ := h5 P hP g hg
        obtain ⟨t', ht'⟩ := h5' P hP g hg
        exact ⟨t + t', by simp [ht, ht', add_smul]⟩⟩
  smul_mem' := fun c _ ⟨⟨h1, N, fN, h2⟩, h3, h4, h5⟩ =>
    ⟨⟨fun g h => by simp [h1], N, fN, fun g hg => by simp [h2 g hg]⟩,
      fun P g hg => by simp [h3 P g hg, smul_sub],
      fun P a b c g hg => by simp [h4 P a b c g hg],
      fun P hP g hg => by
        obtain ⟨t, ht⟩ := h5 P hP g hg
        exact ⟨c * t, by simp [ht, mul_smul]⟩⟩
theorem span_Zc_eq_framedCocycleSubspace (F : Fld) (ad : G → M ≃ₗ[k] M) (T Q : Finset (Ideal Zb)) (e : Ideal Zb → M) :
    Submodule.span k (GreenbergWilesCohomology.FramedCocycles F ad T Q e) = FramedCocycleSubspace F ad T Q e := Submodule.span_eq (FramedCocycleSubspace F ad T Q e)
end

theorem ad_one {g} (hg : g ∈ Gal L) : D.ad g 1 = 1 := by rw [D.inn g hg, mul_one, Units.mul_inv]
theorem ad_one' {g} (hg : g ∈ Gal F) (hg' : g ∉ Gal L) : D.ad g 1 = -1 := by
  obtain ⟨X, -, h⟩ := D.out g hg hg'
  rw [h, Matrix.transpose_one, mul_one, Units.mul_inv]
variable {q N : ℕ} {Q : TaylorWilesData₂ E q} {e : Ideal Zb → Matrix (Fin a) (Fin a) D.k}
theorem mem_set {P} : P ∈ Q.set ↔ ∃ i, Q.P i = P := by simp [TaylorWilesData₂.set]
open Classical in
noncomputable def triv (D : Ad E F L ρb) (T : Finset (Ideal Zb)) (β : Matrix (Fin a) (Fin a) D.k) (y : D.k) :
    (Gal F → Matrix (Fin a) (Fin a) D.k) × (T → Matrix (Fin a) (Fin a) D.k) :=
  (fun g => D.ad g β - β + if g.1 ∈ Gal L then 0 else y • 1, fun _ => β)
theorem triv_mem (hR : Res F L T E ρb) (hs : GreenbergWilesCohomology.Setup l F D.k _ _ D.ad D.ad' D.B T)
    (hQ : Q.Ok F L T ρb N) (β y) : triv D T β y ∈ FramedCocycleSubspace F D.ad T Q.set e := by
  have h0 : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g : Gal F, g.1 ∈ Ine P →
      (triv D T β y).1 g = 0 := fun P hP ho g hg => by
    simp [triv, hs.unr P hP ho g ⟨hg, g.2⟩, hR.cm.unr P hP ⟨hg, g.2⟩]
  refine ⟨⟨fun g h => ?_, ?_⟩, fun P g hg => by simp [triv, hR.split P P.2 ⟨hg, g.2⟩],
    fun P hP ho _ => h0 P hP ho, fun P hP g hg => ⟨0, ?_⟩⟩
  · simp only [triv, Subgroup.coe_mul, hs.hom g g.2 h h.2, LinearEquiv.mul_apply, map_add, map_sub]
    by_cases e : g.1 ∈ Gal L <;> by_cases e' : h.1 ∈ Gal L
    · simp [e, e', mul_mem e e']
    · simp [e, e', mul_mem_cancel_left e, ad_one e]; abel
    · simp [e, e', mul_mem_cancel_right e']; abel
    · simp [e, e', hR.cm.two _ g.2 _ h.2 e e', ad_one' g.2 e]; abel
  · obtain ⟨K, fK, hK⟩ := hs.sm
    have := hR.cm.fd
    exact ⟨K ⊔ L, inferInstance, fun g hg => by
      simp [triv, hK g g.2 (Gal_anti le_sup_left hg), Gal_anti le_sup_right hg]⟩
  · obtain ⟨i, rfl⟩ := mem_set.1 hP
    rw [h0 _ (hQ.max i) (hQ.out i) g hg, zero_smul]

variable [Finite D.k]
theorem toZ (hW : PolarisedDeformation.D.TWb) (B : Bar D) (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) (he : D.Prj Q e)
    {r γ} (hr : PolarisedTaylorWilesLift F L T ρb Q (DualNumberObject D) r) (hγ : ∀ P, One _ (γ P))
    (hl : ∀ P : T, ∀ g ∈ loc L P.1, cj (γ P) r g = ρ0 D g) : ∃ z ∈ FramedCocycleSubspace F D.ad T Q.set e, RepresentsFramedLift z r γ := by
  obtain ⟨s, s1, s2, s3, s4⟩ := B.ext _ _ r (maximalIdeal_DE_sq_eq_bot D) hr.lift hr.pol
  obtain ⟨b1, b2, b3⟩ := B.base hR
  have : ∀ g : Gal F, ∃ X, s g = inc (I0 D X) * B.σ0 g := fun g => by
    obtain ⟨v, hv⟩ := ((S0 D).map_eq_one_iff_mem_range_io _ (S0_ker D) (s g * (B.σ0 g)⁻¹)).1 (by
      rw [map_mul, map_inv, B.ρ_σ0, mul_inv_eq_one]; exact s4 g g.2)
    exact ⟨v (), eq_mul_of_mul_inv_eq hv.symm⟩
  choose c hc using this
  choose α hα using fun P => I0_ex D (hγ P)
  have hL : ∀ g : Gal F, g.1 ∈ Gal L → r g = I0 D (c g) * ρ0 D g := fun g hg => by
    rw [← B.σ0_L hR hg, ← hc, s3 g hg]
  have hu : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g : Gal F, g.1 ∈ Ine P →
      r g = I0 D (c g) := fun P hP ho g hg => by
    have h := hR.cm.unr P hP ⟨hg, g.2⟩
    rw [hL g h, ρ0, push, ρ_unr hR hP ho ⟨hg, h⟩, map_one, mul_one]
  refine ⟨(c, α), ⟨⟨fun g h => I0_inj D (inc_inj ?_), ?_⟩, fun P g hg => ?_, fun P hP ho hq g hg => ?_,
    fun P hP g hg => ?_⟩, hL, hα⟩
  · have := s1 g g.2 h h.2
    rw [← Subgroup.coe_mul, hc, hc, hc, mul_assoc, ← mul_assoc (B.σ0 g), B.σ0_conj g.2, mul_assoc,
      ← mul_assoc, Bar.σ0, Subgroup.coe_mul, b1 g g.2 h h.2, map_mul] at this
    rw [I0_add, map_mul]; exact mul_right_cancel this
  · obtain ⟨K, fK, hK⟩ := smooth_of_smooth_pair (H'' := Gal F) (f'' := fun g => (s g, B.σ0 g)) s2 b2
      fun g hg h h' => by rw [h hg, Bar.σ0, h' hg, map_one]; rfl
    refine ⟨K, fK, fun g hg => I0_inj D (inc_inj ?_)⟩
    have h1 := hc g
    have h2 := Prod.ext_iff.1 (hK g g.2 hg)
    rw [show s g = 1 from h2.1, show B.σ0 g = 1 from h2.2, mul_one] at h1
    rw [I0_zero, map_one, h1]
  · have h := hR.split P P.2 ⟨hg, g.2⟩
    exact (loc_iff h (hL g h)).1 (hα P ▸ hl P g ⟨hg, h⟩)
  · refine I0_inj D ?_
    rw [I0_zero, ← hu P hP ho g hg]
    exact hr.unr P hP ho (fun i => hq _ (mem_set.2 ⟨i, rfl⟩)) g ⟨hg, hR.cm.unr P hP ⟨hg, g.2⟩⟩
  · obtain ⟨i, rfl⟩ := mem_set.1 hP
    obtain ⟨ε, ψ, w⟩ := hr.tw i
    have hg' : g.1 ∈ Ine (Q.P i) ⊓ Gal L := ⟨hg, hR.cm.unr _ (hQ.max i) ⟨hg, g.2⟩⟩
    obtain ⟨t, ht⟩ := (S0_ker D _).1 ((res_zero D).2
      (((hW l a E F L T ρb q N Q _ r hR hQ).1 hr).1 i ε ψ w g hg').1)
    obtain ⟨α₀, h1, h2⟩ := he i
    have := hR.cm.tr.1; have := nf F; have := hQ.max i
    have hφ : Q.φ i ∈ loc L (Q.P i) :=
      ⟨frob_Dec (hQ.frob i), (hQ.split i ⟨frob_Dec (hQ.frob i), (hQ.frob i).1⟩).1⟩
    let π := (res D (DualNumberObject D)).mapMatrix (m := Fin a)
    have p1 : π (r (Q.φ i)).val = (D.ρ (Q.φ i)).val :=
      congrArg Units.val (lift_red D le_rfl hr.lift hφ.2)
    have p2 : π (algebraMap _ _ (Q.α i)) = α₀ • 1 := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← algebraMap_smul D.k,
        D.ι.injective ((ι_alg D _).trans h1.symm)]
    have e1 : π ε = e (Q.P i) := proj_eq h2 (by rw [← map_mul, w.idem])
      (by rw [← p1, ← map_mul, ← map_mul, w.comm _ hφ])
      (by rw [← p1, ← p2, ← map_sub, ← map_mul]; ext i j; exact (res_zero D).2 (w.red i j))
      (by simpa only [map_add, map_mul, map_sub, map_one, p1, p2] using w.unit.map π)
    refine ⟨t (), I0_inj D (Units.ext ?_)⟩
    rw [← hu _ (hQ.max i) (hQ.out i) g hg, w.ine g hg', ← e1, I0, SquareZeroExtension₄.I_val, sub_add,
      sub_eq_add_neg, neg_sub, add_right_inj]
    ext i j
    rw [SquareZeroExtension₄.KM_apply_eq_kappa, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← sub_one_mul, ← ht, mul_comm,
      (S0 D).mul]
    exact congrArg _ (funext fun _ => mul_comm _ _)

theorem representsFramedLift_conj {z z' r r' γ γ'} (h : RepresentsFramedLift (T := T) (D := D) z r γ) (h' : RepresentsFramedLift z' r' γ') (X)
    (h1 : ∀ g : Gal F, g.1 ∈ Gal L → z.1 g = X + z'.1 g - D.ad g X) (h2 : ∀ P, z.2 P = z'.2 P - X)
    (hc : F ≤ L) : (∀ g ∈ Gal L, r g = cj (I0 D X) r' g) ∧ ∀ P, γ P = γ' P * (I0 D X)⁻¹ := by
  refine ⟨fun g hg => ?_, fun P => by rw [h.2, h'.2, h2, ← I0_neg, ← I0_add, sub_eq_add_neg]⟩
  have hF := Gal_anti hc hg
  rw [cj, h.1 ⟨g, hF⟩ hg, h'.1 ⟨g, hF⟩ hg, h1 _ hg, ← I0_neg, mul_assoc, mul_assoc, ρ0_conj D hg,
    ← mul_assoc, ← mul_assoc, ← I0_add, ← I0_add, map_neg, sub_eq_add_neg]

variable (D) in
def U {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {C : CompleteNoetherianLocalAlgebra E} (f : ∀ P, (Rv P).R →ₐ[OE E] C.R) : Type :=
  {u : C.R →ₐ[OE E] (DualNumberObject D).R // ∀ P m, snd (u (f P m)) = 0}
theorem push_cls {A C : CompleteNoetherianLocalAlgebra E} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv r γ f} (h : Cls L (Rv := Rv) ρv (C := C) (a := a) r γ f)
    (u : C.R →ₐ[OE E] A.R) : Cls L ρv (push (u : C.R →+* A.R) r) (fun P => gm (u : C.R →+* A.R) (γ P))
      fun P => u.comp (f P) := fun P g hg => by
  change gm (u : C.R →+* A.R) (push (f P : (Rv P).R →+* C.R) (ρv P) g) = _
  rw [h P g hg, cj, map_mul, map_mul, map_inv]; rfl
theorem u_loc (hR : Res F L T E ρb) {A : CompleteNoetherianLocalAlgebra E} {ρv : Rep a A.R} {H} (hH : H ≤ Gal L)
    (h : IsUniv E H ρb A ρv) (u : A.R →ₐ[OE E] (DualNumberObject D).R) :
    (∀ m, snd (u m) = 0) ↔ ∀ g ∈ H, push (u : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g := by
  have h0 : ∀ g ∈ H, push ((il D).comp (res D A) : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g := fun g hg => by
    rw [ρ0, push, push, ← lift_red D hH h.1 hg]; rfl
  constructor
  · intro h1
    have : u = (il D).comp (res D A) := AlgHom.ext fun m =>
      TrivSqZeroExt.ext ((res_dualNumberObject D _).symm.trans (res_map D u m)) (h1 m)
    rwa [this]
  · intro h1 m
    rw [(h.2 (DualNumberObject D) (ρ0 D) (lift_push (K_lift D hR hH) (il D)
      fun x hx => map_max (R := ResidueFieldObject D) (il D) hx)).unique h1 h0]; rfl
end PolarisedDeformation.df4
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} {D : Ad E F L ρb} [Finite D.k]

theorem frm_one (D : Ad E F L ρb) {q} {Q : TaylorWilesData₂ E q} {C : CompleteNoetherianLocalAlgebra E} {r γ} (hF : IsFrm F L T ρb Q C r γ) (hW : PolarisedDeformation.D.TWb)
    (hR : Res F L T E ρb) {N} (hQ : Q.Ok F L T ρb N) {A : CompleteNoetherianLocalAlgebra E} (u : C.R →ₐ[OE E] A.R) :
    PolarisedTaylorWilesLift F L T ρb Q A (push (u : C.R →+* A.R) r) ∧ ∀ P, One A (gm (u : C.R →+* A.R) (γ P)) :=
  ⟨((hW l a E F L T ρb q N Q C r hR hQ).1 hF.1).2.1 A u 1 _ ((one_iff D).2 (map_one _))
    fun g _ => by simp [cj],
   fun P => (one_iff D).2 (by rw [rg_gm_algHom D u, (one_iff D).1 (hF.2.1 P)])⟩

omit [Finite D.k] in
theorem ent {X Y : Matrix (Fin a) (Fin a) D.k} {x y : D.k} (ha : 0 < a) (h : X + x • 1 = Y + y • 1)
    (h' : X ⟨0, ha⟩ ⟨0, ha⟩ = Y ⟨0, ha⟩ ⟨0, ha⟩) : x = y := by
  have := congrFun (congrFun h ⟨0, ha⟩) ⟨0, ha⟩
  simpa [h'] using this

theorem count1 (hW : PolarisedDeformation.D.TWb) (B : Bar D) (hR : Res F L T E ρb)
    (hs : GreenbergWilesCohomology.Setup l F D.k _ _ D.ad D.ad' D.B T) {q N : ℕ} {Q : TaylorWilesData₂ E q} {e} (hQ : Q.Ok F L T ρb N)
    (he : D.Prj Q e) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv C r γ f} (hL : AreUniversalLocalLifts L ρb Rv ρv)
    (hF : IsFrm F L T ρb Q C r γ) (hC : Cls L ρv r γ f) [Finite (FramedCocycleSubspace F D.ad T Q.set e)] :
    Nat.card (U D f) * Nat.card (Matrix (Fin a) (Fin a) D.k) * Nat.card D.k ≤
      Nat.card (FramedCocycleSubspace F D.ad T Q.set e) := by
  have loc : ∀ u : U D f, ∀ P : T, ∀ g ∈ loc L P.1,
      cj (gm (u.1 : C.R →+* (DualNumberObject D).R) (γ P)) (push (u.1 : C.R →+* (DualNumberObject D).R) r) g = ρ0 D g :=
    fun u P g hg => by
      rw [← push_cls hC u.1 P g hg]
      exact (u_loc hR inf_le_right (hL P) (u.1.comp (f P))).1 (u.2 P) g hg
  choose z hz hr using fun u : U D f => toZ hW B hR hQ he (frm_one D hF hW hR hQ u.1).1
    (frm_one D hF hW hR hQ u.1).2 (loc u)
  let Φ : U D f × Matrix (Fin a) (Fin a) D.k × D.k → FramedCocycleSubspace F D.ad T Q.set e :=
    fun p => ⟨z p.1, hz p.1⟩ + ⟨triv D T p.2.1 p.2.2, triv_mem hR hs hQ _ _⟩
  rw [← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun p => Φ ⟨p.1.1, p.1.2, p.2⟩) fun ⟨⟨u, β⟩, y⟩ ⟨⟨u', β'⟩, y'⟩ h => ?_
  have h0 : z u + triv D T β y = z u' + triv D T β' y' := congrArg Subtype.val h
  obtain ⟨c, hc, hc', -⟩ := conj_ex hR.cm
  have ha := hR.odd.pos
  have hu : u = u' := by
    obtain ⟨h1, h2⟩ := representsFramedLift_conj (hr u) (hr u') (β - β') (fun g hg => by
      have := congrFun (congrArg Prod.fst h0) g
      simp only [Prod.fst_add, Pi.add_apply, triv, hg, if_true, add_zero] at this
      rw [map_sub]; linear_combination (norm := abel_nf) this) (fun P => by
      have := congrFun (congrArg Prod.snd h0) P
      simp only [Prod.snd_add, Pi.add_apply, triv] at this
      linear_combination (norm := abel_nf) this) hR.cm.le
    obtain ⟨_, -, hun⟩ := hF.2.2 (DualNumberObject D) _ _ (frm_one D hF hW hR hQ u'.1).1 (frm_one D hF hW hR hQ u'.1).2
    exact Subtype.ext ((hun u.1 ⟨_, I0_one D _, h1, h2⟩).trans (hun u'.1 ⟨1, (one_iff D).2 (map_one _),
      fun g _ => by simp [cj], fun P => by simp⟩).symm)
  subst hu
  have h1 : triv D T β y = triv D T β' y' := add_left_cancel h0
  obtain ⟨P₀, hP₀⟩ := hR.ne
  have hβ : β = β' := congrFun (congrArg Prod.snd h1) ⟨P₀, hP₀⟩
  subst hβ
  have := congrFun (congrArg Prod.fst h1) ⟨c, hc⟩
  simp only [triv, hc', if_false, add_right_inj] at this
  have hy : y = y' := by simpa using congrFun (congrFun this ⟨0, ha⟩) ⟨0, ha⟩
  rw [hy]

theorem count2 (hW : PolarisedDeformation.D.TWb) (hS : PolarisedDeformation.D.Schur) (B : Bar D) (hR : Res F L T E ρb)
    {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv C r γ f} (hL : AreUniversalLocalLifts L ρb Rv ρv)
    (hF : IsFrm F L T ρb (TaylorWilesData₂.nil E) C r γ) (hC : Cls L ρv r γ f) [Finite (U D f)] :
    Finite (FramedCocycleSubspace F D.ad T ∅ fun _ => 0) ∧ Nat.card (FramedCocycleSubspace F D.ad T ∅ fun _ => 0) ≤
      Nat.card (U D f) * Nat.card (Matrix (Fin a) (Fin a) D.k) * Nat.card D.k := by
  obtain ⟨c, hc, hc', cc⟩ := conj_ex hR.cm
  have ha := hR.odd.pos
  have hs := fun z : FramedCocycleSubspace F D.ad T ∅ fun _ => 0 => ofZ B hR z.2
  choose rz γz hrz hpz hlz using hs
  have hF' := fun z => hF.2.2 (DualNumberObject D) (rz z) (γz z) (hrz z) fun P => ((hpz z).2 P) ▸ I0_one D _
  choose u hu _ using hF'
  choose β hβ h1 h2 using hu
  have hU : ∀ z, ∀ P m, snd (u z (f P m)) = 0 := fun z P => by
    refine (u_loc hR inf_le_right (hL P) ((u z).comp (f P))).2 fun g hg => ?_
    rw [push_cls hC (u z) P g hg]
    simp only [h2, cj, map_mul]
    rw [h1 z g hg.2]
    simp only [cj, mul_inv_rev, inv_inv]
    rw [show γz z P * (β z)⁻¹ * (β z * rz z g * (β z)⁻¹) * (β z * (γz z P)⁻¹) = cj (γz z P) (rz z) g by
      simp only [cj]; group]
    exact hlz z P g hg
  choose X hX using fun z => I0_ex D (hβ z)
  let Ψ : FramedCocycleSubspace F D.ad T ∅ (fun _ => 0) → U D f × Matrix (Fin a) (Fin a) D.k × D.k :=
    fun z => (⟨u z, hU z⟩, X z, z.1.1 ⟨c, hc⟩ ⟨0, ha⟩ ⟨0, ha⟩)
  have inj : Function.Injective Ψ := fun z z' h => by
    have e1 : u z = u z' := congrArg (fun p => p.1.1) h
    have e2 : X z = X z' := congrArg (fun p => p.2.1) h
    have e3 : z.1.1 ⟨c, hc⟩ ⟨0, ha⟩ ⟨0, ha⟩ = z'.1.1 ⟨c, hc⟩ ⟨0, ha⟩ ⟨0, ha⟩ := congrArg (fun p => p.2.2) h
    have eβ : β z = β z' := by rw [hX, hX, e2]
    have er : ∀ g ∈ Gal L, rz z g = rz z' g := fun g hg => by
      have := (h1 z g hg).symm.trans (e1 ▸ h1 z' g hg)
      rw [eβ] at this
      simpa [cj] using this
    have eγ : ∀ P, γz z P = γz z' P := fun P => by
      have := (h2 z P).symm.trans (e1 ▸ h2 z' P)
      rwa [eβ, mul_left_inj] at this
    set d := z - z' with hd
    have d1 : ∀ g : Gal F, g.1 ∈ Gal L → d.1.1 g = 0 := fun g hg => by
      have := er g hg
      rw [(hpz z).1 g hg, (hpz z').1 g hg, mul_left_inj] at this
      simp [hd, I0_inj D this]
    have d2 : ∀ P, d.1.2 P = 0 := fun P => by
      have := eγ P
      rw [(hpz z).2 P, (hpz z').2 P] at this
      simp [hd, I0_inj D this]
    obtain ⟨⟨dh, -⟩, -⟩ := d.2
    have dc : ∀ h : Gal F, h.1 ∈ Gal L → D.ad h (d.1.1 ⟨c, hc⟩) = d.1.1 ⟨c, hc⟩ := fun h hh => by
      have e4 := dh h ⟨c, hc⟩
      have e5 := dh ⟨c, hc⟩ ⟨c * h * c⁻¹, Gal_anti hR.cm.le (nml hR.cm hc hh)⟩
      rw [d1 h hh, zero_add] at e4
      rw [d1 ⟨c * h * c⁻¹, Gal_anti hR.cm.le (nml hR.cm hc hh)⟩ (nml hR.cm hc hh), map_zero,
        add_zero] at e5
      have e7 : h * ⟨c, hc⟩ = ⟨c, hc⟩ * ⟨c * h * c⁻¹, Gal_anti hR.cm.le (nml hR.cm hc hh)⟩ := by
        ext1; simp only [Subgroup.coe_mul]
        rw [inv_eq_of_mul_eq_one_left cc, ← mul_assoc, ← mul_assoc, cc, one_mul]
      rw [← e4, e7]; exact e5
    obtain ⟨μ, hμ⟩ := schur_k D hS hR _ fun g hg => dc ⟨g, Gal_anti hR.cm.le hg.1⟩ hg.1
    have hμ0 : μ = 0 := by
      have := congrFun (congrFun hμ ⟨0, ha⟩) ⟨0, ha⟩
      simp only [hd, Submodule.coe_sub, Prod.fst_sub, Pi.sub_apply, Matrix.sub_apply, e3, sub_self,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
      exact this.symm
    have dcz : d.1.1 ⟨c, hc⟩ = 0 := by rw [hμ, hμ0, zero_smul]
    have d0 : d.1.1 = 0 := funext fun g => by
      show d.1.1 g = 0
      by_cases hg : g.1 ∈ Gal L
      · exact d1 g hg
      · have := dh ⟨g * c, mul_mem g.2 hc⟩ ⟨c, hc⟩
        rw [d1 ⟨g * c, mul_mem g.2 hc⟩ (hR.cm.two _ g.2 _ hc hg hc'), zero_add, dcz, map_zero] at this
        have e6 : (⟨g * c, mul_mem g.2 hc⟩ * ⟨c, hc⟩ : Gal F) = g := by ext1; simp [mul_assoc, cc]
        rw [e6] at this; exact this
    exact sub_eq_zero.1 (Subtype.ext (Prod.ext d0 (funext d2)))
  have : Finite (FramedCocycleSubspace F D.ad T ∅ fun _ => 0) := Finite.of_injective Ψ inj
  refine ⟨this, ?_⟩
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ ((Equiv.prodAssoc _ _ _).symm.injective.comp inj)
end PolarisedDeformation.df4
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4

section
variable {O M k : Type} [CommRing O] [IsLocalRing O] [AddCommGroup M] [Module O M] [Module.Finite O M]
  [Field k] [Algebra O k]

theorem exists_generators_bijective_dual_residueField : ∃ (g : ℕ) (x : Fin g → M), Submodule.span O (Set.range x) = ⊤ ∧
    Function.Bijective (fun φ : M →ₗ[O] ResidueField O => fun i => φ (x i)) := by
  let W := ResidueField O ⊗[O] M
  let b := Module.finBasis (ResidueField O) W
  choose x hx using fun i => TensorProduct.mk_surjective O M (ResidueField O)
    Ideal.Quotient.mk_surjective (b i)
  have hs := span_eq_top_of_tmul_eq_basis x b hx
  refine ⟨_, x, hs, fun φ ψ e => LinearMap.ext_on_range hs fun i => congrFun e i, fun t => ?_⟩
  refine ⟨((b.constr (ResidueField O) t).restrictScalars O).comp (TensorProduct.mk O _ M 1), ?_⟩
  funext i
  simp [hx i]

theorem gens (hk : Function.Surjective (algebraMap O k)) : ∃ (g : ℕ) (x : Fin g → M),
    Submodule.span O (Set.range x) = ⊤ ∧ Function.Bijective (fun φ : M →ₗ[O] k => fun i => φ (x i)) := by
  have hker : RingHom.ker (algebraMap O k) = maximalIdeal O :=
    ((RingHom.ker_isMaximal_of_surjective _ hk).eq_of_le (maximalIdeal.isMaximal O).ne_top
      (le_maximalIdeal (RingHom.ker_ne_top _))).symm.symm ▸ rfl
  let e : ResidueField O ≃ₗ[O] k := ((Ideal.quotientEquivAlgOfEq O hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId O k) hk)).toLinearEquiv
  obtain ⟨g, x, hs, hb⟩ := exists_generators_bijective_dual_residueField (O := O) (M := M)
  refine ⟨g, x, hs, ?_⟩
  have : (fun φ : M →ₗ[O] k => fun i => φ (x i)) =
      (fun t : Fin g → ResidueField O => fun i => e (t i)) ∘
        (fun φ : M →ₗ[O] ResidueField O => fun i => φ (x i)) ∘
          (fun φ : M →ₗ[O] k => (e.symm : k →ₗ[O] ResidueField O).comp φ) := by
    funext φ i; simp
  rw [this]
  refine ⟨?_, ?_⟩ <;> [refine Function.Injective.comp ?_ (hb.1.comp ?_);
    refine Function.Surjective.comp ?_ (hb.2.comp ?_)]
  · exact fun s t h => funext fun i => e.injective (congrFun h i)
  · exact fun φ ψ h => by
      ext m; simpa using congrArg (fun χ : M →ₗ[O] ResidueField O => e (χ m)) h
  · exact fun t => ⟨fun i => e.symm (t i), by simp⟩
  · exact fun φ => ⟨(e : ResidueField O →ₗ[O] k).comp φ, by ext; simp⟩
end
end PolarisedDeformation.df4
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {D : Ad E F L ρb} [Finite D.k] {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {C : CompleteNoetherianLocalAlgebra E}
  (f : ∀ P, (Rv P).R →ₐ[OE E] C.R)

noncomputable def RelativeCotangentKernel : Submodule (OE E) C.R :=
  (loI f (fun _ => maximalIdeal _) ⊔ maximalIdeal C.R ^ 2).restrictScalars (OE E) ⊔ (OE E) ∙ 1
abbrev RelativeCotangentSpace : Type := C.R ⧸ RelativeCotangentKernel f
theorem mk_one : (RelativeCotangentKernel f).mkQ 1 = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
theorem mk_alg (o : OE E) : (RelativeCotangentKernel f).mkQ (algebraMap _ C.R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, mk_one, smul_zero]
instance finite_relativeCotangentSpace : Module.Finite (OE E) (RelativeCotangentSpace f) := by
  obtain ⟨T, hT, h⟩ := fg_pow C 2
  refine ⟨(hT.map (RelativeCotangentKernel f).mkQ).imp fun S hS => ?_⟩
  rw [hS, eq_top_iff]
  rintro y -
  obtain ⟨b, rfl⟩ := (RelativeCotangentKernel f).mkQ_surjective y
  obtain ⟨t, ht, e⟩ := h b
  refine ⟨t, ht, (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left ?_)⟩
  exact Ideal.mem_sup_right (by simpa using (maximalIdeal C.R ^ 2).neg_mem e)
theorem loI_maximalIdeal_le {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {A : CompleteNoetherianLocalAlgebra E} (f : ∀ P, (Rv P).R →ₐ[OE E] A.R) :
    loI f (fun _ => maximalIdeal _) ≤ maximalIdeal A.R :=
  iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun _ hm => map_max (f P) hm
theorem ker_u (u : C.R →ₐ[OE E] (DualNumberObject D).R) (hu : ∀ P m, snd (u (f P m)) = 0) :
    loI f (fun _ => maximalIdeal _) ⊔ maximalIdeal C.R ^ 2 ≤ RingHom.ker u := by
  refine sup_le (iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun m hm => ?_) ?_
  · exact TrivSqZeroExt.ext ((res_dualNumberObject D _).symm.trans ((res_map D u _).trans
      ((res_zero D).2 (map_max (f P) hm)))) (hu P m)
  · rw [sq, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker, map_mul]
    have := Ideal.mul_mem_mul (map_max u hx) (map_max u hy)
    rwa [← sq, maximalIdeal_DE_sq_eq_bot] at this
noncomputable def sndL : (DualNumberObject D).R →ₗ[OE E] D.k where
  toFun x := snd (x : DualNumber D.k)
  map_add' x y := snd_add x y
  map_smul' c x := snd_smul c x
noncomputable def dv (u : U D f) : RelativeCotangentSpace f →ₗ[OE E] D.k :=
  (RelativeCotangentKernel f).liftQ ((sndL (D := D)).comp u.1.toLinearMap) (sup_le
    (fun x hx => by
      change snd (u.1 x : DualNumber D.k) = 0
      rw [(RingHom.mem_ker).1 (ker_u f u.1 u.2 hx)]; rfl)
    ((Submodule.span_le).2 (by
      rintro _ rfl
      change snd (u.1 1 : DualNumber D.k) = 0
      rw [map_one]; rfl)))
omit [Finite D.k] in
theorem inl_add_inr_mul_inl_add_inr (x y s t : D.k) : (inl x + inr s : DualNumber D.k) * (inl y + inr t) =
    inl (x * y) + inr (x * t + y * s) := TrivSqZeroExt.ext (by simp) (by simp [mul_comm])
theorem card_U : Nat.card (U D f) = Nat.card (RelativeCotangentSpace f →ₗ[OE E] D.k) := by
  refine Nat.card_eq_of_bijective (dv f) ⟨fun u v h => Subtype.ext (AlgHom.ext fun x =>
    TrivSqZeroExt.ext ?_ ?_), fun φ => ?_⟩
  · exact (res_dualNumberObject D (u.1 x)).symm.trans ((res_map D u.1 x).trans ((res_map D v.1 x).symm.trans
      (res_dualNumberObject D (v.1 x))))
  · exact LinearMap.congr_fun h ((RelativeCotangentKernel f).mkQ x)
  · let ψ := fun x => φ ((RelativeCotangentKernel f).mkQ x)
    have hm : ∀ x y : C.R, ψ (x * y) = res D C x * ψ y + res D C y * ψ x := fun x y => by
      obtain ⟨o, ho⟩ := C.res x
      obtain ⟨o', ho'⟩ := C.res y
      set m := x - algebraMap _ _ o
      set m' := y - algebraMap _ _ o'
      have ex : x = algebraMap _ _ o + m := by simp [m]
      have ey : y = algebraMap _ _ o' + m' := by simp [m']
      have e : x * y = algebraMap _ _ (o * o') + o • m' + o' • m + m * m' := by
        rw [ex, ey]; simp only [map_mul, Algebra.smul_def]; ring
      have hK : ∀ z ∈ maximalIdeal C.R ^ 2, (RelativeCotangentKernel f).mkQ z = 0 := fun z hz =>
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (Ideal.mem_sup_right hz))
      have h0 : ψ (m * m') = 0 := by
        show φ ((RelativeCotangentKernel f).mkQ (m * m')) = 0
        rw [hK _ (by rw [sq]; exact Ideal.mul_mem_mul ho ho'), map_zero]
      have hr : ∀ (o : OE E) z, z - algebraMap _ C.R o ∈ maximalIdeal C.R →
          res D C z = algebraMap _ D.k o := fun o z h => by
        rw [← sub_eq_zero, ← AlgHom.commutes (res D C), ← map_sub, res_zero]; exact h
      have hψ : ∀ (o : OE E) z, ψ (algebraMap _ _ o + z) = ψ z := fun o z => by
        simp only [ψ, map_add, mk_alg, zero_add]
      rw [e, hr o x ho, hr o' y ho', ex, ey, hψ, hψ]
      simp only [ψ, map_add, mk_alg, map_smul, zero_add]
      rw [show φ ((RelativeCotangentKernel f).mkQ (m * m')) = 0 from h0, add_zero, Algebra.smul_def, Algebra.smul_def]
    let u : C.R →ₐ[OE E] DualNumber D.k :=
      { toFun x := inl (res D C x) + inr (ψ x)
        map_one' := by rw [show ψ 1 = 0 by simp only [ψ, mk_one, map_zero], map_one]; simp
        map_mul' x y := by rw [inl_add_inr_mul_inl_add_inr, hm, map_mul]
        map_zero' := by simp [ψ]
        map_add' x y := by simp only [ψ, map_add, inl_add, inr_add]; abel
        commutes' o := by
          simp only [ψ, AlgHom.commutes, mk_alg, map_zero, inr_zero, add_zero]; rfl }
    refine ⟨⟨u, fun P m => ?_⟩, ?_⟩
    · obtain ⟨o, ho⟩ := (Rv P).res m
      have : f P m = algebraMap _ _ o + f P (m - algebraMap _ _ o) := by simp
      change snd ((inl _ + inr (ψ (f P m)) : DualNumber D.k)) = 0
      rw [snd_add, snd_inl, snd_inr, zero_add, this]
      simp only [ψ, map_add, mk_alg, zero_add]
      rw [show (RelativeCotangentKernel f).mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (Ideal.mem_sup_left
        (Ideal.mem_iSup_of_mem P (Ideal.mem_map_of_mem _ ho)))), map_zero]
    · refine (RelativeCotangentKernel f).linearMap_qext (LinearMap.ext fun x => ?_)
      change snd (u x) = ψ x
      simp [u]
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {D : Ad E F L ρb} [Finite D.k] {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {C : CompleteNoetherianLocalAlgebra E}
  (f : ∀ P, (Rv P).R →ₐ[OE E] C.R)

theorem exists_generators_maximalIdeal_card_eq : ∃ (g : ℕ) (y : Fin g → C.R), (∀ i, y i ∈ maximalIdeal C.R) ∧
    maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range y) ⊔ lam C ∧
    Nat.card (U D f) = Nat.card D.k ^ g := by
  obtain ⟨g, x, hs, hb⟩ := gens (O := OE E) (M := RelativeCotangentSpace f) (k := D.k) (alg_surj D)
  choose y0 hy0 using fun i => (RelativeCotangentKernel f).mkQ_surjective (x i)
  choose o ho using fun i => C.res (y0 i)
  have hy : ∀ i, (RelativeCotangentKernel f).mkQ (y0 i - algebraMap _ _ (o i)) = x i := fun i => by
    rw [map_sub, mk_alg, sub_zero, hy0]
  refine ⟨g, fun i => y0 i - algebraMap _ _ (o i), ho, le_antisymm ?_ (sup_le (sup_le (loI_maximalIdeal_le f)
    ((Ideal.span_le).2 (Set.range_subset_iff.2 ho))) ((Ideal.span_le).2 fun _ ⟨o, h, e⟩ =>
      e ▸ C.lam o h)), ?_⟩
  · refine Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal C.R).fg_of_isNoetherianRing
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) fun m hm => ?_
    have : (RelativeCotangentKernel f).mkQ m ∈ Submodule.span (OE E) (Set.range x) := hs ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    have h1 : m - ∑ i, c i • (y0 i - algebraMap _ _ (o i)) ∈ RelativeCotangentKernel f := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, ← hc]
      simp only [map_smul, hy, sub_self]
    obtain ⟨k, hk, w, hw, e⟩ := Submodule.mem_sup.1 h1
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hs' : ∑ i, c i • (y0 i - algebraMap _ _ (o i)) ∈ Ideal.span (Set.range fun i =>
        y0 i - algebraMap (OE E) C.R (o i)) :=
      Ideal.sum_mem _ fun i _ => by
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hk' : k ∈ maximalIdeal C.R := sup_le (loI_maximalIdeal_le f) (Ideal.pow_le_self two_ne_zero) hk
    have ht : t • (1 : C.R) ∈ lam C := by
      have : t • (1 : C.R) ∈ maximalIdeal C.R := by
        rw [show t • (1 : C.R) = m - ∑ i, c i • (y0 i - algebraMap _ _ (o i)) - k by rw [← e]; abel]
        exact sub_mem (sub_mem hm (Ideal.span_le.2 (Set.range_subset_iff.2 ho) hs')) hk'
      rw [← Algebra.algebraMap_eq_smul_one] at this ⊢
      exact Ideal.subset_span ⟨t, (alg_mem C).1 this, rfl⟩
    rw [show m = ∑ i, c i • (y0 i - algebraMap _ _ (o i)) + k + t • 1 by rw [add_assoc, e]; abel]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hs'))
    · obtain ⟨k1, h1, k2, h2, rfl⟩ := Submodule.mem_sup.1 hk
      refine add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left h1)))
        (Submodule.mem_sup_right ?_)
      rwa [Ideal.smul_eq_mul, ← sq]
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right ht)
  · rw [card_U, Nat.card_eq_of_bijective _ hb, Nat.card_fun, Nat.card_fin]
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df4
theorem card_eq_card_pow_finrank {k V : Type} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V] :
    Nat.card V = Nat.card k ^ Module.finrank k V := by
  have := Fintype.ofFinite k
  have : Finite V := Module.finite_of_finite k
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k) (V := V)]
theorem card_mat {k : Type} (a : ℕ) : Nat.card (Matrix (Fin a) (Fin a) k) = Nat.card k ^ (a * a) := by
  rw [Matrix, Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul, mul_comm]
end PolarisedDeformation.df4

namespace PolarisedDeformation
open df4 in
theorem D.gen (hS : D.Schur) (hW : D.TWb) (hA : D.AdEx) : D.Gen := by
  intro l a _ E F L T ρb D q N g Q e Rv ρv C r γ f hR hQ he hL hF hC hfin hdim
  have : Finite D.k := fin_k hR.fd
  have hs := ((hA l a E F L T ρb hR).2 D).1
  obtain ⟨B⟩ := bar_ex D hS hR hs.hom
  rw [span_Zc_eq_framedCocycleSubspace] at hfin hdim
  have : Finite (FramedCocycleSubspace F D.ad T Q.set e) := Module.finite_of_finite D.k
  have h1 := count1 hW B hR hs hQ he hL hF hC
  rw [card_eq_card_pow_finrank (k := D.k) (V := FramedCocycleSubspace F D.ad T Q.set e), card_mat] at h1
  have hk : 1 < Nat.card D.k := Finite.one_lt_card
  have h2 : Nat.card (U D f) ≤ Nat.card D.k ^ g := by
    have := h1.trans (Nat.pow_le_pow_right hk.le hdim)
    rw [pow_add, pow_add, pow_one, sq] at this
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right this (by omega))
      (pow_pos (by omega) _)
  obtain ⟨g0, y, hy, hm, hc⟩ := exists_generators_maximalIdeal_card_eq (D := D) f
  rw [hc, Nat.pow_le_pow_iff_right hk] at h2
  refine ⟨fun i => if h : i.1 < g0 then y ⟨i, h⟩ else 0, fun i => by
    dsimp only
    split_ifs
    · exact hy _
    · exact zero_mem _, hm.trans ?_⟩
  congr 2
  refine le_antisymm ((Ideal.span_le).2 fun _ ⟨j, e⟩ => Ideal.subset_span ⟨⟨j, by omega⟩, by
    simp [← e]⟩) ((Ideal.span_le).2 fun _ ⟨i, e⟩ => ?_)
  rw [← e]
  dsimp only
  split_ifs
  · exact Ideal.subset_span ⟨_, rfl⟩
  · exact zero_mem _
end PolarisedDeformation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  (D : Ad E F L ρb) [Finite D.k]

structure SmallExtensionData (R : CompleteNoetherianLocalAlgebra E) (J : Ideal R.R) (n : ℕ) where
  N : ℕ
  A₂ : CompleteNoetherianLocalAlgebra E
  A₁ : CompleteNoetherianLocalAlgebra E
  m₂ : R.R →ₐ[OE E] A₂.R
  p : A₂.R →ₐ[OE E] A₁.R
  S : SquareZeroExtension₄ (Fin n) A₂.R D.k
  b : Fin n → R.R
  hb : J = Ideal.span (Set.range b)
  m₂s : Function.Surjective m₂
  ps : Function.Surjective p
  ker1 : ∀ r, p (m₂ r) = 0 ↔ r ∈ J ⊔ maximalIdeal R.R ^ N
  nil : maximalIdeal A₂.R ^ N = ⊥
  fin : Finite A₂.R
  ρ : ∀ x, S.ρ x = res D A₂ x
  inj : Function.Injective S.κ
  ker : ∀ x, p x = 0 ↔ x ∈ Set.range S.κ
  bi : ∀ i, m₂ (b i) = S.κ (Pi.single i 1)

theorem exists_nonempty_SX (fd : FiniteDimensional ℚ_[l] E) (R : CompleteNoetherianLocalAlgebra E) (J : Ideal R.R)
    (hJ : J ≤ maximalIdeal R.R) : ∃ n, Nonempty (SmallExtensionData D R J n) := by
  let _ : Algebra R.R D.k := (res D R : R.R →+* D.k).toAlgebra
  obtain ⟨n, b', hs, hb⟩ := gens (O := R.R) (M := J) (k := D.k) (res_surj D R)
  choose φ hφ using fun i => hb.2 (Pi.single i 1)
  have hφ' : ∀ i j, φ i (b' j) = (Pi.single i (1 : D.k) : Fin n → D.k) j := fun i j => by
    have := congrFun (hφ i) j; simpa only using this
  let J'' : Ideal R.R := (⨅ i, LinearMap.ker (φ i)).map J.subtype
  have memJ : ∀ j (h : j ∈ J), (∀ i, φ i ⟨j, h⟩ = 0) → j ∈ J'' := fun j h h' =>
    ⟨⟨j, h⟩, Submodule.mem_iInf _ |>.2 fun i => h' i, rfl⟩
  have J_le : J'' ≤ J := fun _ ⟨j, _, e⟩ => e ▸ j.2
  have memJ' : ∀ j (h : j ∈ J''), ∀ i, φ i ⟨j, J_le h⟩ = 0 := fun _ ⟨j, hj, e⟩ i => by
    subst e; exact (Submodule.mem_iInf _).1 hj i
  have P1 : maximalIdeal R.R * J ≤ J'' := Ideal.mul_le.2 fun m hm j hj => memJ _ _ fun i => by
    have := (φ i).map_smul m ⟨j, hj⟩
    rw [show m • (⟨j, hj⟩ : J) = ⟨m * j, J.mul_mem_left m hj⟩ from rfl] at this
    rw [this, Algebra.smul_def]
    change res D R m * _ = 0
    rw [(res_zero D).2 hm, zero_mul]
  choose Lf hL using res_surj D R
  let b : Fin n → R.R := fun i => b' i
  have hbJ : ∀ i, b i ∈ J := fun i => (b' i).2
  have coef : ∀ c : Fin n → R.R, (∀ i, res D R (c i) = 0) → ∑ i, c i * b i ∈ J'' := fun c h =>
    P1 (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ((res_zero D).1 (h i)) (hbJ i))
  have sJ : ∀ c : Fin n → R.R, ∑ i, c i * b i ∈ J := fun c => Ideal.sum_mem _ fun i _ =>
    J.mul_mem_left _ (hbJ i)
  have P3 : ∀ (t : Fin n → D.k) k, φ k ⟨∑ i, Lf (t i) * b i, sJ _⟩ = t k := fun t k => by
    have : (⟨∑ i, Lf (t i) * b i, sJ _⟩ : J) = ∑ i, Lf (t i) • b' i := Subtype.ext (by simp [b])
    rw [this, map_sum]
    simp only [map_smul, hφ', Algebra.smul_def]
    change ∑ i, res D R (Lf (t i)) * _ = _
    simp [hL, Pi.single_apply]
  have P4 : ∀ j (h : j ∈ J), j - ∑ i, Lf (φ i ⟨j, h⟩) * b i ∈ J'' := fun j h => by
    refine memJ _ (sub_mem h (sJ _)) fun k => ?_
    have := congrArg (φ k) (show (⟨j - ∑ i, Lf (φ i ⟨j, h⟩) * b i, sub_mem h (sJ _)⟩ : J) =
      ⟨j, h⟩ - ⟨_, sJ _⟩ from rfl)
    rw [this, map_sub, P3, sub_self]
  obtain ⟨k₀, hk₀⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal R.R) (M := R.R) J
  have AR : maximalIdeal R.R ^ (k₀ + 1) ⊓ J ≤ J'' := by
    have := hk₀ (k₀ + 1) (by omega)
    simp only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at this
    rw [this]
    exact (Ideal.mul_mono_right inf_le_right).trans P1
  set N := k₀ + 1
  let I₂ := J'' ⊔ maximalIdeal R.R ^ N
  let I₁ := J ⊔ maximalIdeal R.R ^ N
  have h21 : I₂ ≤ I₁ := sup_le_sup_right J_le _
  have h1m : I₁ ≤ maximalIdeal R.R := sup_le hJ (Ideal.pow_le_self (by omega))
  let A₂ := quotientCompleteLocal R I₂ (h21.trans h1m)
  let A₁ := quotientCompleteLocal R I₁ h1m
  let m₂ : R.R →ₐ[OE E] A₂.R := Ideal.Quotient.mkₐ (OE E) I₂
  let p : A₂.R →ₐ[OE E] A₁.R := Ideal.Quotient.factorₐ (OE E) h21
  have m₂0 : ∀ r, m₂ r = 0 ↔ r ∈ I₂ := fun r => Ideal.Quotient.eq_zero_iff_mem
  have m₂s : Function.Surjective m₂ := Ideal.Quotient.mk_surjective
  have cz : ∀ c : Fin n → R.R, (∀ i, res D R (c i) = 0) → m₂ (∑ i, c i * b i) = 0 := fun c h =>
    (m₂0 _).2 (Submodule.mem_sup_left (coef c h))
  let κf : (Fin n → D.k) → A₂.R := fun t => m₂ (∑ i, Lf (t i) * b i)
  have hadd : ∀ t s, κf (t + s) = κf t + κf s := fun t s => by
    rw [← sub_eq_zero, sub_add_eq_sub_sub]
    simp only [κf, ← map_sub, ← Finset.sum_sub_distrib, ← sub_mul]
    exact cz _ fun i => by simp [hL]
  let S : SquareZeroExtension₄ (Fin n) A₂.R D.k :=
    { ρ := res D A₂
      κ := AddMonoidHom.mk' κf hadd
      mul := fun x t => by
        obtain ⟨r, rfl⟩ := m₂s x
        change m₂ r * m₂ _ = m₂ _
        rw [← map_mul, ← sub_eq_zero, ← map_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        simp only [← mul_assoc, ← sub_mul]
        exact cz _ fun i => by simp [hL, res_map D m₂ r]
      zero := fun t => by
        change res D A₂ (m₂ _) = 0
        rw [res_map, res_zero]; exact hJ (sJ _) }
  refine ⟨n, ⟨N, A₂, A₁, m₂, p, S, b, ?_, m₂s, fun y => ?_, fun r => Ideal.Quotient.eq_zero_iff_mem,
    ?_, ?_, fun _ => rfl, ?_, fun x => ?_, fun i => ?_⟩⟩
  · have := congrArg (Submodule.map J.subtype) hs
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this.symm
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨m₂ r, rfl⟩
  · rw [quot_max]
    exact (Ideal.map_pow _ _ _).symm.trans ((Ideal.map_eq_bot_iff_le_ker _).2
      (by rw [Ideal.mk_ker]; exact le_sup_right))
  · have := PolarisedDeformation.ca2.fin_pow fd R N
    exact Finite.of_surjective (Ideal.Quotient.factor (le_sup_right : maximalIdeal R.R ^ N ≤ I₂))
      (Ideal.Quotient.factor_surjective _)
  · refine (injective_iff_map_eq_zero S.κ).2 fun t ht => funext fun k => ?_
    have hj : ∑ i, Lf (t i) * b i ∈ I₂ := (m₂0 _).1 ht
    obtain ⟨j'', hj'', m, hm, e⟩ := Submodule.mem_sup.1 hj
    have hmJ : m ∈ J := by rw [eq_sub_of_add_eq' e]; exact sub_mem (sJ _) (J_le hj'')
    have : ∑ i, Lf (t i) * b i ∈ J'' := e ▸ add_mem hj'' (AR ⟨hm, hmJ⟩)
    rw [← P3 t k]; exact memJ' _ this k
  · obtain ⟨r, rfl⟩ := m₂s x
    rw [show p (m₂ r) = 0 ↔ r ∈ I₁ from Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨j, hj, m, hm, rfl⟩ := Submodule.mem_sup.1 h
      refine ⟨fun i => φ i ⟨j, hj⟩, ?_⟩
      change m₂ _ = m₂ (j + m)
      rw [map_add, (m₂0 m).2 (Submodule.mem_sup_right hm), add_zero, eq_comm, ← sub_eq_zero, ← map_sub]
      exact (m₂0 _).2 (Submodule.mem_sup_left (P4 j hj))
    · rintro ⟨t, e⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change p (m₂ r) = 0
      rw [← e]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.mem_sup_left (sJ _))
  · change m₂ (b i) = m₂ _
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    have : ∑ j, Lf ((Pi.single i (1 : D.k) : Fin n → D.k) j) * b j - b i =
        ∑ j, (Lf ((Pi.single i (1 : D.k) : Fin n → D.k) j) - (Pi.single i (1 : R.R) : Fin n → R.R) j) * b j := by
      simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    rw [this]
    exact cz _ fun j => by by_cases h : j = i <;> simp [h, hL, Pi.single_apply]
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {D : Ad E F L ρb} [Finite D.k]

theorem der {A A₁ R' : CompleteNoetherianLocalAlgebra E} (S : SquareZeroExtension₄ Unit A.R D.k) (hρ : ∀ x, S.ρ x = res D A x)
    (hi : Function.Injective S.κ) (p : A.R →ₐ[OE E] A₁.R) (hk : ∀ x, p x = 0 ↔ x ∈ Set.range S.κ)
    (Φ₁ Φ₂ : R'.R →ₐ[OE E] A.R) (h : p.comp Φ₁ = p.comp Φ₂) :
    ∃ w : R'.R →ₐ[OE E] (DualNumberObject D).R, ∀ r, S.κ (fun _ => snd (w r : DualNumber D.k)) = Φ₁ r - Φ₂ r := by
  have ex : ∀ r, ∃ c : D.k, S.κ (fun _ => c) = Φ₁ r - Φ₂ r := fun r => by
    obtain ⟨t, ht⟩ := (hk (Φ₁ r - Φ₂ r)).1 (by rw [map_sub, sub_eq_zero]; exact AlgHom.congr_fun h r)
    exact ⟨t (), by rw [← ht]⟩
  choose δ hδ using ex
  have k0 : S.κ (fun _ : Unit => (0 : D.k)) = 0 := map_zero S.κ
  have hδ' : ∀ r c, S.κ (fun _ => c) = Φ₁ r - Φ₂ r → δ r = c := fun r c e =>
    congrFun (hi ((hδ r).trans e.symm)) ()
  have hres : ∀ (Φ : R'.R →ₐ[OE E] A.R) r, S.ρ (Φ r) = res D R' r := fun Φ r => by
    rw [hρ, res_map]
  let w : R'.R →ₐ[OE E] DualNumber D.k :=
    { toFun r := inl (res D R' r) + inr (δ r)
      map_one' := by
        rw [map_one, hδ' 1 0 (by rw [map_one, map_one, sub_self, k0])]; simp
      map_mul' x y := by
        rw [inl_add_inr_mul_inl_add_inr, map_mul, hδ' (x * y) (res D R' x * δ y + res D R' y * δ x)]
        have e1 := S.mul (Φ₁ x) (fun _ => δ y)
        have e2 := S.mul (Φ₂ y) (fun _ => δ x)
        rw [hδ, hres] at e1
        rw [hδ, hres] at e2
        rw [show (fun _ : Unit => res D R' x * δ y + res D R' y * δ x) =
          (res D R' x • fun _ : Unit => δ y) + (res D R' y • fun _ : Unit => δ x) from rfl,
          map_add, ← e1, ← e2, map_mul, map_mul]
        ring
      map_zero' := by
        rw [map_zero, hδ' 0 0 (by rw [map_zero, map_zero, sub_self, k0])]; simp
      map_add' x y := by
        rw [map_add, hδ' (x + y) (δ x + δ y) (by
          rw [show (fun _ : Unit => δ x + δ y) = (fun _ => δ x) + (fun _ => δ y) from rfl, map_add,
            hδ, hδ, map_add, map_add]; ring)]
        simp only [inl_add, inr_add]; abel
      commutes' o := by
        rw [AlgHom.commutes, hδ' _ 0 (by rw [AlgHom.commutes, AlgHom.commutes, sub_self, k0])]
        simp only [inr_zero, add_zero]
        exact (inlAlgHom (OE E) D.k D.k).commutes o }
  exact ⟨w, fun r => by
    change S.κ (fun _ => snd (inl _ + inr (δ r) : DualNumber D.k)) = _
    simpa using hδ r⟩
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {D : Ad E F L ρb} [Finite D.k]

theorem auxiliaryRing_ex {R : CompleteNoetherianLocalAlgebra E} {J : Ideal R.R} {n : ℕ} (X : SmallExtensionData D R J n) (u : Fin n → D.k) (hu : u ≠ 0) :
    ∃ (Au : CompleteNoetherianLocalAlgebra E) (mu : X.A₂.R →ₐ[OE E] Au.R) (pu : Au.R →ₐ[OE E] X.A₁.R) (S' : SquareZeroExtension₄ Unit Au.R D.k),
      Function.Surjective mu ∧ pu.comp mu = X.p ∧ (∀ x, S'.ρ x = res D Au x) ∧
      Function.Injective S'.κ ∧ (∀ y, pu y = 0 ↔ y ∈ Set.range S'.κ) ∧
      (∀ t, mu (X.S.κ t) = S'.κ (fun _ => ∑ i, u i * t i)) ∧ maximalIdeal Au.R ^ X.N = ⊥ := by
  let lam : (Fin n → D.k) → D.k := fun t => ∑ i, u i * t i
  have op_add₂ : ∀ t s, lam (t + s) = lam t + lam s := fun t s => by
    simp [lam, mul_add, Finset.sum_add_distrib]
  have lsm : ∀ (c : D.k) t, lam (c • t) = c * lam t := fun c t => by
    simp [lam, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  let Ku : Ideal X.A₂.R :=
    { carrier := {x | ∃ t, lam t = 0 ∧ X.S.κ t = x}
      zero_mem' := ⟨0, by simp [lam], map_zero _⟩
      add_mem' := fun ⟨t, h, e⟩ ⟨s, h', e'⟩ => ⟨t + s, by rw [op_add₂, h, h', add_zero], by
        rw [map_add, e, e']⟩
      smul_mem' := fun c _ ⟨t, h, e⟩ => ⟨X.S.ρ c • t, by rw [lsm, h, mul_zero], by
        rw [← X.S.mul, e]; rfl⟩ }
  have hK : Ku ≤ maximalIdeal X.A₂.R := fun _ ⟨t, _, e⟩ => e ▸ (res_zero D).1
    ((X.ρ _).symm.trans (X.S.zero t))
  let Au := quotientCompleteLocal X.A₂ Ku hK
  let mu : X.A₂.R →ₐ[OE E] Au.R := Ideal.Quotient.mkₐ (OE E) Ku
  have pK : ∀ x ∈ Ku, X.p x = 0 := fun _ ⟨t, _, e⟩ => (X.ker _).2 ⟨t, e⟩
  let pu : Au.R →ₐ[OE E] X.A₁.R := Ideal.Quotient.liftₐ Ku X.p pK
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu
  let w₀ : Fin n → D.k := Pi.single i₀ (u i₀)⁻¹
  have lw : lam w₀ = 1 := by simp [lam, w₀, Pi.single_apply]; exact mul_inv_cancel₀ hi₀
  have mu0 : ∀ t, lam t = 0 → mu (X.S.κ t) = 0 := fun t h =>
    Ideal.Quotient.eq_zero_iff_mem.2 ⟨t, h, rfl⟩
  let κ' : D.k →+ Au.R := AddMonoidHom.mk' (fun c => mu (X.S.κ (c • w₀))) fun c d => by
    rw [add_smul, map_add, map_add]
  have form : ∀ t, mu (X.S.κ t) = κ' (lam t) := fun t => by
    change _ = mu _
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact mu0 _ (by rw [sub_eq_add_neg, op_add₂, ← neg_smul, lsm, lw]; ring)
  let S' : SquareZeroExtension₄ Unit Au.R D.k :=
    { ρ := res D Au
      κ := κ'.comp (Pi.evalAddMonoidHom (fun _ : Unit => D.k) ())
      mul := fun y t => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ku) y
        change mu x * mu (X.S.κ (t () • w₀)) = mu (X.S.κ ((res D Au (mu x) * t ()) • w₀))
        rw [← map_mul, X.S.mul, X.ρ, res_map, smul_smul]
      zero := fun t => by
        change res D Au (mu _) = 0
        rw [res_map, ← X.ρ]; exact X.S.zero _ }
  refine ⟨Au, mu, pu, S', Ideal.Quotient.mk_surjective, AlgHom.ext fun _ => rfl, fun _ => rfl,
    (injective_iff_map_eq_zero S'.κ).2 fun t ht => funext fun _ => ?_, fun y => ?_,
    fun t => form t, ?_⟩
  · obtain ⟨s, h, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 ht
    have := X.inj e
    rw [this, lsm, lw, mul_one] at h
    exact h
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ku) y
    change X.p x = 0 ↔ _
    rw [X.ker]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨fun _ => lam t, (form t).symm⟩
    · rintro ⟨t, e⟩
      obtain ⟨s, -, hs⟩ := Ideal.Quotient.eq_zero_iff_mem.1
        (show mu (x - X.S.κ (t () • w₀)) = 0 by rw [map_sub]; exact sub_eq_zero.2 e.symm)
      exact ⟨t () • w₀ + s, by rw [map_add, hs]; abel⟩
  · rw [quot_max]
    exact (Ideal.map_pow _ _ _).symm.trans (by rw [X.nil]; exact Ideal.map_bot)
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} {D : Ad E F L ρb} [Finite D.k]

theorem nil_of_surj {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (hf : Function.Surjective f) {N}
    (h : maximalIdeal A.R ^ N = ⊥) : maximalIdeal B.R ^ N = ⊥ := by
  rw [← map_maximalIdeal_of_surjective (f : A.R →+* B.R) hf, ← Ideal.map_pow, h, Ideal.map_bot]

theorem rs_epsO_eq_modCyclotomicCharacter (g : G) : rs E (integralCyclotomicChar E g) = ZMod.castHom (dvd_refl l) (kl l) (modCyclotomicCharacter l g) := by
  obtain ⟨e, h1, h2⟩ := eps_res (l := l) g
  rw [← h2]
  exact congrArg (IsLocalRing.residue (Ol l)) (Subtype.ext (by rw [h1]; rfl))

omit [Finite D.k] in
theorem H0_zero (hS : PolarisedDeformation.D.Schur) (hR : Res F L T E ρb) (hg : ∃ g ∈ Gal L, g ∉ Gal (cyc l)) :
    Submodule.span D.k (GreenbergWilesCohomology.H0 F D.ad') = ⊥ := by
  rw [Submodule.span_eq_bot]
  intro m hm
  have e1 : ∀ g ∈ Gal (cyc l), D.e g = 1 := fun g hg => D.ι.injective (by
    rw [D.e_eq, rs_epsO_eq_modCyclotomicCharacter, modCyclotomicCharacter_one hg]; simp)
  obtain ⟨μ, hμ⟩ := schur_k D hS hR m fun g hg => by
    have := hm g (Gal_anti hR.cm.le hg.1)
    rwa [D.tw g (Gal_anti hR.cm.le hg.1), e1 g hg.2, one_smul] at this
  obtain ⟨g₀, h0, h1⟩ := hg
  have := hm g₀ (Gal_anti hR.cm.le h0)
  rw [D.tw g₀ (Gal_anti hR.cm.le h0), hμ, map_smul, ad_one h0, smul_smul] at this
  have he : D.e g₀ ≠ 1 := fun e => h1 (by
    have he1 : modCyclotomicCharacter l g₀ = 1 := Units.ext ((ZMod.castHom (dvd_refl l) (kl l)).injective (by
      rw [← rs_epsO_eq_modCyclotomicCharacter, ← D.e_eq, e, map_one, Units.val_one, map_one]))
    have : Fact (1 < l) := ⟨(Fact.out : l.Prime).one_lt⟩
    exact mem_Gal_cyc.2 fun z hz => by simpa [he1, ZMod.val_one] using modCyclotomicCharacter_spec₂ (l := l) g₀ hz)
  have hμ0 : μ = 0 := by
    by_contra h
    have := congrFun (congrFun this ⟨0, hR.odd.pos⟩) ⟨0, hR.odd.pos⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact he (mul_right_cancel₀ h (this.trans (one_mul μ).symm))
  rw [hμ, hμ0, zero_smul]

theorem relA (hW : PolarisedDeformation.D.TWb) (hS : PolarisedDeformation.D.Schur) (hCop : C.Cop) (B : Bar D) (hR : Res F L T E ρb)
    {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv C r γ f} (hL : AreUniversalLocalLifts L ρb Rv ρv)
    (hF : IsFrm F L T ρb (TaylorWilesData₂.nil E) C r γ) (hC : Cls L ρv r γ f) :
    ∃ (g : ℕ) (R : CompleteNoetherianLocalAlgebra E) (f' : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R) (π : R.R →ₐ[OE E] C.R),
      IsCop Rv g R f' x ∧ Function.Surjective π ∧ (∀ P, π.comp (f' P) = f P) ∧
      Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T ∅ fun _ => 0)) ∧
      Module.finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T ∅ fun _ => 0)) ≤ g + a ^ 2 + 1 ∧
      ∀ w : R.R →ₐ[OE E] (DualNumberObject D).R, (∀ P m, snd (w (f' P m) : DualNumber D.k) = 0) →
        ∀ j ∈ RingHom.ker π, w j = 0 := by
  obtain ⟨g, y, hy, hm, hc⟩ := exists_generators_maximalIdeal_card_eq (D := D) f
  obtain ⟨⟨R, f', x, hcop⟩, h2⟩ := hCop l E T Rv g hR.fd
  have hmR := (h2 R f' x hcop).1
  obtain ⟨π, ⟨hπf, hπx⟩, -⟩ := hcop.up C f y hy
  have hπ : Function.Surjective π := PolarisedDeformation.ca1.surj_hom π (by
    rw [hm]
    refine sup_le (sup_le (iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun m hm' => ?_)
      ((Ideal.span_le).2 ?_)) ((Ideal.span_le).2 ?_)
    · rw [Ideal.mem_comap, ← hπf P, AlgHom.comp_apply]
      exact Ideal.mem_map_of_mem _ (map_max (f' P) hm')
    · rintro _ ⟨i, rfl⟩
      rw [← hπx i]; exact Ideal.mem_map_of_mem _ (hcop.mem i)
    · rintro _ ⟨o, h, rfl⟩
      rw [← π.commutes]; exact Ideal.mem_map_of_mem _ (R.lam o h))
  have : Finite (U D f) := Nat.finite_of_card_ne_zero (by rw [hc]; exact (pow_ne_zero _ Finite.card_pos.ne'))
  obtain ⟨hfin, hcard⟩ := count2 hW hS B hR hL hF hC
  let res' : U D f → U D f' := fun v => ⟨v.1.comp π, fun P m => by
    rw [AlgHom.comp_apply, ← AlgHom.comp_apply π (f' P), hπf P]; exact v.2 P m⟩
  have inj1 : Function.Injective res' := fun v v' e => Subtype.ext (AlgHom.ext fun c => by
    obtain ⟨r', rfl⟩ := hπ c
    exact AlgHom.congr_fun (congrArg Subtype.val e) r')
  have fst_eq : ∀ (w : R.R →ₐ[OE E] (DualNumberObject D).R) r, fst (w r : DualNumber D.k) = res D R r := fun w r =>
    (res_dualNumberObject D (w r)).symm.trans (res_map D w r)
  have inj2 : Function.Injective fun w : U D f' => fun i => snd (w.1 (x i) : DualNumber D.k) := by
    intro w w' e
    obtain ⟨_, -, hu⟩ := hcop.up (DualNumberObject D) (fun P => w.1.comp (f' P)) (fun i => w.1 (x i))
      fun i => map_max w.1 (hcop.mem i)
    refine Subtype.ext ((hu w.1 ⟨fun _ => rfl, fun _ => rfl⟩).trans (hu w'.1 ⟨fun P => AlgHom.ext fun m =>
      TrivSqZeroExt.ext ((fst_eq _ _).trans (fst_eq _ _).symm) ((w'.2 P m).trans (w.2 P m).symm),
      fun i => TrivSqZeroExt.ext ((fst_eq _ _).trans (fst_eq _ _).symm) (congrFun e i).symm⟩).symm)
  have : Finite (U D f') := Finite.of_injective _ inj2
  have c2 : Nat.card (U D f') ≤ Nat.card (U D f) := by
    rw [hc, ← Nat.card_fin g, ← Nat.card_fun]
    exact Nat.card_le_card_of_injective _ inj2
  have bij := inj1.bijective_of_nat_card_le c2
  have hk : 1 < Nat.card D.k := Finite.one_lt_card
  have hZ : Module.Finite D.k (FramedCocycleSubspace F D.ad T ∅ fun _ => 0) := Module.Finite.of_finite
  refine ⟨g, R, f', x, π, hcop, hπ, hπf, by rw [span_Zc_eq_framedCocycleSubspace]; exact hZ, ?_, fun w hw j hj => ?_⟩
  · rw [span_Zc_eq_framedCocycleSubspace, ← Nat.pow_le_pow_iff_right hk, ← card_eq_card_pow_finrank, pow_add, pow_add, pow_one, sq,
      ← card_mat, ← hc]
    exact hcard
  · obtain ⟨v, hv⟩ := bij.2 ⟨w, hw⟩
    have hv' : v.1.comp π = w := congrArg Subtype.val hv
    rw [← hv']
    change v.1 (π j) = 0
    rw [(RingHom.mem_ker).1 hj, map_zero]
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} {D : Ad E F L ρb} [Finite D.k]

omit [Finite D.k] in
theorem map_res {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (γ : GLSemidirectTwo a A.R) :
    GLSemidirectTwo.map (res D B : B.R →+* D.k) (GLSemidirectTwo.map (f : A.R →+* B.R) γ) = GLSemidirectTwo.map (res D A : A.R →+* D.k) γ :=
  GLSemidirectTwo.ext (rg_gm_algHom D f γ.g) rfl

theorem exists_semidirect_lift_gLift (hW : PolarisedDeformation.D.TWb) (B : Bar D) (hR : Res F L T E ρb) {C R : CompleteNoetherianLocalAlgebra E} {r γ}
    (hF : IsFrm F L T ρb (TaylorWilesData₂.nil E) C r γ) {π : R.R →ₐ[OE E] C.R} (hπ : Function.Surjective π) {n}
    (X : SmallExtensionData D R (RingHom.ker π) n) :
    ∃ (ψ₁ : C.R →ₐ[OE E] X.A₁.R) (γ' : T → GL (Fin a) X.A₂.R) (s₁ : G → GLSemidirectTwo a X.A₁.R),
      (∀ r, ψ₁ (π r) = X.p (X.m₂ r)) ∧ (∀ P, gm (X.p : X.A₂.R →+* X.A₁.R) (γ' P) =
        gm (ψ₁ : C.R →+* X.A₁.R) (γ P)) ∧ IsHom (Gal F) s₁ ∧ Sm (Gal F) s₁ ∧
      (∀ g ∈ Gal L, s₁ g = inc (tw (chi E a _) (push (ψ₁ : C.R →+* X.A₁.R) r) g)) ∧
      (∀ g ∈ Gal F, GLSemidirectTwo.map (res D X.A₁ : X.A₁.R →+* D.k) (s₁ g) = B.σ g) ∧
      PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) X.A₁ (push (ψ₁ : C.R →+* X.A₁.R) r) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (R₁ := OE E) (A := R.R) (B := C.R) (f := π) hπ
  have hk : RingHom.ker π ≤ RingHom.ker (X.p.comp X.m₂) := fun j hj =>
    (X.ker1 j).2 (Submodule.mem_sup_left hj)
  let ψ₁ : C.R →ₐ[OE E] X.A₁.R := (Ideal.Quotient.liftₐ (RingHom.ker π) (X.p.comp X.m₂)
    fun j hj => hk hj).comp e.symm.toAlgHom
  have hψ : ∀ r, ψ₁ (π r) = X.p (X.m₂ r) := fun r => by
    change Ideal.Quotient.liftₐ (RingHom.ker π) (X.p.comp X.m₂) (fun j hj => hk hj) (e.symm (π r)) = _
    rw [show e.symm (π r) = Ideal.Quotient.mk _ r from e.symm_apply_eq.2 rfl]; rfl
  have nil1 := nil_of_surj X.p X.ps X.nil
  obtain ⟨hg, hγ⟩ := frm_one D hF hW hR (N := 0) ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ ψ₁
  choose γ' hγ' using fun P => GL_surj X.p X.ps (gm (ψ₁ : C.R →+* X.A₁.R) (γ P))
  obtain ⟨s, s1, s2, s3, s4⟩ := B.ext X.A₁ X.N _ nil1 hg.lift hg.pol
  exact ⟨ψ₁, γ', s, hψ, hγ', s1, s2, s3, s4, hg⟩
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} {D : Ad E F L ρb} [Finite D.k]

theorem conj_hom {A : Type} [CommRing A] {H : Subgroup G} {t : Rep a A} (h : IsHom H t) (Y : GL (Fin a) A) :
    IsHom H (fun g => inc (Y⁻¹ * t g * Y)) := fun x hx y hy => by
  beta_reduce
  rw [h x hx y hy, ← map_mul]; congr 1; group

open Classical in
theorem obstruction_application (hOB : GreenbergWilesCohomology.LiftingObstructions) (hA : PolarisedDeformation.D.AdEx) (hS : PolarisedDeformation.D.Schur) (B : Bar D) (hR : Res F L T E ρb)
    (hl2 : l ≠ 2) (hcyc : ∃ g ∈ Gal L, g ∉ Gal (cyc l)) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv} {C : CompleteNoetherianLocalAlgebra E} {r γ f}
    (hL : AreUniversalLocalLifts L ρb Rv ρv) (hC : Cls L ρv r γ f) {R : CompleteNoetherianLocalAlgebra E} {f' : ∀ P, (Rv P).R →ₐ[OE E] R.R}
    {π : R.R →ₐ[OE E] C.R} (hπf : ∀ P, π.comp (f' P) = f P) {n g : ℕ} (X : SmallExtensionData D R (RingHom.ker π) n)
    (hZ : Module.finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T ∅ fun _ => 0)) ≤ g + a ^ 2 + 1)
    (ψ₁ : C.R →ₐ[OE E] X.A₁.R) (γ' : T → GL (Fin a) X.A₂.R) (s₁ : G → GLSemidirectTwo a X.A₁.R)
    (hψ : ∀ r, ψ₁ (π r) = X.p (X.m₂ r))
    (hγ' : ∀ P, gm (X.p : X.A₂.R →+* X.A₁.R) (γ' P) = gm (ψ₁ : C.R →+* X.A₁.R) (γ P))
    (s1 : IsHom (Gal F) s₁) (s2 : Sm (Gal F) s₁)
    (s3 : ∀ g ∈ Gal L, s₁ g = inc (tw (chi E a _) (push (ψ₁ : C.R →+* X.A₁.R) r) g))
    (s4 : ∀ g ∈ Gal F, GLSemidirectTwo.map (res D X.A₁ : X.A₁.R →+* D.k) (s₁ g) = B.σ g)
    (hg1 : PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) X.A₁ (push (ψ₁ : C.R →+* X.A₁.R) r))
    (hlt : g + 1 + Module.finrank ℚ F * (a * (a - 1) / 2) < n) :
    ∃ (u : Fin n → D.k) (s : G → GLSemidirectTwo a X.A₂.R) (β : Ideal Zb → Fin n → Matrix (Fin a) (Fin a) D.k),
      u ≠ 0 ∧ (∀ g ∈ Gal F, GLSemidirectTwo.map (X.p : X.A₂.R →+* X.A₁.R) (s g) = s₁ g) ∧ Sm (Gal F) s ∧
      (∀ g ∈ Gal F, ∀ h ∈ Gal F, ∃ v, ∑ i, u i • v i = 0 ∧ s (g * h) = X.S.io v * s g * s h) ∧
      (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g ∈ Ine P ⊓ Gal F,
        ∃ v, ∑ i, u i • v i = 0 ∧ s g = X.S.io v) ∧
      ∀ P : T, ∀ g ∈ loc L P.1, ∃ v, ∑ i, u i • v i = 0 ∧ s g = X.S.io v * (X.S.io (β P) *
        inc ((γ' P)⁻¹ * tw (chi E a _) (push ((X.m₂.comp (f' P)) : (Rv P).R →+* X.A₂.R) (ρv P)) g *
          γ' P) * (X.S.io (β P))⁻¹) := by
  have hs := ((hA l a E F L T ρb hR).2 D)
  have nil2 := X.nil
  have := X.fin
  let τ : Ideal Zb → G → GLSemidirectTwo a X.A₂.R := fun P g => if h : P ∈ T then
    inc ((γ' ⟨P, h⟩)⁻¹ * tw (chi E a _) (push ((X.m₂.comp (f' ⟨P, h⟩)) : (Rv _).R →+* X.A₂.R)
      (ρv ⟨P, h⟩)) g * γ' ⟨P, h⟩) else 1
  have hρ : (X.S.ρ : X.A₂.R →+* D.k) = (res D X.A₂ : X.A₂.R →+* D.k) := RingHom.ext X.ρ
  have le := Gal_anti hR.cm.le
  obtain ⟨u, hu, s, β, o1, o2, o3, o4, o5⟩ := hOB l F D.k _ _ D.ad D.ad' D.B T (a * (a - 1) / 2) n
    (GLSemidirectTwo a X.A₁.R) (GLSemidirectTwo a X.A₂.R) (GLSemidirectTwo.map (X.p : X.A₂.R →+* X.A₁.R)) X.S.io s₁ τ hs.1 hl2
    (fun c hc h => (hs.2.1 c hc h).le)
    (fun y => let ⟨z, hz⟩ := GL_surj X.p X.ps y.g; ⟨⟨z, y.b⟩, GLSemidirectTwo.ext hz rfl⟩)
    (X.S.io_injective₄ X.inj) X.S.kernelInclusion_add (fun γ => X.S.map_eq_one_iff_mem_range_io _ X.ker γ)
    (fun g hg γ h v => by
      rw [SquareZeroExtension₄.conj_kernelInclusion, hρ, ← map_res X.p, show GLSemidirectTwo.map (X.p : X.A₂.R →+* X.A₁.R) γ = s₁ g from h, s4 g hg]
      simp only [B.ad g hg])
    s1 s2 (fun P hP ho g hg => by
      have h := hR.cm.unr P hP hg
      rw [s3 g h, tw, chi_eq_one_of_mem_inertia hP (hR.ell P hP ho) hg.1, hg1.unr P hP ho (fun i => i.elim0) g ⟨hg.1, h⟩]
      simp)
    (fun P hP => by
      simp only [τ, hP, dif_pos]
      have hloc : loc F P ≤ loc L P := fun g hg => ⟨hg.1, hR.split P hP hg⟩
      have hl := lift_push ((hL ⟨P, hP⟩).1) (𝔠 := maximalIdeal X.A₂.R) (X.m₂.comp (f' ⟨P, hP⟩))
        fun y hy => Ideal.mem_comap.2 (map_max (X.m₂.comp (f' ⟨P, hP⟩)) hy)
      refine ⟨fun x hx y hy => conj_hom (tw_hom _ hl.hom) _ x (hloc hx) y (hloc hy), ?_, fun g hg => ?_⟩
      · have := smooth_twist (smooth_chi (E := E) (a := a) (l_pow nil2)) (sm_of_cont_of_pow_eq_bot nil2 hl.cont)
        exact smooth_of_smooth_pair this this fun g hg h _ => by rw [h (hloc hg), mul_one, inv_mul_cancel, map_one]
      · rw [map_inc, s3 g (hloc hg).2]
        congr 1
        rw [map_mul, map_mul, map_inv, hγ', gm_tw, tw, tw]
        have e1 : push (X.p : X.A₂.R →+* X.A₁.R) (push (X.m₂.comp (f' ⟨P, hP⟩) : (Rv _).R →+* X.A₂.R)
            (ρv ⟨P, hP⟩)) g = gm (ψ₁ : C.R →+* X.A₁.R) (cj (γ ⟨P, hP⟩) r g) := by
          rw [← hC ⟨P, hP⟩ g (hloc hg)]
          ext i j
          change X.p (X.m₂ (f' _ _)) = ψ₁ (f _ _)
          rw [← hψ, ← AlgHom.comp_apply π, hπf]
        rw [e1, cj, map_mul, map_mul, map_inv, ← mul_assoc _ (sc _), sc_comm]
        change _ = sc _ * gm (ψ₁ : C.R →+* X.A₁.R) (r g)
        group)
    (by
      rw [H0_zero hS hR hcyc, finrank_bot, Module.finrank_matrix, Module.finrank_self, mul_one,
        Fintype.card_fin, add_zero]
      rw [sq] at hZ
      linarith)
  refine ⟨u, s, β, hu, o1, o2, o3, o4, fun P g hg => ?_⟩
  obtain ⟨v, hv, e⟩ := o5 P.1 P.2 g ⟨hg.1, le hg.2⟩
  exact ⟨v, hv, by rw [e]; simp only [τ, dif_pos P.2]⟩
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} {D : Ad E F L ρb} [Finite D.k]

theorem conj_eq_of_twist_eq_conj {A : Type} [CommRing A] (ψ : G →* Aˣ) {r t : Rep a A} {Γ : GL (Fin a) A} {g}
    (h : tw ψ r g = Γ⁻¹ * tw ψ t g * Γ) : cj Γ r g = t g := by
  have : tw ψ (cj Γ r) g = tw ψ t g := by rw [twist_cj_apply, h]; group
  exact mul_left_cancel this

theorem push_push {A B C' : Type} [CommRing A] [CommRing B] [CommRing C'] (f : B →+* C') (h : A →+* B)
    (ρ : Rep a A) : push f (push h ρ) = push (f.comp h) ρ := rfl

theorem rel_contra (hW : PolarisedDeformation.D.TWb) (hS : PolarisedDeformation.D.Schur) (hOB : GreenbergWilesCohomology.LiftingObstructions) (hA : PolarisedDeformation.D.AdEx) (B : Bar D)
    (hR : Res F L T E ρb) (hl2 : l ≠ 2) (hcyc : ∃ g ∈ Gal L, g ∉ Gal (cyc l)) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv}
    {C : CompleteNoetherianLocalAlgebra E} {r γ f} (hL : AreUniversalLocalLifts L ρb Rv ρv) (hF : IsFrm F L T ρb (TaylorWilesData₂.nil E) C r γ)
    (hC : Cls L ρv r γ f) {R : CompleteNoetherianLocalAlgebra E} {f' : ∀ P, (Rv P).R →ₐ[OE E] R.R} {π : R.R →ₐ[OE E] C.R}
    (hπ : Function.Surjective π) (hπf : ∀ P, π.comp (f' P) = f P) {n g : ℕ}
    (X : SmallExtensionData D R (RingHom.ker π) n)
    (hZ : Module.finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T ∅ fun _ => 0)) ≤ g + a ^ 2 + 1)
    (hU : ∀ w : R.R →ₐ[OE E] (DualNumberObject D).R, (∀ P m, snd (w (f' P m) : DualNumber D.k) = 0) →
        ∀ j ∈ RingHom.ker π, w j = 0)
    (hlt : g + 1 + Module.finrank ℚ F * (a * (a - 1) / 2) < n) : False := by
  obtain ⟨ψ₁, γ', s₁, hψ, hγ', s1, s2, s3, s4, hg1⟩ := exists_semidirect_lift_gLift hW B hR hF hπ X
  obtain ⟨u, s, β, hu, o1, o2, o3, o4, o5⟩ := obstruction_application hOB hA hS B hR hl2 hcyc hL hC hπf X hZ ψ₁ γ' s₁
    hψ hγ' s1 s2 s3 s4 hg1 hlt
  obtain ⟨Au, mu, pu, S', hmu, hpu, hρ', hinj', hker', hform, hnil⟩ := auxiliaryRing_ex X u hu
  have le := Gal_anti hR.cm.le
  have kill : ∀ v : Fin n → Matrix (Fin a) (Fin a) D.k, ∑ i, u i • v i = 0 →
      GLSemidirectTwo.map (mu : X.A₂.R →+* Au.R) (X.S.io v) = 1 := fun v hv => by
    refine GLSemidirectTwo.ext (Units.ext ?_) rfl
    ext i j
    change mu ((1 + X.S.KernelMatrixMap v) i j) = (1 : Matrix (Fin a) (Fin a) Au.R) i j
    have h0 : (fun _ : Unit => ∑ m, u m * v m i j) = 0 := funext fun _ => by
      have := congrFun (congrFun hv i) j
      simpa [Matrix.sum_apply] using this
    rw [Matrix.add_apply, map_add, SquareZeroExtension₄.KM_apply_eq_kappa, hform, h0, map_zero, add_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  let su : G → GLSemidirectTwo a Au.R := fun g => GLSemidirectTwo.map (mu : X.A₂.R →+* Au.R) (s g)
  have hsu : ∀ g ∈ Gal F, GLSemidirectTwo.map (pu : Au.R →+* X.A₁.R) (su g) = s₁ g := fun g hg => by
    rw [← o1 g hg, map_map]
    exact congrArg (fun h : X.A₂.R →+* X.A₁.R => GLSemidirectTwo.map h (s g)) (congrArg AlgHom.toRingHom hpu)
  obtain ⟨ru, hru, eru⟩ := exists_globalLift_of_hom B hR Au hnil (s := su)
    (fun x hx y hy => by
      obtain ⟨v, hv, e⟩ := o3 x hx y hy
      simp only [su, e, map_mul, kill v hv, one_mul])
    (smooth_of_smooth_pair o2 o2 fun g hg h _ => by simp only [su, h hg, map_one])
    (fun g hg => by rw [← map_res pu, hsu g hg, s4 g hg])
    (fun P hP ho g hg => by
      obtain ⟨v, hv, e⟩ := o4 P hP ho g hg
      simp only [su, e, kill v hv])
  let Z : T → GL (Fin a) Au.R := fun P => gm (mu : X.A₂.R →+* Au.R) (X.S.I (β P))
  let Γu : T → GL (Fin a) Au.R := fun P => gm (mu : X.A₂.R →+* Au.R) (γ' P) * (Z P)⁻¹
  let t : T → Rep a Au.R := fun P => push (mu.comp (X.m₂.comp (f' P)) : (Rv P).R →+* Au.R) (ρv P)
  have loc : ∀ P : T, ∀ g ∈ loc L P.1, cj (Γu P) ru g = t P g := fun P g hg => by
    obtain ⟨v, hv, e⟩ := o5 P g hg
    have h1 := (eru g hg.2).symm.trans (show su g = GLSemidirectTwo.map (mu : X.A₂.R →+* Au.R) (s g) from rfl)
    rw [e, map_mul, kill v hv, one_mul, map_mul, map_mul, map_inv, SquareZeroExtension₄.io, map_inc, map_inc,
      ← map_inv, ← map_mul, ← map_mul] at h1
    apply conj_eq_of_twist_eq_conj (chi E a Au.R)
    rw [inc_inj h1, map_mul, map_mul, map_inv, gm_tw mu]
    simp only [Γu, Z, t, push_push]
    group
    rfl
  have hρ : (X.S.ρ : X.A₂.R →+* D.k) = (res D X.A₂ : X.A₂.R →+* D.k) := RingHom.ext X.ρ
  have pI : ∀ P, gm (X.p : X.A₂.R →+* X.A₁.R) (X.S.I (β P)) = 1 := fun P =>
    (X.S.ker_I _ X.ker _).2 ⟨_, rfl⟩
  have hΓ : ∀ P, One Au (Γu P) := fun P => (one_iff D).2 (by
    simp only [Γu, Z, map_mul, map_inv, rg_gm_algHom]
    have hI : rg D X.A₂ (X.S.I (β P)) = 1 := by have := X.S.I_ρ (β P); rwa [hρ] at this
    rw [← rg_gm_algHom D X.p, hγ', rg_gm_algHom, (one_iff D).1 (hF.2.1 P), hI, inv_one, one_mul])
  obtain ⟨Fu, ⟨β₀, hβ₀, e1, e2⟩, -⟩ := hF.2.2 Au ru Γu hru hΓ
  have FP : ∀ P, Fu.comp (f P) = mu.comp (X.m₂.comp (f' P)) := fun P => by
    obtain ⟨_, -, huq⟩ := (hL P).2 Au (t P) (lift_push (hL P).1 (𝔠 := maximalIdeal Au.R) _
      fun y hy => Ideal.mem_comap.2 (map_max (mu.comp (X.m₂.comp (f' P))) hy))
    refine (huq _ fun g hg => ?_).trans (huq _ fun g hg => rfl).symm
    rw [← loc P g hg, push_cls hC Fu P g hg]
    simp only [cj]
    rw [e2 P, e1 g hg.2]
    simp only [cj]; group
  have rr : ∀ g ∈ Gal L, push (pu : Au.R →+* X.A₁.R) ru g = push (ψ₁ : C.R →+* X.A₁.R) r g :=
    fun g hg => by
      have := (hsu g (le hg)).trans (s3 g hg)
      rw [show su g = _ from eru g hg, map_inc, gm_tw] at this
      exact mul_left_cancel (inc_inj this)
  have puF : pu.comp Fu = ψ₁ := by
    obtain ⟨_, -, huq⟩ := hF.2.2 X.A₁ (push (ψ₁ : C.R →+* X.A₁.R) r)
      (fun P => gm (ψ₁ : C.R →+* X.A₁.R) (γ P)) hg1 fun P => (one_iff D).2 (by
        rw [rg_gm_algHom, (one_iff D).1 (hF.2.1 P)])
    refine (huq _ ⟨gm (pu : Au.R →+* X.A₁.R) β₀, (one_iff D).2 (by rw [rg_gm_algHom, (one_iff D).1 hβ₀]),
      fun g hg => ?_, fun P => ?_⟩).trans (huq _ ⟨1, (one_iff D).2 (map_one _),
        fun g _ => by simp [cj], fun P => by simp⟩).symm
    · rw [show push ((pu.comp Fu : C.R →ₐ[OE E] X.A₁.R) : C.R →+* X.A₁.R) r g =
        gm (pu : Au.R →+* X.A₁.R) (push (Fu : C.R →+* Au.R) r g) from rfl, e1 g hg]
      simp only [push, cj, map_mul, map_inv]
      exact congrArg (fun Y => _ * Y * _) (rr g hg)
    · rw [show gm ((pu.comp Fu : C.R →ₐ[OE E] X.A₁.R) : C.R →+* X.A₁.R) (γ P) =
        gm (pu : Au.R →+* X.A₁.R) (gm (Fu : C.R →+* Au.R) (γ P)) from rfl, e2 P]
      simp only [Γu, Z, map_mul, map_inv]
      rw [show gm (pu : Au.R →+* X.A₁.R) (gm (mu : X.A₂.R →+* Au.R) (γ' P)) =
          gm (X.p : X.A₂.R →+* X.A₁.R) (γ' P) by rw [← hpu]; rfl,
        show gm (pu : Au.R →+* X.A₁.R) (gm (mu : X.A₂.R →+* Au.R) (X.S.I (β P))) =
          gm (X.p : X.A₂.R →+* X.A₁.R) (X.S.I (β P)) by rw [← hpu]; rfl, hγ', pI, inv_one, mul_one]
  obtain ⟨w, hw⟩ := der S' hρ' hinj' pu hker' (Fu.comp π) (mu.comp X.m₂) (by
    rw [← AlgHom.comp_assoc, puF, ← AlgHom.comp_assoc, hpu]
    exact AlgHom.ext fun r => hψ r)
  have k0 : S'.κ (fun _ : Unit => (0 : D.k)) = 0 := map_zero S'.κ
  have wU : ∀ P m, snd (w (f' P m) : DualNumber D.k) = 0 := fun P m => by
    have := hw (f' P m)
    rw [AlgHom.comp_apply, ← AlgHom.comp_apply π, hπf, ← AlgHom.comp_apply Fu, FP,
      show (mu.comp (X.m₂.comp (f' P))) m - (mu.comp X.m₂) ((f' P) m) = 0 from sub_self _, ← k0] at this
    exact congrFun (hinj' this) ()
  refine hu (funext fun i => ?_)
  have hb : X.b i ∈ RingHom.ker π := (SetLike.ext_iff.1 X.hb _).2 (Ideal.subset_span ⟨i, rfl⟩)
  have := hw (X.b i)
  rw [hU w wU _ hb, AlgHom.comp_apply, (RingHom.mem_ker).1 hb, map_zero, AlgHom.comp_apply, X.bi,
    hform, zero_sub] at this
  change S'.κ (fun _ => (0 : D.k)) = _ at this
  have e3 : (fun _ : Unit => ∑ j, u j * (Pi.single i (1 : D.k) : Fin n → D.k) j) = fun _ => u i := by
    simp [Pi.single_apply]
  rw [e3, k0, eq_comm, neg_eq_zero, ← k0] at this
  exact congrFun (hinj' this) ()
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
open df4 in
theorem D.rel (hS : D.Schur) (hW : D.TWb) (hA : D.AdEx) (hCop : C.Cop) (hOB : GreenbergWilesCohomology.LiftingObstructions) : D.Rel := by
  intro l a _ E F L T ρb Rv ρv C r γ f hR hl2 hcyc hL hF hC
  obtain ⟨D⟩ := (hA l a E F L T ρb hR).1
  have : Finite D.k := fin_k hR.fd
  have hs := ((hA l a E F L T ρb hR).2 D).1
  obtain ⟨B⟩ := bar_ex D hS hR hs.hom
  obtain ⟨g, R, f', x, π, hcop, hπ, hπf, -, hZ, hU⟩ := relA hW hS hCop B hR hL hF hC
  have hJ : RingHom.ker π ≤ maximalIdeal R.R := fun j hj =>
    (res_zero D).1 (by rw [← res_map D π, (RingHom.mem_ker).1 hj, map_zero])
  obtain ⟨n, ⟨X⟩⟩ := exists_nonempty_SX D hR.fd R _ hJ
  refine ⟨g, n, R, f', x, π, X.b, hcop, hπ, hπf, X.hb, ?_⟩
  by_contra h
  exact rel_contra hW hS hOB hA B hR hl2 hcyc hL hF hC hπ hπf X hZ hU (by omega)
end PolarisedDeformation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem int_zero {B : Type} [CommRing B] [IsDomain B] [Algebra (OE E) B]
    (hB : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B o = 0) {s : B} (hs : IsIntegral (OE E) s)
    (hnu : ¬ IsUnit s) : s = 0 := by
  let S := integralClosure (OE E) B
  have hmax : ((⊥ : Ideal S).comap (algebraMap (OE E) S)).IsMaximal := by
    have : (⊥ : Ideal S).comap (algebraMap (OE E) S) = maximalIdeal (OE E) := by
      refine le_antisymm (le_maximalIdeal fun h => ?_) fun o ho => ?_
      · have := (Ideal.eq_top_iff_one _).1 h
        simp only [Ideal.mem_comap, map_one, Ideal.mem_bot] at this
        exact one_ne_zero this
      · simp only [Ideal.mem_comap, Ideal.mem_bot]
        exact Subtype.ext (hB o (mem_lam.1 ho))
    rw [this]; exact maximalIdeal.isMaximal _
  have := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := OE E) (S := S) ⊥ hmax
  have hf : IsField S := (Ring.isField_iff_maximal_bot).2 this
  by_contra h
  obtain ⟨t, ht⟩ := hf.mul_inv_cancel (a := ⟨s, hs⟩) fun e => h (congrArg Subtype.val e)
  exact hnu (IsUnit.of_mul_eq_one (b := (t : B)) (congrArg Subtype.val ht))

theorem map_maximalIdeal_eq_zero_of_isIntegral {R₀ B : CompleteNoetherianLocalAlgebra E} [IsDomain B.R]
    (hB : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B.R o = 0) (θ : R₀.R →ₐ[OE E] B.R)
    (S : Set R₀.R) (hgen : ∀ (x : R₀.R) (n : ℕ), ∃ b ∈ Algebra.adjoin (OE E) S,
      x - b ∈ maximalIdeal R₀.R ^ n) (hint : ∀ s ∈ S, IsIntegral (OE E) (θ s)) :
    ∀ m ∈ maximalIdeal R₀.R, θ m = 0 := by
  have key : maximalIdeal R₀.R ≤ RingHom.ker θ := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal R₀.R).fg_of_isNoetherianRing
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) fun m hm => ?_
    obtain ⟨b, hb, e⟩ := hgen m 2
    have hbm : b ∈ maximalIdeal R₀.R := by
      have := sub_mem hm (Ideal.pow_le_self two_ne_zero e); rwa [sub_sub_cancel] at this
    have hi : IsIntegral (OE E) (θ b) := by
      have : Algebra.adjoin (OE E) S ≤ (integralClosure (OE E) B.R).comap θ :=
        Algebra.adjoin_le fun s hs => hint s hs
      exact this hb
    have h0 : θ b = 0 := int_zero hB hi fun hu => (map_max θ hbm) hu
    rw [show m = b + (m - b) by ring]
    refine Submodule.add_mem_sup (by simpa using h0) ?_
    rwa [Ideal.smul_eq_mul, ← sq]
  exact fun m hm => key hm
end PolarisedDeformation.df4
end
