import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace ArthurParameters.Cut.Power
open RamanujanBound Variety Function Filter Polynomial
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {h d : X.G} {M : X.Mod}

theorem good_of_retract {f : Map Y X} {N : Y.Mod} (t : f.Tight N) (r : N →+ M) (u : M →ₛₗ[f.ring] N) (hr : ∀ a n, r (f.ring a • n) = a • r n)
    (ru : ∀ m, r (u m) = m) (hu : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g)) (hd : ∀ g, ∀ n ∈ N.deg (f.deg g), r n ∈ M.deg g) (h : N.Good (f.deg d)) :
    M.Good d :=
  (t.same_push.good.1 h).retract (f.pushLift N M u hu) ⟨⟨⟨fun x => r (f.fromPush N x), by simp⟩, by simp [hr]⟩, fun h => hd _ _ (f.fromPush_mem h)⟩
    fun m => (congrArg r (f.fromPush_pushLift N M u hu m)).trans (ru m)

theorem good_uniform [X.Projective] (hh : X.Polarises h) (M : X.Mod) [Module.Finite X.A M] (t : ∀ m ∈ X.torsion M, m = 0) (g : X.G) (E : Finset X.G)
    (hE : ∀ e ∈ E, X.Generated e) : ∀ᶠ m : ℕ in atTop, ∀ e ∈ AddSubmonoid.closure (E : Set X.G), M.Good (g + m • h + e) := by
  have step (l) (hl : l ∈ E) : ∀ᶠ m : ℕ in atTop, ∀ e ∈ AddSubmonoid.closure (E : Set X.G), M.Good (g + m • h + e) → M.Good (g + m • h + e + l) := by
    obtain ⟨n, s, hs, irr⟩ := (hE l hl).exists_forms
    obtain ⟨f, -, S⟩ := M.exists_shortExact_forms hs irr
    filter_upwards [hh.ample.eventually_H_eq_bot_uniform (M := Mod.ker f) .of_finite g E hE,
      hh.ample.eventually_H_eq_bot_uniform (M := M.twist l) .of_finite g E hE] with m a b e he G
    refine Mod.good_twist.1 (.of (fun m _ => t m) (fun c hc => ?_) (b e he))
    obtain ⟨c, hc', rfl⟩ := S.exists₃ hc ((Submodule.eq_bot_iff _).1 (a e he 0) _ (S.δ_mem hc))
    obtain ⟨v, -, rfl⟩ := ((Mod.good_pi (L := fun _ : Fin n => M)).2 fun _ => G).exists hc'
    exact ⟨f v, rfl⟩
  filter_upwards [(eventually_all_finset E).2 step, hh.eventually_good M g] with m a b e he
  induction he using AddSubmonoid.closure_induction_right with
  | zero => simpa
  | add_right e he l hl ih => exact add_assoc _ e l ▸ a l hl e he ih

open Polynomial in
theorem good_rees [Y.Projective] [IsDomain X.A] (ne : X.irr ≠ ⊥) (f : Map Y X) (irr : X.irr.map f.ring ≤ Y.irr) (bij : Bijective f.deg) (φ : Y.A →+* Polynomial X.A)
    (J : ℕ → Ideal X.A) [∀ n, X.O.Homog (J n)] (D : X.G) (base : ∀ a, φ (f.ring a) = C a) (mem : ∀ z n, (φ z).coeff n ∈ J n)
    (surj : ∀ n, ∀ a ∈ J n, ∃ z, φ z = monomial n a) (deg : ∀ g n, ∀ z ∈ Y.deg (f.deg g), (φ z).coeff n ∈ X.deg (g + n • D))
    (hh : Y.Polarises (f.deg h)) (g : X.G) (E : Finset X.G) (hE : ∀ e ∈ E, X.Generated e) :
    ∀ᶠ m : ℕ in atTop, ∀ e ∈ AddSubmonoid.closure (E : Set X.G), ∀ n, (X.O.sub (J n)).Good (g + m • h + e + n • D) := by
  have proj (g n) (z : Y.A) : (φ (Y.O.proj (f.deg g) z)).coeff n = X.O.proj (g + n • D) ((φ z).coeff n) := by
    induction z using Y.O.induction with
    | add a b p q => simp [p, q]
    | mem l z hz =>
      obtain ⟨l, rfl⟩ := bij.2 l
      rw [Y.O.proj_eq_ite hz, X.O.proj_eq_ite (deg l n z hz)]
      by_cases e : l = g <;> simp [e, bij.1.eq_iff]
  have : Y.O.Homog (RingHom.ker φ) := Y.O.homog_of_proj (bij.2.forall.2 fun g z (e : φ z = 0) => Polynomial.ext fun n => by simp [proj, e])
  let N := Y.O.quot (RingHom.ker φ)
  let ψ : N →ₛₗ[φ] Polynomial X.A := Submodule.liftQ _ φ.toSemilinearMap le_rfl
  have inj : Injective ψ := RingHom.kerLift_injective φ
  have t (z : N) (hz : z ∈ Y.torsion N) : z = 0 := by
    obtain ⟨a, ha, n⟩ := (Submodule.ne_bot_iff _).1 ne
    obtain ⟨j, e⟩ := hz _ (irr (Ideal.mem_map_of_mem _ ha))
    exact inj (by simpa [base, n] using congrArg ψ e)
  filter_upwards [good_uniform hh N t (f.deg g) (E.image f.deg) (Finset.forall_mem_image.2 fun e h => (hE e h).comap f)] with m G e he n
  replace G : N.Good (f.deg (g + m • h + e)) := by
    simpa using G (f.deg e) (by rw [Finset.coe_image, ← AddMonoidHom.map_mclosure]; exact ⟨e, he, rfl⟩)
  have (a : J n) : ∃ z : N, ψ z = monomial n a.1 := let ⟨z, e⟩ := surj n a a.2; ⟨Submodule.Quotient.mk z, e⟩
  choose u hu using this
  refine Mod.good_twist.1 (good_of_retract (M := (X.O.sub (J n)).twist (n • D)) (f.tight_of_le (irr.trans Ideal.le_radical))
    (.mk' (fun z => ⟨(ψ z).coeff n, Quotient.inductionOn z (mem · n)⟩) fun _ _ => Subtype.ext (by simp))
    ⟨⟨u, fun _ _ => inj (by simp [hu])⟩, fun _ _ => inj (by simp [hu, base])⟩ (fun _ _ => Subtype.ext (by simp [base]))
    (fun _ => Subtype.ext (by simp [hu])) (fun g a (ha : a.1 ∈ X.deg _) => ?_) (by rintro g _ ⟨z, hz, rfl⟩; exact deg g n z hz) G)
  obtain ⟨z, e⟩ := surj n a a.2
  refine ⟨_, Y.O.proj_mem _ z, inj (.trans (Polynomial.ext fun j => (proj g j z).trans ?_) (hu a).symm)⟩
  obtain rfl | ne := eq_or_ne n j
  · simpa [e] using X.O.proj_of_mem ha
  · simp [e, coeff_monomial, ne]

theorem _root_.RamanujanBound.Variety.Mod.Good.glueForms (G : M.Good d) {ι : Type} (s : ι → X.Form) (v : ι → M) (cover : ∀ x : X.Point, ∃ i, (s i).val ∉ x.ideal)
    (hv : ∀ i, v i ∈ M.deg ((s i).deg + d)) (e : ∀ i j, X.toH M ((s i).val • v j - (s j).val • v i) = 0) :
    ∃ m ∈ M.deg d, ∀ i, X.toH M ((s i).val • m - v i) = 0 := by
  obtain ⟨b, hb⟩ := exists_glue (fun i => (s i).val) ((irr_le_radical_span s).2 cover) (fun i => X.toH M (v i)) (by simpa [sub_eq_zero] using e)
  refine (G.exists ((M.H 0).proj_mem d b)).imp fun m h => ⟨h.1, fun i => ?_⟩
  rw [map_sub, map_smul, h.2, sub_eq_zero]
  exact ((M.H 0).proj_add_smul (s i).mem d b).symm.trans ((congrArg _ (hb i)).trans ((M.H 0).proj_of_mem (M.toH.map_mem (hv i))))

variable {J : Ideal X.A} [X.Homog J]

omit [X.Homog J] in
theorem toH_eq_zero {a : X.A} : X.toH (X.A ⧸ (J • ⊤ : Ideal X.A)) (Submodule.Quotient.mk a) = 0 ↔ ∀ x : X.Point, a ∈ x.near J :=
  Lefschetz₂.toCohomology_mk_eq_zero_iff.trans (by simp)

theorem mem_of_near (G : (X.O.modIdeal J).Good d) {a : X.A} (ha : a ∈ X.deg d) (h : ∀ x : X.Point, a ∈ x.near J) : a ∈ J := by
  simpa using (Submodule.Quotient.mk_eq_zero _).1 (G.eq_zero ⟨a, ha, rfl⟩ (Variety.toH_eq_zero.1 (toH_eq_zero.2 h)))

theorem glue (G : (X.O.modIdeal J).Good d) {ι : Type} (s : ι → X.Form) (v : ι → X.A) (cover : ∀ x : X.Point, ∃ i, (s i).val ∉ x.ideal)
    (hv : ∀ i, v i ∈ X.deg ((s i).deg + d)) (e : ∀ i j (x : X.Point), (s i).val * v j - (s j).val * v i ∈ x.near J) :
    ∃ a ∈ X.deg d, ∀ i (x : X.Point), (s i).val * a - v i ∈ x.near J := by
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := G.glueForms s (fun i => Submodule.Quotient.mk (v i)) cover (fun i => ⟨_, hv i, rfl⟩) fun i j => toH_eq_zero.2 (e i j)
  exact ⟨a, ha, fun i => toH_eq_zero.1 (h i)⟩

variable [X.Projective] [IsDomain X.A] [X.Integral]

omit [X.Projective] in
theorem torsion_eq : X.torsion X.A = ⊥ := X.generic_ideal ▸ X.generic_eq_bot

theorem polarises (hh : X.Ample h) : X.Polarises h := hh.polarises (torsion_eq.trans_le bot_le)

theorem good_sub (hh : X.Ample h) {ι : Type} [Finite ι] {s : ι → X.A} {D : X.G} (hs : ∀ i, s i ∈ X.deg D) (span : J = .span (.range s)) (g : X.G)
    (E : Finset X.G) (hE : ∀ e ∈ E, X.Generated e) :
    ∀ᶠ m : ℕ in atTop, ∀ e ∈ AddSubmonoid.closure (E : Set X.G), ∀ n : ℕ, (X.O.sub (J ^ n • ⊤)).Good (g + m • h + e + n • D) := by
  have := Projective.noetherian X
  let α : MvPolynomial ι k →ₐ[k] Polynomial X.A := MvPolynomial.aeval fun i => monomial 1 (s i)
  let φ := Algebra.TensorProduct.productMap α (CAlgHom (R := k) (A := X.A))
  have tmul (p a) : φ (p ⊗ₜ a) = α p * C a := rfl
  have key (p) : ∀ n, (α p).coeff n ∈ J ^ n ∧ (α p).coeff n ∈ X.deg (n • D) := by
    induction p using MvPolynomial.induction_on with
    | C c => rintro (_ | n) <;> simp [SetLike.algebraMap_mem_graded]
    | add p q a b => exact fun n => by simpa using ⟨add_mem (a n).1 (b n).1, add_mem (a n).2 (b n).2⟩
    | mul_X p i a =>
      rw [map_mul, show α (.X i) = monomial 1 (s i) by simp [α]]
      rintro (_ | n)
      · simp
      · rw [coeff_mul_monomial, pow_succ]
        exact ⟨Ideal.mul_mem_mul (a n).1 (span ▸ Ideal.subset_span ⟨i, rfl⟩), X.mul_mem (a n).2 (hs i) (succ_nsmul ..).symm⟩
  refine good_rees (fun e => X.generic.relevant (e.trans_le bot_le)) (X.extendMap (MvPolynomial ι k)) le_rfl bijective_id φ.toRingHom (J ^ · • ⊤) D
    (fun a => (tmul 1 a).trans (by simp)) (fun z n => ?_) (fun n => ?_) (fun g n z hz => ?_) ((polarises hh).extend _) g E hE
  · rw [smul_eq_mul, Ideal.mul_top]
    exact TensorProduct.inductionOn (motive := fun z => (φ z).coeff n ∈ J ^ n) z (fun p a => by simpa [tmul] using Ideal.mul_mem_right a _ (key p n).1)
      fun _ _ a b => by simpa using add_mem a b
  · rw [smul_eq_mul, Ideal.mul_top]
    change ∀ a ∈ J ^ n, monomial n a ∈ φ.range
    have c (a : X.A) : C a ∈ φ.range := ⟨1 ⊗ₜ a, (tmul 1 a).trans (by simp)⟩
    induction n with
    | zero => exact fun a _ => c a
    | succ n ih =>
      refine fun a ha => Submodule.mul_induction_on (C := fun a => monomial (n + 1) a ∈ φ.range) (show a ∈ J ^ n * J from ha) (fun a ha b hb => ?_) fun _ _ a b => by simpa only [map_add] using add_mem a b
      rw [← monomial_mul_monomial]
      refine φ.range.mul_mem (ih a ha) ?_
      rw [span] at hb
      induction hb using Submodule.span_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨.X i ⊗ₜ 1, (tmul ..).trans (by simp [α])⟩
      | zero => simpa only [map_zero] using φ.range.zero_mem
      | add _ _ _ _ a b => simpa only [map_add] using add_mem a b
      | smul a _ _ b => simpa only [C_mul_monomial, smul_eq_mul] using φ.range.mul_mem (c a) b
  · obtain ⟨z, rfl⟩ := hz
    exact TensorProduct.inductionOn (motive := fun z => (φ ((X.deg g).subtype.baseChange _ z)).coeff n ∈ X.deg (g + n • D)) z
      (fun p a => by simpa [tmul] using X.mul_mem (key p n).2 a.2 (add_comm ..)) fun _ _ a b => by simpa using add_mem a b

variable {L L' : X.G} (hh : X.Ample h) (hL : X.Generated L) (hL' : X.Generated L')
include hh hL hL'

omit [X.Projective] [IsDomain X.A] [X.Integral] hh hL hL' in
theorem mem_pair (i j : ℕ) : i • L + j • L' ∈ AddSubmonoid.closure (({L, L'} : Finset X.G) : Set X.G) :=
  add_mem (nsmul_mem (AddSubmonoid.subset_closure (by simp)) _) (nsmul_mem (AddSubmonoid.subset_closure (by simp)) _)

theorem good_ring (g : X.G) : ∀ᶠ m : ℕ in atTop, ∀ i j : ℕ, X.O.Good (g + m • h + (i • L + j • L')) :=
  (good_uniform (polarises hh) X.O (by simp [torsion_eq]) g {L, L'} (by simp [hL, hL'])).mono fun _ G i j => G _ (mem_pair i j)

theorem good_pow {ι : Type} [Finite ι] {s : ι → X.A} {b : ℕ} (hs : ∀ i, s i ∈ X.deg (b • L)) (span : J = .span (.range s)) (g : X.G) :
    ∀ᶠ m : ℕ in atTop, ∀ n i j : ℕ, n * b ≤ i → (X.O.modIdeal (J ^ n)).Good (g + m • h + (i • L + j • L')) := by
  filter_upwards [good_ring hh hL hL' g, good_sub hh hs span g {L, L'} (by simp [hL, hL'])] with m G G' n i j l
  obtain ⟨i, rfl⟩ := exists_add_of_le l
  refine Mod.good₃ (f := X.O.incl (J ^ n • ⊤)) (g := X.O.toQuot _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) ?_ (G _ j)
  convert G' _ (mem_pair i j) n using 1
  module

end ArthurParameters.Cut.Power
